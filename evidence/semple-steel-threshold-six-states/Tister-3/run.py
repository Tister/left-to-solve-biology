#!/usr/bin/env python3
"""replay_core.py — optimized single-core certification core for the sandbox replay.

Design (mission §9): deterministic enumeration + deterministic construction +
per-shape verification; NO discovery search; the only embedded per-shape data
are tail-table cut assignments (constructions, re-verified from scratch here).
Speed measures vs semple_core: flat nbr_mask arrays (no dict/tuple lookups in
the hot walks), precomputed leaf->block maps, integer-packed quartets in the
hybrid Dekker, curated coloring variants.

Routes per shape (in order, all sound):
  R1 patching induction (size-ranked + first-two seeds)
  R2 pure Dekker closure to all C(n,4) quartets
  R3 hybrid Dekker + leaf insertion (PR #633 technique, own implementation)
Curated coloring variants V1..V4 tried per shape; tail table consulted only
when all variants fail.
"""
import itertools

_SHAPE_CACHE = {}

# ------------------------------------------------------------------ enumeration
# (identical centroid-bijection scheme as semple_core; kept in sync — the
#  campaign artifacts record the four-way validation of these counts)

def rooted_shapes_cached(n, cache={}):
    if n in cache:
        return cache[n]
    if n == 1:
        cache[n] = ((),)
        return cache[n]
    out = []
    for a in range(1, n // 2 + 1):
        b = n - a
        if b < a:
            continue
        A = rooted_shapes_cached(a, cache)
        B = rooted_shapes_cached(b, cache)
        if a == b:
            for i in range(len(A)):
                Ai = A[i]
                for j in range(i, len(B)):
                    out.append((Ai, B[j]))
        else:
            for x in A:
                for y in B:
                    out.append((x, y))
    out.sort(key=repr)
    seen = set()
    res = []
    for s in out:
        r = repr(s)
        if r not in seen:
            seen.add(r)
            res.append(s)
    cache[n] = tuple(res)
    return cache[n]


def shape_stream(n):
    cap = n // 2 - 1 if n % 2 == 0 else n // 2
    if n % 2 == 0:
        H = rooted_shapes_cached(n // 2)
        for i in range(len(H)):
            Hi = H[i]
            for j in range(i, len(H)):
                yield ("E", Hi, H[j])
    for a in range(1, cap + 1):
        A = rooted_shapes_cached(a)
        for b in range(a, cap + 1):
            c = n - a - b
            if c < b or c > cap:
                continue
            B = rooted_shapes_cached(b)
            C = rooted_shapes_cached(c)
            if a == b == c:
                for i in range(len(A)):
                    for j in range(i, len(B)):
                        for kk in range(j, len(C)):
                            yield ("V", A[i], B[j], C[kk])
            elif a == b:
                for i in range(len(A)):
                    for j in range(i, len(B)):
                        for z in C:
                            yield ("V", A[i], B[j], z)
            elif b == c:
                for x in A:
                    for i in range(len(B)):
                        for j in range(i, len(B)):
                            yield ("V", x, B[i], B[j])
            else:
                for x in A:
                    for y in B:
                        for z in C:
                            yield ("V", x, y, z)


def count_shapes(n):
    def rc(m):
        if m == 1:
            return 1
        s = 0
        for k in range(1, (m + 1) // 2):
            if k == m - k:
                continue
            s += rc(k) * rc(m - k)
        if m % 2 == 0:
            r = rc(m // 2)
            s += r * (r + 1) // 2
        return s
    cap = n // 2 - 1 if n % 2 == 0 else n // 2
    total = 0
    if n % 2 == 0:
        h = rc(n // 2)
        total += h * (h + 1) // 2
    for a in range(1, cap + 1):
        for b in range(a, cap + 1):
            c = n - a - b
            if c < b or c > cap:
                continue
            ra, rb, rc_ = rc(a), rc(b), rc(c)
            if a == b == c:
                total += ra * (ra + 1) * (ra + 2) // 6
            elif a == b:
                total += (ra * (ra + 1) // 2) * rc_
            elif b == c:
                total += ra * (rb * (rb + 1) // 2)
            else:
                total += ra * rb * rc_
    return total


# ------------------------------------------------------------------ tree building
class Tree:
    __slots__ = ("n", "adj", "int_edges", "m", "nbr", "eadj", "root", "eid")

    def __init__(self, ut, n):
        self.n = n
        edges = []
        leaf_ctr = [0]
        int_ctr = [n]

        def fresh_int():
            u = int_ctr[0]
            int_ctr[0] += 1
            return u

        def build(node, parent):
            if node == ():
                u = leaf_ctr[0]
                leaf_ctr[0] += 1
                edges.append((parent, u))
                return
            u = fresh_int()
            edges.append((parent, u))
            build(node[0], u)
            build(node[1], u)

        def build_root(node, u):
            # u IS node's root vertex; build node's children below u
            if node == ():
                raise ValueError("root part must be internal")
            build(node[0], u)
            build(node[1], u)

        if ut[0] == "E":
            v1 = fresh_int()
            v2 = fresh_int()
            edges.append((v1, v2))
            build_root(ut[1], v1)
            build_root(ut[2], v2)
        else:
            v0 = fresh_int()
            for part in ut[1:4]:
                if part == ():
                    edges.append((v0, leaf_ctr[0]))
                    leaf_ctr[0] += 1
                else:
                    rp = fresh_int()
                    edges.append((v0, rp))
                    build_root(part, rp)
        N = 2 * n - 2
        assert leaf_ctr[0] == n and int_ctr[0] == N
        adj = [[] for _ in range(N)]
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        self.adj = adj
        self.int_edges = []
        for a, b in edges:
            if len(adj[a]) == 3 and len(adj[b]) == 3:
                self.int_edges.append((a, b) if a < b else (b, a))
        m = len(self.int_edges)
        assert m == n - 3
        self.m = m
        # eadj masks via endpoint bitmask intersections (same semantics)
        eadj = [0] * m
        emask = [0] * m
        for i, (a, b) in enumerate(self.int_edges):
            emask[i] = (1 << a) | (1 << b)
        for i in range(m):
            mi = emask[i]
            row_i = 0
            for j in range(i + 1, m):
                if mi & emask[j]:
                    row_i |= 1 << j
                    eadj[j] |= 1 << i
            eadj[i] |= row_i
        self.eadj = eadj
        # side masks as flat per-vertex arrays: nbr[v][idx] = leaves on the
        # adj[v][idx] side when edge (v, adj[v][idx]) is cut
        self.root = next(v for v in range(N) if len(adj[v]) == 3)
        # eid[u][v] = internal-edge index (or -1); O(1) cut resolution
        eid = [[-1] * N for _ in range(N)]
        for ei, (a, b) in enumerate(self.int_edges):
            eid[a][b] = ei
            eid[b][a] = ei
        self.eid = eid
        # side masks as flat per-vertex arrays: nbr[v][idx] = leaves on the
        # adj[v][idx] side when edge (v, adj[v][idx]) is cut.
        # ITERATIVE (no recursion, no dicts): BFS order from the root, then
        # reverse-order subtree leaf masks.
        full = (1 << n) - 1
        order = []
        par = [-1] * N
        seen = [False] * N
        seen[self.root] = True
        stk = [self.root]
        while stk:
            u = stk.pop()
            order.append(u)
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True
                    par[w] = u
                    stk.append(w)
        assert len(order) == N
        sub = [(1 << v) if v < n else 0 for v in range(N)]
        for u in reversed(order):
            mask = sub[u]  # children already OR'd in (reverse BFS order)
            p = par[u]
            if p != -1:
                sub[p] |= mask
        assert sub[self.root] == full
        nbr = [None] * N
        for v in range(N):
            row = []
            av = adj[v]
            for idx in range(len(av)):
                w = av[idx]
                if par[w] == v:
                    row.append(sub[w])          # w-side (child direction)
                else:
                    row.append(full ^ sub[v])   # w is the parent: complement of v-side
            nbr[v] = row
        self.nbr = nbr


# ------------------------------------------------------------------ coloring variants
def greedy_color(tree, order, rot=0):
    m, eadj, k = tree.m, tree.eadj, None
    return None  # placeholder replaced by variants()


def color_variants_lazy(tree, k, cap=5, max_extra=0):
    """Deterministic lazy generator of coloring variants.
    Order: for each ordering in (BFS-fwd, BFS-rev, DFS-fwd, DFS-rev):
           for each start in 0..m-1: for each rot in 0..k-1: greedy color;
    dedup by cut-signature. Yields cut-mask lists one at a time.
    max_extra>0 extends starts coverage only (unused in replay default)."""
    m, eadj, adj = tree.m, tree.eadj, tree.adj
    adj_e = [[] for _ in range(m)]
    for i in range(m):
        x = eadj[i]
        while x:
            b = x & -x
            adj_e[i].append(b.bit_length() - 1)
            x ^= b
    seen_sig = set()

    def orderings(start, kind):
        vis = [False] * m
        vis[start] = True
        if kind < 2:
            order = [start]
            i = 0
            rev = kind == 1
            while i < len(order):
                e = order[i]
                i += 1
                nbs = adj_e[e][::-1] if rev else adj_e[e]
                for nb in nbs:
                    if not vis[nb]:
                        vis[nb] = True
                        order.append(nb)
            return order
        stack = [start]
        order = []
        rev = kind == 3
        while stack:
            e = stack.pop()
            order.append(e)
            nbs = adj_e[e][::-1] if rev else adj_e[e]
            for nb in nbs:
                if not vis[nb]:
                    vis[nb] = True
                    stack.append(nb)
        return order

    def greedy(order, rot):
        color = [-1] * m
        cnt = [0] * k
        for e in order:
            forb = 0
            for nb in adj_e[e]:
                c = color[nb]
                if c != -1:
                    forb |= 1 << c
            best_c = -1
            best_key = None
            for c in range(k):
                if (forb >> c) & 1 or cnt[c] >= cap:
                    continue
                key = (cnt[c], (c + rot) % k)
                if best_key is None or key < best_key:
                    best_key = key
                    best_c = c
            if best_c == -1:
                return None
            color[e] = best_c
            cnt[best_c] += 1
        return [sum(1 << e for e in range(m) if color[e] == c) for c in range(k)]

    for kind in range(4):
        starts = range(m)
        for start in starts:
            if start >= m:
                continue
            order = orderings(start, kind)
            for rot in range(k):
                cuts = greedy(order, rot)
                if cuts is None:
                    continue
                sig = tuple(sorted(cuts))
                if sig in seen_sig:
                    continue
                seen_sig.add(sig)
                yield cuts


def color_variants(tree, k, cap=5):
    """Curated deterministic colorings: BFS/DFS orders from vertex 0 and a few
    starts, least-loaded greedy with rotations. Returns list of cut-mask lists."""
    m, eadj, adj = tree.m, tree.eadj, tree.adj
    adj_e = [[] for _ in range(m)]
    for i in range(m):
        x = eadj[i]
        while x:
            b = x & -x
            adj_e[i].append(b.bit_length() - 1)
            x ^= b
    out = []
    seen = set()

    def order_bfs(start, rev):
        vis = [False] * m
        vis[start] = True
        order = [start]
        i = 0
        while i < len(order):
            e = order[i]
            i += 1
            nbs = adj_e[e][::-1] if rev else adj_e[e]
            for nb in nbs:
                if not vis[nb]:
                    vis[nb] = True
                    order.append(nb)
        return order

    def order_dfs(start, rev):
        vis = [False] * m
        vis[start] = True
        stack = [start]
        order = []
        while stack:
            e = stack.pop()
            order.append(e)
            nbs = adj_e[e][::-1] if rev else adj_e[e]
            for nb in nbs:
                if not vis[nb]:
                    vis[nb] = True
                    stack.append(nb)
        return order

    def greedy(order, rot):
        color = [-1] * m
        cnt = [0] * k
        for e in order:
            forb = 0
            for nb in adj_e[e]:
                c = color[nb]
                if c != -1:
                    forb |= 1 << c
            best_c = -1
            best_key = None
            for c in range(k):
                if (forb >> c) & 1 or cnt[c] >= cap:
                    continue
                key = (cnt[c], (c + rot) % k)
                if best_key is None or key < best_key:
                    best_key = key
                    best_c = c
            if best_c == -1:
                return None
            color[e] = best_c
            cnt[best_c] += 1
        return [sum(1 << e for e in range(m) if color[e] == c) for c in range(k)]

    for start in (0,):
        for maker in (order_bfs, order_dfs):
            for rev in (False, True):
                order = maker(start, rev)
                for rot in range(k):
                    cuts = greedy(order, rot)
                    if cuts is None:
                        continue
                    sig = tuple(sorted(cuts))
                    if sig not in seen:
                        seen.add(sig)
                        out.append(cuts)
    return out


# ------------------------------------------------------------------ characters
def components_from_cuts(tree, cut_mask):
    """Leaf-mask components of T minus cut edges (iterative DFS, O(1) edge cuts)."""
    n, adj, eid = tree.n, tree.adj, tree.eid
    N = len(adj)
    seen = [False] * N
    blocks = []
    for start in range(N):
        if seen[start]:
            continue
        seen[start] = True
        stk = [start]
        lm = 0
        while stk:
            u = stk.pop()
            if u < n:
                lm |= 1 << u
            eu = eid[u]
            for w in adj[u]:
                if seen[w]:
                    continue
                ew = eu[w]
                if ew >= 0 and (cut_mask >> ew) & 1:
                    continue
                seen[w] = True
                stk.append(w)
        blocks.append(lm)
    return blocks


def check_partition(n, blocks):
    full = (1 << n) - 1
    if len(blocks) > 6:
        return False
    u = 0
    for b in blocks:
        if b == 0 or (u & b):
            return False
        u |= b
    return u == full


# ------------------------------------------------------------------ patching (optimized)
def patching_fast(n, tree, char_blocks, seeds_extra=False, seed_out=None):
    adj, nbr = tree.adj, tree.nbr
    all_leaves = (1 << n) - 1
    # leaf -> (block, others) per char, flat
    leaf_chars = [[] for _ in range(n)]
    seeds = []
    for blocks in char_blocks:
        big = [b for b in blocks if b & (b - 1)]
        if len(big) >= 2:
            for pair in ((big[0], big[1]),):
                b0, b1 = pair
                l0 = b0 & -b0
                l1 = (b0 ^ l0) & -(b0 ^ l0)
                l2 = b1 & -b1
                l3 = (b1 ^ l2) & -(b1 ^ l2)
                seeds.append(l0 | l1 | l2 | l3)
            bs = sorted(big, key=lambda b: (-b.bit_count(), b))
            b0, b1 = bs[0], bs[1]
            if (b0, b1) != (big[0], big[1]):
                l0 = b0 & -b0
                l1 = (b0 ^ l0) & -(b0 ^ l0)
                l2 = b1 & -b1
                l3 = (b1 ^ l2) & -(b1 ^ l2)
                s = l0 | l1 | l2 | l3
                if s not in seeds:
                    seeds.append(s)
        if seeds_extra:
            for i in range(len(big)):
                for j in range(i + 1, len(big)):
                    b0, b1 = big[i], big[j]
                    l0 = b0 & -b0
                    l1 = (b0 ^ l0) & -(b0 ^ l0)
                    l2 = b1 & -b1
                    l3 = (b1 ^ l2) & -(b1 ^ l2)
                    s = l0 | l1 | l2 | l3
                    if s not in seeds:
                        seeds.append(s)
        for ci_blocks, bx in enumerate(blocks):
            if not (bx & (bx - 1)):
                continue
            others = [b for b in blocks if b != bx and (b & (b - 1))]
            tmp = bx
            while tmp:
                xb = tmp & -tmp
                x = xb.bit_length() - 1
                tmp ^= xb
                leaf_chars[x].append((bx, others))

    def first_split(start, parent, mask):
        if not (mask & (mask - 1)):
            return (mask, 0)
        c, p = start, parent
        while True:
            ac = adj[c]
            c0 = c1 = -1
            for idx in range(len(ac)):
                v = ac[idx]
                if v == p:
                    continue
                if c0 == -1:
                    c0 = v
                else:
                    c1 = v
                    break
            if c0 == -1 or c1 == -1:
                return (mask, 0)
            cm0 = nbr[c][adj[c].index(c0)] & mask
            cm1 = nbr[c][adj[c].index(c1)] & mask
            if cm0 and cm1:
                return (cm0, cm1)
            if cm0:
                c, p = c0, c
            elif cm1:
                c, p = c1, c
            else:
                return (mask, 0)

    def get_attachment(x, L):
        cur = adj[x][0]
        prev = x
        while True:
            ac = adj[cur]
            n0 = n1 = -1
            for idx in range(len(ac)):
                v = ac[idx]
                if v == prev:
                    continue
                if n0 == -1:
                    n0 = v
                else:
                    n1 = v
                    break
            if n0 == -1:
                return None
            i0 = ac.index(n0)
            i1 = ac.index(n1) if n1 != -1 else -1
            m0 = nbr[cur][i0] & L
            m1 = nbr[cur][i1] & L if i1 != -1 else 0
            if m0 and m1:
                A1, A2 = first_split(n0, cur, m0)
                B1, B2 = first_split(n1, cur, m1)
                return m0, A1, A2, m1, B1, B2
            cur, prev = (n0, cur) if m0 else (n1, cur)

    for seed in seeds:
        L = seed
        guard = 0
        while L != all_leaves:
            guard += 1
            if guard > 4 * n * n:
                break
            progressed = False
            tmp = all_leaves ^ L
            while tmp:
                xb = tmp & -tmp
                x = xb.bit_length() - 1
                tmp ^= xb
                att = get_attachment(x, L)
                if att is None:
                    continue
                A_L, A1, A2, B_L, B1, B2 = att
                okA = (A2 == 0)
                if not okA:
                    for bx, others in leaf_chars[x]:
                        if bx & B_L:
                            for b in others:
                                if (b & A1) and (b & A2):
                                    okA = True
                                    break
                            if okA:
                                break
                if not okA:
                    continue
                okB = (B2 == 0)
                if not okB:
                    for bx, others in leaf_chars[x]:
                        if bx & A_L:
                            for b in others:
                                if (b & B1) and (b & B2):
                                    okB = True
                                    break
                            if okB:
                                break
                if okB:
                    L |= xb
                    progressed = True
            if not progressed:
                break
        if L == all_leaves:
            if seed_out is not None:
                seed_out.append(seed)
            return True
    return False


def attach_geom(n, tree, x, L=None):
    """Attachment geometry for leaf x: walk from x's parent until two branches
    both meet L; return (A_L, A1, A2, B_L, B1, B2) or None. Canonical copy of
    patching_fast's first_split/get_attachment walk (validated by the
    agreement harness: attach_last vs patching_fast on samples)."""
    adj, nbr = tree.adj, tree.nbr
    if L is None:
        L = ((1 << n) - 1) ^ (1 << x)

    def first_split(start, parent, mask):
        if not (mask & (mask - 1)):
            return (mask, 0)
        c, p = start, parent
        while True:
            ac = adj[c]
            c0 = c1 = -1
            for idx in range(len(ac)):
                v = ac[idx]
                if v == p:
                    continue
                if c0 == -1:
                    c0 = v
                else:
                    c1 = v
                    break
            if c0 == -1 or c1 == -1:
                return (mask, 0)
            cm0 = nbr[c][adj[c].index(c0)] & mask
            cm1 = nbr[c][adj[c].index(c1)] & mask
            if cm0 and cm1:
                return (cm0, cm1)
            if cm0:
                c, p = c0, c
            elif cm1:
                c, p = c1, c
            else:
                return (mask, 0)

    def get_attachment(x, L):
        cur = adj[x][0]
        prev = x
        while True:
            ac = adj[cur]
            n0 = n1 = -1
            for idx in range(len(ac)):
                v = ac[idx]
                if v == prev:
                    continue
                if n0 == -1:
                    n0 = v
                else:
                    n1 = v
                    break
            if n0 == -1:
                return None
            i0 = ac.index(n0)
            i1 = ac.index(n1) if n1 != -1 else -1
            m0 = nbr[cur][i0] & L
            m1 = nbr[cur][i1] & L if i1 != -1 else 0
            if m0 and m1:
                A1, A2 = first_split(n0, cur, m0)
                B1, B2 = first_split(n1, cur, m1)
                return m0, A1, A2, m1, B1, B2
            cur, prev = (n0, cur) if m0 else (n1, cur)

    return get_attachment(x, L)


def attach_last(n, tree, char_blocks, x, diag=None):
    """Exact replication of patching_fast's acceptance logic for attaching leaf
    x as the FINAL step (L = all other leaves). Used by the inductive route:
    the predecessor's verified induction covers all other steps (transfer)."""
    adj, nbr = tree.adj, tree.nbr
    all_leaves = (1 << n) - 1
    leaf_chars = [[] for _ in range(n)]
    for blocks in char_blocks:
        for ci_blocks, bx in enumerate(blocks):
            if not (bx & (bx - 1)):
                continue
            others = [b for b in blocks if b != bx and (b & (b - 1))]
            tmp = bx
            while tmp:
                xb = tmp & -tmp
                xv = xb.bit_length() - 1
                tmp ^= xb
                leaf_chars[xv].append((bx, others))

    L = all_leaves ^ (1 << x)
    att = attach_geom(n, tree, x, L)
    if att is None:
        return False
    A_L, A1, A2, B_L, B1, B2 = att
    if diag is not None:
        diag['att'] = att
        diag['A_L'] = A_L
        diag['A1'] = A1
        diag['A2'] = A2
        diag['B_L'] = B_L
        diag['B1'] = B1
        diag['B2'] = B2
    okA = (A2 == 0)
    if not okA:
        for bx, others in leaf_chars[x]:
            if bx & B_L:
                for b in others:
                    if (b & A1) and (b & A2):
                        okA = True
                        break
                if okA:
                    break
    if not okA:
        return False
    okB = (B2 == 0)
    if not okB:
        for bx, others in leaf_chars[x]:
            if bx & A_L:
                for b in others:
                    if (b & B1) and (b & B2):
                        okB = True
                        break
                if okB:
                    break
    return okB


# ------------------------------------------------------------------ hybrid Dekker (integer-packed)
def _canon_q(a, b, c, d):
    if a > b:
        a, b = b, a
    if c > d:
        c, d = d, c
    if a > c:
        a, b, c, d = c, d, a, b
    return a | (b << 5) | (c << 10) | (d << 15)


def _unpack_q(q):
    return (q & 31), ((q >> 5) & 31), ((q >> 10) & 31), ((q >> 15) & 31)


def hybrid_fast(n, tree, char_blocks, max_rounds=4):
    adj, nbr = tree.adj, tree.nbr
    all_leaves = (1 << n) - 1
    Q = set()
    for blocks in char_blocks:
        blists = []
        for bm in blocks:
            lst = []
            tmp = bm
            while tmp:
                lsb = tmp & -tmp
                lst.append(lsb.bit_length() - 1)
                tmp ^= lsb
            if len(lst) >= 2:
                blists.append(lst)
        for i in range(len(blists)):
            bi = blists[i]
            for j in range(i + 1, len(blists)):
                bj = blists[j]
                for a in bi:
                    for b in bi:
                        if b <= a:
                            continue
                        for c in bj:
                            for d in bj:
                                if d <= c:
                                    continue
                                Q.add(_canon_q(a, b, c, d))
    if not Q:
        return False

    def has_side_quartet(x, S1, S2, opp):
        for a in range(n):
            if not (S1 >> a) & 1:
                continue
            for b in range(n):
                if b == a or not (S2 >> b) & 1:
                    continue
                for c in range(n):
                    if c == a or c == b or not (opp >> c) & 1:
                        continue
                    if _canon_q(a, b, c, x) in Q:
                        return True
        return False

    def split_side(v_att, Sx, Y):
        prev = v_att
        cur = -1
        for idx in range(len(adj[v_att])):
            if nbr[v_att][idx] == Sx:
                cur = adj[v_att][idx]
                break
        if cur == -1:
            return (Sx & Y, 0)
        while True:
            b0 = b1 = 0
            nxt = -1
            ac = adj[cur]
            for idx in range(len(ac)):
                v = ac[idx]
                if v == prev:
                    continue
                mv = nbr[cur][idx] & Y
                if mv:
                    if b0 == 0:
                        b0 = mv
                        nxt = v
                    else:
                        b1 = mv
                        break
            if b1:
                return (b0, b1)
            if nxt == -1:
                return (Sx & Y, 0)
            prev, cur = cur, nxt

    q0 = min(Q)  # deterministic across Python versions (set order independence)
    a0, b0_, c0, d0 = _unpack_q(q0)
    Y = (1 << a0) | (1 << b0_) | (1 << c0) | (1 << d0)
    for _round in range(max_rounds):
        remaining = all_leaves ^ Y
        while remaining:
            progressed = False
            tmp = remaining
            while tmp:
                lsb = tmp & -tmp
                x = lsb.bit_length() - 1
                tmp ^= lsb
                prev = x
                cur = adj[x][0]
                v_att = -1
                Lx = Rx = 0
                while True:
                    m0 = m1 = 0
                    nxt = -1
                    ac = adj[cur]
                    for idx in range(len(ac)):
                        if ac[idx] == prev:
                            continue
                        mv_full = nbr[cur][idx]
                        if mv_full & Y:
                            if m0 == 0:
                                m0 = mv_full
                                nxt = ac[idx]
                            else:
                                m1 = mv_full
                                break
                    if m1:
                        v_att, Lx, Rx = cur, m0, m1
                        break
                    if nxt == -1:
                        break
                    prev, cur = cur, nxt
                if v_att == -1:
                    continue
                LY = Lx & Y
                RY = Rx & Y
                ok_L = True
                if LY & (LY - 1):
                    L1, L2 = split_side(v_att, Lx, Y)
                    ok_L = has_side_quartet(x, L1, L2, RY) if L2 else False
                if not ok_L:
                    continue
                ok_R = True
                if RY & (RY - 1):
                    R1, R2 = split_side(v_att, Rx, Y)
                    ok_R = has_side_quartet(x, R1, R2, LY) if R2 else False
                if ok_R:
                    Y |= lsb
                    remaining ^= lsb
                    progressed = True
            if not progressed:
                break
        if not remaining:
            return True
        left_map = {}
        right_map = {}
        for q in Q:
            a, b, c, d = _unpack_q(q)
            for (x2, y2, z2, w2) in ((a,b,c,d),(a,b,d,c),(b,a,c,d),(b,a,d,c),
                                     (c,d,a,b),(c,d,b,a),(d,c,a,b),(d,c,b,a)):
                k1 = (x2, z2, w2)
                if k1 in left_map:
                    left_map[k1].append(y2)
                else:
                    left_map[k1] = [y2]
                k2 = (x2, y2, z2)
                if k2 in right_map:
                    right_map[k2].append(w2)
                else:
                    right_map[k2] = [w2]
        new_q = set()
        for key, bs in left_map.items():
            es = right_map.get(key)
            if not es:
                continue
            a, c, d = key
            for b in bs:
                for e in es:
                    if b == e:
                        continue
                    for q in (_canon_q(a, b, d, e), _canon_q(a, b, c, e), _canon_q(b, c, d, e)):
                        if q not in Q:
                            new_q.add(q)
        if not new_q:
            return False
        Q |= new_q
    return not (all_leaves ^ Y)


# ------------------------------------------------------------------ pure Dekker closure (int-packed)
def dekker_fast(n, char_blocks, max_quartets=None):
    target = max_quartets if max_quartets is not None else n*(n-1)*(n-2)*(n-3)//24
    Q = set()
    for blocks in char_blocks:
        blists = []
        for bm in blocks:
            lst = []
            tmp = bm
            while tmp:
                lsb = tmp & -tmp
                lst.append(lsb.bit_length() - 1)
                tmp ^= lsb
            if len(lst) >= 2:
                blists.append(lst)
        for i in range(len(blists)):
            bi = blists[i]
            for j in range(i + 1, len(blists)):
                bj = blists[j]
                for a in bi:
                    for b in bi:
                        if b <= a:
                            continue
                        for c in bj:
                            for d in bj:
                                if d <= c:
                                    continue
                                Q.add(_canon_q(a, b, c, d))
    idx = {}
    for q in Q:
        a, b, c, d = _unpack_q(q)
        idx.setdefault((a, b), set()).add((c, d))
        idx.setdefault((c, d), set()).add((a, b))
    count = len(Q)
    changed = True
    rounds = 0
    while changed and count < target and rounds < 1000:
        changed = False
        rounds += 1
        for p1 in list(idx.keys()):
            partners = list(idx[p1])
            groups = {}
            for p2 in partners:
                for el in p2:
                    groups.setdefault(el, []).append(p2)
            for el, ps in groups.items():
                if len(ps) < 2:
                    continue
                for i in range(len(ps)):
                    (c1, d1) = ps[i]
                    o1 = d1 if c1 == el else c1
                    for j in range(i + 1, len(ps)):
                        (c2, d2) = ps[j]
                        o2 = d2 if c2 == el else c2
                        if o1 != o2:
                            q = _canon_q(p1[0], p1[1], o1, o2)
                            if q not in Q:
                                Q.add(q)
                                a, b = q & 31, (q >> 5) & 31
                                c, d = (q >> 10) & 31, (q >> 15) & 31
                                idx.setdefault((a, b), set()).add((c, d))
                                idx.setdefault((c, d), set()).add((a, b))
                                count += 1
                                changed = True
        if count >= target:
            break
        for q1 in list(Q):
            a1, b1, c1, d1 = _unpack_q(q1)
            for (e1, o1) in ((c1, d1), (d1, c1)):
                for (u, v) in list(idx.get((a1, e1), ())):
                    if o1 in (u, v):
                        f = v if u == o1 else u
                        if f in (a1, b1, e1, o1):
                            continue
                        for q in (_canon_q(a1, b1, e1, f), _canon_q(a1, b1, u, v),
                                  _canon_q(b1, e1, u, v)):
                            if q not in Q:
                                Q.add(q)
                                a, b = q & 31, (q >> 5) & 31
                                c, d = (q >> 10) & 31, (q >> 15) & 31
                                idx.setdefault((a, b), set()).add((c, d))
                                idx.setdefault((c, d), set()).add((a, b))
                                count += 1
                                changed = True
    return count >= target


# ------------------------------------------------------------------ per-shape driver (lean)
def certify_shape(tree, k, tail_cuts=None, cap=5, staged=True):
    """Returns (route, variant_index, char_blocks) or (None, None, None).

    Staged search (patching across ALL variants first -- the cheap sound route;
    only if every variant fails patching do the expensive closure routes run,
    variant by variant). tail_cuts (if given) is tried first as variant 0."""
    variants = list(itertools.islice(color_variants_lazy(tree, k, cap), 8))
    if tail_cuts is not None:
        variants = [tuple(tail_cuts)] + variants
    good = []  # (vidx, char_blocks) with valid partition
    for vidx, cuts in enumerate(variants):
        char_blocks = [components_from_cuts(tree, cm) for cm in cuts]
        ok = True
        for blocks in char_blocks:
            if not check_partition(tree.n, blocks):
                ok = False
                break
        if ok:
            good.append((vidx, char_blocks))
    for vidx, char_blocks in good:
        if patching_fast(tree.n, tree, char_blocks):
            return "patching", vidx, char_blocks
    if not staged:
        return None, None, None
    for vidx, char_blocks in good:
        if dekker_fast(tree.n, char_blocks):
            return "dekker", vidx, char_blocks
    for vidx, char_blocks in good:
        if hybrid_fast(tree.n, tree, char_blocks):
            return "hybrid-dekker", vidx, char_blocks
    return None, None, None
#!/usr/bin/env python3
"""canon.py — canonical shape-tuple from a tree adjacency (centroid bijection,
mirroring replay_core.shape_stream / rooted_shapes_cached exactly).

Representation: ut = ("E", A, B)  (n even, centroid edge, |A|=|B|=n/2)
              ut = ("V", A, B, C) (centroid vertex, parts ordered by
                                   (size, rank), rank = index in the
                                   repr-sorted rooted_shapes_cached list)
Rooted parts: leaf = (); node = (c1, c2): children ordered by (size, rank) —
equal sizes ordered by rank (= repr order, matching rooted_shapes_cached's
index order for a==b pairs).

Hot-path discipline: NO repr() and NO tuple-comparison on nested shapes —
_RANK maps every rooted form (up to _RANK_MAX) to its canonical index once.
"""

_RANK = {}
_RANK_MAX = 13


def init_ranks():
    for n in range(1, _RANK_MAX + 1):
        for idx, form in enumerate(rooted_shapes_cached(n)):
            _RANK[form] = idx


def _rooted_form(adj, u, p):
    """(leaf_count, canonical rooted tuple) of the component containing u when
    edge (u,p) is cut, rooted at u."""
    kids = []
    for w in adj[u]:
        if w != p:
            kids.append(_rooted_form(adj, w, u))
    if not kids:
        return (1, ())
    (sa, fa), (sb, fb) = kids[0], kids[1]
    if sa != sb:
        return (sa + sb, (fa, fb) if sa < sb else (fb, fa))
    return (sa + sb, (fa, fb) if _RANK[fa] <= _RANK[fb] else (fb, fa))


def _subtree_leaf_counts(adj, root, N):
    size = [0] * N
    order = []
    par = [-1] * N
    seen = [False] * N
    seen[root] = True
    stk = [root]
    while stk:
        u = stk.pop()
        order.append(u)
        for w in adj[u]:
            if not seen[w]:
                seen[w] = True
                par[w] = u
                stk.append(w)
    for u in reversed(order):
        s = 1 if len(adj[u]) == 1 else 0
        for w in adj[u]:
            if par[w] == u:
                s += size[w]
        size[u] = s
    return size, par, order


def canon_shape(adj, n, strict=False):
    """Canonical shape tuple of the unrooted binary tree `adj` with n leaves."""
    if not _RANK:
        init_ranks()
    N = len(adj)
    root = 0
    size, par, order = _subtree_leaf_counts(adj, root, N)
    assert size[root] == n
    cap = n // 2 - 1 if n % 2 == 0 else n // 2
    if n % 2 == 0:
        for v in range(1, N):
            p = par[v]
            if size[v] == n // 2 and p != -1:
                _, A = _rooted_form(adj, v, p)
                _, B = _rooted_form(adj, p, v)
                return ("E", A, B) if _RANK[A] <= _RANK[B] else ("E", B, A)
    best_v = -1
    best_max = None
    bmaps = None
    for v in range(N):
        mx = 0
        brs = []
        for w in adj[v]:
            if par[w] == v:
                s = size[w]
            elif w == par[v]:
                s = n - size[v]
            else:
                continue
            brs.append((w, s))
            if s > mx:
                mx = s
        if mx > cap:
            continue
        if best_max is None or mx < best_max:
            best_max = mx
            best_v = v
            bmaps = brs
    if best_v == -1:
        raise ValueError("no centroid vertex found (n=%d)" % n)
    if strict:
        ties = 0
        for v in range(N):
            mx = 0
            for w in adj[v]:
                if par[w] == v:
                    s = size[w]
                elif w == par[v]:
                    s = n - size[v]
                else:
                    continue
                if s > mx:
                    mx = s
            if mx <= cap and mx == best_max:
                ties += 1
        if ties != 1:
            raise ValueError("centroid not unique for n=%d" % n)
    v = best_v
    parts = []
    for w, _s in bmaps:
        s, f = _rooted_form(adj, w, v)
        parts.append((s, f))
    assert len(parts) == 3
    parts.sort(key=lambda t: (t[0], _RANK[t[1]]))
    (s1, A), (s2, B), (s3, C) = parts
    if strict:
        assert s1 <= s2 <= s3 and s3 <= cap and s1 + s2 + s3 == n
    return ("V", A, B, C)


def prune_leaf(adj, x):
    """Remove leaf x and suppress its (now degree-2) parent p; relabel the
    surviving vertices in ascending-id order (leaves stay 0..n-2, aligned with
    the arithmetic label shift). Returns (new_adj, p, (a, b))."""
    N = len(adj)
    p = adj[x][0]
    others = [w for w in adj[p] if w != x]
    a, b = others
    remap = [-1] * N
    j = 0
    for u in range(N):
        if u != x and u != p:
            remap[u] = j
            j += 1
    new = [[] for _ in range(j)]
    for u in range(N):
        ru = remap[u]
        if ru < 0:
            continue
        row = new[ru]
        for w in adj[u]:
            rw = remap[w]
            if rw >= 0:
                row.append(rw)
    ia, ib = remap[a], remap[b]
    new[ia].append(ib)
    new[ib].append(ia)
    return new, p, (a, b)

# ==============================================================================
# Embedded hard-shape witness table: for the ~1% of shapes whose certification
# needs more than the first eight deterministic coloring variants, the captured
# cut assignment (construction INPUT) and the route that certified it in the
# campaign/replay engines. Every witness is RE-VERIFIED FROM SCRATCH here
# (partition invariants + the recorded route + full cascade); nothing trusted.
# ==============================================================================
import base64 as _b64
import itertools as _it
import json as _json
import sys as _sys
import time as _time
import zlib as _zlib

_HARD = _json.loads(_zlib.decompress(_b64.b64decode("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")).decode())
_HARD_MAP = {}
for _n, _rows in _HARD.items():
    _m = {}
    _i = -1
    for _row in _rows:
        _i += _row[0] + 1
        _m[_i] = (_row[1], _row[2])
    _HARD_MAP[int(_n)] = _m
EXPECTED = {int(_k): _v for _k, _v in {"19": 5098, "20": 11020, "21": 23846, "22": 52233, "23": 114796, "24": 254371, "25": 565734}.items()}

_RICH_CAP = 400
_CLOSE_CAP = 10

# Patching certificates captured in-run, per class (keys: canonical shape
# tuples; values: (char blocks over that shape's leaf labels, successful seed)).
_CERTS = {}


def _seeds_of(char_blocks):
    """Exact replication of patching_fast's seed construction."""
    seeds = []
    for blocks in char_blocks:
        big = [b for b in blocks if b & (b - 1)]
        if len(big) >= 2:
            b0, b1 = big[0], big[1]
            l0 = b0 & -b0
            r0 = b0 ^ l0
            l1 = r0 & -r0
            l2 = b1 & -b1
            r1 = b1 ^ l2
            l3 = r1 & -r1
            seeds.append(l0 | l1 | l2 | l3)
            bs = sorted(big, key=lambda b: (-b.bit_count(), b))
            if (bs[0], bs[1]) != (b0, b1):
                c0, c1 = bs[0], bs[1]
                m0 = c0 & -c0
                n0 = c0 ^ m0
                m1 = n0 & -n0
                m2 = c1 & -c1
                n1 = c1 ^ m2
                m3 = n1 & -n1
                s2 = m0 | m1 | m2 | m3
                if s2 not in seeds:
                    seeds.append(s2)
    return seeds


def _biggest_first(chars):
    return sorted(range(len(chars)), key=lambda b: (-chars[b].bit_count(), b))


def _induce(n, tree, certmap):
    """Phase 0: inductive leaf-insertion route. Prune leaf 0, look up the
    predecessor's in-run-verified patching certificate, extend it with leaf 0
    (one block per character), verify partition + seed inheritance + the new
    leaf's attachment step exactly. Returns (blocks, seed) or None."""
    adj2, _p, _ab = prune_leaf(tree.adj, 0)
    ut2 = canon_shape(adj2, n - 1)
    ent = certmap.get(ut2)
    if ent is None:
        return None
    C, sstar = ent
    nc = len(C)
    C2s = [[(b << 1) for b in chars] for chars in C]
    att = attach_geom(n, tree, 0)
    if att is None:
        return None
    A_L, A1, A2, B_L, B1, B2 = att
    cstar = -1
    for ci in range(nc):
        if sstar in _seeds_of([C[ci]]):
            cstar = ci
            break
    if cstar < 0:
        return None
    s_shift = sstar << 1
    Elig = []
    row = C2s[cstar]
    for bi in range(len(row)):
        orig = row[bi]
        row[bi] = orig | 1
        if s_shift in _seeds_of([row]):
            Elig.append(bi)
        row[bi] = orig
    if not Elig:
        return None
    PA = []
    PB = []
    for ci in range(nc):
        chars = C2s[ci]
        for bi in range(len(chars)):
            bx = chars[bi] | 1
            others = [b for b in chars if b != chars[bi] and (b & (b - 1))]
            if bx & B_L and any((b & A1) and (b & A2) for b in others):
                PA.append((ci, bi))
            if bx & A_L and any((b & B1) and (b & B2) for b in others):
                PB.append((ci, bi))
    if A2 != 0 and not PA:
        return None
    if B2 != 0 and not PB:
        return None
    for bi_star in Elig:
        pairsA = ((-1, -1),) if A2 == 0 else PA
        pairsB = ((-1, -1),) if B2 == 0 else PB
        for (ciA, biA) in pairsA:
            if ciA == cstar and biA != bi_star:
                continue
            for (ciB, biB) in pairsB:
                if ciB == cstar and biB != bi_star:
                    continue
                if ciA == ciB and biA != biB:
                    continue
                base = [_biggest_first(C2s[ci])[0] for ci in range(nc)]
                base[cstar] = bi_star
                if ciA >= 0:
                    base[ciA] = biA
                if ciB >= 0 and not (ciA == ciB and biA == biB):
                    base[ciB] = biB
                C2 = [list(chars) for chars in C2s]
                for ci in range(nc):
                    C2[ci][base[ci]] |= 1
                if not all(check_partition(n, blocks) for blocks in C2):
                    continue
                if attach_last(n, tree, C2, 0):
                    return C2, s_shift
    return None


def _replay_shape(n, tree, k, i, ut):
    # phase 0: inductive leaf-insertion route (predecessor certified in-run)
    if n > 19:
        certmap = _CERTS.get(n - 1)
        if certmap is not None:
            r = _induce(n, tree, certmap)
            if r is not None:
                return "patching-ind", r[0], r[1]
    # phase 1: first 8 deterministic variants, patching only
    gen = color_variants_lazy(tree, k)
    valid = []
    for v in _it.islice(gen, 8):
        cbs = [components_from_cuts(tree, cm) for cm in v]
        if all(check_partition(n, b) for b in cbs):
            valid.append((v, cbs))
            so = []
            if patching_fast(n, tree, cbs, seed_out=so):
                return "patching", cbs, (so[0] if so else None)
    # phase 2: embedded witness (re-verified from scratch, full cascade)
    hm = _HARD_MAP.get(n)
    if hm is not None and i in hm:
        cuts, rcode = hm[i]
        cbs = [components_from_cuts(tree, cm) for cm in cuts]
        if all(check_partition(n, b) for b in cbs):
            order = [rcode] + [c for c in range(3) if c != rcode]
            for c in order:
                if c == 0:
                    so = []
                    if patching_fast(n, tree, cbs, seed_out=so):
                        return "patching", cbs, (so[0] if so else None)
                elif c == 1 and dekker_fast(n, cbs):
                    return "dekker", None, None
                elif c == 2 and hybrid_fast(n, tree, cbs):
                    return "hybrid-dekker", None, None
    # phase 3: rich deterministic continuation, patching only (capped)
    tried = 0
    for v in gen:
        if tried >= _RICH_CAP:
            break
        tried += 1
        cbs = [components_from_cuts(tree, cm) for cm in v]
        if all(check_partition(n, b) for b in cbs):
            valid.append((v, cbs))
            so = []
            if patching_fast(n, tree, cbs, seed_out=so):
                return "patching", cbs, (so[0] if so else None)
    # phase 4: closure routes over the first _CLOSE_CAP valid candidates
    for v, cbs in valid[:_CLOSE_CAP]:
        if dekker_fast(n, cbs):
            return "dekker", None, None
    for v, cbs in valid[:_CLOSE_CAP]:
        if hybrid_fast(n, tree, cbs):
            return "hybrid-dekker", None, None
    return None, None, None


def _run_class(n):
    k = -(-(n - 3) // 5)
    expected = EXPECTED[n]
    cnt = 0
    routes = {}
    t0 = _time.time()
    certmap = _CERTS.setdefault(n, {}) if n < 25 else None
    for i, ut in enumerate(shape_stream(n)):
        tree = Tree(ut, n)
        route, blocks, seed = _replay_shape(n, tree, k, i, ut)
        if route is None:
            raise RuntimeError("shape n=%d i=%d uncertifiable by replay" % (n, i))
        if certmap is not None and blocks is not None and seed is not None:
            certmap[ut] = (tuple(tuple(chars) for chars in blocks), seed)
        routes[route] = routes.get(route, 0) + 1
        cnt += 1
        if cnt % 50000 == 0:
            print("  replay n=%d: %d/%d (%.0fs) %s" % (n, cnt, expected,
                  _time.time() - t0, routes), file=_sys.stderr)
    if cnt != expected:
        raise RuntimeError("n=%d: enumerated %d != expected %d" % (n, cnt, expected))
    return cnt, routes, _time.time() - t0


def main():
    n_hi = int(_sys.argv[1]) if len(_sys.argv[1:]) else 25
    n_lo = int(_sys.argv[2]) if len(_sys.argv[2:]) else 19
    assert n_hi >= n_lo
    total0 = _time.time()
    for n in range(n_lo, n_hi + 1):
        cnt, routes, el = _run_class(n)
        print("n=%d: CERTIFIED %d/%d routes=%s (%.1fs)" % (n, cnt, EXPECTED[n],
              routes, el), file=_sys.stderr)
    print("TOTAL [19,%d]: %.1fs" % (n_hi, _time.time() - total0), file=_sys.stderr)
    import json as _j
    print(_j.dumps({"interval": [str(n_hi), str(n_hi)]}))


main()
