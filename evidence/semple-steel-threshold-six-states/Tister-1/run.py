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
        # eadj masks
        eadj = [0] * m
        for i in range(m):
            u1, v1 = self.int_edges[i]
            for j in range(i + 1, m):
                u2, v2 = self.int_edges[j]
                if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                    eadj[i] |= 1 << j
                    eadj[j] |= 1 << i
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
        nbr = [None] * N
        side = {}

        def dfs(u, p):
            mask = (1 << u) if u < n else 0
            for w in adj[u]:
                if w != p:
                    cm = dfs(w, u)
                    side[(u, w)] = cm
                    mask |= cm
            return mask

        full = (1 << n) - 1
        assert dfs(self.root, -1) == full
        for (u, w), cm in list(side.items()):
            side[(w, u)] = full ^ cm
        for v in range(N):
            nbr[v] = [side[(v, w)] for w in adj[v]]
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
def patching_fast(n, tree, char_blocks, seeds_extra=False):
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
            return True
    return False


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

# ==============================================================================
# Embedded hard-shape witness table: for the ~2% of shapes whose certification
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
_ROUTES = ("patching", "dekker", "hybrid-dekker")


def _verify_route(n, tree, cbs, rcode):
    """Re-verify a witness from scratch: partition invariants + recorded route,
    then the full cascade as a safety net. Returns route name or None."""
    if not all(check_partition(n, b) for b in cbs):
        return None
    order = [rcode] + [c for c in range(3) if c != rcode]
    for c in order:
        if c == 0 and patching_fast(n, tree, cbs):
            return "patching"
        if c == 1 and dekker_fast(n, cbs):
            return "dekker"
        if c == 2 and hybrid_fast(n, tree, cbs):
            return "hybrid-dekker"
    return None


def _replay_shape(n, tree, k, i):
    # phase 1: first 8 deterministic variants, patching only
    gen = color_variants_lazy(tree, k)
    valid = []
    for v in _it.islice(gen, 8):
        cbs = [components_from_cuts(tree, cm) for cm in v]
        if all(check_partition(n, b) for b in cbs):
            valid.append((v, cbs))
            if patching_fast(n, tree, cbs):
                return "patching"
    # phase 2: embedded witness (re-verified from scratch)
    hm = _HARD_MAP.get(n)
    if hm is not None and i in hm:
        cuts, rcode = hm[i]
        r = _verify_route(n, tree, [components_from_cuts(tree, cm) for cm in cuts], rcode)
        if r is not None:
            return r
    # phase 3: rich deterministic continuation, patching only (capped)
    tried = 0
    for v in gen:
        if tried >= _RICH_CAP:
            break
        tried += 1
        cbs = [components_from_cuts(tree, cm) for cm in v]
        if all(check_partition(n, b) for b in cbs):
            valid.append((v, cbs))
            if patching_fast(n, tree, cbs):
                return "patching"
    # phase 4: closure routes over the first _CLOSE_CAP valid candidates
    for v, cbs in valid[:_CLOSE_CAP]:
        if dekker_fast(n, cbs):
            return "dekker"
    for v, cbs in valid[:_CLOSE_CAP]:
        if hybrid_fast(n, tree, cbs):
            return "hybrid-dekker"
    return None


def _run_class(n):
    k = -(-(n - 3) // 5)
    expected = EXPECTED[n]
    cnt = 0
    routes = {}
    t0 = _time.time()
    for i, ut in enumerate(shape_stream(n)):
        tree = Tree(ut, n)
        route = _replay_shape(n, tree, k, i)
        if route is None:
            raise RuntimeError("shape n=%d i=%d uncertifiable by replay" % (n, i))
        routes[route] = routes.get(route, 0) + 1
        cnt += 1
        if cnt % 50000 == 0:
            print("  replay n=%d: %d/%d (%.0fs) %s" % (n, cnt, expected,
                  _time.time() - t0, routes), file=_sys.stderr)
    if cnt != expected:
        raise RuntimeError("n=%d: enumerated %d != expected %d" % (n, cnt, expected))
    return cnt, routes, _time.time() - t0


def main():
    n_hi = int(_sys.argv[1]) if len(_sys.argv[1:]) else 23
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
