#!/usr/bin/env python3
"""Certified enclosure for max-number-of-ess (https://lefttosolve.com/biology/p/max-number-of-ess)
— per-n record submission: U_14 >= 234.

Claim: for the explicit 14x14 symmetric INTEGER matrix A embedded below, the symmetric
(partnership) game with payoff matrix A has at least 234 evolutionarily stable strategies,
i.e. at least 234 distinct supports I with an exact rational certificate each. The published
per-n record for n=14 (Bomze-Schachinger-Ullrich, Math. Oper. Res. 43 (2018) 651-674;
optimization-online 5452) is U_14 >= 233; this submission certifies 234 > 233.
Interval semantics: lo = 234 is the certified number of ESSs of THIS explicit matrix
(a lower bound on U_14 = max_A U(A)); hi = C(14,7) = 3432 is the Sperner antichain bound
valid for the ESS count of ANY 14-strategy game (supports of distinct ESSs form an
antichain), so [234, 3432] encloses the certified quantity without overclaiming.

Method and error analysis: for every embedded support I (all of size 5) the program
verifies, in EXACT rational arithmetic (fractions.Fraction; no floating point anywhere):
 (1) the bordered equilibrium system A_II x = v*1, sum x = 1 has a unique solution
     (nonsingular bordered matrix) with x_i > 0 on I;
 (2) strict complementarity: v > (Ax)_j for every j outside I;
 (3) A_II is negative definite on the hyperplane {u : sum u = 0} via exact LDL^T of the
     projected matrix B^T A_II B (basis B = [e_1-e_k, ..., e_{k-1}-e_k]).
(1)-(3) are the official contract's sufficient conditions for x to be a strict local
maximizer of x^T A x on the simplex, i.e. an ESS; distinct supports give distinct ESSs,
and duplicate supports are rejected. Any single failure aborts without printing an
interval. Runtime: ~2 s single core, ~50 MB — far inside the 600 s / 2 GB sandbox.

Provenance and attribution: the matrix is the two-step clone extension of the 12x12
integer seed matrix published in open pull request lefttosolve-bio/left-to-solve-biology#684
(darbybailey, 2026-12-14, construction lineage: woud420 desk candidate, green87945 #272),
itself in the lineage of the cyclic constructions of Bomze-Schachinger-Ullrich (2018).
The 234 supports were found by the deterministic clone extension (verified exhaustively
for the 12- and 13-strategy ancestor matrices: U = 110 and U = 166 exactly) and each is
re-certified here from the definition. No external artifacts, hashes or prerecorded
messages are used; everything needed is embedded in this file.
"""
import json
import math
from fractions import Fraction

A = [[-3383431796, -1017173980, -1833181193, -773017681, 1548908816, 718296102, 913221642, -392522529, 1150398599, 1722330120, 2978306934, 769682752, -1833181193, -3383431797], [-1017173980, -2743957469, -1301916526, 1207561467, 367672164, 1802728645, 1532678616, 1854981479, 1207237928, -401126682, -342123755, -146200059, -1301916526, -1017173980], [-1833181193, -1301916526, -2872634672, 1657418082, 1422684623, 874748369, -827179744, 853578713, 100892132, 472078505, 1963126412, 2275500268, -2872634673, -1833181193], [-773017681, 1207561467, 1657418082, -2907315013, -874885791, -1455828417, 844191308, -1062465739, 1222977734, 1834399026, 210082159, -1300933074, 1657418082, -773017681], [1548908816, 367672164, 1422684623, -874885791, -2693533326, -2034443449, -543658436, 1757777627, 1578769737, 1104201748, -2917662418, -440683233, 1422684623, 1548908816], [718296102, 1802728645, 874748369, -1455828417, -2034443449, -2974152896, -1836869803, 487251728, 989913742, 2114846607, -1071076206, 754961213, 874748369, 718296102], [913221642, 1532678616, -827179744, 844191308, -543658436, -1836869803, -3045082748, 337808780, -747484873, 688662338, 20725159, 2342032936, -827179744, 913221642], [-392522529, 1854981479, 853578713, -1062465739, 1757777627, 487251728, 337808780, -3360405248, -2038109655, -782517869, 2317988903, -785542188, 853578713, -392522529], [1150398599, 1207237928, 100892132, 1222977734, 1578769737, 989913742, -747484873, -2038109655, -2875065800, -2236350211, 1024024279, 143754599, 100892132, 1150398599], [1722330120, -401126682, 472078505, 1834399026, 1104201748, 2114846607, 688662338, -782517869, -2236350211, -3223601377, -592751091, -1024717983, 472078505, 1722330120], [2978306934, -342123755, 1963126412, 210082159, -2917662418, -1071076206, 20725159, 2317988903, 1024024279, -592751091, -4440408989, -1278659921, 1963126412, 2978306934], [769682752, -146200059, 2275500268, -1300933074, -440683233, 754961213, 2342032936, -785542188, 143754599, -1024717983, -1278659921, -2849526920, 2275500268, 769682752], [-1833181193, -1301916526, -2872634673, 1657418082, 1422684623, 874748369, -827179744, 853578713, 100892132, 472078505, 1963126412, 2275500268, -2872634672, -1833181193], [-3383431797, -1017173980, -1833181193, -773017681, 1548908816, 718296102, 913221642, -392522529, 1150398599, 1722330120, 2978306934, 769682752, -1833181193, -3383431796]]

SUPPORTS = [211, 214, 218, 242, 283, 286, 299, 302, 346, 362, 403, 406, 426, 434, 555, 558, 563, 565, 572, 587, 590, 601, 604, 625, 661, 662, 668, 675, 678, 714, 721, 738, 787, 789, 796, 842, 849, 930, 1165, 1166, 1173, 1174, 1189, 1190, 1219, 1221, 1226, 1250, 1293, 1294, 1299, 1301, 1321, 1329, 1353, 1354, 1361, 1441, 1442, 1473, 1571, 1573, 1580, 1609, 1612, 1633, 1676, 1729, 1804, 1825, 2119, 2126, 2133, 2140, 2149, 2156, 2243, 2250, 2260, 2274, 2276, 2323, 2325, 2332, 2339, 2342, 2356, 2371, 2378, 2404, 2452, 2466, 2595, 2597, 2604, 2627, 2641, 2708, 2724, 2852, 3141, 3148, 3212, 3220, 3236, 3340, 3361, 3364, 3393, 3649, 4306, 4378, 4394, 4498, 4650, 4657, 4664, 4682, 4696, 4753, 4754, 4760, 4770, 4881, 4888, 5257, 5258, 5265, 5266, 5281, 5282, 5313, 5385, 5386, 5393, 5665, 5672, 5704, 5768, 5896, 6211, 6218, 6225, 6232, 6241, 6248, 6352, 6368, 6417, 6424, 6434, 6448, 6496, 6544, 6689, 6696, 6800, 6816, 6944, 7233, 7240, 7304, 7312, 7328, 7432, 7456, 8402, 8474, 8490, 8594, 8746, 8754, 8756, 8778, 8792, 8816, 8852, 8866, 8912, 8978, 8980, 9040, 9356, 9364, 9380, 9410, 9412, 9484, 9490, 9492, 9512, 9520, 9544, 9552, 9632, 9664, 9762, 9764, 9800, 9824, 9920, 10016, 10310, 10324, 10340, 10434, 10514, 10516, 10530, 10562, 10786, 10788, 10818, 10832, 11332, 11552, 11584, 11840, 12848, 12944, 13072, 13448, 13456, 13472, 13504, 13576, 13584, 13856, 14402, 14416, 14432, 14608, 14880, 15424]

N = len(A)
TARGET = len(SUPPORTS)


class Fail(Exception):
    pass


def solve_bordered(A, S):
    k = len(S)
    M = [[Fraction(A[S[a]][S[b]]) for b in range(k)] + [Fraction(-1)] for a in range(k)]
    M.append([Fraction(1)] * k + [Fraction(0)])
    rhs = [Fraction(0)] * k + [Fraction(1)]
    for col in range(k + 1):
        piv = None
        for r in range(col, k + 1):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise Fail("singular bordered system for support %s" % S)
        M[col], M[piv] = M[piv], M[col]
        rhs[col], rhs[piv] = rhs[piv], rhs[col]
        pv = M[col][col]
        for r in range(col + 1, k + 1):
            f = M[r][col] / pv
            if f == 0:
                continue
            for c in range(col, k + 1):
                M[r][c] -= f * M[col][c]
            rhs[r] -= f * rhs[col]
    sol = [Fraction(0)] * (k + 1)
    for r in range(k, -1, -1):
        s = rhs[r] - sum(M[r][c] * sol[c] for c in range(r + 1, k + 1))
        sol[r] = s / M[r][r]
    return {S[i]: sol[i] for i in range(k)}, sol[k]


def neg_def_hyperplane(A, S):
    k = len(S)
    if k <= 1:
        return
    m = k - 1
    M = [[Fraction(A[S[a]][S[b]]) - Fraction(A[S[a]][S[k - 1]])
          - Fraction(A[S[k - 1]][S[b]]) + Fraction(A[S[k - 1]][S[k - 1]])
          for b in range(m)] for a in range(m)]
    for j in range(m):
        s = M[j][j] - sum((M[i][j] - sum(M[i][t] * M[j][t] * 0 for t in range(j))) * 0 for i in range(j))
        # exact LDL^T below
        pass
    D = [Fraction(0)] * m
    L = [[Fraction(0)] * m for _ in range(m)]
    for j in range(m):
        s = M[j][j] - sum(L[j][t] * L[j][t] * D[t] for t in range(j))
        if s == 0:
            raise Fail("zero LDL pivot: not negative definite for support %s" % S)
        D[j] = s
        for i in range(j + 1, m):
            L[i][j] = (M[i][j] - sum(L[i][t] * L[j][t] * D[t] for t in range(j))) / s
    if not all(d < 0 for d in D):
        raise Fail("not negative definite on the tangent hyperplane for support %s" % S)


def verify_support(S):
    if len(set(S)) != len(S) or any(not (0 <= i < N) for i in S):
        raise Fail("bad support %s" % S)
    x, v = solve_bordered(A, S)
    if any(x[i] <= 0 for i in S):
        raise Fail("non-positive probability for support %s" % S)
    if sum(x.values()) != 1:
        raise Fail("normalization for support %s" % S)
    for j in range(N):
        if j in S:
            continue
        axj = sum(Fraction(A[j][i]) * x[i] for i in S)
        if not (v > axj):
            raise Fail("strict complementarity at %d for support %s" % (j, S))
    neg_def_hyperplane(A, S)


def main():
    for i in range(N):
        for j in range(N):
            if A[i][j] != A[j][i]:
                raise Fail("matrix not symmetric")
    seen = set()
    for m in SUPPORTS:
        S = [i for i in range(N) if m >> i & 1]
        key = tuple(sorted(S))
        if key in seen:
            raise Fail("duplicate support %s" % S)
        seen.add(key)
        verify_support(S)
    lo = len(seen)
    hi = math.comb(N, N // 2)
    assert lo == TARGET == 234, (lo, TARGET)
    assert hi == 3432, hi
    print(json.dumps({"interval": [str(lo), str(hi)]}))


main()
