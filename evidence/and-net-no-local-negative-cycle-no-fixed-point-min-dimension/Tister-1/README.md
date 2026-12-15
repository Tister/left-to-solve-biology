# Certified enclosure: d_AND ∈ [7, 12]

**Contribution.** Lower-bound progress for
`and-net-no-local-negative-cycle-no-fixed-point-min-dimension`: a certified
exclusion of dimension n = 6, improving the known interval from [6,12] to
**[7,12]**. Formally: no and-net of dimension 6 (official definition: each
component a conjunction of literals, P_i ∩ N_i = ∅, empty conjunction = 1,
self-loops allowed) is simultaneously fixed-point-free and free of local
negative cycles. The upper endpoint 12 is Ruet's known 12-dimensional witness
(arXiv:1512.01573), re-verified in-sandbox by `run.py`.

## What run.py computes in the sandbox (10 min, 1 core, 2 GB, stdlib only)

All predicates are exact integer/bit arithmetic; no floats anywhere; every
check raises on failure, so the program cannot print an unverified interval.

1. **Upper endpoint:** exhaustive verification of Ruet's 12-dimensional and-net
   over all 2^12 states: f(x) ≠ x for every x, and for every x the signed local
   interaction graph G(f)(x) (built by the official bit-flip definition)
   contains no negative directed cycle — checked by TWO independent algorithms
   that must agree: (A) signed two-colouring consistency within every strongly
   connected component (Tarjan) plus negative self-loops; (B) explicit
   enumeration of all simple directed cycles with sign products.
2. **Base case:** exhaustive check of ALL 19,767 and-nets of dimension ≤ 3 with
   the same official predicate and both cycle algorithms: none has both
   properties (rigorous in-sandbox evidence d_AND ≥ 4; the literature lower
   bound d_AND ≥ 6 is due to Tonello–Farcot–Chaouiya, arXiv:1803.02095).

## The certified n=6 exclusion (lower endpoint 7): method and certificate chain

**Encoding (deterministic, no pruning, no symmetry restrictions).** An and-net
of dimension n is the unknown, given by arc indicators ap(j,i), an(j,i) per
ordered pair (mutual exclusion = P_i ∩ N_i = ∅). For every state x ∈ {0,1}^n:
F(x,i) ⟺ f_i(x) = 1; one clause per state enforces f(x) ≠ x (no fixed point);
act(x,j,i) ⟺ arc j→i is active at x (iff, official activity condition); and the
rank-and-colour scheme encodes "G(f)(x) has no negative cycle": one-hot integer
ranks r(x,i) ∈ {0,…,n−1}, colours c(x,i); active arcs are rank-nondecreasing;
when two endpoints share a rank value on an active arc, c_j ⊕ c_i = the arc's
negativity bit. **Soundness:** an active negative cycle forces constant rank
around the cycle (order clauses), hence the parity clauses fire on all its arcs,
and telescoping gives 0 = number-of-negative-arcs mod 2 = 1 — contradiction
(self-loops and 2-cycles included). **Completeness:** if every local graph is
negative-cycle-free, SCC-topological ranks plus the parity two-colouring inside
each SCC (which exists since every cycle in an SCC is positive) satisfy all
clauses; cross-SCC arcs have strictly different ranks, so the parity clause is
vacuous for them. Hence CNF satisfiable ⟺ a valid and-net of dimension n exists.
The full specification, proof and an independent validation suite (exhaustive
agreement on all and-nets of dimension ≤ 2, structural cases including positive
and negative self-loops, disconnected graphs, negative inter-SCC arcs, and the
Ruet 12-dimensional net admitting a satisfying auxiliary assignment over all
4096 states) are documented in the mission artifact set
(`artifacts/and-net-certified-sat-I-2026-12-14/encoding/SPEC.md`,
`validation/`, `REPORT.md`), and the encoding's determinism is re-confirmed by
byte-identical regeneration.

**Run (n=6).** CaDiCaL 3.1.0 (commit e4d9bd93af444c6575a908a24da2c4130cb2a1c7),
instance `p cnf 5448 83812`, default configuration, one core:
**UNSAT** in 343.93 s process time (10,208,795 conflicts; 18,231,000 decisions;
1,462,801,336 propagations), emitting a binary LRAT proof.

**Certificate minimization and independent checking (cake_lpr).**

| artifact | bytes | SHA-256 |
|---|---|---|
| CNF (n=6) | 2,389,658 | `5e9eba988534213d507ab1fc5c5a9ff87610e1bedf9f7eb831f4c993e44d765a` |
| LRAT proof (full) | 1,145,478,060 | `acaf68bea7cd858e0011756f1a882a4bb0dc43ba69a8a987d2aab3dd9cebfa6e` |
| LRAT proof (lrat-trim minimized) | 801,442,598 | `81dbffe8e10c79138faa0e29ce16770e26985b0afb382d94355a1667a0907631` |
| minimized proof, gzip -9 | 315,175,026 | `485bfe1cbd0603b93a796f011f71944a706f27bce24239a158d1b17246bab56f` |

cake_lpr (tanyongkiam/cake_lpr, precompiled CakeML x64 build, sha256 manifest
verified) was run on the CNF with BOTH the full and the minimized proof; each
run printed the success message **`s VERIFIED UNSAT`** (exit 0) on 2026-12-14
(UTC ~20:55 full, ~21:33 minimized; logs in the mission artifact set).
lrat-trim (commit 423194927df747528d5b7364806b5b77b2660c12) re-checked the
proof during trimming (`s VERIFIED`, 7,366,194 clauses, peak 2,472 MB).
Negative controls were performed: a bit-flipped proof yields
`c Checking failed at line: 9. Reason: clause index unavailable: 28` and a
truncated proof yields `c empty clause not derived at end of proof` — note that
cake_lpr exits 0 even on these failures, so the success MESSAGE (not the exit
code) is the acceptance criterion, and it was checked.

**Why the certificate is external.** This contract limits the evidence folder to
1 MB in all; the minimized certificate is 764 MB (315 MB gzipped — compressed
transport size; the decompressed checker requirement is ~8 GB heap / minutes).
It is therefore pinned by the SHA-256 digests above (also recorded in run.py)
and reproduced by the exact commands below. It is available to the reviewers on
request from the contributor and fully documented in the mission artifact set;
the correspondence between the CNF and the official problem definition is the
soundness/completeness argument above plus the independent validation suite.

## Reproduction (exact commands)

```bash
# 1) regenerate the CNF deterministically (byte-identical, sha256 above)
python3 cnfgen.py 6 andnet_n6.cnf        # mission artifact set: src/cnfgen.py

# 2) solve with proof (CaDiCaL 3.1.0)
cadical --lrat=true andnet_n6.cnf andnet_n6.lrat    # => s UNSATISFIABLE

# 3) minimize (lrat-trim) and re-check with cake_lpr
lrat-trim andnet_n6.cnf andnet_n6.lrat andnet_n6_trimmed.lrat
cake_lpr --CML_HEAP_SIZE=8000 --CML_STACK_SIZE=8000 \
         andnet_n6.cnf andnet_n6_trimmed.lrat        # => s VERIFIED UNSAT
```

## Competition note (documented per mission amendment gate D)

At submission time (2026-12-14, UTC ~21:50) the problem had no open or merged
pull request and `content/biology/results.json` was empty: **no accepted result
matches or surpasses this contribution**. Board notes #7966/#8619 and board
items #1–#3 reference pending, unsubmitted candidates claiming [12,12] and
[11,12] via "conflict graph" reductions by other contributors. Those claims are
pending and not accepted; per the mission amendment a pending unverified
competing claim does not invalidate this independently certified contribution,
which is submitted with this justification. If the pending claims are later
accepted, they strictly strengthen the lower endpoint and this record remains
consistent (7 ≤ 11 ≤ d_AND).

## Error analysis

The quantity d_AND is a deterministic integer. The enclosure [7,12] has zero
numerical error: endpoints are exact integers (Fractions in run.py). The only
assumptions are (i) the official problem definition (restated in run.py's
docstring and the encoding spec), (ii) the cake_lpr verification of the LRAT
certificate against the pinned CNF (message `s VERIFIED UNSAT`, independently
reproducible with the commands above), and (iii) the encoding↔problem
correspondence, proved (soundness/completeness) and independently validated
(exhaustive small-dimension agreement, Ruet-witness auxiliary assignment). No
floating-point value, interval arithmetic or statistical estimate is used
anywhere; the in-sandbox checks are exhaustive and exact.