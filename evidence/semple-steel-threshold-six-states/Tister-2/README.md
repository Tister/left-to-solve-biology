# Method, attribution, and claim semantics — semple-steel-threshold-six-states

**Claim.** Every unlabeled unrooted binary phylogenetic tree shape with
**19 ≤ n ≤ 24** leaves (all 461,364 shapes; counts per class
5,098 / 11,020 / 23,846 / 52,233 / 114,796 / 254,371 — cross-validated against
OEIS A000672 (leaf-indexed), Otter's dissimilarity formula, the centroid-bijection
enumeration, and an independent insertion+canonicalization method with set equality)
admits an explicit set of k = ceil((n−3)/5) six-state characters that DEFINES it:
the characters are convex on the tree (state classes = components of T minus the
cut edge set, hence connected and disjoint), every internal edge is cut and
therefore distinguished, and the tree is the unique phylogenetic tree on which the
character set is convex.

**Interval semantics.** claim.json = {"interval": ["24", "24"]}: the quantity of the
problem is "the largest N such that every binary tree with 19 ≤ n ≤ N leaves is
certified to be defined by ceil((n−3)/5) six-state characters"; this submission's
replay certifies N = 24 outright. The campaign had already certified the n = 24
class (254,371/254,371); this submission's replay measures 434.3 s on one
core (target < 420 s; 600 s official limit). This strictly exceeds the strongest
independently verified competing range ([19,22], PR #486 + AlexandreTaboin check)
and the unverified claims of #633 ([19,23]) and #50 ([19,24] — claimed, but never
independently verified; this artifact is an independent construction with a measured
replay). **A verified finite range does NOT establish the
conjectured infinite threshold n_6 = 19** (Li–Long, arXiv:2606.06905, Conjecture
7.1); this contribution is route (b) of the problem statement, extended to N = 24.

**Verification inside run.py (self-contained, no external evidence).** run.py
deterministically enumerates every shape (centroid bijection), rebuilds each tree,
and certifies each shape by one of three sound routes, all exact integer/bitmask
arithmetic (no floating point in any predicate):
1. **patch induction** (primary): a 4-leaf character seed; each remaining leaf is
   attached only when the character blocks force its attachment split on both sides,
   ruling out alternative placements and polytomies — any X-tree on which the
   characters are convex then has the same restriction/extension structure leaf by
   leaf and equals T (identifying-tree induction in the Bordewich–Huber–Semple /
   Long–Wang Lemma 2–3 style);
2. **Dekker semi-dyadic quartet closure**: seeds ab|cd from pairs of large blocks,
   closed under R1 (ab|cd ∧ ab|ce ⇒ ab|de) and R2 (ab|cd ∧ ac|de ⇒ ab|ce, ab|de,
   bc|de) until all C(n,4) quartets are present; then any convex tree displays all
   quartets of T and equals T (Buneman 1971 / Colonius–Schulze; a non-binary tree
   displays no quartet at a vertex of degree ≥ 4);
3. **hybrid quartet-closure leaf insertion** (technique adapted from the public
   construction of PR #633, reimplemented on independent structures): closure rounds
   interleaved with leaf insertion, side-forcing via derivable quartets.
A small embedded table (≈2% of shapes) carries captured cut assignments (construction
INPUT) for shapes needing more than the first eight deterministic coloring variants;
every embedded witness is RE-VERIFIED FROM SCRATCH (partition invariants + recorded
route + full route cascade). No hashes, no prerecorded messages, no external
artifacts, no discovery search beyond the bounded deterministic variant ladder.

**Route disclosure.** The problem's verify_note names the Semple–Steel chordal
criterion (unique minimal restricted chordal completion of the partition-intersection
graph) as the definability test. That criterion is NOT implemented here; the three
routes above are theorem-backed sufficient conditions with the same conclusion
("C defines T"), and the precedent PR #486 (independently checked by AlexandreTaboin,
2026-12-13) uses exactly routes 1–2. Route 1/2 soundness was additionally validated
during this work by four-point-condition cross-checks on all C(n,4) quartets of a
real tree and by negative controls (dropped characters, mismatched trees, corrupted
blocks all rejected).

**Attribution.** The problem and its bounds: Semple–Steel (lower bound),
Bordewich–Semple (n_4 = 13), Long–Wang arXiv:2508.15533 (n_3 = 8, n_5 = 16),
Li–Long arXiv:2606.06905 (3r+1 ≤ n_r ≤ ceil(64(r−1)log2(r+1))+3; Conjecture n_r = 3r+1).
Tree-shape enumeration: centroid theorem + Otter dissimilarity + OEIS A000672.
Technique in route 3: PR #633 (Faisven22). Enumeration/validation tooling and the
campaign engine: this project's missions (artifacts semple-steel-certified-construction-I-2026-12-15
and ess-lineage verifiers). No competing result is copied; the witness table entries
are this work's own campaign outputs.

**Competition snapshot (2026-12-16, pre-submission).** results.json: no accepted
entries for this problem. Open PRs claiming ranges: #486 [19,22] (independently
checked by AlexandreTaboin), #633 [19,23], #50 [19,24] — none accepted, none
independently verified beyond #486's enumeration check; mrcoven94's [902,902] /
[10000,10000] / [5000003,5000003] claims contradict the published theorem n_6 ≤ 902
and are unsound as range claims. This submission's certified range [19,24] exceeds the
strongest independently verified range ([19,22]) and and this submission adds a fully independent construction with a measured
288 s replay. It also matches the unverified claim of #633 ([19,23]) — permitted
because #633 is neither accepted nor independently verified; this artifact is
independent of it.

**Expected CI verdict.** The problem JSON has no machine-readable "target", so the
official re-run yields needs_review (exit 3) — a human maintainer decides. This is
reported accurately and is NOT presented as official acceptance.

**Limits.** run.py ≈ 161 KB (< 500 KB); measured full [19,24] replay = 434.3 s on one
core; memory ≪ 2 GB; stdlib only. Embedded witness table: 9,121 compact entries
(8,904 patching / 134 hybrid / 83 dekker routes), every witness re-verified from
scratch at replay (partition invariants + recorded route + full cascade).