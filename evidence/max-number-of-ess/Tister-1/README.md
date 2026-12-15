# Method and error analysis — U_14 ≥ 234 for max-number-of-ess

**Claim.** The explicit 14×14 symmetric integer matrix A embedded in run.py admits at least
**234 evolutionarily stable strategies** (distinct supports, each certified by the official
contract's exact-rational conditions), improving the published per-n record **U_14 ≥ 233**
(Bomze–Schachinger–Ullrich, Math. Oper. Res. 43 (2018) 651–674; the maintained problem
statement lists the same 233). Interval ["234", "3432"]: lo is the certified ESS count of
this explicit matrix (a lower bound on U_14); hi = C(14,7) = 3432 is the Sperner antichain
bound valid for ANY 14-strategy game — the claim is the lower endpoint only.

**Construction (deterministic, attributed).** The matrix is the second step of a clone
extension applied to the 12×12 integer seed published in open PR lefttosolve-bio/
left-to-solve-biology#684 (darbybailey; lineage: woud420 desk candidate → green87945 #272 →
#684), itself in the cyclic-construction lineage of Bomze–Schachinger–Ullrich (2018).
Step 1 (#684): clone strategy 2 as a 13th strategy with the 2↔13 coupling weakened by 1;
the 56 supports containing strategy 2 transform into 56 supports containing the clone,
giving 110 + 56 = 166 at n = 13. Step 2 (this submission): the same clone operation on
strategy 0 of the 13×13 matrix yields 166 + 68 = 234 at n = 14 (strategy 0 occurs in 68 of
the 166 supports). The ancestor matrices were verified EXHAUSTIVELY by this mission's
independent verifier over all 2^12 − 1 and 2^13 − 1 supports: U = 110 and U = 166 exactly
(no additional ESSs), so the inherited support lists are complete for the ancestors.

**Verification (no floating point anywhere).** run.py re-verifies every one of the 234
supports from the definition in exact rational arithmetic (fractions.Fraction): bordered
equilibrium solve (uniqueness via nonsingularity), strict positivity, normalization, strict
off-support payoff inequalities (strict complementarity), and negative definiteness of
A_II on {Σu = 0} via exact LDL^T of the projected matrix. Duplicate supports are rejected.
Any failure raises before any output; the interval is printed only after all 234 pass.
This is a complete certificate: a reviewer (or the official sandbox) needs nothing beyond
run.py itself — no external artifacts, hashes, or prerecorded messages.

**Error analysis.** The computation is exact (integer matrix entries, rational arithmetic);
there is no numerical error to bound. The only mathematical inputs are (i) the contract's
sufficient ESS conditions (solved exactly per support) and (ii) the Sperner bound for the
upper endpoint. Runtime ≈ 0.13 s single core, ≈ 50 MB memory — three orders of magnitude
inside the 600 s / 2 GB / 1-core sandbox limits. Certificate size ≈ 10 KB (limit 500 KB).

**Competition status at submission preparation (2026-12-15 ~16:36 UTC).** results.json contains
no entry for this problem (no accepted competing result). Open, NOT independently verified desk
announcements claim higher n=14 counts: mrcoven94 announced "259 <= U_14 <= 1,492" (desk note
#10196, 2026-12-15T12:47Z; GitHub PR chain #899-#919, CI not run, no review comments) and
"112 <= U_12" (note #10280) / "167 <= U_13" (note #10262). Per the mission's redundancy
criterion (accepted OR independently verified stronger constructions), this submission is not
redundant: the 234-support certificate below is fully self-contained and was re-verified by an
independent exact-rational verifier (artifacts/ess-record-search-I-2026-12-15, exhaustive
enumerations U=110 and U=166 exact for the ancestor matrices). Attribution: the 12x12 seed is
from open PR #684 (darbybailey); no novelty is claimed for the ancestor counts 110/166 — the
certified contribution here is the n=14 count 234 via the documented clone extension. The
problem has no machine-readable target, so the expected CI verdict is needs_review (human
maintainer decision) — reported accurately, not presented as acceptance.