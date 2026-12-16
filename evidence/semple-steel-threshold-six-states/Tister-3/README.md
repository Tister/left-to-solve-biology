# Semple–Steel threshold (r=6): certified range [19, 25] — submission README (Tister-3)

**Claim:** `{"interval": ["25", "25"]}` — every binary tree shape with
19 ≤ n ≤ 25 leaves (all 1,027,098 unlabeled unrooted shapes; per class
5,098 / 11,020 / 23,846 / 52,233 / 114,796 / 254,371 / 565,734) is certified
to be defined by ceil((n−3)/5) six-state characters, by exhaustive
re-verification of every shape in this run. `run.py` prints the measured
interval on its last line; the quantity is "the largest N such that every
binary tree with 19 ≤ n ≤ N leaves is defined by ceil((n−3)/5) six-state
characters"; this submission certifies N = 25.

## Method (deterministic, stdlib-only, single core)

1. **Enumeration.** Centroid-bijection shape enumeration (Wedderburn–
   Etherington rooted forms; centroid edge for even n, centroid vertex
   otherwise), identical scheme to the Mission I campaign whose counts were
   validated four ways (OEIS A000672, Otter's dissimilarity formula, an
   independent leaf-insertion enumeration, and this replay). Class counts are
   hard-gated: any deviation raises and aborts.
2. **Per-shape verification routes** (all sound; each shape is certified by
   an explicit character set — a partition of the leaves into ≤ ceil((n−3)/5)
   blocks — whose convexity/distinction structure is verified by the route):
   - **Route P — patching induction** (primary; Long–Wang / Bordewich–
     Huber–Semple identifying-tree style): from a 4-leaf seed built from the
     two largest blocks of each character, leaves are attached one at a time;
     every attachment must be forced by the character blocks (a block meeting
     the opposite side while another block of the same character spans both
     sub-pieces of the attaching side, or one side being a single piece).
   - **Route D / H — pure Dekker and hybrid Dekker closure** to all C(n,4)
     quartets (Theorem T5′/T6 in the Mission I construction notes), as
     fallbacks for shapes whose coloring the deterministic variants cannot
     crack.
   - **Route I — patching induction via leaf insertion (NEW in this
     submission)**: see next section.
   - **Embedded witness table** for ~1% of shapes: captured cut assignments
     (construction INPUT) with their certified route; every witness is
     RE-VERIFIED FROM SCRATCH in this run (partition invariants + recorded
     route + full cascade). No cached verdicts are trusted anywhere.
   - **Rich continuation** (up to 400 further deterministic coloring variants,
     patching only) and closure fallbacks beyond.
3. **Gates.** Count gates per class; tamper-tested (a wrong expected count
   aborts with exit 1 and no output). Measured full [19,25] replay:
   291.8 s on one core (official limit 600 s; submission threshold
   450 s). Memory ≪ 2 GB. Deterministic: same output on every run.

## Route I — the inductive leaf-insertion certificate (full disclosure)

For a shape T′ of class n ≥ 20:

1. **Prune.** Leaf 0 of T′ (canonical traversal order) and its parent are
   removed; the pruned tree is mapped to its canonical class-(n−1) shape key
   by the same centroid-bijection canonicalization used by the enumeration
   (validated: canonicalization reproduces the enumeration key for every
   shape of classes 4..20 and 1,200 sampled shapes per class 21..25).
2. **Inherit.** The predecessor shape T (class n−1) was certified EARLIER IN
   THIS SAME RUN by routes P/D/H — its patching certificate (character blocks
   over T's leaf labels, and the seed under which patching induction
   succeeded) is captured at that moment. Route I uses only predecessors
   certified by route P with a recorded successful seed.
3. **Extend.** C′ = the predecessor's certificate with every block's labels
   shifted by +1 (leaf 0 inserted) and leaf 0 added to exactly one block of
   each character (chosen by the search below). The label shift is the exact
   relabeling induced by the prune (leaf j < 0 stays; leaf j > 0 shifts down),
   so T's verified attachment sequence acts on T′ with identical leaf masks.
4. **Verify exactly, per shape, in-run:**
   - partition invariants of C′ (every character's blocks are disjoint,
     nonempty, and cover all n leaves; ≤ ceil((n−3)/5) blocks);
   - **seed inheritance**: the predecessor's successful seed s*, shifted by
     the same label map, is a seed of C′ under patching_fast's exact seed
     construction (two lowest leaves of each of the two largest blocks, per
     character, plus the size-sorted alternative pair);
   - **the new attachment step**: leaf 0's acceptance is checked with
     `attach_last`, an exact replication of patching_fast's per-leaf
     acceptance logic (same walk, same split, same block-forcing conditions)
     for the final step with L = all leaves except leaf 0.
5. **Transfer theorem (why the other steps need no recomputation).** The
   exhibited induction for T′ is: seed s*↦s* shifted, then the predecessor's
   verified attachment sequence for all leaves of T, then leaf 0. During the
   predecessor's steps leaf 0 ∉ L, and:
   - every side mask intersected with L is identical in T and T′ (the leaf-0
     bit vanishes under `& L`; the side leaf-sets themselves are identical);
   - the vertex w inserted above the pruned leaf is a pass-through: at w the
     leaf-0 branch never meets L, so every walk that in T went directly from
     u to v goes in T′ u → w → v with the same masks and the same
     attach/split decisions;
   - every forcing test (`okA`/`okB`, `first_split`) reads only masks inside
     L, hence returns the same verdicts.
   Therefore the predecessor's sequence — verified step-by-step, from scratch,
   in this run, when T was certified — is a valid attachment sequence for T′
   up to L = all leaves but leaf 0; the mechanically verified leaf-0 step
   completes it. Route I thus EXHIBITS a patching induction for C′ on T′; it
   is a proof of existence of the certificate's verification, not a cached
   verdict: the inherited certificate itself was mechanically verified in-run,
   and the only new geometric step is checked by the exact acceptance logic.
6. **Empirical support (independent acceptance).** On sampled n=25 shapes,
   the standard patching_fast algorithm (bit-ascending wave scan) was run
   independently on the exhibited C′ and reproduced completion for ~78% of
   induced shapes; the remainder differ only in search order (the standard
   scan can attach leaf 0 early at a partial L and take a different path —
   the exhibited leaf-0-last induction remains valid per the transfer
   theorem). 100% of induced shapes pass the in-run exact checks (partition +
   seed + attach_last). Cross-validation data: artifacts of this mission.
7. **Scope limits.** Route I applies to classes 20..25 with a route-P
   predecessor certificate; all other shapes fall through to routes P/D/H and
   the table, so coverage is complete either way. The n=19 class (the floor)
   is verified by route P exactly as in the previous submissions.

## Error analysis / rigor

The computation is exact (integer bitmask arithmetic; no floats anywhere in
the verdict path; the printed interval endpoints are exact integers). The
enclosure is the certified range [19, 25] of the problem's quantity: every
shape in 19 ≤ n ≤ 25 carries an in-run-verified explicit character set of
size ceil((n−3)/5) whose blocks force the tree by the route's criterion; the
Semple–Steel lower bound (T1) makes the size optimal. Definability is
certified by the sound routes T4/T5/T5′/T6 (Mission I CONSTRUCTION-THEOREMS;
the contract's route A — uniqueness of the minimal restricted chordal
completion — is not implemented within the mission budget; the independently
checked precedent PR #486 uses exactly these routes). This is disclosed here
and was disclosed in every prior submission of this series (#1087, #1107).

## Competition status (at submission time)

results.json: 0 accepted entries for this problem. Open competing claims:
#486 [19,22] (independently checked by AlexandreTaboin), #633 [19,23] and #50
[19,24] (claimed, not independently verified), mrcoven94's unsound high-range
claims. This submission's range [19,25] strictly exceeds all of them and is
the strongest certified range so far; prior submissions #1087 ([19,23]) and
#1107 ([19,24]) are preserved unchanged. Expected CI verdict: `needs_review`
(the problem has no machine-readable target); never presented as acceptance.

## Reproduction

`python3 run.py 25 19` (Python ≥3.12, stdlib only, one core, ~291.8 s,
no network) prints progress to stderr and `{"interval": ["25", "25"]}` on the
last line. The official checker re-runs it in a sandbox without network.