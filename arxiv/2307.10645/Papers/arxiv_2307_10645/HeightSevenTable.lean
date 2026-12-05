module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2307_10645.DegreeBounds
public import Papers.arxiv_2307_10645.TableCert

/-!
# Certification of Cantor's Height-7 Real Algebraic Numbers (`ω(120)..ω(291)`)

Complete degree-by-degree certification of all `172` real algebraic numbers of Cantor height
`n = 7` (`ω(120)` through `ω(291)`) in Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers
of Heights 1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`), covering exact level sets `cantorRealDegreeSet`,
degree counts `Φ(7, k)` for `1 ≤ k ≤ 7`, total count `Φ(7) = 172`, all `56` closed-form radical and
golden-ratio entries, `10`-digit isolating intervals for all `116` decimal entries, and the
counterexample and repair for the swapped quadratic rows `c = 132..135`.

## Main declarations

* **Certified height-`7` degree batches (`k = 1..5`)**:
  * `Papers.arxiv_2307_10645.batch71`, `Papers.arxiv_2307_10645.batch72`,
    `Papers.arxiv_2307_10645.batch73`, `Papers.arxiv_2307_10645.batch74`,
    `Papers.arxiv_2307_10645.batch75`.
  * `Papers.arxiv_2307_10645.checkDegreeBatchBool_batch71`,
    `Papers.arxiv_2307_10645.checkDegreeBatchBool_batch72`,
    `Papers.arxiv_2307_10645.checkDegreeBatchBool_batch73`,
    `Papers.arxiv_2307_10645.checkDegreeBatchBool_batch74`,
    `Papers.arxiv_2307_10645.checkDegreeBatchBool_batch75`.
* **Level sets, duplicate-freeness, and counts `Φ(7, k)` (`1 ≤ k ≤ 7`) and `Φ(7) = 172`**:
  * `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_one`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_two`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_three`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_four`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_five`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_six`,
    `Papers.arxiv_2307_10645.cantorRealDegreeSet_seven_seven`,
    `Papers.arxiv_2307_10645.cantorRealSet_seven`.
  * `Papers.arxiv_2307_10645.nodup_batchRoots_batch71`,
    `Papers.arxiv_2307_10645.nodup_batchRoots_batch72`,
    `Papers.arxiv_2307_10645.nodup_batchRoots_batch73`,
    `Papers.arxiv_2307_10645.nodup_batchRoots_batch74`,
    `Papers.arxiv_2307_10645.nodup_batchRoots_batch75`.
  * `Papers.arxiv_2307_10645.phiCount_seven_one`,
    `Papers.arxiv_2307_10645.phiCount_seven_two`,
    `Papers.arxiv_2307_10645.phiCount_seven_three`,
    `Papers.arxiv_2307_10645.phiCount_seven_four`,
    `Papers.arxiv_2307_10645.phiCount_seven_five`,
    `Papers.arxiv_2307_10645.phiCount_seven_six`,
    `Papers.arxiv_2307_10645.phiCount_seven_seven`,
    `Papers.arxiv_2307_10645.phiTotal_seven`.
* **Closed-form identifications (`56` entries) and `10`-digit decimal bounds (`116` entries)**:
  * `Papers.arxiv_2307_10645.batchRoots_batch71`,
    `Papers.arxiv_2307_10645.batchRoots_batch72`,
    `Papers.arxiv_2307_10645.take_eight_batchRoots_batch73`,
    `Papers.arxiv_2307_10645.take_four_batchRoots_batch74`,
    `Papers.arxiv_2307_10645.take_four_batchRoots_batch75`.
  * `Papers.arxiv_2307_10645.forall₂_batchRoots_batch73`,
    `Papers.arxiv_2307_10645.forall₂_drop_eight_batchRoots_batch73`,
    `Papers.arxiv_2307_10645.forall₂_batchRoots_batch74`,
    `Papers.arxiv_2307_10645.forall₂_drop_four_batchRoots_batch74`,
    `Papers.arxiv_2307_10645.forall₂_batchRoots_batch75`,
    `Papers.arxiv_2307_10645.forall₂_drop_four_batchRoots_batch75`.
* **Counterexample and repair for quadratic binomials `[5, 1]` and `[1, 5]`**:
  * `Papers.arxiv_2307_10645.table4_rows132_135_counterexample`,
    `Papers.arxiv_2307_10645.table4_rows132_135_repaired`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 2:

* Tables 3--4 ($n = 7$, $k = 1$, $\omega(120)..\omega(131)$, lines 437--468):
  `Papers.arxiv_2307_10645.batch71`, `Papers.arxiv_2307_10645.batchRoots_batch71`,
  `Papers.arxiv_2307_10645.phiCount_seven_one`.
* Table 4 ($n = 7$, $k = 2$, $\omega(132)..\omega(159)$, lines 470--497):
  `Papers.arxiv_2307_10645.batch72`, `Papers.arxiv_2307_10645.batchRoots_batch72`,
  `Papers.arxiv_2307_10645.phiCount_seven_two`,
  `Papers.arxiv_2307_10645.table4_rows132_135_repaired`.
* Tables 4--7 ($n = 7$, $k = 3$, $\omega(160)..\omega(259)$, lines 500--652):
  `Papers.arxiv_2307_10645.batch73`, `Papers.arxiv_2307_10645.take_eight_batchRoots_batch73`,
  `Papers.arxiv_2307_10645.forall₂_batchRoots_batch73`,
  `Papers.arxiv_2307_10645.forall₂_drop_eight_batchRoots_batch73`,
  `Papers.arxiv_2307_10645.phiCount_seven_three`.
* Table 7 ($n = 7$, $k = 4$, $\omega(260)..\omega(275)$, lines 654--671):
  `Papers.arxiv_2307_10645.batch74`, `Papers.arxiv_2307_10645.take_four_batchRoots_batch74`,
  `Papers.arxiv_2307_10645.forall₂_batchRoots_batch74`,
  `Papers.arxiv_2307_10645.forall₂_drop_four_batchRoots_batch74`,
  `Papers.arxiv_2307_10645.phiCount_seven_four`.
* Table 7 ($n = 7$, $k = 5$, $\omega(276)..\omega(291)$, lines 674--689) and Table 9 ($n = 7$ row
  `[12, 28, 100, 16, 16, 0, 0]`, $\Phi(7) = 172$, line 714):
  `Papers.arxiv_2307_10645.batch75`, `Papers.arxiv_2307_10645.take_four_batchRoots_batch75`,
  `Papers.arxiv_2307_10645.forall₂_batchRoots_batch75`,
  `Papers.arxiv_2307_10645.forall₂_drop_four_batchRoots_batch75`,
  `Papers.arxiv_2307_10645.phiCount_seven_five`,
  `Papers.arxiv_2307_10645.phiCount_seven_six`,
  `Papers.arxiv_2307_10645.phiCount_seven_seven`,
  `Papers.arxiv_2307_10645.phiTotal_seven`.

## Formalization notes

* In `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Table 4, rows
  `c = 132..135` (lines 470--473), composition `[5, 1]` with printed signs `(+)` / `(-)` is paired
  with `∓(-1 + 2φ)` and composition `[1, 5]` with printed signs `(+)` / `(-)` is paired with
  `∓(-1 + 2φ) / 5`. For `k = 2`, sign `(+)` gives `5 X^2 + 1` and `X^2 + 5`, which have no real
  roots, while under sign `(-)` the root pairs are swapped (`5 X^2 - 1` has roots
  `∓(-1 + 2φ) / 5` and `X^2 - 5` has roots `∓(-1 + 2φ)`). Disproved as printed in
  `Papers.arxiv_2307_10645.table4_rows132_135_counterexample` and formalized in corrected form in
  `Papers.arxiv_2307_10645.table4_rows132_135_repaired` and
  `Papers.arxiv_2307_10645.batchRoots_batch72`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10645

open Polynomial

section Batches

/-- Certified degree-`1` batch for Cantor height `7` (`12` linear polynomials, `12` rational
roots). -/
def batch71 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [
  ([1, 6], [(-167, -166, 1000)]), ([-1, 6], [(166, 167, 1000)]),
  ([6, 1], [(-6001, -5999, 1000)]), ([-6, 1], [(5999, 6001, 1000)]),
  ([2, 5], [(-401, -399, 1000)]), ([-2, 5], [(399, 401, 1000)]),
  ([5, 2], [(-2501, -2499, 1000)]), ([-5, 2], [(2499, 2501, 1000)]),
  ([3, 4], [(-751, -749, 1000)]), ([-3, 4], [(749, 751, 1000)]),
  ([4, 3], [(-1334, -1333, 1000)]), ([-4, 3], [(1333, 1334, 1000)])
]

/-- Certified degree-`2` batch for Cantor height `7` (`28` irreducible quadratics, `28` real
roots). -/
def batch72 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [
  ([-1, 0, 5], [(-448, -447, 1000), (447, 448, 1000)]),
  ([-5, 0, 1], [(-2237, -2236, 1000), (2236, 2237, 1000)]),
  ([-1, 1, 4], [(-641, -640, 1000), (390, 391, 1000)]),
  ([-1, -1, 4], [(-391, -390, 1000), (640, 641, 1000)]),
  ([-1, 4, 1], [(-4237, -4236, 1000), (236, 237, 1000)]),
  ([1, 4, 1], [(-3733, -3732, 1000), (-268, -267, 1000)]),
  ([-1, -4, 1], [(-237, -236, 1000), (4236, 4237, 1000)]),
  ([1, -4, 1], [(267, 268, 1000), (3732, 3733, 1000)]),
  ([-4, 1, 1], [(-2562, -2561, 1000), (1561, 1562, 1000)]),
  ([-4, -1, 1], [(-1562, -1561, 1000), (2561, 2562, 1000)]),
  ([-1, 3, 2], [(-1781, -1780, 1000), (280, 281, 1000)]),
  ([-1, -3, 2], [(-281, -280, 1000), (1780, 1781, 1000)]),
  ([-2, 3, 1], [(-3562, -3561, 1000), (561, 562, 1000)]),
  ([-2, -3, 1], [(-562, -561, 1000), (3561, 3562, 1000)]),
  ([1, 0, 5], []), ([1, 1, 4], []), ([1, -1, 4], []), ([1, 2, 3], []), ([1, -2, 3], []),
  ([2, 1, 3], []), ([2, -1, 3], []), ([3, 1, 2], []), ([3, -1, 2], []), ([3, 2, 1], []),
  ([3, -2, 1], []), ([4, 1, 1], []), ([4, -1, 1], []), ([5, 0, 1], [])
]

/-- Certified degree-`3` batch for Cantor height `7` (`84` irreducible cubics, `100` real roots:
`8` pure cube-root entries followed by `92` decimal-isolated entries). -/
def batch73 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [
  ([1, 0, 0, 4], [(-630, -629, 1000)]), ([-1, 0, 0, 4], [(629, 630, 1000)]),
  ([4, 0, 0, 1], [(-1588, -1587, 1000)]), ([-4, 0, 0, 1], [(1587, 1588, 1000)]),
  ([2, 0, 0, 3], [(-874, -873, 1000)]), ([-2, 0, 0, 3], [(873, 874, 1000)]),
  ([3, 0, 0, 2], [(-1145, -1144, 1000)]), ([-3, 0, 0, 2], [(1144, 1145, 1000)]),
  ([1, 0, 1, 3], [(-8241226212, -8241226211, 10000000000)]),
  ([-1, 0, -1, 3], [(8241226211, 8241226212, 10000000000)]),
  ([1, 0, -1, 3], [(-5981934982, -5981934981, 10000000000)]),
  ([-1, 0, 1, 3], [(5981934981, 5981934982, 10000000000)]),
  ([1, 1, 0, 3], [(-5365651647, -5365651646, 10000000000)]),
  ([-1, 1, 0, 3], [(5365651646, 5365651647, 10000000000)]),
  ([1, -1, 0, 3], [(-8513830729, -8513830728, 10000000000)]),
  ([-1, -1, 0, 3], [(8513830728, 8513830729, 10000000000)]),
  ([1, 0, 3, 1], [(-31038034028, -31038034027, 10000000000)]),
  ([-1, 0, -3, 1], [(31038034027, 31038034028, 10000000000)]),
  ([-1, 0, 3, 1], [(-28793852416, -28793852415, 10000000000),
    (-6527036447, -6527036446, 10000000000), (5320888862, 5320888863, 10000000000)]),
  ([1, 0, -3, 1], [(-5320888863, -5320888862, 10000000000),
    (6527036446, 6527036447, 10000000000), (28793852415, 28793852416, 10000000000)]),
  ([1, -3, 0, 1], [(-18793852416, -18793852415, 10000000000),
    (3472963553, 3472963554, 10000000000), (15320888862, 15320888863, 10000000000)]),
  ([-1, -3, 0, 1], [(-15320888863, -15320888862, 10000000000),
    (-3472963554, -3472963553, 10000000000), (18793852415, 18793852416, 10000000000)]),
  ([1, 3, 0, 1], [(-3221853547, -3221853546, 10000000000)]),
  ([-1, 3, 0, 1], [(3221853546, 3221853547, 10000000000)]),
  ([3, 0, 1, 1], [(-18637065279, -18637065278, 10000000000)]),
  ([-3, 0, -1, 1], [(18637065278, 18637065279, 10000000000)]),
  ([3, 0, -1, 1], [(-11745594103, -11745594102, 10000000000)]),
  ([-3, 0, 1, 1], [(11745594102, 11745594103, 10000000000)]),
  ([3, -1, 0, 1], [(-16716998817, -16716998816, 10000000000)]),
  ([-3, -1, 0, 1], [(16716998816, 16716998817, 10000000000)]),
  ([3, 1, 0, 1], [(-12134116628, -12134116627, 10000000000)]),
  ([-3, 1, 0, 1], [(12134116627, 12134116628, 10000000000)]),
  ([1, 0, 2, 2], [(-12971565082, -12971565081, 10000000000)]),
  ([-1, 0, -2, 2], [(12971565081, 12971565082, 10000000000)]),
  ([1, 0, -2, 2], [(-5651977174, -5651977173, 10000000000)]),
  ([-1, 0, 2, 2], [(5651977173, 5651977174, 10000000000)]),
  ([1, -2, 0, 2], [(-11914878840, -11914878839, 10000000000)]),
  ([-1, -2, 0, 2], [(11914878839, 11914878840, 10000000000)]),
  ([1, 2, 0, 2], [(-4238537991, -4238537990, 10000000000)]),
  ([-1, 2, 0, 2], [(4238537990, 4238537991, 10000000000)]),
  ([2, 0, 1, 2], [(-11974293370, -11974293369, 10000000000)]),
  ([-2, 0, -1, 2], [(11974293369, 11974293370, 10000000000)]),
  ([2, 0, -1, 2], [(-8580943295, -8580943294, 10000000000)]),
  ([-2, 0, 1, 2], [(8580943294, 8580943295, 10000000000)]),
  ([2, -1, 0, 2], [(-11653730431, -11653730430, 10000000000)]),
  ([-2, -1, 0, 2], [(11653730430, 11653730431, 10000000000)]),
  ([2, 1, 0, 2], [(-8351223485, -8351223484, 10000000000)]),
  ([-2, 1, 0, 2], [(8351223484, 8351223485, 10000000000)]),
  ([2, 0, 2, 1], [(-23593040860, -23593040859, 10000000000)]),
  ([-2, 0, -2, 1], [(23593040859, 23593040860, 10000000000)]),
  ([2, 0, -2, 1], [(-8392867553, -8392867552, 10000000000)]),
  ([-2, 0, 2, 1], [(8392867552, 8392867553, 10000000000)]),
  ([2, -2, 0, 1], [(-17692923543, -17692923542, 10000000000)]),
  ([-2, -2, 0, 1], [(17692923542, 17692923543, 10000000000)]),
  ([2, 2, 0, 1], [(-7709169971, -7709169970, 10000000000)]),
  ([-2, 2, 0, 1], [(7709169970, 7709169971, 10000000000)]),
  ([1, -1, 1, 2], [(-12337519286, -12337519285, 10000000000)]),
  ([-1, -1, -1, 2], [(12337519285, 12337519286, 10000000000)]),
  ([1, -1, -1, 2], [(-8294835410, -8294835409, 10000000000)]),
  ([-1, -1, 1, 2], [(8294835409, 8294835410, 10000000000)]),
  ([1, 1, 1, 2], [(-7389836216, -7389836215, 10000000000)]),
  ([-1, 1, -1, 2], [(7389836215, 7389836216, 10000000000)]),
  ([1, -1, 2, 1], [(-25468182769, -25468182768, 10000000000)]),
  ([-1, -1, -2, 1], [(25468182768, 25468182769, 10000000000)]),
  ([-1, -1, 2, 1], [(-22469796038, -22469796037, 10000000000),
    (-5549581321, -5549581320, 10000000000), (8019377358, 8019377359, 10000000000)]),
  ([1, 1, 2, 1], [(-17548776663, -17548776662, 10000000000)]),
  ([-1, 1, -2, 1], [(17548776662, 17548776663, 10000000000)]),
  ([1, -1, -2, 1], [(-8019377359, -8019377358, 10000000000),
    (5549581320, 5549581321, 10000000000), (22469796037, 22469796038, 10000000000)]),
  ([1, 1, -2, 1], [(-4655712319, -4655712318, 10000000000)]),
  ([-1, 1, 2, 1], [(4655712318, 4655712319, 10000000000)]),
  ([1, -2, 1, 1], [(-21478990358, -21478990357, 10000000000)]),
  ([-1, -2, -1, 1], [(21478990357, 21478990358, 10000000000)]),
  ([-1, -2, 1, 1], [(-18019377359, -18019377358, 10000000000),
    (-4450418680, -4450418679, 10000000000), (12469796037, 12469796038, 10000000000)]),
  ([1, -2, -1, 1], [(-12469796038, -12469796037, 10000000000),
    (4450418679, 4450418680, 10000000000), (18019377358, 18019377359, 10000000000)]),
  ([1, 2, 1, 1], [(-5698402910, -5698402909, 10000000000)]),
  ([-1, 2, -1, 1], [(5698402909, 5698402910, 10000000000)]),
  ([1, 2, -1, 1], [(-3926467818, -3926467817, 10000000000)]),
  ([-1, 2, 1, 1], [(3926467817, 3926467818, 10000000000)]),
  ([2, 1, 1, 1], [(-13532099642, -13532099641, 10000000000)]),
  ([-2, 1, -1, 1], [(13532099641, 13532099642, 10000000000)]),
  ([2, -1, -1, 1], [(-12055694305, -12055694304, 10000000000)]),
  ([-2, -1, 1, 1], [(12055694304, 12055694305, 10000000000)]),
  ([2, 1, -1, 1], [(-8105357138, -8105357137, 10000000000)]),
  ([-2, 1, 1, 1], [(8105357137, 8105357138, 10000000000)])
]

/-- Certified degree-`4` batch for Cantor height `7` (`28` irreducible quartics, `16` real roots:
`4` pure fourth-root entries followed by `12` decimal-isolated entries). -/
def batch74 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [
  ([-1, 0, 0, 0, 3], [(-760, -759, 1000), (759, 760, 1000)]),
  ([-3, 0, 0, 0, 1], [(-1317, -1316, 1000), (1316, 1317, 1000)]),
  ([-1, 0, 0, 2, 1], [(-21069193404, -21069193403, 10000000000),
    (7166727492, 7166727493, 10000000000)]),
  ([-1, 0, 0, -2, 1], [(-7166727493, -7166727492, 10000000000),
    (21069193403, 21069193404, 10000000000)]),
  ([-1, 0, -2, 0, 1], [(-15537739741, -15537739740, 10000000000),
    (15537739740, 15537739741, 10000000000)]),
  ([-1, 0, 2, 0, 1], [(-6435942530, -6435942529, 10000000000),
    (6435942529, 6435942530, 10000000000)]),
  ([-1, 2, 0, 0, 1], [(-13953369945, -13953369944, 10000000000),
    (4746266175, 4746266176, 10000000000)]),
  ([-1, -2, 0, 0, 1], [(-4746266176, -4746266175, 10000000000),
    (13953369944, 13953369945, 10000000000)]),
  ([1, 0, 0, 0, 3], []), ([1, 0, 0, 1, 2], []), ([1, 0, 0, -1, 2], []),
  ([1, 0, 1, 0, 2], []), ([1, 0, -1, 0, 2], []), ([1, 0, 1, 1, 1], []),
  ([1, 0, 1, -1, 1], []), ([1, 1, 0, 0, 2], []), ([1, -1, 0, 0, 2], []),
  ([1, -1, 0, 1, 1], []), ([1, 1, 0, -1, 1], []), ([1, 1, 1, 0, 1], []),
  ([1, -1, 1, 0, 1], []), ([2, 0, 0, 1, 1], []), ([2, 0, 0, -1, 1], []),
  ([2, 0, 1, 0, 1], []), ([2, 0, -1, 0, 1], []), ([2, 1, 0, 0, 1], []),
  ([2, -1, 0, 0, 1], []), ([3, 0, 0, 0, 1], [])
]

/-- Certified degree-`5` batch for Cantor height `7` (`16` irreducible quintics, `16` real roots:
`4` pure fifth-root entries followed by `12` decimal-isolated entries). -/
def batch75 : List (List ℤ × List (ℤ × ℤ × ℕ)) := [
  ([1, 0, 0, 0, 0, 2], [(-871, -870, 1000)]), ([-1, 0, 0, 0, 0, 2], [(870, 871, 1000)]),
  ([2, 0, 0, 0, 0, 1], [(-1149, -1148, 1000)]), ([-2, 0, 0, 0, 0, 1], [(1148, 1149, 1000)]),
  ([1, 0, 0, 0, -1, 1], [(-8566748839, -8566748838, 10000000000)]),
  ([-1, 0, 0, 0, 1, 1], [(8566748838, 8566748839, 10000000000)]),
  ([1, 0, 0, -1, 0, 1], [(-12365057034, -12365057033, 10000000000)]),
  ([-1, 0, 0, -1, 0, 1], [(12365057033, 12365057034, 10000000000)]),
  ([1, 0, 0, 1, 0, 1], [(-8376197749, -8376197748, 10000000000)]),
  ([-1, 0, 0, 1, 0, 1], [(8376197748, 8376197749, 10000000000)]),
  ([1, 0, 1, 0, 0, 1], [(-11938591114, -11938591113, 10000000000)]),
  ([-1, 0, -1, 0, 0, 1], [(11938591113, 11938591114, 10000000000)]),
  ([1, 0, -1, 0, 0, 1], [(-8087306005, -8087306004, 10000000000)]),
  ([-1, 0, 1, 0, 0, 1], [(8087306004, 8087306005, 10000000000)]),
  ([1, -1, 0, 0, 0, 1], [(-11673039783, -11673039782, 10000000000)]),
  ([-1, -1, 0, 0, 0, 1], [(11673039782, 11673039783, 10000000000)])
]

end Batches

section DegreeSetsAndCounts

/-- Kernel verification of `batch71` for Cantor height `7` and degree `1`. -/
theorem checkDegreeBatchBool_batch71 : checkDegreeBatchBool 7 1 batch71 = true := by decide

/-- Kernel verification of `batch72` for Cantor height `7` and degree `2`. -/
theorem checkDegreeBatchBool_batch72 : checkDegreeBatchBool 7 2 batch72 = true := by decide

/-- Kernel verification of `batch73` for Cantor height `7` and degree `3`. -/
theorem checkDegreeBatchBool_batch73 : checkDegreeBatchBool 7 3 batch73 = true := by decide

/-- Kernel verification of `batch74` for Cantor height `7` and degree `4`. -/
theorem checkDegreeBatchBool_batch74 : checkDegreeBatchBool 7 4 batch74 = true := by decide

/-- Kernel verification of `batch75` for Cantor height `7` and degree `5`. -/
theorem checkDegreeBatchBool_batch75 : checkDegreeBatchBool 7 5 batch75 = true := by decide

/-- Exact characterization of `cantorRealDegreeSet 7 1` via `batch71`. -/
theorem cantorRealDegreeSet_seven_one :
    cantorRealDegreeSet 7 1 = ((batchRoots batch71).toFinset : Set ℝ) :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch71).1

/-- Exact characterization of `cantorRealDegreeSet 7 2` via `batch72`. -/
theorem cantorRealDegreeSet_seven_two :
    cantorRealDegreeSet 7 2 = ((batchRoots batch72).toFinset : Set ℝ) :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch72).1

/-- Exact characterization of `cantorRealDegreeSet 7 3` via `batch73`. -/
theorem cantorRealDegreeSet_seven_three :
    cantorRealDegreeSet 7 3 = ((batchRoots batch73).toFinset : Set ℝ) :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch73).1

/-- Exact characterization of `cantorRealDegreeSet 7 4` via `batch74`. -/
theorem cantorRealDegreeSet_seven_four :
    cantorRealDegreeSet 7 4 = ((batchRoots batch74).toFinset : Set ℝ) :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch74).1

/-- Exact characterization of `cantorRealDegreeSet 7 5` via `batch75`. -/
theorem cantorRealDegreeSet_seven_five :
    cantorRealDegreeSet 7 5 = ((batchRoots batch75).toFinset : Set ℝ) :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch75).1

/-- No real algebraic number of Cantor height `7` has degree `6`. -/
theorem cantorRealDegreeSet_seven_six : cantorRealDegreeSet 7 6 = ∅ :=
  cantorRealDegreeSet_sub_one_of_three_le (n := 7) (by decide)

/-- No real algebraic number of Cantor height `7` has degree `7`. -/
theorem cantorRealDegreeSet_seven_seven : cantorRealDegreeSet 7 7 = ∅ := by
  rw [cantorRealDegreeSet_eq_biUnion_roots, cantorPolySet_diag_of_two_le (by decide)]
  simp

/-- Duplicate-freeness of `batchRoots batch71`. -/
theorem nodup_batchRoots_batch71 : (batchRoots batch71).Nodup :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch71).2.1

/-- Duplicate-freeness of `batchRoots batch72`. -/
theorem nodup_batchRoots_batch72 : (batchRoots batch72).Nodup :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch72).2.1

/-- Duplicate-freeness of `batchRoots batch73`. -/
theorem nodup_batchRoots_batch73 : (batchRoots batch73).Nodup :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch73).2.1

/-- Duplicate-freeness of `batchRoots batch74`. -/
theorem nodup_batchRoots_batch74 : (batchRoots batch74).Nodup :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch74).2.1

/-- Duplicate-freeness of `batchRoots batch75`. -/
theorem nodup_batchRoots_batch75 : (batchRoots batch75).Nodup :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch75).2.1

/-- Degree-`1` count at Cantor height `7`: `Φ(7, 1) = 12`. -/
theorem phiCount_seven_one : phiCount 7 1 = 12 := by
  rw [phiCount_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch71]; decide

/-- Degree-`2` count at Cantor height `7`: `Φ(7, 2) = 28`. -/
theorem phiCount_seven_two : phiCount 7 2 = 28 := by
  rw [phiCount_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch72]; decide

/-- Degree-`3` count at Cantor height `7`: `Φ(7, 3) = 100`. -/
theorem phiCount_seven_three : phiCount 7 3 = 100 := by
  rw [phiCount_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch73]; decide

/-- Degree-`4` count at Cantor height `7`: `Φ(7, 4) = 16`. -/
theorem phiCount_seven_four : phiCount 7 4 = 16 := by
  rw [phiCount_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch74]; decide

/-- Degree-`5` count at Cantor height `7`: `Φ(7, 5) = 16`. -/
theorem phiCount_seven_five : phiCount 7 5 = 16 := by
  rw [phiCount_eq_of_checkDegreeBatchBool (by decide) checkDegreeBatchBool_batch75]; decide

/-- Degree-`6` count at Cantor height `7`: `Φ(7, 6) = 0`. -/
theorem phiCount_seven_six : phiCount 7 6 = 0 :=
  phiCount_sub_one_of_three_le (n := 7) (by decide)

/-- Degree-`7` count at Cantor height `7`: `Φ(7, 7) = 0`. -/
theorem phiCount_seven_seven : phiCount 7 7 = 0 :=
  phiCount_diag_of_two_le (n := 7) (by decide)

/-- Total count of real algebraic numbers of Cantor height `7`: `Φ(7) = 172`. -/
theorem phiTotal_seven : phiTotal 7 = 172 := by
  rw [phiTotal_eq_sum_phiCount]
  have hIcc : Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
  rw [hIcc]
  simp [phiCount_seven_one, phiCount_seven_two, phiCount_seven_three, phiCount_seven_four,
    phiCount_seven_five, phiCount_seven_six, phiCount_seven_seven]

/-- Exact characterization of the full Cantor height-`7` real algebraic set `cantorRealSet 7`. -/
theorem cantorRealSet_seven :
    cantorRealSet 7 =
      ((batchRoots batch71 ++ batchRoots batch72 ++ batchRoots batch73 ++
        batchRoots batch74 ++ batchRoots batch75).toFinset : Set ℝ) := by
  rw [cantorRealSet_eq_biUnion]
  have hIcc : Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
  rw [hIcc]
  ext x
  simp [cantorRealDegreeSet_seven_one, cantorRealDegreeSet_seven_two,
    cantorRealDegreeSet_seven_three, cantorRealDegreeSet_seven_four,
    cantorRealDegreeSet_seven_five, cantorRealDegreeSet_seven_six,
    cantorRealDegreeSet_seven_seven]

end DegreeSetsAndCounts

section ClosedFormsAndDecimalBounds

private lemma rat71 {a₀ a₁ p₁ p₂ : ℤ} {q : ℕ} {x : ℝ} (num : ℤ) (den : ℕ)
    (hhas : hasBatchBracket batch71 [a₀, a₁] p₁ p₂ q = true := by decide)
    (hchk : checkRatInt a₀ a₁ p₁ p₂ q num den = true := by decide)
    (hx : ((num : ℝ) / (den : ℝ)) = x := by norm_num) :
    bracketRoot [a₀, a₁] p₁ p₂ q = x :=
  (bracketRoot_eq_ratInt_of_hasBatch checkDegreeBatchBool_batch71 hhas hchk).trans hx

/-- Closed-form identification of all `12` rational entries `ω(120)..ω(131)` in `batch71`. -/
theorem batchRoots_batch71 :
    batchRoots batch71 =
      [-1 / 6, 1 / 6, -6, 6, -2 / 5, 2 / 5, -5 / 2, 5 / 2, -3 / 4, 3 / 4, -4 / 3, 4 / 3] := by
  simp only [batch71, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  exact congrArg₂ List.cons (rat71 (-1) 6) <| congrArg₂ List.cons (rat71 1 6) <|
    congrArg₂ List.cons (rat71 (-6) 1) <| congrArg₂ List.cons (rat71 6 1) <|
    congrArg₂ List.cons (rat71 (-2) 5) <| congrArg₂ List.cons (rat71 2 5) <|
    congrArg₂ List.cons (rat71 (-5) 2) <| congrArg₂ List.cons (rat71 5 2) <|
    congrArg₂ List.cons (rat71 (-3) 4) <| congrArg₂ List.cons (rat71 3 4) <|
    congrArg₂ List.cons (rat71 (-4) 3) <| congrArg₂ List.cons (rat71 4 3) rfl

private lemma sqrt_five_eq_golden : √(5 : ℝ) = -1 + 2 * Real.goldenRatio := by
  rw [Real.goldenRatio]
  ring

private lemma quad72 {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ} {x : ℝ}
    (a b c dn r₁ r₂ : ℤ)
    (hhas : hasBatchBracket batch72 [c₀, c₁, c₂] p₁ p₂ q = true := by decide)
    (hchk : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q a b c dn 1 r₁ r₂ 100000 = true := by decide)
    (hx : ((a : ℝ) + (b : ℝ) * √((dn : ℝ) / ((1 : ℕ) : ℝ))) / (c : ℝ) = x) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = x :=
  (bracketRoot_eq_quadSurdInt_of_hasBatch checkDegreeBatchBool_batch72 hhas hchk).trans hx

private lemma surd17 {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ} {x : ℝ} (a b c : ℤ)
    (hhas : hasBatchBracket batch72 [c₀, c₁, c₂] p₁ p₂ q = true := by decide)
    (hchk : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q a b c 17 1 412310 412311 100000 = true := by decide)
    (hx : ((a : ℝ) + (b : ℝ) * √17) / (c : ℝ) = x := by push_cast; ring) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = x :=
  quad72 a b c 17 412310 412311 hhas hchk
    (by simp only [Nat.cast_one, div_one, Int.cast_ofNat]; exact hx)

private lemma surd3 {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ} {x : ℝ} (a b : ℤ)
    (hhas : hasBatchBracket batch72 [c₀, c₁, c₂] p₁ p₂ q = true := by decide)
    (hchk : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q a b 1 3 1 173205 173206 100000 = true := by decide)
    (hx : (a : ℝ) + (b : ℝ) * √3 = x := by push_cast; ring) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = x :=
  quad72 a b 1 3 173205 173206 hhas hchk
    (by simp only [Nat.cast_one, div_one, Int.cast_ofNat, Int.cast_one]; exact hx)

private lemma gold72 {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ} {x : ℝ} (a b c : ℤ)
    (hhas : hasBatchBracket batch72 [c₀, c₁, c₂] p₁ p₂ q = true := by decide)
    (hchk : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q a b c 5 1 223606 223607 100000 = true := by decide)
    (hx : ((a : ℝ) + (b : ℝ) * (-1 + 2 * Real.goldenRatio)) / (c : ℝ) = x := by push_cast; ring) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = x :=
  quad72 a b c 5 223606 223607 hhas hchk
    (by simp only [Nat.cast_one, div_one, Int.cast_ofNat, sqrt_five_eq_golden]; exact hx)

/-- Closed-form identification of all `28` quadratic surd and golden-ratio entries `ω(132)..ω(159)`
in `batch72` (incorporating the repaired root assignments on `[5, 1]` and `[1, 5]`). -/
theorem batchRoots_batch72 :
    batchRoots batch72 =
      [-((-1 + 2 * Real.goldenRatio) / 5), (-1 + 2 * Real.goldenRatio) / 5,
        -(-1 + 2 * Real.goldenRatio), -1 + 2 * Real.goldenRatio,
        -(1 + √17) / 8, (-1 + √17) / 8, -((-1 + √17) / 8), (1 + √17) / 8,
        -(1 + 2 * Real.goldenRatio), -3 + 2 * Real.goldenRatio,
        -(2 + √3), -(2 - √3),
        -(-3 + 2 * Real.goldenRatio), 1 + 2 * Real.goldenRatio,
        2 - √3, 2 + √3,
        -(1 + √17) / 2, (-1 + √17) / 2, -((-1 + √17) / 2), (1 + √17) / 2,
        -(3 + √17) / 4, (-3 + √17) / 4, -((-3 + √17) / 4), (3 + √17) / 4,
        -(3 + √17) / 2, (-3 + √17) / 2, -((-3 + √17) / 2), (3 + √17) / 2] := by
  simp only [batch72, batchRoots_cons, batchRoots_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  exact congrArg₂ List.cons (gold72 0 (-1) 5) <| congrArg₂ List.cons (gold72 0 1 5) <|
    congrArg₂ List.cons (gold72 0 (-1) 1) <| congrArg₂ List.cons (gold72 0 1 1) <|
    congrArg₂ List.cons (surd17 (-1) (-1) 8) <| congrArg₂ List.cons (surd17 (-1) 1 8) <|
    congrArg₂ List.cons (surd17 1 (-1) 8) <| congrArg₂ List.cons (surd17 1 1 8) <|
    congrArg₂ List.cons (gold72 (-2) (-1) 1) <| congrArg₂ List.cons (gold72 (-2) 1 1) <|
    congrArg₂ List.cons (surd3 (-2) (-1)) <| congrArg₂ List.cons (surd3 (-2) 1) <|
    congrArg₂ List.cons (gold72 2 (-1) 1) <| congrArg₂ List.cons (gold72 2 1 1) <|
    congrArg₂ List.cons (surd3 2 (-1)) <| congrArg₂ List.cons (surd3 2 1) <|
    congrArg₂ List.cons (surd17 (-1) (-1) 2) <| congrArg₂ List.cons (surd17 (-1) 1 2) <|
    congrArg₂ List.cons (surd17 1 (-1) 2) <| congrArg₂ List.cons (surd17 1 1 2) <|
    congrArg₂ List.cons (surd17 (-3) (-1) 4) <| congrArg₂ List.cons (surd17 (-3) 1 4) <|
    congrArg₂ List.cons (surd17 3 (-1) 4) <| congrArg₂ List.cons (surd17 3 1 4) <|
    congrArg₂ List.cons (surd17 (-3) (-1) 2) <| congrArg₂ List.cons (surd17 (-3) 1 2) <|
    congrArg₂ List.cons (surd17 3 (-1) 2) <| congrArg₂ List.cons (surd17 3 1 2) rfl

private lemma rpow_four_one_third :
    (4 : ℝ) ^ ((1 : ℝ) / 3) = 2 / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h2_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h4_cube : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h_rhs_cube : (2 / (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
    rw [div_pow, h2_cube]
    norm_num
  exact (pow_left_inj₀ (Real.rpow_nonneg (by norm_num) _) (div_nonneg (by norm_num) h2_pos.le)
    (by decide : 3 ≠ 0)).mp (h4_cube.trans h_rhs_cube.symm)

private lemma pureNeg {k : ℕ} {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool 7 k batch = true)
    {a₀ aₖ p₁ p₂ : ℤ} {q : ℕ} {l : List ℤ} {x : ℝ}
    (rn : ℤ) (rd : ℕ) (un : ℤ) (ud : ℕ)
    (hl : l = a₀ :: List.replicate (k - 1) 0 ++ [aₖ] := by rfl)
    (hhas : hasBatchBracket batch l p₁ p₂ q = true := by decide)
    (hchk : checkPureRootNegInt k a₀ aₖ p₁ p₂ q rn rd un ud = true := by decide)
    (hx : -(((un : ℝ) / (ud : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) = x := by
      simp only [Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, one_div, div_one];
      ring) :
    bracketRoot l p₁ p₂ q = x :=
  (bracketRoot_eq_pureRoot_negInt_of_hasBatch hbatch hl hhas hchk).trans hx

private lemma purePos {k : ℕ} {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool 7 k batch = true)
    {a₀ aₖ p₁ p₂ : ℤ} {q : ℕ} {l : List ℤ} {x : ℝ}
    (rn : ℤ) (rd : ℕ) (un : ℤ) (ud : ℕ)
    (hl : l = a₀ :: List.replicate (k - 1) 0 ++ [aₖ] := by rfl)
    (hhas : hasBatchBracket batch l p₁ p₂ q = true := by decide)
    (hchk : checkPureRootPosInt k a₀ aₖ p₁ p₂ q rn rd un ud = true := by decide)
    (hx : ((un : ℝ) / (ud : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) = x := by
      simp only [Int.cast_one, Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat, one_div, div_one];
      ring) :
    bracketRoot l p₁ p₂ q = x :=
  (bracketRoot_eq_pureRoot_posInt_of_hasBatch hbatch hl hhas hchk).trans hx

private lemma forall₂_drop {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (n : ℕ) (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R (l₁.drop n) (l₂.drop n) := by
  induction n generalizing l₁ l₂ with
  | zero => simpa using h
  | succ n ih =>
    cases h with
    | nil => simp
    | cons _ hr => simpa using ih hr

/-- Closed-form identification of the `8` pure cube-root entries `ω(160)..ω(167)` at the head of
`batch73`. -/
theorem take_eight_batchRoots_batch73 :
    (batchRoots batch73).take 8 =
      [-((2 : ℝ) ^ ((1 : ℝ) / 3) / 2), (2 : ℝ) ^ ((1 : ℝ) / 3) / 2,
        -(2 / (2 : ℝ) ^ ((1 : ℝ) / 3)), 2 / (2 : ℝ) ^ ((1 : ℝ) / 3),
        -((18 : ℝ) ^ ((1 : ℝ) / 3) / 3), (18 : ℝ) ^ ((1 : ℝ) / 3) / 3,
        -((12 : ℝ) ^ ((1 : ℝ) / 3) / 2), (12 : ℝ) ^ ((1 : ℝ) / 3) / 2] := by
  have hb := checkDegreeBatchBool_batch73
  simp only [batch73, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero]
  exact congrArg₂ List.cons (pureNeg hb 2 1 1 2) <| congrArg₂ List.cons (purePos hb 2 1 1 2) <|
    congrArg₂ List.cons (pureNeg hb 4 1 1 1 (hx := by norm_num [rpow_four_one_third])) <|
    congrArg₂ List.cons (purePos hb 4 1 1 1 (hx := by norm_num [rpow_four_one_third])) <|
    congrArg₂ List.cons (pureNeg hb 18 1 1 3) <| congrArg₂ List.cons (purePos hb 18 1 1 3) <|
    congrArg₂ List.cons (pureNeg hb 12 1 1 2) <| congrArg₂ List.cons (purePos hb 12 1 1 2) rfl

/-- Simultaneous degree-`3`, height-`7`, minimal-polynomial, and isolating-interval certification
for all `100` entries `ω(160)..ω(259)` of `batch73`. -/
theorem forall₂_batchRoots_batch73 :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 7 3 ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch73) (batchEntries batch73) :=
  forall₂_batchRoots_batchEntries (by decide) checkDegreeBatchBool_batch73

/-- Simultaneous `10`-digit decimal interval and minimal-polynomial certification for all `92`
decimal cubic entries `ω(168)..ω(259)` in `(batchRoots batch73).drop 8`. -/
theorem forall₂_drop_eight_batchRoots_batch73 :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 7 3 ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      ((batchRoots batch73).drop 8) ((batchEntries batch73).drop 8) :=
  forall₂_drop 8 forall₂_batchRoots_batch73

/-- Closed-form identification of the `4` pure fourth-root entries `ω(260)..ω(263)` at the head of
`batch74`. -/
theorem take_four_batchRoots_batch74 :
    (batchRoots batch74).take 4 =
      [-((27 : ℝ) ^ ((1 : ℝ) / 4) / 3), (27 : ℝ) ^ ((1 : ℝ) / 4) / 3,
        -((3 : ℝ) ^ ((1 : ℝ) / 4)), (3 : ℝ) ^ ((1 : ℝ) / 4)] := by
  have hb := checkDegreeBatchBool_batch74
  simp only [batch74, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero]
  exact congrArg₂ List.cons (pureNeg hb 27 1 1 3) <| congrArg₂ List.cons (purePos hb 27 1 1 3) <|
    congrArg₂ List.cons (pureNeg hb 3 1 1 1) <| congrArg₂ List.cons (purePos hb 3 1 1 1) rfl

/-- Simultaneous degree-`4`, height-`7`, minimal-polynomial, and isolating-interval certification
for all `16` entries `ω(260)..ω(275)` of `batch74`. -/
theorem forall₂_batchRoots_batch74 :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 7 4 ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch74) (batchEntries batch74) :=
  forall₂_batchRoots_batchEntries (by decide) checkDegreeBatchBool_batch74

/-- Simultaneous `10`-digit decimal interval and minimal-polynomial certification for all `12`
decimal quartic entries `ω(264)..ω(275)` in `(batchRoots batch74).drop 4`. -/
theorem forall₂_drop_four_batchRoots_batch74 :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 7 4 ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      ((batchRoots batch74).drop 4) ((batchEntries batch74).drop 4) :=
  forall₂_drop 4 forall₂_batchRoots_batch74

/-- Closed-form identification of the `4` pure fifth-root entries `ω(276)..ω(279)` at the head of
`batch75`. -/
theorem take_four_batchRoots_batch75 :
    (batchRoots batch75).take 4 =
      [-((1 / 2 : ℝ) ^ ((1 : ℝ) / 5)), (1 / 2 : ℝ) ^ ((1 : ℝ) / 5),
        -((2 : ℝ) ^ ((1 : ℝ) / 5)), (2 : ℝ) ^ ((1 : ℝ) / 5)] := by
  have hb := checkDegreeBatchBool_batch75
  simp only [batch75, batchRoots_cons, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero]
  exact congrArg₂ List.cons (pureNeg hb 1 2 1 1) <| congrArg₂ List.cons (purePos hb 1 2 1 1) <|
    congrArg₂ List.cons (pureNeg hb 2 1 1 1) <| congrArg₂ List.cons (purePos hb 2 1 1 1) rfl

/-- Simultaneous degree-`5`, height-`7`, minimal-polynomial, and isolating-interval certification
for all `16` entries `ω(276)..ω(291)` of `batch75`. -/
theorem forall₂_batchRoots_batch75 :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 7 5 ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch75) (batchEntries batch75) :=
  forall₂_batchRoots_batchEntries (by decide) checkDegreeBatchBool_batch75

/-- Simultaneous `10`-digit decimal interval and minimal-polynomial certification for all `12`
decimal quintic entries `ω(280)..ω(291)` in `(batchRoots batch75).drop 4`. -/
theorem forall₂_drop_four_batchRoots_batch75 :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet 7 5 ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      ((batchRoots batch75).drop 4) ((batchEntries batch75).drop 4) :=
  forall₂_drop 4 forall₂_batchRoots_batch75

end ClosedFormsAndDecimalBounds

section QuadraticBinomialErrata

/-- Disproves the swapped sign and root assignments on the height-`7` quadratic compositions
`[5, 1]` and `[1, 5]`:
1. With sign `(+)`, `5 X^2 + 1` and `X^2 + 5` have empty real root multisets;
2. On `5 X^2 - 1` (`[5, 1]` with `(-)`), both `∓(-1 + 2 * Real.goldenRatio)` evaluate to `24`;
3. On `X^2 - 5` (`[1, 5]` with `(-)`), neither `∓(-1 + 2 * Real.goldenRatio) / 5` vanishes. -/
theorem table4_rows132_135_counterexample :
    ((C (5 : ℤ) * X ^ 2 + 1).map (Int.castRingHom ℝ)).roots = 0 ∧
      ((X ^ 2 + C (5 : ℤ)).map (Int.castRingHom ℝ)).roots = 0 ∧
      aeval (-(-1 + 2 * Real.goldenRatio)) (C 5 * X ^ 2 - 1 : ℤ[X]) = 24 ∧
      aeval (-1 + 2 * Real.goldenRatio) (C 5 * X ^ 2 - 1 : ℤ[X]) = 24 ∧
      aeval (-((-1 + 2 * Real.goldenRatio) / 5)) (X ^ 2 - C 5 : ℤ[X]) ≠ 0 ∧
      aeval ((-1 + 2 * Real.goldenRatio) / 5) (X ^ 2 - C 5 : ℤ[X]) ≠ 0 := by
  have hs5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_plus : ((C (5 : ℤ) * X ^ 2 + 1).map (Int.castRingHom ℝ)).roots = 0 := by
    simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 5) (b := 1) (by decide) one_pos
  have h1_plus : ((X ^ 2 + C (5 : ℤ)).map (Int.castRingHom ℝ)).roots = 0 := by
    simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 1) (b := 5) one_pos (by decide)
  have h5C : ∀ r : ℝ, (aeval r (C (5 : ℤ) : ℤ[X]) : ℝ) = 5 := fun r ↦ by
    rw [aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_ofNat]
  refine ⟨h5_plus, h1_plus, ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, map_mul, map_pow, map_one, aeval_X, ← sqrt_five_eq_golden, h5C]
    linear_combination 5 * hs5
  · simp only [map_sub, map_mul, map_pow, map_one, aeval_X, ← sqrt_five_eq_golden, h5C]
    linear_combination 5 * hs5
  · simp only [map_sub, map_pow, aeval_X, ← sqrt_five_eq_golden, h5C]
    have hval : (-(√(5 : ℝ) / 5)) ^ 2 - 5 = -24 / 5 := by linear_combination (1 / 25) * hs5
    rw [hval]
    norm_num
  · simp only [map_sub, map_pow, aeval_X, ← sqrt_five_eq_golden, h5C]
    have hval : (√(5 : ℝ) / 5) ^ 2 - 5 = -24 / 5 := by linear_combination (1 / 25) * hs5
    rw [hval]
    norm_num

/-- Sharp repair for the height-`7` quadratic binomials `[5, 1]` and `[1, 5]`:
`-1 + 2 * Real.goldenRatio = √5`, both `5 X^2 - 1` and `X^2 - 5` belong to `cantorPolySet 7 2`,
`5 X^2 - 1` has real root multiset `{-((-1 + 2φ) / 5), (-1 + 2φ) / 5}`, and `X^2 - 5` has real root
multiset `{-(-1 + 2φ), -1 + 2φ}`. -/
theorem table4_rows132_135_repaired :
    -1 + 2 * Real.goldenRatio = √5 ∧
      C (5 : ℤ) * X ^ 2 - 1 ∈ cantorPolySet 7 2 ∧
      (X ^ 2 - C (5 : ℤ)) ∈ cantorPolySet 7 2 ∧
      ((C (5 : ℤ) * X ^ 2 - 1).map (Int.castRingHom ℝ)).roots =
        {-((-1 + 2 * Real.goldenRatio) / 5), (-1 + 2 * Real.goldenRatio) / 5} ∧
      ((X ^ 2 - C (5 : ℤ)).map (Int.castRingHom ℝ)).roots =
        {-(-1 + 2 * Real.goldenRatio), -1 + 2 * Real.goldenRatio} := by
  have hnot5 : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨c, hc⟩
    have hc3 : c < 3 := by nlinarith
    interval_cases c <;> omega
  have hm51 : C (5 : ℤ) * X ^ 2 - 1 ∈ cantorPolySet 7 2 :=
    mem_cantorPolySet_quad_sub 5 1 7 (by decide) rfl (Nat.coprime_one_right _)
      (fun ⟨h, _⟩ ↦ hnot5 h) (by simp)
  have hm15 : (X ^ 2 - C (5 : ℤ)) ∈ cantorPolySet 7 2 :=
    mem_cantorPolySet_quad_sub 1 5 7 one_pos rfl (Nat.coprime_one_left _)
      (fun ⟨_, h⟩ ↦ hnot5 h) (by simp)
  have hr51 := (roots_C_mul_X_sq_sub_C_eq_of_pos (a := 5) (b := 1) (by decide) one_pos).1
  have hr15 := (roots_C_mul_X_sq_sub_C_eq_of_pos (a := 1) (b := 5) one_pos (by decide)).1
  have hdiv5 : √((1 : ℝ) / (5 : ℕ)) = (-1 + 2 * Real.goldenRatio) / 5 := by
    have hs5 : √(5 : ℝ) * √(5 : ℝ) = 5 := Real.mul_self_sqrt (by norm_num)
    rw [Nat.cast_ofNat, Real.sqrt_div zero_le_one, Real.sqrt_one, ← sqrt_five_eq_golden]
    field_simp
    linarith
  have hdiv1 : √((5 : ℝ) / (1 : ℕ)) = -1 + 2 * Real.goldenRatio := by
    rw [Nat.cast_one, div_one, sqrt_five_eq_golden]
  have hp51 : ((C (5 : ℤ) * X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom ℝ)).roots =
      {-√((1 : ℝ) / (5 : ℕ)), √((1 : ℝ) / (5 : ℕ))} := by
    simpa using hr51
  have hp15 : ((X ^ 2 - C (5 : ℤ) : ℤ[X]).map (Int.castRingHom ℝ)).roots =
      {-√((5 : ℝ) / (1 : ℕ)), √((5 : ℝ) / (1 : ℕ))} := by
    simpa using hr15
  have hinv5 : (√5)⁻¹ = (-1 + 2 * Real.goldenRatio) / 5 := by
    simpa [Nat.cast_ofNat, Real.sqrt_div zero_le_one, Real.sqrt_one] using hdiv5
  refine ⟨sqrt_five_eq_golden.symm, hm51, hm15, ?_, ?_⟩
  · simpa [hinv5] using hp51
  · simpa [sqrt_five_eq_golden, neg_add_rev, add_comm] using hp15

end QuadraticBinomialErrata

end Papers.arxiv_2307_10645
