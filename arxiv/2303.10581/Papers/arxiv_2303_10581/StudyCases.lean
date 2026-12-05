module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Carrasco, Héctor Ferrada, Cristóbal
   A. Navarro, Nancy Hitschfeld, "An Evaluation of GPU Filters for Accelerating the 2D Convex
   Hull", arXiv:2303.10581, https://arxiv.org/abs/2303.10581. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_10581/README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2303_10581.Defs
public import Papers.arxiv_2303_10581.OctagonGeometry
public import Papers.arxiv_2303_10581.ScanCompaction

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Study Cases and Non-Degenerate Witnesses (`arXiv:2303.10581`, Section 5)

Mathematical analysis of the geometric study cases from Section 5 of Carrasco, Ferrada, Navarro,
and Hitschfeld (*"An Evaluation of GPU Filters for Accelerating the 2D Convex Hull"*,
`arXiv:2303.10581`, `main.tex:360–375`), together with concrete non-degenerate joint-hypothesis
non-vacuity witnesses:

1. **Perfect Circumference — Worst Case (`main.tex:370–371`)**: every point on a circle
   `Metric.sphere c r` is an extreme point of `convexHull ℝ S`; consequently, the
   eight-vertex Manhattan octagon filter discards **zero** points (`selectedCount = n`) and all
   four compaction variants return the entire input array unchanged.
2. **Displaced Circumference — Intermediate Case (`main.tex:373–375`)**: formalization of the
   displaced-circumference annulus `{q | r - r * p ≤ dist q c ≤ r + r * p}`, its collapse to the
   circumference at `p = 0`, and the exact inradius threshold `R * √(2 + √2) / 2` guaranteeing
   that every inward-displaced point strictly inside the inscribed regular octagon is discarded.
3. **Non-Degenerate Witnesses**: explicit 10-point planar cloud (eight distinct octagon vertices,
   one strictly interior discarded point, and one exterior non-octagon extreme point retained) and
   an explicit 9-point Pythagorean circle configuration (`radius = 5`).

## References

* R. Carrasco, H. Ferrada, C. A. Navarro, N. Hitschfeld, *"An Evaluation of GPU Filters for
  Accelerating the 2D Convex Hull"*, `arXiv:2303.10581`, 2023.
-/

public section

namespace Papers.arxiv_2303_10581

/-! ### Study Case 2: Perfect Circumference — Worst Case (`main.tex:370–371`) -/

private theorem dist_sq_eq_coords (p c : EuclideanSpace ℝ (Fin 2)) :
    dist p c ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

/-- **Circumference Extreme-Point Theorem (Section 5, `main.tex:370–371`)**: for any radius `r : ℝ`
and any set `S ⊆ Metric.sphere c r` on the circumference centered at `c`, every point of `S` is an
extreme point of `convexHull ℝ S`. -/
theorem extremePoints_convexHull_of_subset_sphere {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ⊆ Metric.sphere c r) :
    (convexHull ℝ S).extremePoints ℝ = S := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro p hp
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ S hp, ?_⟩
  intro x hx y hy hseg
  obtain ⟨a, b, ha, hb, hab, hp_eq⟩ := hseg
  have hsub_ball : convexHull ℝ S ⊆ Metric.closedBall c r :=
    convexHull_min (hS.trans Metric.sphere_subset_closedBall) (convex_closedBall c r)
  have hx_le : dist x c ≤ r := Metric.mem_closedBall.mp (hsub_ball hx)
  have hy_le : dist y c ≤ r := Metric.mem_closedBall.mp (hsub_ball hy)
  have hp_eq_r : dist p c = r := Metric.mem_sphere.mp (hS hp)
  have hx_sq : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤ r ^ 2 := by
    rw [← dist_sq_eq_coords]
    exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := c)]) hx_le
  have hy_sq : (y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2 ≤ r ^ 2 := by
    rw [← dist_sq_eq_coords]
    exact sq_le_sq' (by linarith [dist_nonneg (x := y) (y := c)]) hy_le
  have hp_sq : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
    rw [← dist_sq_eq_coords, hp_eq_r]
  have hp0 : p 0 = a * x 0 + b * y 0 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp_eq.symm
    simpa [PiLp.add_apply, PiLp.smul_apply] using this
  have hp1 : p 1 = a * x 1 + b * y 1 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp_eq.symm
    simpa [PiLp.add_apply, PiLp.smul_apply] using this
  have hident : a * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) +
      b * ((y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2) - ((p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2) =
      a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    have hb_eq : b = 1 - a := by linarith
    rw [hp0, hp1, hb_eq]
    ring
  have hle0 : a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ≤ 0 := by
    rw [← hident, hp_sq]
    have h1 : a * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) ≤ a * r ^ 2 :=
      mul_le_mul_of_nonneg_left hx_sq (le_of_lt ha)
    have h2 : b * ((y 0 - c 0) ^ 2 + (y 1 - c 1) ^ 2) ≤ b * r ^ 2 :=
      mul_le_mul_of_nonneg_left hy_sq (le_of_lt hb)
    have h3 : a * r ^ 2 + b * r ^ 2 = r ^ 2 := by rw [← add_mul, hab, one_mul]
    linarith
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hdiff0 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 hab_pos) (by positivity)
  have hx0 : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hx1 : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hxy : x = y := point_ext hx0 hx1
  have hxp : x = p := by
    rw [← hp_eq, hxy, ← add_smul, hab, one_smul]
  exact ⟨hxp, hxy.symm.trans hxp⟩

/-- On a circumference `Metric.sphere c r`, every point in `S` is retained as a candidate by any
Manhattan octagon of `S`. -/
theorem circumference_isCandidate {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ⊆ Metric.sphere c r)
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (hoct : IsManhattanOctagon S oct)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) : isCandidate oct p := by
  have hext : p ∈ (convexHull ℝ S).extremePoints ℝ := by
    rw [extremePoints_convexHull_of_subset_sphere hS]
    exact hp
  exact (hoct.extremePoints_subset_candidates hext).2

/-- On a circumference `Metric.sphere c r`, `buildingFilter` marks every point `true`. -/
theorem circumference_buildingFilter_eq_true {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hpts : ∀ i : Fin n, pts i ∈ Metric.sphere c r)
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (hoct : IsManhattanOctagon (Set.range pts) oct)
    (i : Fin n) : buildingFilter pts oct i = true := by
  rw [buildingFilter_eq_true_iff]
  have hS : Set.range pts ⊆ Metric.sphere c r := by
    rintro _ ⟨j, rfl⟩
    exact hpts j
  exact circumference_isCandidate hS hoct ⟨i, rfl⟩

/-- **Worst-Case Zero-Filtering Theorem (Section 5, `main.tex:370–371`)**: when all `n` input
points lie on a circumference `Metric.sphere c r`, the octagon filter discards zero points
(`selectedCount = n`). -/
theorem circumference_selectedCount_eq {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hpts : ∀ i : Fin n, pts i ∈ Metric.sphere c r)
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (hoct : IsManhattanOctagon (Set.range pts) oct) :
    selectedCount (buildingFilter pts oct) = n := by
  rw [selectedCount_eq_card_filter]
  have hall : (Finset.univ.filter fun i : Fin n ↦ buildingFilter pts oct i = true) =
      Finset.univ := by
    ext i
    simp [circumference_buildingFilter_eq_true hpts hoct i]
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- On a circumference, Algorithm 1 (`filterPipeline`) returns the entire input sequence
unchanged (no points are discarded). -/
theorem circumference_filterPipeline_eq {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {pts : Fin n → EuclideanSpace ℝ (Fin 2)} (hn : 0 < n)
    (hpts : ∀ i : Fin n, pts i ∈ Metric.sphere c r) :
    filterPipeline pts hn = List.ofFn pts := by
  rw [filterPipeline_eq, thrustCopyCompact_eq_map_filter]
  have hfilt : (List.finRange n).filter (buildingFilter pts (findingPolygon pts hn)) =
      List.finRange n := by
    rw [List.filter_eq_self]
    intro i _
    exact circumference_buildingFilter_eq_true hpts (findingPolygon_isManhattanOctagon pts hn) i
  rw [hfilt]
  exact List.ext_getElem (by simp) (fun i _ _ ↦ by simp)

/-! ### Study Case 3: Displaced Circumference & Inscribed Octagon Inradius (`main.tex:373–375`) -/

/-- The displaced-circumference annulus from Section 5 (`main.tex:374`): points whose radial
distance from `c` lies in `[r - r * p, r + r * p]`. -/
def displacedCircumferenceAnnulus (c : EuclideanSpace ℝ (Fin 2)) (r p : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | r - r * p ≤ dist q c ∧ dist q c ≤ r + r * p}

/-- At displacement `p = 0`, the displaced circumference collapses to `Metric.sphere c r`. -/
theorem displacedCircumferenceAnnulus_zero (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    displacedCircumferenceAnnulus c r 0 = Metric.sphere c r := by
  ext q
  simp only [displacedCircumferenceAnnulus, Set.mem_ofPred_eq, mul_zero, sub_zero, add_zero,
    Metric.mem_sphere]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩⟩

/-- Regular inscribed eight-vertex octagon of circumradius `R` centered at `c`, with vertices at
angles `k * π / 4` (`k = 0, ..., 7`). -/
noncomputable def regularOctagon (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 8 :=
  let s := R * Real.sqrt 2 / 2
  ⟨![c + mkPoint R 0, c + mkPoint s s, c + mkPoint 0 R, c + mkPoint (-s) s,
     c + mkPoint (-R) 0, c + mkPoint (-s) (-s), c + mkPoint 0 (-R), c + mkPoint s (-s)]⟩

/-- If `S ⊆ Metric.closedBall c R` contains all eight vertices of `regularOctagon c R`, then
`regularOctagon c R` is a valid Manhattan octagon of `S`. -/
theorem regularOctagon_isManhattanOctagon {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ⊆ Metric.closedBall c R)
    (hverts : ∀ k : Fin 8, regularOctagon c R k ∈ S) :
    IsManhattanOctagon S (regularOctagon c R) := by
  have hR : 0 ≤ R := le_trans dist_nonneg (Metric.mem_closedBall.mp (hS (hverts 0)))
  rw [isManhattanOctagon_iff_octScore_max]
  refine ⟨hverts, ?_⟩
  intro k p hp
  have hdist : dist p c ≤ R := Metric.mem_closedBall.mp (hS hp)
  have hsq : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ R ^ 2 := by
    rw [← dist_sq_eq_coords]
    exact sq_le_sq' (by linarith [dist_nonneg (x := p) (y := c)]) hdist
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0_bound : |p 0 - c 0| ≤ R := by
    have : (p 0 - c 0) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p 1 - c 1)]
    exact abs_le_of_sq_le_sq this hR
  have h1_bound : |p 1 - c 1| ≤ R := by
    have : (p 1 - c 1) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (p 0 - c 0)]
    exact abs_le_of_sq_le_sq this hR
  have hsum_bound : |p 0 - c 0 + (p 1 - c 1)| ≤ R * Real.sqrt 2 := by
    have h1 : (p 0 - c 0 + (p 1 - c 1)) ^ 2 ≤ (R * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, hsqrt2]
      nlinarith [sq_nonneg ((p 0 - c 0) - (p 1 - c 1))]
    exact abs_le_of_sq_le_sq h1 (by positivity)
  have hdiff_bound : |p 0 - c 0 - (p 1 - c 1)| ≤ R * Real.sqrt 2 := by
    have h1 : (p 0 - c 0 - (p 1 - c 1)) ^ 2 ≤ (R * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, hsqrt2]
      nlinarith [sq_nonneg ((p 0 - c 0) + (p 1 - c 1))]
    exact abs_le_of_sq_le_sq h1 (by positivity)
  have ha0 := abs_le.mp h0_bound
  have ha1 := abs_le.mp h1_bound
  have has := abs_le.mp hsum_bound
  have had := abs_le.mp hdiff_bound
  match k with
  | 0 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 1 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 2 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 3 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 4 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 5 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 6 => simp [regularOctagon, PiLp.add_apply]; linarith
  | 7 => simp [regularOctagon, PiLp.add_apply]; linarith

/-- **Inscribed Octagon Inradius Filtering Bound (Section 5, Study Case 3, `main.tex:373–375`)**:
every point `q` at distance strictly less than the regular octagon's inradius
`R * √(2 + √2) / 2` (`= R * cos (π / 8)`) from `c` lies strictly inside `regularOctagon c R` and is
therefore discarded by the filter (`¬ isCandidate (regularOctagon c R) q`). -/
theorem regularOctagon_strictlyInOctagon_of_dist_lt {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq : dist q c < R * (Real.sqrt (2 + Real.sqrt 2) / 2)) :
    strictlyInOctagonHalfPlanes (regularOctagon c R) q ∧ ¬ isCandidate (regularOctagon c R) q := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfac_pos : 0 < Real.sqrt (2 + Real.sqrt 2) / 2 := by positivity
  have hR : 0 < R := by
    have hmul : 0 < R * (Real.sqrt (2 + Real.sqrt 2) / 2) := lt_of_le_of_lt dist_nonneg hq
    exact pos_of_mul_pos_left hmul (le_of_lt hfac_pos)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hin_sq : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  set x := q 0 - c 0
  set y := q 1 - c 1
  have hxy_sq : x ^ 2 + y ^ 2 < R ^ 2 * ((2 + Real.sqrt 2) / 4) := by
    have hq_sq : dist q c ^ 2 < (R * (Real.sqrt (2 + Real.sqrt 2) / 2)) ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := q) (y := c),
        show (0 : ℝ) < R * (Real.sqrt (2 + Real.sqrt 2) / 2) by positivity]) hq
    rw [dist_sq_eq_coords] at hq_sq
    calc x ^ 2 + y ^ 2 < (R * (Real.sqrt (2 + Real.sqrt 2) / 2)) ^ 2 := hq_sq
      _ = R ^ 2 * (Real.sqrt (2 + Real.sqrt 2) ^ 2 / 4) := by ring
      _ = R ^ 2 * ((2 + Real.sqrt 2) / 4) := by rw [hin_sq]
  -- For any unit-scaled normal `(a, b)` with `a^2 + b^2 = 2 - √2`, Cauchy–Schwarz gives
  -- `|a * x + b * y| < R * √2 / 2`.
  have hcs : ∀ (a b : ℝ), a ^ 2 + b ^ 2 = 2 - Real.sqrt 2 →
      a * x + b * y < R * Real.sqrt 2 / 2 := by
    intro a b hab
    have hsq : (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (a * y - b * x)]
    have hab_pos : 0 < 2 - Real.sqrt 2 := by nlinarith
    have hlt : (a * x + b * y) ^ 2 < (R * Real.sqrt 2 / 2) ^ 2 := by
      calc (a * x + b * y) ^ 2
          ≤ (2 - Real.sqrt 2) * (x ^ 2 + y ^ 2) := by rwa [hab] at hsq
        _ < (2 - Real.sqrt 2) * (R ^ 2 * ((2 + Real.sqrt 2) / 4)) :=
            mul_lt_mul_of_pos_left hxy_sq hab_pos
        _ = R ^ 2 * (2 / 4) := by nlinarith [hs2_sq]
        _ = (R * Real.sqrt 2 / 2) ^ 2 := by nlinarith [hs2_sq]
    have hrhs_pos : 0 < R * Real.sqrt 2 / 2 := by positivity
    nlinarith [sq_nonneg (a * x + b * y)]
  have hnorm1 : (Real.sqrt 2 / 2) ^ 2 + (1 - Real.sqrt 2 / 2) ^ 2 = 2 - Real.sqrt 2 := by
    nlinarith [hs2_sq]
  have hnorm2 : (1 - Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 2 - Real.sqrt 2 := by
    nlinarith [hs2_sq]
  have hstrict : strictlyInOctagonHalfPlanes (regularOctagon c R) q := by
    rw [strictlyInOctagonHalfPlanes_iff]
    intro k
    match k with
    | 0 =>
      have h1 := hcs (Real.sqrt 2 / 2) (1 - Real.sqrt 2 / 2) hnorm1
      change 0 < cross2D (regularOctagon c R 1 - regularOctagon c R 0) (q - regularOctagon c R 0)
      have hident : cross2D (regularOctagon c R 1 - regularOctagon c R 0)
          (q - regularOctagon c R 0) =
          R * (R * Real.sqrt 2 / 2 - ((Real.sqrt 2 / 2) * x + (1 - Real.sqrt 2 / 2) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 1 =>
      have h1 := hcs (1 - Real.sqrt 2 / 2) (Real.sqrt 2 / 2) hnorm2
      change 0 < cross2D (regularOctagon c R 2 - regularOctagon c R 1) (q - regularOctagon c R 1)
      have hident : cross2D (regularOctagon c R 2 - regularOctagon c R 1)
          (q - regularOctagon c R 1) =
          R * (R * Real.sqrt 2 / 2 - ((1 - Real.sqrt 2 / 2) * x + (Real.sqrt 2 / 2) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, Matrix.cons_val_one, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 2 =>
      have h1 := hcs (-(1 - Real.sqrt 2 / 2)) (Real.sqrt 2 / 2) (by linarith [hnorm2])
      change 0 < cross2D (regularOctagon c R 3 - regularOctagon c R 2) (q - regularOctagon c R 2)
      have hident : cross2D (regularOctagon c R 3 - regularOctagon c R 2)
          (q - regularOctagon c R 2) =
          R * (R * Real.sqrt 2 / 2 - ((-(1 - Real.sqrt 2 / 2)) * x + (Real.sqrt 2 / 2) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 3 =>
      have h1 := hcs (-(Real.sqrt 2 / 2)) (1 - Real.sqrt 2 / 2) (by linarith [hnorm1])
      change 0 < cross2D (regularOctagon c R 4 - regularOctagon c R 3) (q - regularOctagon c R 3)
      have hident : cross2D (regularOctagon c R 4 - regularOctagon c R 3)
          (q - regularOctagon c R 3) =
          R * (R * Real.sqrt 2 / 2 - ((-(Real.sqrt 2 / 2)) * x + (1 - Real.sqrt 2 / 2) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 4 =>
      have h1 := hcs (-(Real.sqrt 2 / 2)) (-(1 - Real.sqrt 2 / 2)) (by linarith [hnorm1])
      change 0 < cross2D (regularOctagon c R 5 - regularOctagon c R 4) (q - regularOctagon c R 4)
      have hident : cross2D (regularOctagon c R 5 - regularOctagon c R 4)
          (q - regularOctagon c R 4) =
          R * (R * Real.sqrt 2 / 2 -
            ((-(Real.sqrt 2 / 2)) * x + (-(1 - Real.sqrt 2 / 2)) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 5 =>
      have h1 := hcs (-(1 - Real.sqrt 2 / 2)) (-(Real.sqrt 2 / 2)) (by linarith [hnorm2])
      change 0 < cross2D (regularOctagon c R 6 - regularOctagon c R 5) (q - regularOctagon c R 5)
      have hident : cross2D (regularOctagon c R 6 - regularOctagon c R 5)
          (q - regularOctagon c R 5) =
          R * (R * Real.sqrt 2 / 2 -
            ((-(1 - Real.sqrt 2 / 2)) * x + (-(Real.sqrt 2 / 2)) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 6 =>
      have h1 := hcs (1 - Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) (by linarith [hnorm2])
      change 0 < cross2D (regularOctagon c R 7 - regularOctagon c R 6) (q - regularOctagon c R 6)
      have hident : cross2D (regularOctagon c R 7 - regularOctagon c R 6)
          (q - regularOctagon c R 6) =
          R * (R * Real.sqrt 2 / 2 -
            ((1 - Real.sqrt 2 / 2) * x + (-(Real.sqrt 2 / 2)) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
    | 7 =>
      have h1 := hcs (Real.sqrt 2 / 2) (-(1 - Real.sqrt 2 / 2)) (by linarith [hnorm1])
      change 0 < cross2D (regularOctagon c R 0 - regularOctagon c R 7) (q - regularOctagon c R 7)
      have hident : cross2D (regularOctagon c R 0 - regularOctagon c R 7)
          (q - regularOctagon c R 7) =
          R * (R * Real.sqrt 2 / 2 -
            ((Real.sqrt 2 / 2) * x + (-(1 - Real.sqrt 2 / 2)) * y)) := by
        simp only [regularOctagon, cross2D_eq_det, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val, Matrix.cons_val_zero, mkPoint_zero, mkPoint_one, x, y]
        ring
      rw [hident]
      exact mul_pos hR (sub_pos.mpr h1)
  exact ⟨hstrict, fun hc ↦ (isStrictCandidate_iff _ _).mp
    (isCandidate_imp_isStrictCandidate hc) hstrict⟩

/-! ### Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete non-degenerate 10-point 2D dataset: eight distinct octagon vertices at
`(±10, 0), (0, ±10), (±7, ±7)`, one strictly interior point `(1, 1)` (discarded), and one exterior
non-octagon convex-hull point `(9, 4)` (retained). -/
def sampleCloud10 : Fin 10 → EuclideanSpace ℝ (Fin 2)
  | 0 => mkPoint 10 0
  | 1 => mkPoint 7 7
  | 2 => mkPoint 0 10
  | 3 => mkPoint (-7) 7
  | 4 => mkPoint (-10) 0
  | 5 => mkPoint (-7) (-7)
  | 6 => mkPoint 0 (-10)
  | 7 => mkPoint 7 (-7)
  | 8 => mkPoint 1 1
  | 9 => mkPoint 9 4

/-- Explicit eight-vertex octagon of `sampleCloud10`. -/
def sampleOctagon : Polygon (EuclideanSpace ℝ (Fin 2)) 8 :=
  ⟨fun k ↦ sampleCloud10 (Fin.castAdd 2 k)⟩

/-- **Non-Degenerate Filtering Witness**: on `sampleCloud10`, `sampleOctagon` satisfies
`IsManhattanOctagon` with eight pairwise distinct vertices, strictly discards the interior point
`(1, 1)`, retains the exterior non-octagon point `(9, 4)`, achieves strict filtering
(`selectedCount = 9 < 10`), and agrees across all four compaction variants (with `segSize = 3`)
while preserving `convexHull ℝ (Set.range sampleCloud10)`. -/
theorem nondegenerate_filter_witness :
    IsManhattanOctagon (Set.range sampleCloud10) sampleOctagon ∧
      Function.Injective sampleOctagon.vertices ∧
      strictlyInOctagonHalfPlanes sampleOctagon (mkPoint 1 1) ∧
      ¬ isCandidate sampleOctagon (mkPoint 1 1) ∧
      isCandidate sampleOctagon (mkPoint 9 4) ∧
      ¬ inOctagonHalfPlanes sampleOctagon (mkPoint 9 4) ∧
      selectedCount (buildingFilter sampleCloud10 sampleOctagon) = 9 ∧
      List.ofFn (proposedFilterCompact sampleCloud10
        (buildingFilter sampleCloud10 sampleOctagon) 3 (mkPoint 0 0)) =
        thrustCopyCompact sampleCloud10 (buildingFilter sampleCloud10 sampleOctagon) ∧
      convexHull ℝ {p | p ∈ thrustCopyCompact sampleCloud10
        (buildingFilter sampleCloud10 sampleOctagon)} =
        convexHull ℝ (Set.range sampleCloud10) := by
  have hoct : IsManhattanOctagon (Set.range sampleCloud10) sampleOctagon := by
    rw [isManhattanOctagon_iff_octScore_max]
    refine ⟨fun k ↦ ⟨Fin.castAdd 2 k, rfl⟩, ?_⟩
    rintro k _ ⟨i, rfl⟩
    match k with
    | 0 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 1 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 2 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 3 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 4 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 5 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 6 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
    | 7 => fin_cases i <;> simp [sampleOctagon, sampleCloud10] <;> norm_num
  have hinj : Function.Injective sampleOctagon.vertices := by
    intro a b hab
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hab
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hab
    fin_cases a <;> fin_cases b <;>
      simp [sampleOctagon, sampleCloud10] at h0 h1 <;>
      first | rfl | (exfalso; linarith)
  have hint : strictlyInOctagonHalfPlanes sampleOctagon (mkPoint 1 1) := by
    rw [strictlyInOctagonHalfPlanes_iff]
    intro k
    fin_cases k <;> simp [sampleOctagon, sampleCloud10, cross2D_eq_det, PiLp.sub_apply] <;> norm_num
  have hdisc : ¬ isCandidate sampleOctagon (mkPoint 1 1) :=
    fun hc ↦ (isStrictCandidate_iff _ _).mp (isCandidate_imp_isStrictCandidate hc) hint
  have hout : ¬ inOctagonHalfPlanes sampleOctagon (mkPoint 9 4) := by
    rw [inOctagonHalfPlanes_iff]
    intro hall
    have h0 := hall 0
    simp [sampleOctagon, sampleCloud10, cross2D_eq_det, PiLp.sub_apply] at h0
    norm_num at h0
  have hcand9 : isCandidate sampleOctagon (mkPoint 9 4) :=
    (isCandidate_iff sampleOctagon (mkPoint 9 4)).mpr (Or.inr hout)
  have hflag : ∀ i : Fin 10,
      buildingFilter sampleCloud10 sampleOctagon i = true ↔ i ≠ 8 := by
    intro i
    rw [buildingFilter_eq_true_iff]
    have hv : ∀ k : Fin 8, isCandidate sampleOctagon (sampleCloud10 (Fin.castAdd 2 k)) :=
      fun k ↦ isCandidate_vertex sampleOctagon k
    match i with
    | 0 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 0⟩
    | 1 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 1⟩
    | 2 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 2⟩
    | 3 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 3⟩
    | 4 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 4⟩
    | 5 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 5⟩
    | 6 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 6⟩
    | 7 => exact ⟨fun _ ↦ by decide, fun _ ↦ hv 7⟩
    | 8 => simp [sampleCloud10, hdisc]
    | 9 => simp [sampleCloud10, hcand9]
  have hcount : selectedCount (buildingFilter sampleCloud10 sampleOctagon) = 9 := by
    rw [selectedCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin 10 ↦
        buildingFilter sampleCloud10 sampleOctagon i = true) = Finset.univ.erase 8 := by
      ext i
      simp [hflag i]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hprop := ofFn_proposedFilterCompact_eq_thrustCopyCompact sampleCloud10
    (buildingFilter sampleCloud10 sampleOctagon) (by omega : 0 < 3) (mkPoint 0 0)
  have hhull : convexHull ℝ {p | p ∈ thrustCopyCompact sampleCloud10
      (buildingFilter sampleCloud10 sampleOctagon)} =
      convexHull ℝ (Set.range sampleCloud10) := by
    have hset : {p | p ∈ thrustCopyCompact sampleCloud10
        (buildingFilter sampleCloud10 sampleOctagon)} =
        {p ∈ Set.range sampleCloud10 | isCandidate sampleOctagon p} := by
      ext p
      rw [Set.mem_ofPred_eq, mem_thrustCopyCompact_iff]
      constructor
      · rintro ⟨i, hfi, rfl⟩
        exact ⟨⟨i, rfl⟩, (buildingFilter_eq_true_iff sampleCloud10 sampleOctagon i).mp hfi⟩
      · rintro ⟨⟨i, rfl⟩, hc⟩
        exact ⟨i, (buildingFilter_eq_true_iff sampleCloud10 sampleOctagon i).mpr hc, rfl⟩
    rw [hset]
    exact hoct.convexHull_candidates_eq
  exact ⟨hoct, hinj, hint, hdisc, hcand9, hout, hcount, hprop, hhull⟩

/-- Concrete 9-point configuration on the circle `Metric.sphere 0 5` of radius `5` (using the
Pythagorean triple `3² + 4² = 5²`). -/
def circleCloud9 : Fin 9 → EuclideanSpace ℝ (Fin 2)
  | 0 => mkPoint 5 0
  | 1 => mkPoint 4 3
  | 2 => mkPoint 3 4
  | 3 => mkPoint 0 5
  | 4 => mkPoint (-3) 4
  | 5 => mkPoint (-5) 0
  | 6 => mkPoint (-3) (-4)
  | 7 => mkPoint 0 (-5)
  | 8 => mkPoint 3 (-4)

/-- **Circumference Worst-Case Non-Vacuity Witness**: all nine distinct points of `circleCloud9`
lie on `Metric.sphere 0 5`, every point is an extreme point of `convexHull ℝ (Set.range
circleCloud9)`, and `filterPipeline` discards zero points (`selectedCount = 9`). -/
theorem circumference_nonvacuity_witness :
    Function.Injective circleCloud9 ∧
      (∀ i : Fin 9, circleCloud9 i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 5) ∧
      (convexHull ℝ (Set.range circleCloud9)).extremePoints ℝ = Set.range circleCloud9 ∧
      selectedCount (buildingFilter circleCloud9 (findingPolygon circleCloud9 (by omega))) = 9 := by
  have hinj : Function.Injective circleCloud9 := by
    intro a b hab
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hab
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hab
    fin_cases a <;> fin_cases b <;>
      simp [circleCloud9] at h0 h1 <;> first | rfl | (exfalso; linarith)
  have hsphere : ∀ i : Fin 9, circleCloud9 i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 5 := by
    intro i
    rw [Metric.mem_sphere]
    have hsq : dist (circleCloud9 i) 0 ^ 2 = 5 ^ 2 := by
      rw [dist_sq_eq_coords]
      fin_cases i <;> simp [circleCloud9] <;> norm_num
    nlinarith [dist_nonneg (x := circleCloud9 i) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  have hS : Set.range circleCloud9 ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 5 := by
    rintro _ ⟨i, rfl⟩
    exact hsphere i
  exact ⟨hinj, hsphere,
    extremePoints_convexHull_of_subset_sphere hS,
    circumference_selectedCount_eq hsphere
      (findingPolygon_isManhattanOctagon circleCloud9 (by omega))⟩

end Papers.arxiv_2303_10581
