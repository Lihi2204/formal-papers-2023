module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.DiscreteNumericalBounds

/-!
# Barycentric Branch-and-Bound Infrastructure for Lower Bounds on $C^s(S)$

This module provides reusable barycentric cylinder-tree pruning (`disjointTestBary`,
`cylUpperBary`, `sierpinskiMeasure_le_cylUpperBary`) and rational certificate checking
(`CsCertBary`, `checkCsCertBary`, `CsBoundBary`) for certified lower bounds on
$C^s(S) = \inf_{(x, d) \in S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]} \theta_{\mu^*}^s(x, d)^{-1}$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section BarycentricCylUpper

/-- Radius bound $(1/2)^L (\sqrt{3}/3) \le \mathrm{baryErrN}\, L\, D / D$. -/
@[expose]
def baryErrN (L D : ℕ) : ℕ :=
  (D * 17320509 + (2 ^ L * 30000000 - 1)) / (2 ^ L * 30000000)

lemma baryErrN_spec (L D : ℕ) (hD : 0 < D) :
    (1 / 2 : ℝ) ^ L * (Real.sqrt 3 / 3) ≤ (baryErrN L D : ℝ) / D := by
  have hm : 0 < 2 ^ L * 30000000 := by positivity
  have hdiv : D * 17320509 ≤ baryErrN L D * (2 ^ L * 30000000) := by
    have heq := Nat.div_add_mod (D * 17320509 + (2 ^ L * 30000000 - 1)) (2 ^ L * 30000000)
    have hlt := Nat.mod_lt (D * 17320509 + (2 ^ L * 30000000 - 1)) hm
    dsimp [baryErrN]
    rw [mul_comm] at heq
    omega
  have hdivR : (D : ℝ) * 17320509 ≤ (baryErrN L D : ℝ) * ((2 : ℝ) ^ L * 30000000) := by
    exact_mod_cast hdiv
  have hs3 : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hstep : (1 / 2 : ℝ) ^ L * (Real.sqrt 3 / 3) ≤
      (17320509 : ℝ) / ((2 : ℝ) ^ L * 30000000) := by
    rw [one_div, inv_pow, mul_comm ((2 ^ L : ℝ)⁻¹), div_eq_mul_inv, mul_assoc,
      ← mul_inv, mul_comm 3, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
  refine hstep.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hD)]
  linarith

private lemma sierpinskiSubtriangle_barycenter_dist_le_local (w : Word (Fin 3))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sierpinskiSubtriangle w) :
    dist z (wordMap sierpinskiSim w sierpinskiBarycenter) ≤
      (1 / 2 : ℝ) ^ w.length * (Real.sqrt 3 / 3) := by
  have hsub : sierpinskiSubtriangle w ⊆
      Metric.closedBall (wordMap sierpinskiSim w sierpinskiBarycenter)
        ((1 / 2 : ℝ) ^ w.length * (Real.sqrt 3 / 3)) := by
    refine sierpinskiSubtriangle_subset_closedBall_of_vertices ?_ ?_ ?_ <;>
    · rw [dist_wordMap_sierpinskiSim, dist_sierpinskiVertex_sierpinskiBarycenter]
  exact Metric.mem_closedBall.mp (hsub hz)

/-- Pure `Nat` barycentric disjointness test for subtriangle `(a, b)` at scale `p2` against
the closed ball centered at `triPt (cu/cd) (cv/cd)` of radius `rn/rd`, using the tight
subtriangle circumradius `(1 / p2) * (\sqrt{3}/3) < 5774 / (10000 * p2)`. -/
@[expose]
def disjointTestBary (cu cv cd rn rd : ℕ) (a b p2 : ℕ) : Bool :=
  let rhs := (rn * 10000 * p2 + 5774 * rd) * (3 * cd)
  2 * (rhs * rhs) <
    triNormSqTwo ((3 * a + 1) * cd) (cu * (3 * p2)) ((3 * b + 1) * cd) (cv * (3 * p2)) *
      ((10000 * rd) * (10000 * rd))

/-- Barycentric cylinder-tree upper counter returning $3^{\text{depth}}$ times an upper bound on
$\mu^*(S_w \cap B)$. -/
@[expose]
def cylUpperBary (cu cv cd rn rd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, a, b, p2 =>
    if disjointTestBary cu cv cd rn rd a b p2 then 0
    else if insideTest cu cv cd rn rd a b p2 then 3 ^ fuel
    else match fuel with
      | 0 => 1
      | fuel' + 1 =>
          cylUpperBary cu cv cd rn rd fuel' (2 * a) (2 * b) (2 * p2) +
          cylUpperBary cu cv cd rn rd fuel' (2 * a + 1) (2 * b) (2 * p2) +
          cylUpperBary cu cv cd rn rd fuel' (2 * a) (2 * b + 1) (2 * p2)

private lemma dist_sq_barycenter_eq {cu cv cd : ℕ} (hcd : 0 < cd) (w : Word (Fin 3)) :
    let u := (((3 * (wordCoord w).1 + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ w.length))
    let v := (((3 * (wordCoord w).2 + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ w.length))
    let q := triNormSqTwo ((3 * (wordCoord w).1 + 1) * cd) (cu * (3 * 2 ^ w.length))
      ((3 * (wordCoord w).2 + 1) * cd) (cv * (3 * 2 ^ w.length))
    2 * dist (triPt u v) (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 =
      (q : ℝ) / (((3 * (2 : ℝ) ^ w.length * cd) ^ 2)) := by
  intro u v q
  rw [dist_sq_triPt]
  have h2 : (2 : ℝ) ^ w.length ≠ 0 := by positivity
  have hcd0 : (cd : ℝ) ≠ 0 := by positivity
  have hq : (q : ℝ) = ((triNormSqTwo ((3 * (wordCoord w).1 + 1) * cd)
      (cu * (3 * 2 ^ w.length)) ((3 * (wordCoord w).2 + 1) * cd)
      (cv * (3 * 2 ^ w.length)) : ℤ) : ℝ) := by
    norm_cast
  rw [hq, triNormSqTwo_cast]
  push_cast
  have hdu : u - (cu : ℝ) / cd =
      ((((3 * (wordCoord w).1 + 1 : ℕ) : ℝ) * cd - cu * (3 * (2 : ℝ) ^ w.length)) /
        (3 * (2 : ℝ) ^ w.length * cd)) := by
    dsimp [u]; push_cast; field_simp
  have hdv : v - (cv : ℝ) / cd =
      ((((3 * (wordCoord w).2 + 1 : ℕ) : ℝ) * cd - cv * (3 * (2 : ℝ) ^ w.length)) /
        (3 * (2 : ℝ) ^ w.length * cd)) := by
    dsimp [v]; push_cast; field_simp
  rw [hdu, hdv]
  field_simp
  push_cast
  ring

private lemma disjoint_closedBall_of_disjointTestBary {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) (w : Word (Fin 3))
    (htest : disjointTestBary cu cv cd rn rd (wordCoord w).1 (wordCoord w).2
      (2 ^ w.length) = true) :
    Disjoint (sierpinskiCylinder w)
      (Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd)) := by
  simp only [disjointTestBary, decide_eq_true_eq] at htest
  let bw := wordMap sierpinskiSim w sierpinskiBarycenter
  let c := triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)
  have hbw_eq : bw = triPt
      (((3 * (wordCoord w).1 + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ w.length))
      (((3 * (wordCoord w).2 + 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ w.length)) := by
    dsimp [bw]
    rw [sierpinskiBarycenter_eq_triPt, wordMap_triPt]
    congr 1 <;> push_cast <;> field_simp
  have hltR : 2 * (((rn : ℝ) * 10000 * (2 : ℝ) ^ w.length + 5774 * rd) * (3 * cd)) ^ 2 <
      (triNormSqTwo ((3 * (wordCoord w).1 + 1) * cd) (cu * (3 * 2 ^ w.length))
        ((3 * (wordCoord w).2 + 1) * cd) (cv * (3 * 2 ^ w.length)) : ℝ) *
        (10000 * (rd : ℝ)) ^ 2 := by
    have hlt' : ((2 * (((rn * 10000 * 2 ^ w.length + 5774 * rd) * (3 * cd)) *
        ((rn * 10000 * 2 ^ w.length + 5774 * rd) * (3 * cd))) : ℕ) : ℝ) <
        ((triNormSqTwo ((3 * (wordCoord w).1 + 1) * cd) (cu * (3 * 2 ^ w.length))
          ((3 * (wordCoord w).2 + 1) * cd) (cv * (3 * 2 ^ w.length)) *
          ((10000 * rd) * (10000 * rd)) : ℕ) : ℝ) := by
      exact_mod_cast htest
    push_cast at hlt'
    linarith
  have hgt_sq : ((rn : ℝ) / rd + (5774 : ℝ) / (10000 * (2 : ℝ) ^ w.length)) ^ 2 <
      dist bw c ^ 2 := by
    have h00 := dist_sq_barycenter_eq (cu := cu) (cv := cv) hcd w
    dsimp only at h00
    rw [← hbw_eq] at h00
    have h2lt : 2 * ((rn : ℝ) / rd + (5774 : ℝ) / (10000 * (2 : ℝ) ^ w.length)) ^ 2 <
        2 * dist bw c ^ 2 := by
      rw [h00, lt_div_iff₀ (by positivity)]
      calc 2 * ((rn : ℝ) / rd + (5774 : ℝ) / (10000 * (2 : ℝ) ^ w.length)) ^ 2 *
            (3 * (2 : ℝ) ^ w.length * cd) ^ 2
          = 2 * (((rn : ℝ) * 10000 * (2 : ℝ) ^ w.length + 5774 * rd) * (3 * cd)) ^ 2 /
              (10000 * (rd : ℝ)) ^ 2 := by field_simp
        _ < (triNormSqTwo ((3 * (wordCoord w).1 + 1) * cd) (cu * (3 * 2 ^ w.length))
              ((3 * (wordCoord w).2 + 1) * cd) (cv * (3 * 2 ^ w.length)) : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]; exact hltR
    linarith
  have hgt : (rn : ℝ) / rd + (5774 : ℝ) / (10000 * (2 : ℝ) ^ w.length) < dist bw c :=
    lt_of_pow_lt_pow_left₀ 2 dist_nonneg hgt_sq
  have hs3 : (1 / 2 : ℝ) ^ w.length * (Real.sqrt 3 / 3) ≤
      (5774 : ℝ) / (10000 * (2 : ℝ) ^ w.length) := by
    have hlt3 : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
    have h3 : Real.sqrt 3 / 3 ≤ (5774 / 10000 : ℝ) := by linarith
    rw [one_div, inv_pow, mul_comm ((2 ^ w.length : ℝ)⁻¹),
      show (5774 : ℝ) / (10000 * (2 : ℝ) ^ w.length) =
        (5774 / 10000 : ℝ) * (2 ^ w.length : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  rw [Set.disjoint_left]
  intro y hy hyB
  rw [Metric.mem_closedBall] at hyB
  have hdy : dist y bw ≤ (1 / 2 : ℝ) ^ w.length * (Real.sqrt 3 / 3) :=
    sierpinskiSubtriangle_barycenter_dist_le_local w
      (sierpinskiCylinder_subset_sierpinskiSubtriangle w hy)
  have htri : dist bw c ≤ dist bw y + dist y c := dist_triangle bw y c
  rw [dist_comm bw y] at htri
  linarith

private lemma injective_wordMap_sierpinskiSim_local :
    ∀ w : Word (Fin 3), Function.Injective (wordMap sierpinskiSim w)
  | [] => fun _ _ h ↦ h
  | a :: w => fun _ _ h ↦ injective_wordMap_sierpinskiSim_local w ((injective_sierpinskiSim a) h)

private lemma sierpinskiMeasure_cylinder_inter_split_local (w : Word (Fin 3))
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    sierpinskiMeasure (sierpinskiCylinder w ∩ B) =
      sierpinskiMeasure (sierpinskiCylinder (w ++ [0]) ∩ B) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [1]) ∩ B) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [2]) ∩ B) := by
  have hsplit : sierpinskiCylinder w ∩ B =
      (sierpinskiCylinder (w ++ [0]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [1]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [2]) ∩ B) := by
    rw [sierpinskiCylinder_eq_union_children w]
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hm : ∀ i : Fin 3, MeasurableSet (sierpinskiCylinder (w ++ [i]) ∩ B) := fun i ↦
    (isCompact_sierpinskiCylinder _).isClosed.measurableSet.inter hB
  have hsub : ∀ i j : Fin 3, i ≠ j →
      (sierpinskiCylinder (w ++ [i]) ∩ sierpinskiCylinder (w ++ [j])).Subsingleton := by
    intro i j hij
    have hinj := injective_wordMap_sierpinskiSim_local w
    rw [sierpinskiCylinder_append, sierpinskiCylinder_append, ← Set.image_inter hinj,
      sierpinskiCylinder_inter_eq_singleton hij]
    exact Set.subsingleton_singleton.image _
  have hnull : ∀ i j : Fin 3, i ≠ j →
      sierpinskiMeasure ((sierpinskiCylinder (w ++ [i]) ∩ B) ∩
        (sierpinskiCylinder (w ++ [j]) ∩ B)) = 0 := by
    intro i j hij
    rcases (hsub i j hij).eq_empty_or_singleton with h0 | ⟨p, hp⟩
    · have hemp : (sierpinskiCylinder (w ++ [i]) ∩ B) ∩
          (sierpinskiCylinder (w ++ [j]) ∩ B) = ∅ :=
        Set.eq_empty_of_subset_empty (fun x hx ↦ h0 ▸ ⟨hx.1.1, hx.2.1⟩)
      rw [hemp, measure_empty]
    · have hpt : sierpinskiMeasure {p} = 0 := by
        rw [← Metric.sphere_zero (x := p)]
        exact sierpinskiMeasure_sphere_eq_zero p 0
      exact measure_mono_null (fun x hx ↦ hp ▸ Set.mem_inter hx.1.1 hx.2.1) hpt
  have h01 : sierpinskiMeasure ((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [1]) ∩ B)) =
      sierpinskiMeasure (sierpinskiCylinder (w ++ [0]) ∩ B) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [1]) ∩ B) := by
    have h := measure_union_add_inter (μ := sierpinskiMeasure)
      (sierpinskiCylinder (w ++ [0]) ∩ B) (hm 1)
    rw [hnull 0 1 (by decide), add_zero] at h
    exact h
  have h012 : sierpinskiMeasure (((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
      (sierpinskiCylinder (w ++ [1]) ∩ B)) ∪
      (sierpinskiCylinder (w ++ [2]) ∩ B)) =
      sierpinskiMeasure ((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
        (sierpinskiCylinder (w ++ [1]) ∩ B)) +
      sierpinskiMeasure (sierpinskiCylinder (w ++ [2]) ∩ B) := by
    have h := measure_union_add_inter (μ := sierpinskiMeasure)
      ((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
        (sierpinskiCylinder (w ++ [1]) ∩ B)) (hm 2)
    have hinter0 : sierpinskiMeasure (((sierpinskiCylinder (w ++ [0]) ∩ B) ∪
        (sierpinskiCylinder (w ++ [1]) ∩ B)) ∩ (sierpinskiCylinder (w ++ [2]) ∩ B)) = 0 := by
      rw [Set.union_inter_distrib_right]
      exact measure_union_null (hnull 0 2 (by decide)) (hnull 1 2 (by decide))
    rw [hinter0, add_zero] at h
    exact h
  rw [hsplit, h012, h01]

lemma sierpinskiMeasure_le_cylUpperBary {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) :
    ∀ (fuel : ℕ) (w : Word (Fin 3)),
      sierpinskiMeasure (sierpinskiCylinder w ∩
          Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd)) ≤
        ENNReal.ofReal ((cylUpperBary cu cv cd rn rd fuel (wordCoord w).1 (wordCoord w).2
          (2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ (w.length + fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w
    dsimp [cylUpperBary]
    split_ifs with hd hi
    · have hdisj := disjoint_closedBall_of_disjointTestBary hcd hrd w hd
      rw [hdisj.inter_eq]; simp
    · calc sierpinskiMeasure (sierpinskiCylinder w ∩ _)
          ≤ sierpinskiMeasure (sierpinskiCylinder w) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := sierpinskiMeasure_sierpinskiCylinder w
        _ = _ := by simp
    · calc sierpinskiMeasure (sierpinskiCylinder w ∩ _)
          ≤ sierpinskiMeasure (sierpinskiCylinder w) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := sierpinskiMeasure_sierpinskiCylinder w
        _ = _ := by simp
  | succ fuel ih =>
    intro w
    dsimp [cylUpperBary]
    split_ifs with hd hi
    · have hdisj := disjoint_closedBall_of_disjointTestBary hcd hrd w hd
      rw [hdisj.inter_eq]; simp
    · have heq : ((3 : ℝ) ^ (fuel + 1)) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1)) =
          (1 / 3 : ℝ) ^ w.length := by
        rw [one_div, inv_pow, inv_pow]
        field_simp
        rw [← pow_add, add_comm (fuel + 1) w.length]
      rw [Nat.cast_pow, Nat.cast_ofNat, heq, ← sierpinskiMeasure_sierpinskiCylinder w]
      exact measure_mono Set.inter_subset_left
    · rw [sierpinskiMeasure_cylinder_inter_split_local w Metric.isClosed_closedBall.measurableSet]
      have h0 := ih (w ++ [0])
      have h1 := ih (w ++ [1])
      have h2 := ih (w ++ [2])
      rw [wordCoord_append_zero] at h0
      rw [wordCoord_append_one] at h1
      rw [wordCoord_append_two] at h2
      have hlen0 : (w ++ [0]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hlen1 : (w ++ [1]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hlen2 : (w ++ [2]).length + fuel = w.length + (fuel + 1) := by simp; omega
      have hp2 : (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [pow_succ']
      rw [hlen0, List.length_append, List.length_singleton, hp2] at h0
      rw [hlen1, List.length_append, List.length_singleton, hp2] at h1
      rw [hlen2, List.length_append, List.length_singleton, hp2] at h2
      have hsum_nn : ∀ a b c : ℕ,
          ENNReal.ofReal ((((a + b + c : ℕ) : ℝ)) *
            (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) =
            ENNReal.ofReal ((a : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) +
            ENNReal.ofReal ((b : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) +
            ENNReal.ofReal ((c : ℝ) * (1 / 3 : ℝ) ^ (w.length + (fuel + 1))) := by
        intro a b c
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; push_cast; ring
      rw [hsum_nn]
      exact add_le_add (add_le_add h0 h1) h2

end BarycentricCylUpper

section BarycentricCsCert

/-- Encoded branch-and-bound lower-bound certificate on a spatial cylinder and radius interval. -/
@[expose]
def CsCertBary : Type := List ℕ

/-- Leaf constructor for `CsCertBary` at `cylUpperBary` evaluation depth `fuel`. -/
@[expose]
def CsCertBary.leaf (fuel : ℕ) : CsCertBary := [0, fuel]

/-- Radius-bisection constructor for `CsCertBary` at midpoint `midL / D`. -/
@[expose]
def CsCertBary.rad (midL : ℕ) (l r : CsCertBary) : CsCertBary :=
  1 :: midL :: List.append l r

/-- Spatial-trisection constructor for `CsCertBary` across the 3 child cylinders. -/
@[expose]
def CsCertBary.spc (c0 c1 c2 : CsCertBary) : CsCertBary :=
  2 :: List.append c0 (List.append c1 c2)

/-- Leaf verifier for `targetNum / targetDen ≤ inv_density(x, d)` over cylinder `(L, a, b)` and
radius `[loN / D, hiN / D]`, using `sierpinskiDim < 485 / 306`. -/
@[expose]
def checkCsLeafBary (targetNum targetDen D L a b loN hiN fuel : ℕ) : Bool :=
  let errN := baryErrN L D
  let cnt := cylUpperBary (3 * a + 1) (3 * b + 1) (3 * 2 ^ L) (hiN + errN) D fuel 0 0 1
  natPowAux (targetNum * cnt) 10 306 * natPowAux D 10 485 ≤
    natPowAux (targetDen * 3 ^ fuel) 10 306 * natPowAux (2 * loN) 10 485

/-- Recursive tree verifier for `CsCertBary`. -/
@[expose]
def checkCsCertBaryGo (targetNum targetDen D : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | bound + 1, L, a, b, loN, hiN, c =>
    match c with
    | [] => none
    | tag :: rest =>
      if tag == 0 then
        match rest with
        | [] => none
        | fuel :: rest' =>
            if checkCsLeafBary targetNum targetDen D L a b loN hiN fuel then some rest'
            else none
      else if tag == 1 then
        match rest with
        | [] => none
        | midL :: rest' =>
            if loN < midL && midL < hiN then
              match checkCsCertBaryGo targetNum targetDen D bound L a b loN midL rest' with
              | some r1 => checkCsCertBaryGo targetNum targetDen D bound L a b midL hiN r1
              | none => none
            else none
      else if tag == 2 then
        match checkCsCertBaryGo targetNum targetDen D bound (L + 1) (2 * a) (2 * b)
            loN hiN rest with
        | some r1 =>
          match checkCsCertBaryGo targetNum targetDen D bound (L + 1) (2 * a + 1) (2 * b)
              loN hiN r1 with
          | some r2 => checkCsCertBaryGo targetNum targetDen D bound (L + 1) (2 * a) (2 * b + 1)
              loN hiN r2
          | none => none
        | none => none
      else none

/-- Top-level verifier for `CsCertBary`. -/
@[expose]
def checkCsCertBary (targetNum targetDen D L a b loN hiN : ℕ) (c : CsCertBary) : Bool :=
  0 < loN && 2 * hiN < D &&
    (checkCsCertBaryGo targetNum targetDen D (List.length c + 1) L a b loN hiN c == some [])

private lemma checkCsLeafBary_sound {targetNum targetDen D L a b loN hiN fuel : ℕ}
    (htd : 0 < targetDen) (hD : 0 < D) (w : Word (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hwL : w.length = L) (hwc : wordCoord w = (a, b))
    (hlo_pos : 0 < loN) (hhi_lt : 2 * hiN < D)
    (hx : x ∈ sierpinskiCylinder w) (hd_lo : (loN : ℝ) / D ≤ d)
    (hd_hi : d ≤ (hiN : ℝ) / D)
    (hchk : checkCsLeafBary targetNum targetDen D L a b loN hiN fuel = true) :
    (targetNum : ℝ) / targetDen ≤
      ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal := by
  dsimp [checkCsLeafBary] at hchk
  simp only [decide_eq_true_eq] at hchk
  rw [natPowAux_eq_pow _ 10 306 (by decide), natPowAux_eq_pow _ 10 485 (by decide),
    natPowAux_eq_pow _ 10 306 (by decide), natPowAux_eq_pow _ 10 485 (by decide)] at hchk
  let errN := baryErrN L D
  let cnt := cylUpperBary (3 * a + 1) (3 * b + 1) (3 * 2 ^ L) (hiN + errN) D fuel 0 0 1
  let c := wordMap sierpinskiSim w sierpinskiBarycenter
  have hc_eq : c = triPt (((3 * a + 1 : ℕ) : ℝ) / (3 * 2 ^ L : ℕ))
      (((3 * b + 1 : ℕ) : ℝ) / (3 * 2 ^ L : ℕ)) := by
    dsimp [c]
    rw [sierpinskiBarycenter_eq_triPt, wordMap_triPt, hwc, hwL]
    congr 1 <;> push_cast <;> field_simp
  have hdist_xc : dist x c ≤ (errN : ℝ) / D := by
    have hx_sub := sierpinskiCylinder_subset_sierpinskiSubtriangle w hx
    exact (sierpinskiSubtriangle_barycenter_dist_le_local w hx_sub).trans
      (hwL ▸ baryErrN_spec L D hD)
  have hball_sub : Metric.closedBall x d ⊆
      Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have htri := dist_triangle z x c
    push_cast
    rw [add_div]
    linarith
  have hcyl_ub := sierpinskiMeasure_le_cylUpperBary (cu := 3 * a + 1) (cv := 3 * b + 1)
    (cd := 3 * 2 ^ L) (rn := hiN + errN) (rd := D) (by positivity) hD fuel []
  simp only [wordCoord_nil, List.length_nil, pow_zero, sierpinskiCylinder_nil,
    zero_add] at hcyl_ub
  rw [← hc_eq] at hcyl_ub
  have hmeas_inter : sierpinskiMeasure (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D)) =
      sierpinskiMeasure (sierpinskiGasket ∩
        Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D)) := by
    rw [← measure_inter_add_sdiff (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D))
      isClosed_sierpinskiGasket.measurableSet]
    have h0 : sierpinskiMeasure (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D) \
        sierpinskiGasket) = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) sierpinskiMeasure_sierpinskiGasket_compl
    rw [h0, add_zero, Set.inter_comm]
  have hμ_le : sierpinskiMeasure (Metric.closedBall x d) ≤
      ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) := by
    calc sierpinskiMeasure (Metric.closedBall x d)
        ≤ sierpinskiMeasure (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D)) :=
          measure_mono hball_sub
      _ = sierpinskiMeasure (sierpinskiGasket ∩
            Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / D)) := hmeas_inter
      _ ≤ ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) := hcyl_ub
  have hxS : x ∈ sierpinskiGasket := sierpinskiCylinder_subset_sierpinskiGasket w hx
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lo
  have hμ_pos : 0 < (sierpinskiMeasure (Metric.closedBall x d)).toReal :=
    ENNReal.toReal_pos (sierpinskiMeasure_closedBall_pos hxS hd_pos).ne' (measure_ne_top _ _)
  have hμ_leR : (sierpinskiMeasure (Metric.closedBall x d)).toReal ≤
      (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hinv_eq : ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal =
      (2 * d) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall x d)).toReal := by
    rw [← ofReal_invClosedBallDensityReal hxS hd_pos,
      ENNReal.toReal_ofReal (by rw [invClosedBallDensityReal_eq_div hd_pos]; positivity),
      invClosedBallDensityReal_eq_div hd_pos]
  rw [hinv_eq, le_div_iff₀ hμ_pos]
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / D) := by positivity
  have h2lo_lt : 2 * ((loN : ℝ) / D) < 1 := by
    have h1 : (loN : ℝ) / D ≤ (hiN : ℝ) / D := by linarith
    have h2 : 2 * ((hiN : ℝ) / D) < 1 := by
      have hhiR : (2 * hiN : ℝ) < D := by exact_mod_cast hhi_lt
      rw [show 2 * ((hiN : ℝ) / D) = (2 * hiN : ℝ) / D by ring, div_lt_one hDR]
      exact hhiR
    linarith
  have h2d_pow : (2 * ((loN : ℝ) / D)) ^ sierpinskiDim ≤ (2 * d) ^ sierpinskiDim :=
    Real.rpow_le_rpow h2lo_pos.le (by linarith) sierpinskiDim_pos.le
  have hrpow_s : (2 * ((loN : ℝ) / D)) ^ (485 / 306 : ℝ) ≤
      (2 * ((loN : ℝ) / D)) ^ sierpinskiDim :=
    Real.rpow_le_rpow_of_exponent_ge h2lo_pos h2lo_lt.le sierpinskiDim_lt_485_306.le
  have hnatR : ((targetNum : ℝ) * cnt) ^ 306 * (D : ℝ) ^ 485 ≤
      (2 * (loN : ℝ)) ^ 485 * ((targetDen : ℝ) * (3 : ℝ) ^ fuel) ^ 306 := by
    have hnatR0 := (Nat.cast_le (α := ℝ)).mpr hchk
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR0
    rwa [mul_comm (((targetDen : ℝ) * (3 : ℝ) ^ fuel) ^ 306) ((2 * (loN : ℝ)) ^ 485)] at hnatR0
  have hpow : (((targetNum : ℝ) / targetDen) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel)) ^ (306 : ℕ) ≤
      (2 * ((loN : ℝ) / D)) ^ (485 : ℕ) := by
    rw [show ((targetNum : ℝ) / targetDen) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) =
        ((targetNum : ℝ) * cnt) / ((targetDen : ℝ) * (3 : ℝ) ^ fuel) by
        rw [one_div, inv_pow]; ring,
      show 2 * ((loN : ℝ) / D) = (2 * (loN : ℝ)) / D by ring,
      div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hnatR
  have hrat := rat_le_rpow_of_nat (by decide : 0 < 306) h2lo_pos hpow
  have hmain : ((targetNum : ℝ) / targetDen) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) ≤
      (2 * d) ^ sierpinskiDim :=
    hrat.trans (hrpow_s.trans h2d_pow)
  have hμ_mul : ((targetNum : ℝ) / targetDen) * (sierpinskiMeasure (Metric.closedBall x d)).toReal ≤
      ((targetNum : ℝ) / targetDen) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) := by
    gcongr
  exact hμ_mul.trans hmain

private lemma checkCsCertBaryGo_sound (targetNum targetDen D : ℕ)
    (htd : 0 < targetDen) (hD : 0 < D) :
    ∀ (bound L a b loN hiN : ℕ) (w : Word (Fin 3))
      {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ} {c rest : List ℕ},
      w.length = L → wordCoord w = (a, b) → 0 < loN → 2 * hiN < D →
      x ∈ sierpinskiCylinder w →
      (loN : ℝ) / D ≤ d → d ≤ (hiN : ℝ) / D →
      checkCsCertBaryGo targetNum targetDen D bound L a b loN hiN c = some rest →
      (targetNum : ℝ) / targetDen ≤
        ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    change none = some _ at h; cases h
  | bound + 1, L, a, b, loN, hiN, w, x, d, c, rest, hwL, hwc, hlo_pos, hhi_lt, hx, hd_lo,
      hd_hi, hchk => by
    cases c with
    | nil => change none = some rest at hchk; cases hchk
    | cons tag r =>
      dsimp [checkCsCertBaryGo] at hchk
      split_ifs at hchk with h0 h1 h2
      · cases r with
        | nil => dsimp only at hchk; cases hchk
        | cons fuel rest' =>
          dsimp only at hchk
          split_ifs at hchk with hleaf
          exact checkCsLeafBary_sound htd hD w hwL hwc hlo_pos hhi_lt hx hd_lo hd_hi hleaf
      · cases r with
        | nil => dsimp only at hchk; cases hchk
        | cons midL rest' =>
          dsimp only at hchk
          split_ifs at hchk with hif
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
          cases h1 : checkCsCertBaryGo targetNum targetDen D bound L a b loN midL rest' with
          | none => rw [h1] at hchk; cases hchk
          | some r1 =>
            rw [h1] at hchk
            dsimp only at hchk
            by_cases hle : d ≤ (midL : ℝ) / D
            · exact checkCsCertBaryGo_sound targetNum targetDen D htd hD bound L a b loN midL w
                hwL hwc hlo_pos (by omega) hx hd_lo hle h1
            · exact checkCsCertBaryGo_sound targetNum targetDen D htd hD bound L a b midL hiN w
                hwL hwc (by omega) hhi_lt hx (le_of_not_ge hle) hd_hi hchk
      · cases h1 : checkCsCertBaryGo targetNum targetDen D bound (L + 1) (2 * a) (2 * b)
            loN hiN r with
        | none => rw [h1] at hchk; cases hchk
        | some r1 =>
          rw [h1] at hchk
          dsimp only at hchk
          cases h2 : checkCsCertBaryGo targetNum targetDen D bound (L + 1) (2 * a + 1) (2 * b)
              loN hiN r1 with
          | none => rw [h2] at hchk; cases hchk
          | some r2 =>
            rw [h2] at hchk
            dsimp only at hchk
            rw [sierpinskiCylinder_eq_union_children w] at hx
            rcases hx with (hx0 | hx1) | hx2
            · exact checkCsCertBaryGo_sound targetNum targetDen D htd hD bound (L + 1) (2 * a)
                (2 * b) loN hiN (w ++ [0]) (by simp [hwL]) (by rw [wordCoord_append_zero, hwc])
                hlo_pos hhi_lt hx0 hd_lo hd_hi h1
            · exact checkCsCertBaryGo_sound targetNum targetDen D htd hD bound (L + 1) (2 * a + 1)
                (2 * b) loN hiN (w ++ [1]) (by simp [hwL]) (by rw [wordCoord_append_one, hwc])
                hlo_pos hhi_lt hx1 hd_lo hd_hi h2
            · exact checkCsCertBaryGo_sound targetNum targetDen D htd hD bound (L + 1) (2 * a)
                (2 * b + 1) loN hiN (w ++ [2]) (by simp [hwL]) (by rw [wordCoord_append_two, hwc])
                hlo_pos hhi_lt hx2 hd_lo hd_hi hchk

/-- Certified lower-bound predicate `(targetNum : ℝ) / targetDen ≤ inv_density(x, d)` over
all words `w` of length `L` and lattice coordinate `(a, b)`, and all `d ∈ [loN/D, hiN/D]`. -/
@[expose]
def CsBoundBary (targetNum targetDen D L a b loN hiN : ℕ) : Prop :=
  ∀ (w : Word (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
    w.length = L → wordCoord w = (a, b) →
    x ∈ sierpinskiCylinder w →
    (loN : ℝ) / D ≤ d → d ≤ (hiN : ℝ) / D →
    (targetNum : ℝ) / targetDen ≤ ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal

/-- Eliminator for `CsBoundBary`. -/
lemma csBoundBary_elim {targetNum targetDen D L a b loN hiN : ℕ}
    (h : CsBoundBary targetNum targetDen D L a b loN hiN)
    (w : Word (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (hwL : w.length = L) (hwc : wordCoord w = (a, b))
    (hx : x ∈ sierpinskiCylinder w) (hd_lo : (loN : ℝ) / D ≤ d)
    (hd_hi : d ≤ (hiN : ℝ) / D) :
    (targetNum : ℝ) / targetDen ≤
      ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal :=
  h w x d hwL hwc hx hd_lo hd_hi

/-- Converts a verified `checkCsCertBary` check into `CsBoundBary`. -/
lemma csBary_leaf {targetNum targetDen D L a b loN hiN : ℕ}
    (htd : 0 < targetDen) (hD : 0 < D) {cert : CsCertBary}
    (hchk : checkCsCertBary targetNum targetDen D L a b loN hiN cert = true) :
    CsBoundBary targetNum targetDen D L a b loN hiN := by
  intro w x d hwL hwc hx hd_lo hd_hi
  dsimp [checkCsCertBary] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  exact checkCsCertBaryGo_sound targetNum targetDen D htd hD (List.length cert + 1) L a b loN hiN
    w hwL hwc hchk.1.1 hchk.1.2 hx hd_lo hd_hi hchk.2

/-- Combines two adjacent radius intervals `[loN, midL]` and `[midL, hiN]`. -/
lemma csBary_rad {targetNum targetDen D L a b loN hiN : ℕ} (midL : ℕ)
    (hl : CsBoundBary targetNum targetDen D L a b loN midL)
    (hr : CsBoundBary targetNum targetDen D L a b midL hiN) :
    CsBoundBary targetNum targetDen D L a b loN hiN := by
  intro w x d hwL hwc hx hd_lo hd_hi
  by_cases hle : d ≤ (midL : ℝ) / D
  · exact hl w x d hwL hwc hx hd_lo hle
  · exact hr w x d hwL hwc hx (le_of_not_ge hle) hd_hi

/-- Combines the 3 spatial child cylinder bounds into the parent cylinder bound. -/
lemma csBary_spc {targetNum targetDen D L a b loN hiN : ℕ}
    (h0 : CsBoundBary targetNum targetDen D (L + 1) (2 * a) (2 * b) loN hiN)
    (h1 : CsBoundBary targetNum targetDen D (L + 1) (2 * a + 1) (2 * b) loN hiN)
    (h2 : CsBoundBary targetNum targetDen D (L + 1) (2 * a) (2 * b + 1) loN hiN) :
    CsBoundBary targetNum targetDen D L a b loN hiN := by
  intro w x d hwL hwc hx hd_lo hd_hi
  rw [sierpinskiCylinder_eq_union_children w] at hx
  rcases hx with (hx0 | hx1) | hx2
  · exact h0 (w ++ [0]) x d (by simp [hwL]) (by rw [wordCoord_append_zero, hwc]) hx0 hd_lo hd_hi
  · exact h1 (w ++ [1]) x d (by simp [hwL]) (by rw [wordCoord_append_one, hwc]) hx1 hd_lo hd_hi
  · exact h2 (w ++ [2]) x d (by simp [hwL]) (by rw [wordCoord_append_two, hwc]) hx2 hd_lo hd_hi

end BarycentricCsCert

end Papers.arxiv_2301_08298
