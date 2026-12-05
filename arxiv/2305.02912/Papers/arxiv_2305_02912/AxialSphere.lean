module
/- Source paper attribution (adapted work):
   Authors: Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Title: "On the Combined Inverse-Square Effect of Multiple Point Sources in Multidimensional
   Space", arXiv:2305.02912 (v1), https://arxiv.org/abs/2305.02912v1.
   Copyright © 2023 Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
   from the source preprint; nothing herein implies author or licensor endorsement. -/

public import Papers.arxiv_2305_02912.Basic

/-!
# Axial Sphere Point-Source Configuration and Radial Bounds

This file formalizes Section 3.1 (through Equation `\label{DiffLB}`) of Keaton Coletti, Pawel
Kalczynski, and Zvi Drezner, *On the Combined Inverse-Square Effect of Multiple Point Sources in
Multidimensional Space* (`arXiv:2305.02912v1`), constructing the `2D`-source configuration
`axialSphereSource D` on the sphere of radius `1 / 2`, verifying the `D = 5` Table 1 coordinate
matrix, and proving the pairwise-combined, quartic-denominator, coarse order-`r ^ 2`, and sharp
order-`r ^ 4` spherical bounds for `axialInverseSquareEffect D`.

## Main declarations

- **Axial `2D` configuration**: `axialSphereSource`, `axialSphereSource_def`,
  `axialSphereSource_inl`, `axialSphereSource_inr`, `axialUnitWeight`, `axialUnitWeight_def`,
  `axialUnitWeight_apply`, `axialInverseSquareEffect`, `axialInverseSquareEffect_def`,
  `norm_axialSphereSource`, `axialSphereSource_mem_sphere`, `axialSphereSource_injective`,
  `disjoint_closedBall_axialSphereSource`, `axialInverseSquareEffect_zero`, `tableOneSourceEquiv`,
  `tableOneSource`, `tableOneSource_coord`, `inverseSquareEffect_tableOneSource`.
- **Sphere identities and radial bounds**: `coord_sq_le_norm_sq`, `quartic_denom_pos`,
  `norm_sub_axialSphereSource_inl_sq`, `norm_sub_axialSphereSource_inr_sq`,
  `axialInverseSquareEffect_eq_sum_pair`, `axialInverseSquareEffect_le_coarseUpperBound`,
  `axialInverseSquareEffect_ge_coarseLowerBound`, `axialInverseSquareEffect_eq_sum_quartic`,
  `axialInverseSquareEffect_le_upperBound`, `axialInverseSquareEffect_lt_upperBound`,
  `axialInverseSquareEffect_ge_lowerBound`, `axialInverseSquareEffect_gt_lowerBound`,
  `upperBound_sub_eight_mul`, `lowerBound_sub_eight_mul`,
  `axialInverseSquareEffect_sub_zero_le`, `axialInverseSquareEffect_sub_zero_ge`.

## Source correspondence

- Section 3.1, Table 1 (`\label{counter}`, lines 135–156, 197): `axialSphereSource`,
  `axialInverseSquareEffect_zero`, `tableOneSource_coord`, `inverseSquareEffect_tableOneSource`.
- Section 3.1, pairwise sum and coarse order-`r ^ 2` bounds (lines 159–166):
  `norm_sub_axialSphereSource_inl_sq`, `norm_sub_axialSphereSource_inr_sq`,
  `axialInverseSquareEffect_eq_sum_pair`, `axialInverseSquareEffect_le_coarseUpperBound`,
  `axialInverseSquareEffect_ge_coarseLowerBound`.
- Section 3.1, Eqs. `\label{JDX}` (168), `\label{UB}` (178), `\label{LB}` (186):
  `axialInverseSquareEffect_eq_sum_quartic`, `axialInverseSquareEffect_le_upperBound`,
  `axialInverseSquareEffect_ge_lowerBound`.
- Section 3.1, Eqs. `\label{DiffUB}` and `\label{DiffLB}` (lines 198–208):
  `axialInverseSquareEffect_sub_zero_le`, `axialInverseSquareEffect_sub_zero_ge`.

## Formalization Notes

None in the scope of this module.
-/

namespace Papers.arxiv_2305_02912

public section

open Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

/-! ### The `2D` Axial Sphere Source Configuration and Five-Dimensional Table -/

section AxialConfiguration

/-- The `2D` axial point sources `(±1 / 2) e_k` on the sphere of radius `1 / 2` in `ℝ^D`. -/
noncomputable def axialSphereSource (D : ℕ) : Fin D ⊕ Fin D → EuclideanSpace ℝ (Fin D) :=
  Sum.elim (fun k : Fin D ↦ (1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ))
    (fun k : Fin D ↦ (-1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ))

/-- Definitional expansion of `axialSphereSource`. -/
theorem axialSphereSource_def (D : ℕ) : axialSphereSource D =
    Sum.elim (fun k : Fin D ↦ (1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ))
      (fun k : Fin D ↦ (-1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by rfl

/-- Evaluation of `axialSphereSource D` on the positive `k`-th axial source. -/
@[simp, grind =] theorem axialSphereSource_inl (D : ℕ) (k : Fin D) :
    axialSphereSource D (Sum.inl k) = (1 / 2 : ℝ) • EuclideanSpace.single k 1 := by rfl

/-- Evaluation of `axialSphereSource D` on the negative `k`-th axial source. -/
@[simp, grind =] theorem axialSphereSource_inr (D : ℕ) (k : Fin D) :
    axialSphereSource D (Sum.inr k) = (-1 / 2 : ℝ) • EuclideanSpace.single k 1 := by rfl

/-- Constant unit source weight `1` on `Fin D ⊕ Fin D`. -/
def axialUnitWeight (D : ℕ) : Fin D ⊕ Fin D → ℝ := fun _ : Fin D ⊕ Fin D ↦ 1

/-- Definitional expansion of `axialUnitWeight`. -/
theorem axialUnitWeight_def (D : ℕ) : axialUnitWeight D = fun _ : Fin D ⊕ Fin D ↦ 1 := by rfl

/-- Evaluation of `axialUnitWeight` at any source index. -/
@[simp, grind =] theorem axialUnitWeight_apply (D : ℕ) (i : Fin D ⊕ Fin D) :
    axialUnitWeight D i = 1 := by rfl

/-- Combined inverse-square effect of the `2D` unit-weight axial sources `(±1 / 2) e_k`. -/
noncomputable def axialInverseSquareEffect (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  inverseSquareEffect (axialSphereSource D) (axialUnitWeight D) x

/-- Definitional expansion of `axialInverseSquareEffect`. -/
theorem axialInverseSquareEffect_def (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    axialInverseSquareEffect D x =
      inverseSquareEffect (axialSphereSource D) (axialUnitWeight D) x := by rfl

private lemma single_coord {D : ℕ} (k j : Fin D) (a : ℝ) :
    (EuclideanSpace.single k a).ofLp j = if j = k then a else 0 := by simp [PiLp.single_apply]

/-- Every source in `axialSphereSource D` has Euclidean norm `1 / 2`. -/
@[simp] theorem norm_axialSphereSource {D : ℕ} (i : Fin D ⊕ Fin D) :
    ‖axialSphereSource D i‖ = 1 / 2 := by
  rcases i with k | k <;> simp only [axialSphereSource_inl, axialSphereSource_inr, norm_smul,
    Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] <;> norm_num

/-- Every source in `axialSphereSource D` lies on `Metric.sphere 0 (1 / 2)`. -/
theorem axialSphereSource_mem_sphere {D : ℕ} (i : Fin D ⊕ Fin D) :
    axialSphereSource D i ∈ Metric.sphere 0 (1 / 2) := by simp [norm_axialSphereSource]

/-- All `2D` point sources in `axialSphereSource D` are pairwise distinct. -/
theorem axialSphereSource_injective (D : ℕ) : Function.Injective (axialSphereSource D) := by
  intro i j hij
  rcases i with k | k <;> rcases j with l | l <;>
    have hk := congrArg (fun v ↦ v.ofLp k) hij <;>
    simp only [axialSphereSource_inl, axialSphereSource_inr, PiLp.smul_apply, smul_eq_mul,
      single_coord, ↓reduceIte] at hk
  · by_cases hkl : k = l; · exact congrArg Sum.inl hkl
    simp only [hkl, ↓reduceIte, mul_zero] at hk; norm_num at hk
  · split_ifs at hk <;> norm_num at hk
  · split_ifs at hk <;> norm_num at hk
  · by_cases hkl : k = l; · exact congrArg Sum.inr hkl
    simp only [hkl, ↓reduceIte, mul_zero] at hk; norm_num at hk

/-- Any closed ball around `0` of radius `r < 1 / 2` is disjoint from the `2D` axial sources. -/
theorem disjoint_closedBall_axialSphereSource {D : ℕ} {r : ℝ} (hr : r < 1 / 2) :
    Disjoint (Metric.closedBall 0 r) (Set.range (axialSphereSource D)) := by
  refine Set.disjoint_left.mpr fun x hx ⟨i, hi⟩ ↦ ?_
  rw [← hi, Metric.mem_closedBall, dist_zero_right, norm_axialSphereSource] at hx; linarith

/-- At the origin, `axialInverseSquareEffect D 0 = 8 * D`. -/
@[simp] theorem axialInverseSquareEffect_zero (D : ℕ) :
    axialInverseSquareEffect D 0 = 8 * (D : ℝ) := by
  rw [axialInverseSquareEffect_def, inverseSquareEffect_def]
  simp only [axialUnitWeight_apply, zero_sub, norm_neg, norm_axialSphereSource]
  norm_num [Fintype.card_sum, Fintype.card_fin]; ring

/-- Equivalence `Fin 10 ≃ Fin 5 ⊕ Fin 5` indexing the ten `D = 5` axial sources in row order. -/
def tableOneSourceEquiv : Fin 10 ≃ Fin 5 ⊕ Fin 5 := (@finSumFinEquiv 5 5).symm

/-- The ten point sources in `EuclideanSpace ℝ (Fin 5)` indexed by `Fin 10` in row order. -/
noncomputable def tableOneSource : Fin 10 → EuclideanSpace ℝ (Fin 5) :=
  axialSphereSource 5 ∘ tableOneSourceEquiv

/-- Coordinate matrix of `tableOneSource` (`1 / 2` on `(i, i)`, `-1 / 2` on `(i, i - 5)`). -/
theorem tableOneSource_coord (i : Fin 10) (k : Fin 5) :
    (tableOneSource i).ofLp k = if i.val < 5 then (if k.val = i.val then (1 / 2 : ℝ) else 0)
      else (if k.val = i.val - 5 then (-1 / 2 : ℝ) else 0) := by
  simp only [tableOneSource, Function.comp_apply, tableOneSourceEquiv]
  by_cases hi : i.val < 5
  · have heq : (@finSumFinEquiv 5 5).symm i = Sum.inl ⟨i.val, hi⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; exact Fin.ext rfl
    simp only [heq, hi, ↓reduceIte, axialSphereSource_inl, PiLp.smul_apply, smul_eq_mul,
      single_coord, Fin.ext_iff]; split_ifs <;> norm_num
  · have heq : (@finSumFinEquiv 5 5).symm i = Sum.inr ⟨i.val - 5, by omega⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
      apply Fin.ext; simp only [Fin.val_natAdd]; omega
    simp only [heq, hi, ↓reduceIte, axialSphereSource_inr, PiLp.smul_apply, smul_eq_mul,
      single_coord, Fin.ext_iff]; split_ifs <;> norm_num

/-- Reindexing `axialSphereSource 5` by `Fin 10` preserves the combined inverse-square effect. -/
theorem inverseSquareEffect_tableOneSource (x : EuclideanSpace ℝ (Fin 5)) :
    inverseSquareEffect tableOneSource (fun _ ↦ 1) x = axialInverseSquareEffect 5 x := by
  rw [axialInverseSquareEffect_def]
  exact inverseSquareEffect_reindex tableOneSourceEquiv (axialSphereSource 5) (axialUnitWeight 5) x

end AxialConfiguration

/-! ### Sphere Identities and Radial Upper and Lower Bounds -/

section SphereBounds

variable {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} {r : ℝ}

/-- Each squared coordinate of `x` is bounded above by `‖x‖ ^ 2`. -/
theorem coord_sq_le_norm_sq (x : EuclideanSpace ℝ (Fin D)) (k : Fin D) :
    (x.ofLp k) ^ 2 ≤ ‖x‖ ^ 2 :=
  norm_sq_eq_sum_coord x ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ k)

private lemma coord_pow_four_le (hx : ‖x‖ = r) (k : Fin D) : (x.ofLp k) ^ 4 ≤ r ^ 4 := by
  calc (x.ofLp k) ^ 4 = ((x.ofLp k) ^ 2) ^ 2 := by ring
    _ ≤ (r ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hx ▸ coord_sq_le_norm_sq x k) 2
    _ = r ^ 4 := by ring

private lemma quarter_add_sq_gt_of_ne_half (hr : r ≠ 1 / 2) : r < 1 / 4 + r ^ 2 := by
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr),
    show (r - 1 / 2) ^ 2 = 1 / 4 + r ^ 2 - r by ring]

private lemma quad_denom_pos (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) (k : Fin D) :
    0 < (1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2 := by
  have hr0 : 0 ≤ r := hx ▸ norm_nonneg x
  nlinarith [hx ▸ coord_sq_le_norm_sq x k, quarter_add_sq_gt_of_ne_half hr]

/-- Positivity of the quartic denominator `(1 / 4 + r ^ 2) ^ 4 - r ^ 4` for `0 ≤ r ≠ 1 / 2`. -/
theorem quartic_denom_pos (hr0 : 0 ≤ r) (hr : r ≠ 1 / 2) :
    0 < (1 / 4 + r ^ 2) ^ 4 - r ^ 4 := by
  have h1 : 0 < (1 / 4 + r ^ 2) - r := sub_pos.mpr (quarter_add_sq_gt_of_ne_half hr)
  rw [show (1 / 4 + r ^ 2) ^ 4 - r ^ 4 =
    ((1 / 4 + r ^ 2) - r) * ((1 / 4 + r ^ 2) + r) * ((1 / 4 + r ^ 2) ^ 2 + r ^ 2) by ring]
  positivity

/-- Squared Euclidean distance from `x` to the positive `k`-th axial source `(1 / 2) e_k`. -/
theorem norm_sub_axialSphereSource_inl_sq (x : EuclideanSpace ℝ (Fin D)) (k : Fin D) :
    ‖x - axialSphereSource D (Sum.inl k)‖ ^ 2 = 1 / 4 - x.ofLp k + ‖x‖ ^ 2 := by
  rw [@norm_sub_sq_real, norm_axialSphereSource, axialSphereSource_inl, inner_smul_right,
    EuclideanSpace.inner_single_right]; simp only [conj_trivial]; ring

/-- Squared Euclidean distance from `x` to the negative `k`-th axial source `(-1 / 2) e_k`. -/
theorem norm_sub_axialSphereSource_inr_sq (x : EuclideanSpace ℝ (Fin D)) (k : Fin D) :
    ‖x - axialSphereSource D (Sum.inr k)‖ ^ 2 = 1 / 4 + x.ofLp k + ‖x‖ ^ 2 := by
  rw [@norm_sub_sq_real, norm_axialSphereSource, axialSphereSource_inr, inner_smul_right,
    EuclideanSpace.inner_single_right]; simp only [conj_trivial]; ring

/-- Pairwise-combined coordinate sum for `axialInverseSquareEffect D x` on `‖x‖ = r ≠ 1 / 2`. -/
theorem axialInverseSquareEffect_eq_sum_pair (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    axialInverseSquareEffect D x =
      ∑ k : Fin D, (1 / 2 + 2 * r ^ 2) / ((1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2) := by
  have hsum : axialUnitWeight D = Sum.elim (fun _ : Fin D ↦ (1 : ℝ)) (fun _ : Fin D ↦ (1 : ℝ)) := by
    ext (_ | _) <;> rfl
  rw [axialInverseSquareEffect_def, axialSphereSource_def, hsum, inverseSquareEffect_sum_elim,
    inverseSquareEffect_def, inverseSquareEffect_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinl : ‖x - ((1 / 2 : ℝ) • EuclideanSpace.single k 1)‖ ^ 2 = 1 / 4 - x.ofLp k + r ^ 2 := by
    simpa only [axialSphereSource_inl, hx] using norm_sub_axialSphereSource_inl_sq x k
  have hinr : ‖x - ((-1 / 2 : ℝ) • EuclideanSpace.single k 1)‖ ^ 2 = 1 / 4 + x.ofLp k + r ^ 2 := by
    simpa only [axialSphereSource_inr, hx] using norm_sub_axialSphereSource_inr_sq x k
  have hne3 : (1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2 ≠ 0 := (quad_denom_pos hx hr k).ne'
  have hprod : (1 / 4 - x.ofLp k + r ^ 2) * (1 / 4 + x.ofLp k + r ^ 2) ≠ 0 := by
    rwa [show (1 / 4 - x.ofLp k + r ^ 2) * (1 / 4 + x.ofLp k + r ^ 2) =
      (1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2 by ring]
  rw [hinl, hinr, div_add_div _ _ (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod),
    div_eq_div_iff hprod hne3]; ring

/-- Coarse order-`r ^ 2` radial upper bound for `axialInverseSquareEffect D x` on
`‖x‖ = r` (`r ≠ 1 / 2`). -/
theorem axialInverseSquareEffect_le_coarseUpperBound (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    axialInverseSquareEffect D x ≤
      (D : ℝ) * (1 / 2 + 2 * r ^ 2) / ((1 / 4 + r ^ 2) ^ 2 - r ^ 2) := by
  have hr0 : 0 ≤ r := hx ▸ norm_nonneg x
  have hden_pos : 0 < (1 / 4 + r ^ 2) ^ 2 - r ^ 2 := by
    have h1 : 0 < (1 / 4 + r ^ 2) - r := sub_pos.mpr (quarter_add_sq_gt_of_ne_half hr)
    rw [show (1 / 4 + r ^ 2) ^ 2 - r ^ 2 =
      ((1 / 4 + r ^ 2) - r) * ((1 / 4 + r ^ 2) + r) by ring]
    positivity
  rw [axialInverseSquareEffect_eq_sum_pair hx hr]
  calc ∑ k : Fin D, (1 / 2 + 2 * r ^ 2) / ((1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2)
      ≤ ∑ _k : Fin D, (1 / 2 + 2 * r ^ 2) / ((1 / 4 + r ^ 2) ^ 2 - r ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact div_le_div_of_nonneg_left (by positivity) hden_pos
          (by linarith [hx ▸ coord_sq_le_norm_sq x k])
    _ = (D : ℝ) * (1 / 2 + 2 * r ^ 2) / ((1 / 4 + r ^ 2) ^ 2 - r ^ 2) := by
        simp [Finset.sum_const, Fintype.card_fin, mul_div_assoc]

/-- Coarse order-`r ^ 2` radial lower bound for `axialInverseSquareEffect D x` on
`‖x‖ = r` (`r ≠ 1 / 2`). -/
theorem axialInverseSquareEffect_ge_coarseLowerBound (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    (D : ℝ) * (1 / 2 + 2 * r ^ 2) / (1 / 4 + r ^ 2) ^ 2 ≤
      axialInverseSquareEffect D x := by
  rw [axialInverseSquareEffect_eq_sum_pair hx hr]
  calc (D : ℝ) * (1 / 2 + 2 * r ^ 2) / (1 / 4 + r ^ 2) ^ 2
      = ∑ _k : Fin D, (1 / 2 + 2 * r ^ 2) / (1 / 4 + r ^ 2) ^ 2 := by
        simp [Finset.sum_const, Fintype.card_fin, mul_div_assoc]
    _ ≤ ∑ k : Fin D, (1 / 2 + 2 * r ^ 2) / ((1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpos_k : 0 < (1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2 := quad_denom_pos hx hr k
        have hnn_k : 0 ≤ (x.ofLp k) ^ 2 := sq_nonneg _
        exact div_le_div_of_nonneg_left (by positivity) hpos_k (by linarith)

/-- Quartic-denominator sphere identity for `axialInverseSquareEffect D x` on `‖x‖ = r ≠ 1 / 2`. -/
theorem axialInverseSquareEffect_eq_sum_quartic (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    axialInverseSquareEffect D x = 2 * ∑ k : Fin D,
      ((1 / 4 + r ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2)) /
        ((1 / 4 + r ^ 2) ^ 4 - (x.ofLp k) ^ 4) := by
  rw [axialInverseSquareEffect_eq_sum_pair hx hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub_pos := quad_denom_pos hx hr k
  have hne_quart : (1 / 4 + r ^ 2) ^ 4 - (x.ofLp k) ^ 4 ≠ 0 := by
    rw [show (1 / 4 + r ^ 2) ^ 4 - (x.ofLp k) ^ 4 =
      ((1 / 4 + r ^ 2) ^ 2 - (x.ofLp k) ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2) by ring]
    exact mul_ne_zero hsub_pos.ne' (by positivity)
  rw [← mul_div_assoc, div_eq_div_iff hsub_pos.ne' hne_quart]; ring

private lemma sum_quartic_numer (hx : ‖x‖ = r) :
    2 * ∑ k : Fin D, (1 / 4 + r ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2) =
      (1 / 4 + r ^ 2) * ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) := by
  have hsum_sq : ∑ k : Fin D, (x.ofLp k) ^ 2 = r ^ 2 := by rw [← norm_sq_eq_sum_coord, hx]
  calc 2 * ∑ k : Fin D, (1 / 4 + r ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2)
      = 2 * (1 / 4 + r ^ 2) * ((D : ℝ) * (1 / 4 + r ^ 2) ^ 2 + r ^ 2) := by
          rw [← Finset.mul_sum, mul_assoc, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sq]
    _ = (1 / 4 + r ^ 2) * ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) := by ring

private lemma lowerBound_eq_sum_quartic (hx : ‖x‖ = r) :
    (1 / (1 / 4 + r ^ 2) ^ 3) * ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) =
      2 * ∑ k : Fin D,
        ((1 / 4 + r ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2)) / (1 / 4 + r ^ 2) ^ 4 := by
  rw [← Finset.sum_div, ← mul_div_assoc, sum_quartic_numer hx]
  have hne : 1 / 4 + r ^ 2 ≠ 0 := by positivity
  field_simp

private lemma lowerBound_summand_le (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) (k : Fin D) :
    ((1 / 4 + r ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2)) / (1 / 4 + r ^ 2) ^ 4 ≤
      ((1 / 4 + r ^ 2) * ((1 / 4 + r ^ 2) ^ 2 + (x.ofLp k) ^ 2)) /
        ((1 / 4 + r ^ 2) ^ 4 - (x.ofLp k) ^ 4) := by
  have hpos_k : 0 < (1 / 4 + r ^ 2) ^ 4 - (x.ofLp k) ^ 4 :=
    by linarith [quartic_denom_pos (hx ▸ norm_nonneg x) hr, coord_pow_four_le hx k]
  have hnn_k : 0 ≤ (x.ofLp k) ^ 4 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) hpos_k (by linarith)

/-- Radial upper bound for `axialInverseSquareEffect D x` on the sphere `‖x‖ = r` (`r ≠ 1 / 2`). -/
theorem axialInverseSquareEffect_le_upperBound (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    axialInverseSquareEffect D x ≤ ((1 / 4 + r ^ 2) / ((1 / 4 + r ^ 2) ^ 4 - r ^ 4)) *
      ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) := by
  have hden_pos : 0 < (1 / 4 + r ^ 2) ^ 4 - r ^ 4 := quartic_denom_pos (hx ▸ norm_nonneg x) hr
  rw [axialInverseSquareEffect_eq_sum_quartic hx hr, div_mul_eq_mul_div, ← sum_quartic_numer hx,
    mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith [coord_pow_four_le hx k])

/-- Strict radial upper bound for `axialInverseSquareEffect D x` (`2 ≤ D`, `0 < r ≠ 1 / 2`). -/
theorem axialInverseSquareEffect_lt_upperBound (hD : 2 ≤ D) (hx : ‖x‖ = r) (hr0 : 0 < r)
    (hr : r ≠ 1 / 2) :
    axialInverseSquareEffect D x < ((1 / 4 + r ^ 2) / ((1 / 4 + r ^ 2) ^ 4 - r ^ 4)) *
      ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) := by
  have hden_pos : 0 < (1 / 4 + r ^ 2) ^ 4 - r ^ 4 := quartic_denom_pos hr0.le hr
  have hex_lt : ∃ k₀ : Fin D, (x.ofLp k₀) ^ 2 < r ^ 2 := by
    by_contra! hall
    have heq : ∀ k : Fin D, (x.ofLp k) ^ 2 = r ^ 2 := fun k ↦
      le_antisymm (hx ▸ coord_sq_le_norm_sq x k) (hall k)
    have hsum : ∑ k : Fin D, (x.ofLp k) ^ 2 = r ^ 2 := by rw [← norm_sq_eq_sum_coord, hx]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    nlinarith [(Nat.ofNat_le_cast.mpr hD : (2 : ℝ) ≤ (D : ℝ)), sq_pos_of_pos hr0]
  rw [axialInverseSquareEffect_eq_sum_quartic hx hr, div_mul_eq_mul_div, ← sum_quartic_numer hx,
    mul_div_assoc, Finset.sum_div]
  obtain ⟨k₀, hk₀⟩ := hex_lt
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩)
    (by norm_num)
  · exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith [coord_pow_four_le hx k])
  · have hpow4 : (x.ofLp k₀) ^ 4 < r ^ 4 := by
      calc (x.ofLp k₀) ^ 4 = ((x.ofLp k₀) ^ 2) ^ 2 := by ring
        _ < (r ^ 2) ^ 2 := pow_lt_pow_left₀ hk₀ (sq_nonneg _) (by norm_num)
        _ = r ^ 4 := by ring
    exact div_lt_div_of_pos_left (by positivity) hden_pos (by linarith)

/-- Radial lower bound for `axialInverseSquareEffect D x` on the sphere `‖x‖ = r` (`r ≠ 1 / 2`). -/
theorem axialInverseSquareEffect_ge_lowerBound (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    (1 / (1 / 4 + r ^ 2) ^ 3) * ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) ≤
      axialInverseSquareEffect D x := by
  rw [axialInverseSquareEffect_eq_sum_quartic hx hr, lowerBound_eq_sum_quartic hx]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ lowerBound_summand_le hx hr k)
    (by norm_num)

/-- Strict radial lower bound for `axialInverseSquareEffect D x` when `0 < r` and `r ≠ 1 / 2`. -/
theorem axialInverseSquareEffect_gt_lowerBound (hx : ‖x‖ = r) (hr0 : 0 < r) (hr : r ≠ 1 / 2) :
    (1 / (1 / 4 + r ^ 2) ^ 3) * ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) <
      axialInverseSquareEffect D x := by
  have hsum_ne : ∑ k : Fin D, (x.ofLp k) ^ 2 ≠ 0 := by
    rw [← norm_sq_eq_sum_coord, hx]; exact (sq_pos_of_pos hr0).ne'
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hk₀_pos : 0 < (x.ofLp k₀) ^ 4 := by
    rw [show (x.ofLp k₀) ^ 4 = ((x.ofLp k₀) ^ 2) ^ 2 by ring]
    exact sq_pos_of_pos (sq_pos_of_ne_zero fun h0 ↦ hk₀ (by simp [h0]))
  rw [axialInverseSquareEffect_eq_sum_quartic hx hr, lowerBound_eq_sum_quartic hx]
  refine mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum (fun k _ ↦ lowerBound_summand_le hx hr k) ⟨k₀, Finset.mem_univ k₀, ?_⟩)
    (by norm_num)
  have hpos_k0 : 0 < (1 / 4 + r ^ 2) ^ 4 - (x.ofLp k₀) ^ 4 :=
    by linarith [quartic_denom_pos hr0.le hr, coord_pow_four_le hx k₀]
  exact div_lt_div_of_pos_left (by positivity) hpos_k0 (by linarith)

/-- Algebraic expansion of `upperBound D r - 8 * D` as a single rational function. -/
theorem upperBound_sub_eight_mul (D : ℕ) (hr0 : 0 ≤ r) (hr : r ≠ 1 / 2) :
    ((1 / 4 + r ^ 2) / ((1 / 4 + r ^ 2) ^ 4 - r ^ 4)) *
        ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) - 8 * (D : ℝ) =
      (-8 * (D : ℝ) * r ^ 8 - 6 * (D : ℝ) * r ^ 6 + ((13 * (D : ℝ) + 4) / 2) * r ^ 4 +
        ((4 - (D : ℝ)) / 8) * r ^ 2) / ((1 / 4 + r ^ 2) ^ 4 - r ^ 4) := by
  have hne : (1 / 4 + r ^ 2) ^ 4 - r ^ 4 ≠ 0 := (quartic_denom_pos hr0 hr).ne'
  apply mul_right_cancel₀ hne
  rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring

/-- Algebraic expansion of `lowerBound D r - 8 * D` as a single rational function. -/
theorem lowerBound_sub_eight_mul (D : ℕ) (r : ℝ) :
    (1 / (1 / 4 + r ^ 2) ^ 3) *
        ((D : ℝ) / 8 + ((D : ℝ) + 2) * r ^ 2 + 2 * (D : ℝ) * r ^ 4) - 8 * (D : ℝ) =
      (-8 * (D : ℝ) * r ^ 6 - 4 * (D : ℝ) * r ^ 4 + ((4 - (D : ℝ)) / 2) * r ^ 2) /
        (1 / 4 + r ^ 2) ^ 3 := by
  have hne : (1 / 4 + r ^ 2) ^ 3 ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring

/-- Polynomial upper bound on `axialInverseSquareEffect D x - axialInverseSquareEffect D 0`. -/
theorem axialInverseSquareEffect_sub_zero_le (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    axialInverseSquareEffect D x - axialInverseSquareEffect D 0 ≤
      (-8 * (D : ℝ) * r ^ 8 - 6 * (D : ℝ) * r ^ 6 + ((13 * (D : ℝ) + 4) / 2) * r ^ 4 +
        ((4 - (D : ℝ)) / 8) * r ^ 2) / ((1 / 4 + r ^ 2) ^ 4 - r ^ 4) := by
  rw [axialInverseSquareEffect_zero, ← upperBound_sub_eight_mul D (hx ▸ norm_nonneg x) hr]
  linarith [axialInverseSquareEffect_le_upperBound hx hr]

/-- Polynomial lower bound on `axialInverseSquareEffect D x - axialInverseSquareEffect D 0`. -/
theorem axialInverseSquareEffect_sub_zero_ge (hx : ‖x‖ = r) (hr : r ≠ 1 / 2) :
    (-8 * (D : ℝ) * r ^ 6 - 4 * (D : ℝ) * r ^ 4 + ((4 - (D : ℝ)) / 2) * r ^ 2) /
        (1 / 4 + r ^ 2) ^ 3 ≤ axialInverseSquareEffect D x - axialInverseSquareEffect D 0 := by
  rw [axialInverseSquareEffect_zero, ← lowerBound_sub_eight_mul D r]
  linarith [axialInverseSquareEffect_ge_lowerBound hx hr]

end SphereBounds

end
end Papers.arxiv_2305_02912
