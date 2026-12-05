/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Closed-Form Proximal Subproblem Solvers and Subdifferential Closure for AITV Ptychography

Exact closed-form solvers, optimality certificates, dual-variable bounds, subdifferential KKT
equations, and sequential graph-closure lemmas for the `v`-subproblem and `u`-subproblem of the
AITV-regularized blind ptychography ADMM algorithm (`arXiv:2301.02386v1`,
`main.tex`, Sections 2 and 3):

1. **Complex `ℓ₁ - α ℓ₂` proximal operator (`l1L2Obj`, `l1L2Shrink`, `l1L2Prox`)**:
   complete algebraic/Cauchy–Schwarz optimality proof `l1L2Prox_isMinOn` (with specializations
   `l1L2Prox_isMinOn_of_le_one` and `l1L2Prox_isMinOn_of_unit`), plus the sharp erratum
   counterexample `exists_l1L2Prox_not_isMinOn_of_one_lt`.
2. **`v`-subproblem solver (`vUpdate`)**:
   global optimality `isMinOn_vUpdate` and `isMinOn_augLagrangian_vUpdate`, dual `ℓ^∞` bound
   `linfNormGradPair_y_le_of_vUpdate`, subdifferential optimality
   `neg_smul_sub_mem_innerLimitingSubdiff_vUpdate`, and sequential graph closure
   `mem_innerLimitingSubdiff_aitvReg_of_tendsto`.
3. **`u`-subproblem solver (`uUpdateRadius`, `uUpdateScalar`, `uUpdateVec`)**:
   positivity lower bound `uUpdateRadius_ipm_ge_sqrt_div`, scalar and vector AGM/IPM optimality
   (`uUpdateScalar_isMin_agm`, `uUpdateScalar_isMin_ipm`, `uUpdateVec_isMinOn`,
   `uUpdateVec_isMinOn_augLagrangianEReal`), dual norm bound `norm_le_of_uUpdateVec`, exact KKT
   inclusion `uUpdateVec_kkt_eq`, and sequential KKT closure `u_kkt_of_tendsto`.

## Main declarations

- `l1L2Obj`, `l1L2Shrink`, `l1L2Prox`, `l1L2Prox_isMinOn`, `l1L2Prox_isMinOn_of_le_one`,
  `l1L2Prox_isMinOn_of_unit`, `exists_l1L2Prox_not_isMinOn_of_one_lt`.
- `maxNormIdx2`, `norm_le_maxNormIdx2`, `vUpdate`, `gradEntry_vUpdate`, `isMinOn_vUpdate`,
  `isMinOn_augLagrangian_vUpdate`, `linfNormGradPair_y_le_of_vUpdate`,
  `neg_smul_sub_mem_innerLimitingSubdiff_vUpdate`, `mem_innerLimitingSubdiff_aitvReg_of_tendsto`.
- `uUpdateRadius`, `uUpdateScalar`, `uUpdateVec`, `uUpdateRadius_nonneg`,
  `uUpdateRadius_ipm_ge_sqrt_div`, `uUpdateScalar_ne_zero_of_ipm_pos`, `uUpdateScalar_isMin_agm`,
  `uUpdateScalar_isMin_ipm`, `uUpdateScalar_isMin_ipm_real`, `uUpdateVec_isMinOn`,
  `uUpdateVec_isMinOn_augLagrangianEReal`, `norm_le_of_uUpdateVec`, `uUpdateVec_kkt_eq`,
  `ipm_ne_zero_of_tendsto_of_bound`, `u_kkt_of_tendsto`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Complex `ℓ₁ - α ℓ₂` proximal operator (`Lemma \ref{lemma:prox_l1l2}`, `lines 364–385, 882–939`):
  `l1L2Obj`, `l1L2Shrink`, `l1L2Prox`, `l1L2Prox_isMinOn`.
- `v`-subproblem (`\eqref{eq:v_sub2}`–`\eqref{eq:v_sub3}`, `lines 351–363, 1013–1043, 1302–1313`):
  `vUpdate`, `isMinOn_vUpdate`, `linfNormGradPair_y_le_of_vUpdate`,
  `neg_smul_sub_mem_innerLimitingSubdiff_vUpdate`, `mem_innerLimitingSubdiff_aitvReg_of_tendsto`.
- `u`-subproblem (`\eqref{eq:u_min}`–`\eqref{eq:u_closed_form}`, `\eqref{eq:u_bound_lambda}`,
  `lines 283–305, 998–1006, 1275–1300`): `uUpdateRadius`, `uUpdateScalar`, `uUpdateVec`,
  `uUpdateScalar_isMin_agm`, `uUpdateScalar_isMin_ipm`, `uUpdateVec_isMinOn`,
  `norm_le_of_uUpdateVec`, `uUpdateVec_kkt_eq`, `u_kkt_of_tendsto`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

/-! ### Private Algebraic and Complex Sign Helpers -/

section Helpers

private lemma norm_sgnWith_eq_one {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (z : ℂ) : ‖sgnWith c₀ z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz, hc₀]
  · exact norm_sgnWith_of_ne_zero c₀ hz

private lemma norm_sub_sq_ge_sq_norm_sub_norm (a b : ℂ) : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a - b‖ ^ 2 := by
  rw [← sq_abs (‖a‖ - ‖b‖)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  exact abs_norm_sub_norm_le a b

private lemma norm_ofReal_mul_sgnWith (c₀ : ℂ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ)
    (hz : z ≠ 0 ∨ ‖c₀‖ = 1) :
    ‖((t : ℝ) : ℂ) * sgnWith c₀ z‖ = t := by
  have hsgn : ‖sgnWith c₀ z‖ = 1 := by
    rcases hz with hne | hunit
    · exact norm_sgnWith_of_ne_zero c₀ hne
    · exact norm_sgnWith_eq_one hunit z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, hsgn, mul_one]

private lemma norm_ofReal_mul_sgnWith_sub_self (c₀ : ℂ) (t : ℝ) (z : ℂ)
    (hz : z ≠ 0 ∨ ‖c₀‖ = 1) :
    ‖((t : ℝ) : ℂ) * sgnWith c₀ z - z‖ = |t - ‖z‖| := by
  by_cases hz0 : z = 0
  · subst hz0
    have hunit : ‖c₀‖ = 1 := hz.resolve_left (not_not.2 rfl)
    simp [Complex.norm_real, hunit]
  · have hmul : ((t : ℝ) : ℂ) * sgnWith c₀ z - z =
        ((t - ‖z‖ : ℝ) : ℂ) * sgnWith c₀ z := by
      conv_lhs => rhs; rw [← norm_mul_sgnWith c₀ z]
      rw [Complex.ofReal_sub, sub_mul]
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sgnWith_of_ne_zero c₀ hz0,
      mul_one]

private lemma linfNorm_eq_norm_of_forall_le {d : ℕ} {i : Fin d}
    {x : EuclideanSpace ℂ (Fin d)} (hi : ∀ j : Fin d, ‖x j‖ ≤ ‖x i‖) :
    linfNorm x = ‖x i‖ :=
  le_antisymm ((linfNorm_le_iff x (norm_nonneg (x i))).2 hi) (norm_apply_le_linfNorm x i)

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma gradEntry_sub {n : ℕ}
    (p q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradEntry (p - q) i = gradEntry p i - gradEntry q i := by
  rw [← gradSplitEquiv_apply n (p - q) i, map_sub, PiLp.sub_apply, gradSplitEquiv_apply,
    gradSplitEquiv_apply]

end Helpers

/-! ### Complex `ℓ₁ - α ℓ₂` Proximal Operator -/

section L1L2Prox

/-- Complex `ℓ₁ - α ℓ₂` proximal objective
`λ * (‖x‖₁ - α * ‖x‖₂) + 1/2 * ‖x - x'‖₂²`. -/
noncomputable def l1L2Obj (lam α : ℝ) {d : ℕ} (x x' : EuclideanSpace ℂ (Fin d)) : ℝ :=
  lam * (l1Norm x - α * ‖x‖) + 1 / 2 * ‖x - x'‖ ^ 2

/-- Definitional unfolding of `l1L2Obj`. -/
theorem l1L2Obj_def (lam α : ℝ) {d : ℕ} (x x' : EuclideanSpace ℂ (Fin d)) :
    l1L2Obj lam α x x' = lam * (l1Norm x - α * ‖x‖) + 1 / 2 * ‖x - x'‖ ^ 2 := rfl

/-- Complex soft-thresholding vector `ξ_j = sgn_{c₀}(x'_j) * max(‖x'_j‖ - λ, 0)`. -/
noncomputable def l1L2Shrink (lam : ℝ) (c₀ : ℂ) {d : ℕ}
    (x' : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ sgnWith c₀ (x' j) * ((max (‖x' j‖ - lam) 0 : ℝ) : ℂ))

/-- Definitional unfolding of `l1L2Shrink`. -/
theorem l1L2Shrink_def (lam : ℝ) (c₀ : ℂ) {d : ℕ} (x' : EuclideanSpace ℂ (Fin d)) :
    l1L2Shrink lam c₀ x' =
      WithLp.toLp 2 (fun j ↦ sgnWith c₀ (x' j) * ((max (‖x' j‖ - lam) 0 : ℝ) : ℂ)) := rfl

/-- Coordinate evaluation of `l1L2Shrink`. -/
@[simp, grind =]
theorem l1L2Shrink_apply (lam : ℝ) (c₀ : ℂ) {d : ℕ} (x' : EuclideanSpace ℂ (Fin d))
    (j : Fin d) :
    l1L2Shrink lam c₀ x' j = sgnWith c₀ (x' j) * ((max (‖x' j‖ - lam) 0 : ℝ) : ℂ) := rfl

/-- Closed-form proximal operator of `λ * (‖·‖₁ - α * ‖·‖₂)` on `EuclideanSpace ℂ (Fin d)`,
parameterized by a tie-breaking maximum-norm index `i : Fin d` and zero-sign choice `c₀ : ℂ`. -/
noncomputable def l1L2Prox (c₀ : ℂ) (lam α : ℝ) {d : ℕ} (i : Fin d)
    (x' : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  if lam < linfNorm x' then
    ((‖l1L2Shrink lam c₀ x'‖ + α * lam) / ‖l1L2Shrink lam c₀ x'‖) • l1L2Shrink lam c₀ x'
  else if (1 - α) * lam < linfNorm x' then
    WithLp.toLp 2 (fun j ↦
      if j = i then ((‖x' i‖ + (α - 1) * lam : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0)
  else
    0

/-- Definitional unfolding of `l1L2Prox`. -/
theorem l1L2Prox_def (c₀ : ℂ) (lam α : ℝ) {d : ℕ} (i : Fin d)
    (x' : EuclideanSpace ℂ (Fin d)) :
    l1L2Prox c₀ lam α i x' =
      if lam < linfNorm x' then
        ((‖l1L2Shrink lam c₀ x'‖ + α * lam) / ‖l1L2Shrink lam c₀ x'‖) • l1L2Shrink lam c₀ x'
      else if (1 - α) * lam < linfNorm x' then
        WithLp.toLp 2 (fun j ↦
          if j = i then ((‖x' i‖ + (α - 1) * lam : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0)
      else
        0 := rfl

private lemma l1L2Obj_sub_half_norm_sq_ge {d : ℕ} (lam α : ℝ)
    (x x' : EuclideanSpace ℂ (Fin d)) :
    1 / 2 * ‖x‖ ^ 2 + ∑ j : Fin d, ‖x j‖ * (lam - ‖x' j‖) - α * lam * ‖x‖ ≤
      l1L2Obj lam α x x' - 1 / 2 * ‖x'‖ ^ 2 := by
  rw [l1L2Obj_def, l1Norm_def, norm_sq_eq_sum_norm_sq x, norm_sq_eq_sum_norm_sq x',
    norm_sq_eq_sum_norm_sq (x - x')]
  have hcoord : ∑ j : Fin d, (‖x j‖ - ‖x' j‖) ^ 2 ≤ ∑ j : Fin d, ‖(x - x') j‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ norm_sub_sq_ge_sq_norm_sub_norm (x j) (x' j)
  have hexpand : ∑ j : Fin d, (‖x j‖ - ‖x' j‖) ^ 2 =
      ∑ j : Fin d, ‖x j‖ ^ 2 - 2 * ∑ j : Fin d, ‖x j‖ * ‖x' j‖ +
        ∑ j : Fin d, ‖x' j‖ ^ 2 := by
    calc ∑ j : Fin d, (‖x j‖ - ‖x' j‖) ^ 2
        = ∑ j : Fin d, (‖x j‖ ^ 2 - 2 * (‖x j‖ * ‖x' j‖) + ‖x' j‖ ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin d, ‖x j‖ ^ 2 - 2 * ∑ j : Fin d, ‖x j‖ * ‖x' j‖ +
            ∑ j : Fin d, ‖x' j‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_lam : ∑ j : Fin d, ‖x j‖ * (lam - ‖x' j‖) =
      lam * ∑ j : Fin d, ‖x j‖ - ∑ j : Fin d, ‖x j‖ * ‖x' j‖ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ lam, ← Finset.mul_sum]
  rw [hsum_lam]
  linarith

private lemma norm_l1L2Shrink_apply {lam : ℝ} (hlam : 0 < lam) (c₀ : ℂ) {d : ℕ}
    (x' : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    ‖l1L2Shrink lam c₀ x' j‖ = max (‖x' j‖ - lam) 0 := by
  rw [l1L2Shrink_apply]
  by_cases hx : x' j = 0
  · have hmax : max (‖(0 : ℂ)‖ - lam) 0 = 0 := by simp [hlam.le]
    rw [hx, sgnWith_zero, hmax]
    simp
  · rw [norm_mul, norm_sgnWith_of_ne_zero c₀ hx, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right _ _)]

private lemma l1L2Prox_case1_isMinOn {c₀ : ℂ} {lam α : ℝ} {d : ℕ} (hlam : 0 < lam)
    (hα : 0 ≤ α) {x' : EuclideanSpace ℂ (Fin d)} (hlt : lam < linfNorm x') :
    let ξ := l1L2Shrink lam c₀ x'
    let xStar := ((‖ξ‖ + α * lam) / ‖ξ‖) • ξ
    ∀ x : EuclideanSpace ℂ (Fin d), l1L2Obj lam α xStar x' ≤ l1L2Obj lam α x x' := by
  intro ξ xStar x
  have hpos_ξ : 0 < ‖ξ‖ := by
    obtain ⟨j₀, hj₀, _⟩ := exists_norm_eq_linfNorm (by
      by_contra h0
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
      subst hd0
      have hlinf0 : linfNorm x' = 0 := by
        rw [linfNorm_def]
        simp
      linarith) x'
    have hltj : lam < ‖x' j₀‖ := by linarith
    have hpos_j : 0 < ‖ξ j₀‖ := by
      rw [norm_l1L2Shrink_apply hlam]
      exact lt_max_of_lt_left (sub_pos.2 hltj)
    exact hpos_j.trans_le (PiLp.norm_apply_le ξ j₀)
  set c : ℝ := (‖ξ‖ + α * lam) / ‖ξ‖
  have hc_pos : 0 < c := div_pos (by positivity) hpos_ξ
  have hnorm_xStar : ‖xStar‖ = ‖ξ‖ + α * lam := by
    change ‖c • ξ‖ = _
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact div_mul_cancel₀ _ hpos_ξ.ne'
  have hcs : ∑ j : Fin d, ‖x j‖ * ‖ξ j‖ ≤ ‖x‖ * ‖ξ‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg x) (norm_nonneg ξ)) ?_
    calc (∑ j : Fin d, ‖x j‖ * ‖ξ j‖) ^ 2
        ≤ (∑ j : Fin d, ‖x j‖ ^ 2) * (∑ j : Fin d, ‖ξ j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖x j‖) (fun j ↦ ‖ξ j‖)
      _ = (‖x‖ * ‖ξ‖) ^ 2 := by
          rw [← norm_sq_eq_sum_norm_sq x, ← norm_sq_eq_sum_norm_sq ξ, mul_pow]
  have hlow : -(1 / 2 * (‖ξ‖ + α * lam) ^ 2) ≤ l1L2Obj lam α x x' - 1 / 2 * ‖x'‖ ^ 2 := by
    have hbase := l1L2Obj_sub_half_norm_sq_ge lam α x x'
    have hcoord : ∑ j : Fin d, ‖x j‖ * (lam - ‖x' j‖) ≥ -∑ j : Fin d, ‖x j‖ * ‖ξ j‖ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_l1L2Shrink_apply hlam]
      have hle : ‖x' j‖ - lam ≤ max (‖x' j‖ - lam) 0 := le_max_left _ _
      nlinarith [norm_nonneg (x j)]
    have hquad : 0 ≤ 1 / 2 * (‖x‖ - (‖ξ‖ + α * lam)) ^ 2 := by positivity
    linarith
  have hstar_val : l1L2Obj lam α xStar x' - 1 / 2 * ‖x'‖ ^ 2 = -(1 / 2 * (‖ξ‖ + α * lam) ^ 2) := by
    have hdiff_coord : ∀ j : Fin d, ‖xStar j - x' j‖ ^ 2 = (‖xStar j‖ - ‖x' j‖) ^ 2 := fun j ↦ by
      change ‖c • ξ j - x' j‖ ^ 2 = (‖c • ξ j‖ - ‖x' j‖) ^ 2
      by_cases hxj : x' j = 0
      · have hmax : max (‖(0 : ℂ)‖ - lam) 0 = 0 := by simp [hlam.le]
        have hξ0 : ξ j = 0 := by
          change sgnWith c₀ (x' j) * ((max (‖x' j‖ - lam) 0 : ℝ) : ℂ) = 0
          rw [hxj, hmax]
          simp
        simp [hxj, hξ0]
      · have hξj : ξ j = sgnWith c₀ (x' j) * ((max (‖x' j‖ - lam) 0 : ℝ) : ℂ) := rfl
        have hsmul : c • ξ j = ((c * max (‖x' j‖ - lam) 0 : ℝ) : ℂ) * sgnWith c₀ (x' j) := by
          rw [hξj, Complex.real_smul, Complex.ofReal_mul]
          ring
        rw [hsmul, norm_ofReal_mul_sgnWith_sub_self c₀ _ (x' j) (Or.inl hxj),
          norm_ofReal_mul_sgnWith c₀ (mul_nonneg hc_pos.le (le_max_right _ _)) (x' j)
            (Or.inl hxj),
          sq_abs]
    have hsum_sub : ∑ j : Fin d, ‖xStar j‖ * (lam - ‖x' j‖) = -(‖ξ‖ + α * lam) * ‖ξ‖ := by
      have hterm : ∀ j : Fin d, ‖xStar j‖ * (lam - ‖x' j‖) = -(c * (‖ξ j‖ * ‖ξ j‖)) := fun j ↦ by
        have hxstarj : ‖xStar j‖ = c * ‖ξ j‖ := by
          change ‖c • ξ j‖ = _
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        rw [hxstarj, norm_l1L2Shrink_apply hlam]
        rcases le_or_gt (‖x' j‖ - lam) 0 with hle | hgt
        · rw [max_eq_right hle]; ring
        · rw [max_eq_left hgt.le]; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, ← sq, ← norm_sq_eq_sum_norm_sq ξ]
      dsimp only [c]
      field_simp [hpos_ξ.ne']
    have hobj_eq : l1L2Obj lam α xStar x' - 1 / 2 * ‖x'‖ ^ 2 =
        1 / 2 * ‖xStar‖ ^ 2 + ∑ j : Fin d, ‖xStar j‖ * (lam - ‖x' j‖) -
          α * lam * ‖xStar‖ := by
      rw [l1L2Obj_def, l1Norm_def, norm_sq_eq_sum_norm_sq (xStar - x'),
        norm_sq_eq_sum_norm_sq xStar, norm_sq_eq_sum_norm_sq x']
      have hdiff_sum : ∑ j : Fin d, ‖(xStar - x') j‖ ^ 2 =
          ∑ j : Fin d, ‖xStar j‖ ^ 2 - 2 * ∑ j : Fin d, ‖xStar j‖ * ‖x' j‖ +
            ∑ j : Fin d, ‖x' j‖ ^ 2 := by
        calc ∑ j : Fin d, ‖(xStar - x') j‖ ^ 2
            = ∑ j : Fin d, (‖xStar j‖ - ‖x' j‖) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ hdiff_coord j
          _ = ∑ j : Fin d, (‖xStar j‖ ^ 2 - 2 * (‖xStar j‖ * ‖x' j‖) + ‖x' j‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin d, ‖xStar j‖ ^ 2 - 2 * ∑ j : Fin d, ‖xStar j‖ * ‖x' j‖ +
                ∑ j : Fin d, ‖x' j‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hlam_sum : ∑ j : Fin d, ‖xStar j‖ * (lam - ‖x' j‖) =
          lam * ∑ j : Fin d, ‖xStar j‖ - ∑ j : Fin d, ‖xStar j‖ * ‖x' j‖ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ lam, ← Finset.mul_sum]
      rw [hdiff_sum, hlam_sum]
      ring
    rw [hobj_eq, hsum_sub, hnorm_xStar]
    ring
  linarith

private lemma l1L2Prox_case2_isMinOn {c₀ : ℂ} {lam α : ℝ} {d : ℕ} (hlam : 0 < lam)
    (hc0_or : ‖c₀‖ = 1 ∨ α ≤ 1) {i : Fin d} {x' : EuclideanSpace ℂ (Fin d)}
    (hi : ∀ j : Fin d, ‖x' j‖ ≤ ‖x' i‖) (hle : linfNorm x' ≤ lam)
    (hlt : (1 - α) * lam < linfNorm x') :
    let xStar : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j ↦
      if j = i then ((‖x' i‖ + (α - 1) * lam : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0)
    ∀ x : EuclideanSpace ℂ (Fin d), l1L2Obj lam α xStar x' ≤ l1L2Obj lam α x x' := by
  intro xStar x
  have hlinf : linfNorm x' = ‖x' i‖ := linfNorm_eq_norm_of_forall_le hi
  have ha_pos : 0 < ‖x' i‖ + (α - 1) * lam := by linarith
  set a : ℝ := ‖x' i‖ + (α - 1) * lam
  have hunit_i : x' i ≠ 0 ∨ ‖c₀‖ = 1 := by
    by_cases hxi0 : x' i = 0
    · right
      have h1lt : 1 < α := by
        have hmul : (1 - α) * lam < 0 := by rwa [hlinf, hxi0, norm_zero] at hlt
        nlinarith
      exact hc0_or.resolve_right (not_le.2 h1lt)
    · exact Or.inl hxi0
  have hnorm_i : ‖xStar i‖ = a := by
    change ‖if i = i then ((a : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0‖ = a
    simp only [↓reduceIte]
    exact norm_ofReal_mul_sgnWith c₀ ha_pos.le (x' i) hunit_i
  have hnorm_ne : ∀ j : Fin d, j ≠ i → xStar j = 0 := fun j hj ↦ by
    change (if j = i then _ else 0) = 0
    simp [hj]
  have hnorm_xStar : ‖xStar‖ = a := by
    refine le_antisymm ?_ ?_
    · refine le_of_pow_le_pow_left₀ two_ne_zero ha_pos.le ?_
      rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [hnorm_ne j hj]) (by simp), hnorm_i]
    · exact hnorm_i ▸ PiLp.norm_apply_le xStar i
  have hl1_xStar : l1Norm xStar = a := by
    rw [l1Norm_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hnorm_ne j hj]) (by simp),
      hnorm_i]
  have hdiff_sq : ‖xStar - x'‖ ^ 2 = (a - ‖x' i‖) ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖x' j‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖(xStar - x') j‖ ^ 2) (Finset.mem_univ i)]
    congr 1
    · change ‖xStar i - x' i‖ ^ 2 = (a - ‖x' i‖) ^ 2
      have hxi : xStar i = ((a : ℝ) : ℂ) * sgnWith c₀ (x' i) := by
        change (if i = i then ((a : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0) = _
        simp only [↓reduceIte]
      rw [hxi, norm_ofReal_mul_sgnWith_sub_self c₀ a (x' i) hunit_i, sq_abs]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.1 hj).1
      change ‖xStar j - x' j‖ ^ 2 = ‖x' j‖ ^ 2
      rw [hnorm_ne j hne, zero_sub, norm_neg]
  have hsum_xp : ∑ j : Fin d, ‖x' j‖ ^ 2 =
      ‖x' i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖x' j‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ ‖x' j‖ ^ 2) (Finset.mem_univ i)).symm
  have hstar_val : l1L2Obj lam α xStar x' - 1 / 2 * ‖x'‖ ^ 2 = -(1 / 2 * a ^ 2) := by
    rw [l1L2Obj_def, hl1_xStar, hnorm_xStar, hdiff_sq, norm_sq_eq_sum_norm_sq x', hsum_xp]
    have ha_eq : a = ‖x' i‖ + (α - 1) * lam := rfl
    linarith [show (a - ‖x' i‖) ^ 2 = ((α - 1) * lam) ^ 2 by rw [ha_eq]; ring,
      show a * (lam - α * lam) = a * (‖x' i‖ - a) by rw [ha_eq]; ring]
  have hlow : -(1 / 2 * a ^ 2) ≤ l1L2Obj lam α x x' - 1 / 2 * ‖x'‖ ^ 2 := by
    have hbase := l1L2Obj_sub_half_norm_sq_ge lam α x x'
    have hlam_i_nn : 0 ≤ lam - ‖x' i‖ := by linarith
    have hsum_lb : (lam - ‖x' i‖) * l1Norm x ≤ ∑ j : Fin d, ‖x j‖ * (lam - ‖x' j‖) := by
      rw [l1Norm_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm (lam - ‖x' i‖)]
      exact mul_le_mul_of_nonneg_left (by linarith [hi j]) (norm_nonneg (x j))
    have hnorm_lb : (lam - ‖x' i‖) * ‖x‖ ≤ (lam - ‖x' i‖) * l1Norm x :=
      mul_le_mul_of_nonneg_left (norm_le_l1Norm x) hlam_i_nn
    have hquad : 0 ≤ 1 / 2 * (‖x‖ - a) ^ 2 := by positivity
    have ha_id : a = ‖x' i‖ + α * lam - lam := by dsimp [a]; ring
    nlinarith
  linarith

private lemma l1L2Prox_case3_isMinOn {lam α : ℝ} {d : ℕ} (hlam : 0 < lam) (hα : 0 ≤ α)
    {x' : EuclideanSpace ℂ (Fin d)} (hle : linfNorm x' ≤ (1 - α) * lam) :
    ∀ x : EuclideanSpace ℂ (Fin d), l1L2Obj lam α 0 x' ≤ l1L2Obj lam α x x' := by
  intro x
  have h0 : l1L2Obj lam α 0 x' = 1 / 2 * ‖x'‖ ^ 2 := by
    simp [l1L2Obj_def]
  have hbase := l1L2Obj_sub_half_norm_sq_ge lam α x x'
  have hsum_lb : (α * lam) * l1Norm x ≤ ∑ j : Fin d, ‖x j‖ * (lam - ‖x' j‖) := by
    rw [l1Norm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm (α * lam)]
    have hj : ‖x' j‖ ≤ (1 - α) * lam := (norm_apply_le_linfNorm x' j).trans hle
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg (x j))
  have hnorm_lb : (α * lam) * ‖x‖ ≤ (α * lam) * l1Norm x :=
    mul_le_mul_of_nonneg_left (norm_le_l1Norm x) (mul_nonneg hα hlam.le)
  have hsq_nn : 0 ≤ 1 / 2 * ‖x‖ ^ 2 := by positivity
  linarith

/-- Optimality of the closed-form complex `ℓ₁ - α ℓ₂` proximal operator under the sharp condition
`‖c₀‖ = 1 ∨ α ≤ 1`. -/
theorem l1L2Prox_isMinOn {c₀ : ℂ} {lam α : ℝ} {d : ℕ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hc0_or : ‖c₀‖ = 1 ∨ α ≤ 1)
    {i : Fin d} {x' : EuclideanSpace ℂ (Fin d)} (hi : ∀ j : Fin d, ‖x' j‖ ≤ ‖x' i‖) :
    IsMinOn (fun x ↦ l1L2Obj lam α x x') Set.univ (l1L2Prox c₀ lam α i x') := by
  intro x _
  rw [l1L2Prox_def]
  by_cases h1 : lam < linfNorm x'
  · simp only [h1, ↓reduceIte]
    exact l1L2Prox_case1_isMinOn hlam hα h1 x
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (1 - α) * lam < linfNorm x'
    · simp only [h2, ↓reduceIte]
      exact l1L2Prox_case2_isMinOn hlam hc0_or hi (not_lt.1 h1) h2 x
    · simp only [h2, ↓reduceIte]
      exact l1L2Prox_case3_isMinOn hlam hα (not_lt.1 h2) x

/-- Optimality of `l1L2Prox` for any `α ∈ [0, 1]`. -/
theorem l1L2Prox_isMinOn_of_le_one {c₀ : ℂ} {lam α : ℝ} {d : ℕ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {i : Fin d} {x' : EuclideanSpace ℂ (Fin d)} (hi : ∀ j : Fin d, ‖x' j‖ ≤ ‖x' i‖) :
    IsMinOn (fun x ↦ l1L2Obj lam α x x') Set.univ (l1L2Prox c₀ lam α i x') :=
  l1L2Prox_isMinOn hlam hα0 (Or.inr hα1) hi

/-- Optimality of `l1L2Prox` for any `α ≥ 0` when `‖c₀‖ = 1`. -/
theorem l1L2Prox_isMinOn_of_unit {c₀ : ℂ} {lam α : ℝ} {d : ℕ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hc₀ : ‖c₀‖ = 1)
    {i : Fin d} {x' : EuclideanSpace ℂ (Fin d)} (hi : ∀ j : Fin d, ‖x' j‖ ≤ ‖x' i‖) :
    IsMinOn (fun x ↦ l1L2Obj lam α x x') Set.univ (l1L2Prox c₀ lam α i x') :=
  l1L2Prox_isMinOn hlam hα (Or.inl hc₀) hi

/-- Sharp counterexample showing that when `α > 1` and `c₀ = 0`, `l1L2Prox 0 lam α 0 0 = 0` fails
to minimize `l1L2Obj lam α · 0` (the basis vector `((α - 1) * lam) • e₀` attains strictly negative
objective `-1 / 2 * ((α - 1) * lam)^2 < 0`). -/
theorem exists_l1L2Prox_not_isMinOn_of_one_lt {lam α : ℝ} (hlam : 0 < lam) (hα : 1 < α) :
    l1L2Prox (0 : ℂ) lam α (0 : Fin 2) 0 = 0 ∧
      ¬ IsMinOn (fun x ↦ l1L2Obj lam α x 0) Set.univ
        (l1L2Prox (0 : ℂ) lam α (0 : Fin 2) 0) ∧
      ∃ x : EuclideanSpace ℂ (Fin 2),
        l1L2Obj lam α x 0 = -(1 / 2 * ((α - 1) * lam) ^ 2) ∧
          l1L2Obj lam α x 0 < l1L2Obj lam α (l1L2Prox (0 : ℂ) lam α (0 : Fin 2) 0) 0 := by
  have hneg : (1 - α) * lam < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hα) hlam
  have hprox : l1L2Prox (0 : ℂ) lam α (0 : Fin 2) 0 = 0 := by
    rw [l1L2Prox_def, linfNorm_zero]
    simp only [hlam.not_gt, hneg, ↓reduceIte]
    ext j
    fin_cases j <;> simp
  let a : ℝ := (α - 1) * lam
  have ha_pos : 0 < a := mul_pos (sub_pos.2 hα) hlam
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (a : ℂ) else 0)
  have hnorm_x0 : ‖x 0‖ = a := by
    change ‖(a : ℂ)‖ = a
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
  have hnorm_x1 : ‖x 1‖ = 0 := by
    change ‖(0 : ℂ)‖ = 0
    simp
  have hl1 : l1Norm x = a := by
    rw [l1Norm_def, Fin.sum_univ_two, hnorm_x0, hnorm_x1, add_zero]
  have hnorm_x : ‖x‖ = a := by
    refine le_of_pow_le_pow_left₀ two_ne_zero ha_pos.le ?_ |>.antisymm ?_
    · rw [norm_sq_eq_sum_norm_sq, Fin.sum_univ_two, hnorm_x0, hnorm_x1]
      norm_num
    · exact hnorm_x0 ▸ PiLp.norm_apply_le x 0
  have hobj_x : l1L2Obj lam α x 0 = -(1 / 2 * ((α - 1) * lam) ^ 2) := by
    rw [l1L2Obj_def, sub_zero, hl1, hnorm_x]
    dsimp [a]
    ring
  have hobj_0 : l1L2Obj lam α (0 : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
    simp [l1L2Obj_def]
  have hlt : l1L2Obj lam α x 0 < l1L2Obj lam α (l1L2Prox (0 : ℂ) lam α (0 : Fin 2) 0) 0 := by
    rw [hprox, hobj_0, hobj_x]
    have hsq : 0 < ((α - 1) * lam) ^ 2 := sq_pos_of_pos ha_pos
    linarith
  exact ⟨hprox, fun hmin ↦ hlt.not_ge (hmin (Set.mem_univ x)), ⟨x, hobj_x, hlt⟩⟩

end L1L2Prox

/-! ### `v`-Subproblem Solver, Dual Bound, and AITV Graph Closure -/

section VSubproblem

/-- Deterministic tie-breaking maximum-norm coordinate index in `Fin 2`. -/
noncomputable def maxNormIdx2 (w : EuclideanSpace ℂ (Fin 2)) : Fin 2 :=
  if ‖w 1‖ ≤ ‖w 0‖ then 0 else 1

/-- Definitional unfolding of `maxNormIdx2`. -/
theorem maxNormIdx2_def (w : EuclideanSpace ℂ (Fin 2)) :
    maxNormIdx2 w = if ‖w 1‖ ≤ ‖w 0‖ then 0 else 1 := rfl

/-- `maxNormIdx2 w` attains the maximum coordinate norm on `Fin 2`. -/
theorem norm_le_maxNormIdx2 (w : EuclideanSpace ℂ (Fin 2)) (j : Fin 2) :
    ‖w j‖ ≤ ‖w (maxNormIdx2 w)‖ := by
  rw [maxNormIdx2_def]
  by_cases h : ‖w 1‖ ≤ ‖w 0‖
  · simp only [h, ↓reduceIte]
    fin_cases j
    · exact le_rfl
    · exact h
  · simp only [h, ↓reduceIte]
    fin_cases j
    · exact le_of_not_ge h
    · exact le_rfl

/-- Closed-form pixelwise solver for the `v`-subproblem. -/
noncomputable def vUpdate (lam α β₂ : ℝ) {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) :=
  (gradSplitEquiv n).symm (WithLp.toLp 2 fun i : Fin (n * n) ↦
    let w := gradEntry (grad2D n z - β₂⁻¹ • y) i
    l1L2Prox 0 (lam / β₂) α (maxNormIdx2 w) w)

/-- Definitional unfolding of `vUpdate`. -/
theorem vUpdate_def (lam α β₂ : ℝ) {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    vUpdate lam α β₂ z y =
      (gradSplitEquiv n).symm (WithLp.toLp 2 fun i : Fin (n * n) ↦
        let w := gradEntry (grad2D n z - β₂⁻¹ • y) i
        l1L2Prox 0 (lam / β₂) α (maxNormIdx2 w) w) := rfl

/-- Pixelwise gradient evaluation of `vUpdate`. -/
@[simp, grind =]
theorem gradEntry_vUpdate (lam α β₂ : ℝ) {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradEntry (vUpdate lam α β₂ z y) i =
      l1L2Prox 0 (lam / β₂) α
        (maxNormIdx2 (gradEntry (grad2D n z - β₂⁻¹ • y) i))
        (gradEntry (grad2D n z - β₂⁻¹ • y) i) := by
  rw [vUpdate_def, ← gradSplitEquiv_apply n _ i, LinearIsometryEquiv.apply_symm_apply]

private lemma vUpdate_obj_eq {lam α β₂ : ℝ} (hβ₂ : β₂ ≠ 0) {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (v y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2 =
      β₂ * ∑ i : Fin (n * n),
        l1L2Obj (lam / β₂) α (gradEntry v i) (gradEntry (grad2D n z - β₂⁻¹ • y) i) -
        1 / (2 * β₂) * ‖y‖ ^ 2 := by
  have hcomp := complete_square_real hβ₂ y (v - grad2D n z)
  have hshift : v - grad2D n z + β₂⁻¹ • y = v - (grad2D n z - β₂⁻¹ • y) := by abel
  have hnorm_split : ‖v - (grad2D n z - β₂⁻¹ • y)‖ ^ 2 =
      ∑ i : Fin (n * n), ‖gradEntry v i - gradEntry (grad2D n z - β₂⁻¹ • y) i‖ ^ 2 := by
    rw [← (gradSplitEquiv n).norm_map, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradSplitEquiv_apply, gradEntry_sub]
  rw [aitvReg_eq_sum, add_assoc, hcomp, hshift, hnorm_split]
  simp_rw [l1L2Obj_def]
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : lam * ∑ i : Fin (n * n), (l1Norm (gradEntry v i) - α * ‖gradEntry v i‖) =
      β₂ * (lam / β₂ * ∑ i : Fin (n * n), (l1Norm (gradEntry v i) - α * ‖gradEntry v i‖)) := by
    field_simp [hβ₂]
  have h2 :
      β₂ / 2 * ∑ i : Fin (n * n),
          ‖gradEntry v i - gradEntry (grad2D n z - β₂⁻¹ • y) i‖ ^ 2 =
        β₂ * (1 / 2 * ∑ i : Fin (n * n),
          ‖gradEntry v i - gradEntry (grad2D n z - β₂⁻¹ • y) i‖ ^ 2) := by
    ring
  rw [h1, h2]
  ring

/-- Global optimality of `vUpdate` for the `v`-subproblem objective. -/
theorem isMinOn_vUpdate {lam α β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ₂ : 0 < β₂) {n : ℕ} [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    IsMinOn
      (fun v ↦ lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2)
      Set.univ (vUpdate lam α β₂ z y) := by
  intro v _
  change lam * aitvReg α (vUpdate lam α β₂ z y) +
      ⟪y, vUpdate lam α β₂ z y - grad2D n z⟫_ℝ +
      β₂ / 2 * ‖vUpdate lam α β₂ z y - grad2D n z‖ ^ 2 ≤
    lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2
  rw [vUpdate_obj_eq hβ₂.ne', vUpdate_obj_eq hβ₂.ne']
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ₂.le) _
  rw [gradEntry_vUpdate]
  let w := gradEntry (grad2D n z - β₂⁻¹ • y) i
  exact l1L2Prox_isMinOn_of_le_one (div_pos hlam hβ₂) hα0 hα1 (norm_le_maxNormIdx2 w)
    (Set.mem_univ _)

/-- Global optimality of `vUpdate` in the `v`-slot of the augmented Lagrangian `augLagrangian`. -/
theorem isMinOn_augLagrangian_vUpdate (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    IsMinOn (fun v ↦ augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y) Set.univ
      (vUpdate lam α β₂ z y) := by
  intro v _
  change augLagrangian m n N metric S d lam α β₁ β₂ u ω (vUpdate lam α β₂ z y) z Λ y ≤
    augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y
  rw [augLagrangian_def, augLagrangian_def]
  have hmin : lam * aitvReg α (vUpdate lam α β₂ z y) +
      ⟪y, vUpdate lam α β₂ z y - grad2D n z⟫_ℝ +
      β₂ / 2 * ‖vUpdate lam α β₂ z y - grad2D n z‖ ^ 2 ≤
      lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2 :=
    isMinOn_vUpdate hlam hα0 hα1 hβ₂ z y (Set.mem_univ v)
  linarith

/-- Dual `ℓ^∞` bound `‖y‖_∞ ≤ λ + β₂ (‖vUpdate‖_∞ + ‖∇z‖_∞)`. -/
theorem linfNormGradPair_y_le_of_vUpdate {lam α β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α)
    (hβ₂ : 0 < β₂) {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    linfNormGradPair y ≤
      lam + β₂ * (linfNormGradPair (vUpdate lam α β₂ z y) + linfNormGradPair (grad2D n z)) := by
  set v := vUpdate lam α β₂ z y
  have hbd : 0 ≤ lam + β₂ * (linfNormGradPair v + linfNormGradPair (grad2D n z)) := by
    have hv_nn : 0 ≤ linfNormGradPair v := by
      rw [linfNormGradPair_def]
      exact le_max_of_le_left (linfNorm_nonneg _)
    have hg_nn : 0 ≤ linfNormGradPair (grad2D n z) := by
      rw [linfNormGradPair_def]
      exact le_max_of_le_left (linfNorm_nonneg _)
    positivity
  have hcoord : ∀ k : Fin 2, ∀ i : Fin (n * n),
      ‖y k i‖ ≤ lam + β₂ * (linfNormGradPair v + linfNormGradPair (grad2D n z)) := by
    intro k i
    let w := gradEntry (grad2D n z - β₂⁻¹ • y) i
    have hwk : w k = grad2D n z k i - (β₂⁻¹ : ℂ) * y k i := by
      dsimp only [w]
      rw [gradEntry_sub]
      fin_cases k <;> simp [Complex.real_smul]
    have hrev : β₂⁻¹ * ‖y k i‖ - ‖grad2D n z k i‖ ≤ ‖w k‖ := by
      have h1 : ‖(β₂⁻¹ : ℂ) * y k i‖ - ‖grad2D n z k i‖ ≤
          ‖grad2D n z k i - (β₂⁻¹ : ℂ) * y k i‖ := by
        have htri := norm_sub_norm_le ((β₂⁻¹ : ℂ) * y k i) (grad2D n z k i)
        rwa [norm_sub_rev] at htri
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ₂.le] at h1
      rwa [hwk]
    have hgz_le : ‖grad2D n z k i‖ ≤ linfNormGradPair (grad2D n z) := by
      rw [linfNormGradPair_def]
      fin_cases k
      · exact (norm_apply_le_linfNorm _ i).trans (le_max_left _ _)
      · exact (norm_apply_le_linfNorm _ i).trans (le_max_right _ _)
    have hv_nn : 0 ≤ linfNormGradPair v := by
      rw [linfNormGradPair_def]
      exact le_max_of_le_left (linfNorm_nonneg _)
    by_cases hle : ‖w k‖ ≤ lam / β₂
    · have hinv : β₂⁻¹ * ‖y k i‖ ≤ lam / β₂ + ‖grad2D n z k i‖ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hinv hβ₂.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hβ₂.ne', one_mul,
        mul_div_cancel₀ _ hβ₂.ne'] at hmul
      have hgz_mul :
          β₂ * ‖grad2D n z k i‖ ≤ β₂ * (linfNormGradPair v + linfNormGradPair (grad2D n z)) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ₂.le
      linarith
    · push Not at hle
      have hlinf : lam / β₂ < linfNorm w := hle.trans_le (norm_apply_le_linfNorm w k)
      have hv_eq : gradEntry v i =
          ((‖l1L2Shrink (lam / β₂) 0 w‖ + α * (lam / β₂)) / ‖l1L2Shrink (lam / β₂) 0 w‖) •
            l1L2Shrink (lam / β₂) 0 w := by
        dsimp [v]
        rw [gradEntry_vUpdate, l1L2Prox_def,
          show gradEntry (grad2D n z - β₂⁻¹ • y) i = w from rfl]
        simp only [hlinf, ↓reduceIte]
      have hpos_s : 0 < ‖l1L2Shrink (lam / β₂) 0 w‖ := by
        have hpk : 0 < ‖l1L2Shrink (lam / β₂) 0 w k‖ := by
          rw [norm_l1L2Shrink_apply (div_pos hlam hβ₂)]
          exact lt_max_of_lt_left (sub_pos.2 hle)
        exact hpk.trans_le (PiLp.norm_apply_le _ k)
      have hscale_ge : 1 ≤ (‖l1L2Shrink (lam / β₂) 0 w‖ + α * (lam / β₂)) /
          ‖l1L2Shrink (lam / β₂) 0 w‖ := by
        rw [one_le_div hpos_s]
        have hnn : 0 ≤ α * (lam / β₂) := mul_nonneg hα0 (div_pos hlam hβ₂).le
        linarith
      have hvk_ge : ‖w k‖ - lam / β₂ ≤ ‖v k i‖ := by
        have hvk_eq : ‖v k i‖ = ‖gradEntry v i k‖ := by
          fin_cases k <;> simp
        rw [hvk_eq, hv_eq, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith),
          norm_l1L2Shrink_apply (div_pos hlam hβ₂), max_eq_left (sub_pos.2 hle).le]
        exact le_mul_of_one_le_left (sub_pos.2 hle).le hscale_ge
      have hvk_le : ‖v k i‖ ≤ linfNormGradPair v := by
        rw [linfNormGradPair_def]
        fin_cases k
        · exact (norm_apply_le_linfNorm _ i).trans (le_max_left _ _)
        · exact (norm_apply_le_linfNorm _ i).trans (le_max_right _ _)
      have hinv : β₂⁻¹ * ‖y k i‖ ≤ lam / β₂ + ‖v k i‖ + ‖grad2D n z k i‖ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hinv hβ₂.le
      rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hβ₂.ne', one_mul,
        mul_div_cancel₀ _ hβ₂.ne'] at hmul
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hvk_le hgz_le) hβ₂.le]
  rw [linfNormGradPair_def, max_le_iff]
  exact ⟨(linfNorm_le_iff _ hbd).2 (hcoord 0), (linfNorm_le_iff _ hbd).2 (hcoord 1)⟩

/-- First-order subdifferential optimality condition for `vUpdate`:
`-(λ⁻¹ • (y + β₂ • (v - ∇z))) ∈ innerLimitingSubdiff (aitvReg α) v`. -/
theorem neg_smul_sub_mem_innerLimitingSubdiff_vUpdate {lam α β₂ : ℝ} (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₂ : 0 < β₂) {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    -(lam⁻¹ • (y + β₂ • (vUpdate lam α β₂ z y - grad2D n z))) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (fun v' ↦ ((aitvReg α v' : ℝ) : EReal)) (vUpdate lam α β₂ z y) := by
  let v := vUpdate lam α β₂ z y
  let g : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → ℝ :=
    fun v' ↦ lam⁻¹ * (⟪y, v' - grad2D n z⟫_ℝ + β₂ / 2 * ‖v' - grad2D n z‖ ^ 2)
  have hmin_real : IsMinOn (fun v' ↦ aitvReg α v' + g v') Set.univ v := by
    intro v' _
    have hmin := isMinOn_vUpdate hlam hα0 hα1 hβ₂ z y (Set.mem_univ v')
    dsimp only at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.2 hlam.le)
    have hid : ∀ u : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))),
        lam⁻¹ * (lam * aitvReg α u + ⟪y, u - grad2D n z⟫_ℝ + β₂ / 2 * ‖u - grad2D n z‖ ^ 2) =
          aitvReg α u + g u := fun u ↦ by
      dsimp only [g]
      rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      ring
    rwa [hid v, hid v'] at hmul
  have hmin_ereal : IsLocalMin
      (fun v' ↦ ((aitvReg α v' : ℝ) : EReal) + ((g v' : ℝ) : EReal)) v := by
    refine Filter.Eventually.of_forall fun v' ↦ ?_
    dsimp only
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hmin_real (Set.mem_univ v')
  have h0_f : (0 : _ →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff
      (fun v' ↦ ((aitvReg α v' : ℝ) : EReal) + ((g v' : ℝ) : EReal)) v :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (by rw [← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [← EReal.coe_add]; exact EReal.coe_ne_top _) hmin_ereal
  let grad : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) :=
    lam⁻¹ • (y + β₂ • (v - grad2D n z))
  have hfd_lin : HasFDerivAt (fun v' ↦ ⟪y, v' - grad2D n z⟫_ℝ) (innerSL ℝ y) v := by
    have h1 := ((innerSL ℝ y).hasFDerivAt (x := v)).sub_const (⟪y, grad2D n z⟫_ℝ)
    convert h1 using 1
    ext v'
    simp [inner_sub_right]
  have hfd_sq : HasFDerivAt (fun v' ↦ β₂ / 2 * ‖v' - grad2D n z‖ ^ 2)
      (innerSL ℝ (β₂ • (v - grad2D n z))) v := by
    have hnorm := ((hasStrictFDerivAt_norm_sq (v - grad2D n z)).hasFDerivAt.comp v
      ((hasFDerivAt_id v).sub_const (grad2D n z))).const_mul (β₂ / 2)
    refine hnorm.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      real_inner_smul_left]
    ring
  have hfd_g : HasFDerivAt g (innerSL ℝ grad) v := by
    have htot := (hfd_lin.add hfd_sq).const_mul lam⁻¹
    refine htot.congr_fderiv ?_
    ext u
    simp [grad]
  have hfrechet : -(innerSL ℝ grad) ∈ VariationalAnalysis.frechetSubdiff
      (fun v' ↦ ((aitvReg α v' : ℝ) : EReal)) v := by
    have h := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd_g).1 h0_f
    simpa only [zero_sub] using h
  rw [← map_neg (innerSL ℝ) grad] at hfrechet
  exact VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ v hfrechet

/-- Sequential graph closure of `VariationalAnalysis.innerLimitingSubdiff` for the AITV penalty
`aitvReg α`. -/
theorem mem_innerLimitingSubdiff_aitvReg_of_tendsto {n : ℕ} (α : ℝ)
    {vSeq gSeq : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {vStar gStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hmem : ∀ t, gSeq t ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun v ↦ ((aitvReg α v : ℝ) : EReal)) (vSeq t))
    (hv : Tendsto vSeq atTop (𝓝 vStar))
    (hg : Tendsto gSeq atTop (𝓝 gStar)) :
    gStar ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun v ↦ ((aitvReg α v : ℝ) : EReal)) vStar := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (fun t ↦ (VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 (hmem t))
    hv ?_ (((innerSL ℝ).continuous.tendsto gStar).comp hg)
  simpa only [EReal.toReal_coe, Function.comp_def] using
    ((continuous_aitvReg α).tendsto vStar).comp hv

end VSubproblem

/-! ### `u`-Subproblem Solver, Dual Bound, and KKT Closure -/

section USubproblem

/-- Scalar radial magnitude for the AGM/IPM `u`-subproblem update. -/
noncomputable def uUpdateRadius (metric : FidelityMetric) (β₁ d r : ℝ) : ℝ :=
  match metric with
  | .agm => (Real.sqrt d + β₁ * r) / (1 + β₁)
  | .ipm => (β₁ * r + Real.sqrt ((β₁ * r) ^ 2 + 4 * (1 + β₁) * d)) / (2 * (1 + β₁))

/-- Definitional unfolding of `uUpdateRadius`. -/
theorem uUpdateRadius_def (metric : FidelityMetric) (β₁ d r : ℝ) :
    uUpdateRadius metric β₁ d r =
      match metric with
      | .agm => (Real.sqrt d + β₁ * r) / (1 + β₁)
      | .ipm => (β₁ * r + Real.sqrt ((β₁ * r) ^ 2 + 4 * (1 + β₁) * d)) / (2 * (1 + β₁)) := rfl

/-- Scalar closed-form `u`-subproblem proximal operator. -/
noncomputable def uUpdateScalar (c₀ : ℂ) (metric : FidelityMetric) (β₁ d : ℝ) (w : ℂ) : ℂ :=
  ((uUpdateRadius metric β₁ d ‖w‖ : ℝ) : ℂ) * sgnWith c₀ w

/-- Definitional unfolding of `uUpdateScalar`. -/
theorem uUpdateScalar_def (c₀ : ℂ) (metric : FidelityMetric) (β₁ d : ℝ) (w : ℂ) :
    uUpdateScalar c₀ metric β₁ d w =
      ((uUpdateRadius metric β₁ d ‖w‖ : ℝ) : ℂ) * sgnWith c₀ w := rfl

/-- Vector closed-form `u`-subproblem proximal operator on `EuclideanSpace ℂ (Fin (m * m))`. -/
noncomputable def uUpdateVec (c₀ : ℂ) (metric : FidelityMetric) {m : ℕ} (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) (w : EuclideanSpace ℂ (Fin (m * m))) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  WithLp.toLp 2 (fun k ↦ uUpdateScalar c₀ metric β₁ (d k) (w k))

/-- Definitional unfolding of `uUpdateVec`. -/
theorem uUpdateVec_def (c₀ : ℂ) (metric : FidelityMetric) {m : ℕ} (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) (w : EuclideanSpace ℂ (Fin (m * m))) :
    uUpdateVec c₀ metric β₁ d w =
      WithLp.toLp 2 (fun k ↦ uUpdateScalar c₀ metric β₁ (d k) (w k)) := rfl

/-- Coordinate evaluation of `uUpdateVec`. -/
@[simp, grind =]
theorem uUpdateVec_apply (c₀ : ℂ) (metric : FidelityMetric) {m : ℕ} (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) (w : EuclideanSpace ℂ (Fin (m * m))) (k : Fin (m * m)) :
    uUpdateVec c₀ metric β₁ d w k = uUpdateScalar c₀ metric β₁ (d k) (w k) := rfl

private lemma div_one_add_mul_le_uUpdateRadius (metric : FidelityMetric) {β₁ d r : ℝ}
    (hβ₁ : 0 < β₁) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    (β₁ / (1 + β₁)) * r ≤ uUpdateRadius metric β₁ d r := by
  have h1β : 0 < 1 + β₁ := by linarith
  cases metric with
  | agm =>
    rw [uUpdateRadius_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg d]) h1β.le
  | ipm =>
    rw [uUpdateRadius_def, div_mul_eq_mul_div]
    have hbr : 0 ≤ β₁ * r := mul_nonneg hβ₁.le hr
    have hsqrt_ge : β₁ * r ≤ Real.sqrt ((β₁ * r) ^ 2 + 4 * (1 + β₁) * d) := by
      conv_lhs => rw [← Real.sqrt_sq hbr]
      exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * (1 + β₁) * d by positivity])
    calc β₁ * r / (1 + β₁)
        = (β₁ * r + β₁ * r) / (2 * (1 + β₁)) := by field_simp [h1β.ne']; ring
      _ ≤ (β₁ * r + Real.sqrt ((β₁ * r) ^ 2 + 4 * (1 + β₁) * d)) / (2 * (1 + β₁)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Nonnegativity of `uUpdateRadius` under `0 < β₁`, `0 ≤ d`, `0 ≤ r`. -/
theorem uUpdateRadius_nonneg (metric : FidelityMetric) {β₁ d r : ℝ} (hβ₁ : 0 < β₁)
    (hd : 0 ≤ d) (hr : 0 ≤ r) :
    0 ≤ uUpdateRadius metric β₁ d r :=
  (mul_nonneg (div_nonneg hβ₁.le (by linarith)) hr).trans
    (div_one_add_mul_le_uUpdateRadius metric hβ₁ hd hr)

/-- Strict positivity bound `√(d / (1 + β₁)) ≤ uUpdateRadius .ipm β₁ d r` under
`0 < β₁`, `0 ≤ d`, `0 ≤ r`. -/
theorem uUpdateRadius_ipm_ge_sqrt_div {β₁ d r : ℝ} (hβ₁ : 0 < β₁) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    Real.sqrt (d / (1 + β₁)) ≤ uUpdateRadius .ipm β₁ d r := by
  rw [uUpdateRadius_def]
  have h1β : 0 < 1 + β₁ := by linarith
  have hsq_eq : Real.sqrt (d / (1 + β₁)) = Real.sqrt (4 * (1 + β₁) * d) / (2 * (1 + β₁)) := by
    refine le_antisymm ?_ ?_ <;> refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    · rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
      field_simp [h1β.ne']; ring_nf; rfl
    · rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [h1β.ne']; ring_nf; rfl
  rw [hsq_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle : Real.sqrt (4 * (1 + β₁) * d) ≤
      Real.sqrt ((β₁ * r) ^ 2 + 4 * (1 + β₁) * d) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg (β₁ * r)])
  linarith [mul_nonneg hβ₁.le hr]

private lemma norm_uUpdateScalar_eq {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {β₁ d : ℝ} (hβ₁ : 0 < β₁) (hd : 0 ≤ d) (w : ℂ) :
    ‖uUpdateScalar c₀ metric β₁ d w‖ = uUpdateRadius metric β₁ d ‖w‖ := by
  rw [uUpdateScalar_def]
  exact norm_ofReal_mul_sgnWith c₀ (uUpdateRadius_nonneg metric hβ₁ hd (norm_nonneg w)) w
    (Or.inr hc₀)

/-- Nonvanishing of `uUpdateScalar` for IPM whenever `‖c₀‖ = 1`, `0 < β₁`, `0 < d`. -/
theorem uUpdateScalar_ne_zero_of_ipm_pos {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {β₁ d : ℝ}
    (hβ₁ : 0 < β₁) (hd : 0 < d) (w : ℂ) :
    uUpdateScalar c₀ .ipm β₁ d w ≠ 0 := by
  rw [← norm_pos_iff, norm_uUpdateScalar_eq hc₀ .ipm hβ₁ hd.le w]
  have hpos : 0 < Real.sqrt (d / (1 + β₁)) := Real.sqrt_pos.2 (div_pos hd (by linarith))
  exact hpos.trans_le (uUpdateRadius_ipm_ge_sqrt_div hβ₁ hd.le (norm_nonneg w))

private lemma uUpdateRadius_ipm_zero {β₁ r : ℝ} (hβ₁ : 0 < β₁) (hr : 0 ≤ r) :
    uUpdateRadius .ipm β₁ 0 r = (β₁ * r) / (1 + β₁) := by
  rw [uUpdateRadius_def, mul_zero, add_zero, Real.sqrt_sq (mul_nonneg hβ₁.le hr)]
  have h1β : 1 + β₁ ≠ 0 := by linarith
  field_simp [h1β]
  ring

private lemma uUpdateRadius_ipm_quad {β₁ d r : ℝ} (hβ₁ : 0 < β₁) (hd : 0 ≤ d) :
    (1 + β₁) * (uUpdateRadius .ipm β₁ d r) ^ 2 -
      β₁ * r * uUpdateRadius .ipm β₁ d r - d = 0 := by
  rw [uUpdateRadius_def]
  have h1β : 1 + β₁ ≠ 0 := by linarith
  set S : ℝ := Real.sqrt ((β₁ * r) ^ 2 + 4 * (1 + β₁) * d)
  have hsq : S ^ 2 = (β₁ * r) ^ 2 + 4 * (1 + β₁) * d := Real.sq_sqrt (by positivity)
  field_simp [h1β]
  nlinarith [hsq]

/-- Scalar optimality of `uUpdateScalar` for the AGM fidelity metric. -/
theorem uUpdateScalar_isMin_agm {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {β₁ d : ℝ} (hβ₁ : 0 < β₁)
    (hd : 0 ≤ d) (w u : ℂ) :
    agmScalar d ‖uUpdateScalar c₀ .agm β₁ d w‖ +
        β₁ / 2 * ‖uUpdateScalar c₀ .agm β₁ d w - w‖ ^ 2 ≤
      agmScalar d ‖u‖ + β₁ / 2 * ‖u - w‖ ^ 2 := by
  set ρStar : ℝ := uUpdateRadius .agm β₁ d ‖w‖
  have hnorm_star : ‖uUpdateScalar c₀ .agm β₁ d w‖ = ρStar :=
    norm_uUpdateScalar_eq hc₀ .agm hβ₁ hd w
  have hsub_star : ‖uUpdateScalar c₀ .agm β₁ d w - w‖ ^ 2 = (ρStar - ‖w‖) ^ 2 := by
    rw [uUpdateScalar_def, norm_ofReal_mul_sgnWith_sub_self c₀ ρStar w (Or.inr hc₀), sq_abs]
  have hsub_u : (‖u‖ - ‖w‖) ^ 2 ≤ ‖u - w‖ ^ 2 := norm_sub_sq_ge_sq_norm_sub_norm u w
  have hlin : (1 + β₁) * ρStar = Real.sqrt d + β₁ * ‖w‖ := by
    dsimp [ρStar]
    rw [uUpdateRadius_def]
    field_simp [(show 1 + β₁ ≠ 0 by linarith)]
  have hsqrt : Real.sqrt d = (1 + β₁) * ρStar - β₁ * ‖w‖ := by linarith
  have hdiff : (agmScalar d ‖u‖ + β₁ / 2 * (‖u‖ - ‖w‖) ^ 2) -
      (agmScalar d ρStar + β₁ / 2 * (ρStar - ‖w‖) ^ 2) =
      (1 + β₁) / 2 * (‖u‖ - ρStar) ^ 2 := by
    rw [agmScalar_def, agmScalar_def, hsqrt]
    ring
  have hsq_nn : 0 ≤ (1 + β₁) / 2 * (‖u‖ - ρStar) ^ 2 := by positivity
  rw [hnorm_star, hsub_star]
  nlinarith [mul_le_mul_of_nonneg_left hsub_u (half_pos hβ₁).le]

/-- Scalar real-valued optimality of `uUpdateScalar` for the IPM fidelity metric when
`d = 0 ∨ u ≠ 0`. -/
theorem uUpdateScalar_isMin_ipm_real {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {β₁ d : ℝ} (hβ₁ : 0 < β₁)
    (hd : 0 ≤ d) (w : ℂ) {u : ℂ} (hu : d = 0 ∨ u ≠ 0) :
    ipmScalarReal d ‖uUpdateScalar c₀ .ipm β₁ d w‖ +
        β₁ / 2 * ‖uUpdateScalar c₀ .ipm β₁ d w - w‖ ^ 2 ≤
      ipmScalarReal d ‖u‖ + β₁ / 2 * ‖u - w‖ ^ 2 := by
  set ρStar : ℝ := uUpdateRadius .ipm β₁ d ‖w‖
  have hnorm_star : ‖uUpdateScalar c₀ .ipm β₁ d w‖ = ρStar :=
    norm_uUpdateScalar_eq hc₀ .ipm hβ₁ hd w
  have hsub_star : ‖uUpdateScalar c₀ .ipm β₁ d w - w‖ ^ 2 = (ρStar - ‖w‖) ^ 2 := by
    rw [uUpdateScalar_def, norm_ofReal_mul_sgnWith_sub_self c₀ ρStar w (Or.inr hc₀), sq_abs]
  have hsub_u : (‖u‖ - ‖w‖) ^ 2 ≤ ‖u - w‖ ^ 2 := norm_sub_sq_ge_sq_norm_sub_norm u w
  rw [hnorm_star, hsub_star]
  by_cases hd0 : d = 0
  · subst hd0
    have hρ0 : ρStar = (β₁ * ‖w‖) / (1 + β₁) :=
      uUpdateRadius_ipm_zero hβ₁ (norm_nonneg w)
    have hlin : (1 + β₁) * ρStar = β₁ * ‖w‖ := by
      rw [hρ0]
      field_simp [(show 1 + β₁ ≠ 0 by linarith)]
    have hdiff : (ipmScalarReal 0 ‖u‖ + β₁ / 2 * (‖u‖ - ‖w‖) ^ 2) -
        (ipmScalarReal 0 ρStar + β₁ / 2 * (ρStar - ‖w‖) ^ 2) =
        (1 + β₁) / 2 * (‖u‖ - ρStar) ^ 2 := by
      rw [ipmScalarReal_def, ipmScalarReal_def]
      simp only [↓reduceIte, sub_zero]
      have hmul : ((1 + β₁) * ρStar - β₁ * ‖w‖) * (‖u‖ - ρStar) = 0 := by
        rw [hlin, sub_self, zero_mul]
      have hid : 1 / 2 * (‖u‖ ^ 2) + β₁ / 2 * (‖u‖ - ‖w‖) ^ 2 -
          (1 / 2 * (ρStar ^ 2) + β₁ / 2 * (ρStar - ‖w‖) ^ 2) =
          (1 + β₁) / 2 * (‖u‖ - ρStar) ^ 2 +
            ((1 + β₁) * ρStar - β₁ * ‖w‖) * (‖u‖ - ρStar) := by
        ring
      linarith
    have hsq_nn : 0 ≤ (1 + β₁) / 2 * (‖u‖ - ρStar) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsub_u (half_pos hβ₁).le]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hu_ne : u ≠ 0 := hu.resolve_left hd0
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
    have hρStar_pos : 0 < ρStar := by
      have hs : 0 < Real.sqrt (d / (1 + β₁)) := Real.sqrt_pos.2 (div_pos hd_pos (by linarith))
      exact hs.trans_le (uUpdateRadius_ipm_ge_sqrt_div hβ₁ hd (norm_nonneg w))
    have hlog :=
      Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hu_pos) (sq_pos_of_pos hρStar_pos))
    rw [Real.log_div (sq_pos_of_pos hu_pos).ne' (sq_pos_of_pos hρStar_pos).ne'] at hlog
    have hquad := uUpdateRadius_ipm_quad hβ₁ (r := ‖w‖) hd
    have hquad' : d = (1 + β₁) * ρStar ^ 2 - β₁ * ‖w‖ * ρStar := by
      dsimp only [ρStar] at hquad ⊢
      linarith
    have hlog_mul : d * (Real.log (‖u‖ ^ 2) - Real.log (ρStar ^ 2)) ≤
        d * (‖u‖ ^ 2 / ρStar ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hlog hd_pos.le
    have hfrac : d * (‖u‖ ^ 2 / ρStar ^ 2 - 1) =
        (1 + β₁) * (‖u‖ ^ 2 - ρStar ^ 2) - (β₁ * ‖w‖ / ρStar) * (‖u‖ ^ 2 - ρStar ^ 2) := by
      conv_lhs => rw [hquad']
      field_simp [hρStar_pos.ne']
    rw [hfrac] at hlog_mul
    have hsq_term : (1 + β₁) * (‖u‖ ^ 2 - ρStar ^ 2) - 2 * β₁ * ‖w‖ * (‖u‖ - ρStar) -
        ((1 + β₁) * (‖u‖ ^ 2 - ρStar ^ 2) - (β₁ * ‖w‖ / ρStar) * (‖u‖ ^ 2 - ρStar ^ 2)) =
        (β₁ * ‖w‖ / ρStar) * (‖u‖ - ρStar) ^ 2 := by
      field_simp [hρStar_pos.ne']
      ring
    have hsq_nn : 0 ≤ (β₁ * ‖w‖ / ρStar) * (‖u‖ - ρStar) ^ 2 := by positivity
    have hlow : ipmScalarReal d ρStar + β₁ / 2 * (ρStar - ‖w‖) ^ 2 ≤
        ipmScalarReal d ‖u‖ + β₁ / 2 * (‖u‖ - ‖w‖) ^ 2 := by
      rw [ipmScalarReal_def, ipmScalarReal_def]
      simp only [hd0, ↓reduceIte]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsub_u (half_pos hβ₁).le]

/-- Scalar extended-real optimality of `uUpdateScalar` for the IPM fidelity metric. -/
theorem uUpdateScalar_isMin_ipm {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) {β₁ d : ℝ} (hβ₁ : 0 < β₁)
    (hd : 0 ≤ d) (w u : ℂ) :
    ipmScalarEReal d (uUpdateScalar c₀ .ipm β₁ d w) +
        ((β₁ / 2 * ‖uUpdateScalar c₀ .ipm β₁ d w - w‖ ^ 2 : ℝ) : EReal) ≤
      ipmScalarEReal d u + ((β₁ / 2 * ‖u - w‖ ^ 2 : ℝ) : EReal) := by
  by_cases htop : 0 < d ∧ u = 0
  · rw [ipmScalarEReal_def d u]
    simp only [htop.1, htop.2, and_self, ↓reduceIte, EReal.top_add_coe, le_top]
  · have hu : d = 0 ∨ u ≠ 0 := by
      by_cases hd0 : d = 0
      · exact Or.inl hd0
      · exact Or.inr fun h0 ↦ htop ⟨lt_of_le_of_ne hd (Ne.symm hd0), h0⟩
    have hnot_star : ¬(0 < d ∧ uUpdateScalar c₀ .ipm β₁ d w = 0) :=
      fun ⟨hd_pos, h0⟩ ↦ uUpdateScalar_ne_zero_of_ipm_pos hc₀ hβ₁ hd_pos w h0
    rw [ipmScalarEReal_def d (uUpdateScalar c₀ .ipm β₁ d w), ipmScalarEReal_def d u]
    simp only [hnot_star, htop, ↓reduceIte]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact uUpdateScalar_isMin_ipm_real hc₀ hβ₁ hd w hu

private lemma fidelityTermEReal_add_sq_eq {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    (β₁ : ℝ) (u w' : EuclideanSpace ℂ (Fin (m * m))) :
    fidelityTermEReal metric d u + ((β₁ / 2 * ‖u - w'‖ ^ 2 : ℝ) : EReal) =
      ∑ k : Fin (m * m),
        ((match metric with
          | .agm => ((agmScalar (d k) ‖u k‖ : ℝ) : EReal)
          | .ipm => ipmScalarEReal (d k) (u k)) +
          ((β₁ / 2 * ‖u k - w' k‖ ^ 2 : ℝ) : EReal)) := by
  rw [norm_sq_eq_sum_norm_sq, Finset.mul_sum, coe_finset_sum_ereal]
  cases metric with
  | agm =>
    rw [fidelityTermEReal_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ rfl
  | ipm =>
    rw [fidelityTermEReal_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- Global optimality of `uUpdateVec` for the single-scan `u`-subproblem objective. -/
theorem uUpdateVec_isMinOn {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {m : ℕ} {β₁ : ℝ} (hβ₁ : 0 < β₁) {d : Fin (m * m) → ℝ} (hd : ∀ k, 0 ≤ d k)
    (w Λ : EuclideanSpace ℂ (Fin (m * m))) :
    IsMinOn
      (fun u ↦ fidelityTermEReal metric d u +
        ((⟪Λ, u - w⟫_ℝ + β₁ / 2 * ‖u - w‖ ^ 2 : ℝ) : EReal))
      Set.univ (uUpdateVec c₀ metric β₁ d (w - β₁⁻¹ • Λ)) := by
  intro u _
  set w' := w - β₁⁻¹ • Λ
  set uStar := uUpdateVec c₀ metric β₁ d w'
  change fidelityTermEReal metric d uStar +
      ((⟪Λ, uStar - w⟫_ℝ + β₁ / 2 * ‖uStar - w‖ ^ 2 : ℝ) : EReal) ≤
    fidelityTermEReal metric d u + ((⟪Λ, u - w⟫_ℝ + β₁ / 2 * ‖u - w‖ ^ 2 : ℝ) : EReal)
  have hrewrite : ∀ v : EuclideanSpace ℂ (Fin (m * m)),
      fidelityTermEReal metric d v + ((⟪Λ, v - w⟫_ℝ + β₁ / 2 * ‖v - w‖ ^ 2 : ℝ) : EReal) =
        (fidelityTermEReal metric d v + ((β₁ / 2 * ‖v - w'‖ ^ 2 : ℝ) : EReal)) +
          ((-(1 / (2 * β₁) * ‖Λ‖ ^ 2) : ℝ) : EReal) := fun v ↦ by
    have hcomp := complete_square_real hβ₁.ne' Λ (v - w)
    have hshift : v - w + β₁⁻¹ • Λ = v - w' := by dsimp [w']; abel
    rw [hcomp, hshift, sub_eq_add_neg, EReal.coe_add, ← add_assoc]
  rw [hrewrite uStar, hrewrite u]
  refine add_le_add ?_ le_rfl
  rw [fidelityTermEReal_add_sq_eq, fidelityTermEReal_add_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  cases metric with
  | agm =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, uUpdateVec_apply]
    exact uUpdateScalar_isMin_agm hc₀ hβ₁ (hd k) (w' k) (u k)
  | ipm =>
    rw [uUpdateVec_apply]
    exact uUpdateScalar_isMin_ipm hc₀ hβ₁ (hd k) (w' k) (u k)

/-- Global optimality of the closed-form `u`-update in the `u`-slot of the extended-real
augmented Lagrangian `augLagrangianEReal`. -/
theorem uUpdateVec_isMinOn_augLagrangianEReal (m n N : ℕ) [NeZero m] [NeZero n]
    {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (ω : EuclideanSpace ℂ (Fin (m * m)))
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))))
    (y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    IsMinOn (fun u ↦ augLagrangianEReal m n N metric S d lam α β₁ β₂ u ω v z Λ y) Set.univ
      (WithLp.toLp 2 fun j : Fin N ↦
        uUpdateVec c₀ metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) ω z) - β₁⁻¹ • Λ j)) := by
  intro u _
  set uStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) :=
    WithLp.toLp 2 fun j : Fin N ↦
      uUpdateVec c₀ metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) ω z) - β₁⁻¹ • Λ j)
  change augLagrangianEReal m n N metric S d lam α β₁ β₂ uStar ω v z Λ y ≤
    augLagrangianEReal m n N metric S d lam α β₁ β₂ u ω v z Λ y
  have hrewrite : ∀ u' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))),
      augLagrangianEReal m n N metric S d lam α β₁ β₂ u' ω v z Λ y =
        (∑ j : Fin N,
          (fidelityTermEReal metric (d j) (u' j) +
            ((⟪Λ j, u' j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
              β₁ / 2 * ‖u' j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2 : ℝ) : EReal))) +
          ((lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ +
            β₂ / 2 * ‖v - grad2D n z‖ ^ 2 : ℝ) : EReal) := fun u' ↦ by
    have hreal :
        (∑ j : Fin N,
          (⟪Λ j, u' j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
            β₁ / 2 * ‖u' j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
          lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2 =
        (∑ j : Fin N,
          (⟪Λ j, u' j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
            β₁ / 2 * ‖u' j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
          (lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ + β₂ / 2 * ‖v - grad2D n z‖ ^ 2) := by
      ring
    rw [augLagrangianEReal_def, hreal, EReal.coe_add, ← add_assoc, coe_finset_sum_ereal,
      Finset.sum_add_distrib]
  rw [hrewrite uStar, hrewrite u]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
  exact uUpdateVec_isMinOn hc₀ metric hβ₁ (hd j)
    (dftEquiv m (probeMaskMul (S j) ω z)) (Λ j) (Set.mem_univ (u j))

/-- Dual norm bound `‖Λ‖ ≤ (1 + β₁) * ‖u*‖ + β₁ * ‖w‖` for
`u* = uUpdateVec c₀ metric β₁ d (w - β₁⁻¹ • Λ)`. -/
theorem norm_le_of_uUpdateVec {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {m : ℕ} {β₁ : ℝ} (hβ₁ : 0 < β₁) {d : Fin (m * m) → ℝ} (hd : ∀ k, 0 ≤ d k)
    (w Λ : EuclideanSpace ℂ (Fin (m * m))) :
    ‖Λ‖ ≤ (1 + β₁) * ‖uUpdateVec c₀ metric β₁ d (w - β₁⁻¹ • Λ)‖ + β₁ * ‖w‖ := by
  set w' := w - β₁⁻¹ • Λ
  set uStar := uUpdateVec c₀ metric β₁ d w'
  have hcoord : ∀ k : Fin (m * m), (β₁ / (1 + β₁)) * ‖w' k‖ ≤ ‖uStar k‖ := by
    intro k
    have hnorm : ‖uStar k‖ = uUpdateRadius metric β₁ (d k) ‖w' k‖ := by
      change ‖uUpdateVec c₀ metric β₁ d w' k‖ = _
      rw [uUpdateVec_apply]
      exact norm_uUpdateScalar_eq hc₀ metric hβ₁ (hd k) (w' k)
    rw [hnorm]
    exact div_one_add_mul_le_uUpdateRadius metric hβ₁ (hd k) (norm_nonneg _)
  have hvec : (β₁ / (1 + β₁)) * ‖w'‖ ≤ ‖uStar‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg uStar) ?_
    rw [mul_pow, norm_sq_eq_sum_norm_sq w', norm_sq_eq_sum_norm_sq uStar, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (div_nonneg hβ₁.le (by linarith)) (norm_nonneg _))
      (hcoord k) 2
  have hrev : β₁⁻¹ * ‖Λ‖ - ‖w‖ ≤ ‖w'‖ := by
    have h1 : ‖β₁⁻¹ • Λ‖ - ‖w‖ ≤ ‖β₁⁻¹ • Λ - w‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hβ₁.le), norm_sub_rev] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hrev (div_nonneg hβ₁.le (show 0 ≤ 1 + β₁ by linarith))
  have hcomb : (β₁ / (1 + β₁)) * (β₁⁻¹ * ‖Λ‖ - ‖w‖) ≤ ‖uStar‖ := hmul.trans hvec
  have hmul2 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 + β₁ by linarith)
  have hlhs : (1 + β₁) * ((β₁ / (1 + β₁)) * (β₁⁻¹ * ‖Λ‖ - ‖w‖)) = ‖Λ‖ - β₁ * ‖w‖ := by
    field_simp [(show 1 + β₁ ≠ 0 by linarith), hβ₁.ne']
  rw [hlhs] at hmul2
  linarith

/-- First-order subdifferential KKT identity at `u* = uUpdateVec c₀ metric β₁ d (w - β₁⁻¹ • Λ)`
matching `IsKKTPoint`. -/
theorem uUpdateVec_kkt_eq {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    {m : ℕ} {β₁ : ℝ} (hβ₁ : 0 < β₁) {d : Fin (m * m) → ℝ} (hd : ∀ k, 0 ≤ d k)
    (w Λ : EuclideanSpace ℂ (Fin (m * m))) :
    match metric with
    | .agm => ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uUpdateVec c₀ .agm β₁ d (w - β₁⁻¹ • Λ) k)) ∧
          ∀ k, s k * ((‖uUpdateVec c₀ .agm β₁ d (w - β₁⁻¹ • Λ) k‖ - Real.sqrt (d k) : ℝ) : ℂ) +
            (Λ + β₁ • (uUpdateVec c₀ .agm β₁ d (w - β₁⁻¹ • Λ) - w)) k = 0
    | .ipm => (∀ k, 0 < d k → uUpdateVec c₀ .ipm β₁ d (w - β₁⁻¹ • Λ) k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (uUpdateVec c₀ .ipm β₁ d (w - β₁⁻¹ • Λ) k)) ∧
            ∀ k, s k *
                ((if d k = 0 then ‖uUpdateVec c₀ .ipm β₁ d (w - β₁⁻¹ • Λ) k‖
                  else ‖uUpdateVec c₀ .ipm β₁ d (w - β₁⁻¹ • Λ) k‖ -
                    d k / ‖uUpdateVec c₀ .ipm β₁ d (w - β₁⁻¹ • Λ) k‖ : ℝ) : ℂ) +
              (Λ + β₁ • (uUpdateVec c₀ .ipm β₁ d (w - β₁⁻¹ • Λ) - w)) k = 0 := by
  set w' := w - β₁⁻¹ • Λ
  let s : EuclideanSpace ℂ (Fin (m * m)) := WithLp.toLp 2 (fun k ↦ sgnWith c₀ (w' k))
  have hs_mem : ∀ k, s k ∈ signSet (uUpdateVec c₀ metric β₁ d w' k) := fun k ↦ by
    rw [uUpdateVec_apply, uUpdateScalar_def]
    change sgnWith c₀ (w' k) ∈ signSet _
    rw [mem_signSet_iff]
    set ρ : ℝ := uUpdateRadius metric β₁ (d k) ‖w' k‖
    have hρ_nn : 0 ≤ ρ := uUpdateRadius_nonneg metric hβ₁ (hd k) (norm_nonneg (w' k))
    by_cases h0 : ((ρ : ℝ) : ℂ) * sgnWith c₀ (w' k) = 0
    · exact Or.inl ⟨h0, (norm_sgnWith_eq_one hc₀ (w' k)).le⟩
    · refine Or.inr ⟨h0, ?_⟩
      have hρ_ne : ρ ≠ 0 := fun hr0 ↦ h0 (by simp [hr0])
      have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ_ne)
      have hnorm : ‖((ρ : ℝ) : ℂ) * sgnWith c₀ (w' k)‖ = ρ :=
        norm_ofReal_mul_sgnWith c₀ hρ_nn (w' k) (Or.inr hc₀)
      rw [hnorm]
      have hc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ_pos.ne'
      field_simp [hc_ne]
  have hres : ∀ k, (Λ + β₁ • (uUpdateVec c₀ metric β₁ d w' - w)) k =
      s k * ((β₁ * uUpdateRadius metric β₁ (d k) ‖w' k‖ - β₁ * ‖w' k‖ : ℝ) : ℂ) := fun k ↦ by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, uUpdateVec_apply, uUpdateScalar_def]
    change Λ k + (β₁ : ℂ) *
        (((uUpdateRadius metric β₁ (d k) ‖w' k‖ : ℝ) : ℂ) * sgnWith c₀ (w' k) - w k) = _
    have hΛw : Λ k - (β₁ : ℂ) * w k = -((β₁ : ℂ) * w' k) := by
      have hwk : w' k = w k - (β₁⁻¹ : ℂ) * Λ k := by simp [w', Complex.real_smul]
      rw [hwk, mul_sub, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hβ₁.ne'), one_mul]
      ring
    have hw'_eq : w' k = (‖w' k‖ : ℂ) * sgnWith c₀ (w' k) := (norm_mul_sgnWith c₀ (w' k)).symm
    change _ = sgnWith c₀ (w' k) * _
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    calc Λ k + (β₁ : ℂ) *
          (((uUpdateRadius metric β₁ (d k) ‖w' k‖ : ℝ) : ℂ) * sgnWith c₀ (w' k) - w k)
        = (β₁ : ℂ) * ((uUpdateRadius metric β₁ (d k) ‖w' k‖ : ℝ) : ℂ) * sgnWith c₀ (w' k) +
            (Λ k - (β₁ : ℂ) * w k) := by ring
      _ = (β₁ : ℂ) * ((uUpdateRadius metric β₁ (d k) ‖w' k‖ : ℝ) : ℂ) * sgnWith c₀ (w' k) -
            (β₁ : ℂ) * ((‖w' k‖ : ℂ) * sgnWith c₀ (w' k)) := by
          conv_lhs => rw [hΛw]; rhs; rw [hw'_eq]
          ring
      _ = sgnWith c₀ (w' k) *
            ((β₁ : ℂ) * (uUpdateRadius metric β₁ (d k) ‖w' k‖ : ℂ) -
              (β₁ : ℂ) * (‖w' k‖ : ℂ)) := by ring
  cases metric with
  | agm =>
    refine ⟨s, hs_mem, fun k ↦ ?_⟩
    rw [hres k, uUpdateVec_apply, norm_uUpdateScalar_eq hc₀ .agm hβ₁ (hd k) (w' k),
      ← mul_add, ← Complex.ofReal_add]
    have hzero : (uUpdateRadius .agm β₁ (d k) ‖w' k‖ - Real.sqrt (d k)) +
        (β₁ * uUpdateRadius .agm β₁ (d k) ‖w' k‖ - β₁ * ‖w' k‖) = 0 := by
      rw [uUpdateRadius_def]
      field_simp [(show 1 + β₁ ≠ 0 by linarith)]
      ring
    rw [hzero, Complex.ofReal_zero, mul_zero]
  | ipm =>
    refine ⟨fun k hk ↦ ?_, s, hs_mem, fun k ↦ ?_⟩
    · rw [uUpdateVec_apply]
      exact uUpdateScalar_ne_zero_of_ipm_pos hc₀ hβ₁ hk (w' k)
    · rw [hres k, uUpdateVec_apply, norm_uUpdateScalar_eq hc₀ .ipm hβ₁ (hd k) (w' k),
        ← mul_add, ← Complex.ofReal_add]
      by_cases hdk : d k = 0
      · simp only [hdk, ↓reduceIte]
        have hzero : uUpdateRadius .ipm β₁ 0 ‖w' k‖ +
            (β₁ * uUpdateRadius .ipm β₁ 0 ‖w' k‖ - β₁ * ‖w' k‖) = 0 := by
          rw [uUpdateRadius_ipm_zero hβ₁ (norm_nonneg _)]
          field_simp [(show 1 + β₁ ≠ 0 by linarith)]
          ring
        rw [hzero, Complex.ofReal_zero, mul_zero]
      · simp only [hdk, ↓reduceIte]
        have hdk_pos : 0 < d k := lt_of_le_of_ne (hd k) (Ne.symm hdk)
        have hρ_pos : 0 < uUpdateRadius .ipm β₁ (d k) ‖w' k‖ :=
          (Real.sqrt_pos.2 (div_pos hdk_pos (by linarith))).trans_le
            (uUpdateRadius_ipm_ge_sqrt_div hβ₁ (hd k) (norm_nonneg _))
        have hquad := uUpdateRadius_ipm_quad hβ₁ (r := ‖w' k‖) (hd k)
        have hzero : (uUpdateRadius .ipm β₁ (d k) ‖w' k‖ -
              d k / uUpdateRadius .ipm β₁ (d k) ‖w' k‖) +
            (β₁ * uUpdateRadius .ipm β₁ (d k) ‖w' k‖ - β₁ * ‖w' k‖) = 0 := by
          field_simp [hρ_pos.ne']
          linarith
        rw [hzero, Complex.ofReal_zero, mul_zero]

/-- Nonvanishing limit criterion for IPM `u`-iterates bounded below by `√(d_k / (1 + β₁))`. -/
theorem ipm_ne_zero_of_tendsto_of_bound {m : ℕ} {β₁ : ℝ} (hβ₁ : 0 < β₁)
    {d : Fin (m * m) → ℝ}
    {uSeq : ℕ → EuclideanSpace ℂ (Fin (m * m))}
    {uStar : EuclideanSpace ℂ (Fin (m * m))}
    (hbound : ∀ t k, 0 < d k → Real.sqrt (d k / (1 + β₁)) ≤ ‖uSeq t k‖)
    (hu : Tendsto uSeq atTop (𝓝 uStar)) (k : Fin (m * m)) (hk : 0 < d k) :
    uStar k ≠ 0 := by
  have hlim_k : Tendsto (fun t ↦ ‖uSeq t k‖) atTop (𝓝 ‖uStar k‖) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).tendsto uStar |>.comp hu).norm
  have hle : Real.sqrt (d k / (1 + β₁)) ≤ ‖uStar k‖ :=
    ge_of_tendsto hlim_k (Eventually.of_forall fun t ↦ hbound t k hk)
  have hpos : 0 < Real.sqrt (d k / (1 + β₁)) :=
    Real.sqrt_pos.2 (div_pos hk (by linarith))
  exact norm_pos_iff.1 (hpos.trans_le hle)

private lemma signSet_coord_limit {uSeq : ℕ → ℂ} {sSeq : ℕ → ℂ} {uStar : ℂ}
    (hs : ∀ t, sSeq t ∈ signSet (uSeq t)) (hu : Tendsto uSeq atTop (𝓝 uStar)) :
    ∃ (φ : ℕ → ℕ) (sStar : ℂ), StrictMono φ ∧ Tendsto (fun n ↦ sSeq (φ n)) atTop (𝓝 sStar) ∧
      sStar ∈ signSet uStar := by
  have hball : ∀ t, sSeq t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_one_of_mem_signSet (hs t)
  obtain ⟨sStar, hsStar_ball, φ, hφ, hs_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hball
  refine ⟨φ, sStar, hφ, hs_lim, ?_⟩
  rw [mem_signSet_iff]
  by_cases hu0 : uStar = 0
  · exact Or.inl ⟨hu0, by simpa [Metric.mem_closedBall, dist_zero_right] using hsStar_ball⟩
  · refine Or.inr ⟨hu0, ?_⟩
    have huφ : Tendsto (fun n ↦ uSeq (φ n)) atTop (𝓝 uStar) :=
      hu.comp hφ.tendsto_atTop
    have hev : ∀ᶠ n in atTop, sSeq (φ n) = uSeq (φ n) / (‖uSeq (φ n)‖ : ℂ) := by
      filter_upwards [huφ.eventually (isOpen_ne.mem_nhds hu0)] with n hn
      rcases mem_signSet_iff.1 (hs (φ n)) with ⟨h0, _⟩ | ⟨_, heq⟩
      · exact False.elim (hn h0)
      · exact heq
    have hdiv_lim : Tendsto (fun n ↦ uSeq (φ n) / (‖uSeq (φ n)‖ : ℂ)) atTop
        (𝓝 (uStar / (‖uStar‖ : ℂ))) := by
      have hnorm_lim : Tendsto (fun n ↦ (‖uSeq (φ n)‖ : ℂ)) atTop (𝓝 (‖uStar‖ : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp huφ.norm
      exact huφ.div hnorm_lim (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0))
    exact tendsto_nhds_unique hs_lim (hdiv_lim.congr' (hev.mono fun _ h ↦ h.symm))

private lemma ipm_coord_kkt_of_ne_zero {dk : ℝ} (hdk : dk ≠ 0) {uSeq sSeq ΛSeq : ℕ → ℂ}
    {uStar sStar ΛStar : ℂ} (hu_ne : uStar ≠ 0) (hu : Tendsto uSeq atTop (𝓝 uStar))
    (hs : Tendsto sSeq atTop (𝓝 sStar)) (hΛ : Tendsto ΛSeq atTop (𝓝 ΛStar))
    (heq : ∀ n, sSeq n * ((if dk = 0 then ‖uSeq n‖
        else ‖uSeq n‖ - dk / ‖uSeq n‖ : ℝ) : ℂ) + ΛSeq n = 0) :
    sStar * ((if dk = 0 then ‖uStar‖ else ‖uStar‖ - dk / ‖uStar‖ : ℝ) : ℂ) + ΛStar = 0 := by
  have hnorm_lim : Tendsto (fun n ↦ ‖uSeq n‖) atTop (𝓝 ‖uStar‖) := hu.norm
  have hcoeff : Tendsto (fun n ↦ ((‖uSeq n‖ - dk / ‖uSeq n‖ : ℝ) : ℂ)) atTop
      (𝓝 ((‖uStar‖ - dk / ‖uStar‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hnorm_lim.sub (tendsto_const_nhds.div hnorm_lim (norm_ne_zero_iff.2 hu_ne)))
  have hsum : Tendsto (fun n ↦
      sSeq n * ((‖uSeq n‖ - dk / ‖uSeq n‖ : ℝ) : ℂ) + ΛSeq n)
      atTop (𝓝 (sStar * ((‖uStar‖ - dk / ‖uStar‖ : ℝ) : ℂ) + ΛStar)) :=
    (hs.mul hcoeff).add hΛ
  simpa [hdk] using tendsto_nhds_unique hsum
    (tendsto_const_nhds.congr fun n ↦ by simpa [hdk] using (heq n).symm)

/-- Sequential closure of the `u`-subproblem KKT inclusion using compactness of
`Metric.closedBall (0 : ℂ) 1`. -/
theorem u_kkt_of_tendsto {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    {uSeq ΛSeq : ℕ → EuclideanSpace ℂ (Fin (m * m))}
    {uStar ΛStar : EuclideanSpace ℂ (Fin (m * m))}
    (hmem : ∀ t, match metric with
      | .agm => ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (uSeq t k)) ∧
            ∀ k, s k * ((‖uSeq t k‖ - Real.sqrt (d k) : ℝ) : ℂ) + ΛSeq t k = 0
      | .ipm => (∀ k, 0 < d k → uSeq t k ≠ 0) ∧
          ∃ s : EuclideanSpace ℂ (Fin (m * m)),
            (∀ k, s k ∈ signSet (uSeq t k)) ∧
              ∀ k, s k * ((if d k = 0 then ‖uSeq t k‖
                  else ‖uSeq t k‖ - d k / ‖uSeq t k‖ : ℝ) : ℂ) + ΛSeq t k = 0)
    (hu : Tendsto uSeq atTop (𝓝 uStar))
    (hΛ : Tendsto ΛSeq atTop (𝓝 ΛStar))
    (hpos : metric = .ipm → ∀ k, 0 < d k → uStar k ≠ 0) :
    match metric with
    | .agm => ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uStar k)) ∧
          ∀ k, s k * ((‖uStar k‖ - Real.sqrt (d k) : ℝ) : ℂ) + ΛStar k = 0
    | .ipm => (∀ k, 0 < d k → uStar k ≠ 0) ∧
        ∃ s : EuclideanSpace ℂ (Fin (m * m)),
          (∀ k, s k ∈ signSet (uStar k)) ∧
            ∀ k, s k * ((if d k = 0 then ‖uStar k‖
                else ‖uStar k‖ - d k / ‖uStar k‖ : ℝ) : ℂ) + ΛStar k = 0 := by
  have hu_k : ∀ k : Fin (m * m), Tendsto (fun t ↦ uSeq t k) atTop (𝓝 (uStar k)) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).tendsto uStar |>.comp hu
  have hΛ_k : ∀ k : Fin (m * m), Tendsto (fun t ↦ ΛSeq t k) atTop (𝓝 (ΛStar k)) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).tendsto ΛStar |>.comp hΛ
  cases metric with
  | agm =>
    choose sSeq hs_mem hs_eq using hmem
    have hex : ∀ k : Fin (m * m), ∃ sStar : ℂ, sStar ∈ signSet (uStar k) ∧
        sStar * ((‖uStar k‖ - Real.sqrt (d k) : ℝ) : ℂ) + ΛStar k = 0 := by
      intro k
      obtain ⟨φ, sStar, hφ, hs_lim, hsStar⟩ :=
        signSet_coord_limit (fun t ↦ hs_mem t k) (hu_k k)
      refine ⟨sStar, hsStar, ?_⟩
      have hcoeff : Tendsto (fun n ↦ ((‖uSeq (φ n) k‖ - Real.sqrt (d k) : ℝ) : ℂ)) atTop
          (𝓝 ((‖uStar k‖ - Real.sqrt (d k) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (((hu_k k).comp hφ.tendsto_atTop).norm.sub tendsto_const_nhds)
      have hsum : Tendsto (fun n ↦ sSeq (φ n) k * ((‖uSeq (φ n) k‖ - Real.sqrt (d k) : ℝ) : ℂ) +
          ΛSeq (φ n) k) atTop (𝓝 (sStar * ((‖uStar k‖ - Real.sqrt (d k) : ℝ) : ℂ) + ΛStar k)) :=
        (hs_lim.mul hcoeff).add ((hΛ_k k).comp hφ.tendsto_atTop)
      exact tendsto_nhds_unique hsum
        (tendsto_const_nhds.congr fun n ↦ (hs_eq (φ n) k).symm)
    choose sStar hsStar_mem hsStar_eq using hex
    exact ⟨WithLp.toLp 2 sStar, hsStar_mem, hsStar_eq⟩
  | ipm =>
    have hne0 : ∀ k, 0 < d k → uStar k ≠ 0 := hpos rfl
    have hex_seq : ∀ t, ∃ s : EuclideanSpace ℂ (Fin (m * m)),
        (∀ k, s k ∈ signSet (uSeq t k)) ∧
          ∀ k, s k * ((if d k = 0 then ‖uSeq t k‖
              else ‖uSeq t k‖ - d k / ‖uSeq t k‖ : ℝ) : ℂ) + ΛSeq t k = 0 :=
      fun t ↦ (hmem t).2
    choose sSeq hs_mem hs_eq using hex_seq
    have hex : ∀ k : Fin (m * m), ∃ sStar : ℂ, sStar ∈ signSet (uStar k) ∧
        sStar * ((if d k = 0 then ‖uStar k‖
            else ‖uStar k‖ - d k / ‖uStar k‖ : ℝ) : ℂ) + ΛStar k = 0 := by
      intro k
      obtain ⟨φ, sStar, hφ, hs_lim, hsStar⟩ :=
        signSet_coord_limit (fun t ↦ hs_mem t k) (hu_k k)
      refine ⟨sStar, hsStar, ?_⟩
      by_cases hdk : d k = 0
      · have hcoeff : Tendsto (fun n ↦ ((‖uSeq (φ n) k‖ : ℝ) : ℂ)) atTop
            (𝓝 ((‖uStar k‖ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((hu_k k).comp hφ.tendsto_atTop).norm
        have hsum : Tendsto (fun n ↦ sSeq (φ n) k * ((‖uSeq (φ n) k‖ : ℝ) : ℂ) +
            ΛSeq (φ n) k) atTop (𝓝 (sStar * ((‖uStar k‖ : ℝ) : ℂ) + ΛStar k)) :=
          (hs_lim.mul hcoeff).add ((hΛ_k k).comp hφ.tendsto_atTop)
        simpa [hdk] using tendsto_nhds_unique hsum
          (tendsto_const_nhds.congr fun n ↦ by simpa [hdk] using (hs_eq (φ n) k).symm)
      · by_cases hu0 : uStar k = 0
        · have hdk_neg : d k < 0 := by
            rcases lt_or_gt_of_ne hdk with hlt | hgt
            · exact hlt
            · exact False.elim (hne0 k hgt hu0)
          have hev0 : ∀ᶠ n in atTop, uSeq (φ n) k = 0 := by
            by_contra hnot
            rw [Filter.not_eventually] at hnot
            have hΛ_bd : ∀ᶠ n in atTop, ‖ΛSeq (φ n) k‖ < ‖ΛStar k‖ + 1 := by
              have hlim := ((hΛ_k k).comp hφ.tendsto_atTop).norm
              exact hlim.eventually (Iio_mem_nhds (by linarith))
            have hu_small : ∀ᶠ n in atTop, ‖uSeq (φ n) k‖ < (-d k) / (‖ΛStar k‖ + 1) := by
              have hpos_r : 0 < (-d k) / (‖ΛStar k‖ + 1) :=
                div_pos (neg_pos.2 hdk_neg) (by positivity)
              have hlim := ((hu_k k).comp hφ.tendsto_atTop).norm
              rw [hu0, norm_zero] at hlim
              exact hlim.eventually (Iio_mem_nhds hpos_r)
            obtain ⟨n, hne_n, hΛ_n, hu_n⟩ :=
              (hnot.and_eventually (hΛ_bd.and hu_small)).exists
            have hΛ_eq := hs_eq (φ n) k
            simp only [hdk, ↓reduceIte] at hΛ_eq
            have hs_norm : ‖sSeq (φ n) k‖ = 1 := by
              rcases mem_signSet_iff.1 (hs_mem (φ n) k) with ⟨h0, _⟩ | ⟨_, heq⟩
              · exact False.elim (hne_n h0)
              · rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.2 hne_n)]
            have hneg_eq : ‖ΛSeq (φ n) k‖ = |‖uSeq (φ n) k‖ - d k / ‖uSeq (φ n) k‖| := by
              have heq' : ΛSeq (φ n) k =
                  -(sSeq (φ n) k * ((‖uSeq (φ n) k‖ - d k / ‖uSeq (φ n) k‖ : ℝ) : ℂ)) :=
                eq_neg_of_add_eq_zero_right hΛ_eq
              rw [heq', norm_neg, norm_mul, hs_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hu_pos : 0 < ‖uSeq (φ n) k‖ := norm_pos_iff.2 hne_n
            have hge : (-d k) / ‖uSeq (φ n) k‖ ≤ ‖ΛSeq (φ n) k‖ := by
              rw [hneg_eq, abs_of_pos (by
                have hdiv_neg : d k / ‖uSeq (φ n) k‖ < 0 := div_neg_of_neg_of_pos hdk_neg hu_pos
                linarith)]
              linarith [show -(d k / ‖uSeq (φ n) k‖) = (-d k) / ‖uSeq (φ n) k‖ by ring]
            have hgt : ‖ΛStar k‖ + 1 < (-d k) / ‖uSeq (φ n) k‖ := by
              rw [lt_div_iff₀ hu_pos]
              have hmul := (lt_div_iff₀ (show 0 < ‖ΛStar k‖ + 1 by positivity)).1 hu_n
              linarith
            linarith
          have hsum_ev : ∀ᶠ n in atTop, ΛSeq (φ n) k = 0 := by
            filter_upwards [hev0] with n hn
            have heq := hs_eq (φ n) k
            simpa [hdk, hn] using heq
          have hΛ0 : ΛStar k = 0 :=
            tendsto_nhds_unique ((hΛ_k k).comp hφ.tendsto_atTop)
              (tendsto_const_nhds.congr' (hsum_ev.mono fun _ h ↦ h.symm))
          simp [hdk, hu0, hΛ0]
        · exact ipm_coord_kkt_of_ne_zero hdk hu0 ((hu_k k).comp hφ.tendsto_atTop) hs_lim
            ((hΛ_k k).comp hφ.tendsto_atTop) (fun n ↦ hs_eq (φ n) k)
    choose sStar hsStar_mem hsStar_eq using hex
    exact ⟨hne0, WithLp.toLp 2 sStar, hsStar_mem, hsStar_eq⟩

end USubproblem

end Papers.arxiv_2301_02386
