module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Francis
   Bach, Thomas B. Schön, "Regularization properties of adversarially-trained linear
   regression", arXiv:2310.10807 (v1), https://arxiv.org/abs/2310.10807. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2310_10807.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Papers.arxiv_2310_10807.GeneralLoss
import Papers.arxiv_2310_10807.Interpolators
import Papers.arxiv_2310_10807.Regularization
import Papers.arxiv_2310_10807.SparseRecovery

/-!
# Statement Discrepancies, Counterexamples, and Appendix C.3 Dimensionality Reduction

Formal counterexamples documenting every discrepancy between the literal statements in
`arXiv:2310.10807v1` and their sharp repairs formalized across `Interpolators.lean`,
`Regularization.lean`, and `SparseRecovery.lean`, together with the repaired Appendix C.3
dimensionality-reduction identities and adversarial negative-square rewriting theorems, all proved
under standard Lean axioms.

## Source correspondence

- `thm:dual-minnormsol` (`main.tex:222-230`): `dual_minnormsol_nonunique_counterexample`,
  `dual_minnormsol_y_zero_edge_case`.
- `thm:dual-minnormsol-linmap` (`main.tex:743-753`): `linMap_fullRowRank_not_S_fullRowRank`,
  `dual_minnormsol_linmap_projector_counterexample`.
- `thm:proxy-paramshriking3` (`main.tex:320-324`):
  `proxy_paramshriking3_boundary_counterexample`.
- `thm:robust_sqrtlasso` (`main.tex:409-419`): `robust_sqrtlasso_unscaled_counterexample`.
- Appendix C.3 (`main.tex:1254-1271`): `l2Coord_sub_proj_sq`, `l2Coord_add_proj_sq`,
  `l2Coord_sub_dot_smul_sq`, `l2Coord_add_dot_smul_sq`, `rewriting_neg_sq_adv_error`,
  `isGreatest_neg_sq_adv_error_coord`, `rewriting_neg_sq_adv_error_coord`,
  `rewriting_neg_sq_adv_error_l2`, `not_convexOn_neg_sq`,
  `pca_plus_sign_and_formula_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10807

open Matrix MeasureTheory Set

/-! ### Section 1: Non-uniqueness and `y = 0` edge cases in `thm:dual-minnormsol` -/

section MinNormDualThresholdErrata

/-- Concrete `Fin 2 × Fin 3` counterexample showing that even under full row rank and `y ≠ 0`,
dual maximizers `αhat` need not be unique, giving strictly different candidate thresholds
`(n * ‖αhat‖_∞)⁻¹`; the true interpolation threshold is attained only by an `ℓ^∞`-minimal dual
solution (`thm:dual-minnormsol`). -/
theorem dual_minnormsol_nonunique_counterexample :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let ν := Seminorm.lInfCoord (Fin 3)
    let hν := Seminorm.isDefinite_lInfCoord (Fin 3)
    let βhat : Fin 3 → ℝ := ![0, 0, 1]
    let α₁ : Fin 2 → ℝ := ![1, 0]
    let αmin : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    X.rank = Fintype.card (Fin 2) ∧ y ≠ 0 ∧
      IsMinNormInterpolator X y ν hν βhat ∧
      IsMinNormDualSol X y ν α₁ ∧ IsMinNormDualSol X y ν αmin ∧
      (∀ α : Fin 2 → ℝ, IsMinNormDualSol X y ν α →
        Seminorm.lInfCoord (Fin 2) αmin ≤ Seminorm.lInfCoord (Fin 2) α) ∧
      ((Fintype.card (Fin 2) : ℝ) * Seminorm.lInfCoord (Fin 2) α₁)⁻¹ = 1 / 2 ∧
      ((Fintype.card (Fin 2) : ℝ) * Seminorm.lInfCoord (Fin 2) αmin)⁻¹ = 1 ∧
      IsMinOn (advRisk X y 1 ν) Set.univ βhat ∧
      ¬ IsMinOn (advRisk X y (3 / 2) ν) Set.univ βhat := by
  intro X y ν hν βhat α₁ αmin
  have hfull : X.rank = Fintype.card (Fin 2) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mp fun v ↦ ⟨![v 0, v 1, 0], by
      ext i; fin_cases i <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hy_ne : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this
  have hβ : IsMinNormInterpolator X y ν hν βhat := (isMinNormInterpolator_iff).mpr
    ⟨by ext i; fin_cases i <;> simp [X, βhat, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      fun w hw ↦ by
        rw [Seminorm.coordDual_lInfCoord, Seminorm.l1Coord_apply, Seminorm.l1Coord_apply,
          Fin.sum_univ_three, Fin.sum_univ_three]
        have hw0 : w 0 + w 2 = 1 := by
          simpa [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hw 0
        have hbh : |βhat 0| + |βhat 1| + |βhat 2| = 1 := by simp [βhat]
        linarith [le_abs_self (w 0), le_abs_self (w 2), abs_nonneg (w 1)]⟩
  have hdual_ub : ∀ γ : Fin 2 → ℝ, ν (Xᵀ *ᵥ γ) ≤ 1 → γ ⬝ᵥ y ≤ 1 := fun γ hγ ↦ by
    have h2 : |(Xᵀ *ᵥ γ) 2| ≤ 1 := (Seminorm.abs_apply_le_lInfCoord (Xᵀ *ᵥ γ) 2).trans hγ
    have hdot : γ ⬝ᵥ y = (Xᵀ *ᵥ γ) 2 := by
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hdot]; exact (le_abs_self _).trans h2
  have hα₁ : IsMinNormDualSol X y ν α₁ := (isMinNormDualSol_iff).mpr
    ⟨by
      dsimp only [ν]; rw [Seminorm.lInfCoord_eq_sup']
      have hXα : Xᵀ *ᵥ α₁ = ![1, 0, 1] := by
        ext i; fin_cases i <;> simp [X, α₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hXα]; simp [Fin.univ_succ],
      fun γ hγ ↦ (hdual_ub γ hγ).trans_eq (by
        simp [α₁, y, dotProduct, Fin.sum_univ_two])⟩
  have hαmin : IsMinNormDualSol X y ν αmin := (isMinNormDualSol_iff).mpr
    ⟨by
      dsimp only [ν]; rw [Seminorm.lInfCoord_eq_sup']
      have hXα : Xᵀ *ᵥ αmin = ![1 / 2, 1 / 2, 1] := by
        ext i; fin_cases i <;>
          simp [X, αmin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      rw [hXα]; simp [Fin.univ_succ]; norm_num,
      fun γ hγ ↦ (hdual_ub γ hγ).trans_eq (by
        simp [αmin, y, dotProduct, Fin.sum_univ_two]; norm_num)⟩
  have hlInf_α₁ : Seminorm.lInfCoord (Fin 2) α₁ = 1 := by
    rw [Seminorm.lInfCoord_eq_sup']; simp [α₁, Fin.univ_succ]
  have hlInf_αmin : Seminorm.lInfCoord (Fin 2) αmin = 1 / 2 := by
    rw [Seminorm.lInfCoord_eq_sup']; simp [αmin, Fin.univ_succ]
  have hmin : ∀ α : Fin 2 → ℝ, IsMinNormDualSol X y ν α →
      Seminorm.lInfCoord (Fin 2) αmin ≤ Seminorm.lInfCoord (Fin 2) α := fun α hα ↦ by
    have hopt : 1 ≤ α 0 + α 1 := by
      have hle := ((isMinNormDualSol_iff).mp hα).2 αmin ((isMinNormDualSol_iff).mp hαmin).1
      simp [αmin, y, dotProduct, Fin.sum_univ_two] at hle; linarith
    rw [hlInf_αmin]
    linarith [le_abs_self (α 0), le_abs_self (α 1),
      Seminorm.abs_apply_le_lInfCoord α 0, Seminorm.abs_apply_le_lInfCoord α 1]
  have hδ₁ : ((Fintype.card (Fin 2) : ℝ) * Seminorm.lInfCoord (Fin 2) α₁)⁻¹ = 1 / 2 := by
    rw [Fintype.card_fin, hlInf_α₁]; norm_num
  have hδmin : ((Fintype.card (Fin 2) : ℝ) * Seminorm.lInfCoord (Fin 2) αmin)⁻¹ = 1 := by
    rw [Fintype.card_fin, hlInf_αmin]; norm_num
  have hiff {δ : ℝ} (hδ : 0 < δ) :=
    isMinOn_advRisk_minNormInterpolator_iff hy_ne hν hβ hαmin hmin hδ
  refine ⟨hfull, hy_ne, hβ, hα₁, hαmin, hmin, hδ₁, hδmin,
    (hiff zero_lt_one).mpr (by rw [hδmin]),
    fun h ↦ by rw [hiff (by norm_num), hδmin] at h; norm_num at h⟩

/-- Concrete `y = 0` edge-case counterexample showing `0` solves both the primal and dual
problems with `lInfCoord (Fin 1) 0 = 0`, while `0` minimizes `advRisk X 0 δ ν` for all `δ ≥ 0`,
refuting the open-closed interval restriction `δ ∈ (0, (n * ‖αhat‖_∞)⁻¹]` when `y = 0` or `δ = 0`
(`thm:dual-minnormsol`). -/
theorem dual_minnormsol_y_zero_edge_case :
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let y : Fin 1 → ℝ := 0
    let ν := Seminorm.lInfCoord (Fin 2)
    let hν := Seminorm.isDefinite_lInfCoord (Fin 2)
    X.rank = Fintype.card (Fin 1) ∧ IsMinNormInterpolator X y ν hν 0 ∧
      IsMinNormDualSol X y ν 0 ∧ Seminorm.lInfCoord (Fin 1) 0 = 0 ∧
      ∀ δ : ℝ, 0 ≤ δ → IsMinOn (advRisk X y δ ν) Set.univ 0 := by
  intro X y ν hν
  have hfull : X.rank = Fintype.card (Fin 1) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mp fun v ↦ ⟨![v 0, 0], by
      ext i; fin_cases i; simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hβ : IsMinNormInterpolator X y ν hν 0 := (isMinNormInterpolator_iff).mpr
    ⟨by simp [y], fun w _ ↦ by simp [map_zero]⟩
  have hα : IsMinNormDualSol X y ν 0 := (isMinNormDualSol_iff).mpr
    ⟨by simp, fun γ _ ↦ by simp [y]⟩
  exact ⟨hfull, hβ, hα, map_zero _, fun δ hδ ↦ isMinOn_advRisk_of_y_zero X hδ ν hν⟩

end MinNormDualThresholdErrata

/-! ### Section 2: Projector and rank discrepancies in `thm:dual-minnormsol-linmap` -/

section LinearMapThresholdErrata

/-- Full row rank of `X * Sᵀ` does not imply `S` has full row rank (nor invertibility of
`S * Sᵀ`) (`thm:dual-minnormsol-linmap`). -/
theorem linMap_fullRowRank_not_S_fullRowRank :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    (X * Sᵀ).rank = Fintype.card (Fin 1) ∧ (S * Sᵀ).det = 0 := by
  intro S X
  refine ⟨Matrix.mulVec_surjective_iff_rank_eq_card.mp fun v ↦ ⟨![v 0, 0], by
      ext i; fin_cases i
      simp [X, S, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]⟩, ?_⟩
  have hSS : S * Sᵀ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hSS, Matrix.det_fin_two_of]; ring

/-- Concrete counterexample showing that even when `(S * Sᵀ).det ≠ 0` and `(X * Sᵀ)` has full row
rank, replacing the true dual constraint of `IsMinNormLinMapDualSol` by the Euclidean orthogonal
projector `P = Sᵀ * (S * Sᵀ)⁻¹ * S` yields the wrong dual solution `α_proj` and an invalid
threshold `4 / 5 > 2 / 3` for `ν = lInfCoord` (`thm:dual-minnormsol-linmap`). -/
theorem dual_minnormsol_linmap_projector_counterexample :
    let S : Matrix (Fin 1) (Fin 2) ℝ := !![2, 1]
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let y : Fin 1 → ℝ := ![1]
    let ν := Seminorm.lInfCoord (Fin 2)
    let hν := Seminorm.isDefinite_lInfCoord (Fin 2)
    let P : Matrix (Fin 2) (Fin 2) ℝ := Sᵀ * (S * Sᵀ)⁻¹ * S
    let βhat : Fin 1 → ℝ := ![1 / 2]
    let α_proj : Fin 1 → ℝ := ![5 / 4]
    let αmin : Fin 1 → ℝ := ![3 / 2]
    ((X * Sᵀ).rank = Fintype.card (Fin 1) ∧ (S * Sᵀ).det ≠ 0 ∧ y ≠ 0) ∧
      IsMinNormLinMapInterpolator S X y ν hν βhat ∧
      (IsMinNormDualSol (X * P) y ν α_proj ∧
        (∀ α : Fin 1 → ℝ, IsMinNormDualSol (X * P) y ν α →
          Seminorm.lInfCoord (Fin 1) α_proj ≤ Seminorm.lInfCoord (Fin 1) α) ∧
        ((Fintype.card (Fin 1) : ℝ) * Seminorm.lInfCoord (Fin 1) α_proj)⁻¹ = 4 / 5) ∧
      (IsMinNormLinMapDualSol S X y ν hν αmin ∧
        (∀ α : Fin 1 → ℝ, IsMinNormLinMapDualSol S X y ν hν α →
          Seminorm.lInfCoord (Fin 1) αmin ≤ Seminorm.lInfCoord (Fin 1) α) ∧
        ((Fintype.card (Fin 1) : ℝ) * Seminorm.lInfCoord (Fin 1) αmin)⁻¹ = 2 / 3) ∧
      ¬ IsMinOn (advRiskLinMap S X y (3 / 4) ν) Set.univ βhat ∧
      advRiskLinMap S X y (3 / 4) ν 0 < advRiskLinMap S X y (3 / 4) ν βhat := by
  intro S X y ν hν P βhat α_proj αmin
  have hfull : (X * Sᵀ).rank = Fintype.card (Fin 1) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mp fun v ↦ ⟨![v 0 / 2], by
      ext i; fin_cases i
      simp [X, S, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]; ring⟩
  have hSS_eq : S * Sᵀ = !![5] := by
    ext i j; fin_cases i; fin_cases j; simp [S, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdet : (S * Sᵀ).det ≠ 0 := by rw [hSS_eq, Matrix.det_fin_one]; norm_num
  have hy_ne : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this
  have hSS_inv : (S * Sᵀ)⁻¹ = !![1 / 5] := Matrix.inv_eq_right_inv (by
    rw [hSS_eq]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hXP : X * P = !![4 / 5, 2 / 5] := by
    dsimp only [P]; rw [hSS_inv]
    ext i j; fin_cases i; fin_cases j <;>
      simp [X, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hβ : IsMinNormLinMapInterpolator S X y ν hν βhat := (isMinNormLinMapInterpolator_iff).mpr
    ⟨by ext i; fin_cases i; simp [X, S, βhat, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun w hw ↦ by
        have hw0 : w = βhat := by
          have h0 : 2 * w 0 = 1 := by
            simpa [X, S, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 0
          ext i; fin_cases i; dsimp [βhat]; linarith
        rw [hw0]⟩
  have hXP_dot : ∀ γ : Fin 1 → ℝ, ν ((X * P)ᵀ *ᵥ γ) ≤ 1 → γ 0 ≤ 5 / 4 := fun γ hγ ↦ by
    have h0 := (Seminorm.abs_apply_le_lInfCoord ((X * P)ᵀ *ᵥ γ) 0).trans hγ
    rw [show ((X * P)ᵀ *ᵥ γ) 0 = 4 / 5 * γ 0 by
      simp [hXP, Matrix.mulVec, dotProduct]] at h0
    linarith [(abs_le.mp h0).2]
  have hα_proj : IsMinNormDualSol (X * P) y ν α_proj := (isMinNormDualSol_iff).mpr
    ⟨by
      dsimp only [ν]; rw [Seminorm.lInfCoord_eq_sup', show (X * P)ᵀ *ᵥ α_proj = ![1, 1 / 2] by
        ext i; fin_cases i <;>
          simp [hXP, α_proj, Matrix.mulVec, dotProduct]; norm_num]
      simp [Fin.univ_succ]; norm_num,
      fun γ hγ ↦ by simpa [y, α_proj, dotProduct] using hXP_dot γ hγ⟩
  have hlInf_proj : Seminorm.lInfCoord (Fin 1) α_proj = 5 / 4 := by
    rw [Seminorm.lInfCoord_eq_sup']; simp [α_proj]; norm_num
  have hmin_proj : ∀ α : Fin 1 → ℝ, IsMinNormDualSol (X * P) y ν α →
      Seminorm.lInfCoord (Fin 1) α_proj ≤ Seminorm.lInfCoord (Fin 1) α := fun α hα ↦ by
    have hle := ((isMinNormDualSol_iff).mp hα).2 α_proj ((isMinNormDualSol_iff).mp hα_proj).1
    simp [y, α_proj, dotProduct] at hle
    rw [hlInf_proj]; exact hle.trans ((le_abs_self _).trans (Seminorm.abs_apply_le_lInfCoord α 0))
  have hδ_proj : ((Fintype.card (Fin 1) : ℝ) * Seminorm.lInfCoord (Fin 1) α_proj)⁻¹ = 4 / 5 := by
    rw [Fintype.card_fin, hlInf_proj]; norm_num
  have hpair_eq (γ β : Fin 1 → ℝ) : (Xᵀ *ᵥ γ) ⬝ᵥ (Sᵀ *ᵥ β) = 2 * γ 0 * β 0 := by
    simp [X, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hdual_S_eq (β : Fin 1 → ℝ) : Seminorm.coordDual ν hν (Sᵀ *ᵥ β) = 3 * |β 0| := by
    rw [Seminorm.coordDual_lInfCoord, Seminorm.l1Coord_apply, Fin.sum_univ_two,
      show (Sᵀ *ᵥ β) 0 = 2 * β 0 by simp [S, Matrix.mulVec, dotProduct],
      show (Sᵀ *ᵥ β) 1 = β 0 by simp [S, Matrix.mulVec, dotProduct],
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hαmin : IsMinNormLinMapDualSol S X y ν hν αmin := (isMinNormLinMapDualSol_iff).mpr
    ⟨fun β ↦ by
      rw [hpair_eq, hdual_S_eq, show 2 * αmin 0 * β 0 = 3 * β 0 by
          dsimp only [αmin]; norm_num,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)],
      fun γ hγ ↦ by
        have h1 := hγ ![1]
        rw [hpair_eq, hdual_S_eq] at h1
        simp only [Matrix.cons_val_zero, mul_one, abs_one] at h1
        have hle : γ 0 ≤ 3 / 2 := by linarith [(abs_le.mp h1).2]
        simpa [y, αmin, dotProduct] using hle⟩
  have hlInf_min : Seminorm.lInfCoord (Fin 1) αmin = 3 / 2 := by
    rw [Seminorm.lInfCoord_eq_sup']; simp [αmin]; norm_num
  have hmin_true : ∀ α : Fin 1 → ℝ, IsMinNormLinMapDualSol S X y ν hν α →
      Seminorm.lInfCoord (Fin 1) αmin ≤ Seminorm.lInfCoord (Fin 1) α := fun α hα ↦ by
    have hle := ((isMinNormLinMapDualSol_iff).mp hα).2 αmin
      ((isMinNormLinMapDualSol_iff).mp hαmin).1
    simp [y, αmin, dotProduct] at hle
    rw [hlInf_min]; exact hle.trans ((le_abs_self _).trans (Seminorm.abs_apply_le_lInfCoord α 0))
  have hδ_true : ((Fintype.card (Fin 1) : ℝ) * Seminorm.lInfCoord (Fin 1) αmin)⁻¹ = 2 / 3 := by
    rw [Fintype.card_fin, hlInf_min]; norm_num
  have hlt : advRiskLinMap S X y (3 / 4) ν 0 < advRiskLinMap S X y (3 / 4) ν βhat := by
    rw [advtraining_closeform_proj_linmap S X y (by norm_num) ν hν 0,
      advtraining_closeform_proj_linmap S X y (by norm_num) ν hν βhat, hdual_S_eq, hdual_S_eq]
    simp [X, S, y, βhat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨⟨hfull, hdet, hy_ne⟩, hβ, ⟨hα_proj, hmin_proj, hδ_proj⟩, ⟨hαmin, hmin_true, hδ_true⟩,
    fun hmin ↦ by rw [isMinOn_univ_iff] at hmin; linarith [hmin 0], hlt⟩

end LinearMapThresholdErrata

/-! ### Section 3: Boundary counterexample for `thm:proxy-paramshriking3` -/

section ProxyParamShrinkingErrata

/-- Concrete boundary counterexample showing that when
`coordDual ν hν βhat = min_i |y i| / ν (X i)` (equality instead of strict inequality `<`), a
minimizer `βhat` of `advRisk` need not minimize the normalized positive-output proxy
`proxyAdvRisk X y δ ν hν (fun _ ↦ 1)` (`thm:proxy-paramshriking3`). -/
theorem proxy_paramshriking3_boundary_counterexample :
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![1; 2; -3]
    let y : Fin 3 → ℝ := ![1, 99, 3]
    let ν := Seminorm.lInfCoord (Fin 1)
    let hν := Seminorm.isDefinite_lInfCoord (Fin 1)
    let δ : ℝ := 13 / 8
    let βhat : Fin 1 → ℝ := ![1]
    (∀ i : Fin 3, 0 < y i) ∧ (∀ i : Fin 3, ν (X i) ≠ 0) ∧
      Xᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 ∧
      (∀ i : Fin 3, Seminorm.coordDual ν hν βhat ≤ |y i| / ν (X i)) ∧
      IsMinOn (advRisk X y δ ν) Set.univ βhat ∧
      ¬ IsMinOn (proxyAdvRisk X y δ ν hν (fun _ ↦ 1)) Set.univ βhat := by
  intro X y ν hν δ βhat
  have hy_pos : ∀ i : Fin 3, 0 < y i := fun i ↦ by fin_cases i <;> simp [y]
  have hν_X : ∀ i : Fin 3, ν (X i) = ![1, 2, 3] i := fun i ↦ by
    dsimp only [ν]; rw [Seminorm.lInfCoord_eq_sup']; fin_cases i <;> simp [X]
  have hν_ne : ∀ i : Fin 3, ν (X i) ≠ 0 := fun i ↦ by
    rw [hν_X i]; fin_cases i <;> norm_num
  have hnorm : Xᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
    ext j; fin_cases j; simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hbd : ∀ i : Fin 3, Seminorm.coordDual ν hν βhat ≤ |y i| / ν (X i) := fun i ↦ by
    rw [Seminorm.coordDual_lInfCoord, Seminorm.l1Coord_apply, hν_X i]
    fin_cases i <;> simp [βhat, y]; norm_num
  have hmin_adv : IsMinOn (advRisk X y δ ν) Set.univ βhat := by
    rw [isMinOn_univ_iff]; intro β
    rw [advtraining_closeform X y (by norm_num) ν hν βhat,
      advtraining_closeform X y (by norm_num) ν hν β, Seminorm.coordDual_lInfCoord]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hbh : ∑ i : Fin 3, (|y i - X i ⬝ᵥ βhat| + δ * Seminorm.l1Coord (Fin 1) βhat) ^ 2 =
        626411 / 64 := by
      rw [Seminorm.l1Coord_apply, Fin.sum_univ_three]
      simp [X, y, βhat, δ, dotProduct]; norm_num
    rw [hbh, Fin.sum_univ_three, Seminorm.l1Coord_apply, Fin.sum_univ_one]
    let b : ℝ := β 0
    have hd0 : y 0 - X 0 ⬝ᵥ β = 1 - b := by simp [X, y, dotProduct, b]
    have hd1 : y 1 - X 1 ⬝ᵥ β = 99 - 2 * b := by simp [X, y, dotProduct, b]
    have hd2 : y 2 - X 2 ⬝ᵥ β = 3 + 3 * b := by simp [X, y, dotProduct, b]
    rw [hd0, hd1, hd2]; dsimp only [δ]
    let r0 := |1 - b| + 13 / 8 * |b|
    let r1 := |99 - 2 * b| + 13 / 8 * |b|
    let r2 := |3 + 3 * b| + 13 / 8 * |b|
    change 626411 / 64 ≤ r0 ^ 2 + r1 ^ 2 + r2 ^ 2
    rcases le_or_gt b 0 with hb0 | hb0
    · have hr1 : (99 : ℝ) ≤ r1 := by
        dsimp only [r1]; linarith [le_abs_self (99 - 2 * b), abs_nonneg b]
      have hr1_sq : (99 : ℝ) ^ 2 ≤ r1 ^ 2 := pow_le_pow_left₀ (by norm_num) hr1 2
      nlinarith [sq_nonneg r0, sq_nonneg r2]
    · rcases le_or_gt b 1 with hb1 | hb1
      · have h0 : r0 = 1 + 5 / 8 * b := by
          dsimp only [r0]; rw [abs_of_nonneg (by linarith), abs_of_pos hb0]; ring
        have h1 : 99 - 3 / 8 * b ≤ r1 := by
          dsimp only [r1]; rw [abs_of_pos hb0]; linarith [le_abs_self (99 - 2 * b)]
        have h2 : r2 = 3 + 37 / 8 * b := by
          dsimp only [r2]; rw [abs_of_nonneg (by linarith), abs_of_pos hb0]; ring
        have h1_sq : (99 - 3 / 8 * b) ^ 2 ≤ r1 ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        rw [h0, h2]; nlinarith [sq_nonneg (1 - b)]
      · rcases le_or_gt b 264 with hb264 | hb264
        · have h0 : r0 = 21 / 8 * b - 1 := by
            dsimp only [r0]; rw [abs_of_nonpos (by linarith), abs_of_pos hb0]; ring
          have h1 : 99 - 3 / 8 * b ≤ r1 := by
            dsimp only [r1]; rw [abs_of_pos hb0]; linarith [le_abs_self (99 - 2 * b)]
          have h2 : r2 = 3 + 37 / 8 * b := by
            dsimp only [r2]; rw [abs_of_pos (by linarith), abs_of_pos hb0]; ring
          have h1_sq : (99 - 3 / 8 * b) ^ 2 ≤ r1 ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
          rw [h0, h2]; nlinarith [sq_nonneg (b - 1)]
        · have hr0 : (692 : ℝ) ≤ r0 := by
            dsimp only [r0]; rw [abs_of_nonpos (by linarith), abs_of_pos hb0]; linarith
          have hr0_sq : (692 : ℝ) ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ (by norm_num) hr0 2
          nlinarith [sq_nonneg r1, sq_nonneg r2]
  have hnot_proxy : ¬ IsMinOn (proxyAdvRisk X y δ ν hν (fun _ ↦ 1)) Set.univ βhat := by
    intro hmin
    rw [isMinOn_univ_iff] at hmin
    have hle := hmin (![33 / 32] : Fin 1 → ℝ)
    rw [proxyAdvRisk_apply, proxyAdvRisk_apply, Seminorm.coordDual_lInfCoord,
      Seminorm.l1Coord_apply, Seminorm.l1Coord_apply] at hle
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three, Fin.sum_univ_one,
      dotProduct] at hle
    norm_num [X, y, βhat, δ] at hle
  exact ⟨hy_pos, hν_ne, hnorm, hbd, hmin_adv, hnot_proxy⟩

end ProxyParamShrinkingErrata

/-! ### Section 4: Missing `1 / √n` scaling in `thm:robust_sqrtlasso` -/

section RobustSqrtLassoErrata

/-- Concrete `Fin 2 × Fin 1` counterexample showing that column-wise robust regression with radius
`δ` is not equivalent to unscaled square-root Lasso with penalty `δ`, whereas rescaling the
penalty to `δ / √n` repairs the equivalence (`thm:robust_sqrtlasso`). -/
theorem robust_sqrtlasso_unscaled_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let δ : ℝ := 6 / 5
    IsMinOn (robustRisk X y (colDisturbanceSet (Fin 2) (Fin 1) δ)) Set.univ ![1] ∧
      ¬ IsMinOn (sqrtLassoRisk X y δ) Set.univ ![1] ∧
      IsMinOn (sqrtLassoRisk X y δ) Set.univ 0 ∧
      IsMinOn (sqrtLassoRisk X y (δ / Real.sqrt (Fintype.card (Fin 2)))) Set.univ ![1] := by
  intro X y δ
  have hmin_rob :
      IsMinOn (robustRisk X y (colDisturbanceSet (Fin 2) (Fin 1) δ)) Set.univ ![1] := by
    rw [isMinOn_univ_iff]; intro β
    rw [robustRisk_colDisturbanceSet_eq X y (by norm_num),
      robustRisk_colDisturbanceSet_eq X y (by norm_num)]
    have hval1 : Seminorm.l2Coord (Fin 2) (y - X *ᵥ ![1]) +
        δ * Seminorm.l1Coord (Fin 1) ![1] = 6 / 5 := by
      rw [Seminorm.l2Coord_apply, Seminorm.l1Coord_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [X, y, δ]
    have hsq2 : (6 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hl2 : 6 / 5 * |1 - β 0| ≤ Seminorm.l2Coord (Fin 2) (y - X *ᵥ β) := by
      rw [Seminorm.l2Coord_apply, Fin.sum_univ_two]
      have hres : ∀ i : Fin 2, (y - X *ᵥ β) i ^ 2 = (1 - β 0) ^ 2 := fun i ↦ by
        fin_cases i <;> simp [X, y, dotProduct]
      rw [hres 0, hres 1, show (1 - β 0) ^ 2 + (1 - β 0) ^ 2 = 2 * (1 - β 0) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
      exact mul_le_mul_of_nonneg_right hsq2 (abs_nonneg _)
    have hl1 : Seminorm.l1Coord (Fin 1) β = |β 0| := by
      rw [Seminorm.l1Coord_apply, Fin.sum_univ_one]
    rw [hval1, hl1]; dsimp only [δ]
    linarith [show (1 : ℝ) ≤ |1 - β 0| + |β 0| by
      simpa using (abs_add_le (1 - β 0) (β 0))]
  have hnot_unscaled : ¬ IsMinOn (sqrtLassoRisk X y δ) Set.univ ![1] := by
    intro hmin
    rw [isMinOn_univ_iff] at hmin
    have hle := hmin (0 : Fin 1 → ℝ)
    rw [sqrtLassoRisk_apply, sqrtLassoRisk_apply, Seminorm.l1Coord_apply,
      Seminorm.l1Coord_apply, Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one] at hle
    simp only [X, y, dotProduct, Matrix.cons_val_zero, Pi.zero_apply, mul_zero,
      abs_one, mul_one, abs_zero, add_zero, Nat.cast_ofNat] at hle
    norm_num [δ] at hle
  have hmin_zero : IsMinOn (sqrtLassoRisk X y δ) Set.univ 0 := by
    rw [isMinOn_univ_iff]; intro β
    have hl : sqrtLassoRisk X y δ 0 = 1 := by
      rw [sqrtLassoRisk_apply, Seminorm.l1Coord_apply, Fintype.card_fin, Fin.sum_univ_two,
        Fin.sum_univ_one]
      simp [X, y]; norm_num
    rw [hl, sqrtLassoRisk_apply, Seminorm.l1Coord_apply, Fintype.card_fin, Fin.sum_univ_two,
      Fin.sum_univ_one, Nat.cast_ofNat]
    have hr0 : |1 - β 0| ≤ Real.sqrt ((2 : ℝ)⁻¹ *
        (|y 0 - X 0 ⬝ᵥ β| ^ 2 + |y 1 - X 1 ⬝ᵥ β| ^ 2)) := by
      have hid : (2 : ℝ)⁻¹ * (|y 0 - X 0 ⬝ᵥ β| ^ 2 + |y 1 - X 1 ⬝ᵥ β| ^ 2) =
          (1 - β 0) ^ 2 := by
        simp [X, y, dotProduct, sq_abs]; ring
      rw [hid, Real.sqrt_sq_eq_abs]
    dsimp only [δ]
    linarith [abs_nonneg (β 0), show (1 : ℝ) ≤ |1 - β 0| + |β 0| by
      simpa using (abs_add_le (1 - β 0) (β 0))]
  exact ⟨hmin_rob, hnot_unscaled, hmin_zero,
    (isMinOn_robustRisk_colDisturbanceSet_iff X y (by norm_num) ![1]).mp hmin_rob⟩

end RobustSqrtLassoErrata

/-! ### Section 5: Appendix C.3 dimensionality reduction and PCA sign/concavity repairs -/

section AppendixC3DimensionalityReduction

private lemma l2Coord_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Seminorm.l2Coord ι v ^ 2 = v ⬝ᵥ v := by
  rw [Seminorm.l2Coord_sq]; exact Finset.sum_congr rfl fun i _ ↦ sq (v i)

/-- Orthogonal projection error identity (`-` sign): for `Pᵀ * P = 1`,
`l2Coord d (x - P *ᵥ (Pᵀ *ᵥ x)) ^ 2 = l2Coord d x ^ 2 - l2Coord r (Pᵀ *ᵥ x) ^ 2`. -/
theorem l2Coord_sub_proj_sq {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    {P : Matrix d r ℝ} (hP : Pᵀ * P = 1) (x : d → ℝ) :
    Seminorm.l2Coord d (x - P *ᵥ (Pᵀ *ᵥ x)) ^ 2 =
      Seminorm.l2Coord d x ^ 2 - Seminorm.l2Coord r (Pᵀ *ᵥ x) ^ 2 := by
  have hxq : x ⬝ᵥ (P *ᵥ (Pᵀ *ᵥ x)) = (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hqq : (P *ᵥ (Pᵀ *ᵥ x)) ⬝ᵥ (P *ᵥ (Pᵀ *ᵥ x)) = (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP,
      Matrix.one_mulVec]
  rw [l2Coord_sq_eq_dotProduct, l2Coord_sq_eq_dotProduct, l2Coord_sq_eq_dotProduct,
    sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (P *ᵥ (Pᵀ *ᵥ x)) x, hxq, hqq]; ring

/-- Plus-sign projection norm identity (`main.tex:1258`): for `Pᵀ * P = 1`,
`l2Coord d (x + P *ᵥ (Pᵀ *ᵥ x)) ^ 2 = l2Coord d x ^ 2 + 3 * l2Coord r (Pᵀ *ᵥ x) ^ 2`. -/
theorem l2Coord_add_proj_sq {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    {P : Matrix d r ℝ} (hP : Pᵀ * P = 1) (x : d → ℝ) :
    Seminorm.l2Coord d (x + P *ᵥ (Pᵀ *ᵥ x)) ^ 2 =
      Seminorm.l2Coord d x ^ 2 + 3 * Seminorm.l2Coord r (Pᵀ *ᵥ x) ^ 2 := by
  have hxq : x ⬝ᵥ (P *ᵥ (Pᵀ *ᵥ x)) = (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hqq : (P *ᵥ (Pᵀ *ᵥ x)) ⬝ᵥ (P *ᵥ (Pᵀ *ᵥ x)) = (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP,
      Matrix.one_mulVec]
  rw [l2Coord_sq_eq_dotProduct, l2Coord_sq_eq_dotProduct, l2Coord_sq_eq_dotProduct,
    add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (P *ᵥ (Pᵀ *ᵥ x)) x, hxq, hqq]; ring

/-- Rank-one orthogonal projection error identity (`-` sign): for unit `p`,
`l2Coord d (x - (p ⬝ᵥ x) • p) ^ 2 = l2Coord d x ^ 2 - (x ⬝ᵥ p) ^ 2`. -/
theorem l2Coord_sub_dot_smul_sq {d : Type*} [Fintype d] {p : d → ℝ}
    (hp : Seminorm.l2Coord d p = 1) (x : d → ℝ) :
    Seminorm.l2Coord d (x - (p ⬝ᵥ x) • p) ^ 2 = Seminorm.l2Coord d x ^ 2 - (x ⬝ᵥ p) ^ 2 := by
  have hpp : p ⬝ᵥ p = 1 := by
    rw [← l2Coord_sq_eq_dotProduct, hp, one_pow]
  rw [l2Coord_sq_eq_dotProduct, l2Coord_sq_eq_dotProduct,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hpp, mul_one, dotProduct_comm p x]; ring

/-- Rank-one plus-sign norm identity (`main.tex:1264`): for unit `p`,
`l2Coord d (x + (p ⬝ᵥ x) • p) ^ 2 = l2Coord d x ^ 2 + 3 * (x ⬝ᵥ p) ^ 2`. -/
theorem l2Coord_add_dot_smul_sq {d : Type*} [Fintype d] {p : d → ℝ}
    (hp : Seminorm.l2Coord d p = 1) (x : d → ℝ) :
    Seminorm.l2Coord d (x + (p ⬝ᵥ x) • p) ^ 2 = Seminorm.l2Coord d x ^ 2 + 3 * (x ⬝ᵥ p) ^ 2 := by
  have hpp : p ⬝ᵥ p = 1 := by
    rw [← l2Coord_sq_eq_dotProduct, hp, one_pow]
  rw [l2Coord_sq_eq_dotProduct, l2Coord_sq_eq_dotProduct,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hpp, mul_one, dotProduct_comm p x]; ring

/-- Repaired adversarial rewriting formula for the concave loss `z ↦ -(z ^ 2)` in an arbitrary
real normed space (`main.tex:1267`):
`sSup ((fun Δx ↦ -(β (x + Δx)) ^ 2) '' {Δx | ‖Δx‖ ≤ δ}) = -(max 0 (|β x| - δ * ‖β‖)) ^ 2`. -/
theorem rewriting_neg_sq_adv_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (β : StrongDual ℝ E) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : E ↦ -(β (x + Δx)) ^ 2) '' {Δx : E | ‖Δx‖ ≤ δ}) =
      -(max 0 (|β x| - δ * ‖β‖)) ^ 2 := by
  let S : Set ℝ := (fun Δx : E ↦ -(β (x + Δx)) ^ 2) '' {Δx : E | ‖Δx‖ ≤ δ}
  let M : ℝ := -(max 0 (|β x| - δ * ‖β‖)) ^ 2
  have hS_ne : S.Nonempty := ⟨-(β (x + 0)) ^ 2, 0, by simpa using hδ, rfl⟩
  have hS_ub : ∀ z ∈ S, z ≤ M := by
    rintro z ⟨Δx, hΔx, rfl⟩
    have hbd : |β Δx| ≤ δ * ‖β‖ := by
      rw [← Real.norm_eq_abs, mul_comm]
      exact (β.le_opNorm Δx).trans (mul_le_mul_of_nonneg_left hΔx (norm_nonneg β))
    have hlow : max 0 (|β x| - δ * ‖β‖) ≤ |β (x + Δx)| := max_le (abs_nonneg _) <| by
      rw [map_add]; linarith [abs_sub_abs_le_abs_add (β x) (β Δx)]
    have hsq : (max 0 (|β x| - δ * ‖β‖)) ^ 2 ≤ (β (x + Δx)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hlow 2
    linarith
  have hS_bdd : BddAbove S := ⟨M, hS_ub⟩
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hmem : M ∈ S := ⟨0, by simp, by simp [M]⟩
    exact le_csSup hS_bdd hmem
  by_cases hβ0 : ‖β‖ = 0
  · have hmem : M ∈ S := ⟨0, by simpa using hδ, by simp [M, hβ0]⟩
    exact le_csSup hS_bdd hmem
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  have hβ_pos : 0 < ‖β‖ := lt_of_le_of_ne (norm_nonneg β) (Ne.symm hβ0)
  let rseq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * ‖β‖
  have hr_pos : ∀ n : ℕ, 0 < rseq n ∧ rseq n < ‖β‖ := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr (by linarith)
      linarith
    exact ⟨mul_pos h1 hβ_pos, (mul_lt_iff_lt_one_left hβ_pos).mpr h2⟩
  have hr_le : ∀ n : ℕ, -(|β x| - min |β x| (δ * rseq n)) ^ 2 ≤ sSup S := fun n ↦ by
    obtain ⟨hr0, hrlt⟩ := hr_pos n
    obtain ⟨v, hv_lt, hrv⟩ := β.exists_lt_apply_of_lt_opNorm hrlt
    let v' : E := if 0 ≤ β v then v else -v
    have hv'_norm : ‖v'‖ < 1 := by dsimp [v']; split_ifs <;> simpa using hv_lt
    have hv'_val : rseq n < β v' := by
      dsimp [v']; split_ifs with hv
      · simpa [Real.norm_eq_abs, abs_of_nonneg hv] using hrv
      · simpa [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hv)] using hrv
    have hv'_pos : 0 < β v' := hr0.trans hv'_val
    let a : ℝ := min |β x| (δ * rseq n)
    have ha_nn : 0 ≤ a := le_min (abs_nonneg _) (mul_nonneg hδ hr0.le)
    have ha_le : a ≤ δ * rseq n := min_le_right _ _
    let c : ℝ := if 0 ≤ β x then -a else a
    let Δx : E := (c / β v') • v'
    have hc_abs : |c| = a := by
      dsimp only [c]; split_ifs <;> simp [abs_of_nonneg ha_nn]
    have hΔx_norm : ‖Δx‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, hc_abs, abs_of_pos hv'_pos]
      calc
        a / β v' * ‖v'‖ ≤ (δ * rseq n / β v') * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right ha_le hv'_pos.le) hv'_norm.le (norm_nonneg _)
            (div_nonneg (mul_nonneg hδ hr0.le) hv'_pos.le)
        _ = δ * (rseq n / β v') := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hv'_pos).mpr hv'_val.le) hδ
        _ = δ := mul_one δ
    have hβ_add : (β (x + Δx)) ^ 2 = (|β x| - a) ^ 2 := by
      have hc_val : β Δx = c := by
        simp only [Δx, map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hv'_pos.ne'
      rw [map_add, hc_val]; dsimp only [c]
      split_ifs with hx
      · rw [abs_of_nonneg hx, ← sub_eq_add_neg]
      · rw [abs_of_neg (lt_of_not_ge hx)]; ring
    have hmem : -(|β x| - a) ^ 2 ∈ S := ⟨Δx, hΔx_norm, by dsimp only; rw [hβ_add]⟩
    exact le_csSup hS_bdd hmem
  have hr_tend : Filter.Tendsto rseq Filter.atTop (nhds ‖β‖) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [rseq] using h0.mul tendsto_const_nhds
  have hlim_tend : Filter.Tendsto (fun n : ℕ ↦ -(|β x| - min |β x| (δ * rseq n)) ^ 2)
      Filter.atTop (nhds (-(|β x| - min |β x| (δ * ‖β‖)) ^ 2)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.min (tendsto_const_nhds.mul hr_tend))).pow
      2).neg
  have hlim_eq : -(|β x| - min |β x| (δ * ‖β‖)) ^ 2 = M := by
    dsimp only [M]; congr 2
    rcases le_total |β x| (δ * ‖β‖) with hle | hge
    · rw [min_eq_left hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
    · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
  exact (hlim_eq.symm.le).trans (le_of_tendsto hlim_tend (Filter.Eventually.of_forall hr_le))

/-- Coordinate-space attainment for the repaired negative-square adversarial rewriting identity
(`main.tex:1267`). -/
theorem isGreatest_neg_sq_adv_error_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest ((fun Δx : p → ℝ ↦ -((x + Δx) ⬝ᵥ β) ^ 2) '' {Δx : p → ℝ | ν Δx ≤ δ})
      (-(max 0 (|x ⬝ᵥ β| - δ * Seminorm.coordDual ν hν β)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu_norm, hu_eq⟩ := Seminorm.exists_dotProduct_eq_coordDual hν β
    let r : ℝ := Seminorm.coordDual ν hν β
    let a : ℝ := min |x ⬝ᵥ β| (δ * r)
    let t : ℝ := if 0 ≤ x ⬝ᵥ β then -(a / r) else a / r
    have hr_nn : 0 ≤ r := apply_nonneg _ _
    have ha_nn : 0 ≤ a := le_min (abs_nonneg _) (mul_nonneg hδ hr_nn)
    have ha_le : a ≤ δ * r := min_le_right _ _
    have ht_abs : |t| = a / r := by
      dsimp only [t]; split_ifs <;> simp [abs_of_nonneg (div_nonneg ha_nn hr_nn)]
    have ht_le : |t| ≤ δ := by
      rw [ht_abs]
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · simp [← hr0, hδ]
      · exact (div_le_iff₀ hr_pos).mpr ha_le
    refine ⟨t • u, ?_, ?_⟩
    · change ν (t • u) ≤ δ
      rw [map_smul_eq_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hu_norm (abs_nonneg t)).trans (by simpa using ht_le)
    · dsimp only
      have hdot_tu : (t • u) ⬝ᵥ β = if 0 ≤ x ⬝ᵥ β then -a else a := by
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm u β, hu_eq]
        rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
        · have ha0 : a = 0 := le_antisymm (ha_le.trans (by simp [← hr0])) ha_nn
          simp [← hr0, ha0, t]
        · dsimp only [t]; split_ifs <;>
            [rw [neg_mul, div_mul_cancel₀ _ hr_pos.ne']; rw [div_mul_cancel₀ _ hr_pos.ne']]
      have hsq_eq : ((x + t • u) ⬝ᵥ β) ^ 2 = (|x ⬝ᵥ β| - a) ^ 2 := by
        rw [add_dotProduct, hdot_tu]; split_ifs with hx
        · rw [abs_of_nonneg hx, ← sub_eq_add_neg]
        · rw [abs_of_neg (lt_of_not_ge hx)]; ring
      have hmax_eq : |x ⬝ᵥ β| - a = max 0 (|x ⬝ᵥ β| - δ * r) := by
        dsimp only [a]; rcases le_total |x ⬝ᵥ β| (δ * r) with hle | hge
        · rw [min_eq_left hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
        · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
      rw [hsq_eq, hmax_eq]
  · rintro z ⟨Δx, hΔx, rfl⟩
    have hbd : |Δx ⬝ᵥ β| ≤ δ * Seminorm.coordDual ν hν β :=
      (Seminorm.abs_dotProduct_le_mul_coordDual ν hν Δx β).trans
        (mul_le_mul_of_nonneg_right hΔx (apply_nonneg _ _))
    have hlow : max 0 (|x ⬝ᵥ β| - δ * Seminorm.coordDual ν hν β) ≤ |(x + Δx) ⬝ᵥ β| :=
      max_le (abs_nonneg _) <| by
        rw [add_dotProduct]; linarith [abs_sub_abs_le_abs_add (x ⬝ᵥ β) (Δx ⬝ᵥ β)]
    have hsq : (max 0 (|x ⬝ᵥ β| - δ * Seminorm.coordDual ν hν β)) ^ 2 ≤ ((x + Δx) ⬝ᵥ β) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hlow 2
    linarith

/-- Coordinate-space supremum identity for the repaired negative-square adversarial rewriting
formula (`main.tex:1267`). -/
theorem rewriting_neg_sq_adv_error_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : p → ℝ ↦ -((x + Δx) ⬝ᵥ β) ^ 2) '' {Δx : p → ℝ | ν Δx ≤ δ}) =
      -(max 0 (|x ⬝ᵥ β| - δ * Seminorm.coordDual ν hν β)) ^ 2 :=
  (isGreatest_neg_sq_adv_error_coord ν hν x β hδ).csSup_eq

/-- Euclidean `ℓ²` unit-vector specialization of `rewriting_neg_sq_adv_error_coord`
(`main.tex:1270`). -/
theorem rewriting_neg_sq_adv_error_l2 {p : Type*} [Fintype p] {β : p → ℝ}
    (hβ : Seminorm.l2Coord p β = 1) (x : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : p → ℝ ↦ -((x + Δx) ⬝ᵥ β) ^ 2) '' {Δx : p → ℝ | Seminorm.l2Coord p Δx ≤ δ}) =
      -(max 0 (|x ⬝ᵥ β| - δ)) ^ 2 := by
  have h := rewriting_neg_sq_adv_error_coord (Seminorm.l2Coord p)
    (Seminorm.isDefinite_l2Coord p) x β hδ
  rwa [Seminorm.coordDual_l2Coord, hβ, mul_one] at h

/-- The PCA scalar loss `z ↦ -(z ^ 2)` is concave and not convex on `ℝ`, so the convexity
hypothesis of `thm:rewriting-adv-error` fails for Appendix C.3 (`main.tex:1266-1270`). -/
theorem not_convexOn_neg_sq : ¬ ConvexOn ℝ Set.univ (fun z : ℝ ↦ -(z ^ 2)) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  norm_num at h

/-- Concrete `Fin 2 → ℝ` counterexample refuting the three discrepancies in Appendix C.3
(`main.tex:1258-1270`): the `+`-sign PCA objective strictly reverses the variance ordering between
`x₁ = ![1, 0]` and `x₂ = ![0, 1]`; the literal `‖(I + p pᵀ)(x + Δx)‖₂²` supremum at `δ = 1 / 2`
is positive (`9 ≠ -(1 / 4)`); and the untruncated `-(|x ⬝ᵥ p| - δ) ^ 2` formula fails at `δ = 2`
(`0 ≠ -1`). -/
theorem pca_plus_sign_and_formula_counterexample :
    let p : Fin 2 → ℝ := ![1, 0]
    let x₁ : Fin 2 → ℝ := ![1, 0]
    let x₂ : Fin 2 → ℝ := ![0, 1]
    Seminorm.l2Coord (Fin 2) p = 1 ∧
      -(x₁ ⬝ᵥ p) ^ 2 < -(x₂ ⬝ᵥ p) ^ 2 ∧
      Seminorm.l2Coord (Fin 2) (x₂ + (p ⬝ᵥ x₂) • p) ^ 2 <
        Seminorm.l2Coord (Fin 2) (x₁ + (p ⬝ᵥ x₁) • p) ^ 2 ∧
      sSup ((fun Δx : Fin 2 → ℝ ↦
          Seminorm.l2Coord (Fin 2) ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + Δx)) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 1 / 2}) ≠
        -(|x₁ ⬝ᵥ p| - 1 / 2) ^ 2 ∧
      sSup ((fun Δx : Fin 2 → ℝ ↦ -((x₁ + Δx) ⬝ᵥ p) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 2}) ≠
        -(|x₁ ⬝ᵥ p| - 2) ^ 2 := by
  intro p x₁ x₂
  have hp : Seminorm.l2Coord (Fin 2) p = 1 := by
    rw [Seminorm.l2Coord_apply, Fin.sum_univ_two]; norm_num [p]
  have hneg_lt : -(x₁ ⬝ᵥ p) ^ 2 < -(x₂ ⬝ᵥ p) ^ 2 := by
    simp [x₁, x₂, p, dotProduct, Fin.sum_univ_two]
  have hplus_lt : Seminorm.l2Coord (Fin 2) (x₂ + (p ⬝ᵥ x₂) • p) ^ 2 <
      Seminorm.l2Coord (Fin 2) (x₁ + (p ⬝ᵥ x₁) • p) ^ 2 := by
    rw [l2Coord_add_dot_smul_sq hp x₂, l2Coord_add_dot_smul_sq hp x₁,
      Seminorm.l2Coord_sq, Seminorm.l2Coord_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x₁, x₂, p, dotProduct, Fin.sum_univ_two]
  have hlit_ne :
      sSup ((fun Δx : Fin 2 → ℝ ↦
          Seminorm.l2Coord (Fin 2) ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + Δx)) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 1 / 2}) ≠
        -(|x₁ ⬝ᵥ p| - 1 / 2) ^ 2 := by
    have hbdd : BddAbove ((fun Δx : Fin 2 → ℝ ↦
        Seminorm.l2Coord (Fin 2) ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + Δx)) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 1 / 2}) := by
      refine ⟨9, ?_⟩
      rintro z ⟨Δx, hΔx, rfl⟩
      have hΔsq : Δx 0 ^ 2 + Δx 1 ^ 2 ≤ 1 / 4 := by
        have h := pow_le_pow_left₀ (apply_nonneg _ _) (Set.mem_ofPred.mp hΔx) 2
        rw [Seminorm.l2Coord_sq, Fin.sum_univ_two] at h; norm_num at h; exact h
      have hvec : ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + Δx)) = ![2 + 2 * Δx 0, Δx 1] := by
        ext i; fin_cases i <;>
          simp [p, x₁, Matrix.mulVec, Matrix.vecMulVec, dotProduct, Fin.sum_univ_two]; ring
      dsimp only
      rw [hvec, Seminorm.l2Coord_sq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (Δx 0 - 1 / 2)]
    have h0_mem : Seminorm.l2Coord (Fin 2) ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + 0)) ^ 2 ∈
        (fun Δx : Fin 2 → ℝ ↦
          Seminorm.l2Coord (Fin 2) ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + Δx)) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 1 / 2} :=
      ⟨0, by simp, rfl⟩
    have hge : 0 ≤ sSup ((fun Δx : Fin 2 → ℝ ↦
        Seminorm.l2Coord (Fin 2) ((1 + Matrix.vecMulVec p p) *ᵥ (x₁ + Δx)) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 1 / 2}) :=
      (sq_nonneg _).trans (le_csSup hbdd h0_mem)
    have hrhs : -(|x₁ ⬝ᵥ p| - 1 / 2) ^ 2 = -(1 / 4 : ℝ) := by
      simp [x₁, p, dotProduct, Fin.sum_univ_two]; norm_num
    linarith
  have htrunc_ne :
      sSup ((fun Δx : Fin 2 → ℝ ↦ -((x₁ + Δx) ⬝ᵥ p) ^ 2) ''
        {Δx : Fin 2 → ℝ | Seminorm.l2Coord (Fin 2) Δx ≤ 2}) ≠
        -(|x₁ ⬝ᵥ p| - 2) ^ 2 := by
    rw [rewriting_neg_sq_adv_error_l2 hp x₁ (by norm_num)]
    simp [x₁, p, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hp, hneg_lt, hplus_lt, hlit_ne, htrunc_ne⟩

end AppendixC3DimensionalityReduction

end Papers.arxiv_2310_10807

end
