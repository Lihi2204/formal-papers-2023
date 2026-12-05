module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.JacobianBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hypergradient Smoothness and Bilevel Descent for `arXiv:2306.14235`

Formalizes the exact hypergradient identity, Lipschitz continuity of the equilibrium Jacobian
`R_*(y)` (Lemma 6, including the `B(h*(y))` Lipschitz contribution in `U_*(y)`), Lipschitz
continuity of the bilevel gradient `∇F(y)` (Lemma 7), and the resulting quadratic descent upper
bound for `F` on `P.C` under standard Lean axioms:

- `hasGradientAt_FObj` and `gradient_FObj_eq_hyperGrad`: exact chain-rule gradient identity
  `∇F(y) = ∇_y f(h*(y), y) + R_*(y)ᵀ ∇_h f(h*(y), y)` on `P.Uy`.
- `ProblemData.LRStarConst` and **Lemma 6 (`lemma:Lipschtz_matrixR^*`)**:
  `spectralNorm_UStar_sub_le`, `spectralNorm_MStar_sub_le`, and `spectralNorm_RStar_sub_le`.
- `ProblemData.LFObjConst`, **Lemma 7 (`lemma:Lipschtz_BilevelGrad`)**
  (`gradient_FObj_lipschitzOn_C`), and the quadratic smoothness descent inequality
  `FObj_sub_le_inner_add_half_LFObjConst`.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix

section BilevelGradientIdentity

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma inner_toEuclideanLin_eq_transpose {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (R : Matrix κ₁ κ₂ ℝ)
    (w : EuclideanSpace ℝ κ₁) (v : EuclideanSpace ℝ κ₂) :
    ⟪w, R.toEuclideanLin v⟫_ℝ = ⟪Rᵀ.toEuclideanLin w, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change (R *ᵥ v.ofLp) ⬝ᵥ w.ofLp = v.ofLp ⬝ᵥ (Rᵀ *ᵥ w.ofLp)
  rw [Matrix.mulVec_transpose, dotProduct_comm _ w.ofLp,
    Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Exact Fréchet/gradient chain rule for the bilevel objective `FObj P` on `P.Uy`. -/
theorem hasGradientAt_FObj (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    HasGradientAt (FObj P) (hyperGrad P y (hStar P y) (RStar P y)) y := by
  have hh_uh : hStar P y ∈ P.Uh := P.hUh_cov (hStar_mem_simplexProd P y)
  have hf_at : DifferentiableAt ℝ P.f (joinZY (hStar P y) y) :=
    P.hf_diff.differentiableAt (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain hh_uh hy))
  have hf_grad :
      HasFDerivAt P.f (InnerProductSpace.toDual ℝ (JointSpace ι β α)
        (gradient P.f (joinZY (hStar P y) y))) (joinZY (hStar P y) y) :=
    hasGradientAt_iff_hasFDerivAt.mp hf_at.hasGradientAt
  have hjoin : HasFDerivAt (fun y' : UpperSpace α ↦ joinZY (hStar P y') y')
      ((joinZYLeftCLM (ι := ι) (β := β) (α := α)).comp
          (RStar P y).toEuclideanLin.toContinuousLinearMap +
        joinZYRightCLM (ι := ι) (β := β) (α := α)) y := by
    have hL : HasFDerivAt (fun y' : UpperSpace α ↦ joinZYLeftCLM (hStar P y'))
        ((joinZYLeftCLM (ι := ι) (β := β) (α := α)).comp
          (RStar P y).toEuclideanLin.toContinuousLinearMap) y :=
      (joinZYLeftCLM (ι := ι) (β := β) (α := α)).hasFDerivAt.comp y (hasFDerivAt_hStar P hy)
    have hR : HasFDerivAt (fun y' : UpperSpace α ↦ joinZYRightCLM (ι := ι) (β := β) y')
        (joinZYRightCLM (ι := ι) (β := β) (α := α)) y :=
      (joinZYRightCLM (ι := ι) (β := β) (α := α)).hasFDerivAt
    refine (hL.add hR).congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ ?_)
    change joinZY (hStar P y') y' = joinZYLeftCLM (hStar P y') + joinZYRightCLM y'
    exact joinZY_eq_add_clm (hStar P y') y'
  have hcomp := hf_grad.comp (f := fun y' : UpperSpace α ↦ joinZY (hStar P y') y') y hjoin
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y' ↦ FObj_def P y')
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', InnerProductSpace.toDual_apply_apply]
  rw [← joinZY_eq_add_clm, gradient_joinZY_eq, inner_joinZY,
    inner_toEuclideanLin_eq_transpose, hyperGrad_def, inner_add_left, add_comm]

/-- Exact hypergradient identity `∇F(y) = ∇_y f(h*(y), y) + R_*(y)ᵀ ∇_h f(h*(y), y)` on
`P.Uy` (Equation (2)). -/
theorem gradient_FObj_eq_hyperGrad (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    gradient (FObj P) y = hyperGrad P y (hStar P y) (RStar P y) :=
  (hasGradientAt_FObj P hy).gradient

end BilevelGradientIdentity

section EquilibriumJacobianLipschitz

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Sharp Lipschitz constant `L_{R_*}` for `R_*(y)` on `P.C` (Lemma 6), including the
`3 Λ_g^{yh} C₀` contribution from `B(h*(y))` inside `U_*(y)`. -/
noncomputable def ProblemData.LRStarConst (P : ProblemData ι β α) : ℝ :=
  (P.barAlpha * (P.τgy + P.τgh * P.C0Const + 3 * P.Λgyh * P.C0Const)) /
      ((1 - Real.sqrt (lambdaRate P P.barAlpha)) * Real.sqrt (nuMin ι β P.Ωg P.η)) +
    (P.barAlpha * P.Λgyh /
        (nuMin ι β P.Ωg P.η * (1 - Real.sqrt (lambdaRate P P.barAlpha)) ^ 2)) *
      ((1 / nuMin ι β P.Ωg P.η + P.barAlpha * P.Lg) * 3 * P.C0Const +
        (1 / nuMin ι β P.Ωg P.η ^ 2) * P.C0Const +
        P.barAlpha * (P.ρgy + P.ρgh * P.C0Const))

/-- Definitional unfolding of `ProblemData.LRStarConst`. -/
theorem ProblemData.LRStarConst_def (P : ProblemData ι β α) :
    P.LRStarConst =
      (P.barAlpha * (P.τgy + P.τgh * P.C0Const + 3 * P.Λgyh * P.C0Const)) /
          ((1 - Real.sqrt (lambdaRate P P.barAlpha)) * Real.sqrt (nuMin ι β P.Ωg P.η)) +
        (P.barAlpha * P.Λgyh /
            (nuMin ι β P.Ωg P.η * (1 - Real.sqrt (lambdaRate P P.barAlpha)) ^ 2)) *
          ((1 / nuMin ι β P.Ωg P.η + P.barAlpha * P.Lg) * 3 * P.C0Const +
            (1 / nuMin ι β P.Ωg P.η ^ 2) * P.C0Const +
            P.barAlpha * (P.ρgy + P.ρgh * P.C0Const)) :=
  (rfl)

/-- Strict positivity of `ProblemData.LRStarConst`. -/
theorem ProblemData.LRStarConst_pos (P : ProblemData ι β α) : 0 < P.LRStarConst := by
  have hlam_pos : 0 < lambdaRate P P.barAlpha := lambdaRate_pos P P.barAlpha_le_lmi_bound
  have hlam_lt1 : lambdaRate P P.barAlpha < 1 := lambdaRate_lt_one P P.barAlpha_pos
  have hr_lt1 : Real.sqrt (lambdaRate P P.barAlpha) < 1 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp (by
      rw [Real.sq_sqrt hlam_pos.le, one_pow]; exact hlam_lt1)
  have h1r_pos : 0 < 1 - Real.sqrt (lambdaRate P P.barAlpha) := sub_pos.mpr hr_lt1
  have hν_pos : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  have hsqν_pos : 0 < Real.sqrt (nuMin ι β P.Ωg P.η) := Real.sqrt_pos.mpr hν_pos
  have h1 := P.barAlpha_pos
  have h2 := P.hΛgyh_pos
  have h3 := P.C0Const_pos
  have h4 := P.hτgy_nonneg
  have h5 := P.hτgh_nonneg
  have h6 := P.hLg_nonneg
  have h7 := P.hρgy_nonneg
  have h8 := P.hρgh_nonneg
  rw [ProblemData.LRStarConst_def]
  positivity

/-- Spectral-norm Lipschitz bound for `U_*(y) = U(ᾱ, h*(y), h*(y), y)` on `P.C`. -/
theorem spectralNorm_UStar_sub_le (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    Matrix.spectralNorm (UStar P P.barAlpha y₁ - UStar P P.barAlpha y₂) ≤
      P.barAlpha * (P.τgy + P.τgh * P.C0Const + 3 * P.Λgyh * P.C0Const) * ‖y₁ - y₂‖ := by
  set αb := P.barAlpha
  set h₁ := hStar P y₁
  set h₂ := hStar P y₂
  have hα_pos : 0 < αb := P.barAlpha_pos
  have hh₁_simp : h₁ ∈ simplexProd ι β := hStar_mem_simplexProd P y₁
  have hh₂_simp : h₂ ∈ simplexProd ι β := hStar_mem_simplexProd P y₂
  have hh_lip : ‖h₁ - h₂‖ ≤ P.C0Const * ‖y₁ - y₂‖ := norm_hStar_sub_le P hy₁ hy₂
  have hU_eq : UStar P αb y₁ - UStar P αb y₂ =
      (-αb) • (BMat h₁ * (crossHessianYH P.g h₁ y₁ - crossHessianYH P.g h₁ y₂) +
        BMat h₁ * (crossHessianYH P.g h₁ y₂ - crossHessianYH P.g h₂ y₂) +
        (BMat h₁ - BMat h₂) * crossHessianYH P.g h₂ y₂) := by
    rw [UStar_def, UStar_def, UMat_def, UMat_def, ← smul_sub]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hB1 : Matrix.spectralNorm (BMat h₁) ≤ 1 := spectralNorm_BMat_le_one hh₁_simp
  have hcross_y : Matrix.spectralNorm (crossHessianYH P.g h₁ y₁ - crossHessianYH P.g h₁ y₂) ≤
      P.τgy * ‖y₁ - y₂‖ := P.hL6_cross h₁ hh₁_simp y₁ hy₁ y₂ hy₂
  have hcross_h : Matrix.spectralNorm (crossHessianYH P.g h₁ y₂ - crossHessianYH P.g h₂ y₂) ≤
      P.τgh * P.C0Const * ‖y₁ - y₂‖ :=
    (P.hL3_cross h₁ hh₁_simp h₂ hh₂_simp y₂ hy₂).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh_lip P.hτgh_nonneg)
  have hBdiff : Matrix.spectralNorm (BMat h₁ - BMat h₂) ≤ 3 * P.C0Const * ‖y₁ - y₂‖ :=
    (spectralNorm_BMat_sub_le hh₁_simp hh₂_simp).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh_lip (by norm_num))
  have hcross2 : Matrix.spectralNorm (crossHessianYH P.g h₂ y₂) ≤ P.Λgyh :=
    P.hL5 h₂ hh₂_simp y₂ hy₂
  have hterm1 : Matrix.spectralNorm
        (BMat h₁ * (crossHessianYH P.g h₁ y₁ - crossHessianYH P.g h₁ y₂)) ≤
      P.τgy * ‖y₁ - y₂‖ :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hB1 hcross_y (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm2 : Matrix.spectralNorm
        (BMat h₁ * (crossHessianYH P.g h₁ y₂ - crossHessianYH P.g h₂ y₂)) ≤
      P.τgh * P.C0Const * ‖y₁ - y₂‖ :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hB1 hcross_h (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm3 : Matrix.spectralNorm ((BMat h₁ - BMat h₂) * crossHessianYH P.g h₂ y₂) ≤
      3 * P.Λgyh * P.C0Const * ‖y₁ - y₂‖ :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hBdiff hcross2 (Matrix.spectralNorm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) P.C0Const_pos.le) (norm_nonneg _))).trans_eq
        (by ring)
  rw [hU_eq, Matrix.spectralNorm_smul, abs_neg, abs_of_pos hα_pos]
  have hsum := (Matrix.spectralNorm_add_le _ _).trans
    (add_le_add ((Matrix.spectralNorm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)
  exact (mul_le_mul_of_nonneg_left hsum hα_pos.le).trans_eq (by ring)

private lemma spectralNorm_diagInv_le_inv_nuMin {h : LowerSpace ι β} {Ωg η : ℝ}
    (hh : h ∈ interiorSimplexProd ι β Ωg η) :
    Matrix.spectralNorm (diagInv h) ≤ 1 / nuMin ι β Ωg η := by
  set ν := nuMin ι β Ωg η
  have hν_pos : 0 < ν := nuMin_pos ι β
  rw [interiorSimplexProd_def, mem_nuMinSimplexProd_iff] at hh
  rw [diagInv_def]
  refine spectralNorm_diagonal_le _ (one_div_nonneg.mpr hν_pos.le) fun p ↦ ?_
  have hp_pos : 0 < h.ofLp p := lt_of_lt_of_le hν_pos (hh.2 p)
  rw [abs_of_pos (inv_pos.mpr hp_pos), one_div]
  exact inv_anti₀ hν_pos (hh.2 p)

private lemma mat_mul_sub_mul {κ₁ κ₂ κ₃ : Type*} [Fintype κ₂]
    (B₁ B₂ : Matrix κ₁ κ₂ ℝ) (A₁ A₂ : Matrix κ₂ κ₃ ℝ) :
    B₁ * A₁ - B₂ * A₂ = B₁ * (A₁ - A₂) + (B₁ - B₂) * A₂ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Spectral-norm Lipschitz bound for `M_*(y) = M(ᾱ, h*(y), h*(y), y)` on `P.C`. -/
theorem spectralNorm_MStar_sub_le (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    Matrix.spectralNorm (MStar P P.barAlpha y₁ - MStar P P.barAlpha y₂) ≤
      ((1 / nuMin ι β P.Ωg P.η + P.barAlpha * P.Lg) * 3 * P.C0Const +
        (1 / nuMin ι β P.Ωg P.η ^ 2) * P.C0Const +
        P.barAlpha * (P.ρgy + P.ρgh * P.C0Const)) * ‖y₁ - y₂‖ := by
  set αb := P.barAlpha
  set h₁ := hStar P y₁
  set h₂ := hStar P y₂
  set ν := nuMin ι β P.Ωg P.η
  have hα_pos : 0 < αb := P.barAlpha_pos
  have hν_pos : 0 < ν := nuMin_pos ι β
  have h1ηα_pos : 0 < 1 - P.η * αb := one_sub_eta_mul_pos P P.barAlpha_le_lmi_bound
  have h1ηα_le1 : 1 - P.η * αb ≤ 1 := by linarith [mul_pos P.hη_pos hα_pos]
  have hh₁_simp : h₁ ∈ simplexProd ι β := hStar_mem_simplexProd P y₁
  have hh₂_simp : h₂ ∈ simplexProd ι β := hStar_mem_simplexProd P y₂
  have hh₁_int : h₁ ∈ interiorSimplexProd ι β P.Ωg P.η := hStar_mem_interiorSimplexProd P hy₁
  have hh₂_int : h₂ ∈ interiorSimplexProd ι β P.Ωg P.η := hStar_mem_interiorSimplexProd P hy₂
  have hh_lip : ‖h₁ - h₂‖ ≤ P.C0Const * ‖y₁ - y₂‖ := norm_hStar_sub_le P hy₁ hy₂
  set A₁ : Matrix (Σ i, β i) (Σ i, β i) ℝ := (1 - P.η * αb) • diagInv h₁ - αb • hessianH P.g h₁ y₁
  set A₂ : Matrix (Σ i, β i) (Σ i, β i) ℝ := (1 - P.η * αb) • diagInv h₂ - αb • hessianH P.g h₂ y₂
  have hM_eq :
      MStar P αb y₁ - MStar P αb y₂ = BMat h₁ * (A₁ - A₂) + (BMat h₁ - BMat h₂) * A₂ := by
    rw [MStar_def, MStar_def, MMat_def, MMat_def]
    exact mat_mul_sub_mul (BMat h₁) (BMat h₂) A₁ A₂
  have hB1 : Matrix.spectralNorm (BMat h₁) ≤ 1 := spectralNorm_BMat_le_one hh₁_simp
  have hBdiff : Matrix.spectralNorm (BMat h₁ - BMat h₂) ≤ 3 * P.C0Const * ‖y₁ - y₂‖ :=
    (spectralNorm_BMat_sub_le hh₁_simp hh₂_simp).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh_lip (by norm_num))
  have hA2 : Matrix.spectralNorm A₂ ≤ 1 / ν + αb * P.Lg := by
    have hdiag : Matrix.spectralNorm ((1 - P.η * αb) • diagInv h₂) ≤ 1 / ν := by
      rw [Matrix.spectralNorm_smul, abs_of_pos h1ηα_pos]
      exact (mul_le_mul h1ηα_le1 (spectralNorm_diagInv_le_inv_nuMin hh₂_int)
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hhess : Matrix.spectralNorm (αb • hessianH P.g h₂ y₂) ≤ αb * P.Lg := by
      rw [Matrix.spectralNorm_smul, abs_of_pos hα_pos]
      exact mul_le_mul_of_nonneg_left (P.hL4 h₂ hh₂_simp y₂ hy₂) hα_pos.le
    exact (Matrix.spectralNorm_sub_le _ _).trans (add_le_add hdiag hhess)
  have hAdiff : Matrix.spectralNorm (A₁ - A₂) ≤
      ((1 / ν ^ 2) * P.C0Const + αb * (P.ρgy + P.ρgh * P.C0Const)) * ‖y₁ - y₂‖ := by
    have hsplit : A₁ - A₂ = (1 - P.η * αb) • (diagInv h₁ - diagInv h₂) -
        αb • ((hessianH P.g h₁ y₁ - hessianH P.g h₁ y₂) +
          (hessianH P.g h₁ y₂ - hessianH P.g h₂ y₂)) := by
      dsimp only [A₁, A₂]
      simp only [smul_sub, smul_add]
      abel
    have hD_lip : Matrix.spectralNorm ((1 - P.η * αb) • (diagInv h₁ - diagInv h₂)) ≤
        (1 / ν ^ 2) * P.C0Const * ‖y₁ - y₂‖ := by
      rw [Matrix.spectralNorm_smul, abs_of_pos h1ηα_pos]
      have hsub := (spectralNorm_diagInv_sub_le_interior hh₁_int hh₂_int).trans
        (mul_le_mul_of_nonneg_left hh_lip (one_div_nonneg.mpr (sq_nonneg _)))
      exact ((mul_le_mul h1ηα_le1 hsub (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq
        (one_mul _)).trans_eq (by dsimp only [ν]; ring)
    have hH_lip : Matrix.spectralNorm (αb • ((hessianH P.g h₁ y₁ - hessianH P.g h₁ y₂) +
          (hessianH P.g h₁ y₂ - hessianH P.g h₂ y₂))) ≤
        αb * (P.ρgy + P.ρgh * P.C0Const) * ‖y₁ - y₂‖ := by
      rw [Matrix.spectralNorm_smul, abs_of_pos hα_pos]
      have hy_lip : Matrix.spectralNorm (hessianH P.g h₁ y₁ - hessianH P.g h₁ y₂) ≤
          P.ρgy * ‖y₁ - y₂‖ := P.hL6_hess h₁ hh₁_simp y₁ hy₁ y₂ hy₂
      have hh_h : Matrix.spectralNorm (hessianH P.g h₁ y₂ - hessianH P.g h₂ y₂) ≤
          P.ρgh * P.C0Const * ‖y₁ - y₂‖ :=
        (P.hL3_hess h₁ hh₁_simp h₂ hh₂_simp y₂ hy₂).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hh_lip P.hρgh_nonneg)
      have hsum := (Matrix.spectralNorm_add_le _ _).trans (add_le_add hy_lip hh_h)
      exact (mul_le_mul_of_nonneg_left hsum hα_pos.le).trans_eq (by ring)
    rw [hsplit]
    exact (Matrix.spectralNorm_sub_le _ _).trans
      ((add_le_add hD_lip hH_lip).trans_eq (by ring))
  have hterm1 : Matrix.spectralNorm (BMat h₁ * (A₁ - A₂)) ≤
      ((1 / ν ^ 2) * P.C0Const + αb * (P.ρgy + P.ρgh * P.C0Const)) * ‖y₁ - y₂‖ :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hB1 hAdiff (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm2 : Matrix.spectralNorm ((BMat h₁ - BMat h₂) * A₂) ≤
      (1 / ν + αb * P.Lg) * 3 * P.C0Const * ‖y₁ - y₂‖ :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hBdiff hA2 (Matrix.spectralNorm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) P.C0Const_pos.le) (norm_nonneg _))).trans_eq
        (by ring)
  rw [hM_eq]
  exact (Matrix.spectralNorm_add_le _ _).trans
    ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- **Lemma 6 (`lemma:Lipschtz_matrixR^*`)**: `R_*(y)` is `P.LRStarConst`-Lipschitz continuous
in spectral norm on `P.C`. -/
theorem spectralNorm_RStar_sub_le (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    Matrix.spectralNorm (RStar P y₁ - RStar P y₂) ≤ P.LRStarConst * ‖y₁ - y₂‖ := by
  set αb := P.barAlpha
  set M₁ := MStar P αb y₁
  set M₂ := MStar P αb y₂
  set U₁ := UStar P αb y₁
  set U₂ := UStar P αb y₂
  set ν := nuMin ι β P.Ωg P.η
  set r := Real.sqrt (lambdaRate P αb)
  have hα_pos : 0 < αb := P.barAlpha_pos
  have hα_lmi : αb ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)) := P.barAlpha_le_lmi_bound
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hsqν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
  have hlam_pos : 0 < lambdaRate P αb := lambdaRate_pos P hα_lmi
  have hlam_lt1 : lambdaRate P αb < 1 := lambdaRate_lt_one P hα_pos
  have hr_lt1 : r < 1 := (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp (by
    rw [Real.sq_sqrt hlam_pos.le, one_pow]; exact hlam_lt1)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hs₁_pos : hStar P y₁ ∈ posSimplexProd ι β := hStar_mem_posSimplexProd P (P.hUy_cov hy₁)
  have hs₂_pos : hStar P y₂ ∈ posSimplexProd ι β := hStar_mem_posSimplexProd P (P.hUy_cov hy₂)
  have hs₁_int : hStar P y₁ ∈ interiorSimplexProd ι β P.Ωg P.η :=
    hStar_mem_interiorSimplexProd P hy₁
  have hs₂_int : hStar P y₂ ∈ interiorSimplexProd ι β P.Ωg P.η :=
    hStar_mem_interiorSimplexProd P hy₂
  have hu₁ : IsUnit (1 - M₁).det := (1 - M₁).isUnit_iff_isUnit_det.mp (by
    dsimp only [M₁]; rw [MStar_def]; exact isUnit_one_sub_MMat_of_pos P hα_pos hs₁_pos hy₁)
  have hu₂ : IsUnit (1 - M₂).det := (1 - M₂).isUnit_iff_isUnit_det.mp (by
    dsimp only [M₂]; rw [MStar_def]; exact isUnit_one_sub_MMat_of_pos P hα_pos hs₂_pos hy₂)
  have hR₁ : RStar P y₁ = (1 - M₁)⁻¹ * U₁ :=
    RStar_eq_inv_one_sub_MStar_mul_UStar P hα_pos (P.hUy_cov hy₁)
  have hR₂ : RStar P y₂ = (1 - M₂)⁻¹ * U₂ :=
    RStar_eq_inv_one_sub_MStar_mul_UStar P hα_pos (P.hUy_cov hy₂)
  have hres : (1 - M₁)⁻¹ - (1 - M₂)⁻¹ = (1 - M₁)⁻¹ * (M₁ - M₂) * (1 - M₂)⁻¹ := by
    have h1 : (1 - M₁) * ((1 - M₁)⁻¹ - (1 - M₂)⁻¹) * (1 - M₂) = M₁ - M₂ := by
      rw [Matrix.mul_sub (1 - M₁), Matrix.mul_nonsing_inv _ hu₁, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one]
      abel
    calc (1 - M₁)⁻¹ - (1 - M₂)⁻¹
        = ((1 - M₁)⁻¹ * (1 - M₁)) * ((1 - M₁)⁻¹ - (1 - M₂)⁻¹) *
            ((1 - M₂) * (1 - M₂)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul,
              Matrix.mul_nonsing_inv _ hu₂, Matrix.mul_one]
      _ = (1 - M₁)⁻¹ * ((1 - M₁) * ((1 - M₁)⁻¹ - (1 - M₂)⁻¹) * (1 - M₂)) * (1 - M₂)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (1 - M₁)⁻¹ * (M₁ - M₂) * (1 - M₂)⁻¹ := by rw [h1]
  have hdiff_eq : RStar P y₁ - RStar P y₂ =
      (1 - M₁)⁻¹ * (U₁ - U₂) + ((1 - M₁)⁻¹ * (M₁ - M₂) * (1 - M₂)⁻¹) * U₂ := by
    rw [hR₁, hR₂, ← hres, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hinv₁ : Matrix.spectralNorm ((1 - M₁)⁻¹) ≤ 1 / ((1 - r) * Real.sqrt ν) := by
    dsimp only [M₁]; rw [MStar_def]
    exact spectralNorm_inv_one_sub_MMat_le P hα_pos hα_lmi hs₁_int hy₁
  have hinv₂ : Matrix.spectralNorm ((1 - M₂)⁻¹) ≤ 1 / ((1 - r) * Real.sqrt ν) := by
    dsimp only [M₂]; rw [MStar_def]
    exact spectralNorm_inv_one_sub_MMat_le P hα_pos hα_lmi hs₂_int hy₂
  have hU2 : Matrix.spectralNorm U₂ ≤ αb * P.Λgyh := by
    dsimp only [U₂]
    rw [UStar_def, UMat_def, Matrix.spectralNorm_smul, abs_neg, abs_of_pos hα_pos]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    exact (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul (spectralNorm_BMat_le_one (hStar_mem_simplexProd P y₂))
        (P.hL5 (hStar P y₂) (hStar_mem_simplexProd P y₂) y₂ hy₂)
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hUdiff := spectralNorm_UStar_sub_le P hy₁ hy₂
  have hMdiff := spectralNorm_MStar_sub_le P hy₁ hy₂
  set CU := αb * (P.τgy + P.τgh * P.C0Const + 3 * P.Λgyh * P.C0Const)
  set CM := (1 / ν + αb * P.Lg) * 3 * P.C0Const + (1 / ν ^ 2) * P.C0Const +
    αb * (P.ρgy + P.ρgh * P.C0Const)
  have hCM_nn : 0 ≤ CM := by
    dsimp only [CM]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (add_nonneg (one_div_nonneg.mpr hν_pos.le)
        (mul_nonneg hα_pos.le P.hLg_nonneg)) (by norm_num)) P.C0Const_pos.le)
      (mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) P.C0Const_pos.le))
      (mul_nonneg hα_pos.le (add_nonneg P.hρgy_nonneg
        (mul_nonneg P.hρgh_nonneg P.C0Const_pos.le)))
  have hterm1 : Matrix.spectralNorm ((1 - M₁)⁻¹ * (U₁ - U₂)) ≤
      (CU / ((1 - r) * Real.sqrt ν)) * ‖y₁ - y₂‖ := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    refine (mul_le_mul hinv₁ hUdiff (Matrix.spectralNorm_nonneg _)
      (div_nonneg zero_le_one (mul_pos h1r_pos hsqν_pos).le)).trans_eq ?_
    ring
  have hterm2 : Matrix.spectralNorm (((1 - M₁)⁻¹ * (M₁ - M₂) * (1 - M₂)⁻¹) * U₂) ≤
      (αb * P.Λgyh / (ν * (1 - r) ^ 2)) * CM * ‖y₁ - y₂‖ := by
    have h12 : Matrix.spectralNorm ((1 - M₁)⁻¹ * (M₁ - M₂)) ≤
        (1 / ((1 - r) * Real.sqrt ν)) * (CM * ‖y₁ - y₂‖) :=
      (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul hinv₁ hMdiff (Matrix.spectralNorm_nonneg _)
          (div_nonneg zero_le_one (mul_pos h1r_pos hsqν_pos).le))
    have h123 : Matrix.spectralNorm ((1 - M₁)⁻¹ * (M₁ - M₂) * (1 - M₂)⁻¹) ≤
        ((1 / ((1 - r) * Real.sqrt ν)) * (CM * ‖y₁ - y₂‖)) *
          (1 / ((1 - r) * Real.sqrt ν)) :=
      (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul h12 hinv₂ (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (div_nonneg zero_le_one (mul_pos h1r_pos hsqν_pos).le)
            (mul_nonneg hCM_nn (norm_nonneg _))))
    have h1234 : Matrix.spectralNorm (((1 - M₁)⁻¹ * (M₁ - M₂) * (1 - M₂)⁻¹) * U₂) ≤
        (((1 / ((1 - r) * Real.sqrt ν)) * (CM * ‖y₁ - y₂‖)) *
          (1 / ((1 - r) * Real.sqrt ν))) * (αb * P.Λgyh) :=
      (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul h123 hU2 (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos h1r_pos hsqν_pos).le)
            (mul_nonneg hCM_nn (norm_nonneg _)))
            (div_nonneg zero_le_one (mul_pos h1r_pos hsqν_pos).le)))
    refine h1234.trans_eq ?_
    field_simp [h1r_pos.ne', hsqν_pos.ne', hν_pos.ne']
    rw [Real.sq_sqrt hν_pos.le]
    ring
  rw [hdiff_eq]
  refine (Matrix.spectralNorm_add_le _ _).trans ?_
  refine (add_le_add hterm1 hterm2).trans_eq ?_
  rw [ProblemData.LRStarConst_def]
  dsimp only [CU, CM, αb, ν, r]
  ring

end EquilibriumJacobianLipschitz

section BilevelGradientSmoothnessAndDescent

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Smoothness constant `L_F = L_{R_*} Ω_f + L_f (1 + C₀)^2` of `∇F(y)` on `P.C` (Lemma 7). -/
noncomputable def ProblemData.LFObjConst (P : ProblemData ι β α) : ℝ :=
  P.LRStarConst * P.Ωf + P.Lf * (1 + P.C0Const) ^ 2

/-- Definitional unfolding of `ProblemData.LFObjConst`. -/
theorem ProblemData.LFObjConst_def (P : ProblemData ι β α) :
    P.LFObjConst = P.LRStarConst * P.Ωf + P.Lf * (1 + P.C0Const) ^ 2 := (rfl)

/-- Strict positivity of `ProblemData.LFObjConst`. -/
theorem ProblemData.LFObjConst_pos (P : ProblemData ι β α) : 0 < P.LFObjConst := by
  rw [ProblemData.LFObjConst_def]
  have h1 : 0 ≤ P.LRStarConst * P.Ωf := mul_nonneg P.LRStarConst_pos.le P.hΩf_nonneg
  have h2 : 0 < P.Lf * (1 + P.C0Const) ^ 2 :=
    mul_pos P.hLf_pos (sq_pos_of_pos (by linarith [P.C0Const_pos]))
  linarith

private lemma norm_joinZY_hStar_sub_le (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    ‖joinZY (hStar P y₁) y₁ - joinZY (hStar P y₂) y₂‖ ≤ (1 + P.C0Const) * ‖y₁ - y₂‖ := by
  have h1 : ‖joinZY (hStar P y₁) y₁ - joinZY (hStar P y₂) y₂‖ ≤
      ‖hStar P y₁ - hStar P y₂‖ + ‖y₁ - y₂‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [← joinZY_sub, norm_sq_joinZY, add_sq]
    linarith [mul_nonneg (mul_nonneg two_pos.le (norm_nonneg (hStar P y₁ - hStar P y₂)))
      (norm_nonneg (y₁ - y₂))]
  have h2 := norm_hStar_sub_le P hy₁ hy₂
  linarith [show (1 + P.C0Const) * ‖y₁ - y₂‖ = P.C0Const * ‖y₁ - y₂‖ + ‖y₁ - y₂‖ by ring]

/-- **Lemma 7 (`lemma:Lipschtz_BilevelGrad`)**: `∇F(y)` is `P.LFObjConst`-Lipschitz continuous
on `P.C`. -/
theorem gradient_FObj_lipschitzOn_C (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    ‖gradient (FObj P) y₁ - gradient (FObj P) y₂‖ ≤ P.LFObjConst * ‖y₁ - y₂‖ := by
  rw [gradient_FObj_eq_hyperGrad P (P.hUy_cov hy₁),
    gradient_FObj_eq_hyperGrad P (P.hUy_cov hy₂)]
  set h₁ := hStar P y₁
  set h₂ := hStar P y₂
  set R₁ := RStar P y₁
  set R₂ := RStar P y₂
  have hh₁_simp : h₁ ∈ simplexProd ι β := hStar_mem_simplexProd P y₁
  have hh₂_simp : h₂ ∈ simplexProd ι β := hStar_mem_simplexProd P y₂
  have hjoin_lip : ‖joinZY h₁ y₁ - joinZY h₂ y₂‖ ≤ (1 + P.C0Const) * ‖y₁ - y₂‖ :=
    norm_joinZY_hStar_sub_le P hy₁ hy₂
  have hf_lip : ‖gradient P.f (joinZY h₁ y₁) - gradient P.f (joinZY h₂ y₂)‖ ≤
      P.Lf * (1 + P.C0Const) * ‖y₁ - y₂‖ :=
    (P.hU1 h₁ hh₁_simp y₁ hy₁ h₂ hh₂_simp y₂ hy₂).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hjoin_lip P.hLf_pos.le)
  have hgradY_lip : ‖gradY P.f h₁ y₁ - gradY P.f h₂ y₂‖ ≤
      P.Lf * (1 + P.C0Const) * ‖y₁ - y₂‖ := by
    have heq : gradY P.f h₁ y₁ - gradY P.f h₂ y₂ =
        sndUpper (gradient P.f (joinZY h₁ y₁) - gradient P.f (joinZY h₂ y₂)) := by
      rw [gradY_def, gradY_def, ← sndUpperCLM_apply, ← sndUpperCLM_apply,
        ← (sndUpperCLM (ι := ι) (β := β) (α := α)).map_sub, sndUpperCLM_apply]
    rw [heq]
    exact (norm_sndUpper_le _).trans hf_lip
  have hgradH_lip : ‖gradH P.f h₁ y₁ - gradH P.f h₂ y₂‖ ≤
      P.Lf * (1 + P.C0Const) * ‖y₁ - y₂‖ := by
    have heq : gradH P.f h₁ y₁ - gradH P.f h₂ y₂ =
        fstLower (gradient P.f (joinZY h₁ y₁) - gradient P.f (joinZY h₂ y₂)) := by
      rw [gradH_def, gradH_def, ← fstLowerCLM_apply, ← fstLowerCLM_apply,
        ← (fstLowerCLM (ι := ι) (β := β) (α := α)).map_sub, fstLowerCLM_apply]
    rw [heq]
    exact (norm_fstLower_le _).trans hf_lip
  have hgradH_bnd : ‖gradH P.f h₁ y₁‖ ≤ P.Ωf := by
    rw [gradH_def]
    exact (norm_fstLower_le _).trans (P.hU2 h₁ hh₁_simp y₁ hy₁)
  have hsplit : hyperGrad P y₁ h₁ R₁ - hyperGrad P y₂ h₂ R₂ =
      (gradY P.f h₁ y₁ - gradY P.f h₂ y₂) +
        ((R₁ - R₂)ᵀ.toEuclideanLin (gradH P.f h₁ y₁) +
          R₂ᵀ.toEuclideanLin (gradH P.f h₁ y₁ - gradH P.f h₂ y₂)) := by
    have hsubM : (R₁ - R₂)ᵀ.toEuclideanLin (gradH P.f h₁ y₁) =
        R₁ᵀ.toEuclideanLin (gradH P.f h₁ y₁) - R₂ᵀ.toEuclideanLin (gradH P.f h₁ y₁) := by
      ext a
      simp [Matrix.toLpLin_apply]
    rw [hyperGrad_def, hyperGrad_def, hsubM, map_sub]
    abel
  have hterm1 : ‖(R₁ - R₂)ᵀ.toEuclideanLin (gradH P.f h₁ y₁)‖ ≤
      P.LRStarConst * P.Ωf * ‖y₁ - y₂‖ := by
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (R₁ - R₂)ᵀ (gradH P.f h₁ y₁)
    rw [Matrix.spectralNorm_transpose] at h1
    refine h1.trans ?_
    refine (mul_le_mul (spectralNorm_RStar_sub_le P hy₁ hy₂) hgradH_bnd
      (norm_nonneg _) (mul_nonneg P.LRStarConst_pos.le (norm_nonneg _))).trans_eq ?_
    ring
  have hterm2 : ‖R₂ᵀ.toEuclideanLin (gradH P.f h₁ y₁ - gradH P.f h₂ y₂)‖ ≤
      P.C0Const * (P.Lf * (1 + P.C0Const) * ‖y₁ - y₂‖) := by
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm R₂ᵀ (gradH P.f h₁ y₁ - gradH P.f h₂ y₂)
    rw [Matrix.spectralNorm_transpose] at h1
    exact h1.trans (mul_le_mul (spectralNorm_RStar_le P hy₂) hgradH_lip
      (norm_nonneg _) P.C0Const_pos.le)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hgradY_lip ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))).trans_eq ?_
  rw [ProblemData.LFObjConst_def]
  ring

/-- Quadratic smoothness upper bound (descent lemma) for the bilevel objective `F` on `P.C`. -/
theorem FObj_sub_le_inner_add_half_LFObjConst (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    FObj P y₁ ≤ FObj P y₂ + ⟪gradient (FObj P) y₂, y₁ - y₂⟫_ℝ +
      (P.LFObjConst / 2) * ‖y₁ - y₂‖ ^ 2 := by
  let γ : ℝ → UpperSpace α := fun t ↦ y₂ + t • (y₁ - y₂)
  have hγ_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ P.C := by
    rw [show γ t = (1 - t) • y₂ + t • y₁ by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact P.hC_convex hy₂ hy₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv (t : ℝ) : HasDerivAt γ (y₁ - y₂) t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y₁ - y₂)).const_add y₂
  let φ : ℝ → ℝ := fun t ↦ FObj P (γ t)
  have hφ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ ⟪gradient (FObj P) (γ t), y₁ - y₂⟫_ℝ t := by
    have hγ := P.hUy_cov (hγ_mem t ht)
    have hg := hasGradientAt_FObj P hγ
    rw [← gradient_FObj_eq_hyperGrad P hγ] at hg
    have hg' := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt t (hγ_deriv t)
    simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg'
  let ψ : ℝ → ℝ := fun t ↦
    φ t - φ 0 - ⟪gradient (FObj P) y₂, y₁ - y₂⟫_ℝ * t -
      (P.LFObjConst / 2) * ‖y₁ - y₂‖ ^ 2 * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪gradient (FObj P) (γ t) - gradient (FObj P) y₂, y₁ - y₂⟫_ℝ -
      P.LFObjConst * ‖y₁ - y₂‖ ^ 2 * t
  have hψ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt ψ (ψ' t) t := by
    have h1 := ((hφ_deriv t ht).sub_const (φ 0)).sub
      ((hasDerivAt_id t).const_mul ⟪gradient (FObj P) y₂, y₁ - y₂⟫_ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul ((P.LFObjConst / 2) * ‖y₁ - y₂‖ ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [ψ', mul_one, inner_sub_left]
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hψ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hψ_cont
    fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht)
  have hψ'_nonpos : ψ' c ≤ 0 := by
    have hcI : c ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
    have hlip := gradient_FObj_lipschitzOn_C P (hγ_mem c hcI) hy₂
    have hsub : γ c - y₂ = c • (y₁ - y₂) := by dsimp [γ]; abel
    have hnorm : ‖γ c - y₂‖ = c * ‖y₁ - y₂‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hc.1.le]
    have hcs :=
      (real_inner_le_norm (gradient (FObj P) (γ c) - gradient (FObj P) y₂) (y₁ - y₂)).trans
        (mul_le_mul_of_nonneg_right (hlip.trans_eq (by rw [hnorm])) (norm_nonneg _))
    dsimp [ψ']
    linarith [show P.LFObjConst * (c * ‖y₁ - y₂‖) * ‖y₁ - y₂‖ =
      P.LFObjConst * ‖y₁ - y₂‖ ^ 2 * c by ring]
  have hψ1_le : ψ 1 ≤ ψ 0 := by rw [sub_zero, div_one] at hslope; linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hγ0 : γ 0 = y₂ := by simp [γ]
  have hγ1 : γ 1 = y₁ := by simp [γ]
  rw [hψ0] at hψ1_le
  dsimp [ψ, φ] at hψ1_le
  rw [hγ0, hγ1] at hψ1_le
  linarith [show (P.LFObjConst / 2) * ‖y₁ - y₂‖ ^ 2 * 1 ^ 2 =
      (P.LFObjConst / 2) * ‖y₁ - y₂‖ ^ 2 by ring,
    show ⟪gradient (FObj P) y₂, y₁ - y₂⟫_ℝ * 1 =
      ⟪gradient (FObj P) y₂, y₁ - y₂⟫_ℝ by ring]

end BilevelGradientSmoothnessAndDescent

end Papers.arxiv_2306_14235
