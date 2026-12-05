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

public import Papers.arxiv_2306_14235.JacobianConvergence
public import Papers.arxiv_2306_14235.HypergradSmoothness

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradient Estimation Error Bounds for `arXiv:2306.14235`

Formalizes the Algorithm 1 hypergradient estimation error bounds and outer-loop lower-level
KL error recurrence (Section 5.3 and Appendix A) under standard Lean axioms:

- Lemma 8 constants `C1DConst`, `C2DConst`, and **Lemma 8 (`lemma:GradEstErrBnd-1`)**
  (`norm_sq_algoGradHat_sub_gradient_le`), plus **Remark 2 (`remark:Const_alpha`)**.
- Normal-cone projection multiplier `zNormal` (`zNormal_mem_normalCone`,
  `algoY_succ_sub_algoY`, `zNormal_eq_zero_of_C_eq_univ`).
- Contraction horizon constants `gammaConst` and `D0Nat` (`four_ninths_le_gammaConst`,
  `gammaConst_lt_one`, `gammaConst_pos`, `C2DConst_le_half`).
- Sharp **Lemma 9 (`lemma:Convg_wrt-k`)** (`errH_zero_outer_step_le` and
  `errH_zero_outer_le`, repairing the geometric sum coefficient of `C_1^D` to `1 - (1 - γ/4)^k`)
  and **Lemma 10 (`lemma:GradEstErrBnd-2`)** (`norm_sq_algoGradHat_sub_gradient_const_le`).
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix

section Lemma8GradientError

private lemma norm_joinZY_sub_right {ι : Type*} {β : ι → Type*} {α : Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype α]
    (h₁ h₂ : LowerSpace ι β) (y : UpperSpace α) :
    ‖joinZY h₁ y - joinZY h₂ y‖ = ‖h₁ - h₂‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← joinZY_sub, sub_self, norm_sq_joinZY, norm_zero, zero_pow two_ne_zero, add_zero]

private lemma norm_add3_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + (b + c)‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + (b + c)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le b c])
  have h2 : ‖a + (b + c)‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- First gradient estimation error constant `C_{1k}^D = 3 Ω_f^2 λ_k^D Γ_{1k}` (Lemma 8). -/
noncomputable def C1DConst (P : ProblemData ι β α) (D : ℕ) (αk : ℝ) : ℝ :=
  3 * P.Ωf ^ 2 * lambdaRate P αk ^ D * Gamma1Const P αk

/-- Definitional unfolding of `C1DConst`. -/
theorem C1DConst_def (P : ProblemData ι β α) (D : ℕ) (αk : ℝ) :
    C1DConst P D αk = 3 * P.Ωf ^ 2 * lambdaRate P αk ^ D * Gamma1Const P αk := (rfl)

/-- Nonnegativity of `C1DConst` for `0 < α_k ≤ ᾱ`. -/
theorem C1DConst_nonneg (P : ProblemData ι β α) (D : ℕ) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 ≤ C1DConst P D αk := by
  have hlam : 0 < lambdaRate P αk := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hG1 : 0 < Gamma1Const P αk := Gamma1Const_pos P hα_pos hα_le
  have hΩf : 0 ≤ P.Ωf := P.hΩf_nonneg
  rw [C1DConst_def]
  positivity

/-- Second gradient estimation error constant
`C_{2k}^D = 6 L_f^2 (1 + C₀^2) (1 - η α_k)^D + 3 Ω_f^2 λ_k^D Γ_{2k}` (Lemma 8). -/
noncomputable def C2DConst (P : ProblemData ι β α) (D : ℕ) (αk : ℝ) : ℝ :=
  6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * (1 - P.η * αk) ^ D +
    3 * P.Ωf ^ 2 * lambdaRate P αk ^ D * Gamma2Const P αk

/-- Definitional unfolding of `C2DConst`. -/
theorem C2DConst_def (P : ProblemData ι β α) (D : ℕ) (αk : ℝ) :
    C2DConst P D αk = 6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * (1 - P.η * αk) ^ D +
      3 * P.Ωf ^ 2 * lambdaRate P αk ^ D * Gamma2Const P αk := (rfl)

/-- Strict positivity of `C2DConst` for `0 < α_k ≤ ᾱ`. -/
theorem C2DConst_pos (P : ProblemData ι β α) (D : ℕ) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < C2DConst P D αk := by
  have h1 : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hlam : 0 < lambdaRate P αk := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hG2 : 0 < Gamma2Const P αk := Gamma2Const_pos P hα_pos hα_le
  have hLf : 0 < P.Lf := P.hLf_pos
  have hΩf : 0 ≤ P.Ωf := P.hΩf_nonneg
  rw [C2DConst_def]
  have ht1 : 0 < 6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * (1 - P.η * αk) ^ D := by positivity
  have ht2 : 0 ≤ 3 * P.Ωf ^ 2 * lambdaRate P αk ^ D * Gamma2Const P αk := by positivity
  linarith

/-- **Lemma 8 (`lemma:GradEstErrBnd-1`)**: squared hypergradient estimation error bound
`‖∇̂F(y^k) - ∇F(y^k)‖^2 ≤ C_{1k}^D + C_{2k}^D ε_h^{k,0}` for `0 < α_k ≤ ᾱ` and
`D ≥ T_k^0`. -/
theorem norm_sq_algoGradHat_sub_gradient_le (P : ProblemData ι β α) (αstep βstep : ℕ → ℝ)
    {h0 : LowerSpace ι β} {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (hα0 : ∀ j, 0 ≤ αstep j)
    (hα1 : ∀ j, P.η * αstep j ≤ 1) {k : ℕ} (hk_pos : 0 < αstep k)
    (hk_le : αstep k ≤ P.barAlpha) {D : ℕ} (hD : T0Nat P (αstep k) ≤ D) :
    ‖algoGradHat P D αstep βstep h0 y0 k -
        gradient (FObj P) (algoY P D αstep βstep h0 y0 k)‖ ^ 2 ≤
      C1DConst P D (αstep k) +
        C2DConst P D (αstep k) * errH P D αstep βstep h0 y0 k 0 := by
  set y := algoY P D αstep βstep h0 y0 k
  set hkD := algoH P D αstep βstep h0 y0 k D
  set RkD := algoR P D αstep βstep h0 y0 k D
  set hs := hStar P y
  set Rs := RStar P y
  have hy_C : y ∈ P.C := algoY_mem_C P D αstep βstep h0 hy0 k
  have hkD_int : hkD ∈ interiorSimplexProd ι β P.Ωg P.η :=
    algoH_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0 hα1 k D
  have hkD_simp : hkD ∈ simplexProd ι β := by
    rw [interiorSimplexProd_def] at hkD_int
    exact nuMinSimplexProd_subset_simplexProd _ hkD_int
  have hs_simp : hs ∈ simplexProd ι β := hStar_mem_simplexProd P y
  have hgrad_eq : gradient (FObj P) y = hyperGrad P y hs Rs :=
    gradient_FObj_eq_hyperGrad P (P.hUy_cov hy_C)
  have hhat_eq : algoGradHat P D αstep βstep h0 y0 k = hyperGrad P y hkD RkD :=
    algoGradHat_def P D αstep βstep h0 y0 k
  have hsplit : hyperGrad P y hkD RkD - hyperGrad P y hs Rs =
      (gradY P.f hkD y - gradY P.f hs y) +
        ((RkD - Rs)ᵀ.toEuclideanLin (gradH P.f hkD y) +
          Rsᵀ.toEuclideanLin (gradH P.f hkD y - gradH P.f hs y)) := by
    have hsubM : (RkD - Rs)ᵀ.toEuclideanLin (gradH P.f hkD y) =
        RkDᵀ.toEuclideanLin (gradH P.f hkD y) - Rsᵀ.toEuclideanLin (gradH P.f hkD y) := by
      ext a; simp [Matrix.toLpLin_apply]
    rw [hyperGrad_def, hyperGrad_def, hsubM, map_sub]
    abel
  have hf_lip : ‖gradient P.f (joinZY hkD y) - gradient P.f (joinZY hs y)‖ ≤
      P.Lf * ‖hs - hkD‖ := by
    rw [norm_sub_rev hs hkD, ← norm_joinZY_sub_right hkD hs y]
    exact P.hU1 hkD hkD_simp y hy_C hs hs_simp y hy_C
  have hgradY_lip : ‖gradY P.f hkD y - gradY P.f hs y‖ ≤ P.Lf * ‖hs - hkD‖ := by
    have heq : gradY P.f hkD y - gradY P.f hs y =
        sndUpper (gradient P.f (joinZY hkD y) - gradient P.f (joinZY hs y)) := by
      rw [gradY_def, gradY_def, ← sndUpperCLM_apply, ← sndUpperCLM_apply,
        ← (sndUpperCLM (ι := ι) (β := β) (α := α)).map_sub, sndUpperCLM_apply]
    rw [heq]
    exact (norm_sndUpper_le _).trans hf_lip
  have hgradH_lip : ‖gradH P.f hkD y - gradH P.f hs y‖ ≤ P.Lf * ‖hs - hkD‖ := by
    have heq : gradH P.f hkD y - gradH P.f hs y =
        fstLower (gradient P.f (joinZY hkD y) - gradient P.f (joinZY hs y)) := by
      rw [gradH_def, gradH_def, ← fstLowerCLM_apply, ← fstLowerCLM_apply,
        ← (fstLowerCLM (ι := ι) (β := β) (α := α)).map_sub, fstLowerCLM_apply]
    rw [heq]
    exact (norm_fstLower_le _).trans hf_lip
  have hgradH_bnd : ‖gradH P.f hkD y‖ ≤ P.Ωf := by
    rw [gradH_def]
    exact (norm_fstLower_le _).trans (P.hU2 hkD hkD_simp y hy_C)
  have hterm1 : ‖gradY P.f hkD y - gradY P.f hs y‖ ^ 2 ≤ P.Lf ^ 2 * ‖hs - hkD‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hgradY_lip 2).trans_eq (mul_pow _ _ 2)
  have hterm2 : ‖(RkD - Rs)ᵀ.toEuclideanLin (gradH P.f hkD y)‖ ^ 2 ≤
      P.Ωf ^ 2 * errR P D αstep βstep h0 y0 k D := by
    have h1 : ‖(RkD - Rs)ᵀ.toEuclideanLin (gradH P.f hkD y)‖ ≤
        Matrix.spectralNorm (RkD - Rs) * P.Ωf := by
      have hsp := Matrix.norm_toEuclideanLin_le_spectralNorm (RkD - Rs)ᵀ (gradH P.f hkD y)
      rw [Matrix.spectralNorm_transpose] at hsp
      exact hsp.trans (mul_le_mul_of_nonneg_left hgradH_bnd (Matrix.spectralNorm_nonneg _))
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
    rwa [← errR_eq_spectralNorm_sub_sq P D αstep βstep h0 y0 k D, mul_comm] at h2
  have hterm3 : ‖Rsᵀ.toEuclideanLin (gradH P.f hkD y - gradH P.f hs y)‖ ^ 2 ≤
      P.C0Const ^ 2 * P.Lf ^ 2 * ‖hs - hkD‖ ^ 2 := by
    have h1 : ‖Rsᵀ.toEuclideanLin (gradH P.f hkD y - gradH P.f hs y)‖ ≤
        P.C0Const * (P.Lf * ‖hs - hkD‖) := by
      have hsp :=
        Matrix.norm_toEuclideanLin_le_spectralNorm Rsᵀ (gradH P.f hkD y - gradH P.f hs y)
      rw [Matrix.spectralNorm_transpose] at hsp
      exact hsp.trans (mul_le_mul (spectralNorm_RStar_le P hy_C) hgradH_lip (norm_nonneg _)
        P.C0Const_pos.le)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
  have hsq : ‖algoGradHat P D αstep βstep h0 y0 k - gradient (FObj P) y‖ ^ 2 ≤
      3 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * ‖hs - hkD‖ ^ 2 +
        3 * P.Ωf ^ 2 * errR P D αstep βstep h0 y0 k D := by
    rw [hhat_eq, hgrad_eq, hsplit]
    have h3 := norm_add3_sq_le (gradY P.f hkD y - gradY P.f hs y)
      ((RkD - Rs)ᵀ.toEuclideanLin (gradH P.f hkD y))
      (Rsᵀ.toEuclideanLin (gradH P.f hkD y - gradH P.f hs y))
    linarith [hterm1, hterm2, hterm3]
  have hk_tilde : αstep k ≤ P.tildeAlpha :=
    hk_le.trans (P.barAlpha_def ▸ min_le_left _ _)
  have herrH := errH_le P D αstep βstep hy0 hh0 hα0 hα1 hk_pos hk_tilde D
  have hnorm_errH : ‖hs - hkD‖ ^ 2 ≤
      2 * (1 - P.η * αstep k) ^ D * errH P D αstep βstep h0 y0 k 0 := by
    dsimp only [hs, hkD, y]
    linarith [herrH.1, herrH.2]
  have herrR := errR_le P D αstep βstep hy0 hh0 hα0 hα1 hk_pos hk_le hD
  have hC1_mul : 3 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * ‖hs - hkD‖ ^ 2 ≤
      6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * (1 - P.η * αstep k) ^ D *
        errH P D αstep βstep h0 y0 k 0 := by
    have h := mul_le_mul_of_nonneg_left hnorm_errH (by positivity :
      0 ≤ 3 * P.Lf ^ 2 * (1 + P.C0Const ^ 2))
    linarith
  have hC2_mul : 3 * P.Ωf ^ 2 * errR P D αstep βstep h0 y0 k D ≤
      3 * P.Ωf ^ 2 * lambdaRate P (αstep k) ^ D *
        (Gamma1Const P (αstep k) + Gamma2Const P (αstep k) * errH P D αstep βstep h0 y0 k 0) :=
    (mul_le_mul_of_nonneg_left herrR (by positivity : 0 ≤ 3 * P.Ωf ^ 2)).trans_eq (by ring)
  rw [C1DConst_def, C2DConst_def]
  linarith

end Lemma8GradientError

section NormalConeMultiplier

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Normal-cone multiplier `z^{k+1} = β_k^{-1} (y^k - y^{k+1}) - ∇̂F(y^k)` associated with
the Algorithm 1 projected gradient update `y^{k+1} = Π_𝒞(y^k - β_k ∇̂F(y^k))`. -/
noncomputable def zNormal (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) : UpperSpace α :=
  (βstep k)⁻¹ •
      (algoY P D αstep βstep h0 y0 k - algoY P D αstep βstep h0 y0 (k + 1)) -
    algoGradHat P D αstep βstep h0 y0 k

/-- Definitional unfolding of `zNormal`. -/
theorem zNormal_def (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) :
    zNormal P D αstep βstep h0 y0 k =
      (βstep k)⁻¹ •
          (algoY P D αstep βstep h0 y0 k - algoY P D αstep βstep h0 y0 (k + 1)) -
        algoGradHat P D αstep βstep h0 y0 k := (rfl)

/-- Membership of `zNormal` in the normal cone `N_𝒞(y^{k+1})` when `0 < β_k`. -/
theorem zNormal_mem_normalCone (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) (hβ : 0 < βstep k) :
    zNormal P D αstep βstep h0 y0 k ∈
      Optimization.normalCone P.C (algoY P D αstep βstep h0 y0 (k + 1)) := by
  set yk := algoY P D αstep βstep h0 y0 k
  set yk1 := algoY P D αstep βstep h0 y0 (k + 1)
  set gk := algoGradHat P D αstep βstep h0 y0 k
  have hyk1_eq : yk1 = Optimization.metricProj P.C (yk - βstep k • gk) :=
    algoY_succ P D αstep βstep h0 y0 k
  have hyk1_mem : yk1 ∈ P.C := by
    rw [hyk1_eq]
    exact Optimization.metricProj_mem P.hC_nonempty P.hC_closed P.hC_convex _
  have hcone_raw : (yk - βstep k • gk) - yk1 ∈ Optimization.normalCone P.C yk1 := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hyk1_mem, fun y' hy' ↦ ?_⟩
    rw [hyk1_eq]
    exact Optimization.inner_sub_metricProj_le_zero P.hC_nonempty P.hC_closed P.hC_convex _ hy'
  have hscaled := Optimization.smul_mem_normalCone (inv_nonneg.mpr hβ.le) hcone_raw
  have heq : (βstep k)⁻¹ • ((yk - βstep k • gk) - yk1) =
      zNormal P D αstep βstep h0 y0 k := by
    rw [show (yk - βstep k • gk) - yk1 = (yk - yk1) - βstep k • gk by abel, smul_sub,
      smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, zNormal_def]
  rwa [heq] at hscaled

/-- Projected-step decomposition `y^{k+1} - y^k = -β_k (∇̂F(y^k) + z^{k+1})`. -/
theorem algoY_succ_sub_algoY (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) (hβ : βstep k ≠ 0) :
    algoY P D αstep βstep h0 y0 (k + 1) - algoY P D αstep βstep h0 y0 k =
      -(βstep k) •
        (algoGradHat P D αstep βstep h0 y0 k + zNormal P D αstep βstep h0 y0 k) := by
  rw [zNormal_def]
  set yk := algoY P D αstep βstep h0 y0 k
  set yk1 := algoY P D αstep βstep h0 y0 (k + 1)
  set gk := algoGradHat P D αstep βstep h0 y0 k
  have hadd : gk + ((βstep k)⁻¹ • (yk - yk1) - gk) = (βstep k)⁻¹ • (yk - yk1) := by abel
  rw [hadd, neg_smul, smul_smul, mul_inv_cancel₀ hβ, one_smul, neg_sub]

/-- In the unconstrained case `𝒞 = Set.univ`, the normal-cone multiplier `z^{k+1}` vanishes. -/
theorem zNormal_eq_zero_of_C_eq_univ (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k : ℕ) (hC : P.C = Set.univ)
    (hβ : 0 < βstep k) : zNormal P D αstep βstep h0 y0 k = 0 := by
  set z := zNormal P D αstep βstep h0 y0 k
  have hz := zNormal_mem_normalCone P D αstep βstep h0 y0 k hβ
  rw [hC, Optimization.mem_normalCone_iff] at hz
  have hle := hz.2 (algoY P D αstep βstep h0 y0 (k + 1) + z) (Set.mem_univ _)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

end NormalConeMultiplier

section HorizonConstants

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Inner-loop contraction fraction `γ = 1 - (1 - η α_k)^D` (Lemma 9). -/
noncomputable def gammaConst (P : ProblemData ι β α) (αk : ℝ) (D : ℕ) : ℝ :=
  1 - (1 - P.η * αk) ^ D

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def (P : ProblemData ι β α) (αk : ℝ) (D : ℕ) :
    gammaConst P αk D = 1 - (1 - P.η * αk) ^ D := (rfl)

/-- Minimum inner-loop horizon `D^0` ensuring `D ≥ T_k^0`, `γ ≥ 4/9`, and `C_2^D ≤ 1/2`
(Lemma 9). -/
noncomputable def D0Nat (P : ProblemData ι β α) (αk : ℝ) : ℕ :=
  max (T0Nat P αk)
    (max (Nat.ceil (Real.log (9 / 5) / (P.η * αk)))
      (Nat.ceil (Real.log (2 * (6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) +
        3 * P.Ωf ^ 2 * Gamma2Const P αk)) / (P.η * αk / 2))))

/-- Definitional unfolding of `D0Nat`. -/
theorem D0Nat_def (P : ProblemData ι β α) (αk : ℝ) :
    D0Nat P αk = max (T0Nat P αk)
      (max (Nat.ceil (Real.log (9 / 5) / (P.η * αk)))
        (Nat.ceil (Real.log (2 * (6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) +
          3 * P.Ωf ^ 2 * Gamma2Const P αk)) / (P.η * αk / 2)))) := (rfl)

/-- Horizon lower bound `T^0 ≤ D` when `D^0 ≤ D`. -/
theorem T0Nat_le_of_D0Nat_le (P : ProblemData ι β α) {αk : ℝ} {D : ℕ}
    (hD : D0Nat P αk ≤ D) : T0Nat P αk ≤ D :=
  le_trans (le_max_left _ _) hD

/-- Contraction margin `4 / 9 ≤ γ` whenever `0 < α_k ≤ ᾱ` and `D^0 ≤ D`. -/
theorem four_ninths_le_gammaConst (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P αk ≤ D) :
    4 / 9 ≤ gammaConst P αk D := by
  have h1 : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hηα_pos : 0 < P.η * αk := mul_pos P.hη_pos hα_pos
  have hceil_le : Nat.ceil (Real.log (9 / 5) / (P.η * αk)) ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (D0Nat_def P αk ▸ hD)
  have hreal_le : Real.log (9 / 5) / (P.η * αk) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hlog_le : Real.log (9 / 5) ≤ (P.η * αk) * (D : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hreal_le hηα_pos.le
    rwa [mul_div_cancel₀ _ hηα_pos.ne'] at hmul
  have hexp_le : (1 - P.η * αk) ^ D ≤ Real.exp (-(P.η * αk) * (D : ℝ)) := by
    have hadd : 1 - P.η * αk ≤ Real.exp (-(P.η * αk)) := by
      linarith [Real.add_one_le_exp (-(P.η * αk))]
    calc (1 - P.η * αk) ^ D
        ≤ (Real.exp (-(P.η * αk))) ^ D := pow_le_pow_left₀ h1.le hadd D
      _ = Real.exp ((D : ℝ) * -(P.η * αk)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(P.η * αk) * (D : ℝ)) := by ring_nf
  have hexp_59 : Real.exp (-(P.η * αk) * (D : ℝ)) ≤ 5 / 9 := by
    have hneg : -(P.η * αk) * (D : ℝ) ≤ Real.log (5 / 9) := by
      rw [show (5 / 9 : ℝ) = (9 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (by norm_num))
  rw [gammaConst_def]
  linarith

/-- Strict upper bound `γ < 1` for `α_k ≤ ᾱ`. -/
theorem gammaConst_lt_one (P : ProblemData ι β α) {αk : ℝ} (hα_le : αk ≤ P.barAlpha)
    (D : ℕ) : gammaConst P αk D < 1 := by
  have h1 : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  rw [gammaConst_def]
  linarith [pow_pos h1 D]

/-- Strict positivity `0 < γ` whenever `0 < α_k ≤ ᾱ` and `D^0 ≤ D`. -/
theorem gammaConst_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P αk ≤ D) :
    0 < gammaConst P αk D :=
  lt_of_lt_of_le (by norm_num) (four_ninths_le_gammaConst P hα_pos hα_le hD)

/-- Upper bound `C_2^D ≤ 1 / 2` whenever `0 < α_k ≤ ᾱ` and `D^0 ≤ D`. -/
theorem C2DConst_le_half (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P αk ≤ D) :
    C2DConst P D αk ≤ 1 / 2 := by
  have h1 : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hlam_pos : 0 < lambdaRate P αk := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hηα_pos : 0 < P.η * αk := mul_pos P.hη_pos hα_pos
  have h1_le_lam : 1 - P.η * αk ≤ lambdaRate P αk := by
    rw [lambdaRate_def]
    linarith
  have hpow_le : (1 - P.η * αk) ^ D ≤ lambdaRate P αk ^ D :=
    pow_le_pow_left₀ h1.le h1_le_lam D
  set A : ℝ := 6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) + 3 * P.Ωf ^ 2 * Gamma2Const P αk
  have hLf : 0 < P.Lf := P.hLf_pos
  have hΩf : 0 ≤ P.Ωf := P.hΩf_nonneg
  have hG2 : 0 < Gamma2Const P αk := Gamma2Const_pos P hα_pos hα_le
  have hA_pos : 0 < A := by
    dsimp only [A]
    have h1' : 0 < 6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) := by positivity
    have h2' : 0 ≤ 3 * P.Ωf ^ 2 * Gamma2Const P αk := by positivity
    linarith
  have hC2_le : C2DConst P D αk ≤ A * lambdaRate P αk ^ D := by
    rw [C2DConst_def]
    have hfirst : 6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * (1 - P.η * αk) ^ D ≤
        6 * P.Lf ^ 2 * (1 + P.C0Const ^ 2) * lambdaRate P αk ^ D :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    dsimp only [A]
    linarith
  have hlam_exp : lambdaRate P αk ^ D ≤ Real.exp (-(P.η * αk / 2) * (D : ℝ)) := by
    have hadd : lambdaRate P αk ≤ Real.exp (-(P.η * αk / 2)) := by
      rw [lambdaRate_def]
      linarith [Real.add_one_le_exp (-(P.η * αk / 2))]
    calc lambdaRate P αk ^ D
        ≤ (Real.exp (-(P.η * αk / 2))) ^ D := pow_le_pow_left₀ hlam_pos.le hadd D
      _ = Real.exp ((D : ℝ) * -(P.η * αk / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(P.η * αk / 2) * (D : ℝ)) := by ring_nf
  have hceil_le : Nat.ceil (Real.log (2 * A) / (P.η * αk / 2)) ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (D0Nat_def P αk ▸ hD)
  have hreal_le : Real.log (2 * A) / (P.η * αk / 2) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hhalf_pos : 0 < P.η * αk / 2 := half_pos hηα_pos
  have hlog_le : Real.log (2 * A) ≤ (P.η * αk / 2) * (D : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hreal_le hhalf_pos.le
    rwa [mul_div_cancel₀ _ hhalf_pos.ne'] at hmul
  have hexp_le : Real.exp (-(P.η * αk / 2) * (D : ℝ)) ≤ 1 / (2 * A) := by
    have hneg : -(P.η * αk / 2) * (D : ℝ) ≤ Real.log ((2 * A)⁻¹) := by
      rw [Real.log_inv]
      linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq
      (by rw [Real.exp_log (inv_pos.mpr (mul_pos two_pos hA_pos)), one_div])
  calc C2DConst P D αk
      ≤ A * lambdaRate P αk ^ D := hC2_le
    _ ≤ A * Real.exp (-(P.η * αk / 2) * (D : ℝ)) := mul_le_mul_of_nonneg_left hlam_exp hA_pos.le
    _ ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left hexp_le hA_pos.le
    _ = 1 / 2 := by field_simp [hA_pos.ne']

end HorizonConstants

section OuterLoopConvergence

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma unroll_const_outer_rec (e w : ℕ → ℝ) {r C1 : ℝ} (hr0 : 0 ≤ r)
    (hstep : ∀ k, e (k + 1) ≤ r * e k + (1 - r) * (C1 + w k)) (k : ℕ) :
    e k ≤ r ^ k * e 0 + C1 * (1 - r ^ k) +
      (1 - r) * ∑ ℓ ∈ Finset.range k, r ^ (k - 1 - ℓ) * w ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs := hstep k
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have hsum : r * ∑ ℓ ∈ Finset.range k, r ^ (k - 1 - ℓ) * w ℓ + w k =
          ∑ ℓ ∈ Finset.range (k + 1), r ^ (k + 1 - 1 - ℓ) * w ℓ := by
        rw [Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
          one_mul]
        congr 1
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓk : ℓ < k := Finset.mem_range.mp hℓ
        have hexp : k - 1 - ℓ + 1 = k - ℓ := by omega
        calc r * (r ^ (k - 1 - ℓ) * w ℓ)
            = (r ^ (k - 1 - ℓ) * r) * w ℓ := by ring
          _ = r ^ (k - 1 - ℓ + 1) * w ℓ := by rw [← pow_succ]
          _ = r ^ (k - ℓ) * w ℓ := by rw [hexp]
      calc e (k + 1)
          ≤ r * e k + (1 - r) * (C1 + w k) := hs
        _ ≤ r * (r ^ k * e 0 + C1 * (1 - r ^ k) +
              (1 - r) * ∑ ℓ ∈ Finset.range k, r ^ (k - 1 - ℓ) * w ℓ) +
              (1 - r) * (C1 + w k) := add_le_add hmul le_rfl
        _ = r ^ (k + 1) * e 0 + C1 * (1 - r ^ (k + 1)) +
              (1 - r) * (r * ∑ ℓ ∈ Finset.range k, r ^ (k - 1 - ℓ) * w ℓ + w k) := by
            rw [pow_succ' r k]; ring
        _ = r ^ (k + 1) * e 0 + C1 * (1 - r ^ (k + 1)) +
              (1 - r) * ∑ ℓ ∈ Finset.range (k + 1), r ^ (k + 1 - 1 - ℓ) * w ℓ := by
            rw [hsum]

private lemma outer_step_coeff_bounds {γ ν C0 C2D βk : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hν_pos : 0 < ν) (hC0_pos : 0 < C0)
    (hC2D_nn : 0 ≤ C2D) (hC2D_half : C2D ≤ 1 / 2) (hβ_nn : 0 ≤ βk)
    (hβ_le : βk ≤ ν * γ / (3 * Real.sqrt 2 * C0)) :
    let φ : ℝ := (1 - γ / 2) / (γ / 4)
    let κ : ℝ := (1 + φ) * C0 ^ 2 * βk ^ 2 / ν ^ 2
    0 < φ ∧ ((1 + φ) / φ) * (1 - γ + κ * C2D) ≤ 1 - γ / 4 ∧ ((1 + φ) / φ) * κ ≤ γ / 4 := by
  intro φ κ
  have h1γ2_pos : 0 < 1 - γ / 2 := by linarith only [hγ_lt1]
  have h1γ4_pos : 0 < 1 - γ / 4 := by linarith only [hγ_lt1]
  have hφ_pos : 0 < φ := div_pos h1γ2_pos (by positivity)
  have h1φ_pos : 0 < 1 + φ := by positivity
  have hβ_sq : C0 ^ 2 * βk ^ 2 / ν ^ 2 ≤ γ ^ 2 / 18 := by
    have hmul : 3 * Real.sqrt 2 * C0 * βk ≤ ν * γ := by
      have hden_pos : 0 < 3 * Real.sqrt 2 * C0 := by positivity
      rw [mul_comm]
      exact (le_div_iff₀ hden_pos).mp hβ_le
    have hsq : (3 * Real.sqrt 2 * C0 * βk) ^ 2 ≤ (ν * γ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hsq
    rw [div_le_div_iff₀ (sq_pos_of_pos hν_pos) (by norm_num)]
    linarith only [hsq]
  have h1φ_eq : 1 + φ = (1 - γ / 4) / (γ / 4) := by
    dsimp only [φ]
    field_simp [hγ_pos.ne']
    ring
  have hratio_eq : (1 + φ) / φ = (1 - γ / 4) / (1 - γ / 2) := by
    rw [h1φ_eq]
    dsimp only [φ]
    field_simp [hγ_pos.ne', h1γ2_pos.ne']
  have hκ_raw : κ ≤ ((1 - γ / 4) / (γ / 4)) * (γ ^ 2 / 18) := by
    rw [← h1φ_eq]
    dsimp only [κ]
    exact (mul_le_mul_of_nonneg_left hβ_sq h1φ_pos.le).trans_eq' (by ring)
  have hκ_simp : κ ≤ (1 - γ / 4) * γ / (9 / 2) := by
    refine hκ_raw.trans_eq ?_
    field_simp [hγ_pos.ne']
    ring
  have hκC2_le : κ * C2D ≤ γ / 2 := by
    have h1γ4_le1 : 1 - γ / 4 ≤ 1 := by linarith only [hγ_pos]
    calc κ * C2D
        ≤ ((1 - γ / 4) * γ / (9 / 2)) * (1 / 2) :=
          mul_le_mul hκ_simp hC2D_half hC2D_nn
            (div_nonneg (mul_nonneg h1γ4_pos.le hγ_pos.le) (by norm_num))
      _ ≤ (1 * γ / (9 / 2)) * (1 / 2) := by gcongr
      _ ≤ γ / 2 := by linarith only [hγ_pos]
  have hcoeff1 : ((1 + φ) / φ) * (1 - γ + κ * C2D) ≤ 1 - γ / 4 := by
    rw [hratio_eq]
    have h1 : ((1 - γ / 4) / (1 - γ / 2)) * (1 - γ + κ * C2D) ≤
        ((1 - γ / 4) / (1 - γ / 2)) * (1 - γ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκC2_le])
        (div_pos h1γ4_pos h1γ2_pos).le
    rwa [div_mul_cancel₀ _ h1γ2_pos.ne'] at h1
  have h98 : (1 - γ / 4) ^ 2 / (1 - γ / 2) < 9 / 8 := by
    rw [div_lt_iff₀ h1γ2_pos]
    have hid : (9 / 8 : ℝ) * (1 - γ / 2) - (1 - γ / 4) ^ 2 = (1 - γ) * (2 + γ) / 16 := by ring
    have hpos : 0 < (1 - γ) * (2 + γ) / 16 := by
      have h1 : 0 < 1 - γ := sub_pos.mpr hγ_lt1
      have h2 : 0 < 2 + γ := by linarith only [hγ_pos]
      positivity
    linarith only [hid, hpos]
  have hcoeff2 : ((1 + φ) / φ) * κ ≤ γ / 4 := by
    rw [hratio_eq]
    have hmul : ((1 - γ / 4) / (1 - γ / 2)) * κ ≤
        ((1 - γ / 4) / (1 - γ / 2)) * (((1 - γ / 4) / (γ / 4)) * (γ ^ 2 / 18)) :=
      mul_le_mul_of_nonneg_left hκ_raw (div_pos h1γ4_pos h1γ2_pos).le
    have hid : ((1 - γ / 4) / (1 - γ / 2)) * (((1 - γ / 4) / (γ / 4)) * (γ ^ 2 / 18)) =
        ((1 - γ / 4) ^ 2 / (1 - γ / 2)) * (2 * γ / 9) := by
      field_simp [hγ_pos.ne', h1γ2_pos.ne']; ring
    have hlt : ((1 - γ / 4) ^ 2 / (1 - γ / 2)) * (2 * γ / 9) ≤ (9 / 8) * (2 * γ / 9) :=
      mul_le_mul_of_nonneg_right h98.le (by positivity)
    linarith only [hmul, hid, hlt]
  exact ⟨hφ_pos, hcoeff1, hcoeff2⟩

/-- One-step outer recurrence for the lower-level warm-start error `ε_h^{k,0}` under constant
inner step size `aStep` (Appendix A, proof of Lemma 9). -/
theorem errH_zero_outer_step_le (P : ProblemData ι β α) {aStep : ℝ} (ha_pos : 0 < aStep)
    (ha_le : aStep ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P aStep ≤ D)
    (βstep : ℕ → ℝ) {k : ℕ} (hβ_pos : 0 < βstep k)
    (hβ_le : βstep k ≤
      nuMin ι β P.Ωg P.η * gammaConst P aStep D / (3 * Real.sqrt 2 * P.C0Const))
    {h0 : LowerSpace ι β} {y0 : UpperSpace α}
    (hy0 : y0 ∈ P.C) (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) :
    errH P D (fun _ ↦ aStep) βstep h0 y0 (k + 1) 0 ≤
      (1 - gammaConst P aStep D / 4) * errH P D (fun _ ↦ aStep) βstep h0 y0 k 0 +
        (gammaConst P aStep D / 4) * (C1DConst P D aStep +
          ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 k) +
            zNormal P D (fun _ ↦ aStep) βstep h0 y0 k‖ ^ 2) := by
  set αstep : ℕ → ℝ := fun _ ↦ aStep
  have hα_lmi : aStep ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)) := ha_le.trans P.barAlpha_le_lmi_bound
  have hα1 : P.η * aStep ≤ 1 := (eta_mul_le_half P hα_lmi).trans (by norm_num)
  have hα_tilde : aStep ≤ P.tildeAlpha := ha_le.trans (P.barAlpha_def ▸ min_le_left _ _)
  have hα0_all : ∀ j : ℕ, 0 ≤ αstep j := fun _ ↦ ha_pos.le
  have hα1_all : ∀ j : ℕ, P.η * αstep j ≤ 1 := fun _ ↦ hα1
  set γ : ℝ := gammaConst P aStep D
  set ν : ℝ := nuMin ι β P.Ωg P.η
  set C0 : ℝ := P.C0Const
  set C1D : ℝ := C1DConst P D aStep
  set C2D : ℝ := C2DConst P D aStep
  have hγ_pos : 0 < γ := gammaConst_pos P ha_pos ha_le hD
  have hγ_lt1 : γ < 1 := gammaConst_lt_one P ha_le D
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hC0_pos : 0 < C0 := P.C0Const_pos
  have hC2D_nn : 0 ≤ C2D := (C2DConst_pos P D ha_pos ha_le).le
  have hC2D_half : C2D ≤ 1 / 2 := C2DConst_le_half P ha_pos ha_le hD
  set yk := algoY P D αstep βstep h0 y0 k
  set yk1 := algoY P D αstep βstep h0 y0 (k + 1)
  set hks := hStar P yk
  set hk1s := hStar P yk1
  set hkD := algoH P D αstep βstep h0 y0 k D
  have hyk_C : yk ∈ P.C := algoY_mem_C P D αstep βstep h0 hy0 k
  have hyk1_C : yk1 ∈ P.C := algoY_mem_C P D αstep βstep h0 hy0 (k + 1)
  have hhks_int : hks ∈ interiorSimplexProd ι β P.Ωg P.η :=
    hStar_mem_interiorSimplexProd P hyk_C
  have hhk1s_int : hk1s ∈ interiorSimplexProd ι β P.Ωg P.η :=
    hStar_mem_interiorSimplexProd P hyk1_C
  have hhkD_int : hkD ∈ interiorSimplexProd ι β P.Ωg P.η :=
    algoH_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0_all hα1_all k D
  have hhks_simp : hks ∈ simplexProd ι β := hStar_mem_simplexProd P yk
  have hhk1s_pos : hk1s ∈ posSimplexProd ι β :=
    nuMinSimplexProd_subset_posSimplexProd hν_pos
      (by rw [← interiorSimplexProd_def]; exact hhk1s_int)
  have hhkD_pos : hkD ∈ posSimplexProd ι β :=
    nuMinSimplexProd_subset_posSimplexProd hν_pos
      (by rw [← interiorSimplexProd_def]; exact hhkD_int)
  have h3pt := klDivProd_three_point hhks_simp hhk1s_pos hhkD_pos
  have hpinsker1 : (1 / 2 : ℝ) * ‖hks - hk1s‖ ^ 2 ≤ klDivProd hks hk1s :=
    half_norm_sq_le_klDivProd hhks_simp hhk1s_pos
  have hhk1s_simp : hk1s ∈ simplexProd ι β := hStar_mem_simplexProd P yk1
  have hpinsker2 : (1 / 2 : ℝ) * ‖hk1s - hkD‖ ^ 2 ≤ klDivProd hk1s hkD :=
    half_norm_sq_le_klDivProd hhk1s_simp hhkD_pos
  have hlog_lip : ‖gradLog hk1s - gradLog hkD‖ ≤ (1 / ν) * ‖hk1s - hkD‖ :=
    gradLog_lipschitzOn_interiorSimplexProd hhk1s_int hhkD_int
  have hinner_bnd : ⟪gradLog hk1s - gradLog hkD, hk1s - hks⟫_ℝ ≤
      ‖hk1s - hkD‖ * ((1 / ν) * ‖hk1s - hks‖) := by
    have hcs := real_inner_le_norm (gradLog hk1s - gradLog hkD) (hk1s - hks)
    have hmul := mul_le_mul_of_nonneg_right hlog_lip (norm_nonneg (hk1s - hks))
    exact hcs.trans (hmul.trans_eq (by ring))
  have hkl_diff : klDivProd hk1s hkD - klDivProd hks hkD ≤
      -(1 / 2 : ℝ) * ‖hk1s - hks‖ ^ 2 + ‖hk1s - hkD‖ * ((1 / ν) * ‖hk1s - hks‖) := by
    have hsub : ⟪gradLog hk1s - gradLog hkD, hks - hk1s⟫_ℝ =
        -⟪gradLog hk1s - gradLog hkD, hk1s - hks⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hnorm_rev : ‖hks - hk1s‖ ^ 2 = ‖hk1s - hks‖ ^ 2 := by rw [norm_sub_rev]
    linarith only [h3pt, hpinsker1, hinner_bnd, hsub, hnorm_rev]
  obtain ⟨hφ_pos, hcoeff1, hcoeff2⟩ := outer_step_coeff_bounds hγ_pos hγ_lt1 hν_pos hC0_pos
    hC2D_nn hC2D_half hβ_pos.le hβ_le
  set φ : ℝ := (1 - γ / 2) / (γ / 4)
  have h1φ_pos : 0 < 1 + φ := by linarith only [hφ_pos]
  have hyoung : ‖hk1s - hkD‖ * ((1 / ν) * ‖hk1s - hks‖) ≤
      (1 / (2 * (1 + φ))) * ‖hk1s - hkD‖ ^ 2 + ((1 + φ) / 2) * ((1 / ν) * ‖hk1s - hks‖) ^ 2 := by
    have hsq : 0 ≤ (‖hk1s - hkD‖ - (1 + φ) * ((1 / ν) * ‖hk1s - hks‖)) ^ 2 / (2 * (1 + φ)) := by
      positivity
    have hid : (‖hk1s - hkD‖ - (1 + φ) * ((1 / ν) * ‖hk1s - hks‖)) ^ 2 / (2 * (1 + φ)) =
        (1 / (2 * (1 + φ))) * ‖hk1s - hkD‖ ^ 2 +
          ((1 + φ) / 2) * ((1 / ν) * ‖hk1s - hks‖) ^ 2 -
          ‖hk1s - hkD‖ * ((1 / ν) * ‖hk1s - hks‖) := by
      field_simp [h1φ_pos.ne']; ring
    linarith only [hsq, hid]
  have hpinsker2' :
      (1 / (2 * (1 + φ))) * ‖hk1s - hkD‖ ^ 2 ≤ (1 / (1 + φ)) * klDivProd hk1s hkD := by
    have h := mul_le_mul_of_nonneg_left hpinsker2 (one_div_nonneg.mpr h1φ_pos.le)
    refine le_of_eq_of_le ?_ h
    field_simp [h1φ_pos.ne']
  have hsq_drop : -(1 / 2 : ℝ) * ‖hk1s - hks‖ ^ 2 +
      ((1 + φ) / 2) * ((1 / ν) * ‖hk1s - hks‖) ^ 2 ≤
      ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖hk1s - hks‖ ^ 2 := by positivity
    have heq : ((1 + φ) / 2) * ((1 / ν) * ‖hk1s - hks‖) ^ 2 =
        ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2 := by ring
    linarith only [hnn, heq]
  have hrearr : (φ / (1 + φ)) * klDivProd hk1s hkD ≤
      klDivProd hks hkD + ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2 := by
    have h1 : klDivProd hk1s hkD - (1 / (1 + φ)) * klDivProd hk1s hkD ≤
        klDivProd hks hkD + ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2 := by
      linarith only [hkl_diff, hyoung, hpinsker2', hsq_drop]
    have hid : klDivProd hk1s hkD - (1 / (1 + φ)) * klDivProd hk1s hkD =
        (φ / (1 + φ)) * klDivProd hk1s hkD := by
      field_simp [h1φ_pos.ne']; ring
    rwa [hid] at h1
  have hscaled : klDivProd hk1s hkD ≤
      ((1 + φ) / φ) * (klDivProd hks hkD + ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hrearr (div_pos h1φ_pos hφ_pos).le
    have hid : ((1 + φ) / φ) * ((φ / (1 + φ)) * klDivProd hk1s hkD) = klDivProd hk1s hkD := by
      field_simp [h1φ_pos.ne', hφ_pos.ne']
    rwa [hid] at hmul
  have hlip_h : ‖hk1s - hks‖ ^ 2 ≤ C0 ^ 2 * ‖yk1 - yk‖ ^ 2 := by
    have h1 : ‖hk1s - hks‖ ≤ C0 * ‖yk1 - yk‖ := norm_hStar_sub_le P hyk1_C hyk_C
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
  set ghat := algoGradHat P D αstep βstep h0 y0 k
  set g := gradient (FObj P) yk
  set z := zNormal P D αstep βstep h0 y0 k
  have hy_step : ‖yk1 - yk‖ ^ 2 ≤ 2 * βstep k ^ 2 * (‖ghat - g‖ ^ 2 + ‖g + z‖ ^ 2) := by
    rw [algoY_succ_sub_algoY P D αstep βstep h0 y0 k hβ_pos.ne']
    have hnorm : ‖-(βstep k) • (ghat + z)‖ = βstep k * ‖ghat + z‖ := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le]
    have hsplit_g : ‖ghat + z‖ ^ 2 ≤ 2 * ‖ghat - g‖ ^ 2 + 2 * ‖g + z‖ ^ 2 := by
      have htri : ‖ghat + z‖ ≤ ‖ghat - g‖ + ‖g + z‖ := by
        rw [show ghat + z = (ghat - g) + (g + z) by abel]
        exact norm_add_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖ghat - g‖ - ‖g + z‖)]
    calc ‖-(βstep k) • (ghat + z)‖ ^ 2
        = βstep k ^ 2 * ‖ghat + z‖ ^ 2 := by rw [hnorm, mul_pow]
      _ ≤ βstep k ^ 2 * (2 * ‖ghat - g‖ ^ 2 + 2 * ‖g + z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit_g (sq_nonneg _)
      _ = 2 * βstep k ^ 2 * (‖ghat - g‖ ^ 2 + ‖g + z‖ ^ 2) := by ring
  have hL15 : ‖ghat - g‖ ^ 2 ≤ C1D + C2D * errH P D αstep βstep h0 y0 k 0 :=
    norm_sq_algoGradHat_sub_gradient_le P αstep βstep hy0 hh0 hα0_all hα1_all
      (k := k) ha_pos ha_le (T0Nat_le_of_D0Nat_le P hD)
  have hL10 : klDivProd hks hkD ≤ (1 - γ) * errH P D αstep βstep h0 y0 k 0 := by
    have h := (errH_le P D αstep βstep hy0 hh0 hα0_all hα1_all (k := k) ha_pos hα_tilde D).2
    rw [errH_def] at h
    refine h.trans_eq ?_
    change errH P D αstep βstep h0 y0 k 0 * (1 - P.η * aStep) ^ D =
      (1 - gammaConst P aStep D) * errH P D αstep βstep h0 y0 k 0
    rw [gammaConst_def]
    ring
  set κ : ℝ := (1 + φ) * C0 ^ 2 * βstep k ^ 2 / ν ^ 2
  have hκ_nn : 0 ≤ κ := by positivity
  have hstep_comb : klDivProd hk1s hkD ≤
      ((1 + φ) / φ) * ((1 - γ + κ * C2D) * errH P D αstep βstep h0 y0 k 0 +
        κ * (C1D + ‖g + z‖ ^ 2)) := by
    have h1 : ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2 ≤
        κ * (C1D + C2D * errH P D αstep βstep h0 y0 k 0 + ‖g + z‖ ^ 2) := by
      calc ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2
          ≤ ((1 + φ) / (2 * ν ^ 2)) *
              (C0 ^ 2 * (2 * βstep k ^ 2 * (‖ghat - g‖ ^ 2 + ‖g + z‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (hlip_h.trans (mul_le_mul_of_nonneg_left hy_step (sq_nonneg C0))) (by positivity)
        _ = κ * (‖ghat - g‖ ^ 2 + ‖g + z‖ ^ 2) := by dsimp only [κ]; ring
        _ ≤ κ * (C1D + C2D * errH P D αstep βstep h0 y0 k 0 + ‖g + z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hL15 le_rfl) hκ_nn
    have h2 : klDivProd hks hkD + ((1 + φ) / (2 * ν ^ 2)) * ‖hk1s - hks‖ ^ 2 ≤
        (1 - γ + κ * C2D) * errH P D αstep βstep h0 y0 k 0 + κ * (C1D + ‖g + z‖ ^ 2) := by
      linarith only [hL10, h1]
    exact hscaled.trans (mul_le_mul_of_nonneg_left h2 (div_pos h1φ_pos hφ_pos).le)
  have he_nn : 0 ≤ errH P D αstep βstep h0 y0 k 0 := by
    rw [errH_def, algoH_zero]
    exact klDivProd_nonneg hhks_simp
      (nuMinSimplexProd_subset_posSimplexProd hν_pos (by
        rw [← interiorSimplexProd_def]
        exact algoH0_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0_all hα1_all k))
  have hw_nn : 0 ≤ C1D + ‖g + z‖ ^ 2 :=
    add_nonneg (C1DConst_nonneg P D ha_pos ha_le) (sq_nonneg _)
  have hfinal : klDivProd hk1s hkD ≤
      (1 - γ / 4) * errH P D αstep βstep h0 y0 k 0 + (γ / 4) * (C1D + ‖g + z‖ ^ 2) := by
    calc klDivProd hk1s hkD
        ≤ ((1 + φ) / φ) * (1 - γ + κ * C2D) * errH P D αstep βstep h0 y0 k 0 +
            ((1 + φ) / φ) * κ * (C1D + ‖g + z‖ ^ 2) :=
          hstep_comb.trans_eq (by ring)
      _ ≤ (1 - γ / 4) * errH P D αstep βstep h0 y0 k 0 + (γ / 4) * (C1D + ‖g + z‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff1 he_nn)
            (mul_le_mul_of_nonneg_right hcoeff2 hw_nn)
  simpa only [errH_def, algoH_zero, algoH0_succ] using hfinal

/-- **Sharp Lemma 9 (`lemma:Convg_wrt-k`)**: unrolled outer-loop bound on `ε_h^{k,0}` for
constant inner step size `0 < aStep ≤ ᾱ`, `D ≥ D^0`, and `0 < β_j ≤ ν^{min} γ / (3√2 C₀)`,
with the sharp geometric sum coefficient `1 - (1 - γ/4)^k` on `C_1^D`. -/
theorem errH_zero_outer_le (P : ProblemData ι β α) {aStep : ℝ} (ha_pos : 0 < aStep)
    (ha_le : aStep ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P aStep ≤ D)
    (βstep : ℕ → ℝ) (hβ_pos : ∀ j, 0 < βstep j)
    (hβ_le : ∀ j, βstep j ≤
      nuMin ι β P.Ωg P.η * gammaConst P aStep D / (3 * Real.sqrt 2 * P.C0Const))
    {h0 : LowerSpace ι β} {y0 : UpperSpace α}
    (hy0 : y0 ∈ P.C) (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (k : ℕ) :
    errH P D (fun _ ↦ aStep) βstep h0 y0 k 0 ≤
      (1 - gammaConst P aStep D / 4) ^ k * errH P D (fun _ ↦ aStep) βstep h0 y0 0 0 +
        C1DConst P D aStep * (1 - (1 - gammaConst P aStep D / 4) ^ k) +
        (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
          (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
            ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 ℓ) +
              zNormal P D (fun _ ↦ aStep) βstep h0 y0 ℓ‖ ^ 2 := by
  have hγ_lt1 : gammaConst P aStep D < 1 := gammaConst_lt_one P ha_le D
  have hr0 : 0 ≤ 1 - gammaConst P aStep D / 4 := by linarith only [hγ_lt1]
  have h1r : 1 - (1 - gammaConst P aStep D / 4) = gammaConst P aStep D / 4 := by ring
  have hstep : ∀ j, errH P D (fun _ ↦ aStep) βstep h0 y0 (j + 1) 0 ≤
      (1 - gammaConst P aStep D / 4) * errH P D (fun _ ↦ aStep) βstep h0 y0 j 0 +
        (1 - (1 - gammaConst P aStep D / 4)) * (C1DConst P D aStep +
          ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 j) +
            zNormal P D (fun _ ↦ aStep) βstep h0 y0 j‖ ^ 2) := fun j ↦ by
    rw [h1r]
    exact errH_zero_outer_step_le P ha_pos ha_le hD βstep (hβ_pos j) (hβ_le j) hy0 hh0
  have hu := unroll_const_outer_rec
    (fun j ↦ errH P D (fun _ ↦ aStep) βstep h0 y0 j 0)
    (fun j ↦ ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 j) +
      zNormal P D (fun _ ↦ aStep) βstep h0 y0 j‖ ^ 2)
    hr0 hstep k
  rwa [h1r] at hu

/-- **Lemma 10 (`lemma:GradEstErrBnd-2`)**: hypergradient estimation error bound in terms of
initial lower-level error `ε_h^{0,0}`, exponentially small bias `C_1^D (1 + C_2^D)`, and
historical projected-gradient residuals `‖∇F(y^ℓ) + z^{ℓ+1}‖^2`. -/
theorem norm_sq_algoGradHat_sub_gradient_const_le (P : ProblemData ι β α) {aStep : ℝ}
    (ha_pos : 0 < aStep) (ha_le : aStep ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P aStep ≤ D)
    (βstep : ℕ → ℝ) (hβ_pos : ∀ j, 0 < βstep j)
    (hβ_le : ∀ j, βstep j ≤
      nuMin ι β P.Ωg P.η * gammaConst P aStep D / (3 * Real.sqrt 2 * P.C0Const))
    {h0 : LowerSpace ι β} {y0 : UpperSpace α}
    (hy0 : y0 ∈ P.C) (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (k : ℕ) :
    ‖algoGradHat P D (fun _ ↦ aStep) βstep h0 y0 k -
        gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 k)‖ ^ 2 ≤
      C1DConst P D aStep * (1 + C2DConst P D aStep) +
        C2DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k *
          errH P D (fun _ ↦ aStep) βstep h0 y0 0 0 +
        C2DConst P D aStep * (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
          (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
            ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 ℓ) +
              zNormal P D (fun _ ↦ aStep) βstep h0 y0 ℓ‖ ^ 2 := by
  have hα_lmi : aStep ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)) := ha_le.trans P.barAlpha_le_lmi_bound
  have hα1 : P.η * aStep ≤ 1 := (eta_mul_le_half P hα_lmi).trans (by norm_num)
  have h15 := norm_sq_algoGradHat_sub_gradient_le P (fun _ ↦ aStep) βstep hy0 hh0
    (fun _ ↦ ha_pos.le) (fun _ ↦ hα1) (k := k) ha_pos ha_le (T0Nat_le_of_D0Nat_le P hD)
  have h16 := errH_zero_outer_le P ha_pos ha_le hD βstep hβ_pos hβ_le hy0 hh0 k
  have hC1_nn : 0 ≤ C1DConst P D aStep := C1DConst_nonneg P D ha_pos ha_le
  have hC2_nn : 0 ≤ C2DConst P D aStep := (C2DConst_pos P D ha_pos ha_le).le
  have hγ_lt1 : gammaConst P aStep D < 1 := gammaConst_lt_one P ha_le D
  have hr0 : 0 ≤ 1 - gammaConst P aStep D / 4 := by linarith only [hγ_lt1]
  have hgeom_le : 1 - (1 - gammaConst P aStep D / 4) ^ k ≤ 1 := by
    linarith only [pow_nonneg hr0 k]
  have hmul_16 := mul_le_mul_of_nonneg_left h16 hC2_nn
  have hbias :
      C2DConst P D aStep * (C1DConst P D aStep * (1 - (1 - gammaConst P aStep D / 4) ^ k)) ≤
        C2DConst P D aStep * C1DConst P D aStep :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hgeom_le hC1_nn).trans_eq (mul_one _)) hC2_nn
  calc ‖algoGradHat P D (fun _ ↦ aStep) βstep h0 y0 k -
          gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 k)‖ ^ 2
      ≤ C1DConst P D aStep +
          C2DConst P D aStep * errH P D (fun _ ↦ aStep) βstep h0 y0 k 0 := h15
    _ ≤ C1DConst P D aStep + (C2DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k *
            errH P D (fun _ ↦ aStep) βstep h0 y0 0 0 +
          C2DConst P D aStep * (C1DConst P D aStep *
            (1 - (1 - gammaConst P aStep D / 4) ^ k)) +
          C2DConst P D aStep * (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
            (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
              ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 ℓ) +
                zNormal P D (fun _ ↦ aStep) βstep h0 y0 ℓ‖ ^ 2) := by
        refine add_le_add le_rfl (hmul_16.trans_eq ?_)
        ring
    _ ≤ C1DConst P D aStep + (C2DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k *
            errH P D (fun _ ↦ aStep) βstep h0 y0 0 0 +
          C2DConst P D aStep * C1DConst P D aStep +
          C2DConst P D aStep * (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
            (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
              ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 ℓ) +
                zNormal P D (fun _ ↦ aStep) βstep h0 y0 ℓ‖ ^ 2) :=
        add_le_add le_rfl (add_le_add (add_le_add le_rfl hbias) le_rfl)
    _ = C1DConst P D aStep * (1 + C2DConst P D aStep) +
          C2DConst P D aStep * (1 - gammaConst P aStep D / 4) ^ k *
            errH P D (fun _ ↦ aStep) βstep h0 y0 0 0 +
          C2DConst P D aStep * (gammaConst P aStep D / 4) * ∑ ℓ ∈ Finset.range k,
            (1 - gammaConst P aStep D / 4) ^ (k - 1 - ℓ) *
              ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) βstep h0 y0 ℓ) +
                zNormal P D (fun _ ↦ aStep) βstep h0 y0 ℓ‖ ^ 2 := by ring

end OuterLoopConvergence

end Papers.arxiv_2306_14235
