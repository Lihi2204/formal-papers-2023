/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.RandomDescent.Algorithm
public import Papers.arxiv_2306_01946.Spectral.GramCoercivity

/-!
# Random Descent Core Convergence and Preconditioning Matrix

Formalization of `\label{thm:convergence-random-descent}` and the preconditioning matrix
`M = E[x xᵀ / ‖A x‖²]` in Section 3.2 of `arXiv:2306.01946v2`:

1. **Core convergence**: one-step expected residual
   comparison against SGDAS (`(c * ‖A‖²)⁻¹`), `O(1 / N)` normal-residual decay, monotone
   convergence of `E[‖A v^k - b‖]` and `E[‖A v^k - b‖²]`, and linear contraction when
   `0 < λ_min(A Aᵀ)`.
2. **Preconditioning matrix `M` (`\label{eq:def-M}`, `rdPrecondMatrix`)**: symmetry, PSD,
   bilinear and inner-product evaluations, Loewner bound `A * M * Aᵀ ≤ I_m`, and `L²` iterate
   integrability (`integrable_sq_rdIter_of_integrable`).

## Main declarations

- **Core convergence**: `integral_norm_toEuclideanLin_rdStep_sub_sq_le`,
  `inf'_range_integral_sq_normal_residual_rdIter_le`, `antitone_integral_norm_residual_rdIter`,
  `antitone_integral_sq_residual_rdIter`, `tendsto_integral_norm_residual_rdIter`,
  `rd_linear_rate_bounds`, `integral_sq_residual_rdIter_le`.
- **Preconditioning matrix `M`**: `rdPrecondMatrix`, `rdPrecondMatrix_def`, `rdPrecondMatrix_apply`,
  `isSymm_rdPrecondMatrix`, `isHermitian_rdPrecondMatrix`, `posSemidef_rdPrecondMatrix`,
  `integrable_inner_mul_inner_div_toEuclideanLin_norm_sq`, `dotProduct_rdPrecondMatrix_mulVec`,
  `inner_rdPrecondMatrix_eq`, `mul_rdPrecondMatrix_transpose_le_one`,
  `posSemidef_mul_rdPrecondMatrix_transpose`, `integrable_sq_rdIter_of_integrable`.

## Source correspondence (`ip_article.tex`)

- `\label{thm:convergence-random-descent}`: `integral_norm_toEuclideanLin_rdStep_sub_sq_le`,
  `inf'_range_integral_sq_normal_residual_rdIter_le`, `antitone_integral_norm_residual_rdIter`,
  `antitone_integral_sq_residual_rdIter`, `tendsto_integral_norm_residual_rdIter`,
  `rd_linear_rate_bounds`, `integral_sq_residual_rdIter_le`.
- `\label{eq:def-M}`: `rdPrecondMatrix`, `isSymm_rdPrecondMatrix`, `posSemidef_rdPrecondMatrix`,
  `mul_rdPrecondMatrix_transpose_le_one`, `integrable_sq_rdIter_of_integrable`.

## Formalization Notes

None in this module (see `RandomDescent/RefinedConvergence.lean` for
`\label{eq:conv-ls-residual}`, and `\label{rem:M-matrix}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Optimization ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

private lemma inner_toEuclideanLin_eq_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma norm_sq_eq_dotProduct_self {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma real_inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma eq_zero_of_fin_zero_cols {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ) : A = 0 := by
  ext i j; exact Fin.elim0 j

private lemma dotProduct_smul_vecMulVec_mulVec {d : ℕ} (c : ℝ) (x u v : Fin d → ℝ) :
    u ⬝ᵥ (c • Matrix.vecMulVec x x) *ᵥ v = (u ⬝ᵥ x) * (v ⬝ᵥ x) * c := by
  simp only [dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

section CoreConvergence

private lemma isotropic_c_mul_opNorm_sq_nonneg {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c] : 0 ≤ c * ‖A‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd; rw [eq_zero_of_fin_zero_cols A]; simp
  · let _ : NeZero d := ⟨hd⟩
    exact mul_nonneg (zero_le_one.trans (one_le_constant μ c)) (sq_nonneg _)

/-- One-step expected squared residual bound for Random Descent under `IsIsotropicSampling μ c`.
Proved by pointwise comparison against an SGDAS step of length `(c * ‖A‖²)⁻¹`. -/
theorem integral_norm_toEuclideanLin_rdStep_sub_sq_le {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ∂μ ≤
      ‖A.toEuclideanLin v - b‖ ^ 2 -
        (c * ‖A‖ ^ 2)⁻¹ * ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2 := by
  set r := A.toEuclideanLin v - b
  set τ := (c * ‖A‖ ^ 2)⁻¹
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hlhs_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2) :=
    ((hlin.sub continuous_const).norm.pow 2).measurable.comp
      ((measurable_rdStep A b).comp (measurable_const.prodMk measurable_id))
  have hlhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2) μ :=
    Integrable.of_bound hlhs_meas.aestronglyMeasurable (‖r‖ ^ 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_rdStep_sub_le A b v x) 2)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ≤
        ‖r‖ ^ 2 - 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 +
          τ ^ 2 * ‖A‖ ^ 2 * (⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 * ‖x‖ ^ 2) := by
    have hcomp := norm_toEuclideanLin_rdStep_sub_sq_le A b v x (-(τ * ⟪r, A.toEuclideanLin x⟫_ℝ))
    have hexp : A.toEuclideanLin (v + (-(τ * ⟪r, A.toEuclideanLin x⟫_ℝ)) • x) - b =
        r - (τ * ⟪r, A.toEuclideanLin x⟫_ℝ) • A.toEuclideanLin x := by
      dsimp only [r]; rw [map_add, map_smul, neg_smul]; abel
    have hrhs : ‖r - (τ * ⟪r, A.toEuclideanLin x⟫_ℝ) • A.toEuclideanLin x‖ ^ 2 =
        ‖r‖ ^ 2 - 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2 +
          (τ * ⟪r, A.toEuclideanLin x⟫_ℝ) ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
    have hAx : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    have hmul := mul_le_mul_of_nonneg_left hAx (sq_nonneg (τ * ⟪r, A.toEuclideanLin x⟫_ℝ))
    rw [hexp, hrhs] at hcomp; linarith
  have hmem2 := IsIsotropicSampling.memLp_two μ c
  have hiso := IsIsotropicSampling.secondMomentMatrix_id (μ := μ) (c := c)
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2) μ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2) =
        fun x ↦ ⟪Aᵀ.toEuclideanLin r, x⟫_ℝ * ⟪Aᵀ.toEuclideanLin r, x⟫_ℝ := by
      ext x; rw [inner_toEuclideanLin_eq_transpose, sq]
    rw [heq]; exact integrable_inner_mul_inner hmem2 (Aᵀ.toEuclideanLin r) (Aᵀ.toEuclideanLin r)
  have hint_sq2 := hint_sq.const_mul (2 * τ)
  have hint_4 :=
    (integrable_inner_toEuclideanLin_sq_mul_norm_sq μ c A r).const_mul (τ ^ 2 * ‖A‖ ^ 2)
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖r‖ ^ 2 - 2 * τ * ⟪r, A.toEuclideanLin x⟫_ℝ ^ 2) μ := (integrable_const _).sub hint_sq2
  have hint_le := integral_mono hlhs_int (hint1.add hint_4) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hint1 hint_4, integral_sub (integrable_const _) hint_sq2, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner_toEuclideanLin_sq_eq hmem2 hiso A r,
    integral_inner_toEuclideanLin_sq_mul_norm_sq μ c A r] at hint_le
  refine hint_le.trans_eq ?_
  by_cases hd : d = 0
  · subst hd; have hA0 : A = 0 := eq_zero_of_fin_zero_cols A; simp [hA0]
  · let _ : NeZero d := ⟨hd⟩
    have hc_pos : 0 < c := zero_lt_one.trans_le (one_le_constant μ c)
    by_cases hA : ‖A‖ = 0
    · have hA0 : A = 0 := norm_eq_zero.mp hA; simp [hA0]
    · have hden : c * ‖A‖ ^ 2 ≠ 0 := mul_ne_zero hc_pos.ne' (pow_ne_zero 2 hA)
      dsimp only [τ]; field_simp [hden]; ring

/-- Sublinear normal-residual bound for Random Descent: under `IsIsotropicSampling μ c`, from `v₀ =
0` and for `1 ≤ N`, the minimum expected squared normal-equation residual over the first `N`
iterates is at most `c * ‖A‖² * ‖b‖² / N`. -/
theorem inf'_range_integral_sq_normal_residual_rdIter_le {m d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) (hN : 1 ≤ N) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P) ≤
      c * ‖A‖ ^ 2 * ‖b‖ ^ 2 / N ∧
      ∃ k < N,
        ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P ≤
          c * ‖A‖ ^ 2 * ‖b‖ ^ 2 / N := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let a : ℕ → ℝ := fun k ↦
    ∫ ω, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2 ∂P
  let bSeq : ℕ → ℝ := fun k ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b 0 X k ω) - b‖ ^ 2 ∂P
  have hC_nn : 0 ≤ c * ‖A‖ ^ 2 := isotropic_c_mul_opNorm_sq_nonneg A μ c
  have hstep (k : ℕ) : a k ≤ (c * ‖A‖ ^ 2) * (bSeq k - bSeq (k + 1)) := by
    have hdis := integral_sq_residual_rdIter_succ A b 0 hind hX k
    have hinner :
        ∫ ω, ∫ x, ‖A.toEuclideanLin (rdStep A b (rdIter A b 0 X k ω) x) - b‖ ^ 2 ∂μ ∂P ≤
          ∫ ω, (‖A.toEuclideanLin (rdIter A b 0 X k ω) - b‖ ^ 2 -
            (c * ‖A‖ ^ 2)⁻¹ *
              ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b 0 X k ω) - b)‖ ^ 2) ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((integrable_sq_residual_rdIter A b 0 hX k).sub
          ((integrable_sq_normal_residual_rdIter A b 0 hX k).const_mul _))
        (Eventually.of_forall fun ω ↦
          integral_norm_toEuclideanLin_rdStep_sub_sq_le A b μ c (rdIter A b 0 X k ω))
    rw [← hdis, integral_sub (integrable_sq_residual_rdIter A b 0 hX k)
        ((integrable_sq_normal_residual_rdIter A b 0 hX k).const_mul _),
      integral_const_mul] at hinner
    by_cases hC0 : c * ‖A‖ ^ 2 = 0
    · have hA0 : A = 0 := by
        by_cases hd : d = 0
        · subst hd; exact eq_zero_of_fin_zero_cols A
        · let _ : NeZero d := ⟨hd⟩
          have hc0 : c ≠ 0 := (zero_lt_one.trans_le (one_le_constant μ c)).ne'
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hC0).resolve_left hc0))
      have ha0 : a k = 0 := by simp [a, hA0]
      rw [ha0, hC0, zero_mul]
    · have hinv : (c * ‖A‖ ^ 2)⁻¹ * a k ≤ bSeq k - bSeq (k + 1) := by
        change bSeq (k + 1) ≤ bSeq k - (c * ‖A‖ ^ 2)⁻¹ * a k at hinner; linarith
      calc a k = (c * ‖A‖ ^ 2) * ((c * ‖A‖ ^ 2)⁻¹ * a k) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC0, one_mul]
        _ ≤ (c * ‖A‖ ^ 2) * (bSeq k - bSeq (k + 1)) := mul_le_mul_of_nonneg_left hinv hC_nn
  have hres := inf'_range_le_of_telescoping hN hC_nn
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hstep
  have hbound : c * ‖A‖ ^ 2 * (∫ ω, ‖A.toEuclideanLin (rdIter A b 0 X 0 ω) - b‖ ^ 2 ∂P) / N =
      c * ‖A‖ ^ 2 * ‖b‖ ^ 2 / N := by simp [rdIter_zero]
  exact ⟨hres.1.trans_eq hbound, let ⟨k, hk, hle⟩ := hres.2; ⟨k, hk, hle.trans_eq hbound⟩⟩

/-- Monotonicity of expected residual norms: expected residual norms `k ↦ E[‖A v^k - b‖]` are
antitone (non-increasing). -/
theorem antitone_integral_norm_residual_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) :
    Antitone (fun k ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ∂P) :=
  antitone_nat_of_succ_le fun k ↦ integral_mono (integrable_norm_residual_rdIter A b v₀ hX (k + 1))
    (integrable_norm_residual_rdIter A b v₀ hX k) fun ω ↦ by
      rw [rdIter_succ]; exact norm_toEuclideanLin_rdStep_sub_le A b _ _

/-- Monotonicity of expected squared residuals: expected squared residuals `k ↦ E[‖A v^k - b‖²]` are
antitone (non-increasing). -/
theorem antitone_integral_sq_residual_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) :
    Antitone (fun k ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P) :=
  antitone_nat_of_succ_le fun k ↦ integral_mono (integrable_sq_residual_rdIter A b v₀ hX (k + 1))
    (integrable_sq_residual_rdIter A b v₀ hX k) fun ω ↦ by
      rw [rdIter_succ]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_rdStep_sub_le A b _ _) 2

/-- Convergence of `k ↦ E[‖A v^k - b‖]` to a nonnegative limit. -/
theorem tendsto_integral_norm_residual_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun k ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ∂P) atTop (nhds L) :=
  tendsto_of_antitone_nonneg (antitone_integral_norm_residual_rdIter A b v₀ hX)
    fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _

/-- Contraction-rate bounds `0 ≤ 1 - λ_min(A Aᵀ) / (c * ‖A‖²) < 1` whenever `0 < λ_min(A Aᵀ)`
and `IsIsotropicSampling μ c`. -/
theorem rd_linear_rate_bounds {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    [IsIsotropicSampling μ c]
    (hlam : 0 < (isHermitian_self_mul_transpose_real A).minEigenvalue) :
    0 ≤ 1 - (isHermitian_self_mul_transpose_real A).minEigenvalue / (c * ‖A‖ ^ 2) ∧
      1 - (isHermitian_self_mul_transpose_real A).minEigenvalue / (c * ‖A‖ ^ 2) < 1 := by
  have hmax : (isHermitian_self_mul_transpose_real A).maxEigenvalue ≤ ‖A‖ ^ 2 :=
    (le_smul_one_iff_maxEigenvalue_le _ _).mp (self_mul_transpose_le_l2_opNorm_sq_smul_one A)
  have hle_norm := (isHermitian_self_mul_transpose_real A).minEigenvalue_le_maxEigenvalue.trans hmax
  have hnorm_pos : 0 < ‖A‖ ^ 2 := hlam.trans_le hle_norm
  have hA_ne : A ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_pos
  have hd : d ≠ 0 := fun hd0 ↦ by subst hd0; exact hA_ne (eq_zero_of_fin_zero_cols A)
  let _ : NeZero d := ⟨hd⟩
  have hc : 1 ≤ c := one_le_constant μ c
  have hden_pos : 0 < c * ‖A‖ ^ 2 := mul_pos (zero_lt_one.trans_le hc) hnorm_pos
  have hle_den := hle_norm.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  exact ⟨sub_nonneg.mpr ((div_le_one hden_pos).mpr hle_den), sub_lt_self 1 (div_pos hlam hden_pos)⟩

/-- Linear residual convergence for Random Descent: under `IsIsotropicSampling μ c` and `0 < λ_min(A
Aᵀ)`, expected squared residuals decay at least linearly with factor `1 - λ_min(A Aᵀ) / (c *
‖A‖²)`. -/
theorem integral_sq_residual_rdIter_le {m d : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) [IsIsotropicSampling μ c]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hlam : 0 < (isHermitian_self_mul_transpose_real A).minEigenvalue) (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P ≤
      (1 - (isHermitian_self_mul_transpose_real A).minEigenvalue / (c * ‖A‖ ^ 2)) ^ k *
        ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by
  refine rdIter_integral_sq_le_pow_of_step A b v₀ hind hX
    (rd_linear_rate_bounds A μ c hlam).1 (fun v ↦ ?_) k
  have h1 := integral_norm_toEuclideanLin_rdStep_sub_sq_le A b μ c v
  have h2 := minEigenvalue_self_mul_transpose_mul_norm_sq_le_norm_transpose_sq A
    (A.toEuclideanLin v - b)
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (isotropic_c_mul_opNorm_sq_nonneg A μ c))
  have hsub : ‖A.toEuclideanLin v - b‖ ^ 2 - (c * ‖A‖ ^ 2)⁻¹ *
        ((isHermitian_self_mul_transpose_real A).minEigenvalue *
          ‖A.toEuclideanLin v - b‖ ^ 2) =
      (1 - (isHermitian_self_mul_transpose_real A).minEigenvalue / (c * ‖A‖ ^ 2)) *
        ‖A.toEuclideanLin v - b‖ ^ 2 := by rw [div_eq_inv_mul]; ring
  linarith

end CoreConvergence

section PrecondMatrix

/-- Preconditioning matrix `M = E[x xᵀ / ‖A x‖²]` for Random Descent, defined via `entryIntegral`
and totalized division at `A x = 0`. -/
def rdPrecondMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  entryIntegral μ fun x ↦
    ((A.toEuclideanLin x).ofLp ⬝ᵥ (A.toEuclideanLin x).ofLp)⁻¹ •
      vecMulVec x.ofLp x.ofLp

/-- Definitional expansion of `rdPrecondMatrix`. -/
theorem rdPrecondMatrix_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    rdPrecondMatrix A μ =
      entryIntegral μ fun x ↦
        ((A.toEuclideanLin x).ofLp ⬝ᵥ (A.toEuclideanLin x).ofLp)⁻¹ •
          vecMulVec x.ofLp x.ofLp := by rfl

@[simp, grind =]
theorem rdPrecondMatrix_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    rdPrecondMatrix A μ i j = ∫ x, x i * x j / ‖A.toEuclideanLin x‖ ^ 2 ∂μ := by
  rw [rdPrecondMatrix_def, entryIntegral_apply]
  congr 1; ext x
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    ← norm_sq_eq_dotProduct_self, div_eq_inv_mul]

/-- `rdPrecondMatrix A μ` is always symmetric. -/
theorem isSymm_rdPrecondMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : (rdPrecondMatrix A μ).IsSymm := by
  rw [rdPrecondMatrix_def]
  refine isSymm_entryIntegral μ (Eventually.of_forall fun x ↦ ?_)
  rw [IsSymm, transpose_smul, transpose_vecMulVec]

/-- Real Hermitian witness for `rdPrecondMatrix A μ`. -/
theorem isHermitian_rdPrecondMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : (rdPrecondMatrix A μ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_rdPrecondMatrix A μ)

private lemma integrable_rdPrecondMatrix_entry {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (((A.toEuclideanLin x).ofLp ⬝ᵥ (A.toEuclideanLin x).ofLp)⁻¹ •
        vecMulVec x.ofLp x.ofLp) i j) μ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (((A.toEuclideanLin x).ofLp ⬝ᵥ (A.toEuclideanLin x).ofLp)⁻¹ •
        vecMulVec x.ofLp x.ofLp) i j) =
      fun x ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2 := by
    ext x
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      ← norm_sq_eq_dotProduct_self, div_eq_inv_mul]
  rw [heq]; exact hM_int i j

/-- When `M` exists entrywise, `rdPrecondMatrix A μ` is positive semidefinite. -/
theorem posSemidef_rdPrecondMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) :
    (rdPrecondMatrix A μ).PosSemidef := by
  rw [rdPrecondMatrix_def]
  refine posSemidef_entryIntegral μ (integrable_rdPrecondMatrix_entry A μ hM_int)
    (Eventually.of_forall fun x ↦ ?_)
  have hpsd : (vecMulVec x.ofLp x.ofLp).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star x.ofLp
  exact hpsd.smul (inv_nonneg.mpr (by rw [← norm_sq_eq_dotProduct_self]; exact sq_nonneg _))

/-- Entrywise integrability of `x ↦ x i * x j / ‖A x‖²` implies integrability of every bilinear
observable `x ↦ ⟪u, x⟫ * ⟪v, x⟫ / ‖A x‖²`. -/
theorem integrable_inner_mul_inner_div_toEuclideanLin_norm_sq {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2) μ := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, u i * v j * (x i * x j / ‖A.toEuclideanLin x‖ ^ 2) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hM_int i j).const_mul _

/-- Bilinear `dotProduct` evaluation of `rdPrecondMatrix A μ`. -/
theorem dotProduct_rdPrecondMatrix_mulVec {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (u v : Fin d → ℝ) :
    u ⬝ᵥ rdPrecondMatrix A μ *ᵥ v =
      ∫ x, (u ⬝ᵥ x.ofLp) * (v ⬝ᵥ x.ofLp) / ‖A.toEuclideanLin x‖ ^ 2 ∂μ := by
  rw [rdPrecondMatrix_def,
    dotProduct_entryIntegral_mulVec μ (integrable_rdPrecondMatrix_entry A μ hM_int) u v]
  congr 1; ext x
  rw [dotProduct_smul_vecMulVec_mulVec, ← norm_sq_eq_dotProduct_self, div_eq_inv_mul, mul_comm]

/-- Euclidean inner-product evaluation of `rdPrecondMatrix A μ`. -/
theorem inner_rdPrecondMatrix_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (rdPrecondMatrix A μ).toEuclideanLin v⟫_ℝ =
      ∫ x, ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2 ∂μ := by
  have hlhs : ⟪u, (rdPrecondMatrix A μ).toEuclideanLin v⟫_ℝ =
      u.ofLp ⬝ᵥ rdPrecondMatrix A μ *ᵥ v.ofLp := by
    rw [← real_inner_toLp_eq_dotProduct u.ofLp (rdPrecondMatrix A μ *ᵥ v.ofLp)]; rfl
  rw [hlhs, dotProduct_rdPrecondMatrix_mulVec A μ hM_int]
  congr 1; ext x
  rw [← real_inner_toLp_eq_dotProduct u.ofLp x.ofLp,
    ← real_inner_toLp_eq_dotProduct v.ofLp x.ofLp]

/-- Under a probability measure `μ` with `M` integrable, `A * M * Aᵀ ≤ I_m` in Loewner order. -/
theorem mul_rdPrecondMatrix_transpose_le_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) :
    A * rdPrecondMatrix A μ * Aᵀ ≤ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [rdPrecondMatrix_def,
    mul_entryIntegral_mul μ (integrable_rdPrecondMatrix_entry A μ hM_int) A Aᵀ]
  have hint_prod : ∀ r c : Fin m, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (A * (((A.toEuclideanLin x).ofLp ⬝ᵥ (A.toEuclideanLin x).ofLp)⁻¹ •
        vecMulVec x.ofLp x.ofLp) * Aᵀ) r c) μ := by
    intro r c
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        (A * (((A.toEuclideanLin x).ofLp ⬝ᵥ (A.toEuclideanLin x).ofLp)⁻¹ •
          vecMulVec x.ofLp x.ofLp) * Aᵀ) r c =
          ∑ i : Fin d, ∑ j : Fin d, A r i * A c j * (x i * x j / ‖A.toEuclideanLin x‖ ^ 2) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ← norm_sq_eq_dotProduct_self,
        div_eq_inv_mul]
      change A r i * ((‖A.toEuclideanLin x‖ ^ 2)⁻¹ * (x.ofLp i * x.ofLp j)) * A c j =
        A r i * A c j * ((‖A.toEuclideanLin x‖ ^ 2)⁻¹ * (x.ofLp i * x.ofLp j))
      ring
    simp_rw [hpt]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hM_int i j).const_mul _
  refine entryIntegral_le_of_le μ hint_prod (Eventually.of_forall fun x ↦ ?_)
  have hAx : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl
  rw [hAx]; exact mul_normalized_vecMulVec_transpose_le_one A x.ofLp

/-- Under `hM_int`, `A * rdPrecondMatrix A μ * Aᵀ` is positive semidefinite. -/
theorem posSemidef_mul_rdPrecondMatrix_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) :
    (A * rdPrecondMatrix A μ * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_rdPrecondMatrix A μ hM_int).mul_mul_conjTranspose_same A

/-- When `M = E[x xᵀ / ‖A x‖²]` exists entrywise, every Random Descent iterate `rdIter A b v₀ X k`
is square-integrable via `integrable_sq_seqIter_of_sq_bound` with `g x = ‖x‖² / ‖A x‖² + 1`. -/
theorem integrable_sq_rdIter_of_integrable {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ)
    (k : ℕ) :
    Integrable (fun ω ↦ ‖rdIter A b v₀ X k ω‖ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp inferInstance
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 + 1
  have hg_int : Integrable g μ := by
    have hpt (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 =
        ∑ i : Fin d, x i * x i / ‖A.toEuclideanLin x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    exact ((by simp_rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ hM_int i i :
      Integrable (fun x ↦ ‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2) μ)).add (integrable_const (1 : ℝ))
  have hbound : ∀ j : ℕ, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ v x, ‖rdStep A b v x‖ ^ 2 ≤ (C₁ * ‖v‖ ^ 2 + C₂) * g x := fun _ ↦ by
    refine ⟨2 + 4 * ‖A‖ ^ 2, 4 * ‖b‖ ^ 2, by positivity, by positivity, fun v x ↦ ?_⟩
    have hg1 : 1 ≤ g x := le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (sq_nonneg _))
    by_cases hAx : A.toEuclideanLin x = 0
    · rw [show rdStep A b v x = v by simp [rdStep_def, rdStepsize_def, hAx]]
      exact (by nlinarith [sq_nonneg ‖A‖] :
        ‖v‖ ^ 2 ≤ (2 + 4 * ‖A‖ ^ 2) * ‖v‖ ^ 2 + 4 * ‖b‖ ^ 2).trans
        (le_mul_of_one_le_right (by positivity) hg1)
    · have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hAx
      have hτ : |rdStepsize A b v x| ≤ ‖A.toEuclideanLin v - b‖ / ‖A.toEuclideanLin x‖ := by
        rw [rdStepsize_def, abs_neg, abs_div, abs_of_nonneg (sq_nonneg ‖A.toEuclideanLin x‖)]
        exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)).trans_eq
          (by field_simp [hAx_pos.ne'])
      have hsmul : ‖rdStepsize A b v x • x‖ ^ 2 ≤
          ‖A.toEuclideanLin v - b‖ ^ 2 * (‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        have hτsq : |rdStepsize A b v x| ^ 2 ≤
            ‖A.toEuclideanLin v - b‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
        calc |rdStepsize A b v x| ^ 2 * ‖x‖ ^ 2
            ≤ (‖A.toEuclideanLin v - b‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2) * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hτsq (sq_nonneg _)
          _ = ‖A.toEuclideanLin v - b‖ ^ 2 * (‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2) := by ring
      have hres : ‖A.toEuclideanLin v - b‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        have htri :=
          (norm_sub_le (A.toEuclideanLin v) b).trans (add_le_add (A.l2_opNorm_mulVec v) le_rfl)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖A‖ * ‖v‖ - ‖b‖)]
      have hstep_sq : ‖rdStep A b v x‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖rdStepsize A b v x • x‖ ^ 2 := by
        rw [rdStep_def]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v (rdStepsize A b v x • x)) 2,
          sq_nonneg (‖v‖ - ‖rdStepsize A b v x • x‖)]
      have h1 : 2 * ‖v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 * g x := le_mul_of_one_le_right (by positivity) hg1
      have h2 : (4 * ‖A‖ ^ 2 * ‖v‖ ^ 2 + 4 * ‖b‖ ^ 2) * (‖x‖ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2) ≤
          (4 * ‖A‖ ^ 2 * ‖v‖ ^ 2 + 4 * ‖b‖ ^ 2) * g x :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      have hres_div := mul_le_mul_of_nonneg_right hres
        (div_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖A.toEuclideanLin x‖))
      nlinarith
  rw [rdIter_def]
  exact integrable_sq_seqIter_of_sq_bound hind hX (fun _ ↦ measurable_rdStep A b) v₀ hg_int hbound k

end PrecondMatrix

end Papers.arxiv_2306_01946

end

end
