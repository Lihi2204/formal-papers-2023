module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v1), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Loewner Order, Quadratic Roots, Least-Squares Noise, and SGD Suboptimality

Preliminary lemmas, least-squares regression noise bounds, and vanilla SGD suboptimality lower
bounds for `arXiv:2312.14567v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_14567.integral_matrix_mul_of_indepEntries`,
  `posSemidef_fromBlocks_sub_of_topLeft`, `posSemidef_block2x2_sub_of_topLeft`,
  `posSemidef_transpose_mul_sub`, `posSemidef_mul_transpose_sub`, `trace_le_of_posSemidef_sub`.
- `Papers.arxiv_2312_14567.quad_roots_add`, `quad_roots_mul`, `quad_roots_conj_symm`,
  `quad_roots_norm_sq_add`, `sqrt_one_sub_le_one_sub_half`, `one_sub_inv_rpow_le_exp_neg_one`.
- `Papers.arxiv_2312_14567.lsSampleLoss`, `lsSampleGrad`, `lsGradNoise`, `lsSampleGrad_eq`,
  `sampleQuadGrad_vecMulVec_eq_lsSampleGrad`, `integral_lsSampleLoss_eq_quadObj_add_const`,
  `quadOptimum_ls_eq_of_orthog`, `lsGradNoise_unbiased`, `lsGradNoise_cov_bound`,
  `remark1_lsGradNoise_anisotropic`, `remark1_unbiased_fails_without_residual_orthog`,
  `sgdHardHessian`, `sgdHardInit`, `quadObj_sgdHardHessian_lower_bound`,
  `sampleSgdIter_sgdHardHessian_lower_bound`, `exists_quadObj_sgd_lower_bound`,
  `exists_sgd_suboptimal_objective`, `exists_sampleSgd_suboptimal_objective`.

## Source correspondence

Anchored to `{main,new_proof}.tex`:
- `\label{lem:independent_matrix_prod}`, `\label{lem:loewner_trace}` (`new_proof.tex` 1429–1537).
- `\label{lem:roots_of_quad_equations}`, `\eqref{eq:sqrt_1-x_le_1-x/2}`, `\label{lem:aux_e}`
  (`new_proof.tex` 1541–1698).
- Remark 1 (`main.tex` 414–426); `\label{sec:sgd_suboptimal}`,
  `\label{appendix:proof_sgd_suboptimal}` (`main.tex` 430–455, 822–911).

## Formalization Notes

- Remark 1 (`main.tex:414–426`): boundary clarification adding residual-feature
  orthogonality `𝔼[ε x] = 0`; see `remark1_unbiased_fails_without_residual_orthog` and
  `README.md#formalization-notes`.
- Theorem 1 (`thm:sgd_lower_bound`, `main.tex:446–454`): positive batch size `1 ≤ M` made
  explicit per `def:batch_size` (`1 / |B_t|`).
-/

public section

namespace Papers.arxiv_2312_14567

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

/-! ### 1. Random Matrix Product Expectation and Loewner Order Lemmas -/

/-- Entrywise integrability of `X ω * Y ω` under integrable, cross-independent entries. -/
theorem integrable_matrix_mul_of_indepEntries {Ω m l n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype l] {X : Ω → Matrix m l ℝ} {Y : Ω → Matrix l n ℝ}
    (hX : ∀ i k, Integrable (fun ω ↦ X ω i k) μ) (hY : ∀ k j, Integrable (fun ω ↦ Y ω k j) μ)
    (hind : ∀ i k j, IndepFun (fun ω ↦ X ω i k) (fun ω ↦ Y ω k j) μ) (i : m) (j : n) :
    Integrable (fun ω ↦ (X ω * Y ω) i j) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun k _ ↦ (hind i k j).integrable_mul (hX i k) (hY k j)

/-- Entrywise expectation `𝔼[(X Y)_{i,j}] = (𝔼[X] 𝔼[Y])_{i,j}` under cross-independent entries. -/
theorem integral_matrix_mul_apply_of_indepEntries {Ω m l n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype l] {X : Ω → Matrix m l ℝ} {Y : Ω → Matrix l n ℝ}
    (hX : ∀ i k, Integrable (fun ω ↦ X ω i k) μ) (hY : ∀ k j, Integrable (fun ω ↦ Y ω k j) μ)
    (hind : ∀ i k j, IndepFun (fun ω ↦ X ω i k) (fun ω ↦ Y ω k j) μ) (i : m) (j : n) :
    (∫ ω, (X ω * Y ω) i j ∂μ) =
      ((Matrix.of fun i k ↦ ∫ ω, X ω i k ∂μ) * (Matrix.of fun k j ↦ ∫ ω, Y ω k j ∂μ)) i j := by
  have hmul (k : l) : Integrable (fun ω ↦ X ω i k * Y ω k j) μ :=
    (hind i k j).integrable_mul (hX i k) (hY k j)
  simp only [Matrix.mul_apply, Matrix.of_apply]; rw [integral_finsetSum _ fun k _ ↦ hmul k]
  exact Finset.sum_congr rfl fun k _ ↦ (hind i k j).integral_fun_mul_eq_mul_integral
    (hX i k).aestronglyMeasurable (hY k j).aestronglyMeasurable

/-- Matrix expectation identity `𝔼[X Y] = 𝔼[X] 𝔼[Y]` under integrable, cross-independent entries. -/
theorem integral_matrix_mul_of_indepEntries {Ω m l n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype l] {X : Ω → Matrix m l ℝ} {Y : Ω → Matrix l n ℝ}
    (hX : ∀ i k, Integrable (fun ω ↦ X ω i k) μ) (hY : ∀ k j, Integrable (fun ω ↦ Y ω k j) μ)
    (hind : ∀ i k j, IndepFun (fun ω ↦ X ω i k) (fun ω ↦ Y ω k j) μ) :
    (Matrix.of fun i j ↦ ∫ ω, (X ω * Y ω) i j ∂μ) =
      (Matrix.of fun i k ↦ ∫ ω, X ω i k ∂μ) * (Matrix.of fun k j ↦ ∫ ω, Y ω k j ∂μ) :=
  Matrix.ext fun i j ↦ integral_matrix_mul_apply_of_indepEntries hX hY hind i j

/-- Loewner monotonicity of `2 × 2` block matrices when the top-left block increases. -/
theorem posSemidef_fromBlocks_sub_of_topLeft {m n : Type*} [Finite m] [Finite n]
    {X₁₁ Y₁₁ : Matrix m m ℝ} {X₁₂ Y₁₂ : Matrix m n ℝ}
    {X₂₁ Y₂₁ : Matrix n m ℝ} {X₂₂ Y₂₂ : Matrix n n ℝ}
    (h₁₁ : (Y₁₁ - X₁₁).PosSemidef) (h₁₂ : X₁₂ = Y₁₂) (h₂₁ : X₂₁ = Y₂₁) (h₂₂ : X₂₂ = Y₂₂) :
    (Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ - Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; subst h₁₂; subst h₂₁; subst h₂₂
  rw [show Matrix.fromBlocks Y₁₁ X₁₂ X₂₁ X₂₂ - Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ =
      Matrix.fromBlocks (Y₁₁ - X₁₁) 0 0 0 by ext i j; cases i <;> cases j <;> simp]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j; cases i <;> cases j <;> first | (simp; done) | simpa using h₁₁.isHermitian.apply _ _
  · rw [← Sum.elim_comp_inl_inr z, Matrix.fromBlocks_mulVec]
    simpa [dotProduct, Fintype.sum_sum_type] using h₁₁.dotProduct_mulVec_nonneg (z ∘ Sum.inl)

/-- Loewner monotonicity of `2d × 2d` block matrices `block2x2` under top-left block dominance. -/
theorem posSemidef_block2x2_sub_of_topLeft {d : ℕ}
    {X₁₁ Y₁₁ X₁₂ Y₁₂ X₂₁ Y₂₁ X₂₂ Y₂₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁₁ : (Y₁₁ - X₁₁).PosSemidef) (h₁₂ : X₁₂ = Y₁₂) (h₂₁ : X₂₁ = Y₂₁) (h₂₂ : X₂₂ = Y₂₂) :
    (block2x2 Y₁₁ Y₁₂ Y₂₁ Y₂₂ - block2x2 X₁₁ X₁₂ X₂₁ X₂₂).PosSemidef := by
  rw [block2x2_def, block2x2_def]
  exact (posSemidef_fromBlocks_sub_of_topLeft h₁₁ h₁₂ h₂₁ h₂₂).submatrix (finStackEquiv d)

/-- Congruence monotonicity in Loewner order: if `X ≼ Y`, then `Cᵀ X C ≼ Cᵀ Y C`. -/
theorem posSemidef_transpose_mul_sub {n m : Type*} [Fintype n] [Finite m] {X Y : Matrix n n ℝ}
    (hXY : (Y - X).PosSemidef) (C : Matrix n m ℝ) : (Cᵀ * Y * C - Cᵀ * X * C).PosSemidef := by
  rw [show Cᵀ * Y * C - Cᵀ * X * C = Cᴴ * (Y - X) * C by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub]]
  exact hXY.conjTranspose_mul_mul_same C

/-- Outer congruence monotonicity in Loewner order: if `X ≼ Y`, then `C X Cᵀ ≼ C Y Cᵀ`. -/
theorem posSemidef_mul_transpose_sub {m n : Type*} [Finite m] [Fintype n] {X Y : Matrix n n ℝ}
    (hXY : (Y - X).PosSemidef) (C : Matrix m n ℝ) : (C * Y * Cᵀ - C * X * Cᵀ).PosSemidef := by
  simpa using posSemidef_transpose_mul_sub hXY Cᵀ

/-- Trace monotonicity in Loewner order: if `X ≼ Y`, then `trace X ≤ trace Y`. -/
theorem trace_le_of_posSemidef_sub {n : Type*} [Fintype n] {X Y : Matrix n n ℝ}
    (hXY : (Y - X).PosSemidef) : X.trace ≤ Y.trace := by
  have htr : 0 ≤ (Y - X).trace := hXY.trace_nonneg; rw [Matrix.trace_sub] at htr; linarith

/-! ### 2. Complex Roots of Real Quadratic Equations and Special Function Bounds -/

/-- Product Vieta formula `x₁ * x₂ = C` for complex roots factoring `x ^ 2 + B * x + C`. -/
theorem quad_roots_mul {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    x₁ * x₂ = (C : ℂ) := by linear_combination -(hquad 0)

/-- Sum Vieta formula `x₁ + x₂ = -B` for complex roots factoring `x ^ 2 + B * x + C`. -/
theorem quad_roots_add {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    x₁ + x₂ = -(B : ℂ) := by linear_combination hquad 1 - hquad 0

private lemma quad_roots_im_and_sub_sq {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    x₂.im = -x₁.im ∧ (x₁.re - x₂.re) ^ 2 - (2 * x₁.im) ^ 2 = B ^ 2 - 4 * C ∧
      (x₁.re - x₂.re) * x₁.im = 0 := by
  have hx2 : x₂.im = -x₁.im := by
    have h := congr_arg Complex.im (quad_roots_add hquad)
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im] at h; linarith
  have hsq : (x₁ - x₂) ^ 2 = ((B ^ 2 - 4 * C : ℝ) : ℂ) := by
    calc (x₁ - x₂) ^ 2 = (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) := by ring
      _ = (-(B : ℂ)) ^ 2 - 4 * (C : ℂ) := by rw [quad_roots_add hquad, quad_roots_mul hquad]
      _ = ((B ^ 2 - 4 * C : ℝ) : ℂ) := by push_cast; ring
  have hre := congr_arg Complex.re hsq; have him := congr_arg Complex.im hsq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, hx2] at hre him
  exact ⟨hx2, by linarith, by linarith⟩

/-- Both roots of `x ^ 2 + B * x + C` are real if and only if `0 ≤ B ^ 2 - 4 * C`. -/
theorem quad_roots_im_eq_zero_iff {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    (x₁.im = 0 ∧ x₂.im = 0) ↔ 0 ≤ B ^ 2 - 4 * C := by
  obtain ⟨hx2, hre, him⟩ := quad_roots_im_and_sub_sq hquad
  refine ⟨fun ⟨h1, _⟩ ↦ by rw [h1] at hre; nlinarith, fun hΔ ↦ ?_⟩
  rcases mul_eq_zero.mp him with h0 | h0 <;> exact ⟨by nlinarith, by nlinarith⟩

/-- Both roots of `x ^ 2 + B * x + C` are non-real if and only if `B ^ 2 - 4 * C < 0`. -/
theorem quad_roots_im_ne_zero_iff {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    (x₁.im ≠ 0 ∧ x₂.im ≠ 0) ↔ B ^ 2 - 4 * C < 0 := by
  obtain ⟨hx2, _, _⟩ := quad_roots_im_and_sub_sq hquad
  rw [← not_le, ← quad_roots_im_eq_zero_iff hquad]
  exact ⟨fun h h0 ↦ h.1 h0.1, fun h ↦ ⟨fun h1 ↦ h ⟨h1, by linarith⟩, fun h2 ↦ h ⟨by linarith, h2⟩⟩⟩

/-- When `B ^ 2 - 4 * C < 0`, the complex roots of `x ^ 2 + B * x + C` are conjugates. -/
theorem quad_roots_conj_of_disc_neg {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂))
    (hΔ : B ^ 2 - 4 * C < 0) : x₁ = star x₂ ∧ x₂ = star x₁ := by
  obtain ⟨hx2, _, him⟩ := quad_roots_im_and_sub_sq hquad
  have hre := (mul_eq_zero.mp him).resolve_right (((quad_roots_im_ne_zero_iff hquad).mpr hΔ).1)
  have h12 : x₁ = star x₂ := Complex.ext (by simp [Complex.conj_re]; linarith)
    (by simp [Complex.conj_im, hx2])
  exact ⟨h12, by rw [h12, star_star]⟩

/-- Conjugate-symmetric root product `x₁ * star x₂ + star x₁ * x₂ = 2 * C` for real roots. -/
theorem quad_roots_conj_symm_of_real {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂))
    (hreal : x₁.im = 0 ∧ x₂.im = 0) : x₁ * star x₂ + star x₁ * x₂ = ((2 * C : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_eq_iff_im.mpr hreal.2, Complex.conj_eq_iff_im.mpr hreal.1]
  push_cast; linear_combination 2 * quad_roots_mul hquad

/-- Conjugate-symmetric root product `x₁ * star x₂ + star x₁ * x₂ = 2 * C` for `0 ≤ B² - 4 C`. -/
theorem quad_roots_conj_symm_of_disc_nonneg {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂))
    (hΔ : 0 ≤ B ^ 2 - 4 * C) : x₁ * star x₂ + star x₁ * x₂ = ((2 * C : ℝ) : ℂ) :=
  quad_roots_conj_symm_of_real hquad ((quad_roots_im_eq_zero_iff hquad).mpr hΔ)

/-- Conjugate-symmetric root product `x₁ * star x₂ + star x₁ * x₂ = B² - 2 C` for `B² - 4 C < 0`. -/
theorem quad_roots_conj_symm_of_disc_neg {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂))
    (hΔ : B ^ 2 - 4 * C < 0) : x₁ * star x₂ + star x₁ * x₂ = ((B ^ 2 - 2 * C : ℝ) : ℂ) := by
  obtain ⟨h12, h21⟩ := quad_roots_conj_of_disc_neg hquad hΔ; rw [← h12, ← h21]
  have h1 := quad_roots_add hquad; have h2 := quad_roots_mul hquad; push_cast
  linear_combination (x₁ + x₂ - B) * h1 - 2 * h2

/-- Combined formula for `x₁ * star x₂ + star x₁ * x₂` across real and non-real root regimes. -/
theorem quad_roots_conj_symm {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    x₁ * star x₂ + star x₁ * x₂ =
      ((if 0 ≤ B ^ 2 - 4 * C then 2 * C else B ^ 2 - 2 * C : ℝ) : ℂ) := by
  split_ifs with hΔ; exacts [quad_roots_conj_symm_of_disc_nonneg hquad hΔ,
    quad_roots_conj_symm_of_disc_neg hquad (lt_of_not_ge hΔ)]

/-- Sum of squared moduli `‖x₁‖ ^ 2 + ‖x₂‖ ^ 2` of the complex roots of `x ^ 2 + B * x + C`. -/
theorem quad_roots_norm_sq_add {B C : ℝ} {x₁ x₂ : ℂ}
    (hquad : ∀ x : ℂ, x ^ 2 + (B : ℂ) * x + (C : ℂ) = (x - x₁) * (x - x₂)) :
    ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = if 0 ≤ B ^ 2 - 4 * C then B ^ 2 - 2 * C else 2 * C := by
  apply Complex.ofReal_injective; have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [Complex.ofReal_add, hnorm x₁, hnorm x₂, show x₁ * star x₁ + x₂ * star x₂ =
      (x₁ + x₂) * star (x₁ + x₂) - (x₁ * star x₂ + star x₁ * x₂) by rw [star_add]; ring,
    quad_roots_add hquad, quad_roots_conj_symm hquad,
    show (-(B : ℂ)) * star (-(B : ℂ)) = ((B ^ 2 : ℝ) : ℂ) by simp [sq]]
  split_ifs <;> push_cast <;> ring

/-- Elementary upper bound `√(1 - x) ≤ 1 - x / 2` for all `x ∈ [0, 1]`. -/
theorem sqrt_one_sub_le_one_sub_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 :=
  Real.sqrt_le_iff.mpr ⟨by linarith [hx.2], by nlinarith [hx.1, hx.2]⟩

/-- Elementary upper bound `(1 - 1 / x) ^ x ≤ (exp 1)⁻¹` for all `x ≥ 1`. -/
theorem one_sub_inv_rpow_le_exp_neg_one {x : ℝ} (hx : 1 ≤ x) :
    (1 - 1 / x) ^ x ≤ (Real.exp 1)⁻¹ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine (Real.rpow_le_rpow (sub_nonneg.mpr ((div_le_one hx_pos).mpr hx))
    (Real.one_sub_le_exp_neg (1 / x)) hx_pos.le).trans ?_
  rw [← Real.exp_mul, show -(1 / x) * x = -1 by field_simp [hx_pos.ne'], Real.exp_neg]

/-! ### 3. Least-Squares Regression Realization of Anisotropic Gradient Noise -/

/-- Sample least-squares loss `(1 / 2) * (y(ω) - ⟨x(ω), w⟩) ^ 2`. -/
noncomputable def lsSampleLoss {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y : Ω → ℝ)
    (w : Fin d → ℝ) (ω : Ω) : ℝ := (1 / 2 : ℝ) * (y ω - x ω ⬝ᵥ w) ^ 2

theorem lsSampleLoss_def {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y : Ω → ℝ)
    (w : Fin d → ℝ) (ω : Ω) : lsSampleLoss x y w ω = (1 / 2 : ℝ) * (y ω - x ω ⬝ᵥ w) ^ 2 := by rfl

@[simp, grind =] theorem lsSampleLoss_apply {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y : Ω → ℝ)
    (w : Fin d → ℝ) (ω : Ω) : lsSampleLoss x y w ω = (1 / 2 : ℝ) * (y ω - x ω ⬝ᵥ w) ^ 2 := by rfl

/-- Sample gradient `(⟨x(ω), w⟩ - y(ω)) • x(ω)` of `lsSampleLoss` with respect to `w`. -/
def lsSampleGrad {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y : Ω → ℝ)
    (w : Fin d → ℝ) (ω : Ω) : Fin d → ℝ := (x ω ⬝ᵥ w - y ω) • x ω

theorem lsSampleGrad_def {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y : Ω → ℝ)
    (w : Fin d → ℝ) (ω : Ω) : lsSampleGrad x y w ω = (x ω ⬝ᵥ w - y ω) • x ω := by rfl

@[simp, grind =] theorem lsSampleGrad_apply {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y : Ω → ℝ)
    (w : Fin d → ℝ) (ω : Ω) (i : Fin d) :
    lsSampleGrad x y w ω i = (x ω ⬝ᵥ w - y ω) * x ω i := by rfl

/-- Gradient noise `H (w - w_*) - (⟨x(ω), w⟩ - y(ω)) • x(ω)` of a least-squares sample. -/
def lsGradNoise {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Ω → Fin d → ℝ) (y : Ω → ℝ) (w w_star : Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  H *ᵥ (w - w_star) - lsSampleGrad x y w ω

theorem lsGradNoise_def {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Ω → Fin d → ℝ) (y : Ω → ℝ) (w w_star : Fin d → ℝ) (ω : Ω) :
    lsGradNoise H x y w w_star ω = H *ᵥ (w - w_star) - lsSampleGrad x y w ω := by rfl

@[simp, grind =] theorem lsGradNoise_apply {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Ω → Fin d → ℝ) (y : Ω → ℝ) (w w_star : Fin d → ℝ) (ω : Ω) (i : Fin d) :
    lsGradNoise H x y w w_star ω i = (H *ᵥ (w - w_star)) i - (x ω ⬝ᵥ w - y ω) * x ω i := by rfl

private lemma vecMulVec_self_mulVec {d : ℕ} (v u : Fin d → ℝ) :
    Matrix.vecMulVec v v *ᵥ u = (v ⬝ᵥ u) • v := by
  ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of `lsSampleLoss` into `sampleQuadObj` plus `(1 / 2) * y(ω) ^ 2`. -/
theorem lsSampleLoss_eq_sampleQuadObj_add_const {d : ℕ} {Ω : Type*}
    (x : Ω → Fin d → ℝ) (y : Ω → ℝ) (w : Fin d → ℝ) (ω : Ω) :
    lsSampleLoss x y w ω =
      sampleQuadObj (fun ω' ↦ Matrix.vecMulVec (x ω') (x ω')) (fun ω' ↦ y ω' • x ω') w ω +
        (1 / 2 : ℝ) * (y ω) ^ 2 := by
  rw [lsSampleLoss_def, sampleQuadObj_def, vecMulVec_self_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, dotProduct_comm w (x ω)]; ring

/-- `sampleQuadGrad` on `x(ω) x(ω)ᵀ` and `y(ω) x(ω)` coincides with `lsSampleGrad x y`. -/
theorem sampleQuadGrad_vecMulVec_eq_lsSampleGrad {d : ℕ} {Ω : Type*}
    (x : Ω → Fin d → ℝ) (y : Ω → ℝ) (w : Fin d → ℝ) (ω : Ω) :
    sampleQuadGrad (fun ω' ↦ Matrix.vecMulVec (x ω') (x ω')) (fun ω' ↦ y ω' • x ω') w ω =
      lsSampleGrad x y w ω := by
  rw [sampleQuadGrad_def, lsSampleGrad_def, vecMulVec_self_mulVec]
  ext i
  simp [dotProduct_comm (x ω) w, sub_mul]

/-- Population least-squares objective `(1 / 2) * 𝔼[(y - ⟨x, w⟩)²]` equals `quadObj H b w` plus
the irreducible constant `(1 / 2) * 𝔼[y²]`, where `H = 𝔼[x xᵀ]` and `b = 𝔼[y x]`. -/
theorem integral_lsSampleLoss_eq_quadObj_add_const {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {x : Ω → Fin d → ℝ} {y : Ω → ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    (hx2_int : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) μ)
    (hyx_int : ∀ i, Integrable (fun ω ↦ y ω * x ω i) μ)
    (hy2_int : Integrable (fun ω ↦ (y ω) ^ 2) μ)
    (hH : H = noiseCov μ x) (hb : ∀ i, b i = ∫ ω, y ω * x ω i ∂μ) (w : Fin d → ℝ) :
    (∫ ω, lsSampleLoss x y w ω ∂μ) = quadObj H b w + (1 / 2 : ℝ) * ∫ ω, (y ω) ^ 2 ∂μ := by
  let H_xi : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω' ↦ Matrix.vecMulVec (x ω') (x ω')
  let b_xi : Ω → Fin d → ℝ := fun ω' ↦ y ω' • x ω'
  have hH_int : ∀ i j, Integrable (fun ω ↦ H_xi ω i j) μ := fun i j ↦ by
    simpa only [H_xi, Matrix.vecMulVec_apply] using hx2_int i j
  have hb_int : ∀ i, Integrable (fun ω ↦ b_xi ω i) μ := fun i ↦ by
    simpa only [b_xi, Pi.smul_apply, smul_eq_mul] using hyx_int i
  have hH_exp : ∀ i j, (∫ ω, H_xi ω i j ∂μ) = H i j := fun i j ↦ by
    rw [hH, noiseCov_apply]
    simp only [H_xi, Matrix.vecMulVec_apply]
  have hb_exp : ∀ i, (∫ ω, b_xi ω i ∂μ) = b i := fun i ↦ by
    rw [hb i]
    simp only [b_xi, Pi.smul_apply, smul_eq_mul]
  have hsq_int : Integrable (fun ω ↦ sampleQuadObj H_xi b_xi w ω) μ := by
    have hq : Integrable (fun ω ↦ w ⬝ᵥ (H_xi ω *ᵥ w)) μ := by
      simp only [dotProduct, Matrix.mulVec]
      exact integrable_finsetSum _ fun i _ ↦ Integrable.const_mul
        (integrable_finsetSum _ fun j _ ↦ (hH_int i j).mul_const (w j)) (w i)
    have hl : Integrable (fun ω ↦ b_xi ω ⬝ᵥ w) μ := by
      simp only [dotProduct]
      exact integrable_finsetSum _ fun i _ ↦ (hb_int i).mul_const (w i)
    simp_rw [sampleQuadObj_def]
    exact (hq.const_mul (1 / 2 : ℝ)).sub hl
  have heq : (fun ω ↦ lsSampleLoss x y w ω) =
      fun ω ↦ sampleQuadObj H_xi b_xi w ω + (1 / 2 : ℝ) * (y ω) ^ 2 := by
    ext ω; exact lsSampleLoss_eq_sampleQuadObj_add_const x y w ω
  rw [heq, integral_add hsq_int (hy2_int.const_mul _), integral_const_mul,
    integral_sampleQuadObj_eq_quadObj μ hH_int hb_int hH_exp hb_exp w]

/-- Sample least-squares gradient identity under `y(ω) = ⟨w_*, x(ω)⟩ + ε(ω)`. -/
theorem lsSampleGrad_eq {d : ℕ} {Ω : Type*} (x : Ω → Fin d → ℝ) (y eps : Ω → ℝ)
    (w w_star : Fin d → ℝ) (ω : Ω) (hy : y ω = w_star ⬝ᵥ x ω + eps ω) :
    (x ω ⬝ᵥ w - y ω) • x ω = Matrix.vecMulVec (x ω) (x ω) *ᵥ (w - w_star) - eps ω • x ω := by
  rw [vecMulVec_self_mulVec, dotProduct_sub, dotProduct_comm (x ω) w_star, hy]
  ext; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma lsGradNoise_eq_sub_add {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Ω → Fin d → ℝ) (y eps : Ω → ℝ) (w w_star : Fin d → ℝ) (ω : Ω)
    (hy : y ω = w_star ⬝ᵥ x ω + eps ω) : lsGradNoise H x y w w_star ω =
      (H *ᵥ (w - w_star) - (x ω ⬝ᵥ (w - w_star)) • x ω) + eps ω • x ω := by
  have h := lsSampleGrad_eq x y eps w w_star ω hy
  rw [vecMulVec_self_mulVec] at h; rw [lsGradNoise_def, lsSampleGrad_def, h]; abel

private lemma lsGradNoise_coord_eq {d : ℕ} {Ω : Type*} {H : Matrix (Fin d) (Fin d) ℝ}
    {x : Ω → Fin d → ℝ} {y eps : Ω → ℝ} {w w_star : Fin d → ℝ}
    (hy : ∀ ω, y ω = w_star ⬝ᵥ x ω + eps ω) (i : Fin d) :
    (fun ω ↦ lsGradNoise H x y w w_star ω i) = fun ω ↦
      ((H *ᵥ (w - w_star)) i - (x ω ⬝ᵥ (w - w_star)) * x ω i) + eps ω * x ω i := by
  ext ω; have h := congr_fun (lsGradNoise_eq_sub_add H x y eps w w_star ω (hy ω)) i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h; exact h

private lemma mulVec_noiseCov_coord {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Ω → Fin d → ℝ} (hx2_int : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) μ)
    (u : Fin d → ℝ) (i : Fin d) : Integrable (fun ω ↦ (x ω ⬝ᵥ u) * x ω i) μ ∧
      (∫ ω, (x ω ⬝ᵥ u) * x ω i ∂μ) = (noiseCov μ x *ᵥ u) i := by
  have heq : (fun ω ↦ (x ω ⬝ᵥ u) * x ω i) = fun ω ↦ ∑ j : Fin d, (x ω i * x ω j) * u j := by
    ext ω; simp only [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; refine ⟨integrable_finsetSum _ fun j _ ↦ (hx2_int i j).mul_const (u j), ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (hx2_int i j).mul_const (u j)]
  simp only [Matrix.mulVec, dotProduct, noiseCov_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_mul_const _ _

private lemma euclidean_dotProduct_sq_le {d : ℕ} (v u : Fin d → ℝ) :
    (v ⬝ᵥ u) ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [dotProduct, Real.norm_eq_abs, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u

private lemma noiseCov_bilinear {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : ∀ i j, Integrable (fun ω ↦ v ω i * v ω j) μ) (z u : Fin d → ℝ) :
    Integrable (fun ω ↦ (z ⬝ᵥ v ω) * (v ω ⬝ᵥ u)) μ ∧
      (∫ ω, (z ⬝ᵥ v ω) * (v ω ⬝ᵥ u) ∂μ) = z ⬝ᵥ (noiseCov μ v *ᵥ u) := by
  have hexp : (fun ω ↦ (z ⬝ᵥ v ω) * (v ω ⬝ᵥ u)) =
      fun ω ↦ ∑ i : Fin d, z i * ∑ j : Fin d, (v ω i * v ω j) * u j := by
    ext ω; simp only [dotProduct]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint (i : Fin d) : Integrable (fun ω ↦ z i * ∑ j : Fin d, (v ω i * v ω j) * u j) μ :=
    Integrable.const_mul (integrable_finsetSum _ fun j _ ↦ (hv i j).mul_const (u j)) (z i)
  refine ⟨hexp ▸ integrable_finsetSum _ fun i _ ↦ hint i, ?_⟩
  rw [hexp, noiseCov_def, integral_finsetSum _ fun i _ ↦ hint i]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hv i j).mul_const (u j)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_mul_const _ _

private lemma noiseCov_quadratic_form {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : ∀ i j, Integrable (fun ω ↦ v ω i * v ω j) μ) (z : Fin d → ℝ) :
    Integrable (fun ω ↦ (z ⬝ᵥ v ω) ^ 2) μ ∧
      z ⬝ᵥ (noiseCov μ v *ᵥ z) = ∫ ω, (z ⬝ᵥ v ω) ^ 2 ∂μ := by
  have hsq : (fun ω ↦ (z ⬝ᵥ v ω) ^ 2) = fun ω ↦ (z ⬝ᵥ v ω) * (v ω ⬝ᵥ z) := by
    ext ω; rw [sq, dotProduct_comm (v ω) z]
  exact ⟨hsq ▸ (noiseCov_bilinear hv z z).1, (hsq ▸ (noiseCov_bilinear hv z z).2).symm⟩

private lemma posSemidef_sub_weighted_cov_qf {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Matrix (Fin d) (Fin d) ℝ} {x : Ω → Fin d → ℝ} {c : Ω → ℝ} {α : ℝ}
    (hc_int : ∀ i j, Integrable (fun ω ↦ c ω ^ 2 * (x ω i * x ω j)) μ)
    (hcov : (α • H - Matrix.of fun i j ↦ ∫ ω, c ω ^ 2 * (x ω i * x ω j) ∂μ).PosSemidef)
    (z : Fin d → ℝ) : Integrable (fun ω ↦ (z ⬝ᵥ (c ω • x ω)) ^ 2) μ ∧
      (∫ ω, (z ⬝ᵥ (c ω • x ω)) ^ 2 ∂μ) ≤ α * (z ⬝ᵥ (H *ᵥ z)) := by
  have hv_int : ∀ i j, Integrable (fun ω ↦ (c ω • x ω) i * (c ω • x ω) j) μ := fun i j ↦
    (show (fun ω ↦ (c ω • x ω) i * (c ω • x ω) j) = fun ω ↦ c ω ^ 2 * (x ω i * x ω j) by
      ext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring) ▸ hc_int i j
  obtain ⟨hsq_int, heq⟩ := noiseCov_quadratic_form hv_int z
  have h0 := hcov.dotProduct_mulVec_nonneg z
  rw [show (Matrix.of fun i j ↦ ∫ ω, c ω ^ 2 * (x ω i * x ω j) ∂μ) =
      noiseCov μ (fun ω ↦ c ω • x ω) by
    ext; simp only [Matrix.of_apply, noiseCov_apply, Pi.smul_apply, smul_eq_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)] at h0
  change 0 ≤ z ⬝ᵥ ((α • H - noiseCov μ (fun ω ↦ c ω • x ω)) *ᵥ z) at h0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    heq] at h0
  exact ⟨hsq_int, by linarith⟩

/-- Under `H = 𝔼[x xᵀ]` and `𝔼[ε x] = 0` on a probability space, the least-squares gradient noise
is integrable and mean-zero at every `w`. -/
theorem lsGradNoise_unbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : Matrix (Fin d) (Fin d) ℝ} {x : Ω → Fin d → ℝ} {y eps : Ω → ℝ}
    {w w_star : Fin d → ℝ} (hH : H = noiseCov μ x) (hy : ∀ ω, y ω = w_star ⬝ᵥ x ω + eps ω)
    (hx2_int : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) μ)
    (heps_int : ∀ i, Integrable (fun ω ↦ eps ω * x ω i) μ)
    (heps_zero : ∀ i, (∫ ω, eps ω * x ω i ∂μ) = 0) (i : Fin d) :
    Integrable (fun ω ↦ lsGradNoise H x y w w_star ω i) μ ∧
      (∫ ω, lsGradNoise H x y w w_star ω i ∂μ) = 0 := by
  obtain ⟨hux_int, hux_eq⟩ := mulVec_noiseCov_coord hx2_int (w - w_star) i
  rw [lsGradNoise_coord_eq hy i]
  have hf1 : Integrable (fun ω ↦ (H *ᵥ (w - w_star)) i - (x ω ⬝ᵥ (w - w_star)) * x ω i) μ :=
    (integrable_const _).sub hux_int
  refine ⟨hf1.add (heps_int i), ?_⟩
  rw [integral_add hf1 (heps_int i), integral_sub (integrable_const _) hux_int, integral_const,
    probReal_univ, one_smul, hux_eq, heps_zero i, hH]; ring

/-- Under `H = 𝔼[x xᵀ] ≻ 0`, `y = ⟨w_*, x⟩ + ε`, `b = 𝔼[y x]`, and residual-feature
orthogonality `𝔼[ε x] = 0`, the quadratic optimum `quadOptimum H b` equals `w_*`. -/
theorem quadOptimum_ls_eq_of_orthog {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH_pos : H.PosDef)
    {x : Ω → Fin d → ℝ} {y eps : Ω → ℝ} {b w_star : Fin d → ℝ}
    (hH : H = noiseCov μ x) (hy : ∀ ω, y ω = w_star ⬝ᵥ x ω + eps ω)
    (hb : ∀ i, b i = ∫ ω, y ω * x ω i ∂μ)
    (hx2_int : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) μ)
    (heps_int : ∀ i, Integrable (fun ω ↦ eps ω * x ω i) μ)
    (heps_zero : ∀ i, (∫ ω, eps ω * x ω i ∂μ) = 0) :
    quadOptimum H b = w_star := by
  have hHb : H *ᵥ w_star = b := by
    ext i
    obtain ⟨hux_int, hux_eq⟩ := mulVec_noiseCov_coord hx2_int w_star i
    have hfun : (fun ω ↦ y ω * x ω i) =
        fun ω ↦ (x ω ⬝ᵥ w_star) * x ω i + eps ω * x ω i := by
      ext ω; rw [hy ω, dotProduct_comm w_star (x ω), add_mul]
    rw [hb i, hfun, integral_add hux_int (heps_int i), hux_eq, heps_zero i, add_zero, hH]
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit
  rw [quadOptimum_def, ← hHb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet,
    Matrix.one_mulVec]

/-- Entrywise second-moment integrability of least-squares gradient noise. -/
theorem lsGradNoise_integrable_mul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : Matrix (Fin d) (Fin d) ℝ} {x : Ω → Fin d → ℝ} {y eps : Ω → ℝ}
    {w w_star : Fin d → ℝ} (hy : ∀ ω, y ω = w_star ⬝ᵥ x ω + eps ω)
    (hx2_int : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) μ)
    (hx4_int : ∀ i j, Integrable (fun ω ↦ ‖WithLp.toLp 2 (x ω)‖ ^ 2 * (x ω i * x ω j)) μ)
    (heps_int : ∀ i, Integrable (fun ω ↦ eps ω * x ω i) μ)
    (heps2_int : ∀ i j, Integrable (fun ω ↦ eps ω ^ 2 * (x ω i * x ω j)) μ) (i j : Fin d) :
    Integrable (fun ω ↦ lsGradNoise H x y w w_star ω i * lsGradNoise H x y w w_star ω j) μ := by
  let u := w - w_star
  have hn_meas (k : Fin d) : AEStronglyMeasurable (fun ω ↦ lsGradNoise H x y w w_star ω k) μ := by
    rw [lsGradNoise_coord_eq hy k]
    exact (((integrable_const _).sub (mulVec_noiseCov_coord hx2_int u k).1).add
      (heps_int k)).aestronglyMeasurable
  have hn_sq (k : Fin d) : Integrable (fun ω ↦ (lsGradNoise H x y w w_star ω k) ^ 2) μ := by
    refine Integrable.mono' (((integrable_const (4 * ((H *ᵥ u) k) ^ 2)).add
      ((hx4_int k k).const_mul (4 * ‖WithLp.toLp 2 u‖ ^ 2))).add ((heps2_int k k).const_mul 2))
      ((hn_meas k).pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn_eq := congr_fun (lsGradNoise_eq_sub_add H x y eps w w_star ω (hy ω)) k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn_eq ⊢
    have hcs : ((x ω ⬝ᵥ u) * x ω k) ^ 2 ≤
        ‖WithLp.toLp 2 u‖ ^ 2 * (‖WithLp.toLp 2 (x ω)‖ ^ 2 * (x ω k * x ω k)) := by
      nlinarith [euclidean_dotProduct_sq_le (x ω) u, sq_nonneg (x ω k)]
    rw [hn_eq]; dsimp only [u] at hcs ⊢
    nlinarith [sq_nonneg (((H *ᵥ u) k - (x ω ⬝ᵥ u) * x ω k) - eps ω * x ω k),
      sq_nonneg ((H *ᵥ u) k + (x ω ⬝ᵥ u) * x ω k)]
  refine Integrable.mono' ((hn_sq i).add (hn_sq j)) ((hn_meas i).mul (hn_meas j))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total 0 (lsGradNoise H x y w w_star ω i * lsGradNoise H x y w w_star ω j) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (lsGradNoise H x y w w_star ω i - lsGradNoise H x y w w_star ω j)]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (lsGradNoise H x y w w_star ω i + lsGradNoise H x y w w_star ω j)]

/-- Least-squares gradient-noise covariance bound on `‖w - w_*‖₂ ≤ D`: under `𝔼[ε² x xᵀ] ≼ σ̃² H`
and `𝔼[‖x‖₂² x xᵀ] ≼ R² H` where `H = 𝔼[x xᵀ]`, `𝔼[n nᵀ] ≼ (2 R² D² + 2 σ̃²) H`. -/
theorem lsGradNoise_cov_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : Matrix (Fin d) (Fin d) ℝ} {x : Ω → Fin d → ℝ} {y eps : Ω → ℝ}
    {w w_star : Fin d → ℝ} {σ_tilde R D : ℝ} (hH : H = noiseCov μ x)
    (hy : ∀ ω, y ω = w_star ⬝ᵥ x ω + eps ω)
    (hx2_int : ∀ i j, Integrable (fun ω ↦ x ω i * x ω j) μ)
    (hx4_int : ∀ i j, Integrable (fun ω ↦ ‖WithLp.toLp 2 (x ω)‖ ^ 2 * (x ω i * x ω j)) μ)
    (heps_int : ∀ i, Integrable (fun ω ↦ eps ω * x ω i) μ)
    (heps2_int : ∀ i j, Integrable (fun ω ↦ eps ω ^ 2 * (x ω i * x ω j)) μ)
    (heps_cov :
      (σ_tilde ^ 2 • H - Matrix.of fun i j ↦ ∫ ω, eps ω ^ 2 * (x ω i * x ω j) ∂μ).PosSemidef)
    (hx_cov : (R ^ 2 • H -
      Matrix.of fun i j ↦ ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 * (x ω i * x ω j) ∂μ).PosSemidef)
    (hw : ‖WithLp.toLp 2 (w - w_star)‖ ≤ D) :
    ((2 * R ^ 2 * D ^ 2 + 2 * σ_tilde ^ 2) • H -
      noiseCov μ (lsGradNoise H x y w w_star)).PosSemidef := by
  let u := w - w_star; let n := lsGradNoise H x y w w_star
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr rfl) (by rw [hH]; ext; simp [noiseCov_apply,
      mul_comm])).sub (by ext; simp [noiseCov_apply, mul_comm])) fun z ↦ ?_
  change 0 ≤ z ⬝ᵥ (((2 * R ^ 2 * D ^ 2 + 2 * σ_tilde ^ 2) • H - noiseCov μ n) *ᵥ z)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg]
  obtain ⟨hn_sq_int, hcov_qf⟩ := noiseCov_quadratic_form
    (lsGradNoise_integrable_mul (H := H) (w := w) μ hy hx2_int hx4_int heps_int heps2_int) z
  obtain ⟨heps_dom_int, heps_qf⟩ := posSemidef_sub_weighted_cov_qf heps2_int heps_cov z
  obtain ⟨hZ2_dom_int, hx4_qf⟩ := posSemidef_sub_weighted_cov_qf hx4_int hx_cov z
  let m : ℝ := z ⬝ᵥ (H *ᵥ u); let Z : Ω → ℝ := fun ω ↦ (z ⬝ᵥ x ω) * (x ω ⬝ᵥ u)
  obtain ⟨hZ_int, hZ_mean⟩ : Integrable Z μ ∧ (∫ ω, Z ω ∂μ) = m := by
    simpa [Z, m, hH] using noiseCov_bilinear hx2_int z u
  have hZ2_le : ∀ ω, Z ω ^ 2 ≤ D ^ 2 * (z ⬝ᵥ (‖WithLp.toLp 2 (x ω)‖ • x ω)) ^ 2 := fun ω ↦ by
    have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h1 := mul_le_mul_of_nonneg_left ((euclidean_dotProduct_sq_le (x ω) u).trans
      (mul_le_mul_of_nonneg_left hu_sq (sq_nonneg _))) (sq_nonneg (z ⬝ᵥ x ω))
    rw [show (z ⬝ᵥ (‖WithLp.toLp 2 (x ω)‖ • x ω)) ^ 2 =
      ‖WithLp.toLp 2 (x ω)‖ ^ 2 * (z ⬝ᵥ x ω) ^ 2 by simp only [dotProduct_smul, smul_eq_mul]; ring]
    dsimp only [Z]; rw [mul_pow]; linarith
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ := Integrable.mono' (hZ2_dom_int.const_mul (D ^ 2))
    (hZ_int.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hZ2_le ω)
  have ha_eq : (fun ω ↦ (m - Z ω) ^ 2) = fun ω ↦ (m ^ 2 - (2 * m) * Z ω) + Z ω ^ 2 := by ext; ring
  have hf1_int : Integrable (fun ω ↦ m ^ 2 - (2 * m) * Z ω) μ :=
    (integrable_const _).sub (hZ_int.const_mul _)
  have ha_int : Integrable (fun ω ↦ (m - Z ω) ^ 2) μ := ha_eq ▸ hf1_int.add hZ2_int
  have ha_var : (∫ ω, (m - Z ω) ^ 2 ∂μ) ≤ D ^ 2 * (R ^ 2 * (z ⬝ᵥ (H *ᵥ z))) := by
    have hexp : (∫ ω, (m - Z ω) ^ 2 ∂μ) = (∫ ω, Z ω ^ 2 ∂μ) - m ^ 2 := by
      rw [ha_eq, integral_add hf1_int hZ2_int, integral_sub (integrable_const _)
        (hZ_int.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
        hZ_mean]; ring
    have hmono := integral_mono hZ2_int (hZ2_dom_int.const_mul (D ^ 2)) hZ2_le
    rw [integral_const_mul] at hmono
    nlinarith [sq_nonneg m, mul_le_mul_of_nonneg_left hx4_qf (sq_nonneg D)]
  have hpt : ∀ ω, (z ⬝ᵥ n ω) ^ 2 ≤ 2 * (m - Z ω) ^ 2 + 2 * (z ⬝ᵥ (eps ω • x ω)) ^ 2 := fun ω ↦ by
    have hn_dot : z ⬝ᵥ n ω = (m - Z ω) + z ⬝ᵥ (eps ω • x ω) := by
      change z ⬝ᵥ lsGradNoise H x y w w_star ω = _
      rw [lsGradNoise_eq_sub_add H x y eps w w_star ω (hy ω), dotProduct_add, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, mul_comm (x ω ⬝ᵥ u)]
    rw [hn_dot]; nlinarith [sq_nonneg ((m - Z ω) - z ⬝ᵥ (eps ω • x ω))]
  have hsum := integral_mono hn_sq_int ((ha_int.const_mul 2).add (heps_dom_int.const_mul 2)) hpt
  simp only [Pi.add_apply] at hsum
  rw [integral_add (ha_int.const_mul 2) (heps_dom_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hsum
  rw [hcov_qf]; linarith

/-- Full translation of Remark 1 (`main.tex:414–426`): given a pairwise-independent stream of
least-squares observations `(x_t, y_t)` with `y_t = ⟨w_*, x_t⟩ + ε_t`, `H = 𝔼[x_t x_tᵀ]`,
`𝔼[ε_t x_t] = 0`, `𝔼[ε_t² x_t x_tᵀ] ≼ σ̃² H`, `𝔼[‖x_t‖₂² x_t x_tᵀ] ≼ R² H`, and iterates `w_t`
in the ball `‖w_t - w_*‖₂ ≤ D`, the induced gradient noise `lsGradNoise H (x t) (y t) (w t) w_*`
satisfies `IsPairwiseIndepNoise`, `IsUnbiasedNoise`, and
`IsAnisotropicNoise μP H (Real.sqrt (2 * R ^ 2 * D ^ 2 + 2 * σ_tilde ^ 2))`. -/
theorem remark1_lsGradNoise_anisotropic {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} {x : ℕ → Ω → Fin d → ℝ}
    {y eps : ℕ → Ω → ℝ} {w : ℕ → Fin d → ℝ} {w_star : Fin d → ℝ} {σ_tilde R D : ℝ}
    (hind : Pairwise fun s t ↦
      IndepFun (fun ω ↦ (x s ω, y s ω)) (fun ω ↦ (x t ω, y t ω)) μP)
    (hH : ∀ t, H = noiseCov μP (x t)) (hy : ∀ t ω, y t ω = w_star ⬝ᵥ x t ω + eps t ω)
    (hx2_int : ∀ t i j, Integrable (fun ω ↦ x t ω i * x t ω j) μP)
    (hx4_int : ∀ t i j,
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (x t ω)‖ ^ 2 * (x t ω i * x t ω j)) μP)
    (heps_int : ∀ t i, Integrable (fun ω ↦ eps t ω * x t ω i) μP)
    (heps_zero : ∀ t i, (∫ ω, eps t ω * x t ω i ∂μP) = 0)
    (heps2_int : ∀ t i j, Integrable (fun ω ↦ eps t ω ^ 2 * (x t ω i * x t ω j)) μP)
    (heps_cov : ∀ t,
      (σ_tilde ^ 2 • H - Matrix.of fun i j ↦ ∫ ω, eps t ω ^ 2 * (x t ω i * x t ω j) ∂μP).PosSemidef)
    (hx_cov : ∀ t, (R ^ 2 • H -
      Matrix.of fun i j ↦
        ∫ ω, ‖WithLp.toLp 2 (x t ω)‖ ^ 2 * (x t ω i * x t ω j) ∂μP).PosSemidef)
    (hw : ∀ t, ‖WithLp.toLp 2 (w t - w_star)‖ ≤ D) :
    let noise : ℕ → Ω → Fin d → ℝ := fun t ω ↦ lsGradNoise H (x t) (y t) (w t) w_star ω
    IsPairwiseIndepNoise μP noise ∧ IsUnbiasedNoise μP noise ∧
      IsAnisotropicNoise μP H (Real.sqrt (2 * R ^ 2 * D ^ 2 + 2 * σ_tilde ^ 2)) noise := by
  dsimp only
  rw [isPairwiseIndepNoise_iff, isUnbiasedNoise_iff, isAnisotropicNoise_iff]
  refine ⟨?_, fun t i ↦ lsGradNoise_unbiased μP (hH t) (hy t) (hx2_int t) (heps_int t)
      (heps_zero t) i,
    ⟨fun t i j ↦ lsGradNoise_integrable_mul μP (hy t) (hx2_int t) (hx4_int t) (heps_int t)
      (heps2_int t) i j, fun t ↦ ?_⟩⟩
  · intro s t hst
    let g : ℕ → (Fin d → ℝ) × ℝ → Fin d → ℝ :=
      fun k p ↦ H *ᵥ (w k - w_star) - (p.1 ⬝ᵥ w k - p.2) • p.1
    have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
      exact measurable_const.sub ((Measurable.sub
        (Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp measurable_fst).mul measurable_const)
        measurable_snd).mul ((measurable_pi_apply i).comp measurable_fst))
    simpa only [g, Function.comp_def, lsGradNoise_def, lsSampleGrad_def] using
      (hind hst).comp (hg_meas s) (hg_meas t)
  · have hsq : Real.sqrt (2 * R ^ 2 * D ^ 2 + 2 * σ_tilde ^ 2) ^ 2 =
        2 * R ^ 2 * D ^ 2 + 2 * σ_tilde ^ 2 := Real.sq_sqrt (by positivity)
    rw [hsq]
    exact lsGradNoise_cov_bound μP (hH t) (hy t) (hx2_int t) (hx4_int t) (heps_int t)
      (heps2_int t) (heps_cov t) (hx_cov t) (hw t)

/-- Source erratum counterexample for Remark 1 (`main.tex:414–426`): without the tacit
regression orthogonality condition `𝔼[ε x] = 0`, all literal conditions of Remark 1 and
`‖w - w_*‖₂ ≤ D` hold on `d = 1` (`H = 1 ≻ 0`, `σ̃ = R = D = 1`), yet `quadOptimum H b ≠ w_*` and
the gradient noise fails to be mean-zero. -/
theorem remark1_unbiased_fails_without_residual_orthog :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (b w w_star : Fin 1 → ℝ)
      (x : Unit → Fin 1 → ℝ) (y eps : Unit → ℝ) (σ_tilde R D : ℝ),
      let μP : Measure Unit := Measure.dirac ()
      H.PosDef ∧ H = noiseCov μP x ∧ (∀ i, b i = ∫ ω, y ω * x ω i ∂μP) ∧
      (∀ ω, y ω = w_star ⬝ᵥ x ω + eps ω) ∧
      (σ_tilde ^ 2 • H - Matrix.of fun i j ↦ ∫ ω, eps ω ^ 2 * (x ω i * x ω j) ∂μP).PosSemidef ∧
      (R ^ 2 • H - Matrix.of fun i j ↦
        ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 * (x ω i * x ω j) ∂μP).PosSemidef ∧
      ‖WithLp.toLp 2 (w - w_star)‖ ≤ D ∧
      quadOptimum H b ≠ w_star ∧
      (∫ ω, lsGradNoise H x y w w_star ω 0 ∂μP) ≠ 0 := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, 1,
    Matrix.PosDef.one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [noiseCov_apply]
  · intro i; simp
  · intro _; simp
  · have hzero : (1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        Matrix.of (fun i j ↦ ∫ ω, (1 : ℝ) ^ 2 * ((1 : ℝ) * 1) ∂Measure.dirac ()) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp
    simpa only [hzero] using Matrix.PosSemidef.zero
  · have hxnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hzero : (1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        Matrix.of (fun i j ↦ ∫ ω, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 *
          ((1 : ℝ) * 1) ∂Measure.dirac ()) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [hxnorm]
    simpa only [hzero] using Matrix.PosSemidef.zero
  · simp
  · intro h
    have h0 := congr_fun h 0
    simp [quadOptimum_def] at h0
  · simp [lsGradNoise_apply]

/-! ### 4. Suboptimality of Vanilla SGD on Anisotropic Quadratics -/

/-- Worst-case diagonal Hessian `diag(L, μ, ..., μ)` on `ℝ^d`. -/
def sgdHardHessian (μ L : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun j : Fin d ↦ if j.val = 0 then L else μ

theorem sgdHardHessian_def (μ L : ℝ) (d : ℕ) :
    sgdHardHessian μ L d = Matrix.diagonal fun j : Fin d ↦ if j.val = 0 then L else μ := by rfl

@[simp, grind =] theorem sgdHardHessian_apply (μ L : ℝ) (d : ℕ) (i j : Fin d) :
    sgdHardHessian μ L d i j =
      Matrix.diagonal (fun k : Fin d ↦ if k.val = 0 then L else μ) i j := by rfl

/-- Constant initialization vector `(c₀, ..., c₀) ∈ ℝ^d` for the vanilla SGD lower bound. -/
def sgdHardInit (c₀ : ℝ) (d : ℕ) : Fin d → ℝ := fun _ ↦ c₀

theorem sgdHardInit_def (c₀ : ℝ) (d : ℕ) : sgdHardInit c₀ d = fun _ ↦ c₀ := by rfl

@[simp, grind =]
theorem sgdHardInit_apply (c₀ : ℝ) (d : ℕ) (j : Fin d) : sgdHardInit c₀ d j = c₀ := by rfl

/-- `sgdHardHessian μ L d` is symmetric/Hermitian for all `μ, L, d`. -/
theorem sgdHardHessian_isHermitian (μ L : ℝ) (d : ℕ) : (sgdHardHessian μ L d).IsHermitian := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [sgdHardHessian_apply, hij, Ne.symm hij]

/-- `sgdHardHessian μ L d` is positive definite whenever `0 < μ` and `0 < L`. -/
theorem sgdHardHessian_posDef {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (d : ℕ) :
    (sgdHardHessian μ L d).PosDef := by
  rw [sgdHardHessian_def, Matrix.posDef_diagonal_iff]; intro j; split_ifs <;> assumption

private lemma sortedEigenvalues_sgdHardHessian {d : ℕ} {μ L : ℝ} (hμL : μ ≤ L)
    (hH : (sgdHardHessian μ L d).IsHermitian) :
    sortedEigenvalues hH = fun j : Fin d ↦ if j.val = 0 then L else μ := by
  have hanti : Antitone (fun j : Fin d ↦ if j.val = 0 then L else μ) := fun i j hij ↦ by
    change (if j.val = 0 then L else μ) ≤ (if i.val = 0 then L else μ)
    have h := Fin.le_def.mp hij; split_ifs <;> first | exact le_rfl | exact hμL | omega
  have hH' : (Matrix.diagonal fun j : Fin d ↦ if j.val = 0 then L else μ).IsHermitian := by
    rwa [sgdHardHessian_def] at hH
  rw [show sortedEigenvalues hH = sortedEigenvalues hH' by congr 1,
    sortedEigenvalues_diagonal_of_antitone hanti]

/-- Largest eigenvalue of `sgdHardHessian μ L d` equals `L` when `μ ≤ L` and `d ≥ 1`. -/
theorem sgdHardHessian_maxEigenvalue {d : ℕ} [NeZero d] {μ L : ℝ} (hμL : μ ≤ L)
    (hH : (sgdHardHessian μ L d).IsHermitian) : maxEigenvalue hH = L := by
  rw [maxEigenvalue_def, sortedEigenvalues_sgdHardHessian hμL hH]; simp

/-- Smallest eigenvalue of `sgdHardHessian μ L d` equals `μ` when `μ ≤ L` and `d ≥ 2`. -/
theorem sgdHardHessian_minEigenvalue {d : ℕ} [NeZero d] {μ L : ℝ} (hμL : μ ≤ L) (hd : 2 ≤ d)
    (hH : (sgdHardHessian μ L d).IsHermitian) : minEigenvalue hH = μ := by
  rw [minEigenvalue_def, sortedEigenvalues_sgdHardHessian hμL hH]; simp [show d - 1 ≠ 0 by omega]

/-- Condition number of `sgdHardHessian μ L d` equals `κ` for `0 < μ`, `1 ≤ κ`, `L = κ * μ`,
`d ≥ 2`. -/
theorem sgdHardHessian_condNum {d : ℕ} [NeZero d] {μ L κ : ℝ} (hμ : 0 < μ) (hκ : 1 ≤ κ)
    (hL : L = κ * μ) (hd : 2 ≤ d) (hH : (sgdHardHessian μ L d).IsHermitian) : condNum hH = κ := by
  have hμL : μ ≤ L := by nlinarith
  rw [condNum_def, sgdHardHessian_maxEigenvalue hμL hH, sgdHardHessian_minEigenvalue hμL hd hH,
    hL, mul_div_cancel_right₀ _ hμ.ne']

/-- Minimizer `quadOptimum H 0` at zero linear term equals `0`. -/
@[simp] theorem sgdHardHessian_quadOptimum {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    quadOptimum H 0 = 0 := by rw [quadOptimum_def, Matrix.mulVec_zero]

private lemma quadObj_sgdHardHessian_const_tail {d : ℕ} [NeZero d] (μ L : ℝ) {w : Fin d → ℝ}
    {c : ℝ} (hw : ∀ j : Fin d, j.val ≠ 0 → w j = c) : quadObj (sgdHardHessian μ L d) 0 w =
      (1 / 2 : ℝ) * (L * (w ⟨0, Nat.pos_of_ne_zero NeZero.out⟩) ^ 2 +
        μ * ((d : ℝ) - 1) * c ^ 2) := by
  let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
  have h1 : 1 ≤ d := Nat.pos_of_ne_zero NeZero.out
  rw [quadObj_def, zero_dotProduct, sub_zero, sgdHardHessian_def,
    show w ⬝ᵥ (Matrix.diagonal (fun j : Fin d ↦ if j.val = 0 then L else μ) *ᵥ w) =
      ∑ j : Fin d, (if j.val = 0 then L else μ) * (w j) ^ 2 by
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have herase : (∑ j ∈ Finset.univ.erase j₀, (if j.val = 0 then L else μ) * (w j) ^ 2) =
      μ * ((d : ℝ) - 1) * c ^ 2 := by
    have hterm : ∀ j ∈ Finset.univ.erase j₀,
        (if j.val = 0 then L else μ) * (w j) ^ 2 = μ * c ^ 2 := fun j hj ↦ by
      have hj0 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      simp [hj0, hw j hj0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, Nat.cast_sub h1]; ring
  dsimp only [j₀] at herase ⊢; simp only [↓reduceIte, herase]

/-- Initial excess risk on `sgdHardHessian μ L d` at `sgdHardInit c₀ d` is strictly positive. -/
theorem sgdHardInit_excess_pos {d : ℕ} [NeZero d] {μ L c₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hc₀ : c₀ ≠ 0) : 0 < quadObj (sgdHardHessian μ L d) 0 (sgdHardInit c₀ d) -
      quadObj (sgdHardHessian μ L d) 0 (quadOptimum (sgdHardHessian μ L d) 0) := by
  rw [sgdHardHessian_quadOptimum,
    quadObj_sgdHardHessian_const_tail μ L (w := sgdHardInit c₀ d) (c := c₀) (fun _ _ ↦ rfl)]
  simp only [quadObj_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero,
    sgdHardInit_apply]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (n := d) NeZero.out
  nlinarith [sq_pos_of_ne_zero hc₀, mul_nonneg hμ.le (sub_nonneg.mpr hd1)]

/-- Identically zero gradient noise is pairwise independent on any probability space. -/
theorem zeroNoise_isPairwiseIndep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    [IsProbabilityMeasure μP] : IsPairwiseIndepNoise μP (fun (_ : ℕ) (_ : Ω) (_ : Fin d) ↦ 0) :=
  (isPairwiseIndepNoise_iff _ _).mpr fun _ _ _ ↦ indepFun_const_left _ _

/-- Identically zero gradient noise is integrable and unbiased on any measure space. -/
theorem zeroNoise_isUnbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω) :
    IsUnbiasedNoise μP (fun (_ : ℕ) (_ : Ω) (_ : Fin d) ↦ 0) :=
  (isUnbiasedNoise_iff _ _).mpr fun _ _ ↦ ⟨integrable_zero _ _ _, integral_zero Ω ℝ⟩

/-- Identically zero gradient noise satisfies the anisotropic second-moment bound for every `σ`. -/
theorem zeroNoise_isAnisotropic {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (σ : ℝ) :
    IsAnisotropicNoise μP H σ (fun (_ : ℕ) (_ : Ω) (_ : Fin d) ↦ 0) := by
  rw [isAnisotropicNoise_iff]; refine ⟨fun _ _ _ ↦ by simp, fun _ ↦ ?_⟩
  rw [show noiseCov μP (fun (_ : Ω) (_ : Fin d) ↦ (0 : ℝ)) = 0 by ext; simp [noiseCov_apply],
    sub_zero]; exact hH.smul (sq_nonneg σ)

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1mx : 0 < 1 - x := by linarith
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  refine inv_le_of_inv_le₀ h1mx ((?_ : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x))).trans
    (Real.exp_le_exp.mpr ((div_le_iff₀ h1mx).mpr (by nlinarith))))
  simpa [show (1 - x)⁻¹ = x / (1 - x) + 1 by field_simp [h1mx.ne']; ring] using
    Real.add_one_le_exp (x / (1 - x))

private lemma sgdIter_sgdHardHessian_apply {d : ℕ} {Ω : Type*} (μ L c₀ : ℝ) (η : ℕ → ℝ)
    (M t : ℕ) (ω : Ω) (j : Fin d) :
    sgdIter (sgdHardHessian μ L d) 0 η M (fun _ _ _ ↦ 0) (fun _ ↦ sgdHardInit c₀ d) t ω j =
      c₀ * ∏ s ∈ Finset.range t, (1 - η s * (if j.val = 0 then L else μ)) := by
  induction t with
  | zero => simp [sgdHardInit_apply]
  | succ t ih =>
    have hmb : minibatchNoise M (fun (_ : ℕ) (_ : Ω) (_ : Fin d) ↦ (0 : ℝ)) t ω = 0 := by
      ext; simp [minibatchNoise_apply]
    have hmv (v : Fin d → ℝ) : (sgdHardHessian μ L d *ᵥ v) j =
        (if j.val = 0 then L else μ) * v j := by simp [sgdHardHessian_def, Matrix.mulVec_diagonal]
    rw [sgdIter_succ, hmb, sgdStep_def, sub_zero, quadGrad_def, sub_zero]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmv, ih, Finset.prod_range_succ]; ring

/-- Explicit vanilla SGD suboptimality lower bound on `sgdHardHessian μ L d` for batch size
`M ≥ 1`. -/
theorem quadObj_sgdHardHessian_lower_bound {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {μ L κ c₀ : ℝ}
    (hμ : 0 < μ) (hκ : 4 ≤ κ) (hL : L = κ * μ) (hd : κ + 1 ≤ (d : ℝ)) (hc₀ : c₀ ≠ 0)
    {M : ℕ} (_hM : 1 ≤ M) (η : ℕ → ℝ) (T : ℕ) (hη : ∀ t < T, η t ≤ 2 / L) :
    ((quadObj (sgdHardHessian μ L d) 0 (sgdHardInit c₀ d) -
          quadObj (sgdHardHessian μ L d) 0 (quadOptimum (sgdHardHessian μ L d) 0)) / 2) *
        Real.exp (-(8 * (T : ℝ) / condNum (sgdHardHessian_isHermitian μ L d))) ≤
      ∫ ω, (quadObj (sgdHardHessian μ L d) 0
          (sgdIter (sgdHardHessian μ L d) 0 η M (fun _ _ _ ↦ 0) (fun _ ↦ sgdHardInit c₀ d) T ω) -
        quadObj (sgdHardHessian μ L d) 0 (quadOptimum (sgdHardHessian μ L d) 0)) ∂μP := by
  let H := sgdHardHessian μ L d; let w₀ := sgdHardInit c₀ d
  have hd_nat : 5 ≤ d := by exact_mod_cast (show (5 : ℝ) ≤ (d : ℝ) by linarith)
  rw [sgdHardHessian_condNum hμ (by linarith) hL (by omega) (sgdHardHessian_isHermitian μ L d)]
  have hL_pos : 0 < L := by nlinarith
  have hκ_pos : 0 < κ := by linarith
  have hexp_step : Real.exp (-2 * (2 / κ)) ≤ 1 - 2 / κ :=
    exp_neg_two_mul_le_one_sub (by positivity) ((div_le_div_iff₀ hκ_pos two_pos).mpr (by linarith))
  have hprod_ge : Real.exp (-(4 * (T : ℝ) / κ)) ≤ ∏ s ∈ Finset.range T, (1 - η s * μ) := by
    rw [show Real.exp (-(4 * (T : ℝ) / κ)) = ∏ _s ∈ Finset.range T, Real.exp (-2 * (2 / κ)) by
      rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; ring]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun s hs ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hη s (Finset.mem_range.mp hs)) hμ.le
    have h2 : (2 / L) * μ = 2 / κ := by rw [hL]; field_simp [hμ.ne', hκ_pos.ne']
    linarith
  have hprod_sq : Real.exp (-(8 * (T : ℝ) / κ)) ≤ (∏ s ∈ Finset.range T, (1 - η s * μ)) ^ 2 := by
    rw [show -(8 * (T : ℝ) / κ) = -(4 * (T : ℝ) / κ) + -(4 * (T : ℝ) / κ) by ring, Real.exp_add,
      ← sq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hprod_ge 2
  let vT : Fin d → ℝ := fun j ↦ c₀ * ∏ s ∈ Finset.range T, (1 - η s * if j.val = 0 then L else μ)
  have hval_eq : (fun ω : Ω ↦ quadObj H 0
      (sgdIter H 0 η M (fun _ _ _ ↦ 0) (fun _ ↦ w₀) T ω) - quadObj H 0 (quadOptimum H 0)) =
      fun _ ↦ quadObj H 0 vT - quadObj H 0 (quadOptimum H 0) := by
    ext ω; congr 2; ext j; exact sgdIter_sgdHardHessian_apply μ L c₀ η M T ω j
  rw [hval_eq, integral_const, probReal_univ, one_smul]; simp only [sgdHardHessian_quadOptimum, H]
  rw [quadObj_sgdHardHessian_const_tail μ L (w := w₀) (c := c₀) (fun _ _ ↦ rfl),
    quadObj_sgdHardHessian_const_tail μ L (w := vT) (c := c₀ * ∏ s ∈ Finset.range T, (1 - η s * μ))
      (fun j hj ↦ by simp only [vT, hj, ↓reduceIte]), quadObj_def]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, w₀, sgdHardInit_apply]
  have hinit_le : (1 / 2 : ℝ) * (L * c₀ ^ 2 + μ * ((d : ℝ) - 1) * c₀ ^ 2) / 2 ≤
      (1 / 2 : ℝ) * (μ * ((d : ℝ) - 1) * c₀ ^ 2) := by
    have hL_le : L ≤ μ * ((d : ℝ) - 1) := by rw [hL]; nlinarith
    nlinarith [sq_nonneg c₀]
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
  have hmul := mul_le_mul hinit_le hprod_sq (Real.exp_pos _).le (by positivity)
  have hrhs : (1 / 2 : ℝ) * (μ * ((d : ℝ) - 1) * c₀ ^ 2) *
      (∏ s ∈ Finset.range T, (1 - η s * μ)) ^ 2 =
      (1 / 2 : ℝ) * (μ * ((d : ℝ) - 1) * (c₀ * ∏ s ∈ Finset.range T, (1 - η s * μ)) ^ 2) := by ring
  linarith [mul_nonneg hL_pos.le (sq_nonneg (vT ⟨0, Nat.pos_of_ne_zero NeZero.out⟩))]

/-- Sample-oracle vanilla SGD suboptimality lower bound on `sgdHardHessian μ L d` with
`H(ξ) ≡ H` and `b(ξ) ≡ 0` (`main.tex:831–832`). -/
theorem sampleSgdIter_sgdHardHessian_lower_bound {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] (μP : Measure Ω) [IsProbabilityMeasure μP] {μ L κ c₀ : ℝ}
    (hμ : 0 < μ) (hκ : 4 ≤ κ) (hL : L = κ * μ) (hd : κ + 1 ≤ (d : ℝ)) (hc₀ : c₀ ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) (η : ℕ → ℝ) (T : ℕ) (hη : ∀ t < T, η t ≤ 2 / L) :
    ((quadObj (sgdHardHessian μ L d) 0 (sgdHardInit c₀ d) -
          quadObj (sgdHardHessian μ L d) 0 (quadOptimum (sgdHardHessian μ L d) 0)) / 2) *
        Real.exp (-(8 * (T : ℝ) / condNum (sgdHardHessian_isHermitian μ L d))) ≤
      ∫ ω, (quadObj (sgdHardHessian μ L d) 0
          (sampleSgdIter (fun _ _ ↦ sgdHardHessian μ L d) (fun _ _ ↦ 0) η M
            (fun _ ↦ sgdHardInit c₀ d) T ω) -
        quadObj (sgdHardHessian μ L d) 0 (quadOptimum (sgdHardHessian μ L d) 0)) ∂μP := by
  have hpt (ω : Ω) :
      sampleSgdIter (fun _ _ ↦ sgdHardHessian μ L d) (fun _ _ ↦ 0) η M
        (fun _ ↦ sgdHardInit c₀ d) T ω =
      sgdIter (sgdHardHessian μ L d) 0 η M (fun _ _ _ ↦ 0)
        (fun _ ↦ sgdHardInit c₀ d) T ω := by
    have h := sampleSgdIter_additive_eq_sgdIter (Ω := Ω) (sgdHardHessian μ L d) 0 η hM
      (fun _ _ _ ↦ (0 : ℝ)) (fun _ ↦ sgdHardInit c₀ d) T ω
    rwa [show (fun s (_ : Ω) ↦ (0 : Fin d → ℝ) + fun _ ↦ (0 : ℝ)) =
        fun (_ : ℕ) (_ : Ω) ↦ (0 : Fin d → ℝ) by ext; simp] at h
  simp_rw [hpt]
  exact quadObj_sgdHardHessian_lower_bound μP hμ hκ hL hd hc₀ hM η T hη

/-- Existential suboptimality theorem for vanilla SGD across all minibatch sizes `M ≥ 1` and
stepsize schedules `η_t ≤ 2 / L`. -/
theorem exists_quadObj_sgd_lower_bound {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {κ : ℝ} (hκ : 4 ≤ κ) (hd : κ + 1 ≤ (d : ℝ)) :
    ∃ (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef) (b w₀ : Fin d → ℝ)
      (noise : ℕ → Ω → Fin d → ℝ),
      condNum hH.isHermitian = κ ∧ 0 < quadObj H b w₀ - quadObj H b (quadOptimum H b) ∧
      IsPairwiseIndepNoise μP noise ∧ IsUnbiasedNoise μP noise ∧
      (∀ σ : ℝ, IsAnisotropicNoise μP H σ noise) ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (η : ℕ → ℝ) (T : ℕ),
        (∀ t < T, η t ≤ 2 / maxEigenvalue hH.isHermitian) →
        ((quadObj H b w₀ - quadObj H b (quadOptimum H b)) / 2) *
            Real.exp (-(8 * (T : ℝ) / condNum hH.isHermitian)) ≤
          ∫ ω, (quadObj H b (sgdIter H b η M noise (fun _ ↦ w₀) T ω) -
            quadObj H b (quadOptimum H b)) ∂μP := by
  have hL_pos : 0 < κ * (1 : ℝ) := by linarith
  have hd_nat : 5 ≤ d := by exact_mod_cast (show (5 : ℝ) ≤ (d : ℝ) by linarith)
  refine ⟨sgdHardHessian 1 (κ * 1) d, sgdHardHessian_posDef zero_lt_one hL_pos d, 0,
    sgdHardInit 1 d, fun _ _ _ ↦ 0, sgdHardHessian_condNum zero_lt_one (by linarith) rfl
      (by omega) _, sgdHardInit_excess_pos zero_lt_one hL_pos one_ne_zero,
    zeroNoise_isPairwiseIndep μP, zeroNoise_isUnbiased μP, fun σ ↦ zeroNoise_isAnisotropic μP
      (sgdHardHessian_posDef zero_lt_one hL_pos d).posSemidef σ, fun hM η T hη ↦ ?_⟩
  rw [show maxEigenvalue (sgdHardHessian_posDef zero_lt_one hL_pos d).isHermitian = κ * 1 from
    sgdHardHessian_maxEigenvalue (by linarith) _] at hη
  exact quadObj_sgdHardHessian_lower_bound μP zero_lt_one hκ rfl hd one_ne_zero hM η T hη

/-- Pure existential form of the vanilla SGD suboptimality lower bound:
for every condition number `κ ≥ 4`, there exist a positive dimension `d`, a positive-definite
quadratic objective `(H, b)` with `condNum = κ`, an initialization `w₀`, and pairwise-independent
unbiased anisotropic gradient noise such that vanilla SGD with any batch size `M ≥ 1` and
stepsize schedule `η_t ≤ 2 / L` suffers at least `((f(w₀) - f(w_*)) / 2) * exp(-8 T / κ)`
excess risk. -/
theorem exists_sgd_suboptimal_objective {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {κ : ℝ} (hκ : 4 ≤ κ) :
    ∃ (d : ℕ) (_ : NeZero d) (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef) (b w₀ : Fin d → ℝ)
      (noise : ℕ → Ω → Fin d → ℝ),
      condNum hH.isHermitian = κ ∧ 0 < quadObj H b w₀ - quadObj H b (quadOptimum H b) ∧
      IsPairwiseIndepNoise μP noise ∧ IsUnbiasedNoise μP noise ∧
      (∀ σ : ℝ, IsAnisotropicNoise μP H σ noise) ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (η : ℕ → ℝ) (T : ℕ),
        (∀ t < T, η t ≤ 2 / maxEigenvalue hH.isHermitian) →
        ((quadObj H b w₀ - quadObj H b (quadOptimum H b)) / 2) *
            Real.exp (-(8 * (T : ℝ) / condNum hH.isHermitian)) ≤
          ∫ ω, (quadObj H b (sgdIter H b η M noise (fun _ ↦ w₀) T ω) -
            quadObj H b (quadOptimum H b)) ∂μP := by
  let d : ℕ := Nat.ceil κ + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_ge : κ + 1 ≤ (d : ℝ) := by
    dsimp [d]; push_cast; linarith [Nat.le_ceil κ]
  obtain ⟨H, hH, b, w₀, noise, hrest⟩ := exists_quadObj_sgd_lower_bound (d := d) μP hκ hd_ge
  exact ⟨d, inferInstance, H, hH, b, w₀, noise, hrest⟩

/-- Sample-oracle existential form of Theorem 1 directly over
`sampleSgdIter` (`\eqref{eq:sgd_update}`, `main.tex:831–832`). -/
theorem exists_sampleSgd_suboptimal_objective {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {κ : ℝ} (hκ : 4 ≤ κ) :
    ∃ (d : ℕ) (_ : NeZero d) (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.PosDef) (b w₀ : Fin d → ℝ)
      (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ),
      condNum hH.isHermitian = κ ∧ 0 < quadObj H b w₀ - quadObj H b (quadOptimum H b) ∧
      (∀ s ω, H_xi s ω = H ∧ b_xi s ω = b) ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (η : ℕ → ℝ) (T : ℕ),
        (∀ t < T, η t ≤ 2 / maxEigenvalue hH.isHermitian) →
        let noise := sampleGradNoise H b H_xi b_xi M (sampleSgdIter H_xi b_xi η M (fun _ ↦ w₀))
        IsPairwiseIndepNoise μP noise ∧ IsUnbiasedNoise μP noise ∧
        (∀ σ : ℝ, IsAnisotropicNoise μP H σ noise) ∧
        ((quadObj H b w₀ - quadObj H b (quadOptimum H b)) / 2) *
            Real.exp (-(8 * (T : ℝ) / condNum hH.isHermitian)) ≤
          ∫ ω, (quadObj H b (sampleSgdIter H_xi b_xi η M (fun _ ↦ w₀) T ω) -
            quadObj H b (quadOptimum H b)) ∂μP := by
  let d : ℕ := Nat.ceil κ + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_ge : κ + 1 ≤ (d : ℝ) := by
    dsimp [d]; push_cast; linarith [Nat.le_ceil κ]
  let H : Matrix (Fin d) (Fin d) ℝ := sgdHardHessian 1 (κ * 1) d
  have hL_pos : 0 < κ * (1 : ℝ) := by linarith
  have hH : H.PosDef := sgdHardHessian_posDef zero_lt_one hL_pos d
  have hd_nat : 5 ≤ d := by exact_mod_cast (show (5 : ℝ) ≤ (d : ℝ) by linarith)
  refine ⟨d, inferInstance, H, hH, 0, sgdHardInit 1 d, fun _ _ ↦ H, fun _ _ ↦ 0,
    sgdHardHessian_condNum zero_lt_one (by linarith) rfl (by omega) _,
    sgdHardInit_excess_pos zero_lt_one hL_pos one_ne_zero, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun {M} hM η T hη ↦ ?_⟩
  dsimp only
  have hnoise_zero : sampleGradNoise (Ω := Ω) H 0 (fun _ _ ↦ H) (fun _ _ ↦ 0) M
      (sampleSgdIter (fun _ _ ↦ H) (fun _ _ ↦ 0) η M (fun _ ↦ sgdHardInit 1 d)) =
      fun _ _ _ ↦ 0 := by
    ext s ω j
    simp [sampleGradNoise_def, quadGrad_apply, sampleQuadGrad_apply]
  rw [hnoise_zero]
  rw [show maxEigenvalue hH.isHermitian = κ * 1 from
    sgdHardHessian_maxEigenvalue (by linarith) _] at hη
  refine ⟨zeroNoise_isPairwiseIndep μP, zeroNoise_isUnbiased μP,
    fun σ ↦ zeroNoise_isAnisotropic μP hH.posSemidef σ,
    sampleSgdIter_sgdHardHessian_lower_bound μP zero_lt_one hκ rfl hd_ge one_ne_zero hM η T hη⟩

end Papers.arxiv_2312_14567
