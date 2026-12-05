module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Khrapov and Nikita Volkov, "Comparative analysis of Jacobi and Gauss-Seidel iterative
methods", arXiv:2307.09809, https://arxiv.org/abs/2307.09809. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2307_09809.Criteria

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Jacobi Convergence for `3 × 3` Linear Systems (`arXiv:2307.09809`)

This module formalizes Section 4.1 (Eqs. (10)–(36)) of Pavel Khrapov and Nikita Volkov,
*Comparative analysis of Jacobi and Gauss-Seidel iterative methods* (`arXiv:2307.09809`):

1. **Cubic reduction (Eqs. (10)–(11))**:
   explicit determinant formula `(jacobiDetMatrix A lam).det` for `3 × 3` matrices and reduction
   (when `∀ i : Fin 3, A i i ≠ 0`) to the depressed cubic `lam ^ 3 + p * lam + q = 0` with
   `p = jacobiParamP A` and `q = jacobiParamQ A`.
2. **Complex boundary components (Eqs. (12)–(33) and lines 369–372)**:
   Vieta derivation of the first boundary `p = -q e^{-i φ₁} - e^{2 i φ₁}` (`|q| ≤ 1`), modulus
   identity `|p| = √(r_q² + 1 + 2 r_q cos(φ_q - 3 φ₁))`, exact quadrant-aware principal-argument
   and tangent formulas for `Complex.arg p` (repairing Eq. (19)) together with the real-phase
   specialization `p.im = 0 ∧ (p = 0 ∨ p.arg = 0 ∨ p.arg = π)` at `φ_q, φ₁ ∈ {0, ±π}`, real
   cross-sections at `φ₁ = 0` (`p = -q - 1`, `Re(q) ≤ 0`) and `φ₁ = ±π` (`p = q - 1`,
   `Re(q) ≥ 0`), and the second boundary `p = -q² e^{-4 i φ₁} + e^{2 i φ₁}` with
   `|p| = 1 - r₁² = 1 - |q|²` and real cross-section `p = -q² + 1` at `φ₁ ∈ {0, ±π}`.
3. **Real convergence region and realizability (Eqs. (34)–(36))**:
   bidirectional characterization `ConvergesJacobi (A.map Complex.ofRealHom) ↔
   (∀ i, A i i ≠ 0) ∧ -q - 1 < p ∧ q - 1 < p ∧ p < -q ^ 2 + 1`, unit-modulus root boundary
   certificate along Eq. (34), arbitrary real `(q, p)` matrix realization, and the parametric
   line relation `p = -a q - 1 / a ^ 2` (Eqs. (35)–(36)).
4. **Compiled-source discrepancy counterexamples**:
   explicit disproofs and sharp repairs for the `±π` branch slip in Eq. (19) (line 268 and
   line 371), the exponent typo on line 315 (Eq. (25)), and the sign slip `p = q ^ 2 + 1` vs.
   `p = -q ^ 2 + 1` on line 382.

## Main declarations

- `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_three_det`,
  `Papers.arxiv_2307_09809.jacobiDetPoly_fin_three`,
  `Papers.arxiv_2307_09809.jacobiParamP`, `Papers.arxiv_2307_09809.jacobiParamQ`,
  `Papers.arxiv_2307_09809.jacobiRealParamP`, `Papers.arxiv_2307_09809.jacobiRealParamQ`,
  `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_three_root_iff`.
- `Papers.arxiv_2307_09809.jacobi_first_boundary_vieta`,
  `Papers.arxiv_2307_09809.jacobi_first_boundary_eqs`,
  `Papers.arxiv_2307_09809.jacobi_second_boundary_vieta`,
  `Papers.arxiv_2307_09809.jacobi_second_boundary_eqs`.
- `Papers.arxiv_2307_09809.forall_norm_lt_one_cubic_depressed_iff`,
  `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_fin_three_iff`,
  `Papers.arxiv_2307_09809.exists_unit_norm_root_on_jacobi_boundary`,
  `Papers.arxiv_2307_09809.exists_fin_three_real_matrix_of_jacobiParams`,
  `Papers.arxiv_2307_09809.jacobiParam_line_param`.
- `Papers.arxiv_2307_09809.exists_counterexample_jacobi_eq19_line268`,
  `Papers.arxiv_2307_09809.exists_counterexample_jacobi_parabola_line382`,
  `Papers.arxiv_2307_09809.exists_counterexample_jacobi_eq25_line315`.

## Source correspondence

Coverage in `KhrapovVolkovComparativeAnalysis.tex`
(`arXiv:2307.09809`):
- Section 4.1 (`\label{Three unknowns}`, lines 191–434):
  - `\label{10}`–`\label{11}` (lines 194–213):
    `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_three_det`,
    `Papers.arxiv_2307_09809.jacobiDetPoly_fin_three`,
    `Papers.arxiv_2307_09809.jacobiParamP`, `Papers.arxiv_2307_09809.jacobiParamQ`,
    `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_three_root_iff`.
  - `\label{12}`–`\label{23}` and lines 369–372 (lines 218–291, 369–372):
    `Papers.arxiv_2307_09809.jacobi_first_boundary_vieta`,
    `Papers.arxiv_2307_09809.jacobi_first_boundary_eqs`.
  - `\label{24}`–`\label{33}` (lines 307–379):
    `Papers.arxiv_2307_09809.jacobi_second_boundary_vieta`,
    `Papers.arxiv_2307_09809.jacobi_second_boundary_eqs`.
  - `\label{34}` and interior convergence range (lines 388–402):
    `Papers.arxiv_2307_09809.forall_norm_lt_one_cubic_depressed_iff`,
    `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_fin_three_iff`,
    `Papers.arxiv_2307_09809.exists_unit_norm_root_on_jacobi_boundary`.
  - `\label{35}`–`\label{36}` (lines 403–434):
    `Papers.arxiv_2307_09809.exists_fin_three_real_matrix_of_jacobiParams`,
    `Papers.arxiv_2307_09809.jacobiParam_line_param`.

## Formalization Notes

Three compiled-source discrepancies in Section 4.1 (`arXiv:2307.09809`):
1. Eq. `(19)` (line 268) writes `arg(p) = arctan(...)` without the `±π` quadrant shift for
   `p.re < 0` (since `p = -(r_q e^{i(φ_q - φ₁)} + e^{2iφ₁})` carries a leading minus sign and
   `arctan` takes values in `(-π/2, π/2)`), and line 371 invokes `(19)` to conclude
   `arg(p) ∈ {0, ±π}` at `φ_q, φ₁ ∈ {0, ±π}` whereas `(19)` evaluates to `arctan 0 = 0`;
   disproved in `Papers.arxiv_2307_09809.exists_counterexample_jacobi_eq19_line268` and repaired
   in `Papers.arxiv_2307_09809.jacobi_first_boundary_eqs`.
2. Eq. `(25)` (line 315) omits the imaginary unit `i` in two exponents (`e^{φ₁ ± φ₂}` instead of
   `e^{i(φ₁ ± φ₂)}`); disproved in
   `Papers.arxiv_2307_09809.exists_counterexample_jacobi_eq25_line315` and repaired in
   `Papers.arxiv_2307_09809.jacobi_second_boundary_vieta`.
3. Line 382 states that Eq. `(30)` specializes at `φ₁ ∈ {0, ±π}` to `p = q ^ 2 + 1` instead of
   `p = -q ^ 2 + 1` (which is used correctly in Eq. `(34)` on line 394); disproved in
   `Papers.arxiv_2307_09809.exists_counterexample_jacobi_parabola_line382` and repaired in
   `Papers.arxiv_2307_09809.jacobi_second_boundary_eqs`.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2307_09809

/-! ### 1. Cubic Characteristic Determinant and Canonical Parameters `(p, q)` -/

/-- Explicit determinant formula (Eq. `(10)`) for the `3 × 3` Jacobi pencil matrix. -/
theorem jacobiDetMatrix_fin_three_det (A : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    (jacobiDetMatrix A lam).det =
      lam ^ 3 * (A 0 0 * A 1 1 * A 2 2) -
        lam * (A 0 2 * A 1 1 * A 2 0 + A 1 2 * A 0 0 * A 2 1 + A 0 1 * A 2 2 * A 1 0) +
        (A 0 2 * A 2 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0) := by
  rw [Matrix.det_fin_three]; simp [Fin.ext_iff]; ring

/-- Explicit polynomial formula (Eq. `(10)`) for `jacobiDetPoly A` on `3 × 3` complex matrices. -/
theorem jacobiDetPoly_fin_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    jacobiDetPoly A =
      C (A 0 0 * A 1 1 * A 2 2) * X ^ 3 -
        C (A 0 2 * A 1 1 * A 2 0 + A 1 2 * A 0 0 * A 2 1 + A 0 1 * A 2 2 * A 1 0) * X +
        C (A 0 2 * A 2 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0) := by
  apply Polynomial.funext; intro lam
  rw [jacobiDetPoly_eval, jacobiDetMatrix_fin_three_det]; simp; ring

/-- Canonical depressed-cubic linear coefficient `p` for a `3 × 3` complex matrix `A`. -/
noncomputable def jacobiParamP (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (-A 0 2 * A 1 1 * A 2 0 - A 1 2 * A 0 0 * A 2 1 - A 0 1 * A 2 2 * A 1 0) /
    (A 0 0 * A 1 1 * A 2 2)

/-- Canonical depressed-cubic constant coefficient `q` for a `3 × 3` complex matrix `A`. -/
noncomputable def jacobiParamQ (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (A 0 2 * A 2 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0) / (A 0 0 * A 1 1 * A 2 2)

/-- Real depressed-cubic linear coefficient `p` for a `3 × 3` real matrix `A`. -/
noncomputable def jacobiRealParamP (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (-A 0 2 * A 1 1 * A 2 0 - A 1 2 * A 0 0 * A 2 1 - A 0 1 * A 2 2 * A 1 0) /
    (A 0 0 * A 1 1 * A 2 2)

/-- Real depressed-cubic constant coefficient `q` for a `3 × 3` real matrix `A`. -/
noncomputable def jacobiRealParamQ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 2 * A 2 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0) / (A 0 0 * A 1 1 * A 2 2)

/-- Definitional formula for `Papers.arxiv_2307_09809.jacobiParamP`. -/
theorem jacobiParamP_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    jacobiParamP A =
      (-A 0 2 * A 1 1 * A 2 0 - A 1 2 * A 0 0 * A 2 1 - A 0 1 * A 2 2 * A 1 0) /
        (A 0 0 * A 1 1 * A 2 2) := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.jacobiParamQ`. -/
theorem jacobiParamQ_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    jacobiParamQ A =
      (A 0 2 * A 2 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0) / (A 0 0 * A 1 1 * A 2 2) := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.jacobiRealParamP`. -/
theorem jacobiRealParamP_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobiRealParamP A =
      (-A 0 2 * A 1 1 * A 2 0 - A 1 2 * A 0 0 * A 2 1 - A 0 1 * A 2 2 * A 1 0) /
        (A 0 0 * A 1 1 * A 2 2) := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.jacobiRealParamQ`. -/
theorem jacobiRealParamQ_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobiRealParamQ A =
      (A 0 2 * A 2 1 * A 1 0 + A 0 1 * A 1 2 * A 2 0) / (A 0 0 * A 1 1 * A 2 2) := by rfl

@[simp, grind =] theorem jacobiParamP_map_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobiParamP (A.map Complex.ofRealHom) = (jacobiRealParamP A : ℂ) := by
  simp only [jacobiParamP_def, jacobiRealParamP_def, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast; rfl

@[simp, grind =] theorem jacobiParamQ_map_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    jacobiParamQ (A.map Complex.ofRealHom) = (jacobiRealParamQ A : ℂ) := by
  simp only [jacobiParamQ_def, jacobiRealParamQ_def, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast; rfl

/-- Factorization of `(jacobiDetMatrix A lam).det` into diagonal product times canonical cubic
(Eq. `(11)`). -/
theorem jacobiDetMatrix_fin_three_eq_mul_canonical {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdiag : ∀ i : Fin 3, A i i ≠ 0) (lam : ℂ) :
    (jacobiDetMatrix A lam).det =
      (A 0 0 * A 1 1 * A 2 2) * (lam ^ 3 + jacobiParamP A * lam + jacobiParamQ A) := by
  rw [jacobiDetMatrix_fin_three_det, jacobiParamP_def, jacobiParamQ_def]
  field_simp [hdiag 0, hdiag 1, hdiag 2]
  ring

/-- Root equivalence (Eq. `(11)`): when `∀ i : Fin 3, A i i ≠ 0`,
`(jacobiDetMatrix A lam).det = 0` iff `lam ^ 3 + jacobiParamP A * lam + jacobiParamQ A = 0`. -/
theorem jacobiDetMatrix_fin_three_root_iff {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdiag : ∀ i : Fin 3, A i i ≠ 0) (lam : ℂ) :
    (jacobiDetMatrix A lam).det = 0 ↔ lam ^ 3 + jacobiParamP A * lam + jacobiParamQ A = 0 := by
  have hprod : A 0 0 * A 1 1 * A 2 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hdiag 0) (hdiag 1)) (hdiag 2)
  rw [jacobiDetMatrix_fin_three_eq_mul_canonical hdiag, mul_eq_zero, or_iff_right hprod]

/-- Polynomial factorization `jacobiDetPoly A = C (∏ diag) * (X ^ 3 + C p * X + C q)` on
`3 × 3` matrices with nonzero diagonal entries. -/
theorem jacobiDetPoly_fin_three_eq_C_mul {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdiag : ∀ i : Fin 3, A i i ≠ 0) :
    jacobiDetPoly A =
      C (A 0 0 * A 1 1 * A 2 2) * (X ^ 3 + C (jacobiParamP A) * X + C (jacobiParamQ A)) := by
  apply Polynomial.funext; intro lam
  rw [jacobiDetPoly_eval, jacobiDetMatrix_fin_three_eq_mul_canonical hdiag]
  simp

/-! ### 2. Complex Boundary Components (Eqs. (12)–(33)) -/

private lemma exp_I_mul_add (a b : ℂ) :
    Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * (a + b)) := by
  rw [← Complex.exp_add, mul_add]

private lemma norm_exp_I_mul (a : ℝ) : ‖Complex.exp (Complex.I * a)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

private lemma vieta_cubic_coeffs {z₁ z₂ z₃ p q : ℂ}
    (hpoly : (X - C z₁) * (X - C z₂) * (X - C z₃) = X ^ 3 + C p * X + C q) :
    z₁ + z₂ + z₃ = 0 ∧ z₁ * z₂ + z₁ * z₃ + z₂ * z₃ = p ∧ -(z₁ * z₂ * z₃) = q := by
  have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hpoly
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hpoly
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hpoly
  have hexp : (X - C z₁) * (X - C z₂) * (X - C z₃) =
      X ^ 3 - C (z₁ + z₂ + z₃) * X ^ 2 + C (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) * X -
        C (z₁ * z₂ * z₃) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at hc2 hc1 hc0
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    coeff_mul_X] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  refine ⟨by linear_combination -hc2, by linear_combination hc1, by linear_combination hc0⟩

/-- Vieta derivation of the first boundary system (Eqs. `(12)`–`(13)`): if a cubic `λ³ + p λ + q`
factors with roots `e^{i φ₁}`, `r₂ e^{i φ₂}`, `r₃ e^{i φ₃}`, then `(φ₁, φ₂, φ₃, r₂, r₃, p, q)`
satisfy the Vieta relations `(13)`. -/
theorem jacobi_first_boundary_vieta {r₂ r₃ φ₁ φ₂ φ₃ : ℝ} {p q : ℂ}
    (hpoly : (X - C (Complex.exp (Complex.I * φ₁))) *
        (X - C ((r₂ : ℂ) * Complex.exp (Complex.I * φ₂))) *
        (X - C ((r₃ : ℂ) * Complex.exp (Complex.I * φ₃))) =
      X ^ 3 + C p * X + C q) :
    Complex.exp (Complex.I * φ₁) + (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) +
        (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) = 0 ∧
      (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) +
        (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₃)) +
        (r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₂ + φ₃)) = p ∧
      -((r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂ + φ₃))) = q := by
  obtain ⟨h1, h2, h3⟩ := vieta_cubic_coeffs hpoly
  refine ⟨h1, ?_, ?_⟩
  · have h2' : (r₂ : ℂ) * (Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂)) +
        (r₃ : ℂ) * (Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₃)) +
        (r₂ : ℂ) * (r₃ : ℂ) *
          (Complex.exp (Complex.I * φ₂) * Complex.exp (Complex.I * φ₃)) = p := by
      linear_combination h2
    rwa [exp_I_mul_add, exp_I_mul_add, exp_I_mul_add] at h2'
  · have h3' : -((r₂ : ℂ) * (r₃ : ℂ) * (Complex.exp (Complex.I * φ₁) *
        Complex.exp (Complex.I * φ₂) * Complex.exp (Complex.I * φ₃))) = q := by
      linear_combination h3
    rwa [exp_I_mul_add, exp_I_mul_add] at h3'

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hmem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  exact (Real.arctan_eq_of_tan_eq (Complex.tan_arg z) hmem).symm

private lemma arg_eq_arctan_add_pi_of_re_neg_of_im_nonneg {z : ℂ} (hre : z.re < 0)
    (him : 0 ≤ z.im) : z.arg = Real.arctan (z.im / z.re) + Real.pi := by
  have hnre : 0 < (-z).re := by simp [hre]
  have hn_arg : (-z).arg = Real.arctan (z.im / z.re) := by
    rw [arg_eq_arctan_of_re_pos hnre, Complex.neg_im, Complex.neg_re, neg_div_neg_eq]
  rcases eq_or_lt_of_le him with him0 | him_pos
  · have harg_pi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him0.symm⟩
    rw [harg_pi, ← him0, zero_div, Real.arctan_zero, zero_add]
  · have hneg : (-z).im < 0 := by simp [him_pos]
    have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg
    rw [neg_neg, hn_arg] at h
    exact h

private lemma arg_eq_arctan_sub_pi_of_re_neg_of_im_neg {z : ℂ} (hre : z.re < 0)
    (him : z.im < 0) : z.arg = Real.arctan (z.im / z.re) - Real.pi := by
  have hnre : 0 < (-z).re := by simp [hre]
  have hnpos : 0 < (-z).im := by simp [him]
  have hn_arg : (-z).arg = Real.arctan (z.im / z.re) := by
    rw [arg_eq_arctan_of_re_pos hnre, Complex.neg_im, Complex.neg_re, neg_div_neg_eq]
  have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hnpos
  rw [neg_neg, hn_arg] at h
  exact h

private lemma sin_eq_zero_of_zero_or_pi {θ : ℝ}
    (hθ : θ = 0 ∨ θ = Real.pi ∨ θ = -Real.pi) : Real.sin θ = 0 := by
  rcases hθ with rfl | rfl | rfl <;> simp

/-- Consequences (Eqs. `(14)`–`(23)` and lines 369–372) of the first boundary Vieta system:
`‖q‖ ≤ 1`, `p = -q e^{-i φ₁} - e^{2 i φ₁}`, polar modulus identity (Eq. `(18)`), tangent ratio and
exact quadrant-aware principal-argument formula for `Complex.arg p` (repairing Eq. `(19)`'s
omitted `±π` shift when `p.re < 0`), real-phase specialization `p.im = 0 ∧ (p = 0 ∨ p.arg = 0 ∨
p.arg = π)` at `φq, φ₁ ∈ {0, ±π}` (lines 369–372), real cross-sections `p = -q - 1` (`q.re ≤ 0`) at
`φ₁ = 0` and `p = q - 1` (`0 ≤ q.re`) at `φ₁ = ±π`, and non-convergence of `λ³ + p λ + q`. -/
theorem jacobi_first_boundary_eqs {r₂ r₃ φ₁ φ₂ φ₃ : ℝ} {p q : ℂ}
    (hr₂0 : 0 ≤ r₂) (hr₃0 : 0 ≤ r₃) (hr₂1 : r₂ ≤ 1) (hr₃1 : r₃ ≤ 1)
    (h1 : Complex.exp (Complex.I * φ₁) + (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) +
        (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) = 0)
    (h2 : (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) +
        (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₃)) +
        (r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₂ + φ₃)) = p)
    (h3 : -((r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂ + φ₃))) = q) :
    ‖q‖ ≤ 1 ∧
      (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) =
        -((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) - Complex.exp (Complex.I * φ₁) ∧
      p = -q * Complex.exp (-Complex.I * φ₁) - Complex.exp (2 * Complex.I * φ₁) ∧
      q = (r₂ * r₃ : ℂ) * Complex.exp (Complex.I * (Real.pi + φ₁ + φ₂ + φ₃)) ∧
      (∀ (rq φq : ℝ), 0 ≤ rq → q = (rq : ℂ) * Complex.exp (Complex.I * φq) →
        let t := (rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) /
          (rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁));
        ‖p‖ = Real.sqrt (rq ^ 2 + 1 + 2 * rq * Real.cos (φq - 3 * φ₁)) ∧
        (p.re ≠ 0 → p.im / p.re = t) ∧
        (0 < p.re → p.arg = Real.arctan t) ∧
        (p.re < 0 → 0 ≤ p.im → p.arg = Real.arctan t + Real.pi) ∧
        (p.re < 0 → p.im < 0 → p.arg = Real.arctan t - Real.pi) ∧
        ((φq = 0 ∨ φq = Real.pi ∨ φq = -Real.pi) →
          (φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = -Real.pi) →
          p.im = 0 ∧ (p = 0 ∨ p.arg = 0 ∨ p.arg = Real.pi))) ∧
      (φ₁ = 0 → p = -q - 1 ∧ q.re ≤ 0) ∧
      ((φ₁ = Real.pi ∨ φ₁ = -Real.pi) → p = q - 1 ∧ 0 ≤ q.re) ∧
      ¬ (∀ lam : ℂ, lam ^ 3 + p * lam + q = 0 → ‖lam‖ < 1) := by
  have h16 : (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) =
      -((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) - Complex.exp (Complex.I * φ₁) := by
    linear_combination h1
  have h14 : ‖q‖ ≤ 1 := by
    have hnorm : ‖Complex.exp (Complex.I * ((φ₁ : ℂ) + φ₂ + φ₃))‖ = 1 := by
      simp [Complex.norm_exp]
    rw [← h3, norm_neg, norm_mul, norm_mul, hnorm, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr₂0, abs_of_nonneg hr₃0]
    nlinarith
  have h17 : p = -q * Complex.exp (-Complex.I * φ₁) - Complex.exp (2 * Complex.I * φ₁) := by
    have h2' : p = -Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₁) -
        (r₂ : ℂ) * Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂) -
        (r₂ : ℂ) ^ 2 * (Complex.exp (Complex.I * φ₂) * Complex.exp (Complex.I * φ₂)) := by
      have h2exp := h2
      simp_rw [← exp_I_mul_add] at h2exp
      calc p = (r₂ : ℂ) * (Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂)) +
              (Complex.exp (Complex.I * φ₁) + (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) *
                ((r₃ : ℂ) * Complex.exp (Complex.I * φ₃)) := by
              rw [← h2exp]; ring
        _ = (r₂ : ℂ) * (Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂)) +
              (Complex.exp (Complex.I * φ₁) + (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) *
                (-((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) - Complex.exp (Complex.I * φ₁)) := by
              rw [h16]
        _ = _ := by ring
    have h3' : q = (r₂ : ℂ) * Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₁) *
          Complex.exp (Complex.I * φ₂) +
        (r₂ : ℂ) ^ 2 * Complex.exp (Complex.I * φ₁) *
          (Complex.exp (Complex.I * φ₂) * Complex.exp (Complex.I * φ₂)) := by
      have h3exp := h3
      simp_rw [← exp_I_mul_add] at h3exp
      calc q = -((r₂ : ℂ) * Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂) *
              ((r₃ : ℂ) * Complex.exp (Complex.I * φ₃))) := by
              rw [← h3exp]; ring
        _ = -((r₂ : ℂ) * Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂) *
              (-((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) - Complex.exp (Complex.I * φ₁))) := by
              rw [h16]
        _ = _ := by ring
    have hinv : Complex.exp (Complex.I * φ₁) * Complex.exp (-Complex.I * φ₁) = 1 := by
      rw [← Complex.exp_add]; simp
    have hsq : Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₁) =
        Complex.exp (2 * Complex.I * φ₁) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h2', h3']
    linear_combination -hsq +
      ((r₂ : ℂ) * Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₂) +
        (r₂ : ℂ) ^ 2 * (Complex.exp (Complex.I * φ₂) * Complex.exp (Complex.I * φ₂))) * hinv
  have h15 : q = (r₂ * r₃ : ℂ) * Complex.exp (Complex.I * (Real.pi + φ₁ + φ₂ + φ₃)) := by
    rw [← h3]
    have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have hexp : Complex.exp (Complex.I * (Real.pi + φ₁ + φ₂ + φ₃)) =
        Complex.exp (Complex.I * Real.pi) * Complex.exp (Complex.I * (φ₁ + φ₂ + φ₃)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp, hpi]
    ring
  have hpol : ∀ (rq φq : ℝ), 0 ≤ rq → q = (rq : ℂ) * Complex.exp (Complex.I * φq) →
      let t := (rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) /
        (rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁));
      ‖p‖ = Real.sqrt (rq ^ 2 + 1 + 2 * rq * Real.cos (φq - 3 * φ₁)) ∧
      (p.re ≠ 0 → p.im / p.re = t) ∧
      (0 < p.re → p.arg = Real.arctan t) ∧
      (p.re < 0 → 0 ≤ p.im → p.arg = Real.arctan t + Real.pi) ∧
      (p.re < 0 → p.im < 0 → p.arg = Real.arctan t - Real.pi) ∧
      ((φq = 0 ∨ φq = Real.pi ∨ φq = -Real.pi) →
        (φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = -Real.pi) →
        p.im = 0 ∧ (p = 0 ∨ p.arg = 0 ∨ p.arg = Real.pi)) := by
    intro rq φq _ hq
    dsimp only
    have hp_eq : p = -((rq : ℂ) * Complex.exp (Complex.I * (φq - φ₁)) +
        Complex.exp (Complex.I * (2 * φ₁))) := by
      rw [h17, hq]
      have hsub : Complex.exp (Complex.I * φq) * Complex.exp (-Complex.I * φ₁) =
          Complex.exp (Complex.I * (φq - φ₁)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2f : Complex.exp (2 * Complex.I * φ₁) = Complex.exp (Complex.I * (2 * φ₁)) := by
        congr 1; ring
      rw [← h2f]; linear_combination -rq * hsub
    have hp_rot : ‖p‖ = ‖(rq : ℂ) * Complex.exp (Complex.I * (φq - 3 * φ₁)) + 1‖ := by
      have hmul : p = -Complex.exp (Complex.I * (2 * φ₁)) *
          ((rq : ℂ) * Complex.exp (Complex.I * (φq - 3 * φ₁)) + 1) := by
        have hadd : Complex.exp (Complex.I * (2 * φ₁)) *
            Complex.exp (Complex.I * (φq - 3 * φ₁)) =
            Complex.exp (Complex.I * (φq - φ₁)) := by
          rw [exp_I_mul_add]; congr 2; ring
        calc p = -((rq : ℂ) * (Complex.exp (Complex.I * (2 * φ₁)) *
                Complex.exp (Complex.I * (φq - 3 * φ₁))) +
              Complex.exp (Complex.I * (2 * φ₁))) := by rw [hp_eq, hadd]
          _ = _ := by ring
      have hnorm2 : ‖Complex.exp (Complex.I * (2 * (φ₁ : ℂ)))‖ = 1 := by simp [Complex.norm_exp]
      rw [hmul, norm_mul, norm_neg, hnorm2, one_mul]
    have hnorm_sq : ‖(rq : ℂ) * Complex.exp (Complex.I * (φq - 3 * φ₁)) + 1‖ =
        Real.sqrt (rq ^ 2 + 1 + 2 * rq * Real.cos (φq - 3 * φ₁)) := by
      have hexp_c : Complex.exp (Complex.I * (φq - 3 * φ₁)) =
          Complex.exp (((φq - 3 * φ₁ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      have hre : ((rq : ℂ) * Complex.exp (Complex.I * (φq - 3 * φ₁)) + 1).re =
          rq * Real.cos (φq - 3 * φ₁) + 1 := by
        rw [Complex.add_re, Complex.one_re, hexp_c, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re]
      have him : ((rq : ℂ) * Complex.exp (Complex.I * (φq - 3 * φ₁)) + 1).im =
          rq * Real.sin (φq - 3 * φ₁) := by
        rw [Complex.add_im, Complex.one_im, add_zero, hexp_c, Complex.im_ofReal_mul,
          Complex.exp_ofReal_mul_I_im]
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
      congr 1
      have hsc := Real.sin_sq_add_cos_sq (φq - 3 * φ₁)
      nlinarith
    have hexp_1 : Complex.exp (Complex.I * ((φq : ℂ) - φ₁)) =
        Complex.exp (((φq - φ₁ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hexp_2 : Complex.exp (Complex.I * (2 * (φ₁ : ℂ))) =
        Complex.exp (((2 * φ₁ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hre_p : p.re = -(rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁)) := by
      rw [hp_eq, Complex.neg_re, Complex.add_re, hexp_1, hexp_2,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    have him_p : p.im = -(rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) := by
      rw [hp_eq, Complex.neg_im, Complex.add_im, hexp_1, hexp_2,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    have hdiv : p.im / p.re = (rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) /
        (rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁)) := by
      rw [him_p, hre_p, neg_div_neg_eq]
    refine ⟨hp_rot.trans hnorm_sq, fun _ ↦ hdiv,
      fun hpos ↦ (arg_eq_arctan_of_re_pos hpos).trans (by rw [hdiv]),
      fun hneg hnn ↦ (arg_eq_arctan_add_pi_of_re_neg_of_im_nonneg hneg hnn).trans (by rw [hdiv]),
      fun hneg hlt ↦ (arg_eq_arctan_sub_pi_of_re_neg_of_im_neg hneg hlt).trans (by rw [hdiv]),
      fun hφq hφ₁ ↦ ?_⟩
    have hsin1 : Real.sin (φq - φ₁) = 0 := by
      rw [Real.sin_sub, sin_eq_zero_of_zero_or_pi hφq, sin_eq_zero_of_zero_or_pi hφ₁]; ring
    have hsin2 : Real.sin (2 * φ₁) = 0 := by
      rw [Real.sin_two_mul, sin_eq_zero_of_zero_or_pi hφ₁]; ring
    have him0 : p.im = 0 := by rw [him_p, hsin1, hsin2]; ring
    refine ⟨him0, ?_⟩
    rcases lt_trichotomy p.re 0 with hre_lt | hre_eq | hre_gt
    · exact Or.inr (Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hre_lt, him0⟩))
    · exact Or.inl (Complex.ext hre_eq him0)
    · exact Or.inr (Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hre_gt.le, him0⟩))
  have hphi0 : φ₁ = 0 → p = -q - 1 ∧ q.re ≤ 0 := by
    intro h0
    subst h0
    refine ⟨by simpa using h17, ?_⟩
    set z : ℂ := (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)
    have h1' : (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) = -z - 1 := by
      simpa [z] using h16
    have hq_eq : q = z * (z + 1) := by
      rw [← h3]
      calc -((r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (0 + φ₂ + φ₃)))
          = -(z * ((r₃ : ℂ) * Complex.exp (Complex.I * φ₃))) := by
              rw [← exp_I_mul_add, ← exp_I_mul_add, mul_zero, Complex.exp_zero, one_mul]
              dsimp [z]; ring
        _ = -(z * (-z - 1)) := by rw [h1']
        _ = z * (z + 1) := by ring
    have hz1 : ‖z‖ ≤ 1 := by
      dsimp [z]; rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₂0]; exact hr₂1
    have hz2 : ‖z + 1‖ ≤ 1 := by
      have hn : ‖-z - 1‖ = r₃ := by
        rw [← h1', norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr₃0]
      have hneg : ‖z + 1‖ = ‖-z - 1‖ := by rw [← norm_neg]; congr 1; ring
      linarith
    have hsq1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg z) |>.mpr hz1
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have hsq2 : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg (z + 1)) |>.mpr hz2
      rwa [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero, ← sq, ← sq] at this
    have hqre : q.re = z.re * (z.re + 1) - z.im ^ 2 := by
      rw [hq_eq]; simp [sq]
    rw [hqre]
    nlinarith [sq_nonneg z.im]
  have hphipi : (φ₁ = Real.pi ∨ φ₁ = -Real.pi) → p = q - 1 ∧ 0 ≤ q.re := by
    intro hpi
    have hexp_m : Complex.exp (-Complex.I * φ₁) = -1 := by
      rcases hpi with rfl | rfl
      · rw [neg_mul, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]; norm_num
      · rw [neg_mul, Complex.exp_neg, Complex.ofReal_neg, mul_neg, Complex.exp_neg, inv_inv,
          mul_comm, Complex.exp_pi_mul_I]
    have hexp_2 : Complex.exp (2 * Complex.I * φ₁) = 1 := by
      rcases hpi with rfl | rfl
      · rw [show 2 * Complex.I * (Real.pi : ℂ) = (2 * Real.pi) * Complex.I by ring]
        exact Complex.exp_two_pi_mul_I
      · rw [show 2 * Complex.I * ((-Real.pi : ℝ) : ℂ) = -((2 * Real.pi) * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    have hp_eq : p = q - 1 := by rw [h17, hexp_m, hexp_2]; ring
    refine ⟨hp_eq, ?_⟩
    have hexp_p : Complex.exp (Complex.I * φ₁) = -1 := by
      rcases hpi with rfl | rfl
      · rw [mul_comm]; exact Complex.exp_pi_mul_I
      · rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]; norm_num
    set z : ℂ := (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)
    have h1' : (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) = 1 - z := by
      rw [h16, hexp_p]; dsimp [z]; ring
    have hq_eq : q = z * (1 - z) := by
      rw [← h3]
      calc -((r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂ + φ₃)))
          = -(z * Complex.exp (Complex.I * φ₁) * ((r₃ : ℂ) * Complex.exp (Complex.I * φ₃))) := by
              rw [← exp_I_mul_add, ← exp_I_mul_add]; dsimp [z]; ring
        _ = -(z * (-1) * (1 - z)) := by rw [hexp_p, h1']
        _ = z * (1 - z) := by ring
    have hz1 : ‖z‖ ≤ 1 := by
      dsimp [z]; rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₂0]; exact hr₂1
    have hz2 : ‖1 - z‖ ≤ 1 := by
      have hn : ‖1 - z‖ = r₃ := by
        rw [← h1', norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr₃0]
      linarith
    have hsq1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg z) |>.mpr hz1
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have hsq2 : (1 - z.re) ^ 2 + z.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg (1 - z)) |>.mpr hz2
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, zero_sub] at this
      nlinarith
    have hqre : q.re = z.re * (1 - z.re) + z.im ^ 2 := by
      rw [hq_eq]; simp [sq]
    rw [hqre]
    nlinarith [sq_nonneg z.im]
  have hnot : ¬ (∀ lam : ℂ, lam ^ 3 + p * lam + q = 0 → ‖lam‖ < 1) := by
    intro hall
    let z₁ : ℂ := Complex.exp (Complex.I * φ₁)
    have hroot : z₁ ^ 3 + p * z₁ + q = 0 := by
      calc z₁ ^ 3 + p * z₁ + q
          = z₁ ^ 2 * (Complex.exp (Complex.I * φ₁) + (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) +
              (r₃ : ℂ) * Complex.exp (Complex.I * φ₃)) := by
            rw [← h2, ← h3]; simp_rw [← exp_I_mul_add]; dsimp [z₁]; ring
        _ = 0 := by rw [h1, mul_zero]
    have hlt := hall z₁ hroot
    rw [norm_exp_I_mul] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨h14, h16, h17, h15, hpol, hphi0, hphipi, hnot⟩

/-- Vieta derivation of the second boundary system (Eqs. `(24)`–`(25)`, with the missing `i` in
line 315's exponents corrected to `exp (I * (φ₁ ± φ₂))`). -/
theorem jacobi_second_boundary_vieta {r₁ φ₁ φ₂ : ℝ} {p q : ℂ}
    (hpoly : (X - C ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁))) *
        (X - C (Complex.exp (Complex.I * (φ₂ + φ₁)))) *
        (X - C (Complex.exp (Complex.I * (-φ₂ + φ₁)))) =
      X ^ 3 + C p * X + C q) :
    Complex.exp (Complex.I * (φ₂ + φ₁)) + Complex.exp (Complex.I * (-φ₂ + φ₁)) +
        (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) = 0 ∧
      Complex.exp (2 * Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ - φ₂)) * Complex.exp (Complex.I * φ₁) = p ∧
      -((r₁ : ℂ) * Complex.exp (3 * Complex.I * φ₁)) = q := by
  obtain ⟨h1, h2, h3⟩ := vieta_cubic_coeffs hpoly
  refine ⟨by linear_combination h1, ?_, ?_⟩
  · have hprod1 : Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * (φ₁ - φ₂)) =
        Complex.exp (2 * Complex.I * φ₁) := by
      rw [exp_I_mul_add]; congr 1; ring
    have ha : Complex.exp (Complex.I * (φ₂ + φ₁)) = Complex.exp (Complex.I * (φ₁ + φ₂)) := by
      congr 2; ring
    have hs : Complex.exp (Complex.I * (-φ₂ + φ₁)) = Complex.exp (Complex.I * (φ₁ - φ₂)) := by
      congr 2; ring
    rw [ha, hs] at h2
    rw [← hprod1]
    linear_combination h2
  · have hprod3 : Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * (φ₂ + φ₁)) *
        Complex.exp (Complex.I * (-φ₂ + φ₁)) = Complex.exp (3 * Complex.I * φ₁) := by
      rw [exp_I_mul_add, exp_I_mul_add]; congr 1; ring
    rw [← hprod3]; linear_combination h3

/-- Consequences (Eqs. `(26)`–`(33)`) of the second boundary system and sharp specialization to
`φ₁ ∈ {0, ±π}` (`p = -q² + 1`, repairing line 382's `p = q² + 1`). -/
theorem jacobi_second_boundary_eqs {r₁ φ₁ φ₂ : ℝ} {p q : ℂ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (h1 : Complex.exp (Complex.I * (φ₂ + φ₁)) + Complex.exp (Complex.I * (-φ₂ + φ₁)) +
        (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) = 0)
    (h2 : Complex.exp (2 * Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ - φ₂)) * Complex.exp (Complex.I * φ₁) = p)
    (h3 : -((r₁ : ℂ) * Complex.exp (3 * Complex.I * φ₁)) = q) :
    ‖q‖ ≤ 1 ∧
      (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) =
        -Complex.exp (Complex.I * (φ₂ + φ₁)) - Complex.exp (Complex.I * (-φ₂ + φ₁)) ∧
      p = -Complex.exp (2 * Complex.I * (φ₁ + φ₂)) - Complex.exp (2 * Complex.I * φ₁) -
        Complex.exp (2 * Complex.I * (φ₁ - φ₂)) ∧
      q * Complex.exp (-2 * Complex.I * φ₁) =
        Complex.exp (Complex.I * (φ₁ + φ₂)) + Complex.exp (Complex.I * (φ₁ - φ₂)) ∧
      p = -q ^ 2 * Complex.exp (-4 * Complex.I * φ₁) + Complex.exp (2 * Complex.I * φ₁) ∧
      q = (r₁ : ℂ) * Complex.exp (Complex.I * (3 * φ₁ + Real.pi)) ∧
      ‖p‖ = 1 - r₁ ^ 2 ∧ 1 - r₁ ^ 2 = 1 - ‖q‖ ^ 2 ∧
      p = ((1 - r₁ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * φ₁) ∧
      ((φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = -Real.pi) → p = -q ^ 2 + 1) ∧
      ¬ (∀ lam : ℂ, lam ^ 3 + p * lam + q = 0 → ‖lam‖ < 1) := by
  have hnorm3 : ‖Complex.exp (3 * Complex.I * (φ₁ : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  have h26 : ‖q‖ ≤ 1 := by
    rw [← h3, norm_neg, norm_mul, hnorm3, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr₁0]
    exact hr₁1
  have h27 : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) =
      -Complex.exp (Complex.I * (φ₂ + φ₁)) - Complex.exp (Complex.I * (-φ₂ + φ₁)) := by
    linear_combination h1
  have h28 : p = -Complex.exp (2 * Complex.I * (φ₁ + φ₂)) - Complex.exp (2 * Complex.I * φ₁) -
      Complex.exp (2 * Complex.I * (φ₁ - φ₂)) := by
    have hp1 : Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * (φ₂ + φ₁)) =
        Complex.exp (2 * Complex.I * (φ₁ + φ₂)) := by
      rw [exp_I_mul_add]; congr 1; ring
    have hp2 : Complex.exp (Complex.I * (φ₁ - φ₂)) * Complex.exp (Complex.I * (-φ₂ + φ₁)) =
        Complex.exp (2 * Complex.I * (φ₁ - φ₂)) := by
      rw [exp_I_mul_add]; congr 1; ring
    have hp12 : Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * (-φ₂ + φ₁)) =
        Complex.exp (2 * Complex.I * φ₁) := by
      rw [exp_I_mul_add]; congr 1; ring
    have hp21 : Complex.exp (Complex.I * (φ₁ - φ₂)) * Complex.exp (Complex.I * (φ₂ + φ₁)) =
        Complex.exp (2 * Complex.I * φ₁) := by
      rw [exp_I_mul_add]; congr 1; ring
    calc p = Complex.exp (2 * Complex.I * φ₁) +
          (Complex.exp (Complex.I * (φ₁ + φ₂)) + Complex.exp (Complex.I * (φ₁ - φ₂))) *
            ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁)) := by rw [← h2]; ring
      _ = Complex.exp (2 * Complex.I * φ₁) +
          (Complex.exp (Complex.I * (φ₁ + φ₂)) + Complex.exp (Complex.I * (φ₁ - φ₂))) *
            (-Complex.exp (Complex.I * (φ₂ + φ₁)) - Complex.exp (Complex.I * (-φ₂ + φ₁))) := by
          rw [h27]
      _ = Complex.exp (2 * Complex.I * φ₁) -
          Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * (φ₂ + φ₁)) -
          Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * (-φ₂ + φ₁)) -
          Complex.exp (Complex.I * (φ₁ - φ₂)) * Complex.exp (Complex.I * (φ₂ + φ₁)) -
          Complex.exp (Complex.I * (φ₁ - φ₂)) * Complex.exp (Complex.I * (-φ₂ + φ₁)) := by ring
      _ = _ := by rw [hp1, hp2, hp12, hp21]; ring
  have h29 : q * Complex.exp (-2 * Complex.I * φ₁) =
      Complex.exp (Complex.I * (φ₁ + φ₂)) + Complex.exp (Complex.I * (φ₁ - φ₂)) := by
    have hmul : Complex.exp (3 * Complex.I * φ₁) * Complex.exp (-2 * Complex.I * φ₁) =
        Complex.exp (Complex.I * φ₁) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc q * Complex.exp (-2 * Complex.I * φ₁)
        = -((r₁ : ℂ) * (Complex.exp (3 * Complex.I * φ₁) * Complex.exp (-2 * Complex.I * φ₁))) := by
            rw [← h3]; ring
      _ = -((r₁ : ℂ) * Complex.exp (Complex.I * φ₁)) := by rw [hmul]
      _ = Complex.exp (Complex.I * (φ₂ + φ₁)) + Complex.exp (Complex.I * (-φ₂ + φ₁)) := by
            rw [h27]; ring
      _ = _ := by congr 1 <;> congr 2 <;> ring
  have h30 : p = -q ^ 2 * Complex.exp (-4 * Complex.I * φ₁) + Complex.exp (2 * Complex.I * φ₁) := by
    have hsq : q ^ 2 * Complex.exp (-4 * Complex.I * φ₁) =
        (q * Complex.exp (-2 * Complex.I * φ₁)) ^ 2 := by
      rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    have hpow1 : Complex.exp (Complex.I * (φ₁ + φ₂)) ^ 2 =
        Complex.exp (2 * Complex.I * (φ₁ + φ₂)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hpow2 : Complex.exp (Complex.I * (φ₁ - φ₂)) ^ 2 =
        Complex.exp (2 * Complex.I * (φ₁ - φ₂)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hcross : Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (Complex.I * (φ₁ - φ₂)) =
        Complex.exp (2 * Complex.I * φ₁) := by
      rw [exp_I_mul_add]; congr 1; ring
    rw [neg_mul, hsq, h29, add_sq, hpow1, hpow2, h28]
    linear_combination 2 * hcross
  have h31 : q = (r₁ : ℂ) * Complex.exp (Complex.I * (3 * φ₁ + Real.pi)) := by
    rw [← h3]
    have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have hexp : Complex.exp (Complex.I * (3 * φ₁ + Real.pi)) =
        Complex.exp (3 * Complex.I * φ₁) * Complex.exp (Complex.I * Real.pi) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp, hpi]; ring
  have h33 : p = ((1 - r₁ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * φ₁) := by
    have hq2 : q ^ 2 * Complex.exp (-4 * Complex.I * φ₁) =
        ((r₁ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * φ₁) := by
      rw [← h3, neg_sq, mul_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp (2 * (3 * Complex.I * φ₁)) * Complex.exp (-4 * Complex.I * φ₁) =
          Complex.exp (2 * Complex.I * φ₁) := by
        rw [← Complex.exp_add]; congr 1; ring
      push_cast; linear_combination r₁ ^ 2 * hexp
    rw [h30, neg_mul, hq2]; push_cast; ring
  have h32_1 : ‖p‖ = 1 - r₁ ^ 2 := by
    have hnn : 0 ≤ 1 - r₁ ^ 2 := by nlinarith
    have hnorm2 : ‖Complex.exp (2 * Complex.I * (φ₁ : ℂ))‖ = 1 := by simp [Complex.norm_exp]
    rw [h33, norm_mul, hnorm2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have h32_2 : 1 - r₁ ^ 2 = 1 - ‖q‖ ^ 2 := by
    have hnq : ‖q‖ = r₁ := by
      rw [← h3, norm_neg, norm_mul, hnorm3, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₁0]
    rw [hnq]
  have hparab : (φ₁ = 0 ∨ φ₁ = Real.pi ∨ φ₁ = -Real.pi) → p = -q ^ 2 + 1 := by
    intro hphi
    have he4 : Complex.exp (-4 * Complex.I * φ₁) = 1 := by
      rcases hphi with rfl | rfl | rfl
      · simp
      · rw [show -4 * Complex.I * (Real.pi : ℂ) = -((2 : ℕ) * ((2 * Real.pi) * Complex.I)) by
            push_cast; ring, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
        norm_num
      · rw [show -4 * Complex.I * ((-Real.pi : ℝ) : ℂ) = (2 : ℕ) * ((2 * Real.pi) * Complex.I) by
            push_cast; ring, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
        norm_num
    have he2 : Complex.exp (2 * Complex.I * φ₁) = 1 := by
      rcases hphi with rfl | rfl | rfl
      · simp
      · rw [show 2 * Complex.I * (Real.pi : ℂ) = (2 * Real.pi) * Complex.I by ring,
          Complex.exp_two_pi_mul_I]
      · rw [show 2 * Complex.I * ((-Real.pi : ℝ) : ℂ) = -((2 * Real.pi) * Complex.I) by
            push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [h30, he4, he2, mul_one]
  have hnot : ¬ (∀ lam : ℂ, lam ^ 3 + p * lam + q = 0 → ‖lam‖ < 1) := by
    intro hall
    let z₂ : ℂ := Complex.exp (Complex.I * (φ₂ + φ₁))
    have hroot : z₂ ^ 3 + p * z₂ + q = 0 := by
      have ha : Complex.exp (Complex.I * (φ₁ + φ₂)) = z₂ := by
        dsimp [z₂]; congr 2; ring
      have hs : Complex.exp (Complex.I * (φ₁ - φ₂)) = Complex.exp (Complex.I * (-φ₂ + φ₁)) := by
        congr 2; ring
      have hprod1 : z₂ * Complex.exp (Complex.I * (-φ₂ + φ₁)) =
          Complex.exp (2 * Complex.I * φ₁) := by
        dsimp [z₂]; rw [exp_I_mul_add]; congr 1; ring
      have hprod3 : Complex.exp (Complex.I * φ₁) * z₂ * Complex.exp (Complex.I * (-φ₂ + φ₁)) =
          Complex.exp (3 * Complex.I * φ₁) := by
        rw [mul_assoc, hprod1, mul_comm, ← Complex.exp_add]; congr 1; ring
      calc z₂ ^ 3 + p * z₂ + q
          = z₂ ^ 2 * (Complex.exp (Complex.I * (φ₂ + φ₁)) + Complex.exp (Complex.I * (-φ₂ + φ₁)) +
              (r₁ : ℂ) * Complex.exp (Complex.I * φ₁)) := by
              rw [← h2, ← h3, ha, hs, ← hprod1, ← hprod3]; dsimp [z₂]; ring
        _ = 0 := by rw [h1, mul_zero]
    have hlt := hall z₂ hroot
    have hnormz₂ : ‖z₂‖ = 1 := by dsimp [z₂]; simp [Complex.norm_exp]
    rw [hnormz₂] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨h26, h27, h28, h29, h30, h31, h32_1, h32_2, h33, hparab, hnot⟩

/-! ### 3. Real `3 × 3` Jacobi Convergence Region and Realizability (Eqs. (34)–(36)) -/

/-- Exact Jury–Schur–Cohn open unit-disk characterization for depressed real cubics `λ³ + p λ + q`:
every complex root satisfies `‖lam‖ < 1` if and only if `-q - 1 < p`, `q - 1 < p`, and
`p < -q ^ 2 + 1` (Eq. `(34)` interior region, which forces `-1 < q < 1`). -/
theorem forall_norm_lt_one_cubic_depressed_iff (p q : ℝ) :
    (∀ lam : ℂ, lam ^ 3 + (p : ℂ) * lam + (q : ℂ) = 0 → ‖lam‖ < 1) ↔
      -q - 1 < p ∧ q - 1 < p ∧ p < -q ^ 2 + 1 := by
  have hcubic := Polynomial.forall_norm_lt_one_of_cubic_iff 0 p q
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at hcubic
  rw [hcubic]
  constructor
  · rintro ⟨h1, h2, hq, hp⟩
    obtain ⟨hpm, hpp⟩ := abs_lt.mp (by simpa using hp)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hq_abs : |q| - 1 < p := by
      rcases le_or_gt 0 q with hq | hq
      · rw [abs_of_nonneg hq]; exact h2
      · rw [abs_of_neg hq]; linarith
    have hq_sq : |q| ^ 2 + |q| - 2 < 0 := by
      have hsq : |q| ^ 2 = q ^ 2 := sq_abs q
      linarith
    have hq_lt : |q| < 1 := by
      have hfac : (|q| - 1) * (|q| + 2) < 0 := by linarith
      have hpos : 0 < |q| + 2 := by linarith [abs_nonneg q]
      have hneg := (mul_neg_iff.mp hfac).resolve_left (fun ⟨hl, hr⟩ ↦ by linarith)
      linarith
    have hq_sq_le : q ^ 2 ≤ |q| := by
      have h1_lt := hq_lt.le
      have : |q| * |q| ≤ |q| * 1 := mul_le_mul_of_nonneg_left h1_lt (abs_nonneg q)
      nlinarith [sq_abs q]
    have hp_lo : -(1 - q ^ 2) < p := by linarith
    have hp_hi : p < 1 - q ^ 2 := by linarith
    exact ⟨by linarith, by linarith, hq_lt, by simpa [abs_neg] using abs_lt.mpr ⟨hp_lo, hp_hi⟩⟩

/-- Every point inside the real `3 × 3` Jacobi convergence range satisfies `-1 < q < 1`. -/
theorem abs_q_lt_one_of_jacobi_region {p q : ℝ} (h1 : -q - 1 < p) (h2 : q - 1 < p)
    (h3 : p < -q ^ 2 + 1) : -1 < q ∧ q < 1 := by
  have hq_abs : |q| - 1 < p := by
    rcases le_or_gt 0 q with hq | hq
    · rw [abs_of_nonneg hq]; exact h2
    · rw [abs_of_neg hq]; linarith
  have hfac : (|q| - 1) * (|q| + 2) < 0 := by have := sq_abs q; nlinarith
  have hpos : 0 < |q| + 2 := by linarith [abs_nonneg q]
  have hlt : |q| < 1 := by
    have hneg := (mul_neg_iff.mp hfac).resolve_left (fun ⟨hl, hr⟩ ↦ by linarith)
    linarith
  exact abs_lt.mp hlt

/-- **Section 4.1 main theorem (real `3 × 3` Jacobi convergence region, Eq. `(34)`)**:
a `3 × 3` real matrix `A` converges under the Jacobi method if and only if all diagonal entries are
nonzero and `(jacobiRealParamQ A, jacobiRealParamP A)` lies strictly inside the region bounded by
`p = -q - 1`, `p = q - 1`, and `p = -q ^ 2 + 1`. -/
theorem convergesJacobi_map_ofReal_fin_three_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ConvergesJacobi (A.map Complex.ofRealHom) ↔
      (∀ i : Fin 3, A i i ≠ 0) ∧
        let p := jacobiRealParamP A;
        let q := jacobiRealParamQ A;
        -q - 1 < p ∧ q - 1 < p ∧ p < -q ^ 2 + 1 := by
  constructor
  · intro hJ
    have hdet := hJ.det_ne_zero
    have hdiagC := hJ.diag_ne_zero
    have hdiag : ∀ i : Fin 3, A i i ≠ 0 := fun i hi ↦ by
      have := hdiagC i
      simp [hi] at this
    refine ⟨hdiag, ?_⟩
    have hroots := (convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiagC).mp hJ
    simp_rw [jacobiDetMatrix_fin_three_root_iff hdiagC, jacobiParamP_map_ofReal,
      jacobiParamQ_map_ofReal] at hroots
    exact (forall_norm_lt_one_cubic_depressed_iff (jacobiRealParamP A)
      (jacobiRealParamQ A)).mp hroots
  · rintro ⟨hdiag, hreg⟩
    have hdiagC : ∀ i : Fin 3, (A.map Complex.ofRealHom) i i ≠ 0 := fun i hi ↦ by
      simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at hi
      exact hdiag i hi
    have hdetC : (A.map Complex.ofRealHom).det ≠ 0 := by
      rw [← jacobiDetMatrix_one (A.map Complex.ofRealHom),
        jacobiDetMatrix_fin_three_eq_mul_canonical hdiagC]
      have hprod : (A.map Complex.ofRealHom) 0 0 * (A.map Complex.ofRealHom) 1 1 *
          (A.map Complex.ofRealHom) 2 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hdiagC 0) (hdiagC 1)) (hdiagC 2)
      refine mul_ne_zero hprod ?_
      rw [jacobiParamP_map_ofReal, jacobiParamQ_map_ofReal]
      have hpos : 0 < 1 + jacobiRealParamP A + jacobiRealParamQ A := by linarith [hreg.1]
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re] at hre
      norm_num at hre
      linarith
    refine (convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdetC hdiagC).mpr ?_
    simp_rw [jacobiDetMatrix_fin_three_root_iff hdiagC, jacobiParamP_map_ofReal,
      jacobiParamQ_map_ofReal]
    exact (forall_norm_lt_one_cubic_depressed_iff (jacobiRealParamP A)
      (jacobiRealParamQ A)).mpr hreg

/-- Every point `(q, p)` on the curves of Eq. `(34)` (`-1 ≤ q ≤ 1` and
`p = -q - 1 ∨ p = q - 1 ∨ p = -q ^ 2 + 1`) yields a cubic `λ³ + p λ + q = 0` having a root of
modulus `1`, and along the actual region boundary (`p = -q - 1` for `-1 ≤ q ≤ 0`, `p = q - 1` for
`0 ≤ q ≤ 1`, and `p = -q ^ 2 + 1` for `-1 ≤ q ≤ 1`) all roots have modulus `≤ 1`. -/
theorem exists_unit_norm_root_on_jacobi_boundary {q p : ℝ} (hq_lo : -1 ≤ q) (hq_hi : q ≤ 1)
    (hb : p = -q - 1 ∨ p = q - 1 ∨ p = -q ^ 2 + 1) :
    (∃ lam : ℂ, lam ^ 3 + (p : ℂ) * lam + (q : ℂ) = 0 ∧ ‖lam‖ = 1) ∧
      (((p = -q - 1 ∧ q ≤ 0) ∨ (p = q - 1 ∧ 0 ≤ q) ∨ p = -q ^ 2 + 1) →
        ∀ lam : ℂ, lam ^ 3 + (p : ℂ) * lam + (q : ℂ) = 0 → ‖lam‖ ≤ 1) := by
  constructor
  · rcases hb with rfl | rfl | rfl
    · refine ⟨1, ?_, by simp⟩; push_cast; ring
    · refine ⟨-1, ?_, by simp⟩; push_cast; ring
    · have hdisc : 0 ≤ 4 - q ^ 2 := by nlinarith
      let r : ℝ := Real.sqrt (4 - q ^ 2) / 2
      let lam : ℂ := ⟨q / 2, r⟩
      refine ⟨lam, ?_, ?_⟩
      · have hr2 : r ^ 2 = (4 - q ^ 2) / 4 := by
          dsimp [r]; rw [div_pow, Real.sq_sqrt hdisc]; norm_num
        have hfac : lam ^ 3 + ((-q ^ 2 + 1 : ℝ) : ℂ) * lam + (q : ℂ) =
            (lam + (q : ℂ)) * (lam ^ 2 - (q : ℂ) * lam + 1) := by
          push_cast; ring
        have hquad : lam ^ 2 - (q : ℂ) * lam + 1 = 0 := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, sq, lam]
            linarith [hr2]
          · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, sq, lam]
            ring
        rw [hfac, hquad, mul_zero]
      · have hr2 : r ^ 2 = (4 - q ^ 2) / 4 := by
          dsimp [r]; rw [div_pow, Real.sq_sqrt hdisc]; norm_num
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        have h1 : lam.re ^ 2 + lam.im ^ 2 = 1 := by
          change (q / 2) ^ 2 + r ^ 2 = 1; linarith [hr2]
        rw [h1, Real.sqrt_one]
  · intro hb_dom lam hlam
    rcases hb_dom with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | rfl
    · have hfac : lam ^ 3 + ((-q - 1 : ℝ) : ℂ) * lam + (q : ℂ) =
          (lam - 1) * (lam ^ 2 + lam - (q : ℂ)) := by push_cast; ring
      rw [hfac, mul_eq_zero, sub_eq_zero] at hlam
      rcases hlam with rfl | hq
      · simp
      · have hq' : lam ^ 2 + (1 : ℝ) * lam + ((-q : ℝ) : ℂ) = 0 := by
          simpa [sub_eq_add_neg] using hq
        exact (Polynomial.forall_norm_le_one_of_quadratic_iff 1 (-q)).mpr
          ⟨by linarith, by linarith, by rw [abs_neg]; exact abs_le.mpr ⟨hq_lo, hq_hi⟩⟩ lam hq'
    · have hfac : lam ^ 3 + ((q - 1 : ℝ) : ℂ) * lam + (q : ℂ) =
          (lam + 1) * (lam ^ 2 - lam + (q : ℂ)) := by push_cast; ring
      rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg] at hlam
      rcases hlam with rfl | hq
      · simp
      · have hq' : lam ^ 2 + ((-1 : ℝ) : ℂ) * lam + (q : ℂ) = 0 := by
          push_cast; linear_combination hq
        exact (Polynomial.forall_norm_le_one_of_quadratic_iff (-1) q).mpr
          ⟨by linarith, by linarith, abs_le.mpr ⟨hq_lo, hq_hi⟩⟩ lam hq'
    · have hfac : lam ^ 3 + ((-q ^ 2 + 1 : ℝ) : ℂ) * lam + (q : ℂ) =
          (lam + (q : ℂ)) * (lam ^ 2 + ((-q : ℝ) : ℂ) * lam + (1 : ℝ)) := by push_cast; ring
      rw [hfac, mul_eq_zero] at hlam
      rcases hlam with h1 | h2
      · have hlam_eq : lam = (-q : ℝ) := by push_cast; linear_combination h1
        rw [hlam_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact abs_le.mpr ⟨hq_lo, hq_hi⟩
      · exact (Polynomial.forall_norm_le_one_of_quadratic_iff (-q) 1).mpr
          ⟨by linarith, by linarith, by norm_num⟩ lam h2

/-- Every pair `(q, p) : ℝ × ℝ` is realized by an explicit real `3 × 3` nonsingular-diagonal
matrix `A` (`∀ i, A i i = 1`, `jacobiRealParamP A = p`, `jacobiRealParamQ A = q`), witnessing the
realizability of the full convergence region (lines 403–434). -/
theorem exists_fin_three_real_matrix_of_jacobiParams (q p : ℝ) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i : Fin 3, A i i ≠ 0) ∧ jacobiRealParamP A = p ∧ jacobiRealParamQ A = q := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 0
      | 1, 0 => -p | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => q  | 2, 1 => 0 | 2, 2 => 1
  refine ⟨A, fun i ↦ by fin_cases i <;> norm_num [A], ?_, ?_⟩
  · simp [A, jacobiRealParamP_def]
  · simp [A, jacobiRealParamQ_def]

/-- Parametric line relation (Eqs. `(35)`–`(36)`): when a `3 × 3` real matrix `A` has nonzero
diagonal entries and nonzero subdiagonal/superdiagonal couplings satisfying
`x * t = a` and `y / t = a` (`x = a₂₂/a₂₁`, `y = a₁₁/a₁₂`, `t = a₃₁/a₃₂`), one has
`jacobiRealParamP A = -a * jacobiRealParamQ A - 1 / a ^ 2`. -/
theorem jacobiParam_line_param {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : ∀ i : Fin 3, A i i ≠ 0) (ha21 : A 1 0 ≠ 0) (ha12 : A 0 1 ≠ 0) (ha32 : A 2 1 ≠ 0)
    (ha31 : A 2 0 ≠ 0) {a : ℝ} (ha : a ≠ 0)
    (hxt : (A 1 1 / A 1 0) * (A 2 0 / A 2 1) = a)
    (hyt : (A 0 0 / A 0 1) / (A 2 0 / A 2 1) = a) :
    jacobiRealParamP A = -a * jacobiRealParamQ A - 1 / a ^ 2 := by
  have hx : A 1 1 * A 2 0 = a * (A 1 0 * A 2 1) := by
    have h := hxt; field_simp [ha21, ha32] at h ⊢; linarith
  have hy : A 0 0 * A 2 1 = a * (A 0 1 * A 2 0) := by
    have h := hyt; field_simp [ha12, ha32, ha31] at h ⊢; linarith
  have hxy : A 0 0 * A 1 1 = a ^ 2 * (A 0 1 * A 1 0) := by
    have hmul : (A 1 1 * A 2 0) * (A 0 0 * A 2 1) =
        (a * (A 1 0 * A 2 1)) * (a * (A 0 1 * A 2 0)) := by rw [hx, hy]
    have hcancel : A 2 0 * A 2 1 ≠ 0 := mul_ne_zero ha31 ha32
    apply mul_right_cancel₀ hcancel
    linarith
  rw [jacobiRealParamP_def, jacobiRealParamQ_def]
  field_simp [hdiag 0, hdiag 1, hdiag 2, ha]
  have ht1 : A 0 2 * A 1 1 * A 2 0 = a * (A 0 2 * A 2 1 * A 1 0) := by
    calc A 0 2 * A 1 1 * A 2 0 = A 0 2 * (A 1 1 * A 2 0) := by ring
      _ = A 0 2 * (a * (A 1 0 * A 2 1)) := by rw [hx]
      _ = a * (A 0 2 * A 2 1 * A 1 0) := by ring
  have ht2 : A 1 2 * A 0 0 * A 2 1 = a * (A 0 1 * A 1 2 * A 2 0) := by
    calc A 1 2 * A 0 0 * A 2 1 = A 1 2 * (A 0 0 * A 2 1) := by ring
      _ = A 1 2 * (a * (A 0 1 * A 2 0)) := by rw [hy]
      _ = a * (A 0 1 * A 1 2 * A 2 0) := by ring
  have ht3 : A 0 1 * A 2 2 * A 1 0 * a ^ 2 = A 0 0 * A 1 1 * A 2 2 := by
    calc A 0 1 * A 2 2 * A 1 0 * a ^ 2 = (a ^ 2 * (A 0 1 * A 1 0)) * A 2 2 := by ring
      _ = A 0 0 * A 1 1 * A 2 2 := by rw [hxy]
  linear_combination -a ^ 2 * ht1 - a ^ 2 * ht2 - ht3

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

/-- Counterexample for the omitted `±π` quadrant shift in Eq. `(19)` (line 268) and its real-phase
invocation on line 371 of `arXiv:2307.09809`: at `(r₂, r₃, φ₁, φ₂, φ₃) = (1/2, 1/2, 0, π, π)`, the
first boundary Vieta system `(13)` holds with `q = -1/4 = (1/4) e^{i π}` (`r_q = 1/4`, `φ_q = π`)
and `p = -3/4 < 0`, so `p.arg = π`, whereas the printed unshifted `arctan` formula in Eq. `(19)`
evaluates to `arctan 0 = 0 ≠ π`. -/
theorem exists_counterexample_jacobi_eq19_line268 :
    let r₂ : ℝ := 1 / 2
    let r₃ : ℝ := 1 / 2
    let φ₁ : ℝ := 0
    let φ₂ : ℝ := Real.pi
    let φ₃ : ℝ := Real.pi
    let rq : ℝ := 1 / 4
    let φq : ℝ := Real.pi
    let p : ℂ := -3 / 4
    let q : ℂ := -1 / 4
    0 ≤ r₂ ∧ 0 ≤ r₃ ∧ r₂ ≤ 1 ∧ r₃ ≤ 1 ∧ 0 ≤ rq ∧
      Complex.exp (Complex.I * φ₁) + (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) +
          (r₃ : ℂ) * Complex.exp (Complex.I * φ₃) = 0 ∧
      (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) +
          (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₃)) +
          (r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₂ + φ₃)) = p ∧
      -((r₂ : ℂ) * (r₃ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂ + φ₃))) = q ∧
      q = (rq : ℂ) * Complex.exp (Complex.I * φq) ∧
      p.arg = Real.pi ∧
      Real.arctan ((rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) /
        (rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁))) = 0 ∧
      p.arg ≠ Real.arctan ((rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) /
        (rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁))) := by
  intro r₂ r₃ φ₁ φ₂ φ₃ rq φq p q
  have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have h2pi : Complex.exp (Complex.I * ((Real.pi : ℂ) + Real.pi)) = 1 := by
    rw [show Complex.I * ((Real.pi : ℂ) + Real.pi) = (2 * Real.pi) * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hp_arg : p.arg = Real.pi := by
    dsimp [p]
    exact Complex.arg_eq_pi_iff.mpr ⟨by norm_num, by norm_num⟩
  have hatan : Real.arctan ((rq * Real.sin (φq - φ₁) + Real.sin (2 * φ₁)) /
      (rq * Real.cos (φq - φ₁) + Real.cos (2 * φ₁))) = 0 := by
    dsimp [rq, φq, φ₁]
    simp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    hp_arg, hatan, ?_⟩
  · dsimp [r₂, r₃, φ₁, φ₂, φ₃]
    rw [mul_zero, Complex.exp_zero, hpi]
    norm_num
  · dsimp [r₂, r₃, φ₁, φ₂, φ₃, p]
    rw [zero_add, hpi, h2pi]
    norm_num
  · dsimp [r₂, r₃, φ₁, φ₂, φ₃, q]
    rw [zero_add, h2pi]
    norm_num
  · dsimp [rq, φq, q]
    rw [hpi]
    norm_num
  · rw [hp_arg, hatan]
    exact Real.pi_ne_zero

/-- Counterexample for the sign slip on line 382 of `arXiv:2307.09809` (`p = q ^ 2 + 1` instead of
`p = -q ^ 2 + 1`): the nonsingular real `3 × 3` matrix `A` realizing `(q, p) = (1, 2)` satisfies
`p = q ^ 2 + 1` and `-1 ≤ q ≤ 1`, yet `p ≠ -q ^ 2 + 1`, the cubic `λ³ + 2 λ + 1 = 0` has no root
on the unit circle `‖lam‖ = 1`, and Jacobi iteration diverges (`¬ ConvergesJacobi`). -/
theorem exists_counterexample_jacobi_parabola_line382 :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.det ≠ 0 ∧ (∀ i : Fin 3, A i i ≠ 0) ∧
      jacobiRealParamQ A = 1 ∧ jacobiRealParamP A = jacobiRealParamQ A ^ 2 + 1 ∧
      jacobiRealParamP A ≠ -(jacobiRealParamQ A) ^ 2 + 1 ∧
      (∀ lam : ℂ, (jacobiDetMatrix (A.map Complex.ofRealHom) lam).det = 0 → ‖lam‖ ≠ 1) ∧
      ¬ ConvergesJacobi (A.map Complex.ofRealHom) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1  | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => -2 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 1  | 2, 1 => 0 | 2, 2 => 1
  have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [A]
  have hdiag : ∀ i : Fin 3, A i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [A]
  have hdiagC : ∀ i : Fin 3, (A.map Complex.ofRealHom) i i ≠ 0 := fun i hi ↦ by
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at hi
    exact hdiag i hi
  have hq : jacobiRealParamQ A = 1 := by simp [A, jacobiRealParamQ_def]
  have hp : jacobiRealParamP A = 2 := by simp [A, jacobiRealParamP_def]
  refine ⟨A, hdet, hdiag, hq, by rw [hp, hq]; norm_num, by rw [hp, hq]; norm_num, ?_, ?_⟩
  · intro lam hlam hnorm1
    rw [jacobiDetMatrix_fin_three_root_iff hdiagC, jacobiParamP_map_ofReal,
      jacobiParamQ_map_ofReal, hp, hq] at hlam
    have hsum : lam ^ 3 + 1 = -((2 : ℂ) * lam) := by push_cast at hlam; linear_combination hlam
    have hsq_eq : ‖lam ^ 3 + 1‖ ^ 2 = 4 := by
      rw [hsum, norm_neg, norm_mul, hnorm1, mul_one]; norm_num
    have hnorm3 : ‖lam ^ 3‖ = 1 := by rw [norm_pow, hnorm1, one_pow]
    have hlam3_sq : (lam ^ 3).re ^ 2 + (lam ^ 3).im ^ 2 = 1 := by
      have h := Complex.sq_norm (lam ^ 3)
      rw [hnorm3, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      exact h.symm
    have hexp : ‖lam ^ 3 + 1‖ ^ 2 = 2 + 2 * (lam ^ 3).re := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero]
      linarith [hlam3_sq]
    have hre1 : (lam ^ 3).re = 1 := by linarith
    have him0 : (lam ^ 3).im = 0 := by nlinarith [hlam3_sq]
    have hlam3 : lam ^ 3 = 1 := Complex.ext hre1 him0
    have h2 : (2 : ℂ) * (lam + 1) = 0 := by push_cast at hlam; linear_combination hlam - hlam3
    have hlam_eq : lam = -1 := by
      rw [← add_eq_zero_iff_eq_neg]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hlam_eq] at hlam3
    norm_num at hlam3
  · rw [convergesJacobi_map_ofReal_fin_three_iff]
    rintro ⟨_, _, _, hlt⟩
    rw [hp, hq] at hlt
    linarith

/-- Counterexample for the omitted imaginary unit `i` in two exponents of Eq. `(25)` (line 315 of
`arXiv:2307.09809`): for `(r₁, φ₁, φ₂) = (1, 0, 2π / 3)` and `(p, q) = (0, -1)`, Eq. `(24)` holds
since `(λ - 1)(λ - e^{2πi/3})(λ - e^{-2πi/3}) = λ³ - 1`, whereas line 315's real-exponent
expression evaluates to `1 + 2 cosh(2π / 3) > 3 ≠ 0 = p`. -/
theorem exists_counterexample_jacobi_eq25_line315 :
    let r₁ : ℝ := 1
    let φ₁ : ℝ := 0
    let φ₂ : ℝ := 2 * Real.pi / 3
    let p : ℂ := 0
    let q : ℂ := -1
    (X - C ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁))) *
        (X - C (Complex.exp (Complex.I * (φ₂ + φ₁)))) *
        (X - C (Complex.exp (Complex.I * (-φ₂ + φ₁)))) =
      X ^ 3 + C p * X + C q ∧
      Complex.exp (2 * Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp ((φ₁ + φ₂ : ℂ)) * Complex.exp (Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp ((φ₁ - φ₂ : ℂ)) * Complex.exp (Complex.I * φ₁) ≠ p := by
  intro r₁ φ₁ φ₂ p q
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have he1 :
      Complex.exp (Complex.I * (φ₂ + φ₁)) + Complex.exp (Complex.I * (-φ₂ + φ₁)) = -1 := by
    have ha : Complex.exp (Complex.I * (φ₂ + φ₁)) =
        Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
      dsimp [φ₁, φ₂]; congr 1; push_cast; ring
    have hs : Complex.exp (Complex.I * (-φ₂ + φ₁)) =
        Complex.exp ((-(2 * Real.pi / 3) : ℝ) * Complex.I) := by
      dsimp [φ₁, φ₂]; congr 1; push_cast; ring
    rw [ha, hs]
    apply Complex.ext
    · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, hcos]
      norm_num
    · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp
  have heprod :
      Complex.exp (Complex.I * (φ₂ + φ₁)) * Complex.exp (Complex.I * (-φ₂ + φ₁)) = 1 := by
    rw [exp_I_mul_add]; simp [φ₁]
  constructor
  · have hr1 : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) = 1 := by simp [r₁, φ₁]
    rw [hr1]
    have hexp : (X - 1 : ℂ[X]) * (X - C (Complex.exp (Complex.I * (φ₂ + φ₁)))) *
        (X - C (Complex.exp (Complex.I * (-φ₂ + φ₁)))) =
        (X - 1) * (X ^ 2 - C (Complex.exp (Complex.I * (φ₂ + φ₁)) +
            Complex.exp (Complex.I * (-φ₂ + φ₁))) * X +
          C (Complex.exp (Complex.I * (φ₂ + φ₁)) * Complex.exp (Complex.I * (-φ₂ + φ₁)))) := by
      simp only [map_add, map_mul]; ring
    rw [show C (1 : ℂ) = 1 from C_1, hexp, he1, heprod]
    simp only [p, q, map_neg, map_one, C_0, zero_mul, add_zero]
    ring
  · intro heq
    have hlhs : Complex.exp (2 * Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp ((φ₁ + φ₂ : ℂ)) * Complex.exp (Complex.I * φ₁) +
        (r₁ : ℂ) * Complex.exp ((φ₁ - φ₂ : ℂ)) * Complex.exp (Complex.I * φ₁) =
        ((1 + Real.exp (2 * Real.pi / 3) + Real.exp (-(2 * Real.pi / 3)) : ℝ) : ℂ) := by
      dsimp [r₁, φ₁, φ₂]
      push_cast
      simp
    rw [hlhs] at heq
    have h0 : 1 + Real.exp (2 * Real.pi / 3) + Real.exp (-(2 * Real.pi / 3)) = 0 :=
      Complex.ofReal_eq_zero.mp heq
    linarith [Real.exp_pos (2 * Real.pi / 3), Real.exp_pos (-(2 * Real.pi / 3))]

end Papers.arxiv_2307_09809
end
