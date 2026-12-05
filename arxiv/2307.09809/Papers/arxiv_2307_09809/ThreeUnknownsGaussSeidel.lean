module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Khrapov and Nikita Volkov, "Comparative analysis of Jacobi and Gauss-Seidel iterative
methods", arXiv:2307.09809, https://arxiv.org/abs/2307.09809. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_09809.ThreeUnknownsJacobi

/-!
# Gauss–Seidel Convergence and Comparison for `3 × 3` Linear Systems (`arXiv:2307.09809`)

This module formalizes Section 4.2 (Eqs. (37)–(47) and Examples 1–2) of Pavel Khrapov and Nikita
Volkov, *Comparative analysis of Jacobi and Gauss-Seidel iterative methods* (`arXiv:2307.09809`):

1. **Quadratic reduction (Eqs. (37)–(38))**:
   explicit `3 × 3` Gauss–Seidel determinant `lam * (a * lam^2 + d * lam + b)` with
   `a = a₁₁ a₂₂ a₃₃`, `b = a₁₂ a₂₃ a₃₁`, `d = a₂₁ a₁₃ a₃₂ - a₁₃ a₂₂ a₃₁ - a₃₂ a₁₁ a₂₃ -
   a₂₁ a₃₃ a₁₂`, and the relation `d = (p + q) a - b`.
2. **Complex Vieta and boundary parameterization (Eqs. (39)–(43))**:
   complex Vieta system `-a r₁ e^{i φ₁} - a r₂ e^{i φ₂} = d`, `a r₁ r₂ e^{i(φ₁+φ₂)} = b`,
   necessary disk bound `‖b / a‖ < 1`, boundary `d = -a e^{i φ₁} - b e^{-i φ₁}`, and modulus,
   tangent, and exact quadrant-aware principal-argument formulas for `d₁ = d / a`, `b₁ = b / a`
   (repairing Eq. (43)).
3. **Real convergence region and comparison with Jacobi (Eqs. (44)–(47))**:
   bidirectional characterization `ConvergesGaussSeidel (A.map Complex.ofRealHom) ↔
   (∀ i, A i i ≠ 0) ∧ |d| < |a + b| ∧ |b / a| < 1` (covering both `a > 0` and `a < 0`), the
   complex-conjugate simplification `0 < b / a < 1` when `d² < 4 a b`, the `(q, p)` band
   `-q - 1 < p < -q + (a + 2 b) / a` bounded inside `-q - 1 < p < -q + 3`, and containment of
   the Jacobi region whenever `1 / 2 ≤ b / a < 1`.
4. **Examples 1 and 2 and compiled-source discrepancy counterexample**:
   explicit verification of Example 1 (`a = 2, b = 1`, Jacobi implies Gauss–Seidel, converse
   false), Example 2 (`A = [[-8, 6, -4], [-9, 8, 6], [4, -5, 3]]`, `a = -192, b = 144`,
   `p = -50/192, q = 36/192`, where Jacobi converges and Gauss–Seidel diverges), and a concrete
   counterexample to the omitted `±π` shift in Eq. (43) (line 496).

## Main declarations

- `Papers.arxiv_2307_09809.gsParamA`, `Papers.arxiv_2307_09809.gsParamD`,
  `Papers.arxiv_2307_09809.gsParamB`, `Papers.arxiv_2307_09809.gsRealParamA`,
  `Papers.arxiv_2307_09809.gsRealParamD`, `Papers.arxiv_2307_09809.gsRealParamB`,
  `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_three_det`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix_fin_three_det`,
  `Papers.arxiv_2307_09809.gsParamD_eq_add_mul_sub`.
- `Papers.arxiv_2307_09809.gs_complex_vieta`, `Papers.arxiv_2307_09809.gs_complex_boundary`.
- `Papers.arxiv_2307_09809.forall_norm_lt_one_quadratic_ne_zero_iff`,
  `Papers.arxiv_2307_09809.forall_norm_lt_one_quadratic_neg_disc_iff`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_fin_three_iff`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_fin_three_qp_iff`,
  `Papers.arxiv_2307_09809.gs_region_qp_iff`, `Papers.arxiv_2307_09809.gs_band_bounds`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_one_eighth`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_half`.
- `Papers.arxiv_2307_09809.example1_gs_contains_jacobi`,
  `Papers.arxiv_2307_09809.example2_jacobi_not_gs`,
  `Papers.arxiv_2307_09809.exists_counterexample_gs_eq43_line496`.

## Source correspondence

Coverage in `KhrapovVolkovComparativeAnalysis.tex`
(`arXiv:2307.09809`):
- Section 4.2 (lines 435–614):
  - `\label{37}`–`\label{38}` (lines 436–454):
    `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_three_det`,
    `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix_fin_three_det`,
    `Papers.arxiv_2307_09809.gsParamA`, `Papers.arxiv_2307_09809.gsParamD`,
    `Papers.arxiv_2307_09809.gsParamB`.
  - `\label{39}`–`\label{43}` (lines 456–497): `Papers.arxiv_2307_09809.gs_complex_vieta`,
    `Papers.arxiv_2307_09809.gs_complex_boundary`.
  - `\label{44}`–`\label{45}` (lines 498–516):
    `Papers.arxiv_2307_09809.forall_norm_lt_one_quadratic_ne_zero_iff`,
    `Papers.arxiv_2307_09809.forall_norm_lt_one_quadratic_neg_disc_iff`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_fin_three_iff`.
  - `\label{46}`–`\label{47}` and `d = (p + q)a - b` (lines 517–554):
    `Papers.arxiv_2307_09809.gsParamD_eq_add_mul_sub`,
    `Papers.arxiv_2307_09809.gs_region_qp_iff`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_fin_three_qp_iff`,
    `Papers.arxiv_2307_09809.gs_band_bounds`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_one_eighth`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_half`.
  - Example 1 (lines 556–575): `Papers.arxiv_2307_09809.example1_gs_contains_jacobi`.
  - Example 2 (lines 576–613): `Papers.arxiv_2307_09809.example2_jacobi_not_gs`.

## Formalization Notes

One compiled-source discrepancy in Section 4.2 (`arXiv:2307.09809`):
1. Eq. `(43)` (line 496) writes `arg(d₁) = arctan((sin φ₁ + r_{b₁} sin φ₂) /
   (cos φ₁ + r_{b₁} cos φ₂))` without the `±π` quadrant shift for `d₁.re < 0` (since
   `d₁ = -(e^{i φ₁} + r_{b₁} e^{i φ₂})` carries a leading minus sign and `arctan` takes values in
   `(-π/2, π/2)`); disproved in
   `Papers.arxiv_2307_09809.exists_counterexample_gs_eq43_line496` and repaired in
   `Papers.arxiv_2307_09809.gs_complex_boundary`.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2307_09809

/-! ### 1. Quadratic Reduction and Parameters `(a, d, b)` (Eqs. (37)–(38)) -/

/-- Leading quadratic coefficient `a = a₁₁ a₂₂ a₃₃` for `3 × 3` complex Gauss–Seidel iteration. -/
def gsParamA (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ := A 0 0 * A 1 1 * A 2 2

/-- Linear quadratic coefficient `d` in Eq. `(38)` for `3 × 3` complex Gauss–Seidel iteration. -/
def gsParamD (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 1 0 * A 0 2 * A 2 1 - A 0 2 * A 1 1 * A 2 0 -
    A 2 1 * A 0 0 * A 1 2 - A 1 0 * A 2 2 * A 0 1

/-- Constant quadratic coefficient `b = a₁₂ a₂₃ a₃₁` in Eq. `(38)`. -/
def gsParamB (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ := A 0 1 * A 1 2 * A 2 0

/-- Real leading quadratic coefficient `a = a₁₁ a₂₂ a₃₃` for `3 × 3` real Gauss–Seidel. -/
def gsRealParamA (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 0 0 * A 1 1 * A 2 2

/-- Real linear quadratic coefficient `d` in Eq. `(38)` for `3 × 3` real Gauss–Seidel. -/
def gsRealParamD (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 1 0 * A 0 2 * A 2 1 - A 0 2 * A 1 1 * A 2 0 -
    A 2 1 * A 0 0 * A 1 2 - A 1 0 * A 2 2 * A 0 1

/-- Real constant quadratic coefficient `b = a₁₂ a₂₃ a₃₁` in Eq. `(38)`. -/
def gsRealParamB (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 0 1 * A 1 2 * A 2 0

/-- Definitional formula for `Papers.arxiv_2307_09809.gsParamA`. -/
theorem gsParamA_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gsParamA A = A 0 0 * A 1 1 * A 2 2 := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.gsParamD`. -/
theorem gsParamD_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gsParamD A = A 1 0 * A 0 2 * A 2 1 - A 0 2 * A 1 1 * A 2 0 -
      A 2 1 * A 0 0 * A 1 2 - A 1 0 * A 2 2 * A 0 1 := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.gsParamB`. -/
theorem gsParamB_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gsParamB A = A 0 1 * A 1 2 * A 2 0 := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.gsRealParamA`. -/
theorem gsRealParamA_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gsRealParamA A = A 0 0 * A 1 1 * A 2 2 := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.gsRealParamD`. -/
theorem gsRealParamD_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gsRealParamD A = A 1 0 * A 0 2 * A 2 1 - A 0 2 * A 1 1 * A 2 0 -
      A 2 1 * A 0 0 * A 1 2 - A 1 0 * A 2 2 * A 0 1 := by rfl

/-- Definitional formula for `Papers.arxiv_2307_09809.gsRealParamB`. -/
theorem gsRealParamB_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gsRealParamB A = A 0 1 * A 1 2 * A 2 0 := by rfl

@[simp, grind =] theorem gsParamA_map_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gsParamA (A.map Complex.ofRealHom) = (gsRealParamA A : ℂ) := by
  simp only [gsParamA_def, gsRealParamA_def, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast; rfl

@[simp, grind =] theorem gsParamD_map_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gsParamD (A.map Complex.ofRealHom) = (gsRealParamD A : ℂ) := by
  simp only [gsParamD_def, gsRealParamD_def, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast; rfl

@[simp, grind =] theorem gsParamB_map_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gsParamB (A.map Complex.ofRealHom) = (gsRealParamB A : ℂ) := by
  simp only [gsParamB_def, gsRealParamB_def, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast; rfl

/-- Explicit determinant formula (Eqs. `(37)`–`(38)`) for the `3 × 3` Gauss–Seidel pencil. -/
theorem gaussSeidelDetMatrix_fin_three_det (A : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    (gaussSeidelDetMatrix A lam).det =
      lam * (gsParamA A * lam ^ 2 + gsParamD A * lam + gsParamB A) := by
  rw [Matrix.det_fin_three]
  simp only [gaussSeidelDetMatrix_apply, gsParamA_def, gsParamD_def, gsParamB_def, Fin.le_def]
  norm_num; ring

/-- Explicit reduced determinant formula (Eq. `(38)`) for `gaussSeidelReducedDetMatrix A lam`. -/
theorem gaussSeidelReducedDetMatrix_fin_three_det (A : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    (gaussSeidelReducedDetMatrix A lam).det =
      gsParamA A * lam ^ 2 + gsParamD A * lam + gsParamB A := by
  rw [Matrix.det_fin_three]
  simp only [gaussSeidelReducedDetMatrix_apply, gsParamA_def, gsParamD_def, gsParamB_def,
    Fin.le_def]
  norm_num; ring

/-- Polynomial form of Eq. `(38)` for `gaussSeidelReducedPoly A`. -/
theorem gaussSeidelReducedPoly_fin_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    gaussSeidelReducedPoly A =
      C (gsParamA A) * X ^ 2 + C (gsParamD A) * X + C (gsParamB A) := by
  apply Polynomial.funext; intro lam
  rw [gaussSeidelReducedPoly_eval, gaussSeidelReducedDetMatrix_fin_three_det]
  simp

/-- Parameter coupling identity `d = (p + q) * a - b` (line 519) for complex `3 × 3` matrices. -/
theorem gsParamD_eq_add_mul_sub {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdiag : ∀ i : Fin 3, A i i ≠ 0) :
    gsParamD A = (jacobiParamP A + jacobiParamQ A) * gsParamA A - gsParamB A := by
  rw [gsParamD_def, jacobiParamP_def, jacobiParamQ_def, gsParamA_def, gsParamB_def]
  field_simp [hdiag 0, hdiag 1, hdiag 2]; ring

/-- Real parameter coupling identity `d = (p + q) * a - b` (line 519) for real `3 × 3` matrices. -/
theorem gsRealParamD_eq_add_mul_sub {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : ∀ i : Fin 3, A i i ≠ 0) :
    gsRealParamD A =
      (jacobiRealParamP A + jacobiRealParamQ A) * gsRealParamA A - gsRealParamB A := by
  rw [gsRealParamD_def, jacobiRealParamP_def, jacobiRealParamQ_def, gsRealParamA_def,
    gsRealParamB_def]
  field_simp [hdiag 0, hdiag 1, hdiag 2]; ring

/-! ### 2. Complex Vieta System and Boundary Formulas (Eqs. (39)–(43)) -/

private lemma gs_exp_I_mul_add (a b : ℝ) :
    Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * (a + b)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma gs_norm_exp_I_mul (a : ℝ) : ‖Complex.exp (Complex.I * a)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

/-- Complex Vieta system (Eqs. `(39)`–`(40)`): when `a * lam² + d * lam + b` factors with open
unit-disk roots `r₁ e^{i φ₁}` and `r₂ e^{i φ₂}` (`0 ≤ r₁, r₂ < 1`, `a ≠ 0`), one has
`-a r₁ e^{i φ₁} - a r₂ e^{i φ₂} = d`, `a r₁ r₂ e^{i(φ₁ + φ₂)} = b`, and `‖b / a‖ < 1`. -/
theorem gs_complex_vieta {a d b : ℂ} (ha : a ≠ 0) {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂) (hr₁1 : r₁ < 1) (hr₂1 : r₂ < 1)
    (hpoly : C a * X ^ 2 + C d * X + C b =
      C a * (X - C ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁))) *
        (X - C ((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)))) :
    -a * (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) -
        a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = d ∧
      a * (r₁ : ℂ) * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) = b ∧
      ‖b / a‖ < 1 := by
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hpoly
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hpoly
  have hexp : C a * (X - C ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁))) *
      (X - C ((r₂ : ℂ) * Complex.exp (Complex.I * φ₂))) =
      C a * X ^ 2 + C (-a * (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) -
        a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) * X +
      C (a * (r₁ : ℂ) * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂))) := by
    rw [← gs_exp_I_mul_add]
    simp only [map_neg, map_sub, map_mul]
    ring
  rw [hexp] at hc1 hc0
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc1 hc0
  norm_num at hc1 hc0
  have hd_eq : -a * (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) -
      a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = d := by linear_combination hc1.symm
  have hb_eq : a * (r₁ : ℂ) * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) = b := hc0.symm
  have hnorm : ‖b / a‖ < 1 := by
    have hdiv : b / a = (r₁ : ℂ) * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) := by
      rw [← hb_eq]; field_simp [ha]
    rw [hdiv, norm_mul, norm_mul, ← Complex.ofReal_add, gs_norm_exp_I_mul, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr₁0, abs_of_nonneg hr₂0]
    have hle : r₁ * r₂ ≤ r₁ := mul_le_of_le_one_right hr₁0 hr₂1.le
    linarith
  exact ⟨hd_eq, hb_eq, hnorm⟩

private lemma gs_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hmem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  exact (Real.arctan_eq_of_tan_eq (Complex.tan_arg z) hmem).symm

private lemma gs_arg_eq_arctan_add_pi_of_re_neg_of_im_nonneg {z : ℂ} (hre : z.re < 0)
    (him : 0 ≤ z.im) : z.arg = Real.arctan (z.im / z.re) + Real.pi := by
  have hnre : 0 < (-z).re := by simp [hre]
  have hn_arg : (-z).arg = Real.arctan (z.im / z.re) := by
    rw [gs_arg_eq_arctan_of_re_pos hnre, Complex.neg_im, Complex.neg_re, neg_div_neg_eq]
  rcases eq_or_lt_of_le him with him0 | him_pos
  · have harg_pi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre, him0.symm⟩
    rw [harg_pi, ← him0, zero_div, Real.arctan_zero, zero_add]
  · have hneg : (-z).im < 0 := by simp [him_pos]
    have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg
    rw [neg_neg, hn_arg] at h
    exact h

private lemma gs_arg_eq_arctan_sub_pi_of_re_neg_of_im_neg {z : ℂ} (hre : z.re < 0)
    (him : z.im < 0) : z.arg = Real.arctan (z.im / z.re) - Real.pi := by
  have hnre : 0 < (-z).re := by simp [hre]
  have hnpos : 0 < (-z).im := by simp [him]
  have hn_arg : (-z).arg = Real.arctan (z.im / z.re) := by
    rw [gs_arg_eq_arctan_of_re_pos hnre, Complex.neg_im, Complex.neg_re, neg_div_neg_eq]
  have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hnpos
  rw [neg_neg, hn_arg] at h
  exact h

/-- Complex Gauss–Seidel boundary formulas (Eqs. `(41)`–`(43)`): on the boundary `r₁ = 1`,
`0 ≤ r₂ ≤ 1`, Eqs. `(39)` specialize to `d = -a e^{i φ₁} - b e^{-i φ₁}` and `a r₂ e^{i(φ₁+φ₂)} =
b`, with normalized modulus `‖d / a‖ = √(1 + rb₁² + 2 rb₁ cos(φ₁ - φ₂))`, tangent ratio and exact
quadrant-aware principal-argument formula for `Complex.arg (d / a)` (repairing Eq. `(43)`'s omitted
`±π` shift when `d₁.re < 0`), closed-disk root bound `‖lam‖ ≤ 1`, and non-convergence. -/
theorem gs_complex_boundary {a d b : ℂ} (ha : a ≠ 0) {r₂ φ₁ φ₂ : ℝ} (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (hd : -a * Complex.exp (Complex.I * φ₁) - a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = d)
    (hb : a * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) = b) :
    d = -a * Complex.exp (Complex.I * φ₁) - b * Complex.exp (-Complex.I * φ₁) ∧
      (∀ (d₁ b₁ : ℂ) (rb₁ φb₁ : ℝ), d₁ = d / a → b₁ = b / a → 0 ≤ rb₁ →
        b₁ = (rb₁ : ℂ) * Complex.exp (Complex.I * φb₁) → φb₁ = φ₁ + φ₂ → rb₁ = r₂ →
        let t := (Real.sin φ₁ + rb₁ * Real.sin φ₂) / (Real.cos φ₁ + rb₁ * Real.cos φ₂);
        ‖d₁‖ = Real.sqrt (1 + rb₁ ^ 2 + 2 * rb₁ * Real.cos (φ₁ - φ₂)) ∧
        (d₁.re ≠ 0 → d₁.im / d₁.re = t) ∧
        (0 < d₁.re → d₁.arg = Real.arctan t) ∧
        (d₁.re < 0 → 0 ≤ d₁.im → d₁.arg = Real.arctan t + Real.pi) ∧
        (d₁.re < 0 → d₁.im < 0 → d₁.arg = Real.arctan t - Real.pi)) ∧
      (∀ lam : ℂ, a * lam ^ 2 + d * lam + b = 0 → ‖lam‖ ≤ 1) ∧
      ¬ (∀ lam : ℂ, a * lam ^ 2 + d * lam + b = 0 → ‖lam‖ < 1) := by
  have hb_exp : b * Complex.exp (-Complex.I * φ₁) =
      a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) := by
    have hadd : Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (-Complex.I * φ₁) =
        Complex.exp (Complex.I * φ₂) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc b * Complex.exp (-Complex.I * φ₁)
        = a * (r₂ : ℂ) * (Complex.exp (Complex.I * (φ₁ + φ₂)) * Complex.exp (-Complex.I * φ₁)) := by
            rw [← hb]; ring
      _ = a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) := by rw [hadd]
  have h41 : d = -a * Complex.exp (Complex.I * φ₁) - b * Complex.exp (-Complex.I * φ₁) := by
    rw [hb_exp, hd]
  have hpol : ∀ (d₁ b₁ : ℂ) (rb₁ φb₁ : ℝ), d₁ = d / a → b₁ = b / a → 0 ≤ rb₁ →
      b₁ = (rb₁ : ℂ) * Complex.exp (Complex.I * φb₁) → φb₁ = φ₁ + φ₂ → rb₁ = r₂ →
      let t := (Real.sin φ₁ + rb₁ * Real.sin φ₂) / (Real.cos φ₁ + rb₁ * Real.cos φ₂);
      ‖d₁‖ = Real.sqrt (1 + rb₁ ^ 2 + 2 * rb₁ * Real.cos (φ₁ - φ₂)) ∧
      (d₁.re ≠ 0 → d₁.im / d₁.re = t) ∧
      (0 < d₁.re → d₁.arg = Real.arctan t) ∧
      (d₁.re < 0 → 0 ≤ d₁.im → d₁.arg = Real.arctan t + Real.pi) ∧
      (d₁.re < 0 → d₁.im < 0 → d₁.arg = Real.arctan t - Real.pi) := by
    intro d₁ b₁ rb₁ φb₁ hd₁ hb₁ _ hb₁_eq hφ hrb
    dsimp only
    have hd₁_form : d₁ = -(Complex.exp (Complex.I * φ₁) +
        (rb₁ : ℂ) * Complex.exp (Complex.I * φ₂)) := by
      rw [hd₁, ← hd, hrb]
      field_simp [ha]; ring
    have hnorm : ‖d₁‖ = Real.sqrt (1 + rb₁ ^ 2 + 2 * rb₁ * Real.cos (φ₁ - φ₂)) := by
      have hre : (Complex.exp (Complex.I * φ₁) + (rb₁ : ℂ) * Complex.exp (Complex.I * φ₂)).re =
          Real.cos φ₁ + rb₁ * Real.cos φ₂ := by
        rw [Complex.add_re, mul_comm Complex.I, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp (Complex.I * φ₁) + (rb₁ : ℂ) * Complex.exp (Complex.I * φ₂)).im =
          Real.sin φ₁ + rb₁ * Real.sin φ₂ := by
        rw [Complex.add_im, mul_comm Complex.I, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rw [hd₁_form, norm_neg, Complex.norm_eq_sqrt_sq_add_sq, hre, him]
      congr 1
      have h1 := Real.sin_sq_add_cos_sq φ₁
      have h2 := Real.sin_sq_add_cos_sq φ₂
      have hsub := Real.cos_sub φ₁ φ₂
      nlinarith
    have hre : d₁.re = -(Real.cos φ₁ + rb₁ * Real.cos φ₂) := by
      rw [hd₁_form, Complex.neg_re, Complex.add_re, mul_comm Complex.I, mul_comm Complex.I,
        Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : d₁.im = -(Real.sin φ₁ + rb₁ * Real.sin φ₂) := by
      rw [hd₁_form, Complex.neg_im, Complex.add_im, mul_comm Complex.I, mul_comm Complex.I,
        Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hdiv : d₁.im / d₁.re =
        (Real.sin φ₁ + rb₁ * Real.sin φ₂) / (Real.cos φ₁ + rb₁ * Real.cos φ₂) := by
      rw [him, hre, neg_div_neg_eq]
    exact ⟨hnorm, fun _ ↦ hdiv,
      fun hpos ↦ (gs_arg_eq_arctan_of_re_pos hpos).trans (by rw [hdiv]),
      fun hneg hnn ↦ (gs_arg_eq_arctan_add_pi_of_re_neg_of_im_nonneg hneg hnn).trans (by rw [hdiv]),
      fun hneg hlt ↦ (gs_arg_eq_arctan_sub_pi_of_re_neg_of_im_neg hneg hlt).trans (by rw [hdiv])⟩
  have hle : ∀ lam : ℂ, a * lam ^ 2 + d * lam + b = 0 → ‖lam‖ ≤ 1 := by
    intro lam hlam
    have hfac : a * lam ^ 2 + d * lam + b =
        a * (lam - Complex.exp (Complex.I * φ₁)) *
          (lam - (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) := by
      rw [← hd, ← hb, ← gs_exp_I_mul_add]; ring
    rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_right ha, sub_eq_zero, sub_eq_zero] at hlam
    rcases hlam with rfl | rfl
    · rw [gs_norm_exp_I_mul]
    · rw [norm_mul, gs_norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₂0]
      exact hr₂1
  have hnot : ¬ (∀ lam : ℂ, a * lam ^ 2 + d * lam + b = 0 → ‖lam‖ < 1) := by
    intro hall
    let z₁ : ℂ := Complex.exp (Complex.I * φ₁)
    have hroot : a * z₁ ^ 2 + d * z₁ + b = 0 := by
      have hev : a * z₁ ^ 2 + d * z₁ + b =
          a * (z₁ - z₁) * (z₁ - (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) := by
        rw [← hd, ← hb, ← gs_exp_I_mul_add]
        dsimp [z₁]; ring
      rw [hev, sub_self, mul_zero, zero_mul]
    have hlt := hall z₁ hroot
    rw [gs_norm_exp_I_mul] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨h41, hpol, hle, hnot⟩

/-! ### 3. Real `3 × 3` Gauss–Seidel Region and Comparison with Jacobi (Eqs. (44)–(47)) -/

private lemma forall_norm_lt_one_quadratic_pos_iff {a d b : ℝ} (ha : 0 < a) :
    (∀ lam : ℂ, (a : ℂ) * lam ^ 2 + (d : ℂ) * lam + (b : ℂ) = 0 → ‖lam‖ < 1) ↔
      |d| < |a + b| ∧ |b / a| < 1 := by
  rw [Polynomial.forall_norm_lt_one_of_pos_quadratic_iff ha]
  have hdiv : |b / a| < 1 ↔ |b| < a := by rw [abs_div, abs_of_pos ha, div_lt_one ha]
  constructor
  · rintro ⟨h1, h2, hb⟩
    have hab : 0 < a + b := by linarith [(abs_lt.mp hb).1]
    refine ⟨?_, hdiv.mpr hb⟩
    rw [abs_of_pos hab]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hd, hba⟩
    have hb : |b| < a := hdiv.mp hba
    have hab : 0 < a + b := by linarith [(abs_lt.mp hb).1]
    rw [abs_of_pos hab] at hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    exact ⟨by linarith, by linarith, hb⟩

/-- Exact open unit-disk criterion (Eq. `(44)`) for any real quadratic `a λ² + d λ + b` with
`a ≠ 0` (covering both `a > 0` and `a < 0`): every complex root satisfies `‖lam‖ < 1` if and only if
`|d| < |a + b|` and `|b / a| < 1`. -/
theorem forall_norm_lt_one_quadratic_ne_zero_iff {a d b : ℝ} (ha : a ≠ 0) :
    (∀ lam : ℂ, (a : ℂ) * lam ^ 2 + (d : ℂ) * lam + (b : ℂ) = 0 → ‖lam‖ < 1) ↔
      |d| < |a + b| ∧ |b / a| < 1 := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hpos' : 0 < -a := neg_pos.mpr hneg
    have hroot_eq : ∀ lam : ℂ,
        ((a : ℂ) * lam ^ 2 + (d : ℂ) * lam + (b : ℂ) = 0) ↔
          ((-a : ℝ) : ℂ) * lam ^ 2 + ((-d : ℝ) : ℂ) * lam + ((-b : ℝ) : ℂ) = 0 := by
      intro lam
      push_cast
      constructor <;> intro h <;> linear_combination -h
    simp_rw [hroot_eq]
    rw [forall_norm_lt_one_quadratic_pos_iff hpos']
    have hab : |-a + -b| = |a + b| := by
      rw [show -a + -b = -(a + b) by ring, abs_neg]
    rw [abs_neg, hab, neg_div_neg_eq]
  · exact forall_norm_lt_one_quadratic_pos_iff hpos

/-- Complex-conjugate simplification (Eq. `(45)` and lines 509–513): when `a ≠ 0` and
`d ^ 2 < 4 * a * b`, `|d| < |a + b|` holds automatically and every root satisfies `‖lam‖ < 1`
if and only if `0 < b / a ∧ b / a < 1`. -/
theorem forall_norm_lt_one_quadratic_neg_disc_iff {a d b : ℝ} (ha : a ≠ 0)
    (hdisc : d ^ 2 < 4 * a * b) :
    (∀ lam : ℂ, (a : ℂ) * lam ^ 2 + (d : ℂ) * lam + (b : ℂ) = 0 → ‖lam‖ < 1) ↔
      0 < b / a ∧ b / a < 1 := by
  rw [forall_norm_lt_one_quadratic_ne_zero_iff ha]
  have hab_pos : 0 < a * b := by nlinarith [sq_nonneg d]
  have hba_pos : 0 < b / a := by
    have hid : b / a = (a * b) / a ^ 2 := by field_simp [ha]
    rw [hid]
    exact div_pos hab_pos (sq_pos_of_ne_zero ha)
  have hd_lt : |d| < |a + b| := sq_lt_sq.mp (by nlinarith [sq_nonneg (a - b)])
  constructor
  · rintro ⟨_, hba⟩
    exact ⟨hba_pos, (abs_lt.mp hba).2⟩
  · rintro ⟨_, hlt⟩
    exact ⟨hd_lt, abs_lt.mpr ⟨by linarith, hlt⟩⟩

/-- **Section 4.2 main theorem (real `3 × 3` Gauss–Seidel convergence region, Eq. `(44)`)**:
a `3 × 3` real matrix `A` converges under Gauss–Seidel iteration if and only if all diagonal entries
are nonzero, `|gsRealParamD A| < |gsRealParamA A + gsRealParamB A|`, and
`|gsRealParamB A / gsRealParamA A| < 1`. -/
theorem convergesGaussSeidel_map_ofReal_fin_three_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) ↔
      (∀ i : Fin 3, A i i ≠ 0) ∧
        |gsRealParamD A| < |gsRealParamA A + gsRealParamB A| ∧
        |gsRealParamB A / gsRealParamA A| < 1 := by
  constructor
  · intro hGS
    have hdet := hGS.det_ne_zero
    have hdiagC := hGS.diag_ne_zero
    have hdiag : ∀ i : Fin 3, A i i ≠ 0 := fun i hi ↦ by
      have := hdiagC i
      simp [hi] at this
    refine ⟨hdiag, ?_⟩
    have ha : gsRealParamA A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hdiag 0) (hdiag 1)) (hdiag 2)
    have hroots := (convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdet hdiagC).mp hGS
    simp_rw [gaussSeidelReducedPoly_eval, gaussSeidelReducedDetMatrix_fin_three_det,
      gsParamA_map_ofReal, gsParamD_map_ofReal, gsParamB_map_ofReal] at hroots
    exact (forall_norm_lt_one_quadratic_ne_zero_iff ha).mp hroots
  · rintro ⟨hdiag, hd_lt, hb_lt⟩
    have ha : gsRealParamA A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hdiag 0) (hdiag 1)) (hdiag 2)
    have hroots := (forall_norm_lt_one_quadratic_ne_zero_iff ha).mpr ⟨hd_lt, hb_lt⟩
    have hdiagC : ∀ i : Fin 3, (A.map Complex.ofRealHom) i i ≠ 0 := fun i hi ↦ by
      simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at hi
      exact hdiag i hi
    have hdetC : (A.map Complex.ofRealHom).det ≠ 0 := by
      intro h0
      rw [← gaussSeidelReducedDetMatrix_one (A.map Complex.ofRealHom),
        gaussSeidelReducedDetMatrix_fin_three_det, gsParamA_map_ofReal, gsParamD_map_ofReal,
        gsParamB_map_ofReal] at h0
      have hlt := hroots 1 (by simpa using h0)
      norm_num at hlt
    refine (convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdetC hdiagC).mpr ?_
    simp_rw [gaussSeidelReducedPoly_eval, gaussSeidelReducedDetMatrix_fin_three_det,
      gsParamA_map_ofReal, gsParamD_map_ofReal, gsParamB_map_ofReal]
    exact hroots

/-- Band equivalence (Eqs. `(46)`–`(47)` and line 534): for every `a ≠ 0`, `b`, `p`, `q`,
`|(p + q) * a - b| < |a + b| ∧ |b / a| < 1` if and only if
`-q - 1 < p ∧ p < -q + (a + 2 * b) / a ∧ |b / a| < 1` (uniformly for both `a > 0` and
`a < 0`). -/
theorem gs_region_qp_iff {a b p q : ℝ} (ha : a ≠ 0) :
    (|(p + q) * a - b| < |a + b| ∧ |b / a| < 1) ↔
      (-q - 1 < p ∧ p < -q + (a + 2 * b) / a ∧ |b / a| < 1) := by
  have ha_abs : 0 < |a| := abs_pos.mpr ha
  have hlhs : |(p + q) * a - b| = |a| * |p + q - b / a| := by
    rw [← abs_mul]; congr 1; field_simp [ha]
  have hrhs : |a + b| = |a| * |1 + b / a| := by
    rw [← abs_mul]; congr 1; field_simp [ha]
  have hmul_lt : |(p + q) * a - b| < |a + b| ↔ |p + q - b / a| < |1 + b / a| := by
    rw [hlhs, hrhs, mul_lt_mul_iff_right₀ ha_abs]
  have hband : (a + 2 * b) / a = 1 + 2 * (b / a) := by field_simp [ha]
  rw [hmul_lt, hband]
  constructor
  · rintro ⟨habs, hba⟩
    have hpos : 0 < 1 + b / a := by linarith [(abs_lt.mp hba).1]
    rw [abs_of_pos hpos] at habs
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    exact ⟨by linarith, by linarith, hba⟩
  · rintro ⟨hl, hu, hba⟩
    have hpos : 0 < 1 + b / a := by linarith [(abs_lt.mp hba).1]
    refine ⟨?_, hba⟩
    rw [abs_of_pos hpos]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `(q, p)` band characterization of real `3 × 3` Gauss–Seidel convergence (Eqs. `(46)`–`(47)`):
`ConvergesGaussSeidel (A.map Complex.ofRealHom)` iff `∀ i, A i i ≠ 0` and
`-q - 1 < p < -q + (a + 2 b) / a` with `|b / a| < 1`. -/
theorem convergesGaussSeidel_map_ofReal_fin_three_qp_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) ↔
      (∀ i : Fin 3, A i i ≠ 0) ∧
        let p := jacobiRealParamP A;
        let q := jacobiRealParamQ A;
        let a := gsRealParamA A;
        let b := gsRealParamB A;
        -q - 1 < p ∧ p < -q + (a + 2 * b) / a ∧ |b / a| < 1 := by
  rw [convergesGaussSeidel_map_ofReal_fin_three_iff]
  refine and_congr_right fun hdiag ↦ ?_
  have ha : gsRealParamA A ≠ 0 := mul_ne_zero (mul_ne_zero (hdiag 0) (hdiag 1)) (hdiag 2)
  rw [gsRealParamD_eq_add_mul_sub hdiag]
  exact gs_region_qp_iff ha

/-- Envelope bounds (line 539): when `a ≠ 0` and `|b / a| < 1`, the upper intercept
`(a + 2 * b) / a` strictly lies inside `(-1, 3)`. -/
theorem gs_band_bounds {a b : ℝ} (ha : a ≠ 0) (hb : |b / a| < 1) :
    -1 < (a + 2 * b) / a ∧ (a + 2 * b) / a < 3 := by
  have hid : (a + 2 * b) / a = 1 + 2 * (b / a) := by field_simp [ha]
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  rw [hid]
  exact ⟨by linarith, by linarith⟩

/-- Sharp regional containment comparison (lines 536–575): whenever `1 / 8 ≤ b / a < 1`
(so the Gauss–Seidel upper intercept `(a + 2 b) / a ≥ 5 / 4` lies at or above the tangent to
`p = -q ^ 2 + 1` at `q = 1 / 2`), the entire `3 × 3` real Jacobi convergence region is contained in
the Gauss–Seidel convergence band. -/
theorem convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_one_eighth
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hlo : 1 / 8 ≤ gsRealParamB A / gsRealParamA A)
    (hhi : gsRealParamB A / gsRealParamA A < 1)
    (hJ : ConvergesJacobi (A.map Complex.ofRealHom)) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) := by
  rw [convergesJacobi_map_ofReal_fin_three_iff] at hJ
  obtain ⟨hdiag, h1, _, h3⟩ := hJ
  rw [convergesGaussSeidel_map_ofReal_fin_three_qp_iff]
  refine ⟨hdiag, h1, ?_, abs_lt.mpr ⟨by linarith, hhi⟩⟩
  have ha : gsRealParamA A ≠ 0 := mul_ne_zero (mul_ne_zero (hdiag 0) (hdiag 1)) (hdiag 2)
  have hid : (gsRealParamA A + 2 * gsRealParamB A) / gsRealParamA A =
      1 + 2 * (gsRealParamB A / gsRealParamA A) := by field_simp [ha]
  rw [hid]
  nlinarith [sq_nonneg (jacobiRealParamQ A - 1 / 2)]

/-- Regional containment comparison (lines 536–575): whenever `1 / 2 ≤ b / a < 1`, the entire
`3 × 3` real Jacobi convergence region is contained in the Gauss–Seidel convergence band. -/
theorem convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_half {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hlo : 1 / 2 ≤ gsRealParamB A / gsRealParamA A)
    (hhi : gsRealParamB A / gsRealParamA A < 1)
    (hJ : ConvergesJacobi (A.map Complex.ofRealHom)) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) :=
  convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_one_eighth (by linarith) hhi hJ

/-- **Example 1 (lines 556–575)**: when `gsRealParamA A = 2` and `gsRealParamB A = 1`, one has
`|b / a| = 1 / 2 < 1`, `(a + 2 b) / a = 2`, and Jacobi convergence implies Gauss–Seidel convergence,
while the converse fails (explicitly witnessed by `A₁ = [[2, 1, 0], [-2, 1, 1], [1, 0, 1]]`). -/
theorem example1_gs_contains_jacobi :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, gsRealParamA A = 2 → gsRealParamB A = 1 →
      |gsRealParamB A / gsRealParamA A| = 1 / 2 ∧
        (gsRealParamA A + 2 * gsRealParamB A) / gsRealParamA A = 2 ∧
        (ConvergesJacobi (A.map Complex.ofRealHom) →
          ConvergesGaussSeidel (A.map Complex.ofRealHom))) ∧
    (∃ A₁ : Matrix (Fin 3) (Fin 3) ℝ,
      A₁.det ≠ 0 ∧ gsRealParamA A₁ = 2 ∧ gsRealParamB A₁ = 1 ∧
      ConvergesGaussSeidel (A₁.map Complex.ofRealHom) ∧
      ¬ ConvergesJacobi (A₁.map Complex.ofRealHom)) := by
  constructor
  · intro A ha hb
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, hb]; norm_num
    · rw [ha, hb]; norm_num
    · exact convergesGaussSeidel_of_convergesJacobi_of_ratio_ge_half
        (by rw [ha, hb]) (by rw [ha, hb]; norm_num)
  · let A₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 2  | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => -2 | 1, 1 => 1 | 1, 2 => 1
        | 2, 0 => 1  | 2, 1 => 0 | 2, 2 => 1
    have hdet : A₁.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [A₁]
    have hdiag : ∀ i : Fin 3, A₁ i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [A₁]
    have ha : gsRealParamA A₁ = 2 := by simp [A₁, gsRealParamA_def]
    have hb : gsRealParamB A₁ = 1 := by simp [A₁, gsRealParamB_def]
    have hd : gsRealParamD A₁ = 2 := by simp [A₁, gsRealParamD_def]
    have hGS : ConvergesGaussSeidel (A₁.map Complex.ofRealHom) := by
      rw [convergesGaussSeidel_map_ofReal_fin_three_iff]
      refine ⟨hdiag, ?_, ?_⟩
      · rw [ha, hb, hd]; norm_num
      · rw [ha, hb]; norm_num
    have hnotJ : ¬ ConvergesJacobi (A₁.map Complex.ofRealHom) := by
      rw [convergesJacobi_map_ofReal_fin_three_iff]
      have hp : jacobiRealParamP A₁ = 1 := by simp [A₁, jacobiRealParamP_def]
      have hq : jacobiRealParamQ A₁ = 1 / 2 := by simp [A₁, jacobiRealParamQ_def]
      rintro ⟨_, _, _, hlt⟩
      rw [hp, hq] at hlt
      norm_num at hlt
    exact ⟨A₁, hdet, ha, hb, hGS, hnotJ⟩

/-- **Example 2 (lines 576–613)**: for `A₂ = [[-8, 6, -4], [-9, 8, 6], [4, -5, 3]]`, one has
`a = -192`, `b = 144`, `|b / a| < 1`, `(a + 2 b) / a = -1 / 2`, `p = -50 / 192`, `q = 36 / 192`,
Jacobi converges, and Gauss–Seidel diverges; moreover, for `(a, b) = (-192, 144)` there exist
matrices with arbitrarily large `|p|` and `|q|` where Gauss–Seidel converges while Jacobi
diverges. -/
theorem example2_jacobi_not_gs :
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -8 | 0, 1 => 6  | 0, 2 => -4
        | 1, 0 => -9 | 1, 1 => 8  | 1, 2 => 6
        | 2, 0 => 4  | 2, 1 => -5 | 2, 2 => 3
    A₂.det ≠ 0 ∧ gsRealParamA A₂ = -192 ∧ gsRealParamB A₂ = 144 ∧
      |gsRealParamB A₂ / gsRealParamA A₂| < 1 ∧
      (gsRealParamA A₂ + 2 * gsRealParamB A₂) / gsRealParamA A₂ = -1 / 2 ∧
      jacobiRealParamP A₂ = -50 / 192 ∧ jacobiRealParamQ A₂ = 36 / 192 ∧
      ConvergesJacobi (A₂.map Complex.ofRealHom) ∧
      ¬ ConvergesGaussSeidel (A₂.map Complex.ofRealHom) ∧
      (∀ R : ℝ, ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
        B.det ≠ 0 ∧ gsRealParamA B = -192 ∧ gsRealParamB B = 144 ∧
        R < |jacobiRealParamP B| ∧ R < |jacobiRealParamQ B| ∧
        ConvergesGaussSeidel (B.map Complex.ofRealHom) ∧
        ¬ ConvergesJacobi (B.map Complex.ofRealHom)) := by
  intro A₂
  have hdet : A₂.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [A₂]
  have hdiag : ∀ i : Fin 3, A₂ i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [A₂]
  have ha : gsRealParamA A₂ = -192 := by simp [A₂, gsRealParamA_def]; norm_num
  have hb : gsRealParamB A₂ = 144 := by simp [A₂, gsRealParamB_def]; norm_num
  have hd : gsRealParamD A₂ = -130 := by simp [A₂, gsRealParamD_def]; norm_num
  have hp : jacobiRealParamP A₂ = -50 / 192 := by
    simp [A₂, jacobiRealParamP_def]; norm_num
  have hq : jacobiRealParamQ A₂ = 36 / 192 := by
    simp [A₂, jacobiRealParamQ_def]; norm_num
  have hJ : ConvergesJacobi (A₂.map Complex.ofRealHom) := by
    rw [convergesJacobi_map_ofReal_fin_three_iff, hp, hq]
    refine ⟨hdiag, by norm_num, by norm_num, by norm_num⟩
  have hnotGS : ¬ ConvergesGaussSeidel (A₂.map Complex.ofRealHom) := by
    rw [convergesGaussSeidel_map_ofReal_fin_three_iff]
    rintro ⟨_, hlt, _⟩
    rw [ha, hb, hd] at hlt
    norm_num at hlt
  refine ⟨hdet, ha, hb, by rw [ha, hb]; norm_num, by rw [ha, hb]; norm_num, hp, hq, hJ,
    hnotGS, fun R ↦ ?_⟩
  let t : ℝ := 24 * (|R| + 2)
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -8 | 0, 1 => 7 | 0, 2 => t
      | 1, 0 => 8  | 1, 1 => 8 | 1, 2 => 144 / 7
      | 2, 0 => 1  | 2, 1 => 1 | 2, 2 => 3
  have hBdet : B.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    dsimp [B]
    norm_num
  have hBdiag : ∀ i : Fin 3, B i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [B]
  have hBa : gsRealParamA B = -192 := by simp [B, gsRealParamA_def]; norm_num
  have hBb : gsRealParamB B = 144 := by simp [B, gsRealParamB_def]; norm_num
  have hBd : gsRealParamD B = -24 / 7 := by simp [B, gsRealParamD_def]; ring
  have hBp : jacobiRealParamP B = |R| + 2 + 1 / 56 := by
    simp only [jacobiRealParamP_def, Matrix.of_apply, B, t]
    ring
  have hBq : jacobiRealParamQ B = -(|R| + 2) - 3 / 4 := by
    simp only [jacobiRealParamQ_def, Matrix.of_apply, B, t]
    ring
  have hR_lt_p : R < |jacobiRealParamP B| := by
    rw [hBp]
    have hnonneg : 0 ≤ |R| + 2 + 1 / 56 := by positivity
    rw [abs_of_nonneg hnonneg]
    linarith [le_abs_self R]
  have hR_lt_q : R < |jacobiRealParamQ B| := by
    rw [hBq]
    have hneg : -(|R| + 2) - 3 / 4 < 0 := by linarith [abs_nonneg R]
    rw [abs_of_neg hneg]
    linarith [le_abs_self R]
  have hB_GS : ConvergesGaussSeidel (B.map Complex.ofRealHom) := by
    rw [convergesGaussSeidel_map_ofReal_fin_three_iff, hBa, hBb, hBd]
    exact ⟨hBdiag, by norm_num, by norm_num⟩
  have hB_notJ : ¬ ConvergesJacobi (B.map Complex.ofRealHom) := by
    rw [convergesJacobi_map_ofReal_fin_three_iff]
    rintro ⟨_, h1, h2, h3⟩
    have hqb := abs_q_lt_one_of_jacobi_region h1 h2 h3
    rw [hBq] at hqb
    linarith [abs_nonneg R]
  exact ⟨B, hBdet, hBa, hBb, hR_lt_p, hR_lt_q, hB_GS, hB_notJ⟩

/-! ### 4. Compiled-Source Discrepancy Counterexample -/

/-- Counterexample for the omitted `±π` quadrant shift in Eq. `(43)` (line 496 of
`arXiv:2307.09809`): at `a = 1`, `r₂ = 1 / 2`, `φ₁ = φ₂ = 0`, the boundary equations `(41)` hold
with `d = -3 / 2`, `b = 1 / 2`, `d₁ = d / a = -3 / 2 < 0`, and `b₁ = b / a = 1 / 2` (`rb₁ = 1 / 2`,
`φb₁ = 0`), so `d₁.arg = π`, whereas the printed unshifted `arctan` formula in Eq. `(43)` evaluates
to `arctan 0 = 0 ≠ π`. -/
theorem exists_counterexample_gs_eq43_line496 :
    let a : ℂ := 1
    let r₂ : ℝ := 1 / 2
    let φ₁ : ℝ := 0
    let φ₂ : ℝ := 0
    let d : ℂ := -3 / 2
    let b : ℂ := 1 / 2
    let d₁ : ℂ := d / a
    let b₁ : ℂ := b / a
    let rb₁ : ℝ := 1 / 2
    let φb₁ : ℝ := 0
    a ≠ 0 ∧ 0 ≤ r₂ ∧ r₂ ≤ 1 ∧ 0 ≤ rb₁ ∧
      -a * Complex.exp (Complex.I * φ₁) - a * (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = d ∧
      a * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) = b ∧
      b₁ = (rb₁ : ℂ) * Complex.exp (Complex.I * φb₁) ∧
      φb₁ = φ₁ + φ₂ ∧ rb₁ = r₂ ∧
      d₁.arg = Real.pi ∧
      Real.arctan ((Real.sin φ₁ + rb₁ * Real.sin φ₂) /
        (Real.cos φ₁ + rb₁ * Real.cos φ₂)) = 0 ∧
      d₁.arg ≠ Real.arctan ((Real.sin φ₁ + rb₁ * Real.sin φ₂) /
        (Real.cos φ₁ + rb₁ * Real.cos φ₂)) := by
  intro a r₂ φ₁ φ₂ d b d₁ b₁ rb₁ φb₁
  have hd₁_arg : d₁.arg = Real.pi := by
    dsimp [d₁, d, a]
    exact Complex.arg_eq_pi_iff.mpr ⟨by norm_num, by norm_num⟩
  have hatan : Real.arctan ((Real.sin φ₁ + rb₁ * Real.sin φ₂) /
      (Real.cos φ₁ + rb₁ * Real.cos φ₂)) = 0 := by
    dsimp [φ₁, φ₂, rb₁]
    simp
  refine ⟨by norm_num [a], by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, rfl,
    hd₁_arg, hatan, ?_⟩
  · dsimp [a, r₂, φ₁, φ₂, d]; simp; norm_num
  · dsimp [a, r₂, φ₁, φ₂, b]; simp
  · dsimp [b₁, b, a, rb₁, φb₁]; simp
  · rw [hd₁_arg, hatan]
    exact Real.pi_ne_zero

end Papers.arxiv_2307_09809
end

