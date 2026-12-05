module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Shota Ogawa, "Improvement
   of selection formulas of mesh size and truncation numbers for the DE-Sinc approximation and
   its theoretical error bound", arXiv:2303.08334, https://arxiv.org/abs/2303.08334, DOI:
   https://doi.org/10.1007/s13160-023-00634-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.DeSinc

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Double-Exponential Approximation Example Functions (`arXiv:2303.08334`)

This module formalizes the double-exponential variable transformation
$\phi(\zeta) = \tanh((\pi / 2) \sinh \zeta)$ and the two benchmark test functions $f_1, f_2$ on
$[-1, 1]$ from Section 3 of Okayama and Ogawa (`arXiv:2303.08334`). Because $1 - \phi(\zeta)^2$,
$1 + \phi(\zeta)$, and $1 - \phi(\zeta)$ cross the non-positive real axis inside the complex
strips $\mathscr{D}_{3/2}$ and $\mathscr{D}_{\pi/6}$, we construct genuine holomorphic analytic
continuations $F_1 = f_1 \circ \phi$ and $F_2 = f_2 \circ \phi$ on those strips and establish
their membership in the double-exponential analytic strip classes
$\mathbf{L}^{\mathrm{DE}}_{2,2,1/2,1/2}(\mathscr{D}_{3/2})$ and
$\mathbf{L}^{\mathrm{DE}}_{4,4,1/2,3/4}(\mathscr{D}_{\pi/6})$.

## Main declarations

* `Papers.arxiv_2303_08334.deTransform`, `Papers.arxiv_2303_08334.deTransform_def`,
  `Papers.arxiv_2303_08334.deTransformReal`, `Papers.arxiv_2303_08334.deTransformReal_def`,
  `Papers.arxiv_2303_08334.deTransform_ofReal`,
  `Papers.arxiv_2303_08334.abs_deTransformReal_lt_one`:
  the complex and real double-exponential transformations $\phi(\zeta)$ and $\phi(x) \in (-1, 1)$.
* `Papers.arxiv_2303_08334.exampleF1Real`, `Papers.arxiv_2303_08334.exampleF1Real_def`,
  `Papers.arxiv_2303_08334.exampleF2Real`, `Papers.arxiv_2303_08334.exampleF2Real_def`:
  the real benchmark functions $f_1(t) = (1 - t^2)^{1/2}$ and
  $f_2(t) = (1 + t^2)^{1/2}(1 + t)^{1/2}(1 - t)^{3/4}$.
* `Papers.arxiv_2303_08334.exampleF1`, `Papers.arxiv_2303_08334.exampleF1_def`,
  `Papers.arxiv_2303_08334.exampleF1_ofReal`, `Papers.arxiv_2303_08334.exampleF1_sq_eq`,
  `Papers.arxiv_2303_08334.hasDEStripDecay_exampleF1`, `Papers.arxiv_2303_08334.exampleF1_zero`:
  holomorphic continuation $F_1(\zeta) = \cosh^{-1}((\pi/2)\sinh\zeta)$ and its strip decay class
  $\mathbf{L}^{\mathrm{DE}}_{2,2,1/2,1/2}(\mathscr{D}_{3/2})$.
* `Papers.arxiv_2303_08334.logOneAddExpNegPiSinh`,
  `Papers.arxiv_2303_08334.logOneAddExpNegPiSinh_spec`,
  `Papers.arxiv_2303_08334.logOneAddExpNegPiSinh_zero`,
  `Papers.arxiv_2303_08334.logOneAddExpPiSinh`,
  `Papers.arxiv_2303_08334.logOneAddExpPiSinh_spec`,
  `Papers.arxiv_2303_08334.logOneAddExpPiSinh_zero`,
  `Papers.arxiv_2303_08334.logCoshPiSinh`, `Papers.arxiv_2303_08334.logCoshPiSinh_spec`,
  `Papers.arxiv_2303_08334.logCoshPiSinh_zero`:
  normalized holomorphic logarithm branches of $1 + e^{-\pi \sinh \zeta}$,
  $1 + e^{\pi \sinh \zeta}$, and $\cosh(\pi \sinh \zeta)$ on $\mathscr{D}_{\pi/6}$.
* `Papers.arxiv_2303_08334.exampleF2`, `Papers.arxiv_2303_08334.exampleF2_def`,
  `Papers.arxiv_2303_08334.differentiableOn_exampleF2`,
  `Papers.arxiv_2303_08334.exampleF2_ofReal`, `Papers.arxiv_2303_08334.exampleF2_pow_four_eq`,
  `Papers.arxiv_2303_08334.hasDEStripDecay_exampleF2`, `Papers.arxiv_2303_08334.exampleF2_zero`:
  holomorphic continuation $F_2 = f_2 \circ \phi$ on $\mathscr{D}_{\pi/6}$ and its strip decay
  class $\mathbf{L}^{\mathrm{DE}}_{4,4,1/2,3/4}(\mathscr{D}_{\pi/6})$.

## Source correspondence

`improve-h-n-DE.tex` (Section 3):
* `\label{eq:f_1}`: `Papers.arxiv_2303_08334.exampleF1Real`,
  `Papers.arxiv_2303_08334.exampleF1`, `Papers.arxiv_2303_08334.hasDEStripDecay_exampleF1`.
* `\label{eq:f_2}`: `Papers.arxiv_2303_08334.exampleF2Real`,
  `Papers.arxiv_2303_08334.exampleF2`, `Papers.arxiv_2303_08334.hasDEStripDecay_exampleF2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08334

open Complex

/-! ### 1. Double-Exponential Transformation and Real Benchmark Functions -/

/-- Complex double-exponential transformation $\phi(\zeta) = \tanh((\pi / 2) \sinh \zeta)$. -/
@[expose] noncomputable def deTransform (ζ : ℂ) : ℂ :=
  Complex.tanh ((Real.pi / 2 : ℂ) * Complex.sinh ζ)

/-- Defining formula for `Papers.arxiv_2303_08334.deTransform`. -/
theorem deTransform_def (ζ : ℂ) :
    deTransform ζ = Complex.tanh ((Real.pi / 2 : ℂ) * Complex.sinh ζ) := rfl

/-- Real double-exponential transformation $\phi(x) = \tanh((\pi / 2) \sinh x)$. -/
@[expose] noncomputable def deTransformReal (x : ℝ) : ℝ :=
  Real.tanh (Real.pi / 2 * Real.sinh x)

/-- Defining formula for `Papers.arxiv_2303_08334.deTransformReal`. -/
theorem deTransformReal_def (x : ℝ) :
    deTransformReal x = Real.tanh (Real.pi / 2 * Real.sinh x) := rfl

/-- Restriction of `Papers.arxiv_2303_08334.deTransform` to the real line. -/
@[simp, grind =]
theorem deTransform_ofReal (x : ℝ) : deTransform (x : ℂ) = (deTransformReal x : ℂ) := by
  rw [deTransform_def, deTransformReal_def, Complex.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, ← Complex.ofReal_sinh,
    show (Real.pi / 2 : ℂ) * (Real.sinh x : ℂ) = ((Real.pi / 2 * Real.sinh x : ℝ) : ℂ) by
      push_cast; rfl,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_div]

/-- Range bound $|\phi(x)| < 1$ on the real line, ensuring $1 - \phi(x) > 0$ and
$1 + \phi(x) > 0$. -/
theorem abs_deTransformReal_lt_one (x : ℝ) : |deTransformReal x| < 1 := by
  rw [deTransformReal_def, Real.tanh_eq_sinh_div_cosh, abs_div,
    abs_of_pos (Real.cosh_pos _), div_lt_one (Real.cosh_pos _)]
  have hsq : Real.sinh (Real.pi / 2 * Real.sinh x) ^ 2 <
      Real.cosh (Real.pi / 2 * Real.sinh x) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi / 2 * Real.sinh x)]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (Real.cosh_pos _).le)

/-- First benchmark function on $[-1, 1]$: $f_1(t) = (1 - t^2)^{1/2}$. -/
@[expose] noncomputable def exampleF1Real (t : ℝ) : ℝ := (1 - t ^ 2) ^ (1 / 2 : ℝ)

/-- Defining formula for `Papers.arxiv_2303_08334.exampleF1Real`. -/
theorem exampleF1Real_def (t : ℝ) : exampleF1Real t = (1 - t ^ 2) ^ (1 / 2 : ℝ) := rfl

/-- Second benchmark function on $[-1, 1]$:
$f_2(t) = (1 + t^2)^{1/2} (1 + t)^{1/2} (1 - t)^{3/4}$. -/
@[expose] noncomputable def exampleF2Real (t : ℝ) : ℝ :=
  (1 + t ^ 2) ^ (1 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ) * (1 - t) ^ (3 / 4 : ℝ)

/-- Defining formula for `Papers.arxiv_2303_08334.exampleF2Real`. -/
theorem exampleF2Real_def (t : ℝ) :
    exampleF2Real t =
      (1 + t ^ 2) ^ (1 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ) * (1 - t) ^ (3 / 4 : ℝ) := rfl

/-! ### 2. First Example Function $F_1$ on $\mathscr{D}_{3/2}$ -/

private lemma cos_pi_div_two_mul_sin_pos {y : ℝ} (hy : |y| < Real.pi / 2) :
    0 < Real.cos (Real.pi / 2 * Real.sin |y|) := by
  have hsin_lt : Real.sin |y| < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [abs_nonneg y, Real.pi_pos], hy.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hy
  have hsin_nn : 0 ≤ Real.sin |y| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [abs_nonneg y, Real.pi_pos])
  exact Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], mul_lt_of_lt_one_right Real.pi_div_two_pos hsin_lt⟩

private lemma one_add_exp_neg_sinh_ne_zero {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    1 + Complex.exp (-Real.pi * Complex.sinh ζ) ≠ 0 := by
  have hge := Approximation.norm_one_add_exp_neg_sinh_ge ζ.re ζ.im hζ
  rw [Complex.re_add_im ζ] at hge
  have hpos : 0 < (1 + Real.exp (-Real.pi * Real.sinh ζ.re * Real.cos ζ.im)) *
      Real.cos (Real.pi / 2 * Real.sin |ζ.im|) :=
    mul_pos (by linarith [Real.exp_pos (-Real.pi * Real.sinh ζ.re * Real.cos ζ.im)])
      (cos_pi_div_two_mul_sin_pos hζ)
  exact norm_pos_iff.mp (hpos.trans_le hge)

private lemma one_add_exp_sinh_ne_zero {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    1 + Complex.exp (Real.pi * Complex.sinh ζ) ≠ 0 := by
  have hge := Approximation.norm_one_add_exp_sinh_ge ζ.re ζ.im hζ
  rw [Complex.re_add_im ζ] at hge
  have hpos : 0 < (1 + Real.exp (Real.pi * Real.sinh ζ.re * Real.cos ζ.im)) *
      Real.cos (Real.pi / 2 * Real.sin |ζ.im|) :=
    mul_pos (by linarith [Real.exp_pos (Real.pi * Real.sinh ζ.re * Real.cos ζ.im)])
      (cos_pi_div_two_mul_sin_pos hζ)
  exact norm_pos_iff.mp (hpos.trans_le hge)

private lemma sq_id_one_add_exp_cosh (w : ℂ) :
    (1 + Complex.exp (-w)) * (1 + Complex.exp w) = 4 * Complex.cosh (w / 2) ^ 2 := by
  rw [Complex.cosh]
  have h1 : Complex.exp (w / 2) * Complex.exp (-(w / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (w / 2) ^ 2 = Complex.exp w := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h3 : Complex.exp (-(w / 2)) ^ 2 = Complex.exp (-w) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h4 : Complex.exp (-w) * Complex.exp w = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination h4 - h2 - h3 - 2 * h1

private lemma cosh_pi_div_two_sinh_ne_zero {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh ζ) ≠ 0 := by
  intro hzero
  have hid := sq_id_one_add_exp_cosh ((Real.pi : ℂ) * Complex.sinh ζ)
  rw [show (Real.pi : ℂ) * Complex.sinh ζ / 2 = (Real.pi / 2 : ℂ) * Complex.sinh ζ by ring,
    hzero, show -((Real.pi : ℂ) * Complex.sinh ζ) = -Real.pi * Complex.sinh ζ by ring,
    show (4 : ℂ) * (0 : ℂ) ^ 2 = 0 by norm_num] at hid
  exact mul_ne_zero (one_add_exp_neg_sinh_ne_zero hζ) (one_add_exp_sinh_ne_zero hζ) hid

/-- Holomorphic continuation $F_1(\zeta) = \cosh^{-1}((\pi / 2) \sinh \zeta)$ of $f_1 \circ \phi$
on $\mathscr{D}_{3/2}$. -/
@[expose] noncomputable def exampleF1 (ζ : ℂ) : ℂ :=
  (Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh ζ))⁻¹

/-- Defining formula for `Papers.arxiv_2303_08334.exampleF1`. -/
theorem exampleF1_def (ζ : ℂ) :
    exampleF1 ζ = (Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh ζ))⁻¹ := rfl

/-- On the real line, `Papers.arxiv_2303_08334.exampleF1` agrees with $f_1 \circ \phi$. -/
@[simp, grind =]
theorem exampleF1_ofReal (x : ℝ) :
    exampleF1 (x : ℂ) = (exampleF1Real (deTransformReal x) : ℂ) := by
  rw [exampleF1_def, exampleF1Real_def, deTransformReal_def]
  set u : ℝ := Real.pi / 2 * Real.sinh x
  have hcosh_c : Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh (x : ℂ)) =
      (Real.cosh u : ℂ) := by
    rw [← Complex.ofReal_sinh,
      show (Real.pi / 2 : ℂ) * (Real.sinh x : ℂ) = (u : ℂ) by dsimp [u]; push_cast; rfl,
      ← Complex.ofReal_cosh]
  have hsub : 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    field_simp [(Real.cosh_pos u).ne']
    linear_combination hsq
  have hrpow : (1 - Real.tanh u ^ 2) ^ (1 / 2 : ℝ) = (Real.cosh u)⁻¹ := by
    rw [hsub, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (Real.cosh_pos u).le)]
    norm_num
  rw [hcosh_c, ← Complex.ofReal_inv, hrpow]

/-- Algebraic branch identity $F_1(\zeta)^2 = 1 - \phi(\zeta)^2$ on $\mathscr{D}_{3/2}$. -/
theorem exampleF1_sq_eq (ζ : ℂ) (hζ : |ζ.im| < 3 / 2) :
    exampleF1 ζ ^ 2 = 1 - deTransform ζ ^ 2 := by
  have hζpi : |ζ.im| < Real.pi / 2 := hζ.trans (by linarith [Real.pi_gt_three])
  have hc_ne := cosh_pi_div_two_sinh_ne_zero hζpi
  rw [exampleF1_def, deTransform_def, Complex.tanh_eq_sinh_div_cosh]
  set w : ℂ := (Real.pi / 2 : ℂ) * Complex.sinh ζ
  have hsq : Complex.cosh w ^ 2 - Complex.sinh w ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq w
  change (Complex.cosh w)⁻¹ ^ 2 = 1 - (Complex.sinh w / Complex.cosh w) ^ 2
  field_simp [hc_ne]
  linear_combination -hsq

/-- Membership of `Papers.arxiv_2303_08334.exampleF1` in
$\mathbf{L}^{\mathrm{DE}}_{2,2,1/2,1/2}(\mathscr{D}_{3/2})$. -/
theorem hasDEStripDecay_exampleF1 :
    Approximation.HasDEStripDecay exampleF1 2 2 (1 / 2) (1 / 2) (3 / 2) :=
  Approximation.hasDEStripDecay_inv_cosh_pi_div_two_sinh

/-- Normalization `exampleF1 0 = 1`, witnessing that `exampleF1` is non-zero. -/
@[simp, grind =]
theorem exampleF1_zero : exampleF1 0 = 1 := by
  simp [exampleF1_def]

/-! ### 3. Second Example Function $F_2$ on $\mathscr{D}_{\pi/6}$ -/

private lemma re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma sinh_ofReal_add_ofReal_mul_I (x y : ℝ) :
    Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast; ring

private lemma cosh_ofReal_add_ofReal_mul_I (u v : ℝ) :
    Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((Real.cosh u * Real.cos v : ℝ) : ℂ) +
        ((Real.sinh u * Real.sin v : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma sq_norm_cosh_add_mul_I (u v : ℝ) :
    ‖Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = Real.sinh u ^ 2 + Real.cos v ^ 2 := by
  rw [Complex.sq_norm, cosh_ofReal_add_ofReal_mul_I, Complex.normSq_apply,
    re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have hu : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hv : Real.cos v ^ 2 + Real.sin v ^ 2 = 1 := Real.cos_sq_add_sin_sq v
  linear_combination (Real.cos v ^ 2) * hu + (Real.sinh u ^ 2) * hv

private lemma abs_sin_lt_half {y : ℝ} (hy : |y| < Real.pi / 6) : |Real.sin y| < 1 / 2 := by
  have habs_sin : |Real.sin y| = Real.sin |y| := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0
        (by linarith [abs_of_nonneg hy0, hy, Real.pi_pos]))]
    · rw [abs_of_nonpos hy0, ← abs_neg (Real.sin y), ← Real.sin_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hy0)
          (by linarith [abs_of_nonpos hy0, hy, Real.pi_pos]))]
  rw [habs_sin, ← Real.sin_pi_div_six]
  exact Real.strictMonoOn_sin ⟨by linarith [abs_nonneg y, Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hy

private lemma cosh_pi_sinh_ne_zero {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 6) :
    Complex.cosh (Real.pi * Complex.sinh ζ) ≠ 0 := by
  intro hzero
  set x : ℝ := ζ.re
  set y : ℝ := ζ.im
  set u : ℝ := Real.pi * Real.sinh x * Real.cos y
  set v : ℝ := Real.pi * Real.cosh x * Real.sin y
  have harg : (Real.pi : ℂ) * Complex.sinh ζ = (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [← Complex.re_add_im ζ, sinh_ofReal_add_ofReal_mul_I]
    dsimp [u, v, x, y]; push_cast; ring
  have hsq : Real.sinh u ^ 2 + Real.cos v ^ 2 = 0 := by
    rw [← sq_norm_cosh_add_mul_I u v, ← harg, hzero, norm_zero, zero_pow two_ne_zero]
  have hsu : Real.sinh u = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.cos v)]) (sq_nonneg _))
  have hcv : Real.cos v = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.sinh u)]) (sq_nonneg _))
  have hu0 : u = 0 := Real.sinh_strictMono.injective (by rw [Real.sinh_zero]; exact hsu)
  have hcos_y_pos : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (hζ.trans (by linarith [Real.pi_pos])))
  have hx0 : x = 0 := by
    rcases mul_eq_zero.mp hu0 with hpu | hcy
    · exact Real.sinh_strictMono.injective (by
        rw [Real.sinh_zero]; exact (mul_eq_zero.mp hpu).resolve_left Real.pi_ne_zero)
    · exact False.elim (hcos_y_pos.ne' hcy)
  have hv_bound : |v| < Real.pi / 2 := by
    dsimp [v]; rw [hx0, Real.cosh_zero, mul_one, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [abs_sin_lt_half hζ, Real.pi_pos]
  exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp hv_bound)).ne' hcv

private lemma stripPiDivSix_isOpen : IsOpen {ζ : ℂ | |ζ.im| < Real.pi / 6} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma stripPiDivSix_isSimplyConnected :
    IsSimplyConnected {ζ : ℂ | |ζ.im| < Real.pi / 6} := by
  have hconv : Convex ℝ {ζ : ℂ | |ζ.im| < Real.pi / 6} := by
    have heq : {ζ : ℂ | |ζ.im| < Real.pi / 6} =
        {ζ : ℂ | -(Real.pi / 6) < ζ.im} ∩ {ζ : ℂ | ζ.im < Real.pi / 6} := by
      ext ζ; simp [abs_lt]
    rw [heq]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hne : ({ζ : ℂ | |ζ.im| < Real.pi / 6}).Nonempty := ⟨0, by simp [Real.pi_pos]⟩
  have : ContractibleSpace {ζ : ℂ | |ζ.im| < Real.pi / 6} :=
    Convex.contractibleSpace hconv hne
  exact SimplyConnectedSpace.ofContractible _

private lemma exists_stripLogBranch {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g {ζ : ℂ | |ζ.im| < Real.pi / 6})
    (hg_ne : ∀ ζ : ℂ, |ζ.im| < Real.pi / 6 → g ζ ≠ 0)
    (c : ℝ) (hc : g 0 = Complex.exp (c : ℂ)) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
        (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 → Complex.exp (L ζ) = g ζ) ∧
        L 0 = (c : ℂ) := by
  have h0 : (0 : ℂ) ∉ g '' {ζ : ℂ | |ζ.im| < Real.pi / 6} := by
    rintro ⟨ζ, hζ, hζ0⟩
    exact hg_ne ζ hζ hζ0
  obtain ⟨L₀, hL₀d, hL₀e⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    stripPiDivSix_isSimplyConnected stripPiDivSix_isOpen hg_diff h0
  have h0mem : (0 : ℂ) ∈ {ζ : ℂ | |ζ.im| < Real.pi / 6} := by simp [Real.pi_pos]
  refine ⟨fun ζ ↦ L₀ ζ + ((c : ℂ) - L₀ 0), hL₀d.add_const _, fun ζ hζ ↦ ?_, by ring⟩
  have hexp0 : Complex.exp (L₀ 0) = Complex.exp (c : ℂ) := by
    simpa [Function.comp_apply] using (hL₀e h0mem).trans hc
  have hexpζ : Complex.exp (L₀ ζ) = g ζ := by simpa [Function.comp_apply] using hL₀e hζ
  rw [Complex.exp_add, Complex.exp_sub, hexpζ, ← hexp0,
    div_self (Complex.exp_ne_zero _), mul_one]

private lemma eq_ofReal_log_of_exp_eq {L : ℂ → ℂ} {h : ℝ → ℝ}
    (hL_diff : DifferentiableOn ℂ L {ζ : ℂ | |ζ.im| < Real.pi / 6})
    (hh_cont : Continuous h) (hh_pos : ∀ x : ℝ, 0 < h x)
    (hexp : ∀ x : ℝ, Complex.exp (L (x : ℂ)) = (h x : ℂ))
    (h0 : L 0 = (Real.log (h 0) : ℂ)) (x : ℝ) :
    L (x : ℂ) = (Real.log (h x) : ℂ) := by
  have hL_cont : Continuous (fun t : ℝ ↦ L (t : ℂ)) :=
    hL_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun t ↦ by simp [Real.pi_pos]
  have hlog_cont : Continuous (fun t : ℝ ↦ (Real.log (h t) : ℂ)) :=
    Complex.continuous_ofReal.comp (hh_cont.log fun t ↦ (hh_pos t).ne')
  let D : ℝ → ℂ := fun t ↦ L (t : ℂ) - (Real.log (h t) : ℂ)
  have hD_cont : Continuous D := hL_cont.sub hlog_cont
  have hD_exp : ∀ t : ℝ, Complex.exp (D t) = 1 := fun t ↦ by
    dsimp [D]
    rw [Complex.exp_sub, hexp t, ← Complex.ofReal_exp, Real.exp_log (hh_pos t),
      div_self (Complex.ofReal_ne_zero.mpr (hh_pos t).ne')]
  let φ : ℝ → ℝ := fun t ↦ (D t).im / (2 * Real.pi)
  have hφ_cont : Continuous φ := (Complex.continuous_im.comp hD_cont).div_const _
  have hφ_int : ∀ t : ℝ, ∃ m : ℤ, φ t = m := fun t ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hD_exp t)
    refine ⟨m, ?_⟩
    have him : (D t).im = (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_assoc] using this
    dsimp [φ]
    rw [him, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hφ0 : φ 0 = 0 := by simp [φ, D, h0]
  have hS_eq : φ ⁻¹' {0} = φ ⁻¹' Set.Ioo (-1) 1 := by
    ext t
    obtain ⟨m, hm⟩ := hφ_int t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo, hm]
    refine ⟨fun h ↦ by rw [h]; norm_num, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hm0 : m = 0 := by
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    simp [hm0]
  have hclopen : IsClopen (φ ⁻¹' {0}) :=
    ⟨isClosed_singleton.preimage hφ_cont, hS_eq ▸ isOpen_Ioo.preimage hφ_cont⟩
  have hx_mem : x ∈ φ ⁻¹' {0} := (hclopen.eq_univ ⟨0, hφ0⟩).symm ▸ Set.mem_univ x
  have hφx : φ x = 0 := hx_mem
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hD_exp x)
  have him : (D x).im = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_assoc] using this
  have hk0 : (k : ℝ) = 0 := by
    have : (k : ℝ) * (2 * Real.pi) / (2 * Real.pi) = 0 := by simpa [φ, him] using hφx
    rwa [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at this
  have hDx0 : D x = 0 := by
    rw [hk, show (k : ℂ) = ((k : ℝ) : ℂ) from rfl, hk0, Complex.ofReal_zero, zero_mul]
  exact sub_eq_zero.mp hDx0

private lemma exists_logOneAddExpNegPiSinh :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
        (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 →
          Complex.exp (L ζ) = 1 + Complex.exp (-Real.pi * Complex.sinh ζ)) ∧
        L 0 = (Real.log 2 : ℂ) := by
  refine exists_stripLogBranch (g := fun ζ ↦ 1 + Complex.exp (-Real.pi * Complex.sinh ζ))
    (Differentiable.differentiableOn (by fun_prop))
    (fun ζ hζ ↦ one_add_exp_neg_sinh_ne_zero (hζ.trans (by linarith [Real.pi_pos])))
    (Real.log 2) ?_
  rw [Complex.sinh_zero, mul_zero, Complex.exp_zero, ← Complex.ofReal_exp,
    Real.exp_log two_pos]
  norm_num

/-- Normalized holomorphic logarithm branch of $1 + e^{-\pi \sinh \zeta}$ on
$\mathscr{D}_{\pi/6}$ taking the value $\log 2$ at $\zeta = 0$. -/
noncomputable def logOneAddExpNegPiSinh : ℂ → ℂ :=
  Classical.choose exists_logOneAddExpNegPiSinh

/-- Specification of `Papers.arxiv_2303_08334.logOneAddExpNegPiSinh`: holomorphy, exponential
inverse, and normalization at $0$. -/
theorem logOneAddExpNegPiSinh_spec :
    DifferentiableOn ℂ logOneAddExpNegPiSinh {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
      (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 →
        Complex.exp (logOneAddExpNegPiSinh ζ) = 1 + Complex.exp (-Real.pi * Complex.sinh ζ)) ∧
      logOneAddExpNegPiSinh 0 = (Real.log 2 : ℂ) :=
  Classical.choose_spec exists_logOneAddExpNegPiSinh

/-- Normalization of `Papers.arxiv_2303_08334.logOneAddExpNegPiSinh` at $0$. -/
@[simp, grind =]
theorem logOneAddExpNegPiSinh_zero : logOneAddExpNegPiSinh 0 = (Real.log 2 : ℂ) :=
  logOneAddExpNegPiSinh_spec.2.2

private lemma exists_logOneAddExpPiSinh :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
        (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 →
          Complex.exp (L ζ) = 1 + Complex.exp (Real.pi * Complex.sinh ζ)) ∧
        L 0 = (Real.log 2 : ℂ) := by
  refine exists_stripLogBranch (g := fun ζ ↦ 1 + Complex.exp (Real.pi * Complex.sinh ζ))
    (Differentiable.differentiableOn (by fun_prop))
    (fun ζ hζ ↦ one_add_exp_sinh_ne_zero (hζ.trans (by linarith [Real.pi_pos])))
    (Real.log 2) ?_
  rw [Complex.sinh_zero, mul_zero, Complex.exp_zero, ← Complex.ofReal_exp,
    Real.exp_log two_pos]
  norm_num

/-- Normalized holomorphic logarithm branch of $1 + e^{\pi \sinh \zeta}$ on
$\mathscr{D}_{\pi/6}$ taking the value $\log 2$ at $\zeta = 0$. -/
noncomputable def logOneAddExpPiSinh : ℂ → ℂ :=
  Classical.choose exists_logOneAddExpPiSinh

/-- Specification of `Papers.arxiv_2303_08334.logOneAddExpPiSinh`: holomorphy, exponential
inverse, and normalization at $0$. -/
theorem logOneAddExpPiSinh_spec :
    DifferentiableOn ℂ logOneAddExpPiSinh {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
      (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 →
        Complex.exp (logOneAddExpPiSinh ζ) = 1 + Complex.exp (Real.pi * Complex.sinh ζ)) ∧
      logOneAddExpPiSinh 0 = (Real.log 2 : ℂ) :=
  Classical.choose_spec exists_logOneAddExpPiSinh

/-- Normalization of `Papers.arxiv_2303_08334.logOneAddExpPiSinh` at $0$. -/
@[simp, grind =]
theorem logOneAddExpPiSinh_zero : logOneAddExpPiSinh 0 = (Real.log 2 : ℂ) :=
  logOneAddExpPiSinh_spec.2.2

private lemma exists_logCoshPiSinh :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
        (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 →
          Complex.exp (L ζ) = Complex.cosh (Real.pi * Complex.sinh ζ)) ∧
        L 0 = 0 := by
  refine exists_stripLogBranch (g := fun ζ ↦ Complex.cosh (Real.pi * Complex.sinh ζ))
    (Differentiable.differentiableOn (by fun_prop)) (fun ζ hζ ↦ cosh_pi_sinh_ne_zero hζ) 0 ?_
  simp

/-- Normalized holomorphic logarithm branch of $\cosh(\pi \sinh \zeta)$ on
$\mathscr{D}_{\pi/6}$ taking the value $0$ at $\zeta = 0$. -/
noncomputable def logCoshPiSinh : ℂ → ℂ :=
  Classical.choose exists_logCoshPiSinh

/-- Specification of `Papers.arxiv_2303_08334.logCoshPiSinh`: holomorphy, exponential inverse,
and normalization at $0$. -/
theorem logCoshPiSinh_spec :
    DifferentiableOn ℂ logCoshPiSinh {ζ : ℂ | |ζ.im| < Real.pi / 6} ∧
      (∀ ζ : ℂ, |ζ.im| < Real.pi / 6 →
        Complex.exp (logCoshPiSinh ζ) = Complex.cosh (Real.pi * Complex.sinh ζ)) ∧
      logCoshPiSinh 0 = 0 :=
  Classical.choose_spec exists_logCoshPiSinh

/-- Normalization of `Papers.arxiv_2303_08334.logCoshPiSinh` at $0$. -/
@[simp, grind =]
theorem logCoshPiSinh_zero : logCoshPiSinh 0 = 0 :=
  logCoshPiSinh_spec.2.2

/-- Holomorphic continuation $F_2$ of $f_2 \circ \phi$ on $\mathscr{D}_{\pi/6}$, defined via
the normalized holomorphic logarithm branches of $1 + e^{-\pi \sinh \zeta}$,
$1 + e^{\pi \sinh \zeta}$, and $\cosh(\pi \sinh \zeta)$. -/
@[expose] noncomputable def exampleF2 (ζ : ℂ) : ℂ :=
  (↑((2 : ℝ) ^ (9 / 4 : ℝ)) : ℂ) *
    Complex.exp ((1 / 2 : ℂ) * logCoshPiSinh ζ - logOneAddExpNegPiSinh ζ -
      (5 / 4 : ℂ) * logOneAddExpPiSinh ζ)

/-- Defining formula for `Papers.arxiv_2303_08334.exampleF2`. -/
theorem exampleF2_def (ζ : ℂ) :
    exampleF2 ζ = (↑((2 : ℝ) ^ (9 / 4 : ℝ)) : ℂ) *
      Complex.exp ((1 / 2 : ℂ) * logCoshPiSinh ζ - logOneAddExpNegPiSinh ζ -
        (5 / 4 : ℂ) * logOneAddExpPiSinh ζ) := rfl

/-- Complex differentiability of `Papers.arxiv_2303_08334.exampleF2` on
$\mathscr{D}_{\pi/6}$. -/
theorem differentiableOn_exampleF2 :
    DifferentiableOn ℂ exampleF2 {ζ : ℂ | |ζ.im| < Real.pi / 6} := by
  have h1 := logOneAddExpNegPiSinh_spec.1
  have h2 := logOneAddExpPiSinh_spec.1
  have h3 := logCoshPiSinh_spec.1
  have hexp : DifferentiableOn ℂ
      (fun ζ ↦ Complex.exp ((1 / 2 : ℂ) * logCoshPiSinh ζ - logOneAddExpNegPiSinh ζ -
        (5 / 4 : ℂ) * logOneAddExpPiSinh ζ)) {ζ : ℂ | |ζ.im| < Real.pi / 6} :=
    (((h3.const_mul _).sub h1).sub (h2.const_mul _)).cexp
  change DifferentiableOn ℂ
      (fun ζ ↦ (↑((2 : ℝ) ^ (9 / 4 : ℝ)) : ℂ) *
        Complex.exp ((1 / 2 : ℂ) * logCoshPiSinh ζ - logOneAddExpNegPiSinh ζ -
          (5 / 4 : ℂ) * logOneAddExpPiSinh ζ)) {ζ : ℂ | |ζ.im| < Real.pi / 6}
  exact hexp.const_mul (↑((2 : ℝ) ^ (9 / 4 : ℝ)) : ℂ)

private lemma logOneAddExpNegPiSinh_ofReal (x : ℝ) :
    logOneAddExpNegPiSinh (x : ℂ) = (Real.log (1 + Real.exp (-Real.pi * Real.sinh x)) : ℂ) := by
  refine eq_ofReal_log_of_exp_eq (h := fun t ↦ 1 + Real.exp (-Real.pi * Real.sinh t))
    logOneAddExpNegPiSinh_spec.1 (by fun_prop)
    (fun t ↦ by linarith [Real.exp_pos (-Real.pi * Real.sinh t)]) (fun t ↦ ?_) ?_ x
  · rw [logOneAddExpNegPiSinh_spec.2.1 (t : ℂ) (by simp [Real.pi_pos]), ← Complex.ofReal_sinh,
      show (-Real.pi : ℂ) * (Real.sinh t : ℂ) = ((-Real.pi * Real.sinh t : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_exp]
    push_cast; rfl
  · rw [logOneAddExpNegPiSinh_zero, Real.sinh_zero, mul_zero, Real.exp_zero]
    norm_num

private lemma logOneAddExpPiSinh_ofReal (x : ℝ) :
    logOneAddExpPiSinh (x : ℂ) = (Real.log (1 + Real.exp (Real.pi * Real.sinh x)) : ℂ) := by
  refine eq_ofReal_log_of_exp_eq (h := fun t ↦ 1 + Real.exp (Real.pi * Real.sinh t))
    logOneAddExpPiSinh_spec.1 (by fun_prop)
    (fun t ↦ by linarith [Real.exp_pos (Real.pi * Real.sinh t)]) (fun t ↦ ?_) ?_ x
  · rw [logOneAddExpPiSinh_spec.2.1 (t : ℂ) (by simp [Real.pi_pos]), ← Complex.ofReal_sinh,
      show (Real.pi : ℂ) * (Real.sinh t : ℂ) = ((Real.pi * Real.sinh t : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_exp]
    push_cast; rfl
  · rw [logOneAddExpPiSinh_zero, Real.sinh_zero, mul_zero, Real.exp_zero]
    norm_num

private lemma logCoshPiSinh_ofReal (x : ℝ) :
    logCoshPiSinh (x : ℂ) = (Real.log (Real.cosh (Real.pi * Real.sinh x)) : ℂ) := by
  refine eq_ofReal_log_of_exp_eq (h := fun t ↦ Real.cosh (Real.pi * Real.sinh t))
    logCoshPiSinh_spec.1 (by fun_prop) (fun t ↦ Real.cosh_pos _) (fun t ↦ ?_) ?_ x
  · rw [logCoshPiSinh_spec.2.1 (t : ℂ) (by simp [Real.pi_pos]), ← Complex.ofReal_sinh,
      show (Real.pi : ℂ) * (Real.sinh t : ℂ) = ((Real.pi * Real.sinh t : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_cosh]
  · simp

private lemma one_add_tanh_eq (z : ℂ) (hc : Complex.cosh z ≠ 0)
    (h1 : 1 + Complex.exp (-(2 * z)) ≠ 0) :
    1 + Complex.tanh z = 2 / (1 + Complex.exp (-(2 * z))) := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  have hsum : Complex.cosh z + Complex.sinh z = Complex.exp z := by
    rw [Complex.cosh, Complex.sinh]; ring
  have hmul : Complex.exp z * (1 + Complex.exp (-(2 * z))) = 2 * Complex.cosh z := by
    have h2 : Complex.exp z * Complex.exp (-(2 * z)) = Complex.exp (-z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [mul_add, mul_one, h2, Complex.cosh]; ring
  field_simp [hc, h1]
  linear_combination (1 + Complex.exp (-(2 * z))) * hsum + hmul

private lemma one_sub_tanh_eq (z : ℂ) (hc : Complex.cosh z ≠ 0)
    (h2 : 1 + Complex.exp (2 * z) ≠ 0) :
    1 - Complex.tanh z = 2 / (1 + Complex.exp (2 * z)) := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  have hdiff : Complex.cosh z - Complex.sinh z = Complex.exp (-z) := by
    rw [Complex.cosh, Complex.sinh]; ring
  have hmul : Complex.exp (-z) * (1 + Complex.exp (2 * z)) = 2 * Complex.cosh z := by
    have h2' : Complex.exp (-z) * Complex.exp (2 * z) = Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [mul_add, mul_one, h2', Complex.cosh]; ring
  field_simp [hc, h2]
  linear_combination (1 + Complex.exp (2 * z)) * hdiff + hmul

private lemma one_add_tanh_sq_eq (z : ℂ) (hc : Complex.cosh z ≠ 0)
    (h1 : 1 + Complex.exp (-(2 * z)) ≠ 0) (h2 : 1 + Complex.exp (2 * z) ≠ 0) :
    1 + Complex.tanh z ^ 2 =
      4 * Complex.cosh (2 * z) / ((1 + Complex.exp (-(2 * z))) * (1 + Complex.exp (2 * z))) := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  have hdouble : Complex.cosh (2 * z) = Complex.cosh z ^ 2 + Complex.sinh z ^ 2 := by
    rw [two_mul, Complex.cosh_add]; ring
  have hprod := sq_id_one_add_exp_cosh (2 * z)
  rw [show 2 * z / 2 = z by ring] at hprod
  field_simp [hc, h1, h2]
  rw [mul_assoc, hprod, hdouble]; ring

private lemma real_one_add_tanh_eq (u : ℝ) :
    1 + Real.tanh u = 2 / (1 + Real.exp (-(2 * u))) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsum : Real.cosh u + Real.sinh u = Real.exp u := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hmul : Real.exp u * (1 + Real.exp (-(2 * u))) = 2 * Real.cosh u := by
    have h2 : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_add, mul_one, h2, Real.cosh_eq]; ring
  have hpos : 0 < 1 + Real.exp (-(2 * u)) := by linarith [Real.exp_pos (-(2 * u))]
  field_simp [(Real.cosh_pos u).ne', hpos.ne']
  linear_combination (1 + Real.exp (-(2 * u))) * hsum + hmul

private lemma real_one_sub_tanh_eq (u : ℝ) :
    1 - Real.tanh u = 2 / (1 + Real.exp (2 * u)) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hdiff : Real.cosh u - Real.sinh u = Real.exp (-u) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hmul : Real.exp (-u) * (1 + Real.exp (2 * u)) = 2 * Real.cosh u := by
    have h2 : Real.exp (-u) * Real.exp (2 * u) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_add, mul_one, h2, Real.cosh_eq]; ring
  have hpos : 0 < 1 + Real.exp (2 * u) := by linarith [Real.exp_pos (2 * u)]
  field_simp [(Real.cosh_pos u).ne', hpos.ne']
  linear_combination (1 + Real.exp (2 * u)) * hdiff + hmul

private lemma real_one_add_tanh_sq_eq (u : ℝ) :
    1 + Real.tanh u ^ 2 =
      4 * Real.cosh (2 * u) / ((1 + Real.exp (-(2 * u))) * (1 + Real.exp (2 * u))) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hdouble : Real.cosh (2 * u) = Real.cosh u ^ 2 + Real.sinh u ^ 2 := by
    rw [two_mul, Real.cosh_add]; ring
  have hprod : (1 + Real.exp (-(2 * u))) * (1 + Real.exp (2 * u)) = 4 * Real.cosh u ^ 2 := by
    have := sq_id_one_add_exp_cosh ((2 * u : ℝ) : ℂ)
    rw [← Complex.ofReal_inj]
    simpa [Complex.ofReal_cosh, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      show ((2 * u : ℝ) : ℂ) / 2 = (u : ℂ) by push_cast; ring] using this
  have hp1 : 0 < 1 + Real.exp (-(2 * u)) := by linarith [Real.exp_pos (-(2 * u))]
  have hp2 : 0 < 1 + Real.exp (2 * u) := by linarith [Real.exp_pos (2 * u)]
  field_simp [(Real.cosh_pos u).ne', hp1.ne', hp2.ne']
  rw [mul_assoc, hprod, hdouble]; ring

/-- On the real line, `Papers.arxiv_2303_08334.exampleF2` agrees with $f_2 \circ \phi$. -/
@[simp, grind =]
theorem exampleF2_ofReal (x : ℝ) :
    exampleF2 (x : ℂ) = (exampleF2Real (deTransformReal x) : ℂ) := by
  rw [exampleF2_def, logOneAddExpNegPiSinh_ofReal, logOneAddExpPiSinh_ofReal,
    logCoshPiSinh_ofReal, exampleF2Real_def, deTransformReal_def]
  set u : ℝ := Real.pi / 2 * Real.sinh x
  set a : ℝ := Real.cosh (2 * u)
  set b : ℝ := 1 + Real.exp (-(2 * u))
  set c : ℝ := 1 + Real.exp (2 * u)
  have ha : 0 < a := Real.cosh_pos _
  have hb : 0 < b := by linarith [Real.exp_pos (-(2 * u))]
  have hc : 0 < c := by linarith [Real.exp_pos (2 * u)]
  have h2u : 2 * u = Real.pi * Real.sinh x := by dsimp [u]; ring
  have hneg2u : -(2 * u) = -Real.pi * Real.sinh x := by dsimp [u]; ring
  have hexp_lhs : Real.exp (1 / 2 * Real.log a - Real.log b - 5 / 4 * Real.log c) =
      a ^ (1 / 2 : ℝ) / (b * c ^ (5 / 4 : ℝ)) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hb,
      show 1 / 2 * Real.log a = Real.log a * (1 / 2) by ring, ← Real.rpow_def_of_pos ha,
      show 5 / 4 * Real.log c = Real.log c * (5 / 4) by ring, ← Real.rpow_def_of_pos hc,
      div_div]
  have h1t : 1 + Real.tanh u = 2 / b := real_one_add_tanh_eq u
  have h2t : 1 - Real.tanh u = 2 / c := real_one_sub_tanh_eq u
  have h3t : 1 + Real.tanh u ^ 2 = 4 * a / (b * c) := real_one_add_tanh_sq_eq u
  have hrhs : (1 + Real.tanh u ^ 2) ^ (1 / 2 : ℝ) * (1 + Real.tanh u) ^ (1 / 2 : ℝ) *
      (1 - Real.tanh u) ^ (3 / 4 : ℝ) =
      (2 : ℝ) ^ (9 / 4 : ℝ) * (a ^ (1 / 2 : ℝ) / (b * c ^ (5 / 4 : ℝ))) := by
    rw [h1t, h2t, h3t, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) ha.le, Real.mul_rpow hb.le hc.le,
      Real.div_rpow (by norm_num) hb.le, Real.div_rpow (by norm_num) hc.le,
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) =
        (2 : ℝ) ^ (9 / 4 : ℝ) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + 1 / 2 + 3 / 4 : ℝ) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ (9 / 4 : ℝ) := by norm_num
    have hbpow : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
      rw [← Real.rpow_add hb, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hcpow : c ^ (1 / 2 : ℝ) * c ^ (3 / 4 : ℝ) = c ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hc]; norm_num
    have hbp : 0 < b ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
    have hcp1 : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
    have hcp3 : 0 < c ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hc _
    calc (2 * a ^ (1 / 2 : ℝ) / (b ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ))) *
          ((2 : ℝ) ^ (1 / 2 : ℝ) / b ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ) / c ^ (3 / 4 : ℝ))
        = (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) * a ^ (1 / 2 : ℝ) /
            ((b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) * (c ^ (1 / 2 : ℝ) * c ^ (3 / 4 : ℝ))) := by
          field_simp [hbp.ne', hcp1.ne', hcp3.ne']
      _ = (2 : ℝ) ^ (9 / 4 : ℝ) * (a ^ (1 / 2 : ℝ) / (b * c ^ (5 / 4 : ℝ))) := by
          rw [h2pow, hbpow, hcpow]; ring
  rw [show (1 / 2 : ℂ) * ↑(Real.log (Real.cosh (Real.pi * Real.sinh x))) -
      ↑(Real.log (1 + Real.exp (-Real.pi * Real.sinh x))) -
      (5 / 4 : ℂ) * ↑(Real.log (1 + Real.exp (Real.pi * Real.sinh x))) =
      ((1 / 2 * Real.log a - Real.log b - 5 / 4 * Real.log c : ℝ) : ℂ) by
        dsimp [a, b, c]; rw [hneg2u, h2u]; push_cast; ring,
    ← Complex.ofReal_exp, hexp_lhs, ← Complex.ofReal_mul, hrhs]

/-- Algebraic fourth-power identity
$F_2(\zeta)^4 = (1 + \phi(\zeta)^2)^2 (1 + \phi(\zeta))^2 (1 - \phi(\zeta))^3$ on
$\mathscr{D}_{\pi/6}$. -/
theorem exampleF2_pow_four_eq (ζ : ℂ) (hζ : |ζ.im| < Real.pi / 6) :
    exampleF2 ζ ^ 4 =
      (1 + deTransform ζ ^ 2) ^ 2 * (1 + deTransform ζ) ^ 2 * (1 - deTransform ζ) ^ 3 := by
  have hζpi : |ζ.im| < Real.pi / 2 := hζ.trans (by linarith [Real.pi_pos])
  set z : ℂ := (Real.pi / 2 : ℂ) * Complex.sinh ζ
  have hz2 : 2 * z = (Real.pi : ℂ) * Complex.sinh ζ := by dsimp [z]; ring
  have hneg2 : -(2 * z) = (-Real.pi : ℂ) * Complex.sinh ζ := by dsimp [z]; ring
  have hc_ne : Complex.cosh z ≠ 0 := cosh_pi_div_two_sinh_ne_zero hζpi
  have hg1_ne : 1 + Complex.exp (-Real.pi * Complex.sinh ζ) ≠ 0 := one_add_exp_neg_sinh_ne_zero hζpi
  have hg2_ne : 1 + Complex.exp (Real.pi * Complex.sinh ζ) ≠ 0 := one_add_exp_sinh_ne_zero hζpi
  have h1t : 1 + deTransform ζ = 2 / (1 + Complex.exp (-Real.pi * Complex.sinh ζ)) := by
    rw [deTransform_def, ← hneg2]
    exact one_add_tanh_eq z hc_ne (by simpa [hneg2] using hg1_ne)
  have h2t : 1 - deTransform ζ = 2 / (1 + Complex.exp (Real.pi * Complex.sinh ζ)) := by
    rw [deTransform_def, ← hz2]
    exact one_sub_tanh_eq z hc_ne (by simpa [hz2] using hg2_ne)
  have h3t : 1 + deTransform ζ ^ 2 =
      4 * Complex.cosh (Real.pi * Complex.sinh ζ) /
        ((1 + Complex.exp (-Real.pi * Complex.sinh ζ)) *
          (1 + Complex.exp (Real.pi * Complex.sinh ζ))) := by
    rw [deTransform_def, ← hz2, ← hneg2]
    exact one_add_tanh_sq_eq z hc_ne (by simpa [hneg2] using hg1_ne) (by simpa [hz2] using hg2_ne)
  have h2_9 : (↑((2 : ℝ) ^ (9 / 4 : ℝ)) : ℂ) ^ 4 = 512 := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    norm_num
  have hL1 := logOneAddExpNegPiSinh_spec.2.1 ζ hζ
  have hL2 := logOneAddExpPiSinh_spec.2.1 ζ hζ
  have hL3 := logCoshPiSinh_spec.2.1 ζ hζ
  rw [exampleF2_def, mul_pow, h2_9, ← Complex.exp_nat_mul]
  have hexp4 : Complex.exp ((4 : ℕ) * ((1 / 2 : ℂ) * logCoshPiSinh ζ -
      logOneAddExpNegPiSinh ζ - (5 / 4 : ℂ) * logOneAddExpPiSinh ζ)) =
      Complex.cosh (Real.pi * Complex.sinh ζ) ^ 2 /
        ((1 + Complex.exp (-Real.pi * Complex.sinh ζ)) ^ 4 *
          (1 + Complex.exp (Real.pi * Complex.sinh ζ)) ^ 5) := by
    rw [show (4 : ℕ) * ((1 / 2 : ℂ) * logCoshPiSinh ζ - logOneAddExpNegPiSinh ζ -
        (5 / 4 : ℂ) * logOneAddExpPiSinh ζ) =
        ((2 : ℕ) : ℂ) * logCoshPiSinh ζ - ((4 : ℕ) : ℂ) * logOneAddExpNegPiSinh ζ -
          ((5 : ℕ) : ℂ) * logOneAddExpPiSinh ζ by push_cast; ring,
      Complex.exp_sub, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_nat_mul, hL1, hL2, hL3, div_div]
  rw [hexp4, h1t, h2t, h3t]
  field_simp [hg1_ne, hg2_ne]
  ring

private lemma sq_norm_one_add_cosh_add_mul_I (u v : ℝ) :
    ‖1 + Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      2 * Real.cosh u * Real.cos v + Real.cosh u ^ 2 + Real.cos v ^ 2 := by
  rw [Complex.sq_norm, show 1 + Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((1 + Real.cosh u * Real.cos v : ℝ) : ℂ) +
        ((Real.sinh u * Real.sin v : ℝ) : ℂ) * Complex.I by
      rw [cosh_ofReal_add_ofReal_mul_I]; push_cast; ring,
    Complex.normSq_apply, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  simp only [← sq, mul_pow]
  have hsu : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  have hsv : Real.sin v ^ 2 = 1 - Real.cos v ^ 2 := by linarith [Real.cos_sq_add_sin_sq v]
  rw [hsu, hsv]; ring

private lemma sq_norm_cosh_le_two_sq_norm_one_add_cosh {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 6) :
    ‖Complex.cosh (Real.pi * Complex.sinh ζ)‖ ^ 2 ≤
      2 * ‖1 + Complex.cosh (Real.pi * Complex.sinh ζ)‖ ^ 2 := by
  set x : ℝ := ζ.re
  set y : ℝ := ζ.im
  set u : ℝ := Real.pi * Real.sinh x * Real.cos y
  set v : ℝ := Real.pi * Real.cosh x * Real.sin y
  have harg : (Real.pi : ℂ) * Complex.sinh ζ = (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [← Complex.re_add_im ζ, sinh_ofReal_add_ofReal_mul_I]
    dsimp [u, v, x, y]; push_cast; ring
  rw [harg, sq_norm_cosh_add_mul_I, sq_norm_one_add_cosh_add_mul_I]
  have hdiff : 2 * (2 * Real.cosh u * Real.cos v + Real.cosh u ^ 2 + Real.cos v ^ 2) -
      (Real.sinh u ^ 2 + Real.cos v ^ 2) =
      Real.cosh u ^ 2 + Real.cos v ^ 2 + 4 * Real.cosh u * Real.cos v + 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq u
  suffices hnn : 0 ≤ Real.cosh u ^ 2 + Real.cos v ^ 2 + 4 * Real.cosh u * Real.cos v + 1 by
    linarith
  have h1_cosh : 1 ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, sq_nonneg (Real.sinh u), Real.cosh_pos u]
  rcases le_or_gt (-1 / 2 : ℝ) (Real.cos v) with hcos_ge | hcos_lt
  · nlinarith [sq_nonneg (Real.cosh u - 1), sq_nonneg (Real.cos v)]
  · have hv_gt : 2 * Real.pi / 3 < |v| := by
      by_contra hle
      push Not at hle
      have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring
      have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v)
        (by linarith [Real.pi_pos]) hle
      rw [Real.cos_abs, hcos_2pi3] at hcos_ge
      linarith
    have hcosh_x_gt : 4 / 3 < Real.cosh x := by
      have hv_ub : |v| ≤ Real.pi * Real.cosh x * (1 / 2) := by
        dsimp [v]
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos x)]
        exact mul_le_mul_of_nonneg_left (abs_sin_lt_half hζ).le
          (mul_nonneg Real.pi_pos.le (Real.cosh_pos x).le)
      nlinarith [Real.pi_pos]
    have hsinh_sq : 7 / 9 < Real.sinh x ^ 2 := by
      have h1 : (4 / 3 : ℝ) ^ 2 < Real.cosh x ^ 2 :=
        pow_lt_pow_left₀ hcosh_x_gt (by positivity) two_ne_zero
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hcos_sq : 3 / 4 < Real.cos y ^ 2 := by
      have hsin_sq : Real.sin y ^ 2 < (1 / 2) ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ (abs_sin_lt_half hζ) (abs_nonneg _) two_ne_zero
      linarith [Real.cos_sq_add_sin_sq y]
    have hu_gt : 9 / 4 < |u| := by
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hu2 : (9 / 4 : ℝ) ^ 2 < |u| ^ 2 := by
        rw [sq_abs]
        have hu_eq : u ^ 2 = Real.pi ^ 2 * Real.sinh x ^ 2 * Real.cos y ^ 2 := by
          dsimp [u]; ring
        rw [hu_eq]
        have hmul1 : (9 : ℝ) * (7 / 9) < Real.pi ^ 2 * Real.sinh x ^ 2 :=
          mul_lt_mul' hpi2.le hsinh_sq (by positivity) (by positivity)
        have hmul2 : 9 * (7 / 9) * (3 / 4) < Real.pi ^ 2 * Real.sinh x ^ 2 * Real.cos y ^ 2 :=
          mul_lt_mul' hmul1.le hcos_sq (by positivity) (by positivity)
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg u) hu2
    have hexp_u_gt : 8 < Real.exp |u| := by
      have hexp_quarter : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have hexp_9_4 : 8 < Real.exp (9 / 4) := by
        rw [show (9 / 4 : ℝ) = 1 + 1 + 1 / 4 by norm_num, Real.exp_add, Real.exp_add]
        have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        nlinarith [Real.exp_pos (1 : ℝ)]
      exact hexp_9_4.trans (Real.exp_lt_exp.mpr hu_gt)
    have hcosh_u_gt : 4 < Real.cosh u := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_pos (-|u|)]
    nlinarith [Real.neg_one_le_cos v, sq_nonneg (Real.cos v)]

/-- Membership of `Papers.arxiv_2303_08334.exampleF2` in
$\mathbf{L}^{\mathrm{DE}}_{4,4,1/2,3/4}(\mathscr{D}_{\pi/6})$. -/
theorem hasDEStripDecay_exampleF2 :
    Approximation.HasDEStripDecay exampleF2 4 4 (1 / 2) (3 / 4) (Real.pi / 6) := by
  refine Approximation.hasDEStripDecay_iff.mpr ⟨differentiableOn_exampleF2, fun ζ hζ ↦ ?_, ?_⟩
  · have hζpi : |ζ.im| < Real.pi / 2 := hζ.trans (by linarith [Real.pi_pos])
    set g₁ : ℂ := 1 + Complex.exp (-Real.pi * Complex.sinh ζ)
    set g₂ : ℂ := 1 + Complex.exp (Real.pi * Complex.sinh ζ)
    set g₃ : ℂ := Complex.cosh (Real.pi * Complex.sinh ζ)
    have hg1_ne : g₁ ≠ 0 := one_add_exp_neg_sinh_ne_zero hζpi
    have hg2_ne : g₂ ≠ 0 := one_add_exp_sinh_ne_zero hζpi
    have hg1_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg1_ne
    have hg2_pos : 0 < ‖g₂‖ := norm_pos_iff.mpr hg2_ne
    have hprod : g₁ * g₂ = 2 * (1 + g₃) := by
      dsimp [g₁, g₂, g₃]
      rw [Complex.cosh, show (-Real.pi : ℂ) * Complex.sinh ζ = -(Real.pi * Complex.sinh ζ) by
          ring]
      have hinv : Complex.exp (-(Real.pi * Complex.sinh ζ)) *
          Complex.exp (Real.pi * Complex.sinh ζ) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination hinv
    have h1g3_ne : 1 + g₃ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod
      exact mul_ne_zero hg1_ne hg2_ne hprod
    have h1g3_pos : 0 < ‖1 + g₃‖ := norm_pos_iff.mpr h1g3_ne
    have hnorm_prod : ‖g₁‖ ^ (1 / 2 : ℝ) * ‖g₂‖ ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * ‖1 + g₃‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← Real.mul_rpow two_pos.le
        (norm_nonneg _), ← norm_mul, hprod, norm_mul, Complex.norm_ofNat]
    have hL1 := logOneAddExpNegPiSinh_spec.2.1 ζ hζ
    have hL2 := logOneAddExpPiSinh_spec.2.1 ζ hζ
    have hL3 := logCoshPiSinh_spec.2.1 ζ hζ
    have hexp_re1 : Real.exp (logOneAddExpNegPiSinh ζ).re = ‖g₁‖ := by
      rw [← Complex.norm_exp, hL1]
    have hexp_re2 : Real.exp (logOneAddExpPiSinh ζ).re = ‖g₂‖ := by
      rw [← Complex.norm_exp, hL2]
    have hexp_re3 : Real.exp (logCoshPiSinh ζ).re = ‖g₃‖ := by
      rw [← Complex.norm_exp, hL3]
    have hnorm_F2 : ‖exampleF2 ζ‖ =
        (2 : ℝ) ^ (9 / 4 : ℝ) * ‖g₃‖ ^ (1 / 2 : ℝ) / (‖g₁‖ * ‖g₂‖ ^ (5 / 4 : ℝ)) := by
      rw [exampleF2_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg two_pos.le _), Complex.norm_exp]
      have hre : ((1 / 2 : ℂ) * logCoshPiSinh ζ - logOneAddExpNegPiSinh ζ -
          (5 / 4 : ℂ) * logOneAddExpPiSinh ζ).re =
          (1 / 2 : ℝ) * (logCoshPiSinh ζ).re - (logOneAddExpNegPiSinh ζ).re -
            (5 / 4 : ℝ) * (logOneAddExpPiSinh ζ).re := by
        simp [Complex.sub_re, Complex.mul_re]
      have hpow_re : ∀ (w : ℂ) (r : ℝ), Real.exp (r * w.re) = Real.exp w.re ^ r := fun w r ↦ by
        rw [Real.rpow_def_of_pos (Real.exp_pos _) r, Real.log_exp, mul_comm]
      rw [hre, Real.exp_sub, Real.exp_sub, hpow_re, hpow_re, hexp_re1, hexp_re2, hexp_re3]
      ring
    have hden_split : ‖g₁‖ * ‖g₂‖ ^ (5 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * ‖1 + g₃‖ ^ (1 / 2 : ℝ) *
          (‖g₁‖ ^ (1 / 2 : ℝ) * ‖g₂‖ ^ (3 / 4 : ℝ)) := by
      calc ‖g₁‖ * ‖g₂‖ ^ (5 / 4 : ℝ)
          = (‖g₁‖ ^ (1 / 2 : ℝ) * ‖g₁‖ ^ (1 / 2 : ℝ)) *
              (‖g₂‖ ^ (1 / 2 : ℝ) * ‖g₂‖ ^ (3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hg1_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
              ← Real.rpow_add hg2_pos, show (1 / 2 : ℝ) + 3 / 4 = 5 / 4 by norm_num]
        _ = (‖g₁‖ ^ (1 / 2 : ℝ) * ‖g₂‖ ^ (1 / 2 : ℝ)) *
              (‖g₁‖ ^ (1 / 2 : ℝ) * ‖g₂‖ ^ (3 / 4 : ℝ)) := by ring
        _ = _ := by rw [hnorm_prod]
    have hdiv2 : (2 : ℝ) ^ (9 / 4 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (7 / 4 : ℝ) := by
      symm
      rw [eq_div_iff (Real.rpow_pos_of_pos two_pos _).ne', ← Real.rpow_add two_pos]
      norm_num
    have hnorm_F2' : ‖exampleF2 ζ‖ =
        ((2 : ℝ) ^ (7 / 4 : ℝ) * (‖g₃‖ / ‖1 + g₃‖) ^ (1 / 2 : ℝ)) /
          (‖g₁‖ ^ (1 / 2 : ℝ) * ‖g₂‖ ^ (3 / 4 : ℝ)) := by
      rw [hnorm_F2, hden_split, Real.div_rpow (norm_nonneg _) (norm_nonneg _), ← hdiv2]
      have hp2 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
      have hp3 : 0 < ‖1 + g₃‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h1g3_pos _
      have hp1 : 0 < ‖g₁‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hg1_pos _
      have hp4 : 0 < ‖g₂‖ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hg2_pos _
      field_simp [hp2.ne', hp3.ne', hp1.ne', hp4.ne']
    have h2sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have hratio_sq : (‖g₃‖ / ‖1 + g₃‖) ^ 2 ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos h1g3_pos 2), h2sq]
      exact sq_norm_cosh_le_two_sq_norm_one_add_cosh hζ
    have hratio_le : ‖g₃‖ / ‖1 + g₃‖ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      le_of_sq_le_sq hratio_sq (Real.rpow_nonneg two_pos.le _)
    have hnum_le : (2 : ℝ) ^ (7 / 4 : ℝ) * (‖g₃‖ / ‖1 + g₃‖) ^ (1 / 2 : ℝ) ≤ 4 := by
      have hrpow := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (norm_nonneg _)) hratio_le
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul two_pos.le] at hrpow
      calc (2 : ℝ) ^ (7 / 4 : ℝ) * (‖g₃‖ / ‖1 + g₃‖) ^ (1 / 2 : ℝ)
          ≤ (2 : ℝ) ^ (7 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 * (1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg two_pos.le _)
        _ = (2 : ℝ) ^ (7 / 4 + 1 / 2 * (1 / 2) : ℝ) := by rw [← Real.rpow_add two_pos]
        _ = 4 := by norm_num [show (7 / 4 + 1 / 2 * (1 / 2) : ℝ) = (2 : ℕ) by norm_num]
    rw [hnorm_F2']
    exact div_le_div_of_nonneg_right hnum_le (by positivity)
  · intro x
    rw [exampleF2_ofReal, Complex.norm_real, Real.norm_eq_abs, exampleF2Real_def]
    set t : ℝ := deTransformReal x
    have ht_lt : |t| < 1 := abs_deTransformReal_lt_one x
    have ht_sq : 1 + t ^ 2 ≤ 2 := by
      have : t ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ ht_lt (abs_nonneg t) two_ne_zero
      linarith
    have h1t_nn : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht_lt).1]
    have h2t_nn : 0 ≤ 1 - t := by linarith [(abs_lt.mp ht_lt).2]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg h1t_nn _)) (Real.rpow_nonneg h2t_nn _))]
    have h1_eq : 1 + t = 2 / (1 + Real.exp (-Real.pi * Real.sinh x)) := by
      dsimp [t]; rw [deTransformReal_def, real_one_add_tanh_eq,
        show -(2 * (Real.pi / 2 * Real.sinh x)) = -Real.pi * Real.sinh x by ring]
    have h2_eq : 1 - t = 2 / (1 + Real.exp (Real.pi * Real.sinh x)) := by
      dsimp [t]; rw [deTransformReal_def, real_one_sub_tanh_eq,
        show 2 * (Real.pi / 2 * Real.sinh x) = Real.pi * Real.sinh x by ring]
    have hp1 : 0 < 1 + Real.exp (-Real.pi * Real.sinh x) := by
      linarith [Real.exp_pos (-Real.pi * Real.sinh x)]
    have hp2 : 0 < 1 + Real.exp (Real.pi * Real.sinh x) := by
      linarith [Real.exp_pos (Real.pi * Real.sinh x)]
    have h3_le : (1 + t ^ 2) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ht_sq (by norm_num)
    have h2pow : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      calc (2 : ℝ) ^ (1 / 2 + 1 / 2 + 3 / 4 : ℝ)
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    rw [h1_eq, h2_eq, Real.div_rpow (by norm_num) hp1.le, Real.div_rpow (by norm_num) hp2.le,
      mul_assoc]
    have hr1 : 0 < (1 + Real.exp (-Real.pi * Real.sinh x)) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hp1 _
    have hr2 : 0 < (1 + Real.exp (Real.pi * Real.sinh x)) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos hp2 _
    calc (1 + t ^ 2) ^ (1 / 2 : ℝ) *
          (((2 : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.exp (-Real.pi * Real.sinh x)) ^ (1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (3 / 4 : ℝ) / (1 + Real.exp (Real.pi * Real.sinh x)) ^ (3 / 4 : ℝ)))
        ≤ (2 : ℝ) ^ (1 / 2 : ℝ) *
            (((2 : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.exp (-Real.pi * Real.sinh x)) ^ (1 / 2 : ℝ)) *
              ((2 : ℝ) ^ (3 / 4 : ℝ) / (1 + Real.exp (Real.pi * Real.sinh x)) ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) /
            ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ (1 / 2 : ℝ) *
              (1 + Real.exp (Real.pi * Real.sinh x)) ^ (3 / 4 : ℝ)) := by
          field_simp [hr1.ne', hr2.ne']
      _ ≤ 4 / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ (1 / 2 : ℝ) *
            (1 + Real.exp (Real.pi * Real.sinh x)) ^ (3 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right h2pow (by positivity)

/-- Normalization `exampleF2 0 = 1`, witnessing that `exampleF2` is non-zero. -/
@[simp, grind =]
theorem exampleF2_zero : exampleF2 0 = 1 := by
  rw [exampleF2_def, logCoshPiSinh_zero, logOneAddExpNegPiSinh_zero, logOneAddExpPiSinh_zero]
  have harg : (1 / 2 : ℂ) * 0 - (Real.log 2 : ℂ) - (5 / 4 : ℂ) * (Real.log 2 : ℂ) =
      ((Real.log 2 * (-(9 / 4 : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos two_pos, ← Complex.ofReal_mul,
    ← Real.rpow_add two_pos]
  norm_num

end Papers.arxiv_2303_08334

end
