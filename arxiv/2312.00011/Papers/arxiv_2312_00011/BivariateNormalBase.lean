module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Probability.Distributions.Gaussian.OwensT
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Bivariate Normal Distribution, Auxiliary Parameters, and Density Integrals

This module defines the bivariate standard normal probability measure, CDF $\Phi_\varrho^2(x, y)$,
density $\varphi_\varrho^2(x, y)$, upper-tail probability $L(x, y, \varrho)$, the
correlation-slope bijection $r = \varrho / \sqrt{1 - \varrho^2}$, auxiliary correlation/slope
parameters, and auxiliary integrals $T_r(w)$, $\widetilde{T}_r(w)$, $\overline{T}_r(w)$, together
with conditioning, symmetry, reflection, and mixed partial derivative identities under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».sgn`, `Papers.«arxiv-2312.00011».quadrantBeta`,
  `Papers.«arxiv-2312.00011».signBeta`: right-continuous sign function and quadrant shift constants.
* `Papers.«arxiv-2312.00011».corrToSlope`, `Papers.«arxiv-2312.00011».slopeToCorr`,
  `Papers.«arxiv-2312.00011».dualCorr`: correlation-slope bijection and dual correlation.
* `Papers.«arxiv-2312.00011».auxCorrX`, `Papers.«arxiv-2312.00011».auxCorrY`,
  `Papers.«arxiv-2312.00011».auxSlopeX`, `Papers.«arxiv-2312.00011».auxSlopeY`,
  `Papers.«arxiv-2312.00011».owensTEReal`, `Papers.«arxiv-2312.00011».owensAuxT`,
  `Papers.«arxiv-2312.00011».owensAuxTUpper`, `Papers.«arxiv-2312.00011».owensAuxTLower`:
  auxiliary parameters, extended Owen's $T$, and auxiliary integrals.
* `Papers.«arxiv-2312.00011».bivariateNormalLaw`, `Papers.«arxiv-2312.00011».bivariateNormalCDF`,
  `Papers.«arxiv-2312.00011».bivariateNormalPDF`,
  `Papers.«arxiv-2312.00011».bivariateNormalUpperTail`: bivariate normal law, CDF, PDF, and upper
  tail.
* `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_integral_cdf`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_comm`,
  `Papers.«arxiv-2312.00011».deriv_deriv_bivariateNormalCDF`: conditioning, symmetry, and mixed
  partial derivative.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`), Section 1 (Introduction,
  equations `(1)`–`(6)`) and Section 2 (Background results, equations `(12)`–`(17)`).
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped Topology NNReal Real

namespace Papers.arxiv_2312_00011

/-! ### Right-continuous sign function and quadrant shift constants -/

/-- Right-continuous sign function taking $+1$ on $[0, \infty)$ and $-1$ on $(-\infty, 0)$. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sgn_def (x : ℝ) : sgn x = if 0 ≤ x then 1 else -1 := by rfl
@[simp, grind =] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
theorem sgn_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sgn x = 1 := by simp [sgn, hx]
theorem sgn_of_pos {x : ℝ} (hx : 0 < x) : sgn x = 1 := sgn_of_nonneg hx.le
theorem sgn_of_neg {x : ℝ} (hx : x < 0) : sgn x = -1 := by simp [sgn, not_le.2 hx]
@[simp, grind =] theorem sgn_sq (x : ℝ) : sgn x ^ 2 = 1 := by rw [sgn_def]; split_ifs <;> norm_num
@[simp, grind =] theorem sgn_mul_self (x : ℝ) : sgn x * sgn x = 1 := by simpa [sq] using sgn_sq x
@[simp, grind =] theorem sgn_mul_self_val (x : ℝ) : sgn x * x = |x| := by
  rcases le_or_gt 0 x with hx | hx <;>
    simp [sgn_of_nonneg, sgn_of_neg, abs_of_nonneg, abs_of_neg, hx]
@[simp, grind =] theorem self_mul_sgn (x : ℝ) : x * sgn x = |x| := by
  rw [mul_comm, sgn_mul_self_val]
@[simp, grind =] theorem sgn_mul_abs (x : ℝ) : sgn x * |x| = x := by
  rw [← sgn_mul_self_val, ← mul_assoc, sgn_mul_self, one_mul]
@[simp, grind =] theorem abs_mul_sgn (x : ℝ) : |x| * sgn x = x := by rw [mul_comm, sgn_mul_abs]
theorem sgn_ne_zero (x : ℝ) : sgn x ≠ 0 := by rw [sgn_def]; split_ifs <;> norm_num
@[simp, grind =] theorem abs_sgn (x : ℝ) : |sgn x| = 1 := by rw [sgn_def]; split_ifs <;> norm_num
@[simp, grind =] theorem inv_sgn (x : ℝ) : (sgn x)⁻¹ = sgn x := by
  rw [sgn_def]; split_ifs <;> norm_num

theorem sgn_neg_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sgn (-x) = -sgn x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [sgn_of_neg hlt, sgn_of_pos (neg_pos.2 hlt)]; norm_num
  · rw [sgn_of_pos hgt, sgn_of_neg (neg_neg_of_pos hgt)]

theorem owensT_sgn_mul (h x a : ℝ) : Real.owensT h (sgn x * a) = sgn x * Real.owensT h a := by
  rcases le_or_gt 0 x with hx | hx <;> simp [sgn_of_nonneg, sgn_of_neg, hx]

/-- Quadrant shift constant $\beta(x, y)$, equal to $0$ when $x y > 0$ or ($x y = 0$ and
$x + y \ge 0$), and $1 / 2$ otherwise. -/
def quadrantBeta (x y : ℝ) : ℝ := if 0 < x * y ∨ (x * y = 0 ∧ 0 ≤ x + y) then 0 else 1 / 2

theorem quadrantBeta_def (x y : ℝ) :
    quadrantBeta x y = if 0 < x * y ∨ (x * y = 0 ∧ 0 ≤ x + y) then 0 else 1 / 2 := by rfl
@[grind =] theorem quadrantBeta_zero_zero : quadrantBeta 0 0 = 0 := by simp [quadrantBeta]
theorem quadrantBeta_comm (x y : ℝ) : quadrantBeta x y = quadrantBeta y x := by
  simp only [quadrantBeta_def, mul_comm x y, add_comm x y]

/-- Sign shift constant $\beta(r)$, equal to $0$ for $r \ge 0$ and $1 / 2$ for $r < 0$. -/
def signBeta (r : ℝ) : ℝ := if 0 ≤ r then 0 else 1 / 2

theorem signBeta_def (r : ℝ) : signBeta r = if 0 ≤ r then 0 else 1 / 2 := by rfl
@[simp, grind =] theorem signBeta_zero : signBeta 0 = 0 := by simp [signBeta]
theorem signBeta_of_nonneg {r : ℝ} (hr : 0 ≤ r) : signBeta r = 0 := by simp [signBeta, hr]
theorem signBeta_of_neg {r : ℝ} (hr : r < 0) : signBeta r = 1 / 2 := by simp [signBeta, not_le.2 hr]
@[simp, grind =] theorem quadrantBeta_zero_right (x : ℝ) : quadrantBeta x 0 = signBeta x := by
  simp [quadrantBeta, signBeta]
@[simp, grind =] theorem quadrantBeta_zero_left (y : ℝ) : quadrantBeta 0 y = signBeta y := by
  simp [quadrantBeta, signBeta]

theorem quadrantBeta_eq_signBeta_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    quadrantBeta x y = signBeta (y / x) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hiff : 0 < x * y ↔ 0 ≤ y / x := by
    rw [div_nonneg_iff]
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · exact ⟨fun h ↦ Or.inr ⟨(neg_of_mul_pos_right h hx'.le).le, hx'.le⟩,
        fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith)
          fun ⟨h1, _⟩ ↦ mul_pos_of_neg_of_neg hx' (lt_of_le_of_ne h1 hy)⟩
    · exact ⟨fun h ↦ Or.inl ⟨(pos_of_mul_pos_right h hx'.le).le, hx'.le⟩,
        fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ mul_pos hx' (lt_of_le_of_ne' h1 hy))
          fun ⟨_, h2⟩ ↦ by linarith⟩
  simp [quadrantBeta, signBeta, hxy, hiff]

theorem quadrantBeta_add_neg_right {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    quadrantBeta x y + quadrantBeta x (-y) = 1 / 2 := by
  rcases lt_or_gt_of_ne (mul_ne_zero hx hy) with hlt | hgt
  · rw [quadrantBeta_def, ite_eq_right (by rintro (h | ⟨h, _⟩) <;> linarith),
      quadrantBeta_def, ite_eq_left (Or.inl (by linarith))]; ring
  · rw [quadrantBeta_def, ite_eq_left (Or.inl hgt),
      quadrantBeta_def, ite_eq_right (by rintro (h | ⟨h, _⟩) <;> linarith)]; ring

/-! ### Correlation-slope bijection and dual correlation -/

/-- Slope parameter $r = \varrho / \sqrt{1 - \varrho^2}$ associated with $\varrho \in (-1, 1)$. -/
def corrToSlope (ρ : ℝ) : ℝ := ρ / √(1 - ρ ^ 2)
theorem corrToSlope_def (ρ : ℝ) : corrToSlope ρ = ρ / √(1 - ρ ^ 2) := by rfl

/-- Inverse map $\varrho = r / \sqrt{1 + r^2}$ sending $r \in \mathbb{R}$ into $(-1, 1)$. -/
def slopeToCorr (r : ℝ) : ℝ := r / √(1 + r ^ 2)
theorem slopeToCorr_def (r : ℝ) : slopeToCorr r = r / √(1 + r ^ 2) := by rfl

/-- Dual correlation $\overline{\varrho} = \mathrm{sgn}(\varrho)\sqrt{1 - \varrho^2}$. -/
def dualCorr (ρ : ℝ) : ℝ := sgn ρ * √(1 - ρ ^ 2)
theorem dualCorr_def (ρ : ℝ) : dualCorr ρ = sgn ρ * √(1 - ρ ^ 2) := by rfl

@[simp, grind =] theorem corrToSlope_zero : corrToSlope 0 = 0 := by simp [corrToSlope]
@[simp, grind =] theorem corrToSlope_neg (ρ : ℝ) : corrToSlope (-ρ) = -corrToSlope ρ := by
  simp [corrToSlope, neg_div]
@[simp, grind =] theorem slopeToCorr_zero : slopeToCorr 0 = 0 := by simp [slopeToCorr]
@[simp, grind =] theorem slopeToCorr_neg (r : ℝ) : slopeToCorr (-r) = -slopeToCorr r := by
  simp [slopeToCorr, neg_div]
@[simp, grind =] theorem dualCorr_zero : dualCorr 0 = 1 := by simp [dualCorr]

private theorem one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [sq_abs ρ, abs_nonneg ρ]
private theorem one_sub_sq_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) : 0 ≤ 1 - ρ ^ 2 := by
  nlinarith [sq_abs ρ, abs_nonneg ρ]

theorem one_add_corrToSlope_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    1 + corrToSlope ρ ^ 2 = 1 / (1 - ρ ^ 2) := by
  rw [corrToSlope_def, div_pow, Real.sq_sqrt (one_sub_sq_pos hρ).le]
  have := (one_sub_sq_pos hρ).ne'; field_simp; ring

theorem one_sub_slopeToCorr_sq (r : ℝ) : 1 - slopeToCorr r ^ 2 = 1 / (1 + r ^ 2) := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  rw [slopeToCorr_def, div_pow, Real.sq_sqrt hpos.le]; field_simp; ring

theorem corrToSlope_div_one_add_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    corrToSlope ρ / (1 + corrToSlope ρ ^ 2) = ρ * √(1 - ρ ^ 2) := by
  have hpos := one_sub_sq_pos hρ
  rw [one_add_corrToSlope_sq hρ, corrToSlope_def]; field_simp; rw [Real.sq_sqrt hpos.le]

theorem corrToSlope_sq_div_one_add_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    corrToSlope ρ ^ 2 / (1 + corrToSlope ρ ^ 2) = ρ ^ 2 := by
  have hpos := one_sub_sq_pos hρ
  rw [one_add_corrToSlope_sq hρ, corrToSlope_def, div_pow, Real.sq_sqrt hpos.le]; field_simp

theorem abs_slopeToCorr_lt_one (r : ℝ) : |slopeToCorr r| < 1 := by
  have h1 : 0 < 1 / (1 + r ^ 2) := by positivity
  rw [← one_sub_slopeToCorr_sq] at h1; rw [← sq_lt_one_iff_abs_lt_one]; linarith

theorem slopeToCorr_corrToSlope {ρ : ℝ} (hρ : |ρ| < 1) : slopeToCorr (corrToSlope ρ) = ρ := by
  have hsqrt : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos hρ)
  rw [slopeToCorr_def, one_add_corrToSlope_sq hρ, corrToSlope_def, one_div, Real.sqrt_inv]
  field_simp

@[simp, grind =] theorem corrToSlope_slopeToCorr (r : ℝ) : corrToSlope (slopeToCorr r) = r := by
  have hsqrt : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [corrToSlope_def, one_sub_slopeToCorr_sq, slopeToCorr_def, one_div, Real.sqrt_inv]; field_simp

theorem arctan_eq_arcsin_slopeToCorr (r : ℝ) : Real.arctan r = Real.arcsin (slopeToCorr r) := by
  rw [slopeToCorr_def, ← Real.sin_arctan,
    Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan r).le (Real.arctan_lt_pi_div_two r).le]

theorem arcsin_eq_arctan_corrToSlope {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.arcsin ρ = Real.arctan (corrToSlope ρ) := by
  rw [arctan_eq_arcsin_slopeToCorr, slopeToCorr_corrToSlope hρ]

@[simp, grind =] theorem corrToSlope_sqrt_two_div_two : corrToSlope (√2 / 2) = 1 := by
  have h1 : 1 - (√2 / 2 : ℝ) ^ 2 = (√2 / 2 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  rw [corrToSlope_def, h1, Real.sqrt_sq h2.le, div_self h2.ne']

theorem dualCorr_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) : dualCorr ρ ^ 2 = 1 - ρ ^ 2 := by
  rw [dualCorr_def, mul_pow, sgn_sq, one_mul, Real.sq_sqrt (one_sub_sq_nonneg hρ)]

theorem abs_dualCorr_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) : |dualCorr ρ| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, dualCorr_sq hρ.le]; linarith [sq_pos_of_ne_zero hρ0]

theorem corrToSlope_dualCorr {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    corrToSlope (dualCorr ρ) = 1 / corrToSlope ρ := by
  have hsq : 1 - dualCorr ρ ^ 2 = ρ ^ 2 := by rw [dualCorr_sq hρ.le]; ring
  have habs : |ρ| ≠ 0 := abs_ne_zero.2 hρ0
  have hsqrt : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (one_sub_sq_pos hρ)).ne'
  rw [corrToSlope_def, hsq, Real.sqrt_sq_eq_abs, dualCorr_def, corrToSlope_def]
  field_simp; exact sgn_mul_self_val ρ

/-! ### Auxiliary correlation, slope, and Owen integral definitions -/

/-- Auxiliary correlation parameter $\varrho_x$ reducing $\Phi_\varrho^2(x, y)$ to
$\Phi_{\varrho_x}^2(x, 0)$, patched to $0$ when $|\varrho| = 1$, $x \ne 0$, and
$x - y\,\mathrm{sgn}(\varrho) = 0$. -/
def auxCorrX (ρ x y : ℝ) : ℝ :=
  if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
  else (ρ * x - y) * sgn x / √(x ^ 2 - 2 * ρ * x * y + y ^ 2)

theorem auxCorrX_def (ρ x y : ℝ) :
    auxCorrX ρ x y = if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
      else (ρ * x - y) * sgn x / √(x ^ 2 - 2 * ρ * x * y + y ^ 2) := by rfl

/-- Auxiliary correlation parameter $\varrho_y$ reducing $\Phi_\varrho^2(x, y)$ to
$\Phi_{\varrho_y}^2(y, 0)$, patched to $0$ when $|\varrho| = 1$, $x \ne 0$, and
$x - y\,\mathrm{sgn}(\varrho) = 0$. -/
def auxCorrY (ρ x y : ℝ) : ℝ :=
  if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
  else (ρ * y - x) * sgn y / √(x ^ 2 - 2 * ρ * x * y + y ^ 2)

theorem auxCorrY_def (ρ x y : ℝ) :
    auxCorrY ρ x y = if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
      else (ρ * y - x) * sgn y / √(x ^ 2 - 2 * ρ * x * y + y ^ 2) := by rfl

/-- Auxiliary slope parameter $r_x$ for Owen's reduction of $\Phi_\varrho^2(x, y)$. -/
def auxSlopeX (ρ x y : ℝ) : ℝ :=
  if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0 else (y - ρ * x) / (x * √(1 - ρ ^ 2))

theorem auxSlopeX_def (ρ x y : ℝ) :
    auxSlopeX ρ x y = if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
      else (y - ρ * x) / (x * √(1 - ρ ^ 2)) := by rfl

/-- Auxiliary slope parameter $r_y$ for Owen's reduction of $\Phi_\varrho^2(x, y)$. -/
def auxSlopeY (ρ x y : ℝ) : ℝ :=
  if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0 else (x - ρ * y) / (y * √(1 - ρ ^ 2))

theorem auxSlopeY_def (ρ x y : ℝ) :
    auxSlopeY ρ x y = if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
      else (x - ρ * y) / (y * √(1 - ρ ^ 2)) := by rfl

theorem auxCorrX_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    auxCorrX ρ x y = (ρ * x - y) * sgn x / √(x ^ 2 - 2 * ρ * x * y + y ^ 2) := by
  simp [auxCorrX, hρ.ne]
theorem auxCorrY_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    auxCorrY ρ x y = (ρ * y - x) * sgn y / √(x ^ 2 - 2 * ρ * x * y + y ^ 2) := by
  simp [auxCorrY, hρ.ne]
theorem auxSlopeX_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    auxSlopeX ρ x y = (y - ρ * x) / (x * √(1 - ρ ^ 2)) := by simp [auxSlopeX, hρ.ne]
theorem auxSlopeY_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    auxSlopeY ρ x y = (x - ρ * y) / (y * √(1 - ρ ^ 2)) := by simp [auxSlopeY, hρ.ne]

private theorem diag_swap_iff (ρ x y : ℝ) :
    (|ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0) ↔ (|ρ| = 1 ∧ y ≠ 0 ∧ y - x * sgn ρ = 0) := by
  have hstep {u v : ℝ} : |ρ| = 1 ∧ u ≠ 0 ∧ u - v * sgn ρ = 0 →
      |ρ| = 1 ∧ v ≠ 0 ∧ v - u * sgn ρ = 0 := by
    rintro ⟨h1, hne, heq⟩
    have hv : v ≠ 0 := fun hv ↦ hne (by subst hv; simpa using heq)
    have hm := congrArg (· * sgn ρ) heq
    simp only [sub_mul, mul_assoc, sgn_mul_self, mul_one, zero_mul] at hm
    exact ⟨h1, hv, by linarith⟩
  exact ⟨hstep, hstep⟩

theorem auxCorrY_eq_auxCorrX_swap (ρ x y : ℝ) : auxCorrY ρ x y = auxCorrX ρ y x := by
  simp only [auxCorrY_def, auxCorrX_def, diag_swap_iff ρ x y]
  split_ifs
  · rfl
  · congr 2; ring

theorem auxSlopeY_eq_auxSlopeX_swap (ρ x y : ℝ) : auxSlopeY ρ x y = auxSlopeX ρ y x := by
  simp only [auxSlopeY_def, auxSlopeX_def, diag_swap_iff ρ x y]

theorem abs_auxCorrX_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) : |auxCorrX ρ x y| ≤ 1 := by
  rw [auxCorrX_def]; split_ifs
  · norm_num
  · set D := x ^ 2 - 2 * ρ * x * y + y ^ 2
    have hle : (ρ * x - y) ^ 2 ≤ D := by
      have : 0 ≤ (1 - ρ ^ 2) * x ^ 2 := mul_nonneg (one_sub_sq_nonneg hρ) (sq_nonneg x)
      dsimp [D]; linarith
    have hD : 0 ≤ D := le_trans (sq_nonneg _) hle
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · simp [← hD0]
    · rw [abs_div, abs_mul, abs_sgn, mul_one, abs_of_pos (Real.sqrt_pos.2 hDpos),
        div_le_one (Real.sqrt_pos.2 hDpos), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle

theorem abs_auxCorrY_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) : |auxCorrY ρ x y| ≤ 1 := by
  rw [auxCorrY_eq_auxCorrX_swap]; exact abs_auxCorrX_le_one hρ y x

theorem quad_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
  have hpos := one_sub_sq_pos hρ
  rcases hxy with hx | hy
  · have : 0 < (1 - ρ ^ 2) * x ^ 2 := mul_pos hpos (sq_pos_of_ne_zero hx)
    nlinarith [sq_nonneg (y - ρ * x)]
  · have : 0 < (1 - ρ ^ 2) * y ^ 2 := mul_pos hpos (sq_pos_of_ne_zero hy)
    nlinarith [sq_nonneg (x - ρ * y)]

theorem abs_auxCorrX_lt_one {ρ x : ℝ} (hρ : |ρ| < 1) (hx : x ≠ 0) (y : ℝ) :
    |auxCorrX ρ x y| < 1 := by
  have hD := quad_pos_of_abs_lt_one hρ (y := y) (Or.inl hx)
  rw [auxCorrX_of_abs_lt_one hρ, ← sq_lt_one_iff_abs_lt_one, div_pow, mul_pow, sgn_sq, mul_one,
    Real.sq_sqrt hD.le, div_lt_one hD]
  have : 0 < (1 - ρ ^ 2) * x ^ 2 := mul_pos (one_sub_sq_pos hρ) (sq_pos_of_ne_zero hx)
  nlinarith

theorem abs_auxCorrY_lt_one {ρ y : ℝ} (hρ : |ρ| < 1) (hy : y ≠ 0) (x : ℝ) :
    |auxCorrY ρ x y| < 1 := by
  rw [auxCorrY_eq_auxCorrX_swap]; exact abs_auxCorrX_lt_one hρ hy x

theorem corrToSlope_auxCorrX {ρ x : ℝ} (hρ : |ρ| < 1) (hx : x ≠ 0) (y : ℝ) :
    corrToSlope (auxCorrX ρ x y) = -auxSlopeX ρ x y := by
  have hD := quad_pos_of_abs_lt_one hρ (y := y) (Or.inl hx)
  have hpos := one_sub_sq_pos hρ
  have hD' : x ^ 2 - 2 * ρ * x * y + y ^ 2 ≠ 0 := hD.ne'
  have h1 : 1 - auxCorrX ρ x y ^ 2 = (1 - ρ ^ 2) * x ^ 2 / (x ^ 2 - 2 * ρ * x * y + y ^ 2) := by
    rw [auxCorrX_of_abs_lt_one hρ, div_pow, mul_pow, sgn_sq, mul_one, Real.sq_sqrt hD.le,
      one_sub_div hD']
    congr 1; ring
  have hsqrt : √(1 - auxCorrX ρ x y ^ 2) =
      √(1 - ρ ^ 2) * |x| / √(x ^ 2 - 2 * ρ * x * y + y ^ 2) := by
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul hpos.le, Real.sqrt_sq_eq_abs]
  have hD0 : √(x ^ 2 - 2 * ρ * x * y + y ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hs0 : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hxabs : |x| ≠ 0 := abs_ne_zero.2 hx
  have hsgn0 : sgn x ≠ 0 := sgn_ne_zero x
  have hden_eq : x * √(1 - ρ ^ 2) = |x| * sgn x * √(1 - ρ ^ 2) := by rw [abs_mul_sgn]
  rw [corrToSlope_def, hsqrt, auxCorrX_of_abs_lt_one hρ, auxSlopeX_of_abs_lt_one hρ, hden_eq,
    div_div_div_cancel_right₀ hD0, ← neg_div, div_eq_div_iff (mul_ne_zero hs0 hxabs)
      (mul_ne_zero (mul_ne_zero hxabs hsgn0) hs0)]
  calc (ρ * x - y) * sgn x * (|x| * sgn x * √(1 - ρ ^ 2))
      = (ρ * x - y) * sgn x ^ 2 * (|x| * √(1 - ρ ^ 2)) := by ring
    _ = -(y - ρ * x) * (√(1 - ρ ^ 2) * |x|) := by rw [sgn_sq]; ring

theorem corrToSlope_auxCorrY {ρ y : ℝ} (hρ : |ρ| < 1) (hy : y ≠ 0) (x : ℝ) :
    corrToSlope (auxCorrY ρ x y) = -auxSlopeY ρ x y := by
  rw [auxCorrY_eq_auxCorrX_swap, auxSlopeY_eq_auxSlopeX_swap]; exact corrToSlope_auxCorrX hρ hy x

theorem one_add_auxSlopeX_sq {ρ x : ℝ} (hρ : |ρ| < 1) (hx : x ≠ 0) (y : ℝ) :
    1 + auxSlopeX ρ x y ^ 2 = (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (x ^ 2 * (1 - ρ ^ 2)) := by
  have hpos := one_sub_sq_pos hρ
  rw [auxSlopeX_of_abs_lt_one hρ, div_pow, mul_pow, Real.sq_sqrt hpos.le]
  have := hpos.ne'; field_simp; ring

theorem one_add_auxSlopeY_sq {ρ y : ℝ} (hρ : |ρ| < 1) (hy : y ≠ 0) (x : ℝ) :
    1 + auxSlopeY ρ x y ^ 2 = (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (y ^ 2 * (1 - ρ ^ 2)) := by
  rw [auxSlopeY_eq_auxSlopeX_swap, one_add_auxSlopeX_sq hρ hy]; ring

/-- Extension of Owen's $T$ function in its second argument to `EReal` by its limits
$\pm(1 - \Phi(|h|)) / 2$ at $\pm\infty$. -/
def owensTEReal (h : ℝ) : EReal → ℝ :=
  EReal.rec (-(1 - cdf (gaussianReal 0 1) |h|) / 2) (Real.owensT h)
    ((1 - cdf (gaussianReal 0 1) |h|) / 2)

theorem owensTEReal_def (h : ℝ) (a : EReal) :
    owensTEReal h a = EReal.rec (-(1 - cdf (gaussianReal 0 1) |h|) / 2) (Real.owensT h)
      ((1 - cdf (gaussianReal 0 1) |h|) / 2) a := by rfl
@[simp, grind =] theorem owensTEReal_bot (h : ℝ) :
    owensTEReal h ⊥ = -(1 - cdf (gaussianReal 0 1) |h|) / 2 := by rfl
@[simp, grind =] theorem owensTEReal_top (h : ℝ) :
    owensTEReal h ⊤ = (1 - cdf (gaussianReal 0 1) |h|) / 2 := by rfl
@[simp, grind =] theorem owensTEReal_coe (h a : ℝ) : owensTEReal h a = Real.owensT h a := by rfl
@[simp, grind =] theorem owensTEReal_neg_left (h : ℝ) (a : EReal) :
    owensTEReal (-h) a = owensTEReal h a := by induction a <;> simp

@[simp, grind =] theorem owensTEReal_neg_right (h : ℝ) (a : EReal) :
    owensTEReal h (-a) = -owensTEReal h a := by
  induction a with
  | bot => change owensTEReal h ⊤ = -owensTEReal h ⊥; rw [owensTEReal_top, owensTEReal_bot]; ring
  | coe x => simp [← EReal.coe_neg]
  | top => change owensTEReal h ⊥ = -owensTEReal h ⊤; rw [owensTEReal_bot, owensTEReal_top]; ring

/-- Extended-real auxiliary slope $r_x \in [-\infty, +\infty]$ extending `auxSlopeX`. -/
def auxSlopeXEReal (ρ x y : ℝ) : EReal :=
  if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
  else if x * √(1 - ρ ^ 2) = 0 then if 0 ≤ (y - ρ * x) * sgn x then ⊤ else ⊥
  else (((y - ρ * x) / (x * √(1 - ρ ^ 2)) : ℝ) : EReal)

theorem auxSlopeXEReal_def (ρ x y : ℝ) :
    auxSlopeXEReal ρ x y = if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
      else if x * √(1 - ρ ^ 2) = 0 then if 0 ≤ (y - ρ * x) * sgn x then ⊤ else ⊥
      else (((y - ρ * x) / (x * √(1 - ρ ^ 2)) : ℝ) : EReal) := by rfl

/-- Extended-real auxiliary slope $r_y \in [-\infty, +\infty]$ extending `auxSlopeY`. -/
def auxSlopeYEReal (ρ x y : ℝ) : EReal :=
  if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
  else if y * √(1 - ρ ^ 2) = 0 then if 0 ≤ (x - ρ * y) * sgn y then ⊤ else ⊥
  else (((x - ρ * y) / (y * √(1 - ρ ^ 2)) : ℝ) : EReal)

theorem auxSlopeYEReal_def (ρ x y : ℝ) :
    auxSlopeYEReal ρ x y = if |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0 then 0
      else if y * √(1 - ρ ^ 2) = 0 then if 0 ≤ (x - ρ * y) * sgn y then ⊤ else ⊥
      else (((x - ρ * y) / (y * √(1 - ρ ^ 2)) : ℝ) : EReal) := by rfl

theorem auxSlopeYEReal_eq_auxSlopeXEReal_swap (ρ x y : ℝ) :
    auxSlopeYEReal ρ x y = auxSlopeXEReal ρ y x := by
  simp only [auxSlopeYEReal_def, auxSlopeXEReal_def, diag_swap_iff ρ x y]

theorem auxSlopeXEReal_of_abs_lt_one_of_ne_zero {ρ x : ℝ} (hρ : |ρ| < 1) (hx : x ≠ 0) (y : ℝ) :
    auxSlopeXEReal ρ x y = (auxSlopeX ρ x y : EReal) := by
  have hden : x * √(1 - ρ ^ 2) ≠ 0 := mul_ne_zero hx (Real.sqrt_pos.2 (one_sub_sq_pos hρ)).ne'
  simp [auxSlopeXEReal, auxSlopeX, hρ.ne, hden]

theorem auxSlopeYEReal_of_abs_lt_one_of_ne_zero {ρ y : ℝ} (hρ : |ρ| < 1) (hy : y ≠ 0) (x : ℝ) :
    auxSlopeYEReal ρ x y = (auxSlopeY ρ x y : EReal) := by
  have hden : y * √(1 - ρ ^ 2) ≠ 0 := mul_ne_zero hy (Real.sqrt_pos.2 (one_sub_sq_pos hρ)).ne'
  simp [auxSlopeYEReal, auxSlopeY, hρ.ne, hden]

/-- Auxiliary integral $T_r(w) = (2\pi)^{-1/2} \int_0^r e^{w x^2} / (1 + x^2)\,\mathrm{d}x$. -/
def owensAuxT (r w : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..r, Real.exp (w * x ^ 2) / (1 + x ^ 2)
theorem owensAuxT_def (r w : ℝ) :
    owensAuxT r w =
      (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..r, Real.exp (w * x ^ 2) / (1 + x ^ 2) := by rfl

/-- Upper auxiliary integral
$\widetilde{T}_r(w) = (2\pi)^{-1/2} \int_r^\infty e^{w x^2} / (1 + x^2)\,\mathrm{d}x$. -/
def owensAuxTUpper (r w : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * ∫ x in Set.Ioi r, Real.exp (w * x ^ 2) / (1 + x ^ 2)
theorem owensAuxTUpper_def (r w : ℝ) :
    owensAuxTUpper r w =
      (√(2 * Real.pi))⁻¹ * ∫ x in Set.Ioi r, Real.exp (w * x ^ 2) / (1 + x ^ 2) := by rfl

/-- Lower auxiliary integral
$\overline{T}_r(w) = (2\pi)^{-1/2} \int_{-\infty}^r e^{w x^2} / (1 + x^2)\,\mathrm{d}x$. -/
def owensAuxTLower (r w : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * ∫ x in Set.Iio r, Real.exp (w * x ^ 2) / (1 + x ^ 2)
theorem owensAuxTLower_def (r w : ℝ) :
    owensAuxTLower r w =
      (√(2 * Real.pi))⁻¹ * ∫ x in Set.Iio r, Real.exp (w * x ^ 2) / (1 + x ^ 2) := by rfl

@[simp, grind =] theorem owensAuxT_zero_left (w : ℝ) : owensAuxT 0 w = 0 := by simp [owensAuxT]

@[simp, grind =] theorem owensAuxT_neg_left (r w : ℝ) : owensAuxT (-r) w = -owensAuxT r w := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r)
    fun x ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)
  simp only [even_two, Even.neg_pow, neg_zero] at hcomp
  rw [owensAuxT_def, owensAuxT_def, intervalIntegral.integral_symm (-r) 0, ← hcomp, mul_neg]

theorem owensAuxTLower_eq_owensAuxTUpper_neg (r w : ℝ) :
    owensAuxTLower r w = owensAuxTUpper (-r) w := by
  rw [owensAuxTLower_def, owensAuxTUpper_def, ← integral_Iic_eq_integral_Iio,
    ← integral_comp_neg_Iic r (fun x ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2))]
  simp only [even_two, Even.neg_pow]

/-! ### Bivariate standard normal law, CDF, PDF, and upper tail -/

@[scoped fun_prop]
theorem continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal μ v) := by rw [gaussianPDFReal_def]; fun_prop

/-- Bivariate standard normal probability measure on $\mathbb{R} \times \mathbb{R}$ with
correlation coefficient $\varrho$, realized as the pushforward of the product of two independent
standard Gaussian laws under $(z_1, z_2) \mapsto (z_1, \varrho z_1 + \sqrt{1 - \varrho^2}\, z_2)$.
-/
def bivariateNormalLaw (ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)

theorem bivariateNormalLaw_def (ρ : ℝ) :
    bivariateNormalLaw ρ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2) := by rfl

instance instIsProbabilityMeasureBivariateNormalLaw (ρ : ℝ) :
    IsProbabilityMeasure (bivariateNormalLaw ρ) := by
  rw [bivariateNormalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Bivariate standard normal cumulative distribution function
$\Phi_\varrho^2(x, y) = \mathbb{P}(X \le x, Y \le y)$. -/
def bivariateNormalCDF (ρ x y : ℝ) : ℝ :=
  (bivariateNormalLaw ρ).real (Set.Iic x ×ˢ Set.Iic y)
theorem bivariateNormalCDF_def (ρ x y : ℝ) :
    bivariateNormalCDF ρ x y = (bivariateNormalLaw ρ).real (Set.Iic x ×ˢ Set.Iic y) := by rfl

/-- Bivariate standard normal probability density function
$\varphi_\varrho^2(x, y) = (2\pi\sqrt{1 - \varrho^2})^{-1}
\exp(-(x^2 - 2\varrho x y + y^2) / (2(1 - \varrho^2)))$. -/
def bivariateNormalPDF (ρ x y : ℝ) : ℝ :=
  (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
theorem bivariateNormalPDF_def (ρ x y : ℝ) :
    bivariateNormalPDF ρ x y = (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by rfl

/-- Bivariate standard normal upper-tail probability
$L(x, y, \varrho) = \mathbb{P}(X \ge x, Y \ge y)$. -/
def bivariateNormalUpperTail (ρ x y : ℝ) : ℝ :=
  (bivariateNormalLaw ρ).real (Set.Ici x ×ˢ Set.Ici y)
theorem bivariateNormalUpperTail_def (ρ x y : ℝ) :
    bivariateNormalUpperTail ρ x y = (bivariateNormalLaw ρ).real (Set.Ici x ×ˢ Ici y) := by rfl

theorem bivariateNormalCDF_nonneg (ρ x y : ℝ) : 0 ≤ bivariateNormalCDF ρ x y := measureReal_nonneg
theorem bivariateNormalCDF_le_one (ρ x y : ℝ) : bivariateNormalCDF ρ x y ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ
theorem bivariateNormalUpperTail_nonneg (ρ x y : ℝ) : 0 ≤ bivariateNormalUpperTail ρ x y :=
  measureReal_nonneg
theorem bivariateNormalUpperTail_le_one (ρ x y : ℝ) : bivariateNormalUpperTail ρ x y ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem bivariateNormalPDF_comm (ρ x y : ℝ) :
    bivariateNormalPDF ρ x y = bivariateNormalPDF ρ y x := by
  rw [bivariateNormalPDF_def, bivariateNormalPDF_def]; congr 2; ring

theorem bivariateNormalPDF_nonneg (ρ x y : ℝ) : 0 ≤ bivariateNormalPDF ρ x y := by
  rw [bivariateNormalPDF_def]; positivity

theorem bivariateNormalPDF_pos {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    0 < bivariateNormalPDF ρ x y := by
  have hpos := one_sub_sq_pos hρ; rw [bivariateNormalPDF_def]; positivity

@[simp, grind =] theorem bivariateNormalPDF_zero (x y : ℝ) :
    bivariateNormalPDF 0 x y = gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y := by
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [bivariateNormalPDF_def, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    sub_zero, Real.sqrt_one, mul_one]
  rw [← mul_assoc, mul_comm ((√(2 * Real.pi))⁻¹ * _), ← mul_assoc, hc, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem bivariateNormalPDF_eq_mul_gaussianPDFReal {ρ : ℝ} (hρ : |ρ| < 1) (t s : ℝ) :
    bivariateNormalPDF ρ t s =
      gaussianPDFReal 0 1 t * gaussianPDFReal (ρ * t) (Real.toNNReal (1 - ρ ^ 2)) s := by
  have hpos := one_sub_sq_pos hρ
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi * (1 - ρ ^ 2)))⁻¹ =
      (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv, mul_inv,
      ← mul_assoc (√(2 * Real.pi))⁻¹, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [bivariateNormalPDF_def, gaussianPDFReal_zero_one,
    congrFun (gaussianPDFReal_def (ρ * t) (Real.toNNReal (1 - ρ ^ 2))) s,
    Real.coe_toNNReal _ hpos.le]
  calc (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(t ^ 2 - 2 * ρ * t * s + s ^ 2) / (2 * (1 - ρ ^ 2)))
      = (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi * (1 - ρ ^ 2)))⁻¹ *
          (Real.exp (-(t ^ 2 / 2)) * Real.exp (-(s - ρ * t) ^ 2 / (2 * (1 - ρ ^ 2)))) := by
        rw [hc, ← Real.exp_add]; congr 2; field_simp; ring
    _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) *
          ((√(2 * Real.pi * (1 - ρ ^ 2)))⁻¹ *
            Real.exp (-(s - ρ * t) ^ 2 / (2 * (1 - ρ ^ 2)))) := by ring

theorem bivariateNormalPDF_eq_mul_std {ρ : ℝ} (hρ : |ρ| < 1) (t s : ℝ) :
    bivariateNormalPDF ρ t s =
      gaussianPDFReal 0 1 t *
        gaussianPDFReal 0 1 ((s - ρ * t) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) := by
  rw [bivariateNormalPDF_eq_mul_gaussianPDFReal hρ,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one (ρ * t),
    Real.coe_toNNReal _ (one_sub_sq_pos hρ).le, mul_div_assoc]

/-! ### Marginals, reflections, and degenerate cases of `bivariateNormalLaw` -/

@[simp, grind =] theorem bivariateNormalLaw_zero :
    bivariateNormalLaw 0 = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [bivariateNormalLaw_def]; simp

@[simp, grind =] theorem map_fst_bivariateNormalLaw (ρ : ℝ) :
    (bivariateNormalLaw ρ).map Prod.fst = gaussianReal 0 1 := by
  rw [bivariateNormalLaw_def, Measure.map_map measurable_fst (by fun_prop)]; exact Measure.fst_prod

theorem map_snd_bivariateNormalLaw {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateNormalLaw ρ).map Prod.snd = gaussianReal 0 1 := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hX : HasLaw Prod.fst (gaussianReal 0 1) P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hY : HasLaw Prod.snd (gaussianReal 0 1) P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hsf1 : SigmaFinite (P.map Prod.fst) := by rw [hX.map_eq]; infer_instance
  have hsf2 : SigmaFinite (P.map Prod.snd) := by rw [hY.map_eq]; infer_instance
  have hindep : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_map_prod_eq_prod_map_map' (μ := P) measurable_fst.aemeasurable
      measurable_snd.aemeasurable hsf1 hsf2).2 (by simp [P])
  have hsum := gaussianReal_add_gaussianReal_of_indepFun
    (hindep.comp (by fun_prop) (by fun_prop))
    (gaussianReal_const_mul hX ρ) (gaussianReal_const_mul hY √(1 - ρ ^ 2))
  rw [bivariateNormalLaw_def, Measure.map_map measurable_snd (by fun_prop)]
  convert hsum using 2
  · ext p; simp [Function.comp_def]
  · ring
  · apply NNReal.eq; simp [Real.sq_sqrt (one_sub_sq_nonneg hρ)]

private theorem bivariateNormalLaw_map_neg_snd (ρ : ℝ) :
    (bivariateNormalLaw ρ).map (fun q : ℝ × ℝ ↦ (q.1, -q.2)) = bivariateNormalLaw (-ρ) := by
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map id Neg.neg) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  rw [bivariateNormalLaw_def, Measure.map_map (by fun_prop) (by fun_prop), bivariateNormalLaw_def]
  conv_rhs => rw [← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext p <;> simp; ring

private theorem bivariateNormalLaw_map_neg_neg (ρ : ℝ) :
    (bivariateNormalLaw ρ).map (fun q : ℝ × ℝ ↦ (-q.1, -q.2)) = bivariateNormalLaw ρ := by
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map Neg.neg Neg.neg) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, gaussianReal_map_neg, neg_zero]
  rw [bivariateNormalLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext p <;> simp; ring

private theorem measure_fst_singleton_eq_zero (ρ x : ℝ) :
    bivariateNormalLaw ρ ({x} ×ˢ Set.univ) = 0 := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {x} = {x} ×ˢ Set.univ := by ext p; simp
  rw [← hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton x),
    map_fst_bivariateNormalLaw, measure_singleton]

private theorem measure_snd_singleton_eq_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) (y : ℝ) :
    bivariateNormalLaw ρ (Set.univ ×ˢ {y}) = 0 := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {y} = Set.univ ×ˢ {y} := by ext p; simp
  rw [← hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton y),
    map_snd_bivariateNormalLaw hρ, measure_singleton]

/-- At zero correlation, the bivariate normal CDF factors as $\Phi(x)\,\Phi(y)$. -/
@[simp, grind =] theorem bivariateNormalCDF_zero (x y : ℝ) :
    bivariateNormalCDF 0 x y = cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y := by
  rw [bivariateNormalCDF_def, bivariateNormalLaw_zero, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real]

/-- At $\varrho = 1$, the bivariate normal CDF equals $\min\{\Phi(x), \Phi(y)\}$. -/
@[simp, grind =] theorem bivariateNormalCDF_one (x y : ℝ) :
    bivariateNormalCDF 1 x y = min (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) := by
  have hcomp : (fun p : ℝ × ℝ ↦ (p.1, 1 * p.1 + √(1 - 1 ^ 2) * p.2)) =
      (fun u : ℝ ↦ (u, u)) ∘ Prod.fst := by ext p <;> simp
  have hmap : bivariateNormalLaw 1 = (gaussianReal 0 1).map (fun u : ℝ ↦ (u, u)) := by
    rw [bivariateNormalLaw_def, hcomp, ← Measure.map_map (by fun_prop) measurable_fst]
    exact congrArg (Measure.map _) Measure.fst_prod
  have hpre : (fun u : ℝ ↦ (u, u)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic (min x y) := by
    ext u; simp [Prod.le_def]
  rw [bivariateNormalCDF_def, hmap,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic), hpre,
    ← cdf_eq_real, (monotone_cdf (gaussianReal 0 1)).map_min]

/-- At $\varrho = -1$, the bivariate normal CDF equals $\max\{\Phi(x) + \Phi(y) - 1, 0\}$. -/
@[simp, grind =] theorem bivariateNormalCDF_neg_one (x y : ℝ) :
    bivariateNormalCDF (-1) x y =
      max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0 := by
  have hcomp : (fun p : ℝ × ℝ ↦ (p.1, (-1) * p.1 + √(1 - (-1) ^ 2) * p.2)) =
      (fun u : ℝ ↦ (u, -u)) ∘ Prod.fst := by ext p <;> simp
  have hmap : bivariateNormalLaw (-1) = (gaussianReal 0 1).map (fun u : ℝ ↦ (u, -u)) := by
    rw [bivariateNormalLaw_def, hcomp, ← Measure.map_map (by fun_prop) measurable_fst]
    exact congrArg (Measure.map _) Measure.fst_prod
  have hpre : (fun u : ℝ ↦ (u, -u)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Icc (-y) x := by
    ext u; simp only [mem_preimage, mem_prod, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
  rw [bivariateNormalCDF_def, hmap,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic), hpre]
  rcases le_or_gt (-y) x with hxy | hxy
  · have hmass := measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hxy
      Ioo_subset_Icc_self Subset.rfl
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, cdf_gaussianReal_zero_one_neg]
      at hmass
    have hge : 0 ≤ cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1 := by
      have hmono := monotone_cdf (gaussianReal 0 1) hxy
      rw [cdf_gaussianReal_zero_one_neg] at hmono; linarith
    rw [hmass, max_eq_left hge]; ring
  · rw [Set.Icc_eq_empty (not_le.2 hxy), measureReal_empty]
    have hle : cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1 ≤ 0 := by
      have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero hxy).le
      rw [cdf_gaussianReal_zero_one_neg] at hmono; linarith
    rw [max_eq_right hle]

/-- Symmetry between lower and upper tails: $\Phi_\varrho^2(x, y) = L(-x, -y, \varrho)$. -/
theorem bivariateNormalCDF_eq_upperTail_neg (ρ x y : ℝ) :
    bivariateNormalCDF ρ x y = bivariateNormalUpperTail ρ (-x) (-y) := by
  have hpre : (fun q : ℝ × ℝ ↦ (-q.1, -q.2)) ⁻¹' (Set.Ici (-x) ×ˢ Set.Ici (-y)) =
      Set.Iic x ×ˢ Set.Iic y := by ext q; simp [Prod.le_def]
  rw [bivariateNormalUpperTail_def, ← bivariateNormalLaw_map_neg_neg ρ,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), hpre,
    bivariateNormalCDF_def]

/-- At $\varrho = 1$, the upper tail equals $1 - \max\{\Phi(x), \Phi(y)\}$. -/
@[simp, grind =] theorem bivariateNormalUpperTail_one (x y : ℝ) :
    bivariateNormalUpperTail 1 x y =
      1 - max (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) := by
  have h := bivariateNormalCDF_eq_upperTail_neg 1 (-x) (-y)
  simp only [neg_neg, bivariateNormalCDF_one, cdf_gaussianReal_zero_one_neg] at h; rw [← h]
  rcases le_total (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) with hxy | hxy
  · rw [max_eq_right hxy, min_eq_right (by linarith)]
  · rw [max_eq_left hxy, min_eq_left (by linarith)]

/-- At $\varrho = -1$, the upper tail equals $\max\{1 - \Phi(x) - \Phi(y), 0\}$. -/
@[simp, grind =] theorem bivariateNormalUpperTail_neg_one (x y : ℝ) :
    bivariateNormalUpperTail (-1) x y =
      max (1 - cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y) 0 := by
  have h := bivariateNormalCDF_eq_upperTail_neg (-1) (-x) (-y)
  simp only [neg_neg, bivariateNormalCDF_neg_one, cdf_gaussianReal_zero_one_neg] at h
  rw [← h]; congr 1; ring

/-- Complementarity between `bivariateNormalUpperTail` and `bivariateNormalCDF` for
$|\varrho| \le 1$. -/
theorem bivariateNormalUpperTail_eq_one_sub {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalUpperTail ρ x y =
      1 - cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y + bivariateNormalCDF ρ x y := by
  let μ := bivariateNormalLaw ρ
  let A : Set (ℝ × ℝ) := Set.Iic x ×ˢ Set.univ
  let B : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iic y
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Iic
  have hμA : μ.real A = cdf (gaussianReal 0 1) x := by
    have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic x = A := by ext p; simp [A]
    rw [← hpre, ← map_measureReal_apply measurable_fst measurableSet_Iic,
      map_fst_bivariateNormalLaw, cdf_eq_real]
  have hμB : μ.real B = cdf (gaussianReal 0 1) y := by
    have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Iic y = B := by ext p; simp [B]
    rw [← hpre, ← map_measureReal_apply measurable_snd measurableSet_Iic,
      map_snd_bivariateNormalLaw hρ, cdf_eq_real]
  have hAB : A ∩ B = Set.Iic x ×ˢ Set.Iic y := by ext p; simp [A, B, Prod.le_def]
  have hcompl : (A ∪ B)ᶜ = Set.Ioi x ×ˢ Set.Ioi y := by ext p; simp [A, B]
  have hae : (Set.Ici x ×ˢ Set.Ici y : Set (ℝ × ℝ)) =ᵐ[μ] Set.Ioi x ×ˢ Set.Ioi y := by
    have hsub : (Set.Ici x ×ˢ Set.Ici y) \ (Set.Ioi x ×ˢ Set.Ioi y) ⊆
        ({x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y}) := by
      rintro ⟨u, v⟩ ⟨⟨hu, hv⟩, hnot⟩
      simp only [mem_prod, mem_Ioi, not_and_or, not_lt] at hnot
      exact hnot.elim (fun hu' ↦ Or.inl ⟨le_antisymm hu' hu, trivial⟩)
        fun hv' ↦ Or.inr ⟨trivial, le_antisymm hv' hv⟩
    exact (ae_subset.2 (measure_mono_null hsub
      (measure_union_null (measure_fst_singleton_eq_zero ρ x)
        (measure_snd_singleton_eq_zero hρ y)))).antisymm
      (ae_of_all _ fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩)
  have hunion : μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) := by
    linarith [measureReal_union_add_inter (μ := μ) (s := A) hB]
  rw [bivariateNormalUpperTail_def, measureReal_congr hae, ← hcompl,
    probReal_compl_eq_one_sub (hA.union hB), hunion, hμA, hμB, hAB, bivariateNormalCDF_def]; ring

/-- Reflection identity $\Phi_\varrho^2(x, y) + \Phi_{-\varrho}^2(x, -y) = \Phi(x)$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_add_neg_corr_neg_right {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y + bivariateNormalCDF (-ρ) x (-y) = cdf (gaussianReal 0 1) x := by
  let μ := bivariateNormalLaw ρ
  have hneg : bivariateNormalCDF (-ρ) x (-y) = μ.real (Set.Iic x ×ˢ Set.Ici y) := by
    have hpre : (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' (Set.Iic x ×ˢ Set.Iic (-y)) =
        Set.Iic x ×ˢ Set.Ici y := by ext q; simp
    rw [bivariateNormalCDF_def, ← bivariateNormalLaw_map_neg_snd ρ,
      map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic), hpre]
  have hae : (Set.Iic x ×ˢ Set.Ici y : Set (ℝ × ℝ)) =ᵐ[μ] Set.Iic x ×ˢ Set.Ioi y := by
    have hsub : (Set.Iic x ×ˢ Set.Ici y) \ (Set.Iic x ×ˢ Set.Ioi y) ⊆ Set.univ ×ˢ {y} := by
      rintro ⟨u, v⟩ ⟨⟨hu, hv⟩, hnot⟩
      simp only [mem_prod, mem_Iic, mem_Ioi, not_and, not_lt] at hnot
      exact ⟨trivial, le_antisymm (hnot hu) hv⟩
    exact (ae_subset.2 (measure_mono_null hsub (measure_snd_singleton_eq_zero hρ y))).antisymm
      (ae_of_all _ fun _ hp ↦ ⟨hp.1, hp.2.le⟩)
  have hdisj : Disjoint (Set.Iic x ×ˢ Set.Iic y) (Set.Iic x ×ˢ Set.Ioi y) :=
    disjoint_left.2 fun p hp1 hp2 ↦ not_lt.2 hp1.2 hp2.2
  have hunion : (Set.Iic x ×ˢ Set.Iic y) ∪ (Set.Iic x ×ˢ Set.Ioi y) = Set.Iic x ×ˢ Set.univ := by
    ext ⟨u, v⟩; simp only [mem_union, mem_prod, mem_Iic, mem_Ioi, mem_univ, and_true]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hu ↦ (le_or_gt v y).imp (fun hv ↦ ⟨hu, hv⟩) fun hv ↦ ⟨hu, hv⟩⟩
  have hfst : μ.real (Set.Iic x ×ˢ Set.univ) = cdf (gaussianReal 0 1) x := by
    have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic x = Set.Iic x ×ˢ Set.univ := by ext p; simp
    rw [← hpre, ← map_measureReal_apply measurable_fst measurableSet_Iic,
      map_fst_bivariateNormalLaw, cdf_eq_real]
  rw [bivariateNormalCDF_def, hneg, measureReal_congr hae,
    ← measureReal_union hdisj (measurableSet_Iic.prod measurableSet_Ioi), hunion, hfst]

/-! ### Conditioning, double integral, symmetry, and mixed partial derivative -/

/-- Conditioning formula $\Phi_\varrho^2(x, y) = \int_{-\infty}^x \varphi(t)\,
\Phi((y - \varrho t)/\sqrt{1 - \varrho^2})\,\mathrm{d}t$ for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_integral_cdf {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = ∫ t in Set.Iic x,
      gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((y - ρ * t) / √(1 - ρ ^ 2)) := by
  let γ := gaussianReal 0 1
  set σ : ℝ := √(1 - ρ ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.2 (one_sub_sq_pos hρ)
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ x ∧ ρ * p.1 + σ * p.2 ≤ y}
  have hS : MeasurableSet S := (measurableSet_Iic.preimage measurable_fst).inter
    (isClosed_le (f := fun p : ℝ × ℝ ↦ ρ * p.1 + σ * p.2) (g := fun _ ↦ y)
      (by fun_prop) (by fun_prop)).measurableSet
  have hinner (t : ℝ) :
      (∫ u, S.indicator 1 (t, u) ∂γ) =
        (Set.Iic x).indicator (fun t ↦ cdf γ ((y - ρ * t) / σ)) t := by
    by_cases ht : t ≤ x
    · have hslice : (fun u : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (t, u)) =
          (Set.Iic ((y - ρ * t) / σ)).indicator (1 : ℝ → ℝ) := by
        ext u
        have hiff : ρ * t + σ * u ≤ y ↔ u ≤ (y - ρ * t) / σ :=
          ⟨fun h ↦ (le_div_iff₀ hσ).2 (by linarith), fun h ↦ by linarith [(le_div_iff₀ hσ).1 h]⟩
        simp [S, Set.indicator, ht, hiff]
      rw [hslice, integral_indicator_one measurableSet_Iic, Set.indicator_of_mem ht, cdf_eq_real]
    · have hslice : (fun u : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (t, u)) = 0 := by
        ext u; simp [S, Set.indicator, ht]
      simp [hslice, ht]
  rw [bivariateNormalCDF_def, bivariateNormalLaw_def,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  change (γ.prod γ).real S = _
  rw [← integral_indicator_one hS,
    integral_prod (S.indicator (1 : ℝ × ℝ → ℝ)) ((integrable_const (1 : ℝ)).indicator hS)]
  simp_rw [hinner]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  congr 1; ext t; by_cases ht : t ∈ Set.Iic x
  · simp [ht, γ, σ]
  · simp [ht]

/-- Iterated density integral formula for $\Phi_\varrho^2(x, y)$ when $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_integral_pdf {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = ∫ t in Set.Iic x, ∫ s in Set.Iic y, bivariateNormalPDF ρ t s := by
  have hpos := one_sub_sq_pos hρ
  let v : ℝ≥0 := Real.toNNReal (1 - ρ ^ 2)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.1 (by simp [v, hpos.le, hpos.ne'])
  have hv_coe : (v : ℝ) = 1 - ρ ^ 2 := Real.coe_toNNReal _ hpos.le
  rw [bivariateNormalCDF_eq_integral_cdf hρ]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  have hcdf : cdf (gaussianReal 0 1) ((y - ρ * t) / √(1 - ρ ^ 2)) =
      ∫ s in Set.Iic y, gaussianPDFReal (ρ * t) v s := by
    rw [← hv_coe, ← cdf_gaussianReal_eq_cdf_zero_one (ρ * t) hv y, cdf_eq_real, measureReal_def,
      gaussianReal_apply_eq_integral (ρ * t) hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun s _ ↦
        gaussianPDFReal_nonneg _ _ _)]
  rw [hcdf, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦
    (bivariateNormalPDF_eq_mul_gaussianPDFReal hρ t s).symm

/-- Double-integral formula for the bivariate standard normal CDF when $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_double_integral {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
      ∫ t in Set.Iic x, ∫ s in Set.Iic y,
        Real.exp (-(s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2))) := by
  rw [bivariateNormalCDF_eq_integral_pdf hρ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
    rw [bivariateNormalPDF_comm, bivariateNormalPDF_def]

/-- Integrability of the bivariate standard normal density on $\mathbb{R} \times \mathbb{R}$ for
$|\varrho| < 1$. -/
theorem integrable_uncurry_bivariateNormalPDF {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (Function.uncurry (bivariateNormalPDF ρ)) (volume.prod volume) := by
  have hpos := one_sub_sq_pos hρ
  let v : ℝ≥0 := Real.toNNReal (1 - ρ ^ 2)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.1 (by simp [v, hpos.le, hpos.ne'])
  have hmeas : Measurable (Function.uncurry (bivariateNormalPDF ρ)) := by
    unfold Function.uncurry bivariateNormalPDF; fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas.eNorm.aemeasurable]
  have h1 (t : ℝ) :
      (∫⁻ s, ‖bivariateNormalPDF ρ t s‖ₑ) = ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
    have h2 (s : ℝ) : ‖bivariateNormalPDF ρ t s‖ₑ =
        ENNReal.ofReal (gaussianPDFReal 0 1 t) * ENNReal.ofReal (gaussianPDFReal (ρ * t) v s) := by
      rw [Real.eNorm_eq_ofReal (bivariateNormalPDF_nonneg ρ t s),
        bivariateNormalPDF_eq_mul_gaussianPDFReal hρ,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
    simp_rw [h2]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussianPDFReal_eq_one (ρ * t) hv, mul_one]
  have hsum : (∫⁻ x, ∫⁻ y, ‖Function.uncurry (bivariateNormalPDF ρ) (x, y)‖ₑ) =
      ∫⁻ t, ENNReal.ofReal (gaussianPDFReal 0 1 t) := lintegral_congr fun t ↦ h1 t
  rw [hsum, lintegral_gaussianPDFReal_eq_one 0 one_ne_zero]; exact ENNReal.one_lt_top

/-- Symmetry of the bivariate normal CDF: $\Phi_\varrho^2(x, y) = \Phi_\varrho^2(y, x)$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_comm {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = bivariateNormalCDF ρ y x := by
  rcases lt_or_eq_of_le hρ with hlt | habs
  · rw [bivariateNormalCDF_eq_integral_pdf hlt, bivariateNormalCDF_eq_integral_pdf hlt]
    have hint : Integrable (Function.uncurry (bivariateNormalPDF ρ))
        ((volume.restrict (Set.Iic x)).prod (volume.restrict (Set.Iic y))) := by
      rw [Measure.prod_restrict]; exact (integrable_uncurry_bivariateNormalPDF hlt).integrableOn
    rw [integral_integral_swap hint]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦
      setIntegral_congr_fun measurableSet_Iic fun t _ ↦ bivariateNormalPDF_comm ρ t s
  · rcases (abs_eq (zero_le_one' ℝ)).1 habs with rfl | rfl
    · simp only [bivariateNormalCDF_one, min_comm]
    · simp only [bivariateNormalCDF_neg_one, add_comm]

theorem bivariateNormalUpperTail_comm {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalUpperTail ρ x y = bivariateNormalUpperTail ρ y x := by
  rw [← neg_neg x, ← neg_neg y, ← bivariateNormalCDF_eq_upperTail_neg,
    ← bivariateNormalCDF_eq_upperTail_neg, bivariateNormalCDF_comm hρ]

/-- Iterated density integral formula for `bivariateNormalUpperTail` when $|\varrho| < 1$. -/
theorem bivariateNormalUpperTail_eq_integral_pdf {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalUpperTail ρ x y =
      ∫ t in Set.Ici x, ∫ s in Set.Ici y, bivariateNormalPDF ρ t s := by
  have hneg (u v : ℝ) : bivariateNormalPDF ρ (-u) (-v) = bivariateNormalPDF ρ u v := by
    rw [bivariateNormalPDF_def, bivariateNormalPDF_def]; congr 2; ring
  have hinner (t : ℝ) :
      (∫ s in Set.Iic (-y), bivariateNormalPDF ρ t s) =
        ∫ s in Set.Ici y, bivariateNormalPDF ρ (-t) s := by
    rw [integral_Ici_eq_integral_Ioi, ← integral_comp_neg_Ioi y]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simpa using (hneg t (-s)).symm
  have houter :
      (∫ t in Set.Iic (-x), ∫ s in Set.Ici y, bivariateNormalPDF ρ (-t) s) =
        ∫ t in Set.Ici x, ∫ s in Set.Ici y, bivariateNormalPDF ρ t s := by
    rw [integral_Ici_eq_integral_Ioi, ← integral_comp_neg_Ioi x]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [← neg_neg x, ← neg_neg y, ← bivariateNormalCDF_eq_upperTail_neg]
  simp only [neg_neg]
  rw [bivariateNormalCDF_eq_integral_pdf hρ]
  simpa only [hinner] using houter

/-- Double-integral formula for $L(x, y, \varrho)$ when $|\varrho| < 1$. -/
theorem bivariateNormalUpperTail_eq_double_integral {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalUpperTail ρ x y = (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
      ∫ t in Set.Ici x, ∫ s in Set.Ici y,
        Real.exp (-(s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2))) := by
  rw [bivariateNormalUpperTail_eq_integral_pdf hρ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by
    rw [bivariateNormalPDF_comm, bivariateNormalPDF_def]

/-- Reflection identity $\Phi_{-\varrho}^2(x, 0) = \Phi(x) - \Phi_\varrho^2(x, 0)$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_neg_corr_zero_right {ρ : ℝ} (hρ : |ρ| ≤ 1) (x : ℝ) :
    bivariateNormalCDF (-ρ) x 0 = cdf (gaussianReal 0 1) x - bivariateNormalCDF ρ x 0 := by
  have h := bivariateNormalCDF_add_neg_corr_neg_right hρ x 0; rw [neg_zero] at h; linarith

/-- Reflection identity $\Phi_\varrho^2(-x, 0) = \Phi_\varrho^2(x, 0) - \Phi(x) + 1 / 2$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_neg_left_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) (x : ℝ) :
    bivariateNormalCDF ρ (-x) 0 = bivariateNormalCDF ρ x 0 - cdf (gaussianReal 0 1) x + 1 / 2 := by
  have h1 : |-ρ| ≤ 1 := by simpa using hρ
  have h2 := bivariateNormalCDF_add_neg_corr_neg_right h1 0 x
  rw [neg_neg, cdf_gaussianReal_self 0 one_ne_zero, bivariateNormalCDF_comm h1 0 x,
    bivariateNormalCDF_comm hρ 0 (-x), bivariateNormalCDF_neg_corr_zero_right hρ x] at h2
  linarith

/-- Combined reflection $\Phi_{-\varrho}^2(-x, 0) = 1 / 2 - \Phi_\varrho^2(x, 0)$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_neg_corr_neg_left_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) (x : ℝ) :
    bivariateNormalCDF (-ρ) (-x) 0 = 1 / 2 - bivariateNormalCDF ρ x 0 := by
  rw [bivariateNormalCDF_neg_corr_zero_right hρ (-x), cdf_gaussianReal_zero_one_neg,
    bivariateNormalCDF_neg_left_zero hρ]; ring

private theorem gaussianPDFReal_zero_one_le (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ (√(2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_zero_one]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u]))

theorem bivariateNormalPDF_le_mul_std {ρ : ℝ} (hρ : |ρ| < 1) (t s : ℝ) :
    bivariateNormalPDF ρ t s ≤ gaussianPDFReal 0 1 t * (√(2 * Real.pi))⁻¹ / √(1 - ρ ^ 2) := by
  rw [bivariateNormalPDF_eq_mul_std hρ]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le _) (gaussianPDFReal_nonneg 0 1 t))
    (Real.sqrt_nonneg _)

theorem continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt

/-- Partial derivative of $\Phi_\varrho^2(x, y)$ in its second argument for $|\varrho| < 1$. -/
theorem hasDerivAt_bivariateNormalCDF_right {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasDerivAt (fun s ↦ bivariateNormalCDF ρ x s)
      (∫ t in Set.Iic x, bivariateNormalPDF ρ t y) y := by
  let σ : ℝ := √(1 - ρ ^ 2)
  have hdom : IntegrableOn (fun t ↦ gaussianPDFReal 0 1 t * (√(2 * Real.pi))⁻¹ / σ) (Set.Iic x) :=
    (((integrable_gaussianPDFReal 0 1).mul_const (√(2 * Real.pi))⁻¹).div_const σ).integrableOn
  have hcdf_cont := continuous_cdf_gaussianReal_zero_one
  have hF_meas (s : ℝ) : AEStronglyMeasurable
      (fun t ↦ gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((s - ρ * t) / σ))
      (volume.restrict (Set.Iic x)) := Continuous.aestronglyMeasurable (by fun_prop)
  have hF_int : IntegrableOn
      (fun t ↦ gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((y - ρ * t) / σ)) (Set.Iic x) :=
    (integrable_gaussianPDFReal 0 1).integrableOn.mono' (hF_meas y) (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 t) (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) (cdf_le_one _ _))
  have hF'_meas : AEStronglyMeasurable (fun t ↦ bivariateNormalPDF ρ t y)
      (volume.restrict (Set.Iic x)) :=
    Continuous.aestronglyMeasurable (by unfold bivariateNormalPDF; fun_prop)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t ↦ gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((s - ρ * t) / σ))
    (F' := fun s t ↦ bivariateNormalPDF ρ t s)
    (bound := fun t ↦ gaussianPDFReal 0 1 t * (√(2 * Real.pi))⁻¹ / σ)
    (Metric.ball_mem_nhds y one_pos) (Eventually.of_forall hF_meas) hF_int hF'_meas
    (ae_of_all _ fun t s _ ↦ by
      rw [Real.norm_of_nonneg (bivariateNormalPDF_nonneg ρ t s)]
      exact bivariateNormalPDF_le_mul_std hρ t s)
    hdom
    (ae_of_all _ fun t s _ ↦ by
      have h1 := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((s - ρ * t) / σ)).comp s
        (((hasDerivAt_id' s).sub_const (ρ * t)).div_const σ)
      refine (h1.const_mul (gaussianPDFReal 0 1 t)).congr_deriv ?_
      rw [bivariateNormalPDF_eq_mul_std hρ]; dsimp [σ]; ring)).2
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    change bivariateNormalCDF ρ x s = _
    exact bivariateNormalCDF_eq_integral_cdf hρ x s)

/-- Mixed second partial derivative $\partial^2 \Phi_\varrho^2(x, y) / (\partial x\,\partial y)
= \varphi_\varrho^2(x, y)$ for $|\varrho| < 1$. -/
theorem deriv_deriv_bivariateNormalCDF {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ bivariateNormalCDF ρ x y) y) x = bivariateNormalPDF ρ x y := by
  let g : ℝ → ℝ := fun t ↦ bivariateNormalPDF ρ t y
  have hg_cont : Continuous g := by unfold g bivariateNormalPDF; fun_prop
  have hg_int : Integrable g :=
    (((integrable_gaussianPDFReal 0 1).mul_const (√(2 * Real.pi))⁻¹).div_const
      √(1 - ρ ^ 2)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (bivariateNormalPDF_nonneg ρ t y)]
      exact bivariateNormalPDF_le_mul_std hρ t y)
  have hsplit (u : ℝ) : deriv (fun y ↦ bivariateNormalCDF ρ u y) y =
      (∫ t in Set.Iic x, g t) + ∫ t in x..u, g t := by
    rw [(hasDerivAt_bivariateNormalCDF_right hρ u y).deriv]
    rcases le_or_gt x u with hxu | hux
    · have hdisj : Disjoint (Set.Iic x) (Set.Ioc x u) :=
        disjoint_left.2 fun t (ht1 : t ≤ x) (ht2 : x < t ∧ t ≤ u) ↦ not_lt.2 ht1 ht2.1
      rw [← Iic_union_Ioc_eq_Iic hxu, setIntegral_union hdisj measurableSet_Ioc
        hg_int.integrableOn hg_int.integrableOn, intervalIntegral.integral_of_le hxu]
    · have hdisj : Disjoint (Set.Iic u) (Set.Ioc u x) :=
        disjoint_left.2 fun t (ht1 : t ≤ u) (ht2 : u < t ∧ t ≤ x) ↦ not_lt.2 ht1 ht2.1
      have h1 : (∫ t in Set.Iic x, g t) = (∫ t in Set.Iic u, g t) + ∫ t in u..x, g t := by
        rw [← Iic_union_Ioc_eq_Iic hux.le, setIntegral_union hdisj measurableSet_Ioc
          hg_int.integrableOn hg_int.integrableOn, intervalIntegral.integral_of_le hux.le]
      rw [intervalIntegral.integral_symm]; linarith
  have hd : HasDerivAt (fun u ↦ (∫ t in Set.Iic x, g t) + ∫ t in x..u, g t) (g x) x := by
    simpa using ((hg_cont.integral_hasStrictDerivAt x x).hasDerivAt).const_add
      (∫ t in Set.Iic x, g t)
  have hfun : (fun u ↦ deriv (fun y ↦ bivariateNormalCDF ρ u y) y) =
      fun u ↦ (∫ t in Set.Iic x, g t) + ∫ t in x..u, g t := funext hsplit
  rw [hfun]
  exact hd.deriv

@[fun_prop]
theorem continuous_bivariateNormalPDF_left (ρ y : ℝ) :
    Continuous (fun t ↦ bivariateNormalPDF ρ t y) := by
  simp_rw [bivariateNormalPDF_def]; fun_prop

@[fun_prop]
theorem continuous_bivariateNormalPDF_right (ρ x : ℝ) :
    Continuous (fun y ↦ bivariateNormalPDF ρ x y) := by
  simp_rw [bivariateNormalPDF_def]; fun_prop

end Papers.arxiv_2312_00011
