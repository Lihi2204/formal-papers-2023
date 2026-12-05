module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mollifier Kernel and Expanded Parameter Sets

This module constructs the smooth compactly supported mollified Dirac delta kernel
$\hat{\delta}_\lambda^{n+1}$ on `EuclideanSpace ℝ (Fin (n + 1))` and the $\lambda$-expanded
parameter sets $\Upsilon_\lambda$ used to form mollified integral representations of single-hidden-
layer neural network approximations.

## Main declarations

* `Papers.arxiv_2303_16251.bump1D`: the unnormalized one-dimensional smooth bump function
  supported on `(-1, 1)`, equal to $\exp(-1 / (1 - y^2))$ for $|y| < 1$ and $0$ otherwise.
* `Papers.arxiv_2303_16251.bumpIntegral1D`, `Papers.arxiv_2303_16251.bumpNormConst`: the
  normalization integral $\int_{-1}^1 \exp(-1 / (1 - y^2)) \, \mathrm{d}y > 0$ and its reciprocal
  $\eta$.
* `Papers.arxiv_2303_16251.mollifiedDelta1D`: the scaled one-dimensional mollified delta
  $\hat{\delta}_\lambda(y) = \eta \lambda \, \mathrm{bump1D}(\lambda y)$ with unit integral.
* `Papers.arxiv_2303_16251.mollifiedDelta`: the $(n + 1)$-dimensional tensor-product mollified
  delta $\hat{\delta}_\lambda^{n+1}(\gamma) = \prod_{k} \hat{\delta}_\lambda(\gamma_k)$ on
  `EuclideanSpace ℝ (Fin (n + 1))`, together with its piecewise formula `mollifiedDelta_eq_ite`,
  uniform height bound `mollifiedDelta_le`, support cube `mollifiedSupportCube`, Euclidean radius
  bound `norm_sub_le_of_mem_mollifiedSupportCube`, and unit-mass integral identities
  `integral_mollifiedDelta` and `integral_mollifiedDelta_sub`.
* `Papers.arxiv_2303_16251.IsLambdaExpansion`, `Papers.arxiv_2303_16251.lambdaExpandedSet`,
  `Papers.arxiv_2303_16251.boxSet`: the support-containment predicate for $\lambda$-expanded
  parameter sets $\Upsilon_\lambda$, its unit set-integral theorem
  `IsLambdaExpansion.setIntegral_mollifiedDelta_sub`, the canonical closed-cube Minkowski expansion
  `lambdaExpandedSet`, and the rectangular box formula `lambdaExpandedSet_boxSet`.

## Source correspondence

* One-dimensional bump normalization $\eta$, $(n + 1)$-dimensional mollified delta
  $\hat{\delta}_\lambda^{n+1}$ (`\label{eq:apx:mollDel}`), and 1D unit-mass property
  (`\label{fig:apx:mollFactor}`): `mollified.tex`, lines 77–107 (`arXiv:2303.16251v1`).
* $\lambda$-expanded parameter sets $\Upsilon_\lambda$, rectangular product expansion, and
  set-integral identity $\int_{\Upsilon_\lambda} \hat{\delta}_\lambda^{n+1}(\gamma - \gamma_i) \,
  \mathrm{d}\gamma = 1$: `mollified.tex`, lines 109–127, and `appendix.tex`, lines 438–453.
* Pointwise kernel upper bound $(\eta \lambda / e)^{n+1}$ (`\label{eq:apx:Cgl}`): `random.tex`,
  line 71.
* Support-cube Euclidean radius bound $\|\gamma_i - \phi\|_2 \le \sqrt{n + 1} / \lambda$ on
  $\Upsilon_{i,\lambda}$: `appendix.tex`, lines 450–453 and 508–510.

-/

public section

namespace Papers.arxiv_2303_16251

noncomputable section

open MeasureTheory Set
open scoped Interval

/-! ### One-dimensional bump function and normalization constant -/

/-- The unnormalized one-dimensional bump function supported on `(-1, 1)`, equal to
`Real.exp (-1 / (1 - y ^ 2))` for `|y| < 1` and `0` otherwise. -/
def bump1D (y : ℝ) : ℝ := if |y| < 1 then Real.exp (-1 / (1 - y ^ 2)) else 0

theorem bump1D_def (y : ℝ) :
    bump1D y = if |y| < 1 then Real.exp (-1 / (1 - y ^ 2)) else 0 := by rfl

@[simp, grind =] theorem bump1D_zero : bump1D 0 = Real.exp (-1) := by simp [bump1D]

/-- On `(-1, 1)`, `bump1D y` evaluates to `Real.exp (-1 / (1 - y ^ 2))`. -/
theorem bump1D_of_abs_lt_one {y : ℝ} (hy : |y| < 1) :
    bump1D y = Real.exp (-1 / (1 - y ^ 2)) := by simp [bump1D, hy]

/-- Outside `(-1, 1)`, `bump1D y` vanishes. -/
theorem bump1D_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) : bump1D y = 0 := by
  simp [bump1D, not_lt.mpr hy]

@[simp, grind =] theorem bump1D_neg (y : ℝ) : bump1D (-y) = bump1D y := by simp [bump1D]

/-- `bump1D` is nonnegative everywhere on `ℝ`. -/
theorem bump1D_nonneg (y : ℝ) : 0 ≤ bump1D y := by
  unfold bump1D; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

@[simp, grind =] theorem bump1D_pos_iff {y : ℝ} : 0 < bump1D y ↔ |y| < 1 := by
  unfold bump1D; split_ifs with hy <;> simp [hy, Real.exp_pos]

@[simp, grind =] theorem support_bump1D : Function.support bump1D = Set.Ioo (-1 : ℝ) 1 := by
  ext y
  rw [Function.mem_support, ← (bump1D_nonneg y).lt_iff_ne', bump1D_pos_iff, abs_lt, Set.mem_Ioo]

/-- Global upper bound `bump1D y ≤ exp (-1)` for all `y : ℝ`. -/
theorem bump1D_le_exp_neg_one (y : ℝ) : bump1D y ≤ Real.exp (-1) := by
  by_cases hy : |y| < 1
  · rw [bump1D_of_abs_lt_one hy, Real.exp_le_exp]
    have hpos : 0 < 1 - y ^ 2 := by rw [abs_lt] at hy; nlinarith
    have hdiv : 1 ≤ 1 / (1 - y ^ 2) := one_le_one_div hpos (sub_le_self 1 (sq_nonneg y))
    linarith [neg_div (1 - y ^ 2) (1 : ℝ)]
  · rw [bump1D_of_one_le_abs (not_lt.mp hy)]; exact (Real.exp_pos (-1)).le

private lemma bump1D_eq_expNegInvGlue : bump1D = fun y ↦ expNegInvGlue (1 - y ^ 2) := by
  ext y; unfold bump1D expNegInvGlue; split_ifs with hy hle
  · exfalso; rw [abs_lt] at hy; nlinarith
  · rw [neg_div, one_div]
  · rfl
  · exfalso; have hsq : 1 ≤ y ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (not_lt.mp hy)
    linarith

/-- `bump1D` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_bump1D : Continuous bump1D := by
  rw [bump1D_eq_expNegInvGlue]
  exact (expNegInvGlue.contDiff (n := 1)).continuous.comp (by fun_prop)

/-- `bump1D` has compact support contained in `[-1, 1]`. -/
theorem hasCompactSupport_bump1D : HasCompactSupport bump1D := by
  refine HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc
    fun y hy ↦ bump1D_of_one_le_abs ?_
  rw [Set.mem_Icc, ← abs_le] at hy; exact le_of_lt (not_le.mp hy)

/-- `bump1D` is Lebesgue integrable on `ℝ`. -/
theorem integrable_bump1D : Integrable bump1D volume :=
  continuous_bump1D.integrable_of_hasCompactSupport hasCompactSupport_bump1D

/-- The one-dimensional bump integral `∫ y, bump1D y`, whose reciprocal is `bumpNormConst`. -/
def bumpIntegral1D : ℝ := ∫ y : ℝ, bump1D y

theorem bumpIntegral1D_def : bumpIntegral1D = ∫ y : ℝ, bump1D y := by rfl

/-- `bumpIntegral1D` equals the set integral of `exp (-1 / (1 - y ^ 2))` over `(-1, 1)`. -/
theorem bumpIntegral1D_eq_setIntegral :
    bumpIntegral1D = ∫ y in Set.Ioo (-1 : ℝ) 1, Real.exp (-1 / (1 - y ^ 2)) := by
  rw [bumpIntegral1D_def, ← MeasureTheory.setIntegral_support, support_bump1D]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦
    bump1D_of_abs_lt_one (abs_lt.mpr hy)

/-- `bumpIntegral1D` equals the interval integral `∫ y in (-1)..1, exp (-1 / (1 - y ^ 2))`. -/
theorem bumpIntegral1D_eq_intervalIntegral :
    bumpIntegral1D = ∫ y in (-1 : ℝ)..1, Real.exp (-1 / (1 - y ^ 2)) := by
  rw [bumpIntegral1D_eq_setIntegral, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- The normalization integral `bumpIntegral1D` is strictly positive. -/
theorem bumpIntegral1D_pos : 0 < bumpIntegral1D :=
  continuous_bump1D.integral_pos_of_hasCompactSupport_nonneg_ne_zero hasCompactSupport_bump1D
    bump1D_nonneg (x := 0) (by simp)

/-- Strict upper bound `bumpIntegral1D < 2 * exp (-1)`. -/
theorem bumpIntegral1D_lt_two_mul_exp_neg_one : bumpIntegral1D < 2 * Real.exp (-1) := by
  have hdiff_pos : 0 < ∫ y in Set.Ioo (-1 : ℝ) 1, (Real.exp (-1) - bump1D y) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆
          Function.support (fun y ↦ Real.exp (-1) - bump1D y) ∩ Set.Ioo (-1 : ℝ) 1 := by
        intro y hy
        refine ⟨?_, by linarith [hy.1], hy.2⟩
        rw [Function.mem_support, sub_ne_zero]
        have habs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
        rw [bump1D_of_abs_lt_one habs]
        refine ne_of_gt (Real.exp_lt_exp.mpr ?_)
        have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy.1
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hlt : 1 < 1 / (1 - y ^ 2) := (one_lt_div hpos).mpr (by linarith)
        linarith [neg_div (1 - y ^ 2) (1 : ℝ)]
      have hvol : (0 : ENNReal) < volume (Set.Ioo (0 : ℝ) 1) := by simp
      exact hvol.trans_le (MeasureTheory.measure_mono hsub)
    · exact Filter.Eventually.of_forall fun y ↦ sub_nonneg.mpr (bump1D_le_exp_neg_one y)
    · exact (integrableOn_const (by simp)).sub integrable_bump1D.integrableOn
  have hconst : ∫ _y in Set.Ioo (-1 : ℝ) 1, Real.exp (-1) = 2 * Real.exp (-1) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo]; norm_num
  have hbump : ∫ y in Set.Ioo (-1 : ℝ) 1, bump1D y = bumpIntegral1D := by
    rw [bumpIntegral1D_def, ← support_bump1D, MeasureTheory.setIntegral_support]
  rw [MeasureTheory.integral_sub (integrableOn_const (by simp)) integrable_bump1D.integrableOn,
    hconst, hbump, sub_pos] at hdiff_pos
  exact hdiff_pos

/-- The bump normalization constant `η = bumpIntegral1D⁻¹`. -/
def bumpNormConst : ℝ := bumpIntegral1D⁻¹

theorem bumpNormConst_def : bumpNormConst = bumpIntegral1D⁻¹ := by rfl

/-- `bumpNormConst` is strictly positive. -/
theorem bumpNormConst_pos : 0 < bumpNormConst := inv_pos.mpr bumpIntegral1D_pos

@[simp, grind =] theorem bumpNormConst_mul_bumpIntegral1D : bumpNormConst * bumpIntegral1D = 1 :=
  inv_mul_cancel₀ bumpIntegral1D_pos.ne'

@[simp, grind =] theorem bumpIntegral1D_mul_bumpNormConst : bumpIntegral1D * bumpNormConst = 1 :=
  mul_inv_cancel₀ bumpIntegral1D_pos.ne'

/-- Lower bound `1 / 2 < bumpNormConst / exp 1` derived from `bumpIntegral1D < 2 * exp (-1)`. -/
theorem one_div_two_lt_bumpNormConst_div_exp_one : (1 / 2 : ℝ) < bumpNormConst / Real.exp 1 := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_mul : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlt := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right bumpIntegral1D_lt_two_mul_exp_neg_one hexp) bumpNormConst_pos
  have h1 : bumpNormConst * (bumpIntegral1D * Real.exp 1) = Real.exp 1 := by
    rw [← mul_assoc, bumpNormConst_mul_bumpIntegral1D, one_mul]
  have h2 : bumpNormConst * (2 * Real.exp (-1) * Real.exp 1) = 2 * bumpNormConst := by
    calc bumpNormConst * (2 * Real.exp (-1) * Real.exp 1)
        = 2 * bumpNormConst * (Real.exp (-1) * Real.exp 1) := by ring
      _ = 2 * bumpNormConst := by rw [hexp_mul, mul_one]
  rw [div_lt_div_iff₀ (by norm_num) hexp]; linarith

/-! ### One-dimensional scaled mollified delta -/

/-- The one-dimensional scaled mollified Dirac delta `δ̂_λ(y) = η λ bump1D(λ y)`. -/
def mollifiedDelta1D (lam : ℝ) (y : ℝ) : ℝ := bumpNormConst * lam * bump1D (lam * y)

theorem mollifiedDelta1D_def (lam y : ℝ) :
    mollifiedDelta1D lam y = bumpNormConst * lam * bump1D (lam * y) := by rfl

/-- Explicit piecewise formula for `mollifiedDelta1D` when `0 < lam`. -/
theorem mollifiedDelta1D_eq_ite {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    mollifiedDelta1D lam y =
      if y ∈ Set.Ioo (-1 / lam) (1 / lam) then
        bumpNormConst * lam * Real.exp (-1 / (1 - lam ^ 2 * y ^ 2))
      else 0 := by
  have hmem : (|lam * y| < 1) ↔ y ∈ Set.Ioo (-1 / lam) (1 / lam) := by
    rw [abs_mul, abs_of_pos hlam, mul_comm, ← lt_div_iff₀ hlam, abs_lt, Set.mem_Ioo, neg_div]
  by_cases hy : y ∈ Set.Ioo (-1 / lam) (1 / lam)
  · rw [mollifiedDelta1D_def, bump1D_of_abs_lt_one (hmem.mpr hy), mul_pow]; split_ifs; rfl
  · rw [mollifiedDelta1D_def, bump1D_of_one_le_abs (not_lt.mp (mt hmem.mp hy)), mul_zero]
    split_ifs; rfl

/-- `mollifiedDelta1D lam` is nonnegative for `0 < lam`. -/
theorem mollifiedDelta1D_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ mollifiedDelta1D lam y :=
  mul_nonneg (mul_nonneg bumpNormConst_pos.le hlam.le) (bump1D_nonneg (lam * y))

/-- For `0 < lam`, the support of `mollifiedDelta1D lam` is `(-1 / lam, 1 / lam)`. -/
theorem support_mollifiedDelta1D {lam : ℝ} (hlam : 0 < lam) :
    Function.support (mollifiedDelta1D lam) = Set.Ioo (-1 / lam) (1 / lam) := by
  ext y; rw [Function.mem_support, mollifiedDelta1D_eq_ite hlam]; split_ifs with hy
  · exact iff_of_true (mul_pos (mul_pos bumpNormConst_pos hlam) (Real.exp_pos _)).ne' hy
  · exact iff_of_false (fun h ↦ h rfl) hy

/-- `mollifiedDelta1D lam` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_mollifiedDelta1D (lam : ℝ) : Continuous (mollifiedDelta1D lam) := by
  unfold mollifiedDelta1D; fun_prop

/-- Pointwise upper bound `mollifiedDelta1D lam y ≤ bumpNormConst * lam / exp 1` for `0 < lam`. -/
theorem mollifiedDelta1D_le {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    mollifiedDelta1D lam y ≤ bumpNormConst * lam / Real.exp 1 := by
  rw [mollifiedDelta1D_def, div_eq_mul_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (bump1D_le_exp_neg_one (lam * y))
    (mul_nonneg bumpNormConst_pos.le hlam.le)

/-- `mollifiedDelta1D lam` is Lebesgue integrable on `ℝ` for `0 < lam`. -/
theorem integrable_mollifiedDelta1D {lam : ℝ} (hlam : 0 < lam) :
    Integrable (mollifiedDelta1D lam) volume :=
  (integrable_bump1D.comp_mul_left' hlam.ne').const_mul (bumpNormConst * lam)

/-- `mollifiedDelta1D lam` integrates to `1` over `ℝ` for `0 < lam`. -/
theorem integral_mollifiedDelta1D {lam : ℝ} (hlam : 0 < lam) :
    ∫ y : ℝ, mollifiedDelta1D lam y = 1 := by
  rw [show mollifiedDelta1D lam = fun y ↦ (bumpNormConst * lam) * bump1D (lam * y) from rfl,
    MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hlam), ← bumpIntegral1D_def]
  calc bumpNormConst * lam * (lam⁻¹ * bumpIntegral1D)
      = (lam * lam⁻¹) * (bumpNormConst * bumpIntegral1D) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hlam.ne', one_mul, bumpNormConst_mul_bumpIntegral1D]

/-- Translated unit-integral identity `∫ y, mollifiedDelta1D lam (y - y₀) = 1` for `0 < lam`. -/
theorem integral_mollifiedDelta1D_sub {lam : ℝ} (hlam : 0 < lam) (y₀ : ℝ) :
    ∫ y : ℝ, mollifiedDelta1D lam (y - y₀) = 1 := by
  rw [integral_sub_right_eq_self, integral_mollifiedDelta1D hlam]

/-- `mollifiedDelta1D lam` integrates to `1` over its open support `(-1 / lam, 1 / lam)`. -/
theorem setIntegral_Ioo_mollifiedDelta1D {lam : ℝ} (hlam : 0 < lam) :
    ∫ y in Set.Ioo (-1 / lam) (1 / lam), mollifiedDelta1D lam y = 1 := by
  rw [← support_mollifiedDelta1D hlam, MeasureTheory.setIntegral_support,
    integral_mollifiedDelta1D hlam]

/-! ### `(n + 1)`-dimensional mollified delta on `EuclideanSpace ℝ (Fin (n + 1))` -/

/-- The `(n + 1)`-dimensional tensor-product mollified Dirac delta on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def mollifiedDelta {n : ℕ} (lam : ℝ) (γ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∏ k : Fin (n + 1), mollifiedDelta1D lam (γ k)

theorem mollifiedDelta_def {n : ℕ} (lam : ℝ) (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedDelta lam γ = ∏ k : Fin (n + 1), mollifiedDelta1D lam (γ k) := by rfl

/-- Exact piecewise formula for the `(n + 1)`-dimensional mollified delta when `0 < lam`. -/
theorem mollifiedDelta_eq_ite {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedDelta lam γ =
      if ∀ k : Fin (n + 1), γ k ∈ Set.Ioo (-1 / lam) (1 / lam) then
        (bumpNormConst * lam) ^ (n + 1) *
          ∏ k : Fin (n + 1), Real.exp (-1 / (1 - lam ^ 2 * (γ k) ^ 2))
      else 0 := by
  rw [mollifiedDelta_def]; split_ifs with h
  · have hcoord : ∀ k : Fin (n + 1), mollifiedDelta1D lam (γ k) =
        (bumpNormConst * lam) * Real.exp (-1 / (1 - lam ^ 2 * (γ k) ^ 2)) := fun k ↦ by
      rw [mollifiedDelta1D_eq_ite hlam]; split_ifs with hk; exacts [rfl, absurd (h k) hk]
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← mul_pow]
  · push Not at h; obtain ⟨k₀, hk₀⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rw [mollifiedDelta1D_eq_ite hlam]; split_ifs with hk; exacts [absurd hk hk₀, rfl]

/-- `mollifiedDelta lam` is nonnegative everywhere for `0 < lam`. -/
theorem mollifiedDelta_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ mollifiedDelta lam γ :=
  Finset.prod_nonneg fun k _ ↦ mollifiedDelta1D_nonneg hlam (γ k)

/-- `mollifiedDelta lam` is continuous on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[fun_prop] theorem continuous_mollifiedDelta {n : ℕ} (lam : ℝ) :
    Continuous (mollifiedDelta (n := n) lam) := by
  have hcoord : ∀ k : Fin (n + 1),
      Continuous (fun γ : EuclideanSpace ℝ (Fin (n + 1)) ↦ mollifiedDelta1D lam (γ k)) :=
    fun k ↦ (continuous_mollifiedDelta1D lam).comp (PiLp.continuous_apply 2 _ k)
  unfold mollifiedDelta; fun_prop

/-- `mollifiedDelta lam` is Borel measurable on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[fun_prop] theorem measurable_mollifiedDelta {n : ℕ} (lam : ℝ) :
    Measurable (mollifiedDelta (n := n) lam) := (continuous_mollifiedDelta lam).measurable

/-- Pointwise upper bound `mollifiedDelta lam γ ≤ (bumpNormConst * lam / exp 1) ^ (n + 1)`. -/
theorem mollifiedDelta_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedDelta lam γ ≤ (bumpNormConst * lam / Real.exp 1) ^ (n + 1) := by
  rw [mollifiedDelta_def]
  calc ∏ k : Fin (n + 1), mollifiedDelta1D lam (γ k)
      ≤ ∏ _k : Fin (n + 1), (bumpNormConst * lam / Real.exp 1) :=
        Finset.prod_le_prod₀ (fun k _ ↦ mollifiedDelta1D_nonneg hlam (γ k))
          (fun k _ ↦ mollifiedDelta1D_le hlam (γ k))
    _ = (bumpNormConst * lam / Real.exp 1) ^ (n + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The open cube of side length `2 / lam` centered at `γ₀` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def mollifiedSupportCube {n : ℕ} (lam : ℝ)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {γ | ∀ k : Fin (n + 1), γ k ∈ Set.Ioo (γ₀ k - 1 / lam) (γ₀ k + 1 / lam)}

theorem mollifiedSupportCube_def {n : ℕ} (lam : ℝ) (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedSupportCube lam γ₀ =
      {γ | ∀ k : Fin (n + 1), γ k ∈ Set.Ioo (γ₀ k - 1 / lam) (γ₀ k + 1 / lam)} := by rfl

@[simp, grind =] theorem mem_mollifiedSupportCube_iff {n : ℕ} {lam : ℝ}
    {γ γ₀ : EuclideanSpace ℝ (Fin (n + 1))} :
    γ ∈ mollifiedSupportCube lam γ₀ ↔
      ∀ k : Fin (n + 1), γ k ∈ Set.Ioo (γ₀ k - 1 / lam) (γ₀ k + 1 / lam) := by rfl

/-- For `0 < lam`, the center `γ₀` belongs to `mollifiedSupportCube lam γ₀`. -/
theorem mem_mollifiedSupportCube_self {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) : γ₀ ∈ mollifiedSupportCube lam γ₀ := by
  intro k; have hpos : 0 < 1 / lam := one_div_pos.mpr hlam; exact ⟨by linarith, by linarith⟩

/-- `mollifiedSupportCube lam γ₀` is an open subset of `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isOpen_mollifiedSupportCube {n : ℕ} (lam : ℝ)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) : IsOpen (mollifiedSupportCube lam γ₀) := by
  have heq : mollifiedSupportCube lam γ₀ =
      ⋂ k : Fin (n + 1), (fun γ : EuclideanSpace ℝ (Fin (n + 1)) ↦ γ k) ⁻¹'
        Set.Ioo (γ₀ k - 1 / lam) (γ₀ k + 1 / lam) := by ext γ; simp
  rw [heq]; exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)

private lemma norm_sub_le_of_forall_abs_sub_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (h : ∀ k : Fin (n + 1), |u k - v k| ≤ r) :
    ‖u - v‖ ≤ Real.sqrt (n + 1 : ℝ) * r := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ k : Fin (n + 1), ‖(u - v) k‖ ^ 2 ≤ (Real.sqrt (n + 1 : ℝ) * r) ^ 2 := by
    calc ∑ k : Fin (n + 1), ‖(u - v) k‖ ^ 2
        ≤ ∑ _k : Fin (n + 1), r ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hr]; exact h k)
      _ = (n + 1 : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      _ = (Real.sqrt (n + 1 : ℝ) * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Any point `γ` in `mollifiedSupportCube lam γ₀` satisfies
`‖γ₀ - γ‖ ≤ Real.sqrt (n + 1) / lam` when `0 < lam`. -/
theorem norm_sub_le_of_mem_mollifiedSupportCube {n : ℕ} {lam : ℝ}
    {γ γ₀ : EuclideanSpace ℝ (Fin (n + 1))} (hlam : 0 < lam)
    (h : γ ∈ mollifiedSupportCube lam γ₀) : ‖γ₀ - γ‖ ≤ Real.sqrt (n + 1 : ℝ) / lam := by
  rw [div_eq_mul_one_div]
  refine norm_sub_le_of_forall_abs_sub_le (one_div_nonneg.mpr hlam.le) fun k ↦ ?_
  have hk := h k; exact abs_sub_le_iff.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- `mollifiedSupportCube lam γ₀` is metrically bounded when `0 < lam`. -/
theorem isBounded_mollifiedSupportCube {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    Bornology.IsBounded (mollifiedSupportCube lam γ₀) := by
  refine (Metric.isBounded_closedBall (x := γ₀) (r := Real.sqrt (n + 1 : ℝ) / lam)).subset ?_
  intro γ hγ; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact norm_sub_le_of_mem_mollifiedSupportCube hlam hγ

/-- For `0 < lam`, the support of `γ ↦ mollifiedDelta lam (γ - γ₀)` is
`mollifiedSupportCube lam γ₀`. -/
theorem support_mollifiedDelta_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    Function.support (fun γ ↦ mollifiedDelta lam (γ - γ₀)) = mollifiedSupportCube lam γ₀ := by
  ext γ
  rw [Function.mem_support, mollifiedDelta_def, Finset.prod_ne_zero_iff,
    mem_mollifiedSupportCube_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk : (γ - γ₀) k ∈ Function.support (mollifiedDelta1D lam) := h k (Finset.mem_univ k)
    rw [support_mollifiedDelta1D hlam, Set.mem_Ioo, PiLp.sub_apply] at hk
    exact ⟨by linarith [hk.1, neg_div lam (1 : ℝ)], by linarith [hk.2]⟩
  · have hk := h k
    have hmem : (γ - γ₀) k ∈ Set.Ioo (-1 / lam) (1 / lam) := by
      rw [Set.mem_Ioo, PiLp.sub_apply]
      exact ⟨by linarith [hk.1, neg_div lam (1 : ℝ)], by linarith [hk.2]⟩
    rwa [← support_mollifiedDelta1D hlam, Function.mem_support] at hmem

/-- For `0 < lam`, the support of `mollifiedDelta lam` is `mollifiedSupportCube lam 0`. -/
theorem support_mollifiedDelta {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Function.support (mollifiedDelta (n := n) lam) = mollifiedSupportCube lam 0 := by
  simpa using support_mollifiedDelta_sub hlam (0 : EuclideanSpace ℝ (Fin (n + 1)))

/-- Outside `mollifiedSupportCube lam γ₀`, `mollifiedDelta lam (γ - γ₀)` vanishes. -/
theorem mollifiedDelta_sub_eq_zero_of_not_mem {n : ℕ} {lam : ℝ}
    {γ γ₀ : EuclideanSpace ℝ (Fin (n + 1))} (hlam : 0 < lam)
    (h : γ ∉ mollifiedSupportCube lam γ₀) : mollifiedDelta lam (γ - γ₀) = 0 := by
  rwa [← support_mollifiedDelta_sub hlam γ₀, Function.notMem_support] at h

/-- `γ ↦ mollifiedDelta lam (γ - γ₀)` has compact support when `0 < lam`. -/
theorem hasCompactSupport_mollifiedDelta_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    HasCompactSupport (fun γ ↦ mollifiedDelta lam (γ - γ₀)) := by
  refine HasCompactSupport.intro (isCompact_closedBall γ₀ (Real.sqrt (n + 1 : ℝ) / lam))
    fun γ hγ ↦ mollifiedDelta_sub_eq_zero_of_not_mem hlam fun hm ↦ hγ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact norm_sub_le_of_mem_mollifiedSupportCube hlam hm

/-- `mollifiedDelta lam` has compact support when `0 < lam`. -/
theorem hasCompactSupport_mollifiedDelta {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    HasCompactSupport (mollifiedDelta (n := n) lam) := by
  simpa using hasCompactSupport_mollifiedDelta_sub hlam (0 : EuclideanSpace ℝ (Fin (n + 1)))

/-- `γ ↦ mollifiedDelta lam (γ - γ₀)` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin (n + 1))` when `0 < lam`. -/
theorem integrable_mollifiedDelta_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun γ ↦ mollifiedDelta lam (γ - γ₀)) volume :=
  ((continuous_mollifiedDelta lam).comp (continuous_sub_right γ₀)).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifiedDelta_sub hlam γ₀)

/-- `mollifiedDelta lam` is Lebesgue integrable on `EuclideanSpace ℝ (Fin (n + 1))`
when `0 < lam`. -/
theorem integrable_mollifiedDelta {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Integrable (mollifiedDelta (n := n) lam) volume := by
  simpa using integrable_mollifiedDelta_sub hlam (0 : EuclideanSpace ℝ (Fin (n + 1)))

/-- `γ ↦ mollifiedDelta lam (γ - γ₀)` is Lebesgue integrable on every subset `Υlam` when
`0 < lam`. -/
theorem integrableOn_mollifiedDelta_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IntegrableOn (fun γ ↦ mollifiedDelta lam (γ - γ₀)) Υlam volume :=
  (integrable_mollifiedDelta_sub hlam γ₀).integrableOn

/-- Unit-mass identity `∫ γ, mollifiedDelta lam γ = 1` on `EuclideanSpace ℝ (Fin (n + 1))`
for `0 < lam`. -/
theorem integral_mollifiedDelta {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ∫ γ : EuclideanSpace ℝ (Fin (n + 1)), mollifiedDelta lam γ = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding]
  change ∫ x : Fin (n + 1) → ℝ, ∏ k : Fin (n + 1), mollifiedDelta1D lam (x k) = 1
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin (n + 1)) (y : ℝ) ↦ mollifiedDelta1D lam y)]
  simp [integral_mollifiedDelta1D hlam]

/-- Translated unit-mass identity `∫ γ, mollifiedDelta lam (γ - γ₀) = 1` on
`EuclideanSpace ℝ (Fin (n + 1))` for `0 < lam`. -/
theorem integral_mollifiedDelta_sub {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ γ : EuclideanSpace ℝ (Fin (n + 1)), mollifiedDelta lam (γ - γ₀) = 1 := by
  rw [integral_sub_right_eq_self, integral_mollifiedDelta hlam]

/-! ### `λ`-expanded parameter sets -/

/-- Predicate expressing that `Υlam` contains the open support cube
`mollifiedSupportCube lam γ₀` around every parameter `γ₀ ∈ Υ`. -/
def IsLambdaExpansion {n : ℕ} (lam : ℝ)
    (Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∀ γ₀ ∈ Υ, mollifiedSupportCube lam γ₀ ⊆ Υlam

theorem isLambdaExpansion_def {n : ℕ} (lam : ℝ)
    (Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLambdaExpansion lam Υ Υlam = ∀ γ₀ ∈ Υ, mollifiedSupportCube lam γ₀ ⊆ Υlam := by rfl

@[grind =] theorem isLambdaExpansion_iff {n : ℕ} {lam : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsLambdaExpansion lam Υ Υlam ↔ ∀ γ₀ ∈ Υ, mollifiedSupportCube lam γ₀ ⊆ Υlam := by rfl

/-- Any `λ`-expansion `Υlam` of `Υ` with `0 < lam` contains `Υ`. -/
theorem IsLambdaExpansion.subset {n : ℕ} {lam : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hExp : IsLambdaExpansion lam Υ Υlam) (hlam : 0 < lam) : Υ ⊆ Υlam :=
  fun γ₀ hγ₀ ↦ hExp γ₀ hγ₀ (mem_mollifiedSupportCube_self hlam γ₀)

/-- Over any `λ`-expansion `Υlam` of `Υ` with `0 < lam`, the shifted mollified delta centered at
any `γ₀ ∈ Υ` integrates to `1`. -/
theorem IsLambdaExpansion.setIntegral_mollifiedDelta_sub {n : ℕ} {lam : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hExp : IsLambdaExpansion lam Υ Υlam) (hlam : 0 < lam)
    {γ₀ : EuclideanSpace ℝ (Fin (n + 1))} (hγ₀ : γ₀ ∈ Υ) :
    ∫ γ in Υlam, mollifiedDelta lam (γ - γ₀) = 1 := by
  have hsub : mollifiedSupportCube lam γ₀ ⊆ Υlam := hExp γ₀ hγ₀
  rw [← MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (Set.subset_univ Υlam)]
  · rw [MeasureTheory.setIntegral_univ, integral_mollifiedDelta_sub hlam γ₀]
  · intro γ hγ; exact mollifiedDelta_sub_eq_zero_of_not_mem hlam fun hm ↦ hγ.2 (hsub hm)

/-- Canonical closed-cube Minkowski `λ`-expansion of `Υ`, consisting of all parameters within
coordinatewise distance `1 / lam` of `Υ`. -/
def lambdaExpandedSet {n : ℕ} (lam : ℝ)
    (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {γ | ∃ γ₀ ∈ Υ, ∀ k : Fin (n + 1), |γ k - γ₀ k| ≤ 1 / lam}

theorem lambdaExpandedSet_def {n : ℕ} (lam : ℝ)
    (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    lambdaExpandedSet lam Υ =
      {γ | ∃ γ₀ ∈ Υ, ∀ k : Fin (n + 1), |γ k - γ₀ k| ≤ 1 / lam} := by rfl

@[simp, grind =] theorem mem_lambdaExpandedSet_iff {n : ℕ} {lam : ℝ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {γ : EuclideanSpace ℝ (Fin (n + 1))} :
    γ ∈ lambdaExpandedSet lam Υ ↔
      ∃ γ₀ ∈ Υ, ∀ k : Fin (n + 1), |γ k - γ₀ k| ≤ 1 / lam := by rfl

/-- `lambdaExpandedSet lam Υ` satisfies `IsLambdaExpansion lam Υ`. -/
theorem isLambdaExpansion_lambdaExpandedSet {n : ℕ} {lam : ℝ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsLambdaExpansion lam Υ (lambdaExpandedSet lam Υ) := by
  intro γ₀ hγ₀ γ hγ; refine ⟨γ₀, hγ₀, fun k ↦ ?_⟩
  have hk := hγ k; exact abs_sub_le_iff.mpr ⟨by linarith [hk.2], by linarith [hk.1]⟩

/-- For `0 < lam`, `Υ` is contained in `lambdaExpandedSet lam Υ`. -/
theorem subset_lambdaExpandedSet {n : ℕ} {lam : ℝ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hlam : 0 < lam) :
    Υ ⊆ lambdaExpandedSet lam Υ :=
  isLambdaExpansion_lambdaExpandedSet.subset hlam

/-- Over `lambdaExpandedSet lam Υ` with `0 < lam`, the shifted mollified delta centered at any
`γ₀ ∈ Υ` integrates to `1`. -/
theorem setIntegral_lambdaExpandedSet_mollifiedDelta_sub {n : ℕ} {lam : ℝ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hlam : 0 < lam)
    {γ₀ : EuclideanSpace ℝ (Fin (n + 1))} (hγ₀ : γ₀ ∈ Υ) :
    ∫ γ in lambdaExpandedSet lam Υ, mollifiedDelta lam (γ - γ₀) = 1 :=
  isLambdaExpansion_lambdaExpandedSet.setIntegral_mollifiedDelta_sub hlam hγ₀

/-- If `Υ` is bounded and `0 < lam`, then `lambdaExpandedSet lam Υ` is bounded. -/
theorem isBounded_lambdaExpandedSet {n : ℕ} {lam : ℝ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hlam : 0 < lam)
    (hΥ : Bornology.IsBounded Υ) : Bornology.IsBounded (lambdaExpandedSet lam Υ) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hΥ
  refine (Metric.isBounded_closedBall
    (x := 0) (r := Real.sqrt (n + 1 : ℝ) * (1 / lam) + R)).subset ?_
  rintro γ ⟨γ₀, hγ₀, hcoord⟩
  have hγ₀_norm : ‖γ₀‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hγ₀
  have hdiff : ‖γ - γ₀‖ ≤ Real.sqrt (n + 1 : ℝ) * (1 / lam) :=
    norm_sub_le_of_forall_abs_sub_le (one_div_nonneg.mpr hlam.le) hcoord
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖γ‖ = ‖(γ - γ₀) + γ₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖γ - γ₀‖ + ‖γ₀‖ := norm_add_le _ _
    _ ≤ Real.sqrt (n + 1 : ℝ) * (1 / lam) + R := add_le_add hdiff hγ₀_norm

/-- Axis-aligned closed rectangular box `∏ k, [α k, β k]` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def boxSet {n : ℕ} (α β : Fin (n + 1) → ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {γ | ∀ k : Fin (n + 1), γ k ∈ Set.Icc (α k) (β k)}

theorem boxSet_def {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    boxSet α β = {γ | ∀ k : Fin (n + 1), γ k ∈ Set.Icc (α k) (β k)} := by rfl

@[simp, grind =] theorem mem_boxSet_iff {n : ℕ} {α β : Fin (n + 1) → ℝ}
    {γ : EuclideanSpace ℝ (Fin (n + 1))} :
    γ ∈ boxSet α β ↔ ∀ k : Fin (n + 1), γ k ∈ Set.Icc (α k) (β k) := by rfl

/-- Every rectangular box `boxSet α β` is closed in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isClosed_boxSet {n : ℕ} (α β : Fin (n + 1) → ℝ) : IsClosed (boxSet α β) := by
  have heq : boxSet α β =
      ⋂ k : Fin (n + 1), (fun γ : EuclideanSpace ℝ (Fin (n + 1)) ↦ γ k) ⁻¹'
        Set.Icc (α k) (β k) := by ext γ; simp
  rw [heq]; exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ k)

/-- Every rectangular box `boxSet α β` is bounded in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isBounded_boxSet {n : ℕ} (α β : Fin (n + 1) → ℝ) : Bornology.IsBounded (boxSet α β) := by
  let M : ℝ := ∑ k : Fin (n + 1), (|α k| + |β k|)
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ by positivity
  refine (Metric.isBounded_closedBall (x := 0) (r := Real.sqrt (n + 1 : ℝ) * M)).subset ?_
  intro γ hγ; rw [Metric.mem_closedBall, dist_zero_right]
  simpa using norm_sub_le_of_forall_abs_sub_le hM (u := γ) (v := 0) fun k ↦ by
    have hk := hγ k
    have hle : |γ k| ≤ |α k| + |β k| := abs_le.mpr
      ⟨by linarith [neg_abs_le (α k), abs_nonneg (β k), hk.1],
       by linarith [abs_nonneg (α k), le_abs_self (β k), hk.2]⟩
    have hsum : |α k| + |β k| ≤ M :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ |α i| + |β i|)
        (fun i _ ↦ by positivity) (Finset.mem_univ k)
    simpa using hle.trans hsum

/-- Rectangular-box formula for `lambdaExpandedSet`: expanding `∏ k, [α k, β k]` by `lam > 0`
when `α k ≤ β k` yields `∏ k, [α k - 1 / lam, β k + 1 / lam]`. -/
theorem lambdaExpandedSet_boxSet {n : ℕ} {lam : ℝ} {α β : Fin (n + 1) → ℝ}
    (hlam : 0 < lam) (hαβ : ∀ k : Fin (n + 1), α k ≤ β k) :
    lambdaExpandedSet lam (boxSet α β) =
      boxSet (fun k ↦ α k - 1 / lam) (fun k ↦ β k + 1 / lam) := by
  have hpos : 0 < 1 / lam := one_div_pos.mpr hlam
  ext γ; simp only [mem_lambdaExpandedSet_iff, mem_boxSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨γ₀, hγ₀, hdist⟩ k
    have hk₀ := hγ₀ k; have hk := abs_sub_le_iff.mp (hdist k)
    exact ⟨by linarith [hk₀.1, hk.2], by linarith [hk₀.2, hk.1]⟩
  · intro hγ
    refine ⟨WithLp.toLp 2 (fun k ↦ max (α k) (min (β k) (γ k))),
      fun k ↦ ⟨le_max_left _ _, max_le (hαβ k) (min_le_left _ _)⟩, fun k ↦ ?_⟩
    change |γ k - max (α k) (min (β k) (γ k))| ≤ 1 / lam
    have hk := hγ k; refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hmin : γ k - 1 / lam ≤ min (β k) (γ k) := le_min (by linarith [hk.2]) (by linarith)
      linarith [le_max_right (α k) (min (β k) (γ k))]
    · have hmax : max (α k) (min (β k) (γ k)) ≤ γ k + 1 / lam :=
        max_le (by linarith [hk.1]) (by linarith [min_le_right (β k) (γ k)])
      linarith

end

end Papers.arxiv_2303_16251

end
