module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Oscillatory Inner Product, Shift Reduction, and Polynomial-Trigonometric Span

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the $L^2([-1, 1])$ inner product `oscInner`
and its bridge to Mathlib's Hilbert space `oscL2`, the trigonometric frequency-shift reduction
(including the strict bound away from odd multiples of $\pi$ and sharpness at $\omega = \pi$),
polynomial-trigonometric evaluation `oscPolyTrig` and its linear independence on `[-1, 1]` for
every nonzero frequency `ω`, the finite-dimensional subspace `oscTrigSpan ω N` with explicit
Legendre-trigonometric and monomial-trigonometric bases and its isometric embedding into `oscL2`,
and the classical Legendre derivative expansion.

## Main declarations (in `namespace Papers.«arxiv-2301.07538»`)

* `oscInner`, `oscInner_self_eq_zero_iff`, `oscInner_self_pos_of_ne_zero`,
  `oscInner_eq_zero_of_even_odd`.
* `exists_int_shift_abs_le_pi`, `exists_int_shift_abs_lt_pi`, `not_exists_int_shift_abs_lt_pi_pi`,
  `oscShiftSinEnv`, `oscShiftCosEnv`, `oscShift_eq`.
* `oscPolyTrig`, `oscPolyTrig_eq_zero_on_Icc_iff`, `oscInner_oscPolyTrig_self_pos`,
  `oscTrigSpan`, `mem_oscTrigSpan_iff`, `legendreTrigFun`, `legendreTrigBasis`,
  `monomialTrigFun`, `monomialTrigBasis`, `finrank_oscTrigSpan`, `sum_fin_two_mul`.
* `derivative_legendre_eq_sum`, `derivative_legendre_eq_sum_odd`, `sum_legendre_deriv_weights`.
* `oscL2`, `memLp_oscL2_of_continuousOn`, `toOscL2`, `coeFn_toOscL2`,
  `oscInner_eq_inner_toOscL2`, `oscTrigSpanToOscL2`, `inner_oscTrigSpanToOscL2`,
  `oscTrigSpanToOscL2_injective`.

## Source correspondence

Corresponds to Section 2 (preliminaries) and Section 3 (Legendre derivative expansions) of
Rockford Sison, "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal
Functions", arXiv:2301.07538v1 (`osc_int.tex`):
* Section 2 frequency shift $\omega = 2\pi k + \varepsilon$ and Eq. (2.1):
  `exists_int_shift_abs_le_pi`, `exists_int_shift_abs_lt_pi`, `not_exists_int_shift_abs_lt_pi_pi`,
  `oscShiftSinEnv`, `oscShiftCosEnv`, `oscShift_eq`.
* Eq. (2.2): `oscInner`, `oscL2`, `oscInner_eq_inner_toOscL2`.
* Span $\{x^k \sin(\omega x), x^k \cos(\omega x)\}_{k=0}^N$ and Legendre basis:
  `oscTrigSpan`, `legendreTrigBasis`, `monomialTrigBasis`, `oscTrigSpanToOscL2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open MeasureTheory Set Filter Polynomial
open scoped Real BigOperators Polynomial InnerProductSpace

section InnerProduct

/-- The $L^2([-1, 1])$ inner product $\langle f, g \rangle = \int_{-1}^1 f(x) g(x)\, dx$. -/
def oscInner (f g : ℝ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, f x * g x

lemma oscInner_def (f g : ℝ → ℝ) : oscInner f g = ∫ x in (-1 : ℝ)..1, f x * g x := by rfl

@[simp, grind =]
theorem oscInner_zero_left (g : ℝ → ℝ) : oscInner (fun _ ↦ 0) g = 0 := by simp [oscInner_def]

@[simp, grind =]
theorem oscInner_zero_right (f : ℝ → ℝ) : oscInner f (fun _ ↦ 0) = 0 := by simp [oscInner_def]

/-- Symmetry of `oscInner`. -/
theorem oscInner_comm (f g : ℝ → ℝ) : oscInner f g = oscInner g f := by
  simp only [oscInner_def, mul_comm]

/-- Left additivity of `oscInner` on interval-integrable functions. -/
theorem oscInner_add_left {f₁ f₂ g : ℝ → ℝ}
    (h₁ : IntervalIntegrable (fun x ↦ f₁ x * g x) volume (-1) 1)
    (h₂ : IntervalIntegrable (fun x ↦ f₂ x * g x) volume (-1) 1) :
    oscInner (fun x ↦ f₁ x + f₂ x) g = oscInner f₁ g + oscInner f₂ g := by
  simp only [oscInner_def, add_mul]; exact intervalIntegral.integral_add h₁ h₂

/-- Right additivity of `oscInner` on interval-integrable functions. -/
theorem oscInner_add_right {f g₁ g₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable (fun x ↦ f x * g₁ x) volume (-1) 1)
    (h₂ : IntervalIntegrable (fun x ↦ f x * g₂ x) volume (-1) 1) :
    oscInner f (fun x ↦ g₁ x + g₂ x) = oscInner f g₁ + oscInner f g₂ := by
  simp only [oscInner_def, mul_add]; exact intervalIntegral.integral_add h₁ h₂

/-- Left subtraction of `oscInner` on interval-integrable functions. -/
theorem oscInner_sub_left {f₁ f₂ g : ℝ → ℝ}
    (h₁ : IntervalIntegrable (fun x ↦ f₁ x * g x) volume (-1) 1)
    (h₂ : IntervalIntegrable (fun x ↦ f₂ x * g x) volume (-1) 1) :
    oscInner (fun x ↦ f₁ x - f₂ x) g = oscInner f₁ g - oscInner f₂ g := by
  simp only [oscInner_def, sub_mul]; exact intervalIntegral.integral_sub h₁ h₂

/-- Right subtraction of `oscInner` on interval-integrable functions. -/
theorem oscInner_sub_right {f g₁ g₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable (fun x ↦ f x * g₁ x) volume (-1) 1)
    (h₂ : IntervalIntegrable (fun x ↦ f x * g₂ x) volume (-1) 1) :
    oscInner f (fun x ↦ g₁ x - g₂ x) = oscInner f g₁ - oscInner f g₂ := by
  simp only [oscInner_def, mul_sub]; exact intervalIntegral.integral_sub h₁ h₂

/-- Left scalar homogeneity of `oscInner`. -/
theorem oscInner_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    oscInner (fun x ↦ c * f x) g = c * oscInner f g := by
  simp only [oscInner_def, mul_assoc, intervalIntegral.integral_const_mul]

/-- Right scalar homogeneity of `oscInner`. -/
theorem oscInner_smul_right (c : ℝ) (f g : ℝ → ℝ) :
    oscInner f (fun x ↦ c * g x) = c * oscInner f g := by
  simp only [oscInner_def, mul_left_comm, intervalIntegral.integral_const_mul]

/-- Nonnegativity of `oscInner f f`. -/
theorem oscInner_self_nonneg (f : ℝ → ℝ) : 0 ≤ oscInner f f := by
  rw [oscInner_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ mul_self_nonneg (f x)

/-- For `f` continuous on `[-1, 1]`, `oscInner f f = 0` holds iff `f` vanishes on `[-1, 1]`. -/
theorem oscInner_self_eq_zero_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    oscInner f f = 0 ↔ ∀ x ∈ Icc (-1 : ℝ) 1, f x = 0 := by
  constructor
  · intro h x hx; by_contra hne
    have hlt : (0 : ℝ) < oscInner f f := by
      rw [oscInner_def, show (0 : ℝ) = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) by simp]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num) continuousOn_const (hf.mul hf)
        (fun y _ ↦ mul_self_nonneg (f y)) ⟨x, hx, mul_self_pos.mpr hne⟩
    linarith
  · intro h; rw [oscInner_def]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (by norm_num)] at hx; rw [h x (Ioc_subset_Icc_self hx), mul_zero]

/-- If `f` is continuous on `[-1, 1]` and nonzero at some point of `[-1, 1]`, then
`0 < oscInner f f`. -/
theorem oscInner_self_pos_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hne : f x ≠ 0) : 0 < oscInner f f :=
  lt_of_le_of_ne (oscInner_self_nonneg f) fun h0 ↦
    hne ((oscInner_self_eq_zero_iff hf).mp h0.symm x hx)

/-- Orthogonality under opposite parity: if `f` is even and `g` is odd, then `oscInner f g = 0`. -/
theorem oscInner_eq_zero_of_even_odd {f g : ℝ → ℝ} (hf : Function.Even f) (hg : Function.Odd g) :
    oscInner f g = 0 := by
  have hneg : oscInner f g = -oscInner f g := by
    calc oscInner f g = ∫ x in (-1 : ℝ)..1, f x * g x := oscInner_def f g
      _ = ∫ x in (-1 : ℝ)..1, f (-x) * g (-x) := by
        simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (fun x ↦ f x * g x)).symm
      _ = ∫ x in (-1 : ℝ)..1, -(f x * g x) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hf.eq x, hg.eq x, mul_neg]
      _ = -oscInner f g := by rw [intervalIntegral.integral_neg, oscInner_def]
  linarith

end InnerProduct

section ShiftReduction

/-- Transformed sine envelope $\hat{f}(x) = f(x)\cos(\varepsilon x) - g(x)\sin(\varepsilon x)$.
-/
def oscShiftSinEnv (ε : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * Real.cos (ε * x) - g x * Real.sin (ε * x)

/-- Transformed cosine envelope $\hat{g}(x) = f(x)\sin(\varepsilon x) + g(x)\cos(\varepsilon x)$.
-/
def oscShiftCosEnv (ε : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * Real.sin (ε * x) + g x * Real.cos (ε * x)

lemma oscShiftSinEnv_def (ε : ℝ) (f g : ℝ → ℝ) :
    oscShiftSinEnv ε f g = fun x ↦ f x * Real.cos (ε * x) - g x * Real.sin (ε * x) := by rfl

lemma oscShiftCosEnv_def (ε : ℝ) (f g : ℝ → ℝ) :
    oscShiftCosEnv ε f g = fun x ↦ f x * Real.sin (ε * x) + g x * Real.cos (ε * x) := by rfl

@[simp, grind =]
lemma oscShiftSinEnv_apply (ε : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    oscShiftSinEnv ε f g x = f x * Real.cos (ε * x) - g x * Real.sin (ε * x) := by rfl

@[simp, grind =]
lemma oscShiftCosEnv_apply (ε : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    oscShiftCosEnv ε f g x = f x * Real.sin (ε * x) + g x * Real.cos (ε * x) := by rfl

/-- Every real frequency $\omega$ admits an integer multiple $2\pi k$ with remainder
$|\varepsilon| \le \pi$. -/
theorem exists_int_shift_abs_le_pi (ω : ℝ) :
    ∃ (k : ℤ) (ε : ℝ), ω = 2 * π * (k : ℝ) + ε ∧ |ε| ≤ π := by
  let k : ℤ := round (ω / (2 * π))
  refine ⟨k, ω - 2 * π * (k : ℝ), by ring, ?_⟩
  have h2π : 0 < 2 * π := Real.two_pi_pos
  rw [show ω - 2 * π * (k : ℝ) = 2 * π * (ω / (2 * π) - (k : ℝ)) by field_simp [h2π.ne'],
    abs_mul, abs_of_pos h2π]
  calc 2 * π * |ω / (2 * π) - (k : ℝ)| ≤ 2 * π * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round _) h2π.le
    _ = π := by ring

/-- Away from odd multiples of $\pi$, every real frequency $\omega$ admits an integer multiple
$2\pi k$ with strictly smaller remainder $|\varepsilon| < \pi$. -/
theorem exists_int_shift_abs_lt_pi {ω : ℝ} (hω : ∀ m : ℤ, ω ≠ (2 * (m : ℝ) + 1) * π) :
    ∃ (k : ℤ) (ε : ℝ), ω = 2 * π * (k : ℝ) + ε ∧ |ε| < π := by
  obtain ⟨k, ε, hω_eq, hε_le⟩ := exists_int_shift_abs_le_pi ω
  refine ⟨k, ε, hω_eq, lt_of_le_of_ne hε_le fun habs ↦ ?_⟩
  rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
  · exact hω k (by linarith)
  · exact hω (k - 1) (by push_cast; linarith)

/-- Sharpness witness for `exists_int_shift_abs_le_pi`: at $\omega = \pi$, no integer multiple
$2\pi k$ achieves remainder $|\varepsilon| < \pi$. -/
theorem not_exists_int_shift_abs_lt_pi_pi :
    ¬ ∃ (k : ℤ) (ε : ℝ), π = 2 * π * (k : ℝ) + ε ∧ |ε| < π := by
  rintro ⟨k, ε, hω, hε⟩
  have hpi := Real.pi_pos
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [abs_lt.mp hε] : (0 : ℝ) < k)
  have hk1 : k < 1 := by exact_mod_cast (by nlinarith [abs_lt.mp hε] : (k : ℝ) < 1)
  omega

/-- Frequency-shift identity: writing $\omega = 2\pi k + \varepsilon$ reduces
$f(x)\sin(\omega x) + g(x)\cos(\omega x)$ to frequency $2\pi k$ with shifted envelopes. -/
theorem oscShift_eq {ω ε : ℝ} {k : ℤ} (hω : ω = 2 * π * (k : ℝ) + ε) (f g : ℝ → ℝ) (x : ℝ) :
    f x * Real.sin (ω * x) + g x * Real.cos (ω * x) =
      oscShiftSinEnv ε f g x * Real.sin (2 * π * (k : ℝ) * x) +
        oscShiftCosEnv ε f g x * Real.cos (2 * π * (k : ℝ) * x) := by
  rw [show ω * x = 2 * π * (k : ℝ) * x + ε * x by rw [hω]; ring, Real.sin_add, Real.cos_add]
  simp only [oscShiftSinEnv_apply, oscShiftCosEnv_apply]; ring

/-- Continuity of `oscShiftSinEnv ε f g` for continuous `f` and `g`. -/
@[fun_prop]
theorem continuous_oscShiftSinEnv {ε : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (oscShiftSinEnv ε f g) := by rw [oscShiftSinEnv_def]; fun_prop

/-- Continuity of `oscShiftCosEnv ε f g` for continuous `f` and `g`. -/
@[fun_prop]
theorem continuous_oscShiftCosEnv {ε : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (oscShiftCosEnv ε f g) := by rw [oscShiftCosEnv_def]; fun_prop

/-- $C^n$-regularity preservation for `oscShiftSinEnv ε f g`. -/
@[fun_prop]
theorem contDiff_oscShiftSinEnv {ε : ℝ} {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n (oscShiftSinEnv ε f g) := by
  rw [oscShiftSinEnv_def]; fun_prop

/-- $C^n$-regularity preservation for `oscShiftCosEnv ε f g`. -/
@[fun_prop]
theorem contDiff_oscShiftCosEnv {ε : ℝ} {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n (oscShiftCosEnv ε f g) := by
  rw [oscShiftCosEnv_def]; fun_prop

end ShiftReduction

section PolyTrig

/-- Polynomial-trigonometric function $P(x)\cos(\omega x) + Q(x)\sin(\omega x)$. -/
def oscPolyTrig (ω : ℝ) (P Q : ℝ[X]) (x : ℝ) : ℝ :=
  P.eval x * Real.cos (ω * x) + Q.eval x * Real.sin (ω * x)

lemma oscPolyTrig_def (ω : ℝ) (P Q : ℝ[X]) :
    oscPolyTrig ω P Q = fun x ↦ P.eval x * Real.cos (ω * x) + Q.eval x * Real.sin (ω * x) := by
  rfl

@[simp, grind =]
lemma oscPolyTrig_apply (ω : ℝ) (P Q : ℝ[X]) (x : ℝ) :
    oscPolyTrig ω P Q x = P.eval x * Real.cos (ω * x) + Q.eval x * Real.sin (ω * x) := by rfl

/-- Evaluation of `oscPolyTrig ω 0 0` vanishes identically. -/
@[grind =]
theorem oscPolyTrig_zero (ω : ℝ) (x : ℝ) : oscPolyTrig ω 0 0 x = 0 := by simp [oscPolyTrig_apply]

/-- Additivity of `oscPolyTrig` in the polynomial envelope pair `(P, Q)`. -/
@[grind =]
theorem oscPolyTrig_add (ω : ℝ) (P₁ P₂ Q₁ Q₂ : ℝ[X]) (x : ℝ) :
    oscPolyTrig ω (P₁ + P₂) (Q₁ + Q₂) x = oscPolyTrig ω P₁ Q₁ x + oscPolyTrig ω P₂ Q₂ x := by
  simp only [oscPolyTrig_apply, eval_add]; ring

/-- Subtraction preservation of `oscPolyTrig` in `(P, Q)`. -/
@[grind =]
theorem oscPolyTrig_sub (ω : ℝ) (P₁ P₂ Q₁ Q₂ : ℝ[X]) (x : ℝ) :
    oscPolyTrig ω (P₁ - P₂) (Q₁ - Q₂) x = oscPolyTrig ω P₁ Q₁ x - oscPolyTrig ω P₂ Q₂ x := by
  simp only [oscPolyTrig_apply, eval_sub]; ring

/-- Scalar-multiplication homogeneity of `oscPolyTrig` in `(P, Q)`. -/
@[grind =]
theorem oscPolyTrig_smul (ω c : ℝ) (P Q : ℝ[X]) (x : ℝ) :
    oscPolyTrig ω (c • P) (c • Q) x = c * oscPolyTrig ω P Q x := by
  simp only [oscPolyTrig_apply, eval_smul, smul_eq_mul]; ring

/-- Constant-polynomial multiplication rule for `oscPolyTrig`. -/
@[grind =]
theorem oscPolyTrig_C_mul (ω c : ℝ) (P Q : ℝ[X]) (x : ℝ) :
    oscPolyTrig ω (C c * P) (C c * Q) x = c * oscPolyTrig ω P Q x := by
  simp only [oscPolyTrig_apply, eval_mul, eval_C]; ring

/-- Multiplication by `X` on envelopes corresponds to pointwise multiplication by `x`. -/
theorem oscPolyTrig_X_mul (ω : ℝ) (P Q : ℝ[X]) (x : ℝ) :
    oscPolyTrig ω (X * P) (X * Q) x = x * oscPolyTrig ω P Q x := by
  simp only [oscPolyTrig_apply, eval_mul, eval_X]; ring

/-- Every `oscPolyTrig ω P Q` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_oscPolyTrig (ω : ℝ) (P Q : ℝ[X]) : Continuous (oscPolyTrig ω P Q) := by
  rw [oscPolyTrig_def]
  exact (P.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
    (Q.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

/-- Pointwise derivative formula for `oscPolyTrig ω P Q`. -/
theorem hasDerivAt_oscPolyTrig (ω : ℝ) (P Q : ℝ[X]) (x : ℝ) :
    HasDerivAt (oscPolyTrig ω P Q)
      (oscPolyTrig ω (derivative P + C ω * Q) (derivative Q - C ω * P) x) x := by
  rw [oscPolyTrig_def]
  have hcos : HasDerivAt (fun t ↦ Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
    (Real.hasDerivAt_cos (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
  have hsin : HasDerivAt (fun t ↦ Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
    (Real.hasDerivAt_sin (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
  refine (((P.hasDerivAt x).mul hcos).add ((Q.hasDerivAt x).mul hsin)).congr_deriv ?_
  simp only [oscPolyTrig_apply, eval_add, eval_sub, eval_mul, eval_C]; ring

private lemma oscPolyTrig_eq_zero_Icc_of_Ioo {ω : ℝ} {P Q : ℝ[X]}
    (hIoo : ∀ x ∈ Ioo (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0) :
    ∀ x ∈ Icc (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0 := fun x hx ↦
  Set.EqOn.closure hIoo (continuous_oscPolyTrig ω P Q) continuous_const
    (by rw [closure_Ioo (by norm_num)]; exact hx)

private lemma oscPolyTrig_deriv_eq_zero_on_Ioo {ω : ℝ} {P Q : ℝ[X]}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0) :
    ∀ x ∈ Ioo (-1 : ℝ) 1,
      oscPolyTrig ω (derivative P + C ω * Q) (derivative Q - C ω * P) x = 0 := fun x hx ↦
  (hasDerivAt_oscPolyTrig ω P Q x).unique <|
    ((hasDerivWithinAt_const x (Ioo (-1 : ℝ) 1) (0 : ℝ)).congr
      (fun y hy ↦ h y (Ioo_subset_Icc_self hy)) (h x (Ioo_subset_Icc_self hx))).hasDerivAt
      (isOpen_Ioo.mem_nhds hx)

private lemma oscPolyTrig_ode_step {ω : ℝ} {P Q : ℝ[X]}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      oscPolyTrig ω (derivative^[2] P + C (2 * ω) * derivative Q)
        (derivative^[2] Q - C (2 * ω) * derivative P) x = 0 := by
  have h2 := oscPolyTrig_deriv_eq_zero_on_Ioo
    (oscPolyTrig_eq_zero_Icc_of_Ioo (oscPolyTrig_deriv_eq_zero_on_Ioo h))
  refine oscPolyTrig_eq_zero_Icc_of_Ioo fun x hx ↦ ?_
  have hsum :
      oscPolyTrig ω (derivative^[2] P + C (2 * ω) * derivative Q)
        (derivative^[2] Q - C (2 * ω) * derivative P) x =
      oscPolyTrig ω (derivative (derivative P + C ω * Q) + C ω * (derivative Q - C ω * P))
        (derivative (derivative Q - C ω * P) - C ω * (derivative P + C ω * Q)) x +
        ω ^ 2 * oscPolyTrig ω P Q x := by
    simp only [oscPolyTrig_apply, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      derivative_add, derivative_sub, derivative_C_mul, eval_add, eval_sub, eval_mul, eval_C]; ring
  rw [hsum, h2 x hx, h x (Ioo_subset_Icc_self hx), mul_zero, add_zero]

private lemma derivative_eq_zero_of_ode_zero_left {ω : ℝ} (hω : ω ≠ 0) {P Q : ℝ[X]}
    (hP : derivative^[2] P + C (2 * ω) * derivative Q = 0)
    (hQ : derivative^[2] Q - C (2 * ω) * derivative P = 0) (hP' : derivative P ≠ 0) : False := by
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hQz : derivative Q ≠ 0 := fun hQz ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one, hQz, derivative_zero, zero_sub,
      neg_eq_zero, mul_eq_zero] at hQ
    exact hP' (hQ.resolve_left (C_ne_zero.mpr h2ω))
  have hdeg1 : (derivative^[2] P).degree < (derivative P).degree := by
    rw [Function.iterate_succ_apply', Function.iterate_one]; exact degree_derivative_lt hP'
  have hdeg_eq1 : (derivative^[2] P).degree = (C (2 * ω) * derivative Q).degree := by
    rw [eq_neg_of_add_eq_zero_left hP, degree_neg]
  have hdeg_Q : (derivative Q).degree < (derivative P).degree := by
    rwa [hdeg_eq1, degree_C_mul h2ω] at hdeg1
  have hdeg2 : (derivative^[2] Q).degree < (derivative Q).degree := by
    rw [Function.iterate_succ_apply', Function.iterate_one]; exact degree_derivative_lt hQz
  have hdeg_eq2 : (derivative^[2] Q).degree = (C (2 * ω) * derivative P).degree := by
    rw [sub_eq_zero.mp hQ]
  rw [hdeg_eq2, degree_C_mul h2ω] at hdeg2; exact (hdeg_Q.trans hdeg2).false

private lemma derivative_eq_zero_of_ode_zero {ω : ℝ} (hω : ω ≠ 0) {P Q : ℝ[X]}
    (hP : derivative^[2] P + C (2 * ω) * derivative Q = 0)
    (hQ : derivative^[2] Q - C (2 * ω) * derivative P = 0) :
    derivative P = 0 ∧ derivative Q = 0 := by
  by_contra hne
  rcases not_and_or.mp hne with hP' | hQ'
  · exact derivative_eq_zero_of_ode_zero_left hω hP hQ hP'
  · refine derivative_eq_zero_of_ode_zero_left (neg_ne_zero.mpr hω) (P := Q) (Q := P) ?_ ?_ hQ'
    · rw [show (2 * -ω) = -(2 * ω) by ring, C_neg, neg_mul, ← sub_eq_add_neg]; exact hQ
    · rw [show (2 * -ω) = -(2 * ω) by ring, C_neg, neg_mul, sub_neg_eq_add]; exact hP

private lemma natDegree_deriv_comb_lt {c : ℝ} {P Q : ℝ[X]}
    (hmax : 0 < max P.natDegree Q.natDegree) :
    (derivative^[2] P + C c * derivative Q).natDegree < max P.natDegree Q.natDegree := by
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · rw [Function.iterate_succ_apply', Function.iterate_one]
    by_cases hP0 : P.natDegree = 0
    · simpa [derivative_eq_zero.mpr hP0] using hmax
    · exact (natDegree_derivative_le _).trans_lt
        ((Nat.sub_le _ 1).trans_lt ((natDegree_derivative_lt hP0).trans_le (le_max_left _ _)))
  · refine (natDegree_C_mul_le _ _).trans_lt ?_
    by_cases hQ0 : Q.natDegree = 0
    · simpa [derivative_eq_zero.mpr hQ0] using hmax
    · exact (natDegree_derivative_lt hQ0).trans_le (le_max_right _ _)

private lemma eq_zero_of_oscPolyTrig_const {ω : ℝ} (hω : ω ≠ 0) {P Q : ℝ[X]}
    (hP0 : P.natDegree = 0) (hQ0 : Q.natDegree = 0)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0) : P = 0 ∧ Q = 0 := by
  obtain ⟨a, ha_eq⟩ := natDegree_eq_zero.mp hP0; obtain ⟨b, hb_eq⟩ := natDegree_eq_zero.mp hQ0
  subst ha_eq hb_eq
  have ha : a = 0 := by simpa [oscPolyTrig_apply] using h 0 ⟨by norm_num, by norm_num⟩
  have hb : b = 0 := by
    have hd := oscPolyTrig_deriv_eq_zero_on_Ioo h 0 ⟨by norm_num, by norm_num⟩
    simp only [oscPolyTrig_apply, derivative_C, zero_add, eval_mul, eval_C,
      mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left hω
  simp [ha, hb]

private lemma eq_zero_of_oscPolyTrig_aux :
    ∀ (N : ℕ) {ω : ℝ} (_hω : ω ≠ 0) (P Q : ℝ[X]),
      max P.natDegree Q.natDegree ≤ N →
      (∀ x ∈ Icc (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0) → P = 0 ∧ Q = 0
  | N, ω, hω, P, Q, hdeg, h => by
    rcases Nat.eq_zero_or_pos (max P.natDegree Q.natDegree) with hmax0 | hmax_pos
    · exact eq_zero_of_oscPolyTrig_const hω (by omega) (by omega) h
    · cases N with
      | zero => omega
      | succ N =>
        let P₁ : ℝ[X] := derivative^[2] P + C (2 * ω) * derivative Q
        let Q₁ : ℝ[X] := derivative^[2] Q - C (2 * ω) * derivative P
        have hlt1 : P₁.natDegree < max P.natDegree Q.natDegree := natDegree_deriv_comb_lt hmax_pos
        have hlt2 : Q₁.natDegree < max P.natDegree Q.natDegree := by
          have h' := natDegree_deriv_comb_lt (c := -(2 * ω)) (P := Q) (Q := P) (by omega)
          rw [max_comm] at h'; simpa [Q₁, sub_eq_add_neg, C_neg, neg_mul] using h'
        obtain ⟨hP₁, hQ₁⟩ :=
          eq_zero_of_oscPolyTrig_aux N hω P₁ Q₁ (by omega) (oscPolyTrig_ode_step h)
        obtain ⟨hP', hQ'⟩ := derivative_eq_zero_of_ode_zero hω hP₁ hQ₁
        exact eq_zero_of_oscPolyTrig_const hω
          (derivative_eq_zero.mp hP') (derivative_eq_zero.mp hQ') h

/-- Uniqueness / linear independence of `oscPolyTrig`: for any nonzero frequency `ω`,
$P(x)\cos(\omega x) + Q(x)\sin(\omega x) = 0$ on $[-1, 1]$ holds if and only if `P = 0 ∧ Q = 0`. -/
theorem oscPolyTrig_eq_zero_on_Icc_iff {ω : ℝ} (hω : ω ≠ 0) (P Q : ℝ[X]) :
    (∀ x ∈ Icc (-1 : ℝ) 1, oscPolyTrig ω P Q x = 0) ↔ P = 0 ∧ Q = 0 :=
  ⟨eq_zero_of_oscPolyTrig_aux (max P.natDegree Q.natDegree) hω P Q le_rfl,
    fun ⟨hP, hQ⟩ x _ ↦ by simp [hP, hQ]⟩

/-- Global functional injectivity of `oscPolyTrig` for `ω ≠ 0`. -/
theorem oscPolyTrig_eq_zero_iff {ω : ℝ} (hω : ω ≠ 0) (P Q : ℝ[X]) :
    oscPolyTrig ω P Q = 0 ↔ P = 0 ∧ Q = 0 :=
  ⟨fun h ↦ (oscPolyTrig_eq_zero_on_Icc_iff hω P Q).mp fun x _ ↦ congr_fun h x,
    fun ⟨hP, hQ⟩ ↦ by ext x; simp [hP, hQ]⟩

/-- Strict positivity of `oscInner (oscPolyTrig ω P Q) (oscPolyTrig ω P Q)` whenever `ω ≠ 0` and
`P ≠ 0 ∨ Q ≠ 0`. -/
theorem oscInner_oscPolyTrig_self_pos {ω : ℝ} (hω : ω ≠ 0) {P Q : ℝ[X]}
    (hPQ : P ≠ 0 ∨ Q ≠ 0) : 0 < oscInner (oscPolyTrig ω P Q) (oscPolyTrig ω P Q) := by
  refine lt_of_le_of_ne (oscInner_self_nonneg _) fun h0 ↦ ?_
  have hzero := (oscInner_self_eq_zero_iff (continuous_oscPolyTrig ω P Q).continuousOn).mp h0.symm
  obtain ⟨rfl, rfl⟩ := (oscPolyTrig_eq_zero_on_Icc_iff hω P Q).mp hzero; tauto

/-- The finite-dimensional subspace spanned by $\{x^k \sin(\omega x), x^k \cos(\omega x)\}_{k=0}^N$.
-/
def oscTrigSpan (ω : ℝ) (N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f | ∃ k ≤ N, f = fun x ↦ x ^ k * Real.sin (ω * x)} ∪
      {f | ∃ k ≤ N, f = fun x ↦ x ^ k * Real.cos (ω * x)})

lemma oscTrigSpan_def (ω : ℝ) (N : ℕ) :
    oscTrigSpan ω N =
      Submodule.span ℝ
        ({f | ∃ k ≤ N, f = fun x ↦ x ^ k * Real.sin (ω * x)} ∪
          {f | ∃ k ≤ N, f = fun x ↦ x ^ k * Real.cos (ω * x)}) := by rfl

private lemma degree_lt_succ_iff {P : ℝ[X]} {N : ℕ} :
    P.degree < ((N + 1 : ℕ) : WithBot ℕ) ↔ P = 0 ∨ P.natDegree ≤ N := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [degree_eq_natDegree hP, Nat.cast_lt]; simp only [hP, false_or]; exact Nat.lt_succ_iff

private lemma oscPolyTrig_mem_oscTrigSpan {ω : ℝ} {N : ℕ} {P Q : ℝ[X]}
    (hP : P.degree < ((N + 1 : ℕ) : WithBot ℕ))
    (hQ : Q.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    oscPolyTrig ω P Q ∈ oscTrigSpan ω N := by
  have hP_le : P.natDegree ≤ N := (degree_lt_succ_iff.mp hP).elim (fun h ↦ by simp [h]) id
  have hQ_le : Q.natDegree ≤ N := (degree_lt_succ_iff.mp hQ).elim (fun h ↦ by simp [h]) id
  have hP_sum := P.as_sum_range_C_mul_X_pow' (n := N + 1) (by omega)
  have hQ_sum := Q.as_sum_range_C_mul_X_pow' (n := N + 1) (by omega)
  have hfun : oscPolyTrig ω P Q =
      ∑ k ∈ Finset.range (N + 1),
        (P.coeff k • (fun x ↦ x ^ k * Real.cos (ω * x)) +
          Q.coeff k • (fun x ↦ x ^ k * Real.sin (ω * x))) := by
    ext x; simp only [oscPolyTrig_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hP_sum, hQ_sum, eval_finsetSum, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul, Finset.sum_add_distrib]; ac_rfl
  rw [hfun]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, hkN, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨k, hkN, rfl⟩)))

/-- Membership characterization for `oscTrigSpan ω N`: `f ∈ oscTrigSpan ω N` iff
`f = oscPolyTrig ω P Q` for polynomials `P, Q` of degree `< N + 1`. -/
theorem mem_oscTrigSpan_iff (ω : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    f ∈ oscTrigSpan ω N ↔
      ∃ P Q : ℝ[X], P.degree < ((N + 1 : ℕ) : WithBot ℕ) ∧
        Q.degree < ((N + 1 : ℕ) : WithBot ℕ) ∧ f = oscPolyTrig ω P Q := by
  constructor
  · intro hf; refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro g (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨0, X ^ k, by simp, by rw [degree_X_pow]; exact Nat.cast_lt.mpr (by omega),
          by ext x; simp [oscPolyTrig_apply]⟩
      · exact ⟨X ^ k, 0, by rw [degree_X_pow]; exact Nat.cast_lt.mpr (by omega), by simp,
          by ext x; simp [oscPolyTrig_apply]⟩
    · exact ⟨0, 0, by simp, by simp, by ext x; simp⟩
    · rintro _ _ _ _ ⟨P₁, Q₁, hP₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hP₂, hQ₂, rfl⟩
      exact ⟨P₁ + P₂, Q₁ + Q₂, (degree_add_le _ _).trans_lt (max_lt hP₁ hP₂),
        (degree_add_le _ _).trans_lt (max_lt hQ₁ hQ₂),
        by ext x; simp only [Pi.add_apply, oscPolyTrig_add]⟩
    · rintro c _ _ ⟨P, Q, hP, hQ, rfl⟩
      exact ⟨c • P, c • Q, (degree_smul_le _ _).trans_lt hP,
        (degree_smul_le _ _).trans_lt hQ,
        by ext x; simp only [Pi.smul_apply, smul_eq_mul, oscPolyTrig_smul]⟩
  · rintro ⟨P, Q, hP, hQ, rfl⟩; exact oscPolyTrig_mem_oscTrigSpan hP hQ

/-- Interleaved Legendre-trigonometric sequence: `P_{i/2}(x) cos(ω x)` at `2k` and
`P_{i/2}(x) sin(ω x)` at `2k + 1`. -/
def legendreTrigFun (ω : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i % 2 = 0 then (legendre (i / 2)).eval x * Real.cos (ω * x)
  else (legendre (i / 2)).eval x * Real.sin (ω * x)

lemma legendreTrigFun_def (ω : ℝ) (i : ℕ) :
    legendreTrigFun ω i = fun x ↦
      if i % 2 = 0 then (legendre (i / 2)).eval x * Real.cos (ω * x)
      else (legendre (i / 2)).eval x * Real.sin (ω * x) := by rfl

@[simp, grind =]
theorem legendreTrigFun_two_mul (ω : ℝ) (k : ℕ) (x : ℝ) :
    legendreTrigFun ω (2 * k) x = (legendre k).eval x * Real.cos (ω * x) := by
  simp [legendreTrigFun]

@[simp, grind =]
theorem legendreTrigFun_two_mul_add_one (ω : ℝ) (k : ℕ) (x : ℝ) :
    legendreTrigFun ω (2 * k + 1) x = (legendre k).eval x * Real.sin (ω * x) := by
  simp [legendreTrigFun, Nat.mul_add_mod_self_left, show (2 * k + 1) / 2 = k by omega]

/-- Membership of `legendreTrigFun ω i` (`i < 2 * (N + 1)`) in `oscTrigSpan ω N`. -/
theorem legendreTrigFun_mem_oscTrigSpan (ω : ℝ) {N i : ℕ} (hi : i < 2 * (N + 1)) :
    legendreTrigFun ω i ∈ oscTrigSpan ω N := by
  refine (mem_oscTrigSpan_iff ω N _).mpr ?_
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact ⟨legendre k, 0, by rw [degree_legendre, Nat.cast_lt]; omega, by simp,
      by ext x; simp [oscPolyTrig_apply]⟩
  · exact ⟨0, legendre k, by simp, by rw [degree_legendre, Nat.cast_lt]; omega,
      by ext x; simp [oscPolyTrig_apply]⟩

/-- Interleaved monomial-trigonometric sequence: `x^{i/2} cos(ω x)` at `2k` and
`x^{i/2} sin(ω x)` at `2k + 1`. -/
def monomialTrigFun (ω : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i % 2 = 0 then x ^ (i / 2) * Real.cos (ω * x) else x ^ (i / 2) * Real.sin (ω * x)

lemma monomialTrigFun_def (ω : ℝ) (i : ℕ) :
    monomialTrigFun ω i = fun x ↦
      if i % 2 = 0 then x ^ (i / 2) * Real.cos (ω * x)
      else x ^ (i / 2) * Real.sin (ω * x) := by rfl

@[simp, grind =]
theorem monomialTrigFun_two_mul (ω : ℝ) (k : ℕ) (x : ℝ) :
    monomialTrigFun ω (2 * k) x = x ^ k * Real.cos (ω * x) := by simp [monomialTrigFun]

@[simp, grind =]
theorem monomialTrigFun_two_mul_add_one (ω : ℝ) (k : ℕ) (x : ℝ) :
    monomialTrigFun ω (2 * k + 1) x = x ^ k * Real.sin (ω * x) := by
  simp [monomialTrigFun, Nat.mul_add_mod_self_left, show (2 * k + 1) / 2 = k by omega]

/-- Membership of `monomialTrigFun ω i` (`i < 2 * (N + 1)`) in `oscTrigSpan ω N`. -/
theorem monomialTrigFun_mem_oscTrigSpan (ω : ℝ) {N i : ℕ} (hi : i < 2 * (N + 1)) :
    monomialTrigFun ω i ∈ oscTrigSpan ω N := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show monomialTrigFun ω (2 * k) = fun x ↦ x ^ k * Real.cos (ω * x) by ext x; simp]
    exact Submodule.subset_span (Or.inr ⟨k, by omega, rfl⟩)
  · rw [show monomialTrigFun ω (2 * k + 1) = fun x ↦ x ^ k * Real.sin (ω * x) by ext x; simp]
    exact Submodule.subset_span (Or.inl ⟨k, by omega, rfl⟩)

private lemma poly_eq_zero_of_sum_degree_eq {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (P : ι → ℝ[X]) (hinj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ≠ 0 → P j ≠ 0 →
      (P i).natDegree ≠ (P j).natDegree)
    (hsum : ∑ i ∈ s, C (c i) * P i = 0) : ∀ i ∈ s, P i ≠ 0 → c i = 0 := by
  classical
  intro i hi hPi
  by_contra hci
  obtain ⟨j₀, hj₀, hcj₀⟩ := Finset.exists_max_image (s.filter fun j ↦ P j ≠ 0 ∧ c j ≠ 0)
    (fun j ↦ (P j).natDegree) ⟨i, Finset.mem_filter.mpr ⟨hi, hPi, hci⟩⟩
  have hj₀_mem := (Finset.mem_filter.mp hj₀).1
  have hPj₀_ne := (Finset.mem_filter.mp hj₀).2.1
  have hcj₀_ne := (Finset.mem_filter.mp hj₀).2.2
  have hcoeff := congr_arg (fun p : ℝ[X] ↦ p.coeff (P j₀).natDegree) hsum
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
  have hterm : ∑ j ∈ s, c j * (P j).coeff (P j₀).natDegree = c j₀ * (P j₀).leadingCoeff := by
    rw [Finset.sum_eq_single j₀]
    · rw [coeff_natDegree]
    · intro j hj hjj₀
      by_cases hPj : P j = 0
      · simp [hPj]
      · by_cases hcj : c j = 0
        · simp [hcj]
        · have hlt : (P j).natDegree < (P j₀).natDegree := lt_of_le_of_ne
            (hcj₀ j (Finset.mem_filter.mpr ⟨hj, hPj, hcj⟩))
            (hinj j hj j₀ hj₀_mem hjj₀ hPj hPj₀_ne)
          rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hnot; exact absurd hj₀_mem hnot
  rw [hterm, mul_eq_zero] at hcoeff
  exact hcoeff.elim hcj₀_ne fun hlead ↦ hPj₀_ne (leadingCoeff_eq_zero.mp hlead)

private lemma linearIndependent_poly_of_natDegree_inj {N : ℕ} (P : ℕ → ℝ[X])
    (hdeg : ∀ k ≤ N, (P k).natDegree = k) (hne : ∀ k ≤ N, P k ≠ 0) :
    LinearIndependent ℝ fun k : Fin (N + 1) ↦ P k.val := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  exact poly_eq_zero_of_sum_degree_eq Finset.univ c (fun i : Fin (N + 1) ↦ P i.val)
    (fun i _ j _ hij _ _ ↦ by
      rw [hdeg i.val (Nat.lt_succ_iff.mp i.isLt), hdeg j.val (Nat.lt_succ_iff.mp j.isLt)]
      exact Fin.val_ne_of_ne hij)
    (by simpa only [smul_eq_C_mul] using hc)
    k (Finset.mem_univ k) (hne k.val (Nat.lt_succ_iff.mp k.isLt))

/-- Even/odd pair decomposition for finite sums over `Fin (2 * N)`. -/
lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Fin (2 * N) → M) :
    ∑ i : Fin (2 * N), f i =
      ∑ k : Fin N, (f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩) := by
  let heven : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
    { toFun := fun | Sum.inl k => ⟨2 * k.val, by omega⟩ | Sum.inr k => ⟨2 * k.val + 1, by omega⟩
      invFun := fun i ↦ if i.val % 2 = 0
        then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := fun x ↦ by
        rcases x with k | k
        · simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]
        · simp [Nat.mul_add_mod_self_left, show (2 * k.val + 1) / 2 = k.val by omega]
      right_inv := fun i ↦ by ext; by_cases h : i.val % 2 = 0 <;> [simp [h]; simp [h]] <;> omega }
  rw [← Equiv.sum_comp heven, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl

private lemma linearIndependent_interleaved_polyTrig {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (P Q : ℕ → ℝ[X]) (hP : ∀ k ≤ N, (P k).natDegree = k ∧ P k ≠ 0)
    (hQ : ∀ k ≤ N, (Q k).natDegree = k ∧ Q k ≠ 0) :
    LinearIndependent ℝ (fun i : Fin (2 * (N + 1)) ↦
      if i.val % 2 = 0 then oscPolyTrig ω (P (i.val / 2)) 0
      else oscPolyTrig ω 0 (Q (i.val / 2))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : oscPolyTrig ω (∑ k : Fin (N + 1), c ⟨2 * k.val, by omega⟩ • P k.val)
      (∑ k : Fin (N + 1), c ⟨2 * k.val + 1, by omega⟩ • Q k.val) = 0 := by
    ext x
    simp only [oscPolyTrig_apply, eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul,
      Pi.zero_apply]
    have hx := congr_fun hc x; rw [Finset.sum_apply, sum_fin_two_mul] at hx
    have hx' : ∑ k : Fin (N + 1),
        (c ⟨2 * k.val, by omega⟩ * (P k.val).eval x * Real.cos (ω * x) +
          c ⟨2 * k.val + 1, by omega⟩ * (Q k.val).eval x * Real.sin (ω * x)) = 0 := by
      refine Eq.trans ?_ hx; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Nat.mul_mod_right, Nat.mul_add_mod_self_left,
        show (2 * k.val + 1) / 2 = k.val by omega, oscPolyTrig_apply]; ring
    simpa only [Finset.sum_add_distrib] using hx'
  obtain ⟨hPsum, hQsum⟩ := (oscPolyTrig_eq_zero_iff hω _ _).mp hsum
  have hc_even := (Fintype.linearIndependent_iff.mp
    (linearIndependent_poly_of_natDegree_inj P (fun k hk ↦ (hP k hk).1) (fun k hk ↦ (hP k hk).2)))
    _ hPsum
  have hc_odd := (Fintype.linearIndependent_iff.mp
    (linearIndependent_poly_of_natDegree_inj Q (fun k hk ↦ (hQ k hk).1) (fun k hk ↦ (hQ k hk).2)))
    _ hQsum
  intro i; rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
  · have hi : i = ⟨2 * k, by omega⟩ := Fin.ext hk; simpa [hi] using hc_even ⟨k, by omega⟩
  · have hi : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk; simpa [hi] using hc_odd ⟨k, by omega⟩

private lemma linearIndependent_interleaved_basis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ)
    (P : ℕ → ℝ[X]) (v : Fin (2 * (N + 1)) → oscTrigSpan ω N)
    (hP : ∀ k ≤ N, (P k).natDegree = k ∧ P k ≠ 0)
    (hv : ∀ i x, (v i : ℝ → ℝ) x =
      if i.val % 2 = 0 then (P (i.val / 2)).eval x * Real.cos (ω * x)
      else (P (i.val / 2)).eval x * Real.sin (ω * x)) :
    LinearIndependent ℝ v := by
  have hli := linearIndependent_interleaved_polyTrig hω N P P hP hP
  have hcomp : ((oscTrigSpan ω N).subtype ∘ v) = fun i : Fin (2 * (N + 1)) ↦
      if i.val % 2 = 0 then oscPolyTrig ω (P (i.val / 2)) 0
      else oscPolyTrig ω 0 (P (i.val / 2)) := by
    ext i x; simp only [Function.comp_apply, Submodule.coe_subtype, hv i x]
    split_ifs <;> simp [oscPolyTrig_apply]
  exact (hcomp ▸ hli).of_comp (oscTrigSpan ω N).subtype

private lemma top_le_span_interleaved_basis {ω : ℝ} (N : ℕ)
    (P : ℕ → ℝ[X]) (v : Fin (2 * (N + 1)) → oscTrigSpan ω N)
    (hex : ∀ R : ℝ[X], R.degree < ((N + 1 : ℕ) : WithBot ℕ) →
      ∃ c : ℕ → ℝ, R = ∑ k ∈ Finset.range (N + 1), C (c k) * P k)
    (hv_even : ∀ (k : Fin (N + 1)) x,
      (v ⟨2 * k.val, by omega⟩ : ℝ → ℝ) x = (P k.val).eval x * Real.cos (ω * x))
    (hv_odd : ∀ (k : Fin (N + 1)) x,
      (v ⟨2 * k.val + 1, by omega⟩ : ℝ → ℝ) x = (P k.val).eval x * Real.sin (ω * x)) :
    ⊤ ≤ Submodule.span ℝ (Set.range v) := by
  rintro ⟨f, hf⟩ _; obtain ⟨R, S, hR, hS, rfl⟩ := (mem_oscTrigSpan_iff ω N f).mp hf
  obtain ⟨cR, hcR⟩ := hex R hR; obtain ⟨cS, hcS⟩ := hex S hS
  let g : Fin (2 * (N + 1)) → ℝ := fun i ↦ if i.val % 2 = 0 then cR (i.val / 2) else cS (i.val / 2)
  have hmem : (⟨oscPolyTrig ω R S, hf⟩ : oscTrigSpan ω N) = ∑ i : Fin (2 * (N + 1)), g i • v i := by
    ext x; simp only [SetLike.val_smul, Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply,
      smul_eq_mul]
    rw [sum_fin_two_mul, oscPolyTrig_apply, hcR, hcS, eval_finsetSum, eval_finsetSum]
    simp only [eval_mul, eval_C, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
    simp only [g, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2),
      hmod, hdiv, hv_even, hv_odd]; ring
  rw [hmem]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Explicit `Module.Basis` of `oscTrigSpan ω N` given by the interleaved Legendre-trigonometric
functions $\{P_k(x)\cos(\omega x), P_k(x)\sin(\omega x)\}_{k=0}^N$, for any `ω ≠ 0`. -/
def legendreTrigBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Module.Basis (Fin (2 * (N + 1))) ℝ (oscTrigSpan ω N) :=
  Module.Basis.mk
    (v := fun i : Fin (2 * (N + 1)) ↦ ⟨legendreTrigFun ω i.val,
      legendreTrigFun_mem_oscTrigSpan ω i.isLt⟩)
    (linearIndependent_interleaved_basis hω N legendre _
      (fun k _ ↦ ⟨natDegree_legendre k, legendre_ne_zero k⟩) fun _ _ ↦ rfl)
    (top_le_span_interleaved_basis N legendre _ (fun _ h ↦ exists_eq_sum_legendre h)
      (fun k x ↦ legendreTrigFun_two_mul ω k.val x)
      (fun k x ↦ legendreTrigFun_two_mul_add_one ω k.val x))

@[simp]
theorem coe_legendreTrigBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (i : Fin (2 * (N + 1))) :
    (legendreTrigBasis hω N i : ℝ → ℝ) = legendreTrigFun ω i.val := by simp [legendreTrigBasis]

/-- Explicit `Module.Basis` of `oscTrigSpan ω N` given by the interleaved monomial-trigonometric
functions $\{x^k\cos(\omega x), x^k\sin(\omega x)\}_{k=0}^N$, for any `ω ≠ 0`. -/
def monomialTrigBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Module.Basis (Fin (2 * (N + 1))) ℝ (oscTrigSpan ω N) :=
  Module.Basis.mk
    (v := fun i : Fin (2 * (N + 1)) ↦ ⟨monomialTrigFun ω i.val,
      monomialTrigFun_mem_oscTrigSpan ω i.isLt⟩)
    (linearIndependent_interleaved_basis hω N (fun k ↦ X ^ k) _
      (fun k _ ↦ ⟨natDegree_X_pow (n := k), pow_ne_zero k X_ne_zero⟩) fun i x ↦ by
        simp [monomialTrigFun])
    (top_le_span_interleaved_basis N (fun k ↦ X ^ k) _
      (fun R hR ↦ ⟨R.coeff, R.as_sum_range_C_mul_X_pow' (n := N + 1) <| by
        have hle : R.natDegree ≤ N := (degree_lt_succ_iff.mp hR).elim (fun h ↦ by simp [h]) id
        omega⟩)
      (fun k x ↦ by simp [monomialTrigFun_two_mul])
      (fun k x ↦ by simp [monomialTrigFun_two_mul_add_one]))

@[simp]
theorem coe_monomialTrigBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (i : Fin (2 * (N + 1))) :
    (monomialTrigBasis hω N i : ℝ → ℝ) = monomialTrigFun ω i.val := by simp [monomialTrigBasis]

/-- Dimension of `oscTrigSpan ω N` for any nonzero frequency `ω`:
`Module.finrank ℝ (oscTrigSpan ω N) = 2 * (N + 1)`. -/
theorem finrank_oscTrigSpan {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Module.finrank ℝ (oscTrigSpan ω N) = 2 * (N + 1) := by
  rw [Module.finrank_eq_card_basis (legendreTrigBasis hω N), Fintype.card_fin]

end PolyTrig

section LegendreDerivative

/-- Classical Legendre derivative expansion:
$P_k'(X) = \sum_{l=0}^{\lfloor (k-1)/2 \rfloor} (2(k - 1 - 2l) + 1) P_{k - 1 - 2l}(X)$. -/
theorem derivative_legendre_eq_sum (k : ℕ) :
    derivative (legendre k) =
      ∑ l ∈ Finset.range ((k + 1) / 2),
        C (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * legendre (k - 1 - 2 * l) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => simp
    | m + 2 =>
      rw [eq_add_of_sub_eq' (derivative_legendre_succ_two_sub m), ih m (by omega),
        show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, Finset.sum_range_succ']
      simp only [mul_zero, Nat.sub_zero, show m + 2 - 1 = m + 1 by omega, add_comm]
      refine congrArg₂ (· + ·) (by congr 2; push_cast; ring) <|
        Finset.sum_congr rfl fun l _ ↦ by rw [show m + 1 - 2 * (l + 1) = m - 1 - 2 * l by omega]

/-- Parity-filtered form of the Legendre derivative expansion:
$P_k'(X) = \sum_{\substack{0 \le r < k \\ \mathrm{Odd}(k - r)}} (2r + 1) P_r(X)$. -/
theorem derivative_legendre_eq_sum_odd (k : ℕ) :
    derivative (legendre k) =
      ∑ r ∈ (Finset.range k).filter (fun r ↦ Odd (k - r)),
        C (2 * (r : ℝ) + 1) * legendre r := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp [Finset.filter_singleton]
    | m + 2 =>
      rw [eq_add_of_sub_eq' (derivative_legendre_succ_two_sub m), ih m (by omega)]
      have hfil : (Finset.range (m + 2)).filter (fun r ↦ Odd (m + 2 - r)) =
          insert (m + 1) ((Finset.range m).filter (fun r ↦ Odd (m - r))) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.odd_iff]
        omega
      rw [hfil, Finset.sum_insert (by simp), add_comm]
      refine congrArg (· + _) ?_; congr 2; push_cast; ring

/-- Endpoint evaluation of the Legendre derivative weights:
$\sum_{l=0}^{\lfloor (k-1)/2 \rfloor} (2(k - 1 - 2l) + 1) = k(k + 1)/2$. -/
theorem sum_legendre_deriv_weights (k : ℕ) :
    ∑ l ∈ Finset.range ((k + 1) / 2), (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) =
      (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => norm_num
    | m + 2 =>
      rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, Finset.sum_range_succ',
        Finset.sum_congr rfl fun l _ ↦ by rw [show m + 2 - 1 - 2 * (l + 1) =
          m - 1 - 2 * l by omega],
        ih m (by omega)]
      simp only [mul_zero, Nat.sub_zero, show m + 2 - 1 = m + 1 by omega]; push_cast; ring

end LegendreDerivative

section L2HilbertSpace

/-- Mathlib's canonical real Hilbert space $L^2([-1, 1], dx)$. -/
abbrev oscL2 : Type := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Every function continuous on `[-1, 1]` belongs to $L^2([-1, 1], dx)$. -/
theorem memLp_oscL2_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MeasureTheory.MemLp f 2 (volume.restrict (Icc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MeasureTheory.MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hC x hx

/-- Canonical map sending a function continuous on `[-1, 1]` to its class in `oscL2`. -/
def toOscL2 (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) : oscL2 :=
  (memLp_oscL2_of_continuousOn hf).toLp f

lemma toOscL2_def (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    toOscL2 f hf = (memLp_oscL2_of_continuousOn hf).toLp f := by rfl

/-- The `oscL2` class `toOscL2 f hf` agrees with `f` almost everywhere on `[-1, 1]`. -/
theorem coeFn_toOscL2 (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    (toOscL2 f hf : ℝ → ℝ) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] f :=
  (memLp_oscL2_of_continuousOn hf).coeFn_toLp

/-- On functions continuous on `[-1, 1]`, `oscInner f g` equals the `oscL2` inner product. -/
theorem oscInner_eq_inner_toOscL2 {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    oscInner f g = ⟪toOscL2 f hf, toOscL2 g hg⟫_ℝ := by
  rw [L2.inner_def, oscInner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_toOscL2 f hf, coeFn_toOscL2 g hg] with x hfx hgx
  rw [hfx, hgx, Real.inner_apply]

/-- Every element of `oscTrigSpan ω N` is continuous on `ℝ`. -/
theorem continuous_of_mem_oscTrigSpan {ω : ℝ} {N : ℕ} {f : ℝ → ℝ} (hf : f ∈ oscTrigSpan ω N) :
    Continuous f := by
  obtain ⟨P, Q, _, _, rfl⟩ := (mem_oscTrigSpan_iff ω N f).mp hf; exact continuous_oscPolyTrig ω P Q

/-- Canonical linear embedding of `oscTrigSpan ω N` into the Hilbert space `oscL2`. -/
def oscTrigSpanToOscL2 (ω : ℝ) (N : ℕ) : oscTrigSpan ω N →ₗ[ℝ] oscL2 where
  toFun f := toOscL2 f.1 (continuous_of_mem_oscTrigSpan f.2).continuousOn
  map_add' f g := by
    simp only [toOscL2_def, Submodule.coe_add]
    exact MeasureTheory.MemLp.toLp_add _ _
  map_smul' c f := by
    simp only [toOscL2_def, SetLike.val_smul, RingHom.id_apply]
    exact MeasureTheory.MemLp.toLp_const_smul c _

/-- Evaluation formula for `oscTrigSpanToOscL2`. -/
@[simp]
theorem oscTrigSpanToOscL2_apply (ω : ℝ) (N : ℕ) (f : oscTrigSpan ω N) :
    oscTrigSpanToOscL2 ω N f = toOscL2 f.1 (continuous_of_mem_oscTrigSpan f.2).continuousOn := by
  rfl

/-- `oscTrigSpanToOscL2` preserves the inner product, matching `oscL2` with `oscInner`. -/
theorem inner_oscTrigSpanToOscL2 (ω : ℝ) (N : ℕ) (f g : oscTrigSpan ω N) :
    ⟪oscTrigSpanToOscL2 ω N f, oscTrigSpanToOscL2 ω N g⟫_ℝ = oscInner f.1 g.1 := by
  rw [oscTrigSpanToOscL2_apply, oscTrigSpanToOscL2_apply, oscInner_eq_inner_toOscL2]

/-- For every nonzero frequency `ω`, `oscTrigSpanToOscL2 ω N` is injective. -/
theorem oscTrigSpanToOscL2_injective {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Function.Injective (oscTrigSpanToOscL2 ω N) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hinner : oscInner f.1 f.1 = 0 := by
    rw [← inner_oscTrigSpanToOscL2 ω N f f, hf, inner_zero_left]
  have hzero := (oscInner_self_eq_zero_iff (continuous_of_mem_oscTrigSpan f.2).continuousOn).mp
    hinner
  obtain ⟨P, Q, _, _, hPQ⟩ := (mem_oscTrigSpan_iff ω N f.1).mp f.2
  obtain ⟨rfl, rfl⟩ := (oscPolyTrig_eq_zero_on_Icc_iff hω P Q).mp (hPQ ▸ hzero)
  ext x; rw [hPQ, oscPolyTrig_zero, ZeroMemClass.coe_zero, Pi.zero_apply]

end L2HilbertSpace

end Papers.arxiv_2301_07538
