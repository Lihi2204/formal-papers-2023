module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Models, Global Flows, Static Bifurcation, and Tipping Definitions

Foundational definitions and canonical ODE flow APIs for the one-dimensional non-smooth and
smoothed Stommel-box reductions studied by Budd and Kuske (`arXiv:2305.09902v1`).

## Main declarations

* `Papers.arxiv_2305_09902.driftParam`, `Papers.arxiv_2305_09902.oscForcing`: linear slow-drift
  control parameter `μ(t) = μ₀ - ε t` and periodic forcing `f(t) = A cos(ω t)`.
* `Papers.arxiv_2305_09902.smoothedNonlin`, `Papers.arxiv_2305_09902.nonSmoothVF`,
  `Papers.arxiv_2305_09902.smoothedVF`: smoothed nonlinearity `2 √(α² + x²) - 2 α` (reducing to
  `2 |x|` at `α = 0`) and time-dependent scalar ODE vector fields.
* `Papers.arxiv_2305_09902.nonSmoothSol`, `Papers.arxiv_2305_09902.smoothedSol`: canonical
  global-in-time `C¹` solutions constructed via `ODE.nonautFlowGlobal`.
* `Papers.arxiv_2305_09902.muNSF`, `Papers.arxiv_2305_09902.staticNegEq`,
  `Papers.arxiv_2305_09902.staticPosEq`: static non-smooth fold bifurcation at `μ = 0` and
  equilibria `∓ μ / 2`, together with exponential attraction/divergence regimes.
* `Papers.arxiv_2305_09902.IsTippingAt`, `Papers.arxiv_2305_09902.tippingTime`,
  `Papers.arxiv_2305_09902.tippingMu`, `Papers.arxiv_2305_09902.nonSmoothTippingTime`,
  `Papers.arxiv_2305_09902.nonSmoothTippingMu`: tipping predicate `x(t) = K > 0 ∧ x'(t) > 0`,
  canonical first-hitting time of threshold `K`, and corresponding parameter value `μ(t_TP)`.
* `Papers.arxiv_2305_09902.grazingMu`, `Papers.arxiv_2305_09902.cyclicFoldMu`,
  `Papers.arxiv_2305_09902.smoothedCyclicFoldMu`, `Papers.arxiv_2305_09902.airyFirstZero`:
  grazing threshold `A / √(1 + ω² / 4)`, intrinsic periodic-orbit existence thresholds, and first
  reversed Airy zero `c₀ = Real.airyAiNegZero 1` (`1 < c₀`).

## Source correspondence

* `final1D.tex`, Section 1.2, equations `\label{c10}`, and `\label{c11}`: non-smooth and
  smoothed ODE models, static equilibria, and
  exponential divergence for `μ < 0`.
* `final1D.tex`, Section 1.3, equations `\label{1.7}` and `\label{Kcond}`: reversed Airy zero `c₀`
  and threshold-crossing definition of tipping `(t_TP, μ_TP)`.
* `final1D.tex`, Section 3.1, equation `\label{n3}`: grazing parameter `μ_G` and intrinsic cyclic
  fold threshold `μ_CF`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology Asymptotics

/-! ### 1. Control Parameter, Periodic Forcing, and Smoothed Nonlinearity -/

/-- Linearly drifting control parameter `μ(t) = μ₀ - ε * t`. -/
def driftParam (μ₀ ε t : ℝ) : ℝ :=
  μ₀ - ε * t

theorem driftParam_def (μ₀ ε : ℝ) : driftParam μ₀ ε = fun t ↦ μ₀ - ε * t := by rfl

@[simp, grind =]
theorem driftParam_apply (μ₀ ε t : ℝ) : driftParam μ₀ ε t = μ₀ - ε * t := by rfl

/-- Time derivative `dμ/dt = -ε` of `driftParam μ₀ ε`. -/
theorem hasDerivAt_driftParam (μ₀ ε t : ℝ) :
    HasDerivAt (driftParam μ₀ ε) (-ε) t := by
  have h : HasDerivAt (fun s ↦ μ₀ - ε * s) (-ε) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_sub μ₀
  simpa only [driftParam_def] using h

/-- Periodic seasonal forcing `f(t) = A * cos(ω * t)`. -/
noncomputable def oscForcing (A ω t : ℝ) : ℝ :=
  A * Real.cos (ω * t)

theorem oscForcing_def (A ω : ℝ) : oscForcing A ω = fun t ↦ A * Real.cos (ω * t) := by rfl

@[simp, grind =]
theorem oscForcing_apply (A ω t : ℝ) : oscForcing A ω t = A * Real.cos (ω * t) := by rfl

/-- Periodicity of `oscForcing A ω` with period `2 * π / ω` for `ω ≠ 0`. -/
theorem periodic_oscForcing {ω : ℝ} (A : ℝ) (hω : ω ≠ 0) :
    Function.Periodic (oscForcing A ω) (2 * Real.pi / ω) := by
  intro t
  have hmul : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    field_simp [hω]
  simp [oscForcing_apply, hmul, Real.cos_add_two_pi]

/-- Uniform amplitude bound `|oscForcing A ω t| ≤ |A|`. -/
theorem abs_oscForcing_le (A ω t : ℝ) : |oscForcing A ω t| ≤ |A| := by
  rw [oscForcing_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)

/-- Static non-smooth fold bifurcation value `μ_NSF = 0`. -/
def muNSF : ℝ := 0

theorem muNSF_def : muNSF = 0 := by rfl

@[simp, grind =]
theorem muNSF_eq_zero : muNSF = 0 := by rfl

/-- Smoothed fold nonlinearity `2 * √(α² + x²) - 2 * α`, reducing to `2 * |x|` when `α = 0`. -/
noncomputable def smoothedNonlin (α x : ℝ) : ℝ :=
  2 * Real.sqrt (α ^ 2 + x ^ 2) - 2 * α

theorem smoothedNonlin_def (α x : ℝ) :
    smoothedNonlin α x = 2 * Real.sqrt (α ^ 2 + x ^ 2) - 2 * α := by rfl

@[simp, grind =]
theorem smoothedNonlin_apply (α x : ℝ) :
    smoothedNonlin α x = 2 * Real.sqrt (α ^ 2 + x ^ 2) - 2 * α := by rfl

/-- At `α = 0`, `smoothedNonlin 0 x = 2 * |x|`. -/
@[grind =]
theorem smoothedNonlin_zero_left (x : ℝ) : smoothedNonlin 0 x = 2 * |x| := by
  simp [smoothedNonlin_apply, Real.sqrt_sq_eq_abs]

/-- At `x = 0` and `α ≥ 0`, `smoothedNonlin α 0 = 0`. -/
theorem smoothedNonlin_zero_right {α : ℝ} (hα : 0 ≤ α) : smoothedNonlin α 0 = 0 := by
  simp [smoothedNonlin_apply, Real.sqrt_sq hα]

/-- Evenness `smoothedNonlin α (-x) = smoothedNonlin α x`. -/
@[grind =]
theorem smoothedNonlin_neg (α x : ℝ) : smoothedNonlin α (-x) = smoothedNonlin α x := by
  simp [smoothedNonlin_apply]

/-- Rationalized form `smoothedNonlin α x = 2 * x² / (√(α² + x²) + α)` for `α ≥ 0` and
`(α, x) ≠ (0, 0)`. -/
theorem smoothedNonlin_eq_div {α x : ℝ} (hα : 0 ≤ α) (hne : α ≠ 0 ∨ x ≠ 0) :
    smoothedNonlin α x = 2 * x ^ 2 / (Real.sqrt (α ^ 2 + x ^ 2) + α) := by
  have hsum : 0 < α ^ 2 + x ^ 2 := by
    rcases hne with hα_ne | hx_ne <;> positivity
  have hden : 0 < Real.sqrt (α ^ 2 + x ^ 2) + α :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hsum) hα
  rw [eq_div_iff hden.ne', smoothedNonlin_def]
  have hsq : Real.sqrt (α ^ 2 + x ^ 2) ^ 2 = α ^ 2 + x ^ 2 :=
    Real.sq_sqrt (by positivity)
  linarith [show (2 * Real.sqrt (α ^ 2 + x ^ 2) - 2 * α) * (Real.sqrt (α ^ 2 + x ^ 2) + α) =
      2 * Real.sqrt (α ^ 2 + x ^ 2) ^ 2 - 2 * α ^ 2 by ring]

/-- Nonnegativity `0 ≤ smoothedNonlin α x` for `α ≥ 0`. -/
theorem smoothedNonlin_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : 0 ≤ smoothedNonlin α x := by
  have hsq : α ≤ Real.sqrt (α ^ 2 + x ^ 2) := by
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα).symm
      _ ≤ Real.sqrt (α ^ 2 + x ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  rw [smoothedNonlin_apply]
  linarith

/-- Strict positivity `0 < smoothedNonlin α x` for `α ≥ 0` and `x ≠ 0`. -/
theorem smoothedNonlin_pos {α x : ℝ} (hα : 0 ≤ α) (hx : x ≠ 0) : 0 < smoothedNonlin α x := by
  rw [smoothedNonlin_eq_div hα (Or.inr hx)]
  have hrt : 0 < Real.sqrt (α ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (by positivity) (by linarith)

/-- Upper bound `smoothedNonlin α x ≤ 2 * |x|` for `α ≥ 0`. -/
theorem smoothedNonlin_le_two_abs {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    smoothedNonlin α x ≤ 2 * |x| := by
  have hle : Real.sqrt (α ^ 2 + x ^ 2) ≤ α + |x| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ α + |x|)]
    refine Real.sqrt_le_sqrt ?_
    have hmul : 0 ≤ 2 * α * |x| := by positivity
    linarith [sq_abs x]
  linarith [smoothedNonlin_def α x]

/-- Strict decrease of `smoothedNonlin α x` in `α ≥ 0` whenever `x ≠ 0`. -/
theorem smoothedNonlin_lt_of_lt {α₁ α₂ x : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (hx : x ≠ 0) :
    smoothedNonlin α₂ x < smoothedNonlin α₁ x := by
  have hα₂ : 0 ≤ α₂ := hα₁.trans hα.le
  rw [smoothedNonlin_eq_div hα₁ (Or.inr hx), smoothedNonlin_eq_div hα₂ (Or.inr hx)]
  have hrt₁ : 0 < Real.sqrt (α₁ ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_le : Real.sqrt (α₁ ^ 2 + x ^ 2) < Real.sqrt (α₂ ^ 2 + x ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- Monotone decrease `smoothedNonlin α₂ x ≤ smoothedNonlin α₁ x` for `0 ≤ α₁ ≤ α₂`. -/
theorem smoothedNonlin_le_of_le {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (x : ℝ) :
    smoothedNonlin α₂ x ≤ smoothedNonlin α₁ x := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact le_rfl
  · by_cases hx : x = 0
    · rw [hx, smoothedNonlin_zero_right hα₁, smoothedNonlin_zero_right (hα₁.trans hlt.le)]
    · exact (smoothedNonlin_lt_of_lt hα₁ hlt hx).le

/-- Global `2`-Lipschitz bound `|smoothedNonlin α x - smoothedNonlin α y| ≤ 2 * |x - y|`. -/
theorem abs_smoothedNonlin_sub_le (α x y : ℝ) :
    |smoothedNonlin α x - smoothedNonlin α y| ≤ 2 * |x - y| := by
  have hdiff : smoothedNonlin α x - smoothedNonlin α y =
      2 * (Real.sqrt (α ^ 2 + x ^ 2) - Real.sqrt (α ^ 2 + y ^ 2)) := by
    simp only [smoothedNonlin_apply]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have htri₁ : Real.sqrt (α ^ 2 + x ^ 2) ≤ Real.sqrt (α ^ 2 + y ^ 2) + |x - y| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (α ^ 2 + y ^ 2) + |x - y|)]
    refine Real.sqrt_le_sqrt ?_
    have hsy : Real.sqrt (α ^ 2 + y ^ 2) ^ 2 = α ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hdirect : y * (x - y) ≤ Real.sqrt (α ^ 2 + y ^ 2) * |x - y| := by
      calc y * (x - y) ≤ |y * (x - y)| := le_abs_self _
        _ = |y| * |x - y| := abs_mul y (x - y)
        _ ≤ Real.sqrt (α ^ 2 + y ^ 2) * |x - y| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [← Real.sqrt_sq_eq_abs y]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
    have habs_sq : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs (x - y)
    nlinarith
  have htri₂ : Real.sqrt (α ^ 2 + y ^ 2) ≤ Real.sqrt (α ^ 2 + x ^ 2) + |x - y| := by
    rw [abs_sub_comm]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (α ^ 2 + x ^ 2) + |y - x|)]
    refine Real.sqrt_le_sqrt ?_
    have hsx : Real.sqrt (α ^ 2 + x ^ 2) ^ 2 = α ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
    have hdirect : x * (y - x) ≤ Real.sqrt (α ^ 2 + x ^ 2) * |y - x| := by
      calc x * (y - x) ≤ |x * (y - x)| := le_abs_self _
        _ = |x| * |y - x| := abs_mul x (y - x)
        _ ≤ Real.sqrt (α ^ 2 + x ^ 2) * |y - x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [← Real.sqrt_sq_eq_abs x]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
    have habs_sq : |y - x| ^ 2 = (y - x) ^ 2 := sq_abs (y - x)
    nlinarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Derivative of `smoothedNonlin α` in `x` when `α ≠ 0`. -/
theorem hasDerivAt_smoothedNonlin_right {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (smoothedNonlin α) (2 * x / Real.sqrt (α ^ 2 + x ^ 2)) x := by
  have hpos : 0 < α ^ 2 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun y : ℝ ↦ α ^ 2 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add (α ^ 2)).congr_deriv (by ring)
  have hrt := (hsq.sqrt hpos.ne').const_mul 2
  have hsub := hrt.sub_const (2 * α)
  have hfn : (fun y : ℝ ↦ 2 * Real.sqrt (α ^ 2 + y ^ 2) - 2 * α) = smoothedNonlin α := by
    ext y; rw [smoothedNonlin_apply]
  rw [hfn] at hsub
  refine hsub.congr_deriv ?_
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

/-- Derivative of `α ↦ smoothedNonlin α x` when `α > 0`. -/
theorem hasDerivAt_smoothedNonlin_left {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun a : ℝ ↦ smoothedNonlin a x) (2 * α / Real.sqrt (α ^ 2 + x ^ 2) - 2) α := by
  have hpos : 0 < α ^ 2 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun a : ℝ ↦ a ^ 2 + x ^ 2) (2 * α) α :=
    ((hasDerivAt_pow 2 α).add_const (x ^ 2)).congr_deriv (by ring)
  have hrt := (hsq.sqrt hpos.ne').const_mul 2
  have hsub := hrt.sub ((hasDerivAt_id α).const_mul 2)
  have hfn : ((fun y : ℝ ↦ 2 * Real.sqrt (y ^ 2 + x ^ 2)) - fun y : ℝ ↦ 2 * id y) =
      fun a ↦ smoothedNonlin a x := by
    ext a; rw [Pi.sub_apply, id_eq, smoothedNonlin_apply]
  rw [hfn] at hsub
  refine hsub.congr_deriv ?_
  have hne : Real.sqrt (α ^ 2 + x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  simp only [mul_one]
  congr 1
  field_simp [hne]

/-! ### 2. Vector Fields and Canonical Global-in-Time Solutions -/

/-- Non-smooth scalar ODE vector field `F₀(t, x) = 2 * |x| - μ(t) + f(t)`. -/
def nonSmoothVF (μ f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * |x| - μ t + f t

theorem nonSmoothVF_def (μ f : ℝ → ℝ) :
    nonSmoothVF μ f = fun t x ↦ 2 * |x| - μ t + f t := by rfl

@[simp, grind =]
theorem nonSmoothVF_apply (μ f : ℝ → ℝ) (t x : ℝ) :
    nonSmoothVF μ f t x = 2 * |x| - μ t + f t := by rfl

/-- Smoothed scalar ODE vector field `F_α(t, x) = 2 √(α² + x²) - 2 α - μ(t) + f(t)`. -/
noncomputable def smoothedVF (α : ℝ) (μ f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  smoothedNonlin α x - μ t + f t

theorem smoothedVF_def (α : ℝ) (μ f : ℝ → ℝ) :
    smoothedVF α μ f = fun t x ↦ smoothedNonlin α x - μ t + f t := by rfl

@[simp, grind =]
theorem smoothedVF_apply (α : ℝ) (μ f : ℝ → ℝ) (t x : ℝ) :
    smoothedVF α μ f t x = smoothedNonlin α x - μ t + f t := by rfl

@[simp, grind =]
theorem smoothedVF_zero (μ f : ℝ → ℝ) : smoothedVF 0 μ f = nonSmoothVF μ f := by
  ext t x
  rw [smoothedVF_apply, nonSmoothVF_apply, smoothedNonlin_zero_left]

/-- Joint continuity of `uncurry (smoothedVF α μ f)` when `μ` and `f` are continuous. -/
theorem continuous_uncurry_smoothedVF (α : ℝ) {μ f : ℝ → ℝ}
    (hμ : Continuous μ) (hf : Continuous f) :
    Continuous (uncurry (smoothedVF α μ f)) := by
  have hnl : Continuous (fun p : ℝ × ℝ ↦ smoothedNonlin α p.2) := by
    simp only [smoothedNonlin_apply]
    fun_prop
  have hfn : uncurry (smoothedVF α μ f) =
      fun p : ℝ × ℝ ↦ smoothedNonlin α p.2 - μ p.1 + f p.1 := by
    ext ⟨t, x⟩; rfl
  rw [hfn]
  exact (hnl.sub (hμ.comp continuous_fst)).add (hf.comp continuous_fst)

/-- Joint continuity of `uncurry (nonSmoothVF μ f)` when `μ` and `f` are continuous. -/
theorem continuous_uncurry_nonSmoothVF {μ f : ℝ → ℝ} (hμ : Continuous μ) (hf : Continuous f) :
    Continuous (uncurry (nonSmoothVF μ f)) := by
  rw [← smoothedVF_zero]
  exact continuous_uncurry_smoothedVF 0 hμ hf

/-- Uniform `2`-Lipschitz property of `smoothedVF α μ f t` in state `x`. -/
theorem norm_smoothedVF_sub_le (α : ℝ) (μ f : ℝ → ℝ) (t x y : ℝ) :
    ‖smoothedVF α μ f t x - smoothedVF α μ f t y‖ ≤ 2 * ‖x - y‖ := by
  have hsub : smoothedVF α μ f t x - smoothedVF α μ f t y =
      smoothedNonlin α x - smoothedNonlin α y := by
    rw [smoothedVF_apply, smoothedVF_apply]; ring
  simpa only [Real.norm_eq_abs, hsub] using abs_smoothedNonlin_sub_le α x y

/-- Uniform `2`-Lipschitz property of `nonSmoothVF μ f t` in state `x`. -/
theorem norm_nonSmoothVF_sub_le (μ f : ℝ → ℝ) (t x y : ℝ) :
    ‖nonSmoothVF μ f t x - nonSmoothVF μ f t y‖ ≤ 2 * ‖x - y‖ := by
  simpa only [smoothedVF_zero] using norm_smoothedVF_sub_le 0 μ f t x y

/-- Canonical global solution `x(t)` of the smoothed forced-drift system
`dx/dt = 2 √(α² + x²) - 2 α - (μ₀ - ε t) + A cos(ω t)` with `x(0) = x₀`. -/
noncomputable def smoothedSol (α μ₀ ε A ω x₀ : ℝ) : ℝ → ℝ :=
  ODE.nonautFlowGlobal (smoothedVF α (driftParam μ₀ ε) (oscForcing A ω)) 0 x₀

theorem smoothedSol_def (α μ₀ ε A ω x₀ : ℝ) :
    smoothedSol α μ₀ ε A ω x₀ =
      ODE.nonautFlowGlobal (smoothedVF α (driftParam μ₀ ε) (oscForcing A ω)) 0 x₀ := by rfl

/-- Canonical global solution `x(t)` of the non-smooth forced-drift system
`dx/dt = 2 |x| - (μ₀ - ε t) + A cos(ω t)` with `x(0) = x₀`. -/
noncomputable def nonSmoothSol (μ₀ ε A ω x₀ : ℝ) : ℝ → ℝ :=
  ODE.nonautFlowGlobal (nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω)) 0 x₀

theorem nonSmoothSol_def (μ₀ ε A ω x₀ : ℝ) :
    nonSmoothSol μ₀ ε A ω x₀ =
      ODE.nonautFlowGlobal (nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω)) 0 x₀ := by rfl

@[simp, grind =]
theorem smoothedSol_zero_alpha (μ₀ ε A ω x₀ : ℝ) :
    smoothedSol 0 μ₀ ε A ω x₀ = nonSmoothSol μ₀ ε A ω x₀ := by
  simp [smoothedSol_def, nonSmoothSol_def]

@[simp, grind =]
theorem smoothedSol_zero_time (α μ₀ ε A ω x₀ : ℝ) :
    smoothedSol α μ₀ ε A ω x₀ 0 = x₀ := by
  rw [smoothedSol_def]
  exact ODE.nonautFlowGlobal_init _ 0 x₀

@[simp, grind =]
theorem nonSmoothSol_zero_time (μ₀ ε A ω x₀ : ℝ) :
    nonSmoothSol μ₀ ε A ω x₀ 0 = x₀ := by
  rw [nonSmoothSol_def]
  exact ODE.nonautFlowGlobal_init _ 0 x₀

private lemma continuous_driftParam (μ₀ ε : ℝ) : Continuous (driftParam μ₀ ε) := by
  unfold driftParam; fun_prop

private lemma continuous_oscForcing (A ω : ℝ) : Continuous (oscForcing A ω) := by
  unfold oscForcing; fun_prop

/-- Every `smoothedSol α μ₀ ε A ω x₀` satisfies its ODE everywhere on `ℝ`. -/
theorem hasDerivAt_smoothedSol (α μ₀ ε A ω x₀ t : ℝ) :
    HasDerivAt (smoothedSol α μ₀ ε A ω x₀)
      (smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) t (smoothedSol α μ₀ ε A ω x₀ t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal
    (continuous_uncurry_smoothedVF α (continuous_driftParam μ₀ ε) (continuous_oscForcing A ω))
    (norm_smoothedVF_sub_le α _ _) 0 x₀ t

/-- Every `nonSmoothSol μ₀ ε A ω x₀` satisfies its ODE everywhere on `ℝ`. -/
theorem hasDerivAt_nonSmoothSol (μ₀ ε A ω x₀ t : ℝ) :
    HasDerivAt (nonSmoothSol μ₀ ε A ω x₀)
      (nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) t (nonSmoothSol μ₀ ε A ω x₀ t)) t := by
  rw [← smoothedSol_zero_alpha, ← smoothedVF_zero]
  exact hasDerivAt_smoothedSol 0 μ₀ ε A ω x₀ t

/-- Pointwise `deriv` formula for `smoothedSol`. -/
theorem deriv_smoothedSol (α μ₀ ε A ω x₀ t : ℝ) :
    deriv (smoothedSol α μ₀ ε A ω x₀) t =
      smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) t (smoothedSol α μ₀ ε A ω x₀ t) :=
  (hasDerivAt_smoothedSol α μ₀ ε A ω x₀ t).deriv

/-- Pointwise `deriv` formula for `nonSmoothSol`. -/
theorem deriv_nonSmoothSol (μ₀ ε A ω x₀ t : ℝ) :
    deriv (nonSmoothSol μ₀ ε A ω x₀) t =
      nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) t (nonSmoothSol μ₀ ε A ω x₀ t) :=
  (hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ t).deriv

/-- Continuity of `smoothedSol α μ₀ ε A ω x₀` on `ℝ`. -/
theorem continuous_smoothedSol (α μ₀ ε A ω x₀ : ℝ) :
    Continuous (smoothedSol α μ₀ ε A ω x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothedSol α μ₀ ε A ω x₀ t).continuousAt

/-- Continuity of `nonSmoothSol μ₀ ε A ω x₀` on `ℝ`. -/
theorem continuous_nonSmoothSol (μ₀ ε A ω x₀ : ℝ) :
    Continuous (nonSmoothSol μ₀ ε A ω x₀) := by
  rw [← smoothedSol_zero_alpha]; exact continuous_smoothedSol 0 μ₀ ε A ω x₀

/-- Forward ray solution certificate `ODE.IsGlobalODESolutionIci` for `smoothedSol`. -/
theorem isGlobalODESolutionIci_smoothedSol (α μ₀ ε A ω x₀ : ℝ) :
    ODE.IsGlobalODESolutionIci (smoothedVF α (driftParam μ₀ ε) (oscForcing A ω)) x₀
      (smoothedSol α μ₀ ε A ω x₀) :=
  ODE.isGlobalODESolutionIci_iff.mpr
    ⟨(continuous_smoothedSol α μ₀ ε A ω x₀).continuousOn,
      smoothedSol_zero_time α μ₀ ε A ω x₀,
      fun t _ ↦ (hasDerivAt_smoothedSol α μ₀ ε A ω x₀ t).hasDerivWithinAt⟩

/-- Forward ray solution certificate `ODE.IsGlobalODESolutionIci` for `nonSmoothSol`. -/
theorem isGlobalODESolutionIci_nonSmoothSol (μ₀ ε A ω x₀ : ℝ) :
    ODE.IsGlobalODESolutionIci (nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω)) x₀
      (nonSmoothSol μ₀ ε A ω x₀) := by
  rw [← smoothedSol_zero_alpha, ← smoothedVF_zero]
  exact isGlobalODESolutionIci_smoothedSol 0 μ₀ ε A ω x₀

/-- Global uniqueness on `ℝ` for solutions of the smoothed ODE. -/
theorem eq_smoothedSol_of_hasDerivAt {α μ₀ ε A ω x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) t (γ t)) t)
    (t : ℝ) :
    γ t = smoothedSol α μ₀ ε A ω x₀ t :=
  ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (continuous_uncurry_smoothedVF α (continuous_driftParam μ₀ ε) (continuous_oscForcing A ω))
    (norm_smoothedVF_sub_le α _ _) hγ₀ hγ t

/-- Global uniqueness on `ℝ` for solutions of the non-smooth ODE. -/
theorem eq_nonSmoothSol_of_hasDerivAt {μ₀ ε A ω x₀ : ℝ} {γ : ℝ → ℝ}
    (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) t (γ t)) t)
    (t : ℝ) :
    γ t = nonSmoothSol μ₀ ε A ω x₀ t := by
  rw [← smoothedSol_zero_alpha]
  exact eq_smoothedSol_of_hasDerivAt hγ₀ (by simpa only [smoothedVF_zero]) t

/-- Forward uniqueness on `[0, T]` for solutions of the smoothed ODE. -/
theorem eqOn_smoothedSol_of_hasDerivWithinAt {α μ₀ ε A ω x₀ T : ℝ} {γ : ℝ → ℝ} (hT : 0 ≤ T)
    (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt γ (smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) t (γ t)) (Icc 0 T) t) :
    EqOn γ (smoothedSol α μ₀ ε A ω x₀) (Icc 0 T) := by
  intro t ht
  have hF_cont := (continuous_uncurry_smoothedVF α (continuous_driftParam μ₀ ε)
    (continuous_oscForcing A ω)).continuousOn (s := Icc 0 T ×ˢ univ)
  have hF_lip : ∀ τ ∈ Icc 0 T, ∀ x y,
      ‖smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) τ x -
        smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) τ y‖ ≤ 2 * ‖x - y‖ :=
    fun τ _ x y ↦ norm_smoothedVF_sub_le α _ _ τ x y
  rw [smoothedSol_def,
    ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ ht hF_cont hF_lip x₀]
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hT⟩ hF_cont hF_lip hγ_cont hγ₀ hγ ht

/-- Forward uniqueness on `[0, T]` for solutions of the non-smooth ODE. -/
theorem eqOn_nonSmoothSol_of_hasDerivWithinAt {μ₀ ε A ω x₀ T : ℝ} {γ : ℝ → ℝ} (hT : 0 ≤ T)
    (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt γ (nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) t (γ t)) (Icc 0 T) t) :
    EqOn γ (nonSmoothSol μ₀ ε A ω x₀) (Icc 0 T) := by
  rw [← smoothedSol_zero_alpha]
  exact eqOn_smoothedSol_of_hasDerivWithinAt hT hγ_cont hγ₀ (by simpa only [smoothedVF_zero])

/-! ### 3. Static Equilibria and Non-Smooth Fold Bifurcation (`final1D.tex` §1.2) -/

/-- Stable static equilibrium branch `x⁻ = -μ / 2` for `μ > 0`. -/
noncomputable def staticNegEq (μ : ℝ) : ℝ := -μ / 2

theorem staticNegEq_def (μ : ℝ) : staticNegEq μ = -μ / 2 := by rfl

@[simp, grind =]
theorem staticNegEq_apply (μ : ℝ) : staticNegEq μ = -μ / 2 := by rfl

/-- Unstable static equilibrium branch `x⁺ = μ / 2` for `μ > 0`. -/
noncomputable def staticPosEq (μ : ℝ) : ℝ := μ / 2

theorem staticPosEq_def (μ : ℝ) : staticPosEq μ = μ / 2 := by rfl

@[simp, grind =]
theorem staticPosEq_apply (μ : ℝ) : staticPosEq μ = μ / 2 := by rfl

/-- Static equilibria of `dx/dt = 2 |x| - μ`: two equilibria `∓ μ / 2` for `μ > 0`, coalescing at
`μ = muNSF = 0`, and none for `μ < 0`. -/
theorem static_equilibria_iff (μ x : ℝ) :
    (2 * |x| - μ = 0 ↔
      (0 < μ ∧ (x = staticNegEq μ ∨ x = staticPosEq μ)) ∨
      (μ = muNSF ∧ x = 0)) := by
  simp only [staticNegEq_apply, staticPosEq_apply, muNSF_eq_zero]
  constructor
  · intro h
    have hμ : 0 ≤ μ := by linarith [abs_nonneg x]
    rcases eq_or_lt_of_le hμ with rfl | hpos
    · have hx : |x| = 0 := by linarith
      exact Or.inr ⟨rfl, abs_eq_zero.mp hx⟩
    · refine Or.inl ⟨hpos, ?_⟩
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h; exact Or.inr (by linarith)
      · rw [abs_of_neg hx] at h; exact Or.inl (by linarith)
  · rintro (⟨hpos, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
    · simp

/-- For constant `μ < 0` and zero forcing, no fixed point exists and every trajectory diverges
exponentially as `x(t) ~ C * exp (2 * t)` with `C > 0` as `t → +∞`. -/
theorem static_neg_mu_exp_divergence {μ : ℝ} (hμ : μ < 0) (x₀ : ℝ) :
    (∀ x : ℝ, 2 * |x| - μ ≠ 0) ∧
    ∃ C > 0, (nonSmoothSol μ 0 0 0 x₀) ~[atTop] (fun t ↦ C * Real.exp (2 * t)) := by
  refine ⟨fun x hx ↦ by linarith [abs_nonneg x], ?_⟩
  let sol := nonSmoothSol μ 0 0 0 x₀
  have hsol_d (t : ℝ) : HasDerivAt sol (2 * |sol t| - μ) t := by
    simpa [nonSmoothVF_apply, driftParam_apply, oscForcing_apply] using
      hasDerivAt_nonSmoothSol μ 0 0 0 x₀ t
  -- Since `sol'(t) ≥ -μ > 0`, `sol` exceeds `1` at some time `T ≥ 0`.
  have hgrow : ∀ t ≥ 0, x₀ + (-μ) * t ≤ sol t := by
    intro t ht
    have hline : ∀ s, HasDerivAt (fun r ↦ x₀ + (-μ) * r) (-μ) s := fun s ↦ by
      simpa using ((hasDerivAt_id s).const_mul (-μ)).const_add x₀
    have hsub := ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
      (F := fun _ _ ↦ -μ) le_rfl
      (by fun_prop : ContinuousOn (fun s ↦ x₀ + (-μ) * s) (Icc 0 t))
      (continuous_nonSmoothSol μ 0 0 0 x₀).continuousOn
      (fun s _ ↦ hline s)
      (fun s _ ↦ hsol_d s)
      (fun _ _ _ _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl)
      (fun s _ ↦ by linarith [abs_nonneg (sol s)])
      (by simp)
    exact hsub t ⟨ht, le_rfl⟩
  let T : ℝ := max 0 ((1 - x₀) / (-μ))
  have hT_nonneg : 0 ≤ T := le_max_left _ _
  have hsol_T : 1 ≤ sol T := by
    have h1 : (1 - x₀) / (-μ) ≤ T := le_max_right _ _
    have h2 : 1 - x₀ ≤ T * (-μ) := (div_le_iff₀ (neg_pos.mpr hμ)).mp h1
    linarith [hgrow T hT_nonneg]
  have hsol_ge_one : ∀ t ≥ T, 1 ≤ sol t := by
    intro t ht
    have hmono : Monotone sol := monotone_of_deriv_nonneg
      (fun s ↦ (hsol_d s).differentiableAt)
      (fun s ↦ by rw [(hsol_d s).deriv]; linarith [abs_nonneg (sol s)])
    exact hsol_T.trans (hmono ht)
  -- For `t ≥ T`, `sol t ≥ 1 > 0`, so `(sol(t) - μ/2) * exp(-2t)` is constant!
  let C : ℝ := (sol T - μ / 2) * Real.exp (-2 * T)
  have hC_pos : 0 < C := mul_pos (by linarith) (Real.exp_pos _)
  have hexact : ∀ t ≥ T, sol t = μ / 2 + C * Real.exp (2 * t) := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ (sol s - μ / 2) * Real.exp (-2 * s)
    have hg_deriv : ∀ s ∈ Ioo T t, HasDerivAt g 0 s := by
      intro s hs
      have hpos_s : 0 ≤ sol s := by linarith [hsol_ge_one s hs.1.le]
      have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s :=
        ((Real.hasDerivAt_exp _).comp s
          ((hasDerivAt_id s).const_mul (-2))).congr_deriv (by simp; ring)
      refine (((hsol_d s).sub_const (μ / 2)).mul hexp).congr_deriv ?_
      rw [abs_of_nonneg hpos_s]; ring
    have hg_const : g t = g T := by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rfl
      · by_contra hne
        have hg_cont : ContinuousOn g (Icc T t) :=
          (((continuous_nonSmoothSol μ 0 0 0 x₀).sub continuous_const).mul
            (by fun_prop)).continuousOn
        obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope g hlt hg_cont
          (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        rw [(hg_deriv c hc).deriv, eq_comm, div_eq_zero_iff] at hmvc
        rcases hmvc with hnum | hden
        · exact hne (sub_eq_zero.mp hnum)
        · linarith
    have hmul := congrArg (· * Real.exp (2 * t)) hg_const
    dsimp only [g] at hmul
    have hexp_cancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_assoc, hexp_cancel, mul_one] at hmul
    dsimp only [C]
    linarith
  refine ⟨C, hC_pos, ?_⟩
  rw [IsEquivalent, isLittleO_iff_tendsto'
    (Filter.Eventually.of_forall fun t ht ↦ False.elim
      ((mul_ne_zero hC_pos.ne' (Real.exp_ne_zero _)) ht))]
  have hev : (fun t ↦ (sol t - C * Real.exp (2 * t)) / (C * Real.exp (2 * t))) =ᶠ[atTop]
      fun t ↦ (μ / 2 / C) * Real.exp (-(2 * t)) := by
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    rw [hexact t ht, add_sub_cancel_right, Real.exp_neg]
    have hne : Real.exp (2 * t) ≠ 0 := Real.exp_ne_zero _
    have hCne : C ≠ 0 := hC_pos.ne'
    field_simp
  refine (tendsto_congr' hev).mpr ?_
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  simpa using hexp0.const_mul (μ / 2 / C)

/-! ### 4. Tipping Condition, First Hitting Time, and Tipping Parameter (`final1D.tex` §1.3) -/

/-- The trajectory `x` tips at time `t` with threshold `K` (`final1D.tex`, equation `\label{Kcond}`)
when `K > 0`, `x t = K`, and `deriv x t > 0`. -/
def IsTippingAt (K : ℝ) (x : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < K ∧ x t = K ∧ 0 < deriv x t

theorem isTippingAt_def (K : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    IsTippingAt K x t = (0 < K ∧ x t = K ∧ 0 < deriv x t) := by rfl

@[simp, grind =]
theorem isTippingAt_iff {K : ℝ} {x : ℝ → ℝ} {t : ℝ} :
    IsTippingAt K x t ↔ 0 < K ∧ x t = K ∧ 0 < deriv x t := by rfl

/-- Under positive drift rate `ε > 0` and `α ≥ 0`, every trajectory `smoothedSol` grows unboundedly
as `t → +∞` and in particular reaches any threshold `K`. -/
theorem tendsto_smoothedSol_atTop_of_drift_pos {α μ₀ ε A ω x₀ : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) :
    Tendsto (smoothedSol α μ₀ ε A ω x₀) atTop atTop := by
  let sol := smoothedSol α μ₀ ε A ω x₀
  let T₀ : ℝ := max 0 ((μ₀ + |A| + 1) / ε)
  have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
  have hderiv_ge : ∀ s ≥ T₀, 1 ≤ deriv sol s := by
    intro s hs
    rw [deriv_smoothedSol]
    simp only [smoothedVF_apply, driftParam_apply]
    have hnn : 0 ≤ smoothedNonlin α (sol s) := smoothedNonlin_nonneg hα (sol s)
    have hf : -|A| ≤ oscForcing A ω s := by
      linarith [neg_abs_le (oscForcing A ω s), abs_oscForcing_le A ω s]
    have hs' : (μ₀ + |A| + 1) / ε ≤ s := (le_max_right _ _).trans hs
    have hεs : μ₀ + |A| + 1 ≤ ε * s := by nlinarith [(div_le_iff₀ hε).mp hs']
    linarith
  have hlower : ∀ t ≥ T₀, sol T₀ + (t - T₀) ≤ sol t := by
    intro t ht
    have hdiff : ∀ s ∈ Icc T₀ t, DifferentiableAt ℝ sol s :=
      fun s _ ↦ (hasDerivAt_smoothedSol α μ₀ ε A ω x₀ s).differentiableAt
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope sol hlt
        (continuous_smoothedSol α μ₀ ε A ω x₀).continuousOn
        (fun s hs ↦ (hdiff s (Ioo_subset_Icc_self hs)).differentiableWithinAt)
      have hc1 : 1 ≤ deriv sol c := hderiv_ge c hc.1.le
      rw [hmvc, le_div_iff₀ (sub_pos.mpr hlt), one_mul] at hc1
      linarith
  refine tendsto_atTop_mono' atTop (f₁ := fun t ↦ sol T₀ + (t - T₀)) ?_ ?_
  · filter_upwards [eventually_ge_atTop T₀] with t ht using hlower t ht
  · exact tendsto_atTop_add_const_left atTop (sol T₀)
      (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)

/-- Existence of a forward hitting time `t ≥ 0` where `K ≤ smoothedSol α μ₀ ε A ω x₀ t` whenever
`α ≥ 0` and `ε > 0`. -/
theorem exists_hittingTime_smoothedSol {α μ₀ ε A ω x₀ : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (K : ℝ) :
    ∃ t ≥ 0, K ≤ smoothedSol α μ₀ ε A ω x₀ t := by
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp (tendsto_smoothedSol_atTop_of_drift_pos hα hε)) K
  exact ⟨max 0 T, le_max_left _ _, hT (max 0 T) (le_max_right _ _)⟩

/-- Canonical first-hitting tipping time `t_TP = inf {t ≥ 0 | K ≤ x(t)}` for the smoothed system. -/
noncomputable def tippingTime (α μ₀ ε A ω x₀ K : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ K ≤ smoothedSol α μ₀ ε A ω x₀ t}

theorem tippingTime_def (α μ₀ ε A ω x₀ K : ℝ) :
    tippingTime α μ₀ ε A ω x₀ K =
      sInf {t : ℝ | 0 ≤ t ∧ K ≤ smoothedSol α μ₀ ε A ω x₀ t} := by rfl

/-- Canonical tipping control parameter `μ_TP = μ₀ - ε * t_TP` for the smoothed system. -/
noncomputable def tippingMu (α μ₀ ε A ω x₀ K : ℝ) : ℝ :=
  driftParam μ₀ ε (tippingTime α μ₀ ε A ω x₀ K)

theorem tippingMu_def (α μ₀ ε A ω x₀ K : ℝ) :
    tippingMu α μ₀ ε A ω x₀ K = μ₀ - ε * tippingTime α μ₀ ε A ω x₀ K := by rfl

/-- Canonical first-hitting tipping time for the non-smooth system (`α = 0`). -/
noncomputable def nonSmoothTippingTime (μ₀ ε A ω x₀ K : ℝ) : ℝ :=
  tippingTime 0 μ₀ ε A ω x₀ K

theorem nonSmoothTippingTime_def (μ₀ ε A ω x₀ K : ℝ) :
    nonSmoothTippingTime μ₀ ε A ω x₀ K = tippingTime 0 μ₀ ε A ω x₀ K := by rfl

/-- Canonical tipping control parameter `μ_TP = μ₀ - ε * t_TP` for the non-smooth system. -/
noncomputable def nonSmoothTippingMu (μ₀ ε A ω x₀ K : ℝ) : ℝ :=
  tippingMu 0 μ₀ ε A ω x₀ K

theorem nonSmoothTippingMu_def (μ₀ ε A ω x₀ K : ℝ) :
    nonSmoothTippingMu μ₀ ε A ω x₀ K = μ₀ - ε * nonSmoothTippingTime μ₀ ε A ω x₀ K := by rfl

@[simp, grind =]
theorem tippingTime_zero_alpha (μ₀ ε A ω x₀ K : ℝ) :
    tippingTime 0 μ₀ ε A ω x₀ K = nonSmoothTippingTime μ₀ ε A ω x₀ K := by rfl

@[simp, grind =]
theorem tippingMu_zero_alpha (μ₀ ε A ω x₀ K : ℝ) :
    tippingMu 0 μ₀ ε A ω x₀ K = nonSmoothTippingMu μ₀ ε A ω x₀ K := by rfl

/-- Nonnegativity `0 ≤ tippingTime α μ₀ ε A ω x₀ K` when `α ≥ 0` and `ε > 0`. -/
theorem tippingTime_nonneg {α μ₀ ε A ω x₀ : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (K : ℝ) :
    0 ≤ tippingTime α μ₀ ε A ω x₀ K := by
  obtain ⟨t, ht0, htK⟩ :=
    exists_hittingTime_smoothedSol hα hε (μ₀ := μ₀) (A := A) (ω := ω) (x₀ := x₀) K
  rw [tippingTime_def]
  exact le_csInf ⟨t, ht0, htK⟩ fun _ hs ↦ hs.1

/-- Upper bound on `tippingTime` from any `t ≥ 0` with `K ≤ smoothedSol ... t`. -/
theorem tippingTime_le_of_ge {α μ₀ ε A ω x₀ K t : ℝ} (ht : 0 ≤ t)
    (hK : K ≤ smoothedSol α μ₀ ε A ω x₀ t) :
    tippingTime α μ₀ ε A ω x₀ K ≤ t := by
  rw [tippingTime_def]
  exact csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, hK⟩

/-- Strictness prior to `tippingTime`: for every `t ∈ [0, tippingTime)`, `smoothedSol ... t < K`. -/
theorem smoothedSol_lt_of_lt_tippingTime {α μ₀ ε A ω x₀ K t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < tippingTime α μ₀ ε A ω x₀ K) :
    smoothedSol α μ₀ ε A ω x₀ t < K := by
  by_contra! hge
  exact ht.not_ge (tippingTime_le_of_ge ht0 hge)

/-- Exact threshold attainment `smoothedSol ... (tippingTime ...) = K` when `x₀ ≤ K`, `α ≥ 0`,
and `ε > 0`. -/
theorem smoothedSol_tippingTime {α μ₀ ε A ω x₀ K : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hx₀ : x₀ ≤ K) :
    smoothedSol α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) = K := by
  let S := {t : ℝ | 0 ≤ t ∧ K ≤ smoothedSol α μ₀ ε A ω x₀ t}
  obtain ⟨t₁, ht₁0, ht₁K⟩ :=
    exists_hittingTime_smoothedSol hα hε (μ₀ := μ₀) (A := A) (ω := ω) (x₀ := x₀) K
  have hclos : sInf S ∈ closure S := csInf_mem_closure ⟨t₁, ht₁0, ht₁K⟩ ⟨0, fun _ hs ↦ hs.1⟩
  have hclosed : IsClosed S := isClosed_Ici.inter
    (isClosed_le continuous_const (continuous_smoothedSol α μ₀ ε A ω x₀))
  have hmem : tippingTime α μ₀ ε A ω x₀ K ∈ S := by
    rw [tippingTime_def]
    exact hclosed.closure_subset_iff.mpr Subset.rfl hclos
  refine le_antisymm ?_ hmem.2
  rcases eq_or_lt_of_le hmem.1 with heq | hpos
  · simpa [← heq] using hx₀
  · by_contra! hgt
    have hgt' : K < smoothedSol α μ₀ ε A ω x₀ (tippingTime α μ₀ ε A ω x₀ K) := hgt
    have hcont := (continuous_smoothedSol α μ₀ ε A ω x₀).continuousAt.eventually
      (lt_mem_nhds hgt')
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcont
    let t' := max 0 (tippingTime α μ₀ ε A ω x₀ K - δ / 2)
    have ht'_lt : t' < tippingTime α μ₀ ε A ω x₀ K := max_lt hpos (by linarith)
    have hdist : dist t' (tippingTime α μ₀ ε A ω x₀ K) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
      linarith [le_max_right 0 (tippingTime α μ₀ ε A ω x₀ K - δ / 2)]
    exact (smoothedSol_lt_of_lt_tippingTime (le_max_left _ _) ht'_lt).not_ge (hball hdist).le

/-- Strict positivity `0 < tippingTime` when `x₀ < K`, `α ≥ 0`, and `ε > 0`. -/
theorem tippingTime_pos {α μ₀ ε A ω x₀ K : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hx₀ : x₀ < K) :
    0 < tippingTime α μ₀ ε A ω x₀ K := by
  refine lt_of_le_of_ne (tippingTime_nonneg hα hε K) fun h0 ↦ hx₀.ne ?_
  have hsat := smoothedSol_tippingTime (μ₀ := μ₀) (A := A) (ω := ω) hα hε hx₀.le
  simpa [← h0] using hsat

/-- Lower bound `T < tippingTime` whenever `smoothedSol < K` throughout `[0, T]` (`α ≥ 0, ε > 0`).
-/
theorem lt_tippingTime_of_forall_lt {α μ₀ ε A ω x₀ K T : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hT : 0 ≤ T)
    (hlt : ∀ t ∈ Icc 0 T, smoothedSol α μ₀ ε A ω x₀ t < K) :
    T < tippingTime α μ₀ ε A ω x₀ K := by
  have hx₀ : x₀ < K := by simpa using hlt 0 ⟨le_rfl, hT⟩
  by_contra! hle
  have heq := smoothedSol_tippingTime (μ₀ := μ₀) (A := A) (ω := ω) hα hε hx₀.le
  exact (hlt _ ⟨tippingTime_nonneg hα hε K, hle⟩).ne heq

/-- Nonnegative velocity `0 ≤ deriv (smoothedSol ...) (tippingTime ...)` at first hitting time. -/
theorem deriv_smoothedSol_tippingTime_nonneg {α μ₀ ε A ω x₀ K : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hx₀ : x₀ < K) :
    0 ≤ deriv (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K) := by
  set t₁ := tippingTime α μ₀ ε A ω x₀ K
  have ht₁ : 0 < t₁ := tippingTime_pos hα hε hx₀
  have hd : HasDerivAt (smoothedSol α μ₀ ε A ω x₀)
      (deriv (smoothedSol α μ₀ ε A ω x₀) t₁) t₁ := by
    rw [deriv_smoothedSol]
    exact hasDerivAt_smoothedSol α μ₀ ε A ω x₀ t₁
  by_contra! hneg
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (s := Iio t₁) t₁ fun _ hs ↦ ne_of_lt (Set.mem_Iio.mp hs))
  have hev := (hslope.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT ht₁)
  obtain ⟨s, hs_slope, hs_mem⟩ := hev.frequently.exists
  have hsat := smoothedSol_tippingTime (μ₀ := μ₀) (A := A) (ω := ω) hα hε hx₀.le
  rw [slope_def_field, hsat] at hs_slope
  have hnum : smoothedSol α μ₀ ε A ω x₀ s - K < 0 :=
    sub_neg.mpr (smoothedSol_lt_of_lt_tippingTime hs_mem.1.le hs_mem.2)
  have hden : s - t₁ < 0 := sub_neg.mpr hs_mem.2
  linarith [div_pos_of_neg_of_neg hnum hden]

/-- For unforced slow drift (`A = 0, ε > 0`) and `x₀ < K, K > 0`, `tippingTime` satisfies the full
transversal tipping predicate `IsTippingAt` and `smoothedSol` remains strictly above `K` forever
after `tippingTime`. -/
theorem isTippingAt_tippingTime_unforced {α μ₀ ε ω x₀ K : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hK : 0 < K) (hx₀ : x₀ < K) :
    IsTippingAt K (smoothedSol α μ₀ ε 0 ω x₀) (tippingTime α μ₀ ε 0 ω x₀ K) ∧
    ∀ t > tippingTime α μ₀ ε 0 ω x₀ K, K < smoothedSol α μ₀ ε 0 ω x₀ t := by
  let sol := smoothedSol α μ₀ ε 0 ω x₀
  set t₁ := tippingTime α μ₀ ε 0 ω x₀ K
  have ht₁_pos : 0 < t₁ := tippingTime_pos hα hε hx₀
  have hsol_t₁ : sol t₁ = K := smoothedSol_tippingTime hα hε hx₀.le
  have hd_nn : 0 ≤ deriv sol t₁ := deriv_smoothedSol_tippingTime_nonneg hα hε hx₀
  have hd_pos : 0 < deriv sol t₁ := by
    refine lt_of_le_of_ne hd_nn fun hzero ↦ ?_
    have hvf0 : smoothedNonlin α K - (μ₀ - ε * t₁) = 0 := by
      have h := deriv_smoothedSol α μ₀ ε 0 ω x₀ t₁
      simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero] at h
      have h' : deriv sol t₁ = smoothedNonlin α (sol t₁) - (μ₀ - ε * t₁) := h
      rw [hsol_t₁] at h'
      linarith
    have hcont := (continuous_smoothedSol α μ₀ ε 0 ω x₀).continuousAt.eventually
      (lt_mem_nhds (hK.trans_eq hsol_t₁.symm))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcont
    let s₀ := max (t₁ / 2) (t₁ - δ / 2)
    have hs₀_lt : s₀ < t₁ := max_lt (by linarith) (by linarith)
    have hs₀_pos : 0 ≤ s₀ := by linarith [le_max_left (t₁ / 2) (t₁ - δ / 2)]
    have hderiv_neg : ∀ s ∈ Ioo s₀ t₁, deriv sol s < 0 := by
      intro s hs
      have hdist : dist s t₁ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
        linarith [le_max_right (t₁ / 2) (t₁ - δ / 2), hs.1]
      have hsol_pos : 0 < sol s := hball hdist
      have hsol_lt : sol s < K := smoothedSol_lt_of_lt_tippingTime (hs₀_pos.trans hs.1.le) hs.2
      have hnl_le : smoothedNonlin α (sol s) ≤ smoothedNonlin α K := by
        simp only [smoothedNonlin_apply]
        linarith [Real.sqrt_le_sqrt (show α ^ 2 + (sol s) ^ 2 ≤ α ^ 2 + K ^ 2 by nlinarith)]
      rw [deriv_smoothedSol]
      simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero]
      have hεs : ε * s < ε * t₁ := mul_lt_mul_of_pos_left hs.2 hε
      linarith
    obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope sol hs₀_lt
      (continuous_smoothedSol α μ₀ ε 0 ω x₀).continuousOn
      (fun s _ ↦ (hasDerivAt_smoothedSol α μ₀ ε 0 ω x₀ s).differentiableAt.differentiableWithinAt)
    have hneg_c := hderiv_neg c hc
    rw [hmvc, hsol_t₁, div_lt_iff₀ (sub_pos.mpr hs₀_lt), zero_mul] at hneg_c
    linarith [smoothedSol_lt_of_lt_tippingTime hs₀_pos hs₀_lt]
  refine ⟨⟨hK, hsol_t₁, hd_pos⟩, fun t ht ↦ ?_⟩
  have hvf_t₁ : 0 < smoothedNonlin α K - (μ₀ - ε * t₁) := by
    have h := deriv_smoothedSol α μ₀ ε 0 ω x₀ t₁
    simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero] at h
    have h' : deriv sol t₁ = smoothedNonlin α (sol t₁) - (μ₀ - ε * t₁) := h
    rw [hsol_t₁] at h'
    linarith
  exact ODE.ode_comparison_lt_of_le_of_strict (a := t₁) (b := t) (K := 2)
    (F := smoothedVF α (driftParam μ₀ ε) (oscForcing 0 ω)) (by norm_num)
    continuousOn_const (continuous_smoothedSol α μ₀ ε 0 ω x₀).continuousOn
    (fun s _ ↦ hasDerivAt_const s K)
    (fun s _ ↦ hasDerivAt_smoothedSol α μ₀ ε 0 ω x₀ s)
    (fun s _ y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using norm_smoothedVF_sub_le α _ _ s y₁ y₂)
    (fun s hs ↦ by
      simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply, zero_mul, add_zero]
      linarith [mul_lt_mul_of_pos_left hs.1 hε])
    (fun _ _ ↦ le_rfl)
    hsol_t₁.symm.le t ⟨ht, le_rfl⟩

/-- For general forced slow drift (`ε > 0`), whenever `K > 0` satisfies the large-threshold
condition `μ₀ + |A| < smoothedNonlin α K` and `x₀ < K`, `tippingTime` satisfies `IsTippingAt`
and `smoothedSol` remains strictly above `K` for all `t > tippingTime`. -/
theorem isTippingAt_tippingTime_of_threshold {α μ₀ ε A ω x₀ K : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hK : 0 < K) (hx₀ : x₀ < K)
    (hthresh : μ₀ + |A| < smoothedNonlin α K) :
    IsTippingAt K (smoothedSol α μ₀ ε A ω x₀) (tippingTime α μ₀ ε A ω x₀ K) ∧
    ∀ t > tippingTime α μ₀ ε A ω x₀ K, K < smoothedSol α μ₀ ε A ω x₀ t := by
  let sol := smoothedSol α μ₀ ε A ω x₀
  set t₁ := tippingTime α μ₀ ε A ω x₀ K
  have ht₁_nn : 0 ≤ t₁ := tippingTime_nonneg hα hε K
  have hsol_t₁ : sol t₁ = K := smoothedSol_tippingTime hα hε hx₀.le
  have hvf_pos : ∀ s ≥ 0, 0 < smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) s K := by
    intro s hs
    simp only [smoothedVF_apply, driftParam_apply]
    linarith [neg_abs_le (oscForcing A ω s), abs_oscForcing_le A ω s, mul_nonneg hε.le hs]
  have hd_pos : 0 < deriv sol t₁ := by
    rw [deriv_smoothedSol]
    change 0 < smoothedVF α (driftParam μ₀ ε) (oscForcing A ω) t₁ (sol t₁)
    rw [hsol_t₁]
    exact hvf_pos t₁ ht₁_nn
  refine ⟨⟨hK, hsol_t₁, hd_pos⟩, fun t ht ↦ ?_⟩
  exact ODE.ode_comparison_lt_of_le_of_strict (a := t₁) (b := t) (K := 2)
    (F := smoothedVF α (driftParam μ₀ ε) (oscForcing A ω)) (by norm_num)
    continuousOn_const (continuous_smoothedSol α μ₀ ε A ω x₀).continuousOn
    (fun s _ ↦ hasDerivAt_const s K)
    (fun s _ ↦ hasDerivAt_smoothedSol α μ₀ ε A ω x₀ s)
    (fun s _ y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using norm_smoothedVF_sub_le α _ _ s y₁ y₂)
    (fun s hs ↦ hvf_pos s (ht₁_nn.trans hs.1.le))
    (fun _ _ ↦ le_rfl)
    hsol_t₁.symm.le t ⟨ht, le_rfl⟩

/-! ### 5. Grazing Parameter, Intrinsic Cyclic Fold Threshold, and Reversed Airy Zero -/

/-- Grazing bifurcation parameter `μ_G = A / √(1 + ω² / 4)` (`final1D.tex`). -/
noncomputable def grazingMu (A ω : ℝ) : ℝ :=
  A / Real.sqrt (1 + ω ^ 2 / 4)

theorem grazingMu_def (A ω : ℝ) : grazingMu A ω = A / Real.sqrt (1 + ω ^ 2 / 4) := by rfl

@[simp, grind =]
theorem grazingMu_apply (A ω : ℝ) : grazingMu A ω = A / Real.sqrt (1 + ω ^ 2 / 4) := by rfl

/-- Equivalent form `grazingMu A ω = 2 * A / √(4 + ω²)`. -/
theorem grazingMu_eq_two_mul_div_sqrt (A ω : ℝ) :
    grazingMu A ω = 2 * A / Real.sqrt (4 + ω ^ 2) := by
  have h4 : 1 + ω ^ 2 / 4 = (4 + ω ^ 2) / 4 := by ring
  rw [grazingMu_def, h4, Real.sqrt_div (by positivity)]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs4]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 4 + ω ^ 2)]

/-- Positivity `0 < grazingMu A ω` when `0 < A`. -/
theorem grazingMu_pos {A : ℝ} (hA : 0 < A) (ω : ℝ) : 0 < grazingMu A ω :=
  div_pos hA (Real.sqrt_pos.mpr (by positivity))

/-- Intrinsic cyclic fold parameter `μ_CF(A, ω)`: the infimum of constant parameters `μ` for which
the periodically forced non-smooth ODE `dx/dt = 2 |x| - μ + A cos(ω t)` admits a global
`(2π / ω)`-periodic solution. -/
noncomputable def cyclicFoldMu (A ω : ℝ) : ℝ :=
  sInf {μ : ℝ | ∃ x : ℝ → ℝ,
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω) (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x}

theorem cyclicFoldMu_def (A ω : ℝ) :
    cyclicFoldMu A ω = sInf {μ : ℝ | ∃ x : ℝ → ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x} := by
  rfl

/-- Intrinsic cyclic fold parameter `μ_CF(α, A, ω)` for the smoothed periodically forced ODE. -/
noncomputable def smoothedCyclicFoldMu (α A ω : ℝ) : ℝ :=
  sInf {μ : ℝ | ∃ x : ℝ → ℝ,
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω) (smoothedVF α (fun _ ↦ μ) (oscForcing A ω)) x}

theorem smoothedCyclicFoldMu_def (α A ω : ℝ) :
    smoothedCyclicFoldMu α A ω = sInf {μ : ℝ | ∃ x : ℝ → ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (smoothedVF α (fun _ ↦ μ) (oscForcing A ω)) x} := by
  rfl

@[simp, grind =]
theorem smoothedCyclicFoldMu_zero (A ω : ℝ) :
    smoothedCyclicFoldMu 0 A ω = cyclicFoldMu A ω := by
  simp [smoothedCyclicFoldMu_def, cyclicFoldMu_def]

/-- First positive zero `c₀ = 2.3381...` of the reversed Airy function `s ↦ Real.airyAi (-s)`
(`final1D.tex`, equation `\label{1.7}`). -/
noncomputable def airyFirstZero : ℝ :=
  Real.airyAiNegZero 1

theorem airyFirstZero_def : airyFirstZero = Real.airyAiNegZero 1 := by rfl

/-- Positivity `0 < airyFirstZero`. -/
theorem airyFirstZero_pos : 0 < airyFirstZero := by
  rw [airyFirstZero_def]
  exact Real.airyAiNegZero_pos le_rfl

/-- Vanishing `Real.airyAi (-airyFirstZero) = 0`. -/
@[simp, grind =]
theorem airyAi_neg_airyFirstZero : Real.airyAi (-airyFirstZero) = 0 := by
  rw [airyFirstZero_def]
  exact Real.airyAi_neg_airyAiNegZero le_rfl

/-- Strict positivity `Real.airyAi (-s) > 0` for all `s < airyFirstZero`. -/
theorem airyAi_neg_pos_of_lt_airyFirstZero {s : ℝ} (hs : s < airyFirstZero) :
    0 < Real.airyAi (-s) := by
  rcases le_or_gt s 0 with hle | hpos
  · exact Real.airyAi_pos_of_nonneg (by linarith)
  · by_contra! hnonpos
    have h0 : 0 < Real.airyAi 0 := Real.airyAi_pos_of_nonneg le_rfl
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hpos.le
      (Real.continuous_airyAi.comp continuous_neg).continuousOn ⟨hnonpos, by simpa using h0.le⟩
    obtain ⟨m, hm, rfl⟩ := (Real.airyAi_neg_eq_zero_iff c).mp hfc
    have hle1 : airyFirstZero ≤ Real.airyAiNegZero m := by
      rw [airyFirstZero_def]
      exact Real.strictMono_airyAiNegZero.monotone hm
    linarith [hc.2]

/-- Strict positivity `deriv Real.airyAi (-airyFirstZero) > 0`. -/
theorem deriv_airyAi_neg_airyFirstZero_pos :
    0 < deriv Real.airyAi (-airyFirstZero) := by
  have hne : deriv Real.airyAi (-airyFirstZero) ≠ 0 := by
    rw [airyFirstZero_def]
    exact Real.deriv_airyAi_neg_airyAiNegZero_ne_zero le_rfl
  refine lt_of_le_of_ne ?_ hne.symm
  by_contra! hneg
  have hd : HasDerivAt (fun s ↦ Real.airyAi (-s)) (-deriv Real.airyAi (-airyFirstZero))
      airyFirstZero := by
    have hcomp := (Real.differentiable_airyAi (-airyFirstZero)).hasDerivAt.comp
      airyFirstZero (hasDerivAt_neg airyFirstZero)
    exact hcomp.congr_deriv (by ring)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (s := Iio airyFirstZero) airyFirstZero
      fun _ hs ↦ ne_of_lt (Set.mem_Iio.mp hs))
  have hpos_d : 0 < -deriv Real.airyAi (-airyFirstZero) := by linarith
  have hev := (hslope.eventually (lt_mem_nhds hpos_d)).and self_mem_nhdsWithin
  obtain ⟨s, hs_pos, hs_lt⟩ := hev.frequently.exists
  rw [slope_def_field, airyAi_neg_airyFirstZero, sub_zero] at hs_pos
  have hnum : 0 < Real.airyAi (-s) := airyAi_neg_pos_of_lt_airyFirstZero hs_lt
  have hden : s - airyFirstZero < 0 := sub_neg.mpr hs_lt
  linarith [div_neg_of_pos_of_neg hnum hden]

/-- Sturm comparison bound `1 < airyFirstZero` (`final1D.tex`, Section 5.2, `c₀ > 1`). -/
theorem one_lt_airyFirstZero : 1 < airyFirstZero := by
  by_contra! hle
  set c₀ := airyFirstZero
  have hc₀_pos : 0 < c₀ := airyFirstZero_pos
  have hpi3 : 3 < Real.pi := by
    have hsin : Real.sin (Real.pi / 6) < Real.pi / 6 := Real.sin_lt (by positivity)
    rw [Real.sin_pi_div_six] at hsin
    linarith
  have hpi2 : c₀ < Real.pi / 2 := by linarith
  let f : ℝ → ℝ := fun x ↦ Real.airyAi (-x)
  let fp : ℝ → ℝ := fun x ↦ -deriv Real.airyAi (-x)
  let U : ℝ → ℝ := fun x ↦ fp x * Real.cos x + f x * Real.sin x
  have hU_deriv : ∀ x : ℝ, HasDerivAt U ((1 - x) * f x * Real.cos x) x := by
    intro x
    have hdf : HasDerivAt f (fp x) x := by
      have hc := (Real.differentiable_airyAi (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
      exact hc.congr_deriv (by ring)
    have hdd : Differentiable ℝ (deriv Real.airyAi) :=
      ContDiff.differentiable_deriv_two (Real.contDiff_airyAi.of_le (by simp))
    have hdfp : HasDerivAt fp (-x * f x) x := by
      have hc := (hdd (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
      have hneg := hc.neg
      refine hneg.congr_deriv ?_
      rw [Real.deriv_deriv_airyAi]
      simp [f]
    refine ((hdfp.mul (Real.hasDerivAt_cos x)).add
      (hdf.mul (Real.hasDerivAt_sin x))).congr_deriv ?_
    ring
  have hU_mono : MonotoneOn U (Icc 0 c₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c₀)
      (fun x _ ↦ (hU_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hU_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rcases hx with ⟨hx0, hxc⟩
    rw [(hU_deriv x).deriv]
    have hfx : 0 < f x := airyAi_neg_pos_of_lt_airyFirstZero hxc
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact mul_nonneg (mul_nonneg (by linarith) hfx.le) hcos.le
  have hU0 : 0 < U 0 := by
    simp only [U, fp, f, neg_zero, Real.cos_zero, mul_one, Real.sin_zero]
    linarith [Real.deriv_airyAi_neg_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]
  have hUc₀ : U c₀ < 0 := by
    simp only [U, fp, f, c₀, airyAi_neg_airyFirstZero, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos deriv_airyAi_neg_airyFirstZero_pos)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2⟩)
  linarith [hU_mono ⟨le_rfl, hc₀_pos.le⟩ ⟨hc₀_pos.le, le_rfl⟩ hc₀_pos.le]

end Papers.arxiv_2305_09902
