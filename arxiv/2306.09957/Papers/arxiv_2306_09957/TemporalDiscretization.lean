module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Taylor

/-!
# Temporal Discretization, RK2 Departure Points, and Boundary Correction

Formalization under standard Lean axioms of the variable-step semi-Lagrangian backward
difference (SLBDF2) weights, second-order Runge–Kutta (RK2) midpoint departure point equations,
temporal velocity interpolation and linear extrapolation estimates, and iterative boundary
velocity correction from Section 4.1 of Matthew Blomquist, Scott R. West, Adam L. Binswanger,
and Maxime Theillard, *Stable nodal projection method on octree grids* (`arXiv:2306.09957`,
`main.tex`).

## Main declarations

- **Variable-step SLBDF2 weights and discrete material derivative**:
  `Papers.arxiv_2306_09957.slbdfAlpha`,
  `Papers.arxiv_2306_09957.slbdfBeta`,
  `Papers.arxiv_2306_09957.slbdf2Deriv`,
  `Papers.arxiv_2306_09957.slbdfAlpha_add_slbdfBeta`,
  `Papers.arxiv_2306_09957.slbdfAlpha_uniform`,
  `Papers.arxiv_2306_09957.slbdfBeta_uniform`,
  `Papers.arxiv_2306_09957.slbdf2Deriv_uniform`,
  `Papers.arxiv_2306_09957.slbdf2Deriv_quadratic`.
- **Temporal velocity interpolation, linear extrapolation, and error bound**:
  `Papers.arxiv_2306_09957.halfStepInterp`,
  `Papers.arxiv_2306_09957.midStepInterp`,
  `Papers.arxiv_2306_09957.extrapNextVel`,
  `Papers.arxiv_2306_09957.halfStepInterp_affine`,
  `Papers.arxiv_2306_09957.midStepInterp_affine`,
  `Papers.arxiv_2306_09957.extrapNextVel_affine`,
  `Papers.arxiv_2306_09957.extrapNextVel_error_bound`.
- **Boundary velocity correction iteration (`eq:bc_corr`)**:
  `Papers.arxiv_2306_09957.bcCorrectionStep`,
  `Papers.arxiv_2306_09957.bcCorrectionStep_eq_self_iff`,
  `Papers.arxiv_2306_09957.bcCorrectionStep_sub_contraction`.
- **RK2 midpoint departure point equations**:
  `Papers.arxiv_2306_09957.rk2DepartureMidpoint`,
  `Papers.arxiv_2306_09957.rk2DeparturePoint`,
  `Papers.arxiv_2306_09957.rk2DeparturePoint_const`,
  `Papers.arxiv_2306_09957.rk2DeparturePoint_autonomous_linear`.

## Source correspondence

Corresponds to Section 4.1 (`\label{sec:NSsolver}`, lines 662–763) of
`main.tex`:
- Section 4.1 overview (`\label{eq:bc_corr}`, line 692) and Section 4.1.3 (`\label{sec:corr_bc}`,
  line 762): `bcCorrectionStep`, `bcCorrectionStep_eq_self_iff`,
  `bcCorrectionStep_sub_contraction`.
- Section 4.1.1 (`\label{sec:sl_method}`, lines 711–736): `slbdfAlpha`, `slbdfBeta`,
  `slbdf2Deriv`, `slbdfAlpha_add_slbdfBeta`, uniform specialization, quadratic exactness,
  `rk2DepartureMidpoint`, `rk2DeparturePoint` (`\eqref{eq:xnd_intermediate}`–
  `\eqref{eq:xnm1d_departure}`, lines 724–730), `rk2DeparturePoint_const`,
  `rk2DeparturePoint_autonomous_linear`, `halfStepInterp`, `midStepInterp`,
  `halfStepInterp_affine`, and `midStepInterp_affine`.
- Section 4.1.2 (`\label{sec:improved_sl}`, lines 737–749): `extrapNextVel`,
  `extrapNextVel_affine`, and `extrapNextVel_error_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_09957

/-! ### Variable-step SLBDF2 weights, RK2 midpoint interpolation, and linear extrapolation -/

section TemporalDiscretization

/-- First variable-step SLBDF2 weight $\alpha = (2 \Delta t_n + \Delta t_{n-1}) /
(\Delta t_n + \Delta t_{n-1})$. -/
def slbdfAlpha (dt_n dt_prev : ℝ) : ℝ :=
  (2 * dt_n + dt_prev) / (dt_n + dt_prev)

/-- Definitional equality for `slbdfAlpha`. -/
lemma slbdfAlpha_def :
    slbdfAlpha = fun dt_n dt_prev ↦ (2 * dt_n + dt_prev) / (dt_n + dt_prev) := by rfl

/-- Evaluation of `slbdfAlpha`. -/
@[simp, grind =] lemma slbdfAlpha_apply (dt_n dt_prev : ℝ) :
    slbdfAlpha dt_n dt_prev = (2 * dt_n + dt_prev) / (dt_n + dt_prev) := by rfl

/-- Second variable-step SLBDF2 weight $\beta = -\Delta t_n / (\Delta t_n + \Delta t_{n-1})$. -/
def slbdfBeta (dt_n dt_prev : ℝ) : ℝ :=
  -dt_n / (dt_n + dt_prev)

/-- Definitional equality for `slbdfBeta`. -/
lemma slbdfBeta_def :
    slbdfBeta = fun dt_n dt_prev ↦ -dt_n / (dt_n + dt_prev) := by rfl

/-- Evaluation of `slbdfBeta`. -/
@[simp, grind =] lemma slbdfBeta_apply (dt_n dt_prev : ℝ) :
    slbdfBeta dt_n dt_prev = -dt_n / (dt_n + dt_prev) := by rfl

/-- Variable-step SLBDF2 discrete material derivative approximation
$\alpha (u^{n+1} - u^n)/\Delta t_n + \beta (u^n - u^{n-1})/\Delta t_{n-1}$. -/
def slbdf2Deriv (dt_n dt_prev u_next u_n u_prev : ℝ) : ℝ :=
  slbdfAlpha dt_n dt_prev * ((u_next - u_n) / dt_n) +
    slbdfBeta dt_n dt_prev * ((u_n - u_prev) / dt_prev)

/-- Definitional equality for `slbdf2Deriv`. -/
lemma slbdf2Deriv_def :
    slbdf2Deriv = fun dt_n dt_prev u_next u_n u_prev ↦
      slbdfAlpha dt_n dt_prev * ((u_next - u_n) / dt_n) +
        slbdfBeta dt_n dt_prev * ((u_n - u_prev) / dt_prev) := by rfl

/-- Evaluation of `slbdf2Deriv`. -/
@[simp, grind =] lemma slbdf2Deriv_apply (dt_n dt_prev u_next u_n u_prev : ℝ) :
    slbdf2Deriv dt_n dt_prev u_next u_n u_prev =
      slbdfAlpha dt_n dt_prev * ((u_next - u_n) / dt_n) +
        slbdfBeta dt_n dt_prev * ((u_n - u_prev) / dt_prev) := by rfl

/-- Linear temporal interpolation/extrapolation to the half step $t_{n+1/2} = t_n + \Delta t_n / 2$
from values at $t_n$ and $t_{n-1} = t_n - \Delta t_{n-1}$. -/
def halfStepInterp (dt_n dt_prev u_n u_prev : ℝ) : ℝ :=
  (2 * dt_prev + dt_n) / (2 * dt_prev) * u_n - dt_n / (2 * dt_prev) * u_prev

/-- Definitional equality for `halfStepInterp`. -/
lemma halfStepInterp_def :
    halfStepInterp = fun dt_n dt_prev u_n u_prev ↦
      (2 * dt_prev + dt_n) / (2 * dt_prev) * u_n - dt_n / (2 * dt_prev) * u_prev := by rfl

/-- Evaluation of `halfStepInterp`. -/
@[simp, grind =] lemma halfStepInterp_apply (dt_n dt_prev u_n u_prev : ℝ) :
    halfStepInterp dt_n dt_prev u_n u_prev =
      (2 * dt_prev + dt_n) / (2 * dt_prev) * u_n - dt_n / (2 * dt_prev) * u_prev := by rfl

/-- Linear temporal interpolation to the midpoint $t_n + (\Delta t_n - \Delta t_{n-1}) / 2$
of $[t_{n-1}, t_{n+1}]$ from values at $t_n$ and $t_{n-1} = t_n - \Delta t_{n-1}$. -/
def midStepInterp (dt_n dt_prev u_n u_prev : ℝ) : ℝ :=
  (dt_n + dt_prev) / (2 * dt_prev) * u_n + (dt_prev - dt_n) / (2 * dt_prev) * u_prev

/-- Definitional equality for `midStepInterp`. -/
lemma midStepInterp_def :
    midStepInterp = fun dt_n dt_prev u_n u_prev ↦
      (dt_n + dt_prev) / (2 * dt_prev) * u_n + (dt_prev - dt_n) / (2 * dt_prev) * u_prev := by rfl

/-- Evaluation of `midStepInterp`. -/
@[simp, grind =] lemma midStepInterp_apply (dt_n dt_prev u_n u_prev : ℝ) :
    midStepInterp dt_n dt_prev u_n u_prev =
      (dt_n + dt_prev) / (2 * dt_prev) * u_n + (dt_prev - dt_n) / (2 * dt_prev) * u_prev := by rfl

/-- First-order Euler linear extrapolation to $t_{n+1} = t_n + \Delta t_n$ from values at $t_n$
and $t_{n-1} = t_n - \Delta t_{n-1}$. -/
def extrapNextVel (dt_n dt_prev u_n u_prev : ℝ) : ℝ :=
  u_n + (dt_n / dt_prev) * (u_n - u_prev)

/-- Definitional equality for `extrapNextVel`. -/
lemma extrapNextVel_def :
    extrapNextVel = fun dt_n dt_prev u_n u_prev ↦
      u_n + (dt_n / dt_prev) * (u_n - u_prev) := by rfl

/-- Evaluation of `extrapNextVel`. -/
@[simp, grind =] lemma extrapNextVel_apply (dt_n dt_prev u_n u_prev : ℝ) :
    extrapNextVel dt_n dt_prev u_n u_prev = u_n + (dt_n / dt_prev) * (u_n - u_prev) := by rfl

/-- Partition-of-unity identity $\alpha + \beta = 1$ for the variable-step SLBDF2 weights when
$\Delta t_n + \Delta t_{n-1} \neq 0$. -/
theorem slbdfAlpha_add_slbdfBeta (dt_n dt_prev : ℝ) (h : dt_n + dt_prev ≠ 0) :
    slbdfAlpha dt_n dt_prev + slbdfBeta dt_n dt_prev = 1 := by
  rw [slbdfAlpha_apply, slbdfBeta_apply]
  field_simp [h]
  ring

/-- Uniform time-step specialization of `slbdfAlpha` to $3 / 2$ when $\Delta t \neq 0$. -/
theorem slbdfAlpha_uniform {dt : ℝ} (hdt : dt ≠ 0) :
    slbdfAlpha dt dt = 3 / 2 := by
  rw [slbdfAlpha_apply]
  have h2 : dt + dt ≠ 0 := by
    intro h
    apply hdt
    linarith
  field_simp [h2]
  ring

/-- Uniform time-step specialization of `slbdfBeta` to $-1 / 2$ when $\Delta t \neq 0$. -/
theorem slbdfBeta_uniform {dt : ℝ} (hdt : dt ≠ 0) :
    slbdfBeta dt dt = -1 / 2 := by
  rw [slbdfBeta_apply]
  have h2 : dt + dt ≠ 0 := by
    intro h
    apply hdt
    linarith
  field_simp [h2]
  ring

/-- Uniform time-step specialization of `slbdf2Deriv` to the classical three-point BDF2
quotient $(3 u^{n+1} - 4 u^n + u^{n-1}) / (2 \Delta t)$ when $\Delta t \neq 0$. -/
theorem slbdf2Deriv_uniform {dt : ℝ} (hdt : dt ≠ 0) (u_next u_n u_prev : ℝ) :
    slbdf2Deriv dt dt u_next u_n u_prev = (3 * u_next - 4 * u_n + u_prev) / (2 * dt) := by
  rw [slbdf2Deriv_apply, slbdfAlpha_uniform hdt, slbdfBeta_uniform hdt]
  field_simp [hdt]
  ring

/-- Exact second-order reproduction of `slbdf2Deriv` on arbitrary quadratic polynomials
$g(t) = a + b t + c t^2$ at $t_{n+1} = t_n + \Delta t_n$: the scheme reproduces
$g'(t_{n+1}) = b + 2 c (t_n + \Delta t_n)$ whenever $\Delta t_n \neq 0$,
$\Delta t_{n-1} \neq 0$, and $\Delta t_n + \Delta t_{n-1} \neq 0$. -/
theorem slbdf2Deriv_quadratic {dt_n dt_prev : ℝ} (hdt_n : dt_n ≠ 0)
    (hdt_prev : dt_prev ≠ 0) (hsum : dt_n + dt_prev ≠ 0) (a b c t_n : ℝ) :
    let g : ℝ → ℝ := fun t ↦ a + b * t + c * t ^ 2
    slbdf2Deriv dt_n dt_prev (g (t_n + dt_n)) (g t_n) (g (t_n - dt_prev)) =
      b + 2 * c * (t_n + dt_n) := by
  intro g
  dsimp only [g]
  rw [slbdf2Deriv_apply, slbdfAlpha_apply, slbdfBeta_apply]
  field_simp [hdt_n, hdt_prev, hsum]
  ring

/-- Exact affine reproduction of `halfStepInterp` on $g(t) = a + b t$ at
$t_n + \Delta t_n / 2$ when $\Delta t_{n-1} \neq 0$. -/
theorem halfStepInterp_affine {dt_n dt_prev : ℝ} (hdt_prev : dt_prev ≠ 0) (a b t_n : ℝ) :
    let g : ℝ → ℝ := fun t ↦ a + b * t
    halfStepInterp dt_n dt_prev (g t_n) (g (t_n - dt_prev)) = g (t_n + dt_n / 2) := by
  intro g
  dsimp only [g]
  rw [halfStepInterp_apply]
  field_simp [hdt_prev]
  ring

/-- Exact affine reproduction of `midStepInterp` on $g(t) = a + b t$ at
$t_n + (\Delta t_n - \Delta t_{n-1}) / 2$ when $\Delta t_{n-1} \neq 0$. -/
theorem midStepInterp_affine {dt_n dt_prev : ℝ} (hdt_prev : dt_prev ≠ 0) (a b t_n : ℝ) :
    let g : ℝ → ℝ := fun t ↦ a + b * t
    midStepInterp dt_n dt_prev (g t_n) (g (t_n - dt_prev)) =
      g (t_n + (dt_n - dt_prev) / 2) := by
  intro g
  dsimp only [g]
  rw [midStepInterp_apply]
  field_simp [hdt_prev]
  ring

/-- Exact affine reproduction of `extrapNextVel` on $g(t) = a + b t$ at
$t_n + \Delta t_n$ when $\Delta t_{n-1} \neq 0$. -/
theorem extrapNextVel_affine {dt_n dt_prev : ℝ} (hdt_prev : dt_prev ≠ 0) (a b t_n : ℝ) :
    let g : ℝ → ℝ := fun t ↦ a + b * t
    extrapNextVel dt_n dt_prev (g t_n) (g (t_n - dt_prev)) = g (t_n + dt_n) := by
  intro g
  dsimp only [g]
  rw [extrapNextVel_apply]
  field_simp [hdt_prev]
  ring

private lemma taylor_order_one_lagrange {g : ℝ → ℝ} {a b x₀ x : ℝ}
    (ha : a ≤ min x₀ x) (hb : max x₀ x ≤ b) (hx : x₀ ≠ x)
    (hx₀_interior : a < x₀ ∧ x₀ < b)
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) :
    ∃ ξ ∈ Set.Icc a b,
      g x - (g x₀ + deriv g x₀ * (x - x₀)) = deriv (deriv g) ξ * (x - x₀) ^ 2 / 2 := by
  have hsub : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx
    (hg.mono hsub)
  have ht0 : taylorWithinEval g 1 (Set.uIcc x₀ x) x₀ x = g x₀ + deriv g x₀ * (x - x₀) := by
    have hcd : ContDiffAt ℝ 2 g x₀ := hg.contDiffAt (Icc_mem_nhds hx₀_interior.1 hx₀_interior.2)
    have hderiv : derivWithin g (Set.uIcc x₀ x) x₀ = deriv g x₀ :=
      (hcd.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hx x₀ Set.left_mem_uIcc)
    simp [taylorWithinEval_succ, taylor_within_zero_eval, hderiv, smul_eq_mul, mul_comm]
  rw [ht0, iteratedDeriv_succ, iteratedDeriv_one] at hrem
  refine ⟨ξ, hsub (Set.uIoo_subset_uIcc_self hξ), ?_⟩
  simpa [Nat.factorial] using hrem

/-- Second-order error bound for `extrapNextVel`: if $g$ is $C^2$ on
$[t_n - \Delta t_{n-1}, t_n + \Delta t_n]$ (the convex hull of
$\{t_n - \Delta t_{n-1}, t_n, t_n + \Delta t_n\}$ for $\Delta t_n, \Delta t_{n-1} > 0$) with
$|g''(t)| \le M$ on this interval, then the extrapolation error at $t_n + \Delta t_n$
is at most $(M / 2)\,\Delta t_n\,(\Delta t_n + \Delta t_{n-1})$. -/
theorem extrapNextVel_error_bound {g : ℝ → ℝ} {M t_n dt_n dt_prev : ℝ}
    (hdt_n : 0 < dt_n) (hdt_prev : 0 < dt_prev)
    (hg : ContDiffOn ℝ 2 g (Set.Icc (t_n - dt_prev) (t_n + dt_n)))
    (hM : ∀ t ∈ Set.Icc (t_n - dt_prev) (t_n + dt_n), |deriv (deriv g) t| ≤ M) :
    |g (t_n + dt_n) - extrapNextVel dt_n dt_prev (g t_n) (g (t_n - dt_prev))| ≤
      (M / 2) * dt_n * (dt_n + dt_prev) := by
  have hint : t_n - dt_prev < t_n ∧ t_n < t_n + dt_n := ⟨by linarith, by linarith⟩
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_order_one_lagrange
    (a := t_n - dt_prev) (b := t_n + dt_n) (x₀ := t_n) (x := t_n + dt_n)
    (le_min (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    (by linarith) hint hg
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_order_one_lagrange
    (a := t_n - dt_prev) (b := t_n + dt_n) (x₀ := t_n) (x := t_n - dt_prev)
    (le_min (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    (by linarith) hint hg
  have hdiff : g (t_n + dt_n) - extrapNextVel dt_n dt_prev (g t_n) (g (t_n - dt_prev)) =
      deriv (deriv g) ξ₁ * dt_n ^ 2 / 2 + deriv (deriv g) ξ₂ * dt_n * dt_prev / 2 := by
    have h1 : g (t_n + dt_n) =
        g t_n + deriv g t_n * dt_n + deriv (deriv g) ξ₁ * dt_n ^ 2 / 2 := by
      linarith [show t_n + dt_n - t_n = dt_n by ring]
    have h2 : g (t_n - dt_prev) =
        g t_n - deriv g t_n * dt_prev + deriv (deriv g) ξ₂ * dt_prev ^ 2 / 2 := by
      have hsq : (t_n - dt_prev - t_n) ^ 2 = dt_prev ^ 2 := by ring
      have hlin : deriv g t_n * (t_n - dt_prev - t_n) = -(deriv g t_n * dt_prev) := by ring
      linarith [hsq, hlin]
    rw [extrapNextVel_apply, h1, h2]
    field_simp [hdt_prev.ne']
    ring
  rw [hdiff]
  have hbound₁ : |deriv (deriv g) ξ₁ * dt_n ^ 2 / 2| ≤ M * (dt_n ^ 2 / 2) := by
    rw [mul_div_assoc, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ dt_n ^ 2 / 2 by positivity)]
    exact mul_le_mul_of_nonneg_right (hM ξ₁ hξ₁) (by positivity)
  have hbound₂ : |deriv (deriv g) ξ₂ * dt_n * dt_prev / 2| ≤ M * (dt_n * dt_prev / 2) := by
    rw [mul_assoc (deriv (deriv g) ξ₂), mul_div_assoc, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ dt_n * dt_prev / 2 by positivity)]
    exact mul_le_mul_of_nonneg_right (hM ξ₂ hξ₂) (by positivity)
  calc |deriv (deriv g) ξ₁ * dt_n ^ 2 / 2 + deriv (deriv g) ξ₂ * dt_n * dt_prev / 2|
      ≤ |deriv (deriv g) ξ₁ * dt_n ^ 2 / 2| + |deriv (deriv g) ξ₂ * dt_n * dt_prev / 2| :=
        abs_add_le _ _
    _ ≤ M * (dt_n ^ 2 / 2) + M * (dt_n * dt_prev / 2) := add_le_add hbound₁ hbound₂
    _ = (M / 2) * dt_n * (dt_n + dt_prev) := by ring

end TemporalDiscretization

/-! ### Boundary correction iteration and RK2 midpoint departure point equations -/

section BoundaryCorrectionAndDeparture

/-- Boundary velocity correction update $c^{\mathrm{new}} = c - \omega (u^{n+1} - u|_\Gamma)$
from Eq. `eq:bc_corr` (`main.tex`, line 692). -/
def bcCorrectionStep (c u_next u_gamma ω : ℝ) : ℝ :=
  c - ω * (u_next - u_gamma)

/-- Definitional equality for `bcCorrectionStep`. -/
lemma bcCorrectionStep_def :
    bcCorrectionStep = fun c u_next u_gamma ω ↦ c - ω * (u_next - u_gamma) := by rfl

/-- Evaluation of `bcCorrectionStep`. -/
@[simp, grind =] lemma bcCorrectionStep_apply (c u_next u_gamma ω : ℝ) :
    bcCorrectionStep c u_next u_gamma ω = c - ω * (u_next - u_gamma) := by rfl

/-- Fixed-point characterization of the boundary correction update (`main.tex`, line 762):
when $\omega \neq 0$, the corrective boundary velocity $c$ is unchanged by `bcCorrectionStep`
if and only if the projected interface velocity matches the prescribed boundary value
($u^{n+1} = u|_\Gamma$). -/
theorem bcCorrectionStep_eq_self_iff (c u_next u_gamma ω : ℝ) (hω : ω ≠ 0) :
    bcCorrectionStep c u_next u_gamma ω = c ↔ u_next = u_gamma := by
  rw [bcCorrectionStep_apply, sub_eq_self, mul_eq_zero, or_iff_right hω, sub_eq_zero]

/-- Linear error contraction of `bcCorrectionStep` for relaxation parameter $0 < \omega < 1$:
when the boundary velocity residual satisfies $u^{n+1} - u|_\Gamma = c - c^*$, one correction
step contracts the distance to $c^*$ by the factor $1 - \omega \in (0, 1)$. -/
theorem bcCorrectionStep_sub_contraction {c c_star u_next u_gamma ω : ℝ}
    (hres : u_next - u_gamma = c - c_star) (hω₀ : 0 < ω) (hω₁ : ω < 1) :
    |bcCorrectionStep c u_next u_gamma ω - c_star| = (1 - ω) * |c - c_star| ∧
      0 < 1 - ω ∧ 1 - ω < 1 := by
  refine ⟨?_, by linarith, by linarith⟩
  have hdiff : bcCorrectionStep c u_next u_gamma ω - c_star = (1 - ω) * (c - c_star) := by
    rw [bcCorrectionStep_apply, hres]
    ring
  rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hω₁)]

/-- RK2 midpoint predictor $\hat{x} = x^{n+1} - \frac{\Delta t}{2} u^{n+1}(x^{n+1})$
for backward characteristic tracing (`main.tex`, Eqs. `eq:xnd_intermediate` and
`eq:xnm1d_intermediate`, lines 724 and 729, with $\Delta t = \Delta t_n$ and
$\Delta t = \Delta t_n + \Delta t_{n+1}$ respectively). -/
def rk2DepartureMidpoint (x_np1 u_np1 dt : ℝ) : ℝ :=
  x_np1 - (dt / 2) * u_np1

/-- Definitional equality for `rk2DepartureMidpoint`. -/
lemma rk2DepartureMidpoint_def :
    rk2DepartureMidpoint = fun x_np1 u_np1 dt ↦ x_np1 - (dt / 2) * u_np1 := by rfl

/-- Evaluation of `rk2DepartureMidpoint`. -/
@[simp, grind =] lemma rk2DepartureMidpoint_apply (x_np1 u_np1 dt : ℝ) :
    rk2DepartureMidpoint x_np1 u_np1 dt = x_np1 - (dt / 2) * u_np1 := by rfl

/-- RK2 midpoint departure point $x_d = x^{n+1} - \Delta t \, u_{\mathrm{mid}}(\hat{x})$
(`main.tex`, Eqs. `eq:xnd_departure` and `eq:xnm1d_departure`, lines 725 and 730). -/
def rk2DeparturePoint (x_np1 u_mid dt : ℝ) : ℝ :=
  x_np1 - dt * u_mid

/-- Definitional equality for `rk2DeparturePoint`. -/
lemma rk2DeparturePoint_def :
    rk2DeparturePoint = fun x_np1 u_mid dt ↦ x_np1 - dt * u_mid := by rfl

/-- Evaluation of `rk2DeparturePoint`. -/
@[simp, grind =] lemma rk2DeparturePoint_apply (x_np1 u_mid dt : ℝ) :
    rk2DeparturePoint x_np1 u_mid dt = x_np1 - dt * u_mid := by rfl

/-- Exactness of the two-stage RK2 midpoint departure point on a constant velocity field
$u(x) = u_0$: $x_d = x^{n+1} - \Delta t \, u_0$. -/
theorem rk2DeparturePoint_const (x_np1 u₀ dt : ℝ) :
    let u : ℝ → ℝ := fun _ ↦ u₀
    rk2DeparturePoint x_np1 (u (rk2DepartureMidpoint x_np1 (u x_np1) dt)) dt =
      x_np1 - dt * u₀ := by
  intro u
  dsimp only [u]
  rw [rk2DeparturePoint_apply]

/-- Second-order characteristic Taylor expansion of the two-stage RK2 midpoint departure point
on an autonomous linear velocity field $u(x) = a + b x$:
$x_d = x^{n+1} - \Delta t (a + b x^{n+1}) + \frac{\Delta t^2}{2} b (a + b x^{n+1})$. -/
theorem rk2DeparturePoint_autonomous_linear (x_np1 a b dt : ℝ) :
    let u : ℝ → ℝ := fun x ↦ a + b * x
    rk2DeparturePoint x_np1 (u (rk2DepartureMidpoint x_np1 (u x_np1) dt)) dt =
      x_np1 - dt * (a + b * x_np1) + (dt ^ 2 / 2) * b * (a + b * x_np1) := by
  intro u
  dsimp only [u]
  rw [rk2DepartureMidpoint_apply, rk2DeparturePoint_apply]
  ring

end BoundaryCorrectionAndDeparture

end Papers.arxiv_2306_09957
