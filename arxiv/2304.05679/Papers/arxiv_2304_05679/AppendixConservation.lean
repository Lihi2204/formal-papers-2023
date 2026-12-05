module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yan, Jiwei Zhang, Qifeng Zhang, "Fully
   Conservative Difference Schemes for the Rotation-Two-Component Camassa-Holm System with
   Smooth/Nonsmooth Initial Data", arXiv:2304.05679 (v1), https://arxiv.org/abs/2304.05679v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05679/README.md.
-/

public import Papers.arxiv_2304_05679.ContinuousR2CH

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Hyperbolic Reformulation and Third-Order Conservation Law of Continuous R2CH

This module formalizes the Appendix of `arXiv:2304.05679v1`, establishing the hyperbolic
reformulation of the continuous periodic rotation-two-component Camassa-Holm (R2CH) system for
$\sigma = 1, \Omega = 0$ via the periodic Helmholtz inverse operator $G_L * f$, proving
equivalence with the momentum PDE formulation, and deriving the third-order conservation law
$dH/dt = 0$ via the decomposition $K_1 + K_2 + K_3 = 0$.

## Main declarations

* `helmholtzConv_add`, `contDiff_helmholtzConv_two`, `contDiff_helmholtzConv_three`,
  `deriv_helmholtzConv_sub_third_deriv`:
  linearity, higher regularity, and differentiated Helmholtz identity for $G_L * f$.
* `appendixPotentialG`, `appendixPotentialH`, `periodic_appendixPotentialG`,
  `periodic_appendixPotentialH`, `contDiff_appendixPotentialG`, `contDiff_appendixPotentialH`,
  `appendixPotentialG_sub_second_deriv`, `appendixPotentialH_sub_second_deriv`:
  nonlocal Helmholtz potentials $g$ and $h$ and their periodicity, $C^2$ regularity, and ODEs.
* `IsHyperbolicR2CH`, `hyperbolicR2CH_eq_A4`, `isContinuousR2CH_one_zero_iff_hyperbolic`:
  hyperbolic reformulation of the continuous R2CH system for $\sigma = 1, \Omega = 0$ and full
  equivalence with `IsContinuousR2CH 1 A μ 0 L s u ρ`.
* `contThirdInvariant`, `intervalIntegral_u_rho_rho_t_eq_zero`,
  `appendixK1`, `appendixK2`, `appendixK3`,
  `neg_integral_u_sq_ux_uxx`, `neg_integral_two_mu_u_ux_uxx`,
  `hasDerivAt_contThirdInvariant_eq_sum_K`, `appendixK1_add_K2_add_K3_eq_zero`,
  `hasDerivAt_contThirdInvariant_zero`, `hasDerivAt_contThirdInvariant_zero_of_continuousR2CH`:
  the third-order conserved quantity $H(t)$ and its conservation proof under standard Lean axioms.
* `exists_nonconstant_hyperbolicR2CH_thirdInvariant`:
  joint non-vacuity witness constructing a spatially non-constant smooth $2\pi$-periodic jet
  satisfying both `IsHyperbolicR2CH` and `IsContinuousR2CH` at $t = 0$ with $dH/dt(0) = 0$.

## Source correspondence

* `arXiv:2304.05679v1` (`template.tex`):
  * Section `\ref{sec1}` (lines 116–120): statement of the third-order invariant $H$ for
    $\sigma = 1, \Omega = 0$.
  * Appendix (lines 1011–1088): hyperbolic system `\eqref{eqA.1a}`–`\eqref{eqA.1b}`, nonlocal
    potentials `\eqref{eqA.3}`, reformulation `\eqref{eqA.4}`, and conservation proof
    `\eqref{eqA.5}` via $K_1 + K_2 + K_3 = 0$.

## Formalization Notes

* None for the Appendix theory in this module.
-/

namespace Papers.arxiv_2304_05679

open MeasureTheory Set

public section

/-! ### Additional properties of the periodic Helmholtz operator $G_L * f$ -/

/-- Additivity of the periodic Helmholtz convolution operator on continuous functions. -/
theorem helmholtzConv_add {L : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (x : ℝ) :
    helmholtzConv L (fun y ↦ f₁ y + f₂ y) x = helmholtzConv L f₁ x + helmholtzConv L f₂ x := by
  have hi1a : IntervalIntegrable (fun y ↦ Real.exp y * f₁ y) volume (x - L) x :=
    (Real.continuous_exp.mul hf₁).intervalIntegrable (x - L) x
  have hi1b : IntervalIntegrable (fun y ↦ Real.exp y * f₂ y) volume (x - L) x :=
    (Real.continuous_exp.mul hf₂).intervalIntegrable (x - L) x
  have hi2a : IntervalIntegrable (fun y ↦ Real.exp (-y) * f₁ y) volume x (x + L) :=
    ((Real.continuous_exp.comp continuous_neg).mul hf₁).intervalIntegrable x (x + L)
  have hi2b : IntervalIntegrable (fun y ↦ Real.exp (-y) * f₂ y) volume x (x + L) :=
    ((Real.continuous_exp.comp continuous_neg).mul hf₂).intervalIntegrable x (x + L)
  have hsplit1 : (fun y ↦ Real.exp y * (f₁ y + f₂ y)) =
      fun y ↦ Real.exp y * f₁ y + Real.exp y * f₂ y := funext fun y ↦ by ring
  have hsplit2 : (fun y ↦ Real.exp (-y) * (f₁ y + f₂ y)) =
      fun y ↦ Real.exp (-y) * f₁ y + Real.exp (-y) * f₂ y := funext fun y ↦ by ring
  simp only [helmholtzConv_apply, hsplit1, hsplit2]
  rw [intervalIntegral.integral_add hi1a hi1b, intervalIntegral.integral_add hi2a hi2b]
  ring

/-- `helmholtzConv L f` is $C^2$ whenever $L > 0$ and $f$ is continuous and $L$-periodic. -/
theorem contDiff_helmholtzConv_two {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hc : Continuous f) :
    ContDiff ℝ 2 (helmholtzConv L f) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by decide
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_helmholtzConv hper hc y).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_deriv_helmholtzConv hL hper hc y).differentiableAt, ?_⟩
  have heq : deriv (deriv (helmholtzConv L f)) = fun y ↦ helmholtzConv L f y - f y :=
    funext fun y ↦ (hasDerivAt_deriv_helmholtzConv hL hper hc y).deriv
  rw [heq]
  have hg_cont : Continuous (helmholtzConv L f) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_helmholtzConv hper hc y).continuousAt
  exact hg_cont.sub hc

/-- `helmholtzConv L f` is $C^3$ whenever $L > 0$ and $f$ is $C^1$ and $L$-periodic. -/
theorem contDiff_helmholtzConv_three {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 3 (helmholtzConv L f) := by
  have hc2 : ContDiff ℝ 2 (helmholtzConv L f) :=
    contDiff_helmholtzConv_two hL hper hf.continuous
  have h3 : (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 := by decide
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by decide
  rw [h3, contDiff_succ_iff_deriv]
  refine ⟨hc2.differentiable (by decide), fun h ↦ absurd h (by decide), ?_⟩
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨(contDiff_succ_iff_deriv.mp hc2).2.2.differentiable one_ne_zero,
    fun h ↦ absurd h (by decide), ?_⟩
  have heq : deriv (deriv (helmholtzConv L f)) = fun y ↦ helmholtzConv L f y - f y :=
    funext fun y ↦ (hasDerivAt_deriv_helmholtzConv hL hper hf.continuous y).deriv
  rw [heq]
  exact (hc2.of_le (by decide)).sub hf

/-- Differentiated Helmholtz identity $(1 - \partial_x^2)(G_L * f)' = f'$ for $L$-periodic
$C^1$ functions $f$ with $L > 0$. -/
theorem deriv_helmholtzConv_sub_third_deriv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    deriv (helmholtzConv L f) x - deriv (deriv (deriv (helmholtzConv L f))) x = deriv f x := by
  have hg1 : ContDiff ℝ 1 (helmholtzConv L f) :=
    (contDiff_helmholtzConv_two hL hper hf.continuous).of_le (by decide)
  have heq : deriv (deriv (helmholtzConv L f)) = fun y ↦ helmholtzConv L f y - f y :=
    funext fun y ↦ (hasDerivAt_deriv_helmholtzConv hL hper hf.continuous y).deriv
  have hd : HasDerivAt (deriv (deriv (helmholtzConv L f)))
      (deriv (helmholtzConv L f) x - deriv f x) x := by
    rw [heq]
    exact (hg1.differentiable one_ne_zero x).hasDerivAt.sub
      (hf.differentiable one_ne_zero x).hasDerivAt
  linarith [hd.deriv]

/-! ### Nonlocal potentials $g$ and $h$ and hyperbolic reformulation -/

/-- Nonlocal Helmholtz velocity potential
$g(t, x) = (G_L * (u^2 + \frac{1}{2} u_x^2 - A u + \mu u_{xx}))(t, x)$. -/
noncomputable def appendixPotentialG (L A μ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  helmholtzConv L
    (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
      - A * u t y + μ * spatialDeriv₂ u t y) x

theorem appendixPotentialG_def (L A μ : ℝ) (u : ℝ → ℝ → ℝ) :
    appendixPotentialG L A μ u = fun t x ↦
      helmholtzConv L
        (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y) x := by rfl

@[simp]
theorem appendixPotentialG_apply (L A μ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    appendixPotentialG L A μ u t x =
      helmholtzConv L
        (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y) x := by rfl

/-- Nonlocal Helmholtz density potential
$h(t, x) = (G_L * (\frac{1}{2} \rho^2))(t, x)$. -/
noncomputable def appendixPotentialH (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  helmholtzConv L (fun y ↦ (1 / 2) * ρ t y ^ 2) x

theorem appendixPotentialH_def (L : ℝ) (ρ : ℝ → ℝ → ℝ) :
    appendixPotentialH L ρ = fun t x ↦ helmholtzConv L (fun y ↦ (1 / 2) * ρ t y ^ 2) x := by rfl

@[simp]
theorem appendixPotentialH_apply (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    appendixPotentialH L ρ t x = helmholtzConv L (fun y ↦ (1 / 2) * ρ t y ^ 2) x := by rfl

private lemma contDiff_spatialDeriv_slice {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) : ContDiff ℝ 1 (spatialDeriv u t) := by
  rw [spatialDeriv_def]; exact (contDiff_succ_iff_deriv.mp hu).2.2

private lemma continuous_spatialDeriv₂_slice {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) : Continuous (spatialDeriv₂ u t) := by
  rw [spatialDeriv₂_def]
  exact (contDiff_one_iff_deriv.mp (contDiff_spatialDeriv_slice hu)).2

private lemma periodic_spatialDeriv_slice {L : ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (huper : Function.Periodic (u t) L) : Function.Periodic (spatialDeriv u t) L := by
  rw [spatialDeriv_def]; exact huper.deriv

private lemma periodic_appendixGIntegrand {L A μ : ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (huper : Function.Periodic (u t) L) :
    Function.Periodic
      (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
        - A * u t y + μ * spatialDeriv₂ u t y) L := by
  have hux := periodic_spatialDeriv_slice huper
  have huxx : Function.Periodic (spatialDeriv₂ u t) L := by
    rw [spatialDeriv₂_def]; exact hux.deriv
  intro y
  dsimp only
  rw [huper y, hux y, huxx y]

private lemma continuous_appendixGIntegrand {A μ : ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) :
    Continuous
      (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
        - A * u t y + μ * spatialDeriv₂ u t y) := by
  have hux := contDiff_spatialDeriv_slice hu
  have huxx := continuous_spatialDeriv₂_slice hu
  exact (((hu.continuous.pow 2).add (continuous_const.mul (hux.continuous.pow 2))).sub
    (continuous_const.mul hu.continuous)).add (continuous_const.mul huxx)

private lemma periodic_appendixHIntegrand {L : ℝ} {ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (hρper : Function.Periodic (ρ t) L) :
    Function.Periodic (fun y ↦ (1 / 2) * ρ t y ^ 2) L := fun y ↦ by
  dsimp only; rw [hρper y]

private lemma continuous_appendixHIntegrand {ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (hρ : Continuous (ρ t)) :
    Continuous (fun y ↦ (1 / 2) * ρ t y ^ 2) :=
  continuous_const.mul (hρ.pow 2)

/-- Periodicity of the nonlocal potential `appendixPotentialG L A μ u t`. -/
theorem periodic_appendixPotentialG {L A μ : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) (huper : Function.Periodic (u t) L) :
    Function.Periodic (appendixPotentialG L A μ u t) L := by
  rw [appendixPotentialG_def]
  exact periodic_helmholtzConv hL (periodic_appendixGIntegrand huper)
    (continuous_appendixGIntegrand hu)

/-- Periodicity of the nonlocal potential `appendixPotentialH L ρ t`. -/
theorem periodic_appendixPotentialH {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (hρ : Continuous (ρ t)) (hρper : Function.Periodic (ρ t) L) :
    Function.Periodic (appendixPotentialH L ρ t) L := by
  rw [appendixPotentialH_def]
  exact periodic_helmholtzConv hL (periodic_appendixHIntegrand hρper)
    (continuous_appendixHIntegrand hρ)

/-- $C^2$ spatial regularity of `appendixPotentialG L A μ u t`. -/
theorem contDiff_appendixPotentialG {L A μ : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) (huper : Function.Periodic (u t) L) :
    ContDiff ℝ 2 (appendixPotentialG L A μ u t) := by
  rw [appendixPotentialG_def]
  exact contDiff_helmholtzConv_two hL (periodic_appendixGIntegrand huper)
    (continuous_appendixGIntegrand hu)

/-- $C^2$ spatial regularity of `appendixPotentialH L ρ t`. -/
theorem contDiff_appendixPotentialH {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (hρ : Continuous (ρ t)) (hρper : Function.Periodic (ρ t) L) :
    ContDiff ℝ 2 (appendixPotentialH L ρ t) := by
  rw [appendixPotentialH_def]
  exact contDiff_helmholtzConv_two hL (periodic_appendixHIntegrand hρper)
    (continuous_appendixHIntegrand hρ)

/-- Helmholtz ODE identity $g - g_{xx} = u^2 + \frac{1}{2} u_x^2 - A u + \mu u_{xx}$. -/
theorem appendixPotentialG_sub_second_deriv {L A μ : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) (huper : Function.Periodic (u t) L) (x : ℝ) :
    appendixPotentialG L A μ u t x - deriv (deriv (appendixPotentialG L A μ u t)) x =
      u t x ^ 2 + (1 / 2) * spatialDeriv u t x ^ 2 - A * u t x + μ * spatialDeriv₂ u t x := by
  rw [appendixPotentialG_def]
  exact helmholtzConv_sub_second_deriv hL (periodic_appendixGIntegrand huper)
    (continuous_appendixGIntegrand hu) x

/-- Helmholtz ODE identity $h - h_{xx} = \frac{1}{2} \rho^2$. -/
theorem appendixPotentialH_sub_second_deriv {L : ℝ} (hL : 0 < L) {ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (hρ : Continuous (ρ t)) (hρper : Function.Periodic (ρ t) L) (x : ℝ) :
    appendixPotentialH L ρ t x - deriv (deriv (appendixPotentialH L ρ t)) x =
      (1 / 2) * ρ t x ^ 2 := by
  rw [appendixPotentialH_def]
  exact helmholtzConv_sub_second_deriv hL (periodic_appendixHIntegrand hρper)
    (continuous_appendixHIntegrand hρ) x

/-- Hyperbolic reformulation of the continuous $L$-periodic R2CH system for
$\sigma = 1, \Omega = 0$:
$u_t + u u_x + \partial_x G_L * (u^2 + \frac{1}{2} u_x^2 - A u + \mu u_{xx} + \frac{1}{2} \rho^2)
= 0$ and $\rho_t + u \rho_x = -u_x \rho$. -/
def IsHyperbolicR2CH (A μ L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry u) ∧
  ContDiff ℝ 2 (Function.uncurry ρ) ∧
  (∀ t, Function.Periodic (u t) L) ∧
  (∀ t, Function.Periodic (ρ t) L) ∧
  (∀ t ∈ s, ∀ x : ℝ,
    timeDeriv u t x + u t x * spatialDeriv u t x +
      deriv (helmholtzConv L
        (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2)) x = 0) ∧
  (∀ t ∈ s, ∀ x : ℝ,
    timeDeriv ρ t x + u t x * spatialDeriv ρ t x = -spatialDeriv u t x * ρ t x)

theorem isHyperbolicR2CH_def (A μ L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) :
    IsHyperbolicR2CH A μ L s u ρ =
      (ContDiff ℝ 3 (Function.uncurry u) ∧
      ContDiff ℝ 2 (Function.uncurry ρ) ∧
      (∀ t, Function.Periodic (u t) L) ∧
      (∀ t, Function.Periodic (ρ t) L) ∧
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv u t x + u t x * spatialDeriv u t x +
          deriv (helmholtzConv L
            (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
              - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2)) x = 0) ∧
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv ρ t x + u t x * spatialDeriv ρ t x = -spatialDeriv u t x * ρ t x)) := by rfl

/-- Decoupled potential form $u_t + u u_x + g_x + h_x = 0$ for solutions of
`IsHyperbolicR2CH`. -/
theorem hyperbolicR2CH_eq_A4 {A μ L : ℝ} {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ}
    (hsol : IsHyperbolicR2CH A μ L s u ρ) {t : ℝ} (ht : t ∈ s) (x : ℝ) :
    timeDeriv u t x + u t x * spatialDeriv u t x +
      deriv (appendixPotentialG L A μ u t) x +
      deriv (appendixPotentialH L ρ t) x = 0 := by
  rcases hsol with ⟨hu, hρ, huper, hρper, hhyp, _⟩
  have hu2 : ContDiff ℝ 2 (u t) := contDiff_slice_space (hu.of_le (by decide)) t
  have hρc : Continuous (ρ t) := (contDiff_slice_space hρ t).continuous
  have hf1_per := periodic_appendixGIntegrand (A := A) (μ := μ) (huper t)
  have hf1_c := continuous_appendixGIntegrand (A := A) (μ := μ) hu2
  have hf2_per := periodic_appendixHIntegrand (hρper t)
  have hf2_c := continuous_appendixHIntegrand hρc
  have hsplit :
      helmholtzConv L
        (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2) =
        fun y ↦ appendixPotentialG L A μ u t y + appendixPotentialH L ρ t y := by
    ext y
    rw [appendixPotentialG_apply, appendixPotentialH_apply]
    exact helmholtzConv_add hf1_c hf2_c y
  have hd_sum :
      HasDerivAt (fun y ↦ appendixPotentialG L A μ u t y + appendixPotentialH L ρ t y)
        (deriv (appendixPotentialG L A μ u t) x + deriv (appendixPotentialH L ρ t) x) x := by
    have hdg : HasDerivAt (appendixPotentialG L A μ u t)
        (deriv (appendixPotentialG L A μ u t) x) x := by
      have hd := hasDerivAt_helmholtzConv (L := L) hf1_per hf1_c x
      have hge :
          helmholtzConv L
            (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
              - A * u t y + μ * spatialDeriv₂ u t y) =
            appendixPotentialG L A μ u t := by
        ext y; rw [appendixPotentialG_apply]
      rw [hge] at hd
      rw [← hd.deriv] at hd
      exact hd
    have hdh : HasDerivAt (appendixPotentialH L ρ t)
        (deriv (appendixPotentialH L ρ t) x) x := by
      have hd := hasDerivAt_helmholtzConv (L := L) hf2_per hf2_c x
      have hhe :
          helmholtzConv L (fun y ↦ (1 / 2) * ρ t y ^ 2) = appendixPotentialH L ρ t := by
        ext y; rw [appendixPotentialH_apply]
      rw [hhe] at hd
      rw [← hd.deriv] at hd
      exact hd
    exact hdg.add hdh
  have hdeq :
      deriv (helmholtzConv L
        (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2)) x =
        deriv (appendixPotentialG L A μ u t) x + deriv (appendixPotentialH L ρ t) x := by
    rw [hsplit]
    exact hd_sum.deriv
  linarith [hhyp t ht x, hdeq]

/-- Equivalence between the continuous R2CH system for $\sigma = 1, \Omega = 0$ and its
hyperbolic nonlocal reformulation on any period $L > 0$. -/
theorem isContinuousR2CH_one_zero_iff_hyperbolic {A μ L : ℝ} (hL : 0 < L)
    {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ} :
    IsContinuousR2CH 1 A μ 0 L s u ρ ↔ IsHyperbolicR2CH A μ L s u ρ := by
  rw [isContinuousR2CH_iff_expanded, isContinuousR2CHExpanded_def, isHyperbolicR2CH_def]
  have hcont_iff :
      ContDiff ℝ 3 (Function.uncurry u) → ContDiff ℝ 2 (Function.uncurry ρ) →
        ((∀ t ∈ s, ∀ x : ℝ, timeDeriv ρ t x + deriv (fun y ↦ ρ t y * u t y) x = 0) ↔
         (∀ t ∈ s, ∀ x : ℝ,
           timeDeriv ρ t x + u t x * spatialDeriv ρ t x = -spatialDeriv u t x * ρ t x)) := by
    intro hu hρ
    have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
    have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
    have hprod : ∀ t x, deriv (fun y ↦ ρ t y * u t y) x =
        spatialDeriv ρ t x * u t x + ρ t x * spatialDeriv u t x := fun t x ↦
      ((hasDerivAt_spatial hρ1 t x).mul (hasDerivAt_spatial hu1 t x)).deriv
    constructor <;> intro h t ht x
    · have ht0 := h t ht x
      rw [hprod t x] at ht0
      linarith
    · have ht0 := h t ht x
      rw [hprod t x]
      linarith
  have hpde_iff :
      ContDiff ℝ 3 (Function.uncurry u) → ContDiff ℝ 2 (Function.uncurry ρ) →
      (∀ t, Function.Periodic (u t) L) → (∀ t, Function.Periodic (ρ t) L) →
        ((∀ t ∈ s, ∀ x : ℝ,
            timeDeriv u t x - timeDeriv (spatialDeriv₂ u) t x
              - A * spatialDeriv u t x + 3 * u t x * spatialDeriv u t x =
            1 * (2 * spatialDeriv u t x * spatialDeriv₂ u t x + u t x * spatialDeriv₃ u t x)
              - μ * spatialDeriv₃ u t x
              - (1 - 2 * 0 * A) * ρ t x * spatialDeriv ρ t x
              + 2 * 0 * ρ t x * deriv (fun y ↦ ρ t y * u t y) x) ↔
         (∀ t ∈ s, ∀ x : ℝ,
            timeDeriv u t x + u t x * spatialDeriv u t x +
              deriv (helmholtzConv L
                (fun y ↦ u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
                  - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2)) x = 0)) := by
    intro hu hρ huper hρper
    have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
    have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by decide)
    have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
    have hux : ContDiff ℝ 2 (Function.uncurry (spatialDeriv u)) :=
      contDiff_spatialDeriv (n := 2) hu
    have hux1 : ContDiff ℝ 1 (Function.uncurry (spatialDeriv u)) := hux.of_le (by decide)
    have h_uxx : spatialDeriv (spatialDeriv u) = spatialDeriv₂ u := by
      ext t x; rw [spatialDeriv₂_apply, spatialDeriv_apply]
    have h_uxxx : spatialDeriv (spatialDeriv₂ u) = spatialDeriv₃ u := by
      ext t x; rw [spatialDeriv₃_apply, spatialDeriv_apply]
    have huxx : ContDiff ℝ 1 (Function.uncurry (spatialDeriv₂ u)) := by
      rw [← h_uxx]; exact contDiff_spatialDeriv (n := 1) hux
    have hut : ContDiff ℝ 2 (Function.uncurry (timeDeriv u)) :=
      contDiff_timeDeriv (n := 2) hu
    have huxt : ContDiff ℝ 1 (Function.uncurry (timeDeriv (spatialDeriv u))) :=
      contDiff_timeDeriv (n := 1) hux
    have hF_c1 : ∀ t, ContDiff ℝ 1 (fun y ↦
        u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2) := fun t ↦
      (((((contDiff_slice_space hu1 t).pow 2).add
        (contDiff_const.mul ((contDiff_slice_space hux1 t).pow 2))).sub
        (contDiff_const.mul (contDiff_slice_space hu1 t))).add
        (contDiff_const.mul (contDiff_slice_space huxx t))).add
        (contDiff_const.mul ((contDiff_slice_space hρ1 t).pow 2))
    have hF_per : ∀ t, Function.Periodic (fun y ↦
        u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2) L := fun t y ↦ by
      have h1 := periodic_appendixGIntegrand (A := A) (μ := μ) (huper t) y
      have h2 := periodic_appendixHIntegrand (hρper t) y
      dsimp only at h1 h2 ⊢
      linarith
    have hF_deriv : ∀ t x,
        deriv (fun y ↦
          u t y ^ 2 + (1 / 2) * spatialDeriv u t y ^ 2
            - A * u t y + μ * spatialDeriv₂ u t y + (1 / 2) * ρ t y ^ 2) x =
          2 * u t x * spatialDeriv u t x + spatialDeriv u t x * spatialDeriv₂ u t x
            - A * spatialDeriv u t x + μ * spatialDeriv₃ u t x
            + ρ t x * spatialDeriv ρ t x := by
      intro t x
      have hdu := hasDerivAt_spatial hu1 t x
      have hdux := hasDerivAt_spatial hux1 t x
      have hduxx := hasDerivAt_spatial huxx t x
      have hdρ := hasDerivAt_spatial hρ1 t x
      have hdF := ((((hdu.pow 2).add ((hdux.pow 2).const_mul (1 / 2))).sub
        (hdu.const_mul A)).add (hduxx.const_mul μ)).add ((hdρ.pow 2).const_mul (1 / 2))
      have heq := hdF.deriv
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at heq
      change deriv (fun y ↦
        u t y ^ 2 + 1 / 2 * spatialDeriv u t y ^ 2
          - A * u t y + μ * spatialDeriv₂ u t y + 1 / 2 * ρ t y ^ 2) x = _ at heq
      rw [heq, h_uxx, h_uxxx]
      ring
    have hw_c2 : ∀ t, ContDiff ℝ 2 (fun y ↦
        timeDeriv u t y + u t y * spatialDeriv u t y +
          deriv (helmholtzConv L (fun z ↦
            u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
              - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)) y) := fun t ↦ by
      have hg3 := contDiff_helmholtzConv_three hL (hF_per t) (hF_c1 t)
      have hgc2 : ContDiff ℝ 2 (deriv (helmholtzConv L (fun z ↦
          u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
            - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2))) :=
        (contDiff_succ_iff_deriv.mp hg3).2.2
      exact ((contDiff_slice_space hut t).add
        ((contDiff_slice_space (hu.of_le (by decide)) t).mul
          (contDiff_slice_space hux t))).add hgc2
    have hw_per : ∀ t, Function.Periodic (fun y ↦
        timeDeriv u t y + u t y * spatialDeriv u t y +
          deriv (helmholtzConv L (fun z ↦
            u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
              - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)) y) L := by
      intro t y
      have hut_per : Function.Periodic (timeDeriv u t) L := fun z ↦ by
        simp only [timeDeriv_apply]
        have hfun : (fun s ↦ u s (z + L)) = fun s ↦ u s z := funext fun s ↦ huper s z
        rw [hfun]
      have hux_per : Function.Periodic (spatialDeriv u t) L := by
        rw [spatialDeriv_def]; exact (huper t).deriv
      have hg_per : Function.Periodic (deriv (helmholtzConv L (fun z ↦
          u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
            - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2))) L :=
        (periodic_helmholtzConv hL (hF_per t) (hF_c1 t).continuous).deriv
      dsimp only
      rw [hut_per y, huper t y, hux_per y, hg_per y]
    have hw_ode : ∀ t x,
        let w : ℝ → ℝ := fun y ↦
          timeDeriv u t y + u t y * spatialDeriv u t y +
            deriv (helmholtzConv L (fun z ↦
              u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
                - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)) y
        w x - deriv (deriv w) x =
          timeDeriv u t x - timeDeriv (spatialDeriv₂ u) t x
            - A * spatialDeriv u t x + 3 * u t x * spatialDeriv u t x
            - (2 * spatialDeriv u t x * spatialDeriv₂ u t x + u t x * spatialDeriv₃ u t x
                - μ * spatialDeriv₃ u t x - ρ t x * spatialDeriv ρ t x) := by
      intro t x w
      have hut1 : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) := hut.of_le (by decide)
      have hd_ut : ∀ y, HasDerivAt (timeDeriv u t) (timeDeriv (spatialDeriv u) t y) y := by
        intro y
        have h1 := hasDerivAt_spatial hut1 t y
        rwa [spatialDeriv_timeDeriv_eq hu2 t y] at h1
      have hd_uux : ∀ y, HasDerivAt (fun z ↦ u t z * spatialDeriv u t z)
          (spatialDeriv u t y ^ 2 + u t y * spatialDeriv₂ u t y) y := fun y ↦ by
        have hm := (hasDerivAt_spatial hu1 t y).mul (hasDerivAt_spatial hux1 t y)
        convert hm using 1
        rw [h_uxx]
        ring
      have hg3 := contDiff_helmholtzConv_three hL (hF_per t) (hF_c1 t)
      have hgc2 : ContDiff ℝ 2 (deriv (helmholtzConv L (fun z ↦
          u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
            - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2))) :=
        (contDiff_succ_iff_deriv.mp hg3).2.2
      have hgc1 : ContDiff ℝ 1 (deriv (helmholtzConv L (fun z ↦
          u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
            - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2))) :=
        hgc2.of_le (by decide)
      have hd1_w : deriv w = fun y ↦
          timeDeriv (spatialDeriv u) t y +
            (spatialDeriv u t y ^ 2 + u t y * spatialDeriv₂ u t y) +
            deriv (deriv (helmholtzConv L (fun z ↦
              u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
                - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2))) y := by
        ext y
        have hdg := (hgc1.differentiable one_ne_zero y).hasDerivAt
        exact ((hd_ut y).add (hd_uux y)).add hdg |>.deriv
      have hd_utt : HasDerivAt (timeDeriv (spatialDeriv u) t)
          (timeDeriv (spatialDeriv₂ u) t x) x := by
        have h1 := hasDerivAt_spatial huxt t x
        rw [spatialDeriv_timeDeriv_eq hux t x, h_uxx] at h1
        exact h1
      have hd_uux2 : HasDerivAt (fun y ↦ spatialDeriv u t y ^ 2 + u t y * spatialDeriv₂ u t y)
          (3 * spatialDeriv u t x * spatialDeriv₂ u t x + u t x * spatialDeriv₃ u t x) x := by
        have hd1 := ((hasDerivAt_spatial hux1 t x).pow 2).add
          ((hasDerivAt_spatial hu1 t x).mul (hasDerivAt_spatial huxx t x))
        convert hd1 using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        rw [h_uxx, h_uxxx]
        ring
      have hdg2 : HasDerivAt (deriv (deriv (helmholtzConv L (fun z ↦
          u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
            - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2))))
          (deriv (deriv (deriv (helmholtzConv L (fun z ↦
            u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
              - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)))) x) x :=
        ((contDiff_succ_iff_deriv.mp hgc2).2.2.differentiable one_ne_zero x).hasDerivAt
      have hd2_w : deriv (deriv w) x =
          timeDeriv (spatialDeriv₂ u) t x +
            (3 * spatialDeriv u t x * spatialDeriv₂ u t x + u t x * spatialDeriv₃ u t x) +
            deriv (deriv (deriv (helmholtzConv L (fun z ↦
              u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
                - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)))) x := by
        rw [hd1_w]
        exact ((hd_utt.add hd_uux2).add hdg2).deriv
      have hhelm := deriv_helmholtzConv_sub_third_deriv hL (hF_per t) (hF_c1 t) x
      rw [hF_deriv t x] at hhelm
      dsimp only [w]
      rw [hd2_w]
      linarith
    constructor
    · intro hexp t ht x
      refine eq_zero_of_helmholtz_eq_zero hL (hw_per t) (hw_c2 t) (fun y ↦ ?_) x
      rw [hw_ode t y]
      have hpy := hexp t ht y
      simp only [one_mul, mul_zero, zero_mul, sub_zero, add_zero] at hpy
      linarith
    · intro hhyp t ht x
      have hw0 : ∀ y,
          timeDeriv u t y + u t y * spatialDeriv u t y +
            deriv (helmholtzConv L (fun z ↦
              u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
                - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)) y = 0 :=
        hhyp t ht
      have hderiv0 : deriv (deriv (fun y ↦
          timeDeriv u t y + u t y * spatialDeriv u t y +
            deriv (helmholtzConv L (fun z ↦
              u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
                - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)) y)) x = 0 := by
        have hfun : (fun y ↦
            timeDeriv u t y + u t y * spatialDeriv u t y +
              deriv (helmholtzConv L (fun z ↦
                u t z ^ 2 + (1 / 2) * spatialDeriv u t z ^ 2
                  - A * u t z + μ * spatialDeriv₂ u t z + (1 / 2) * ρ t z ^ 2)) y) =
            fun _ ↦ 0 := funext hw0
        rw [hfun]
        simp
      have hode := hw_ode t x
      dsimp only at hode
      rw [hw0 x, hderiv0, sub_zero] at hode
      simp only [one_mul, mul_zero, zero_mul, sub_zero, add_zero]
      linarith
  constructor
  · rintro ⟨hu, hρ, huper, hρper, hexp, hcont⟩
    exact ⟨hu, hρ, huper, hρper,
      (hpde_iff hu hρ huper hρper).mp hexp,
      (hcont_iff hu hρ).mp hcont⟩
  · rintro ⟨hu, hρ, huper, hρper, hhyp, hcont⟩
    exact ⟨hu, hρ, huper, hρper,
      (hpde_iff hu hρ huper hρper).mpr hhyp,
      (hcont_iff hu hρ).mpr hcont⟩

/-! ### Third-order conservation law $H$ and the Appendix proof via $K_1, K_2, K_3$ -/

/-- Third-order periodic conserved quantity for continuous R2CH with $\sigma = 1, \Omega = 0$:
$H(t) = \int_0^L (u^3 + u u_x^2 - A u^2 - \mu u_x^2 + u \rho^2)\,dx$. -/
noncomputable def contThirdInvariant (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (u t x ^ 3 + u t x * spatialDeriv u t x ^ 2 - A * u t x ^ 2
      - μ * spatialDeriv u t x ^ 2 + u t x * ρ t x ^ 2)

theorem contThirdInvariant_def (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) :
    contThirdInvariant L A μ u ρ = fun t ↦
      ∫ x in (0 : ℝ)..L,
        (u t x ^ 3 + u t x * spatialDeriv u t x ^ 2 - A * u t x ^ 2
          - μ * spatialDeriv u t x ^ 2 + u t x * ρ t x ^ 2) := by rfl

@[simp]
theorem contThirdInvariant_apply (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    contThirdInvariant L A μ u ρ t =
      ∫ x in (0 : ℝ)..L,
        (u t x ^ 3 + u t x * spatialDeriv u t x ^ 2 - A * u t x ^ 2
          - μ * spatialDeriv u t x ^ 2 + u t x * ρ t x ^ 2) := by rfl

/-- Density-coupling vanishing identity $\int_0^L u \rho \rho_t\,dx = 0$ via
$\rho_t = -(u \rho)_x$ and periodicity of $(u \rho)^2$. -/
theorem intervalIntegral_u_rho_rho_t_eq_zero {A μ L : ℝ} {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ}
    (hsol : IsHyperbolicR2CH A μ L s u ρ) {t : ℝ} (ht : t ∈ s) :
    ∫ x in (0 : ℝ)..L, u t x * ρ t x * timeDeriv ρ t x = 0 := by
  rcases hsol with ⟨hu, hρ, huper, hρper, _, hcont⟩
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
  have hper_φ : Function.Periodic (fun x ↦ -(1 / 2 : ℝ) * (u t x * ρ t x) ^ 2) L := fun x ↦ by
    dsimp only; rw [huper t x, hρper t x]
  have hd_φ : ∀ x, HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * (u t y * ρ t y) ^ 2)
      (u t x * ρ t x * timeDeriv ρ t x) x := by
    intro x
    have hd := (((hasDerivAt_spatial hu1 t x).mul (hasDerivAt_spatial hρ1 t x)).pow 2).const_mul
      (-(1 / 2 : ℝ))
    have hpt : timeDeriv ρ t x =
        -(spatialDeriv u t x * ρ t x + u t x * spatialDeriv ρ t x) := by
      linarith [hcont t ht x]
    convert hd using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply]
    rw [hpt]
    ring
  have hcont_d : Continuous (fun x ↦ u t x * ρ t x * timeDeriv ρ t x) :=
    ((contDiff_slice_space hu1 t).continuous.mul
      (contDiff_slice_space hρ1 t).continuous).mul
      (contDiff_slice_space (contDiff_timeDeriv (n := 0) hρ1) t).continuous
  exact intervalIntegral_deriv_eq_zero_of_periodic hper_φ hd_φ hcont_d

/-- First integral piece $K_1$ in the time derivative of $H$. -/
noncomputable def appendixK1 (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..L,
    (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
      (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
        + deriv (appendixPotentialH L ρ t) x)

theorem appendixK1_def (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) :
    appendixK1 L A μ u ρ = fun t ↦
      -∫ x in (0 : ℝ)..L,
        (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
          (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
            + deriv (appendixPotentialH L ρ t) x) := by rfl

@[simp]
theorem appendixK1_apply (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    appendixK1 L A μ u ρ t =
      -∫ x in (0 : ℝ)..L,
        (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
          (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
            + deriv (appendixPotentialH L ρ t) x) := by rfl

/-- Second integral piece $K_2$ in the time derivative of $H$. -/
noncomputable def appendixK2 (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..L,
    (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
      (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
        + deriv (deriv (appendixPotentialG L A μ u t)) x
        + deriv (deriv (appendixPotentialH L ρ t)) x)

theorem appendixK2_def (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) :
    appendixK2 L A μ u ρ = fun t ↦
      -∫ x in (0 : ℝ)..L,
        (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
          (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
            + deriv (deriv (appendixPotentialG L A μ u t)) x
            + deriv (deriv (appendixPotentialH L ρ t)) x) := by rfl

@[simp]
theorem appendixK2_apply (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    appendixK2 L A μ u ρ t =
      -∫ x in (0 : ℝ)..L,
        (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
          (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
            + deriv (deriv (appendixPotentialG L A μ u t)) x
            + deriv (deriv (appendixPotentialH L ρ t)) x) := by rfl

/-- Third integral piece $K_3$ in the time derivative of $H$. -/
noncomputable def appendixK3 (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..L,
    (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
      + deriv (appendixPotentialH L ρ t) x) * ρ t x ^ 2

theorem appendixK3_def (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) :
    appendixK3 L A μ u ρ = fun t ↦
      -∫ x in (0 : ℝ)..L,
        (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
          + deriv (appendixPotentialH L ρ t) x) * ρ t x ^ 2 := by rfl

@[simp]
theorem appendixK3_apply (L A μ : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    appendixK3 L A μ u ρ t =
      -∫ x in (0 : ℝ)..L,
        (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
          + deriv (appendixPotentialH L ρ t) x) * ρ t x ^ 2 := by rfl

/-- Integration-by-parts identity
$-\int_0^L u^2 u_x u_{xx}\,dx = \int_0^L u u_x^3\,dx$ for $L$-periodic $C^2$ functions. -/
theorem neg_integral_u_sq_ux_uxx {L : ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) (huper : Function.Periodic (u t) L) :
    -∫ x in (0 : ℝ)..L, u t x ^ 2 * spatialDeriv u t x * spatialDeriv₂ u t x =
      ∫ x in (0 : ℝ)..L, u t x * spatialDeriv u t x ^ 3 := by
  have hu1 : ContDiff ℝ 1 (u t) := hu.of_le (by decide)
  have hux := contDiff_spatialDeriv_slice hu
  have huxx_c := continuous_spatialDeriv₂_slice hu
  have hux_per := periodic_spatialDeriv_slice huper
  have hper : Function.Periodic (fun x ↦ (1 / 2 : ℝ) * u t x ^ 2 * spatialDeriv u t x ^ 2) L :=
    fun x ↦ by dsimp only; rw [huper x, hux_per x]
  have hd : ∀ x, HasDerivAt (fun y ↦ (1 / 2 : ℝ) * u t y ^ 2 * spatialDeriv u t y ^ 2)
      (u t x * spatialDeriv u t x ^ 3 + u t x ^ 2 * spatialDeriv u t x * spatialDeriv₂ u t x) x :=
    fun x ↦ by
      have hd_u : HasDerivAt (u t) (spatialDeriv u t x) x := by
        rw [spatialDeriv_apply]; exact (hu1.differentiable one_ne_zero x).hasDerivAt
      have hd_ux : HasDerivAt (spatialDeriv u t) (spatialDeriv₂ u t x) x := by
        rw [spatialDeriv₂_apply]; exact (hux.differentiable one_ne_zero x).hasDerivAt
      have hbase := (((hd_u.pow 2).const_mul (1 / 2 : ℝ)).mul (hd_ux.pow 2))
      convert hbase using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
      ring
  have hi1 : IntervalIntegrable (fun x ↦ u t x * spatialDeriv u t x ^ 3) volume 0 L :=
    (hu.continuous.mul (hux.continuous.pow 3)).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable
      (fun x ↦ u t x ^ 2 * spatialDeriv u t x * spatialDeriv₂ u t x) volume 0 L :=
    (((hu.continuous.pow 2).mul hux.continuous).mul huxx_c).intervalIntegrable 0 L
  have hc_sum : Continuous (fun x ↦
      u t x * spatialDeriv u t x ^ 3 + u t x ^ 2 * spatialDeriv u t x * spatialDeriv₂ u t x) :=
    (hu.continuous.mul (hux.continuous.pow 3)).add
      (((hu.continuous.pow 2).mul hux.continuous).mul huxx_c)
  have h0 := intervalIntegral_deriv_eq_zero_of_periodic hper hd hc_sum
  rw [intervalIntegral.integral_add hi1 hi2] at h0
  linarith

/-- Integration-by-parts identity
$-\int_0^L 2 \mu u u_x u_{xx}\,dx = \int_0^L \mu u_x^3\,dx$ for $L$-periodic $C^2$ functions. -/
theorem neg_integral_two_mu_u_ux_uxx {L μ : ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (u t)) (huper : Function.Periodic (u t) L) :
    -∫ x in (0 : ℝ)..L, 2 * μ * u t x * spatialDeriv u t x * spatialDeriv₂ u t x =
      ∫ x in (0 : ℝ)..L, μ * spatialDeriv u t x ^ 3 := by
  have hu1 : ContDiff ℝ 1 (u t) := hu.of_le (by decide)
  have hux := contDiff_spatialDeriv_slice hu
  have huxx_c := continuous_spatialDeriv₂_slice hu
  have hux_per := periodic_spatialDeriv_slice huper
  have hper : Function.Periodic (fun x ↦ μ * u t x * spatialDeriv u t x ^ 2) L := fun x ↦ by
    dsimp only; rw [huper x, hux_per x]
  have hd : ∀ x, HasDerivAt (fun y ↦ μ * u t y * spatialDeriv u t y ^ 2)
      (μ * spatialDeriv u t x ^ 3 + 2 * μ * u t x * spatialDeriv u t x * spatialDeriv₂ u t x) x :=
    fun x ↦ by
      have hd_u : HasDerivAt (u t) (spatialDeriv u t x) x := by
        rw [spatialDeriv_apply]; exact (hu1.differentiable one_ne_zero x).hasDerivAt
      have hd_ux : HasDerivAt (spatialDeriv u t) (spatialDeriv₂ u t x) x := by
        rw [spatialDeriv₂_apply]; exact (hux.differentiable one_ne_zero x).hasDerivAt
      have hbase := ((hd_u.const_mul μ).mul (hd_ux.pow 2))
      convert hbase using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
      ring
  have hi1 : IntervalIntegrable (fun x ↦ μ * spatialDeriv u t x ^ 3) volume 0 L :=
    (continuous_const.mul (hux.continuous.pow 3)).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable
      (fun x ↦ 2 * μ * u t x * spatialDeriv u t x * spatialDeriv₂ u t x) volume 0 L :=
    ((((continuous_const.mul hu.continuous).mul hux.continuous).mul
      huxx_c).intervalIntegrable 0 L)
  have hc_sum : Continuous (fun x ↦
      μ * spatialDeriv u t x ^ 3 + 2 * μ * u t x * spatialDeriv u t x * spatialDeriv₂ u t x) :=
    (continuous_const.mul (hux.continuous.pow 3)).add
      (((continuous_const.mul hu.continuous).mul hux.continuous).mul huxx_c)
  have h0 := intervalIntegral_deriv_eq_zero_of_periodic hper hd hc_sum
  rw [intervalIntegral.integral_add hi1 hi2] at h0
  linarith

/-- Time derivative of the third-order invariant $H$ equals $K_1 + K_2 + K_3$. -/
theorem hasDerivAt_contThirdInvariant_eq_sum_K {A μ L : ℝ} (hL : 0 < L) {s : Set ℝ}
    {u ρ : ℝ → ℝ → ℝ} (hsol : IsHyperbolicR2CH A μ L s u ρ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (contThirdInvariant L A μ u ρ)
      (appendixK1 L A μ u ρ t + appendixK2 L A μ u ρ t + appendixK3 L A μ u ρ t) t := by
  have hA4 : ∀ x, timeDeriv u t x =
      -(u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
        + deriv (appendixPotentialH L ρ t) x) := fun x ↦ by
    linarith [hyperbolicR2CH_eq_A4 hsol ht x]
  have hρρt := intervalIntegral_u_rho_rho_t_eq_zero hsol ht
  rcases hsol with ⟨hu, hρ, huper, hρper, _, _⟩
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by decide)
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
  have hux : ContDiff ℝ 2 (Function.uncurry (spatialDeriv u)) :=
    contDiff_spatialDeriv (n := 2) hu
  have hux1 : ContDiff ℝ 1 (Function.uncurry (spatialDeriv u)) := hux.of_le (by decide)
  have h_uxx : spatialDeriv (spatialDeriv u) = spatialDeriv₂ u := by
    rw [spatialDeriv₂_def, spatialDeriv_def]
  have huxx : ContDiff ℝ 1 (Function.uncurry (spatialDeriv₂ u)) := by
    rw [← h_uxx]; exact contDiff_spatialDeriv (n := 1) hux
  have hg2 : ContDiff ℝ 2 (appendixPotentialG L A μ u t) :=
    contDiff_appendixPotentialG hL (contDiff_slice_space hu2 t) (huper t)
  have hh2 : ContDiff ℝ 2 (appendixPotentialH L ρ t) :=
    contDiff_appendixPotentialH hL (contDiff_slice_space hρ t).continuous (hρper t)
  have hg1 : ContDiff ℝ 1 (deriv (appendixPotentialG L A μ u t)) :=
    (contDiff_succ_iff_deriv.mp hg2).2.2
  have hh1 : ContDiff ℝ 1 (deriv (appendixPotentialH L ρ t)) :=
    (contDiff_succ_iff_deriv.mp hh2).2.2
  have hut1 : ContDiff ℝ 1 (Function.uncurry (timeDeriv u)) :=
    (contDiff_timeDeriv (n := 2) hu).of_le (by decide)
  have hA4_x : ∀ x, timeDeriv (spatialDeriv u) t x =
      -(spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
        + deriv (deriv (appendixPotentialG L A μ u t)) x
        + deriv (deriv (appendixPotentialH L ρ t)) x) := by
    intro x
    have hfun : (fun y ↦ timeDeriv u t y) = fun y ↦
        -(u t y * spatialDeriv u t y + deriv (appendixPotentialG L A μ u t) y
          + deriv (appendixPotentialH L ρ t) y) := funext hA4
    have hd_lhs : HasDerivAt (fun y ↦ timeDeriv u t y)
        (timeDeriv (spatialDeriv u) t x) x := by
      have h1 := hasDerivAt_spatial hut1 t x
      rwa [spatialDeriv_timeDeriv_eq hu2 t x] at h1
    have hd_rhs : HasDerivAt (fun y ↦
        -(u t y * spatialDeriv u t y + deriv (appendixPotentialG L A μ u t) y
          + deriv (appendixPotentialH L ρ t) y))
        (-(spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
          + deriv (deriv (appendixPotentialG L A μ u t)) x
          + deriv (deriv (appendixPotentialH L ρ t)) x)) x := by
      have hprod := (hasDerivAt_spatial hu1 t x).mul (hasDerivAt_spatial hux1 t x)
      have hdg := (hg1.differentiable one_ne_zero x).hasDerivAt
      have hdh := (hh1.differentiable one_ne_zero x).hasDerivAt
      convert ((hprod.add hdg).add hdh).neg using 1
      rw [h_uxx]
      ring
    rw [hfun] at hd_lhs
    exact hd_lhs.unique hd_rhs
  let F : ℝ → ℝ → ℝ := fun s x ↦
    u s x ^ 3 + u s x * spatialDeriv u s x ^ 2 - A * u s x ^ 2
      - μ * spatialDeriv u s x ^ 2 + u s x * ρ s x ^ 2
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    ((((hu1.pow 3).add (hu1.mul (hux1.pow 2))).sub
      (contDiff_const.mul (hu1.pow 2))).sub
      (contDiff_const.mul (hux1.pow 2))).add (hu1.mul (hρ1.pow 2))
  have hdF_int := hasDerivAt_intervalIntegral_of_contDiff hF 0 L t
  have htd_pt : ∀ x, timeDeriv F t x =
      -((3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
          (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
            + deriv (appendixPotentialH L ρ t) x)) +
      -((2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
          (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
            + deriv (deriv (appendixPotentialG L A μ u t)) x
            + deriv (deriv (appendixPotentialH L ρ t)) x)) +
      -((u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
          + deriv (appendixPotentialH L ρ t) x) * ρ t x ^ 2) +
      2 * (u t x * ρ t x * timeDeriv ρ t x) := by
    intro x
    have hdu := hasDerivAt_time hu1 t x
    have hdux := hasDerivAt_time hux1 t x
    have hdρ := hasDerivAt_time hρ1 t x
    have hd_pt : HasDerivAt (fun s ↦ F s x)
        (↑3 * u t x ^ (3 - 1) * timeDeriv u t x
          + (timeDeriv u t x * spatialDeriv u t x ^ 2
            + u t x * (↑2 * spatialDeriv u t x ^ (2 - 1) * timeDeriv (spatialDeriv u) t x))
          - A * (↑2 * u t x ^ (2 - 1) * timeDeriv u t x)
          - μ * (↑2 * spatialDeriv u t x ^ (2 - 1) * timeDeriv (spatialDeriv u) t x)
          + (timeDeriv u t x * ρ t x ^ 2 + u t x * (↑2 * ρ t x ^ (2 - 1) * timeDeriv ρ t x)))
        t :=
      ((((hdu.pow 3).add (hdu.mul (hdux.pow 2))).sub
        ((hdu.pow 2).const_mul A)).sub
        ((hdux.pow 2).const_mul μ)).add (hdu.mul (hdρ.pow 2))
    have htd : timeDeriv F t x =
        3 * u t x ^ 2 * timeDeriv u t x
          + (timeDeriv u t x * spatialDeriv u t x ^ 2
            + u t x * (2 * spatialDeriv u t x * timeDeriv (spatialDeriv u) t x))
          - 2 * A * u t x * timeDeriv u t x
          - 2 * μ * spatialDeriv u t x * timeDeriv (spatialDeriv u) t x
          + (timeDeriv u t x * ρ t x ^ 2 + u t x * (2 * ρ t x * timeDeriv ρ t x)) := by
      have heq := hd_pt.deriv
      simp only [Nat.reduceSub, pow_one] at heq
      rw [timeDeriv_apply, heq]
      ring
    rw [htd, hA4 x, hA4_x x]
    ring
  have hu_c : Continuous (u t) := (contDiff_slice_space hu1 t).continuous
  have hux_c : Continuous (spatialDeriv u t) := (contDiff_slice_space hux1 t).continuous
  have huxx_c : Continuous (spatialDeriv₂ u t) := (contDiff_slice_space huxx t).continuous
  have hρ_c : Continuous (ρ t) := (contDiff_slice_space hρ1 t).continuous
  have hg'_c : Continuous (deriv (appendixPotentialG L A μ u t)) := hg1.continuous
  have hh'_c : Continuous (deriv (appendixPotentialH L ρ t)) := hh1.continuous
  have hg''_c : Continuous (deriv (deriv (appendixPotentialG L A μ u t))) :=
    (contDiff_one_iff_deriv.mp hg1).2
  have hh''_c : Continuous (deriv (deriv (appendixPotentialH L ρ t))) :=
    (contDiff_one_iff_deriv.mp hh1).2
  have hρt_c : Continuous (timeDeriv ρ t) :=
    (contDiff_slice_space (contDiff_timeDeriv (n := 0) hρ1) t).continuous
  have hi1 : IntervalIntegrable (fun x ↦
      -((3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
        (u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
          + deriv (appendixPotentialH L ρ t) x))) volume 0 L :=
    ((((((continuous_const.mul (hu_c.pow 2)).add (hux_c.pow 2)).sub
      (continuous_const.mul hu_c)).mul
      (((hu_c.mul hux_c).add hg'_c).add hh'_c))).neg).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun x ↦
      -((2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
        (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
          + deriv (deriv (appendixPotentialG L A μ u t)) x
          + deriv (deriv (appendixPotentialH L ρ t)) x))) volume 0 L :=
    (((((continuous_const.mul hu_c).mul hux_c).sub (continuous_const.mul hux_c)).mul
      ((((hux_c.pow 2).add (hu_c.mul huxx_c)).add hg''_c).add hh''_c)).neg).intervalIntegrable
      0 L
  have hi3 : IntervalIntegrable (fun x ↦
      -((u t x * spatialDeriv u t x + deriv (appendixPotentialG L A μ u t) x
        + deriv (appendixPotentialH L ρ t) x) * ρ t x ^ 2)) volume 0 L :=
    (((((hu_c.mul hux_c).add hg'_c).add hh'_c).mul (hρ_c.pow 2)).neg).intervalIntegrable 0 L
  have hi4 : IntervalIntegrable (fun x ↦ 2 * (u t x * ρ t x * timeDeriv ρ t x)) volume 0 L :=
    (continuous_const.mul ((hu_c.mul hρ_c).mul hρt_c)).intervalIntegrable 0 L
  have hint_eq : ∫ x in (0 : ℝ)..L, timeDeriv F t x =
      appendixK1 L A μ u ρ t + appendixK2 L A μ u ρ t + appendixK3 L A μ u ρ t := by
    simp_rw [htd_pt]
    rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_neg, intervalIntegral.integral_neg,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hρρt, mul_zero,
      add_zero]
    rw [appendixK1_apply, appendixK2_apply, appendixK3_apply]
  change HasDerivAt (contThirdInvariant L A μ u ρ) _ t at hdF_int
  rw [hint_eq] at hdF_int
  exact hdF_int

/-- Cancellation of the three decomposition integrals $K_1 + K_2 + K_3 = 0$ for any $L$-periodic
$C^2$ velocity $u(t, \cdot)$ and continuous $L$-periodic density $\rho(t, \cdot)$ ($L > 0$). -/
theorem appendixK1_add_K2_add_K3_eq_zero {L : ℝ} (hL : 0 < L) (A μ : ℝ)
    {u ρ : ℝ → ℝ → ℝ} (t : ℝ)
    (hu : ContDiff ℝ 2 (u t)) (hρ : Continuous (ρ t))
    (huper : Function.Periodic (u t) L) (hρper : Function.Periodic (ρ t) L) :
    appendixK1 L A μ u ρ t + appendixK2 L A μ u ρ t + appendixK3 L A μ u ρ t = 0 := by
  let g : ℝ → ℝ := appendixPotentialG L A μ u t
  let h : ℝ → ℝ := appendixPotentialH L ρ t
  have hu1 : ContDiff ℝ 1 (u t) := hu.of_le (by decide)
  have hux := contDiff_spatialDeriv_slice hu
  have huxx_c := continuous_spatialDeriv₂_slice hu
  have hg2 : ContDiff ℝ 2 g := contDiff_appendixPotentialG hL hu huper
  have hh2 : ContDiff ℝ 2 h := contDiff_appendixPotentialH hL hρ hρper
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg2).2.2
  have hh1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh2).2.2
  have hux_per := periodic_spatialDeriv_slice huper
  have hg_per : Function.Periodic g L := periodic_appendixPotentialG hL hu huper
  have hh_per : Function.Periodic h L := periodic_appendixPotentialH hL hρ hρper
  have hg'_per : Function.Periodic (deriv g) L := hg_per.deriv
  have hh'_per : Function.Periodic (deriv h) L := hh_per.deriv
  let Θ : ℝ → ℝ := fun x ↦
    (1 / 4 : ℝ) * u t x ^ 4 + u t x ^ 2 * spatialDeriv u t x ^ 2
      - 2 * μ * u t x * spatialDeriv u t x ^ 2
      + u t x ^ 2 * (g x + h x) + (g x + h x) ^ 2 - (deriv g x + deriv h x) ^ 2
      - 2 * μ * spatialDeriv u t x * (deriv g x + deriv h x)
  let S : ℝ → ℝ := fun x ↦
    (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
        (u t x * spatialDeriv u t x + deriv g x + deriv h x) +
      (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
        (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
          + deriv (deriv g) x + deriv (deriv h) x) +
      (u t x * spatialDeriv u t x + deriv g x + deriv h x) * ρ t x ^ 2
  have hΘ_per : Function.Periodic Θ L := fun x ↦ by
    dsimp only [Θ]
    rw [huper x, hux_per x, hg_per x, hh_per x, hg'_per x, hh'_per x]
  have hΘ_d : ∀ x, HasDerivAt Θ (S x) x := by
    intro x
    have hd_u : HasDerivAt (u t) (spatialDeriv u t x) x := by
      rw [spatialDeriv_apply]; exact (hu1.differentiable one_ne_zero x).hasDerivAt
    have hd_ux : HasDerivAt (spatialDeriv u t) (spatialDeriv₂ u t x) x := by
      rw [spatialDeriv₂_apply]; exact (hux.differentiable one_ne_zero x).hasDerivAt
    have hd_g : HasDerivAt g (deriv g x) x :=
      ((hg2.of_le (by decide)).differentiable one_ne_zero x).hasDerivAt
    have hd_h : HasDerivAt h (deriv h x) x :=
      ((hh2.of_le (by decide)).differentiable one_ne_zero x).hasDerivAt
    have hd_gx : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
      (hg1.differentiable one_ne_zero x).hasDerivAt
    have hd_hx : HasDerivAt (deriv h) (deriv (deriv h) x) x :=
      (hh1.differentiable one_ne_zero x).hasDerivAt
    have hd_Θ := (((((((hd_u.pow 4).const_mul (1 / 4 : ℝ)).add
      ((hd_u.pow 2).mul (hd_ux.pow 2))).sub
      ((hd_u.const_mul (2 * μ)).mul (hd_ux.pow 2))).add
      ((hd_u.pow 2).mul (hd_g.add hd_h))).add
      ((hd_g.add hd_h).pow 2)).sub
      ((hd_gx.add hd_hx).pow 2)).sub
      ((hd_ux.const_mul (2 * μ)).mul (hd_gx.add hd_hx))
    have hg_ode : g x = deriv (deriv g) x +
        (u t x ^ 2 + (1 / 2) * spatialDeriv u t x ^ 2 - A * u t x + μ * spatialDeriv₂ u t x) := by
      linarith [appendixPotentialG_sub_second_deriv hL (A := A) (μ := μ) hu huper x]
    have hh_ode : h x = deriv (deriv h) x + (1 / 2) * ρ t x ^ 2 := by
      linarith [appendixPotentialH_sub_second_deriv hL hρ hρper x]
    convert hd_Θ using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.pow_apply]
    dsimp only [S]
    rw [hg_ode, hh_ode]
    ring
  have hs1_c : Continuous (fun x ↦
      (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
        (u t x * spatialDeriv u t x + deriv g x + deriv h x)) :=
    (((continuous_const.mul (hu.continuous.pow 2)).add (hux.continuous.pow 2)).sub
      (continuous_const.mul hu.continuous)).mul
      (((hu.continuous.mul hux.continuous).add hg1.continuous).add hh1.continuous)
  have hs2_c : Continuous (fun x ↦
      (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
        (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
          + deriv (deriv g) x + deriv (deriv h) x)) :=
    (((continuous_const.mul hu.continuous).mul hux.continuous).sub
      (continuous_const.mul hux.continuous)).mul
      ((((hux.continuous.pow 2).add (hu.continuous.mul huxx_c)).add
        (contDiff_one_iff_deriv.mp hg1).2).add (contDiff_one_iff_deriv.mp hh1).2)
  have hs3_c : Continuous (fun x ↦
      (u t x * spatialDeriv u t x + deriv g x + deriv h x) * ρ t x ^ 2) :=
    (((hu.continuous.mul hux.continuous).add hg1.continuous).add hh1.continuous).mul (hρ.pow 2)
  have hS_c : Continuous S := (hs1_c.add hs2_c).add hs3_c
  have hS_int : ∫ x in (0 : ℝ)..L, S x = 0 :=
    intervalIntegral_deriv_eq_zero_of_periodic hΘ_per hΘ_d hS_c
  have hi1 : IntervalIntegrable (fun x ↦
      (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
        (u t x * spatialDeriv u t x + deriv g x + deriv h x)) volume 0 L :=
    hs1_c.intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun x ↦
      (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
        (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
          + deriv (deriv g) x + deriv (deriv h) x)) volume 0 L :=
    hs2_c.intervalIntegrable 0 L
  have hi3 : IntervalIntegrable (fun x ↦
      (u t x * spatialDeriv u t x + deriv g x + deriv h x) * ρ t x ^ 2) volume 0 L :=
    hs3_c.intervalIntegrable 0 L
  rw [appendixK1_apply, appendixK2_apply, appendixK3_apply]
  change -(∫ x in (0 : ℝ)..L, _) + -(∫ x in (0 : ℝ)..L, _) + -(∫ x in (0 : ℝ)..L, _) = 0
  have hsum :
      (∫ x in (0 : ℝ)..L,
          (3 * u t x ^ 2 + spatialDeriv u t x ^ 2 - 2 * A * u t x) *
            (u t x * spatialDeriv u t x + deriv g x + deriv h x)) +
        (∫ x in (0 : ℝ)..L,
          (2 * u t x * spatialDeriv u t x - 2 * μ * spatialDeriv u t x) *
            (spatialDeriv u t x ^ 2 + u t x * spatialDeriv₂ u t x
              + deriv (deriv g) x + deriv (deriv h) x)) +
        (∫ x in (0 : ℝ)..L,
          (u t x * spatialDeriv u t x + deriv g x + deriv h x) * ρ t x ^ 2) = 0 := by
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    exact hS_int
  linarith

/-- Conservation of the third-order invariant $H$ for solutions of the hyperbolic system
`IsHyperbolicR2CH` on period $L > 0$. -/
theorem hasDerivAt_contThirdInvariant_zero {A μ L : ℝ} (hL : 0 < L) {s : Set ℝ}
    {u ρ : ℝ → ℝ → ℝ} (hsol : IsHyperbolicR2CH A μ L s u ρ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (contThirdInvariant L A μ u ρ) 0 t := by
  have hd := hasDerivAt_contThirdInvariant_eq_sum_K hL hsol ht
  rcases hsol with ⟨hu, hρ, huper, hρper, _, _⟩
  have hsum := appendixK1_add_K2_add_K3_eq_zero hL A μ t
    (contDiff_slice_space (hu.of_le (by decide)) t)
    (contDiff_slice_space hρ t).continuous (huper t) (hρper t)
  rwa [hsum] at hd

/-- Conservation of the third-order invariant $H$ for solutions of the continuous R2CH system
with $\sigma = 1, \Omega = 0$ on period $L > 0$. -/
theorem hasDerivAt_contThirdInvariant_zero_of_continuousR2CH {A μ L : ℝ} (hL : 0 < L)
    {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ} (hsol : IsContinuousR2CH 1 A μ 0 L s u ρ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (contThirdInvariant L A μ u ρ) 0 t :=
  hasDerivAt_contThirdInvariant_zero hL
    ((isContinuousR2CH_one_zero_iff_hyperbolic hL).mp hsol) ht

/-! ### Non-vacuity: spatially non-constant smooth periodic solution jet at $t = 0$ -/

/-- Joint non-vacuity witness: for every $(A, \mu)$, there exists a spatially non-constant
$2\pi$-periodic smooth pair $(u, \rho)$ satisfying both `IsHyperbolicR2CH` and
`IsContinuousR2CH 1 A μ 0 (2 * π)` at $t = 0$ with positive density $\rho(0, \cdot) > 0$
and $dH/dt(0) = 0$. -/
theorem exists_nonconstant_hyperbolicR2CH_thirdInvariant (A μ : ℝ) :
    ∃ u ρ : ℝ → ℝ → ℝ,
      IsHyperbolicR2CH A μ (2 * Real.pi) {0} u ρ ∧
      IsContinuousR2CH 1 A μ 0 (2 * Real.pi) {0} u ρ ∧
      u 0 0 ≠ u 0 Real.pi ∧
      (∀ x, 0 < ρ 0 x) ∧
      HasDerivAt (contThirdInvariant (2 * Real.pi) A μ u ρ) 0 0 := by
  let u₀ : ℝ → ℝ := Real.cos
  let ρ₀ : ℝ → ℝ := fun _ ↦ 2
  let F₀ : ℝ → ℝ := fun y ↦
    u₀ y ^ 2 + (1 / 2) * deriv u₀ y ^ 2 - A * u₀ y + μ * deriv (deriv u₀) y + (1 / 2) * ρ₀ y ^ 2
  let v₀ : ℝ → ℝ := fun x ↦ -(u₀ x * deriv u₀ x + deriv (helmholtzConv (2 * Real.pi) F₀) x)
  let r₀ : ℝ → ℝ := fun x ↦ -deriv (fun y ↦ ρ₀ y * u₀ y) x
  let u : ℝ → ℝ → ℝ := fun t x ↦ u₀ x + t * v₀ x
  let ρ : ℝ → ℝ → ℝ := fun t x ↦ ρ₀ x + t * r₀ x
  have hdu₀ : deriv u₀ = fun y ↦ -Real.sin y :=
    funext fun y ↦ (Real.hasDerivAt_cos y).deriv
  have hddu₀ : deriv (deriv u₀) = fun y ↦ -Real.cos y := by
    rw [hdu₀]
    ext y
    exact (Real.hasDerivAt_sin y).neg.deriv
  have hr₀ : r₀ = fun x ↦ 2 * Real.sin x := by
    ext x
    have hd : HasDerivAt (fun y ↦ (2 : ℝ) * Real.cos y) (-(2 * Real.sin x)) x := by
      have h1 := (Real.hasDerivAt_cos x).const_mul (2 : ℝ)
      convert h1 using 1
      ring
    dsimp only [r₀, ρ₀, u₀]
    rw [hd.deriv]
    ring
  have hF₀_eq : F₀ = fun y ↦
      Real.cos y ^ 2 + (1 / 2) * (-Real.sin y) ^ 2 - A * Real.cos y
        + μ * (-Real.cos y) + (1 / 2) * (2 : ℝ) ^ 2 := by
    ext y
    dsimp only [F₀, u₀, ρ₀]
    rw [hddu₀, hdu₀]
  have hF₀_c4 : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) F₀ := by
    rw [hF₀_eq]
    have hc : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) Real.cos := Real.contDiff_cos.of_le le_top
    have hs : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) Real.sin := Real.contDiff_sin.of_le le_top
    exact ((((hc.pow 2).add (contDiff_const.mul (hs.neg.pow 2))).sub
      (contDiff_const.mul hc)).add (contDiff_const.mul hc.neg)).add contDiff_const
  have hF₀_per : Function.Periodic F₀ (2 * Real.pi) := by
    rw [hF₀_eq]
    intro y
    dsimp only
    rw [Real.cos_periodic y, Real.sin_periodic y]
  have hG_c4 : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) (helmholtzConv (2 * Real.pi) F₀) :=
    contDiff_helmholtzConv Real.two_pi_pos hF₀_per hF₀_c4
  have hG'_c3 : ContDiff ℝ 3 (deriv (helmholtzConv (2 * Real.pi) F₀)) := by
    have h4 : ((4 : ℕ∞) : WithTop ℕ∞) = (3 : WithTop ℕ∞) + 1 := by decide
    rw [h4, contDiff_succ_iff_deriv] at hG_c4
    exact hG_c4.2.2
  have hG'_per : Function.Periodic (deriv (helmholtzConv (2 * Real.pi) F₀)) (2 * Real.pi) :=
    (periodic_helmholtzConv Real.two_pi_pos hF₀_per hF₀_c4.continuous).deriv
  have hu₀_c3 : ContDiff ℝ 3 u₀ := Real.contDiff_cos.of_le le_top
  have hdu₀_c3 : ContDiff ℝ 3 (deriv u₀) := by
    rw [hdu₀]; exact Real.contDiff_sin.neg.of_le le_top
  have hv₀_c3 : ContDiff ℝ 3 v₀ :=
    ((hu₀_c3.mul hdu₀_c3).add hG'_c3).neg
  have hv₀_per : Function.Periodic v₀ (2 * Real.pi) := fun x ↦ by
    have hu₀_per : Function.Periodic u₀ (2 * Real.pi) := Real.cos_periodic
    have hdu_per : Function.Periodic (deriv u₀) (2 * Real.pi) := hu₀_per.deriv
    dsimp only [v₀]
    rw [hu₀_per x, hdu_per x, hG'_per x]
  have hu_c3 : ContDiff ℝ 3 (Function.uncurry u) :=
    (hu₀_c3.comp contDiff_snd).add (contDiff_fst.mul (hv₀_c3.comp contDiff_snd))
  have hρ_c2 : ContDiff ℝ 2 (Function.uncurry ρ) := by
    have hr₀_c2 : ContDiff ℝ 2 r₀ := by
      rw [hr₀]; exact (contDiff_const.mul Real.contDiff_sin).of_le le_top
    exact contDiff_const.add (contDiff_fst.mul (hr₀_c2.comp contDiff_snd))
  have hu_per : ∀ t, Function.Periodic (u t) (2 * Real.pi) := fun t x ↦ by
    dsimp only [u, u₀]
    rw [Real.cos_periodic x, hv₀_per x]
  have hρ_per : ∀ t, Function.Periodic (ρ t) (2 * Real.pi) := fun t x ↦ by
    have hr₀_per : Function.Periodic r₀ (2 * Real.pi) := by
      rw [hr₀]; intro y; dsimp only; rw [Real.sin_periodic y]
    dsimp only [ρ, ρ₀]
    rw [hr₀_per x]
  have hu_zero : u 0 = u₀ := by ext x; simp [u]
  have hρ_zero : ρ 0 = ρ₀ := by ext x; simp [ρ]
  have htu_zero : ∀ x, timeDeriv u 0 x = v₀ x := fun x ↦ by
    have hd : HasDerivAt (fun s ↦ u₀ x + s * v₀ x) (v₀ x) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (v₀ x)).const_add (u₀ x)
      simpa using h1
    rw [timeDeriv_apply]
    exact hd.deriv
  have htρ_zero : ∀ x, timeDeriv ρ 0 x = r₀ x := fun x ↦ by
    have hd : HasDerivAt (fun s ↦ ρ₀ x + s * r₀ x) (r₀ x) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (r₀ x)).const_add (ρ₀ x)
      simpa using h1
    rw [timeDeriv_apply]
    exact hd.deriv
  have hhyp : IsHyperbolicR2CH A μ (2 * Real.pi) {0} u ρ := by
    refine ⟨hu_c3, hρ_c2, hu_per, hρ_per, ?_, ?_⟩
    · intro t ht x
      rcases Set.mem_singleton_iff.mp ht with rfl
      have hux0 : spatialDeriv u 0 = deriv u₀ := by
        ext y; rw [spatialDeriv_apply, hu_zero]
      have huxx0 : spatialDeriv₂ u 0 = deriv (deriv u₀) := by
        ext y; rw [spatialDeriv₂_apply, hux0]
      have hintegrand :
          (fun y ↦ u 0 y ^ 2 + (1 / 2) * spatialDeriv u 0 y ^ 2
            - A * u 0 y + μ * spatialDeriv₂ u 0 y + (1 / 2) * ρ 0 y ^ 2) = F₀ := by
        ext y
        rw [hu_zero, hρ_zero, hux0, huxx0]
      rw [hintegrand, htu_zero x, hu_zero, hux0]
      dsimp only [v₀]
      ring
    · intro t ht x
      rcases Set.mem_singleton_iff.mp ht with rfl
      have hux0 : spatialDeriv u 0 x = deriv u₀ x := by rw [spatialDeriv_apply, hu_zero]
      have hρx0 : spatialDeriv ρ 0 x = 0 := by
        rw [spatialDeriv_apply, hρ_zero]
        exact deriv_const x (2 : ℝ)
      rw [htρ_zero x, hu_zero, hρ_zero, hux0, hρx0, hr₀, hdu₀]
      ring
  have hr2ch : IsContinuousR2CH 1 A μ 0 (2 * Real.pi) {0} u ρ :=
    (isContinuousR2CH_one_zero_iff_hyperbolic Real.two_pi_pos).mpr hhyp
  have hne : u 0 0 ≠ u 0 Real.pi := by
    simp only [u, u₀, zero_mul, add_zero, Real.cos_zero, Real.cos_pi]
    norm_num
  have hpos : ∀ x, 0 < ρ 0 x := fun x ↦ by
    simp [ρ, ρ₀]
  have hcons : HasDerivAt (contThirdInvariant (2 * Real.pi) A μ u ρ) 0 0 :=
    hasDerivAt_contThirdInvariant_zero Real.two_pi_pos hhyp (Set.mem_singleton 0)
  exact ⟨u, ρ, hhyp, hr2ch, hne, hpos, hcons⟩

end

end Papers.arxiv_2304_05679

