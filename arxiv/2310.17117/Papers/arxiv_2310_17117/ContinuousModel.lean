module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghua Duan, Chun Liu, and Xingye Yue,
   "The Cumulative Distribution Function Based Method for Random Drift Model",
   arXiv:2310.17117 (CDF20231015.tex), https://arxiv.org/abs/2310.17117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.PDE.KimuraDrift.Basic
public import PaperLib.Analysis.PDE.KimuraDrift.WeakPillar
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Continuous Kimura Model, Conservation Laws, and Steady States (Section 1)

This module formalizes Section 1 of Duan, Liu, and Yue (`CDF20231015.tex`, `arXiv:2310.17117`),
connecting the continuous Kimura forward equation `\eqref{equ:forwardK}` and cumulative-distribution
model `\eqref{equCDF}` directly to `TauCeti.PDE` (`PaperLib.Analysis.PDE.KimuraDrift`):

1. **Classical conservation laws (`\eqref{equ:massConservation}`–`\eqref{equ:Conservation2}`,
   `\eqref{equ:theta}`)**:
   mass conservation (`integral_kimuraForwardOp_eq_zero`) and weighted $\theta$-moment
   conservation (`integral_kimuraForwardOp_mul_fixationProb_eq_zero`, recovering
   `integral_kimuraForwardOp_mul_id_eq_zero` for pure drift $M \equiv 0$), derived from
   `TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp`.
2. **Case 1 — Pure drift & selection well-posedness and erratum witness (`\label{def:weakSolution}`,
   `\label{thm}`)**:
   - `kimura_selection_wellPosed` and `kimura_pureDrift_wellPosed` (via
     `TauCeti.PDE.chalubSouza_kimura_prob` and `TauCeti.PDE.chalubSouza_kimura_pureDrift`):
     existence, uniqueness, decomposition
     $f(t) = r(t,\cdot)\,dx|_{(0,1)} + a(t)\delta_0 + b(t)\delta_1$,
     conservation laws, monotone boundary weights, and exponential convergence to
     $a^\infty = 1 - \int \theta\,df_0$ and $b^\infty = \int \theta\,df_0$;
   - `kimura_classicalSteadyState_wrongSign_counterexample` (under standard Lean axioms): for
     $M(x) = (1 - x) - 2x$, the $C^\infty$ density $f_\infty(x) = 2(1 - x)$ satisfies the steady
     forward equation $\mathcal{K}_M f_\infty = 0$ on $\mathbb{R}$ and zero-flux boundary
     conditions $\mathcal{J}_M f_\infty(0) = \mathcal{J}_M f_\infty(1) = 0$, hence defines a
     genuine stationary weak solution (`IsKimuraWeakSteadyState` and `IsKimuraWeakSolution`), yet
     strictly violates the reversed-drift-sign `Definition \ref{def:weakSolution}`
     (`IsKimuraWrongSignWeakSolution`) tested against $\varphi(t, x) = \eta(t)\chi(x)x^2$.
3. **Case 2 — One-way mutation (Muller's ratchet, `\eqref{equ:MO}`, `\eqref{equ:SteadyMO}`)**:
   - `kimura_oneWayMutation_weakSteadyState_iff` (under standard Lean axioms): for $\gamma > 0$, a
     Borel probability measure $\mu$ on $\mathbb{R}$ supported in $[0, 1]$ is a weak steady state
     for `kimuraMutationDrift γ 0` if and only if $\mu = \delta_1$, proved directly by testing
     $\varphi(x) = x$.
4. **Case 3 — Two-way mutation (`\eqref{equ:MT}`, `\eqref{MutationS}`)**:
   - `kimura_twoWayMutation_betaMeasure_isWeakSteadyState` (under standard Lean axioms): for any
     $\gamma, \mu > 0$, the canonical `ProbabilityTheory.betaMeasure γ μ` (normalized power-law
     density $C x^{\gamma - 1}(1 - x)^{\mu - 1}$ on $(0, 1)$) is a weak steady state of
     `kimuraMutationDrift γ μ`, proved via the exact differential identity
     $(a f_\infty \varphi')' = f_\infty \mathcal{K}_M^* \varphi$ on $[\varepsilon, 1 - \varepsilon]$
     as $\varepsilon \downarrow 0^+$.
   - `kimura_twoWayMutation_weakSteadyState_unique` and
     `kimura_twoWayMutation_weakSteadyState_iff` (under standard Lean axioms): uniqueness among all
     weak steady states on $[0, 1]$, proved via the polynomial moment recursion
     $(\gamma + \mu + k)\int x^{k+1}\,d\nu = (\gamma + k)\int x^k\,d\nu$ and compact-support
     moment determinacy (`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`).

## Main declarations

- `Papers.arxiv_2310_17117.integral_kimuraForwardOp_eq_zero`,
  `Papers.arxiv_2310_17117.integral_kimuraForwardOp_mul_fixationProb_eq_zero`,
  `Papers.arxiv_2310_17117.integral_kimuraForwardOp_mul_id_eq_zero`.
- `Papers.arxiv_2310_17117.kimura_selection_wellPosed`,
  `Papers.arxiv_2310_17117.kimura_pureDrift_wellPosed`,
  `Papers.arxiv_2310_17117.kimura_classicalSteadyState_wrongSign_counterexample`.
- `Papers.arxiv_2310_17117.kimura_oneWayMutation_weakSteadyState_iff`.
- `Papers.arxiv_2310_17117.kimura_twoWayMutation_betaMeasure_isWeakSteadyState`,
  `Papers.arxiv_2310_17117.kimura_twoWayMutation_moment_rec`,
  `Papers.arxiv_2310_17117.kimura_twoWayMutation_moment_eq_betaMeasure`,
  `Papers.arxiv_2310_17117.kimura_twoWayMutation_weakSteadyState_unique`,
  `Papers.arxiv_2310_17117.kimura_twoWayMutation_weakSteadyState_iff`.

## Source correspondence

- `CDF20231015.tex`:
  - Section 1 (Eq. (1.1)–(1.4), (1.10)):
    `integral_kimuraForwardOp_eq_zero`, `integral_kimuraForwardOp_mul_fixationProb_eq_zero`,
    `integral_kimuraForwardOp_mul_id_eq_zero`, `TauCeti.PDE.kimuraCdfOp_integral_eq`.
  - Case 1 (Eq. (1.5), Definition 1.1, Theorem 1.2): `kimura_selection_wellPosed`,
    `kimura_pureDrift_wellPosed`, `kimura_classicalSteadyState_wrongSign_counterexample`.
  - Case 2 (Eq. (1.6)–(1.7)): `kimura_oneWayMutation_weakSteadyState_iff`.
  - Case 3 (Eq. (1.8)–(1.9)): `kimura_twoWayMutation_betaMeasure_isWeakSteadyState`,
    `kimura_twoWayMutation_weakSteadyState_unique`, `kimura_twoWayMutation_weakSteadyState_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_17117

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Interval ENNReal

/-! ### 1. Classical Conservation Laws -/

section ClassicalConservation

/-- Classical mass conservation for smooth zero-flux solutions of `\eqref{equ:forwardK}`:
if $f \in C^2$ and $M \in C^1$ near $[0, 1]$ with vanishing boundary flux
$\mathcal{J}_M f(0) = \mathcal{J}_M f(1) = 0$, then
$\int_0^1 (\mathcal{K}_M f)(x)\,dx = 0$ (hence $\frac{d}{dt}\int_0^1 f(t,x)\,dx = 0$). -/
theorem integral_kimuraForwardOp_eq_zero {M f : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hf0 : TauCeti.PDE.kimuraFlux M f 0 = 0)
    (hf1 : TauCeti.PDE.kimuraFlux M f 1 = 0) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp M f x = 0 := by
  have hibp := TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp
    hM hf (φ := fun _ : ℝ ↦ (1 : ℝ)) (fun _ _ ↦ contDiffAt_const) hf0 hf1
  have h1 : (fun x ↦ TauCeti.PDE.kimuraForwardOp M f x * (1 : ℝ)) =
      TauCeti.PDE.kimuraForwardOp M f := funext fun x ↦ mul_one _
  have hback : ∀ x : ℝ, TauCeti.PDE.kimuraBackwardOp M (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [TauCeti.PDE.kimuraBackwardOp_apply]
  simpa [h1, hback] using hibp

/-- Weighted $\theta_{\eta,\beta}$-moment conservation for smooth zero-flux solutions with selection
drift `M = TauCeti.PDE.kimuraSelectionDrift η β`:
$\int_0^1 (\mathcal{K}_M f)(x)\,\theta_{\eta,\beta}(x)\,dx = 0$. -/
theorem integral_kimuraForwardOp_mul_fixationProb_eq_zero (η β : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hf0 : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) f 0 = 0)
    (hf1 : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift η β) f 1 = 0) :
    ∫ x in (0 : ℝ)..1,
      TauCeti.PDE.kimuraForwardOp (TauCeti.PDE.kimuraSelectionDrift η β) f x *
        TauCeti.PDE.kimuraFixationProb η β x = 0 := by
  have hibp := TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp
    (fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraSelectionDrift η β).contDiffAt)
    hf
    (fun _ _ ↦ ((TauCeti.PDE.contDiff_kimuraFixationProb η β).of_le
      (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)
    hf0 hf1
  simp only [TauCeti.PDE.kimuraBackwardOp_kimuraFixationProb, mul_zero,
    intervalIntegral.integral_zero, neg_zero] at hibp
  exact hibp

/-- Pure-drift expectation conservation for smooth zero-flux solutions ($M \equiv 0$,
$\theta(x) = x$): $\int_0^1 (\mathcal{K}_0 f)(x)\,x\,dx = 0$. -/
theorem integral_kimuraForwardOp_mul_id_eq_zero {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hf0 : TauCeti.PDE.kimuraFlux (fun _ ↦ 0) f 0 = 0)
    (hf1 : TauCeti.PDE.kimuraFlux (fun _ ↦ 0) f 1 = 0) :
    ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) f x * x = 0 := by
  have hM : TauCeti.PDE.kimuraSelectionDrift 0 0 = fun _ ↦ 0 :=
    funext TauCeti.PDE.kimuraSelectionDrift_zero
  have hf0' : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift 0 0) f 0 = 0 := by
    rw [hM]; exact hf0
  have hf1' : TauCeti.PDE.kimuraFlux (TauCeti.PDE.kimuraSelectionDrift 0 0) f 1 = 0 := by
    rw [hM]; exact hf1
  simpa [hM, TauCeti.PDE.kimuraFixationProb_pureDrift] using
    integral_kimuraForwardOp_mul_fixationProb_eq_zero 0 0 hf hf0' hf1'

end ClassicalConservation

/-! ### 2. Case 1: Selection-Drift Well-Posedness and Sign Counterexample -/

section CaseOne

/-- Theorem 1.2 (`\label{thm}`) for Case 1 (natural selection $M(x) = x(1 - x)(\eta x + \beta)$):
for any initial probability measure $f_0$ supported in $[0, 1]$, there exists an essentially unique
global measure-valued weak solution $f$ conserving mass and the $\theta_{\eta,\beta}$-moment,
decomposing into a smooth classical interior part $r(t, x)$ and monotone boundary point masses
$a(t)\,\delta_0 + b(t)\,\delta_1$ converging exponentially to $a^\infty = 1 - \int \theta\,df_0$
and $b^\infty = \int \theta\,df_0$. -/
theorem kimura_selection_wellPosed (η β : ℝ) (f₀ : Measure ℝ) [IsProbabilityMeasure f₀]
    (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      TauCeti.PDE.IsKimuraWeakSolution (TauCeti.PDE.kimuraSelectionDrift η β) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = 1) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂(f t) =
          ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity
            (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t +
          TauCeti.PDE.kimuraForwardOp (TauCeti.PDE.kimuraSelectionDrift η β) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (1 - ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - (1 - ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀)| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, TauCeti.PDE.kimuraFixationProb η β x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ,
        TauCeti.PDE.IsKimuraWeakSolution (TauCeti.PDE.kimuraSelectionDrift η β) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) :=
  TauCeti.PDE.chalubSouza_kimura_prob η β f₀ hf₀_supp

/-- Theorem 1.2 (`\label{thm}`) for Case 1 (pure drift $M(x) = 0$): specialization to zero
selection ($\eta = \beta = 0$) where total probability and expectation $\int x\,df_t(x)$ are
conserved and the boundary weights converge exponentially to $1 - \int x\,df_0$ and
$\int x\,df_0$. -/
theorem kimura_pureDrift_wellPosed (f₀ : Measure ℝ) [IsProbabilityMeasure f₀]
    (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      TauCeti.PDE.IsKimuraWeakSolution (fun _ ↦ 0) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ x, x ∂(f t) = ∫ x, x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity
            (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t + TauCeti.PDE.kimuraForwardOp (fun _ ↦ 0) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (1 - ∫ x, x ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - (1 - ∫ x, x ∂f₀)| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ,
        TauCeti.PDE.IsKimuraWeakSolution (fun _ ↦ 0) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) :=
  TauCeti.PDE.chalubSouza_kimura_pureDrift f₀ hf₀_supp

/-- Classical smooth steady-state counterexample (under standard Lean axioms) showing the
sign error in Definition `\ref{def:weakSolution}` (`\frac{M(x)}{x(x-1)}`, which gives
`TauCeti.PDE.IsKimuraWrongSignWeakSolution`):
for mutation drift `M = TauCeti.PDE.kimuraMutationDrift 1 2` ($M(x) = (1 - x) - 2x$), the smooth
probability density $f_\infty(x) = 2(1 - x)$ on $[0, 1]$ satisfies:
1. nonnegative on $[0, 1]$ and $\int_0^1 f_\infty(x)\,dx = 1$,
2. identically vanishing flux $\mathcal{J}_M f_\infty(x) = 0$ and forward operator
   $\mathcal{K}_M f_\infty(x) = 0$ everywhere on $\mathbb{R}$,
3. the probability measure $d\mu = f_\infty\,dx|_{(0,1)}$ is a genuine weak steady state and induces
   a stationary true weak solution `IsKimuraWeakSolution M μ (fun _ ↦ μ)`, yet
4. `¬ IsKimuraWrongSignWeakSolution M μ (fun _ ↦ μ)`. -/
theorem kimura_classicalSteadyState_wrongSign_counterexample :
    let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift 1 2
    let fInf : ℝ → ℝ := fun x ↦ 2 * (1 - x)
    let μ : Measure ℝ :=
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (fInf x))
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ fInf x) ∧
      (∫ x in (0 : ℝ)..1, fInf x = 1) ∧
      (∀ x : ℝ, TauCeti.PDE.kimuraFlux M fInf x = 0) ∧
      (∀ x : ℝ, TauCeti.PDE.kimuraForwardOp M fInf x = 0) ∧
      IsProbabilityMeasure μ ∧
      μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      TauCeti.PDE.IsKimuraWeakSteadyState M μ ∧
      TauCeti.PDE.IsKimuraWeakSolution M μ (fun _ ↦ μ) ∧
      ¬ TauCeti.PDE.IsKimuraWrongSignWeakSolution M μ (fun _ ↦ μ) := by
  let M : ℝ → ℝ := TauCeti.PDE.kimuraMutationDrift 1 2
  let fInf : ℝ → ℝ := fun x ↦ 2 * (1 - x)
  let μ : Measure ℝ :=
    (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (fInf x))
  have hfInf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ fInf x := fun x hx ↦ by
    dsimp only [fInf]; linarith [hx.2]
  have hfInf_cont : Continuous fInf := continuous_const.mul (continuous_const.sub continuous_id)
  have hfInf_int : ∫ x in (0 : ℝ)..1, fInf x = 1 := by
    have hd : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2) (fInf x) x :=
      fun x _ ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        exact ((h.pow 2).neg).congr_deriv (by simp [fInf])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hfInf_cont.intervalIntegrable 0 1)]
    norm_num
  have hflux : ∀ x : ℝ, TauCeti.PDE.kimuraFlux M fInf x = 0 := fun x ↦ by
    have hprod : (fun z : ℝ ↦ TauCeti.PDE.kimuraDiffCoeff z * fInf z) =
        fun z : ℝ ↦ 2 * z * (1 - z) ^ 2 := funext fun z ↦ by
      simp only [TauCeti.PDE.kimuraDiffCoeff_apply, fInf]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * z * (1 - z) ^ 2)
        (2 * (1 - x) ^ 2 - 4 * x * (1 - x)) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
        ((hasDerivAt_id x).const_sub 1).pow 2
      exact (h1.mul h2).congr_deriv (by ring)
    rw [TauCeti.PDE.kimuraFlux_apply, hprod, hd.deriv]
    simp only [M, TauCeti.PDE.kimuraMutationDrift_apply, fInf]
    ring
  have hfwd : ∀ x : ℝ, TauCeti.PDE.kimuraForwardOp M fInf x = 0 := fun x ↦ by
    have h1 : ContDiff ℝ ∞
        (fun z : ℝ ↦ deriv (fun w ↦ TauCeti.PDE.kimuraDiffCoeff w * fInf w) z) := by
      have hcd : ContDiff ℝ ∞ (fun w : ℝ ↦ TauCeti.PDE.kimuraDiffCoeff w * fInf w) :=
        TauCeti.PDE.contDiff_kimuraDiffCoeff.mul
          (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact hcd.deriv' (n := ∞)
    have h2 : ContDiff ℝ ∞ (fun z : ℝ ↦ M z * fInf z) :=
      (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2).mul
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
    rw [TauCeti.PDE.kimuraForwardOp_eq_deriv_kimuraFlux
      ((h1.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x)
      ((h2.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x)]
    have hfl : TauCeti.PDE.kimuraFlux M fInf = fun _ ↦ 0 := funext hflux
    rw [hfl]
    simp
  have hf_meas : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (fInf x)) (volume.restrict (Ioo 0 1)) :=
    (ENNReal.continuous_ofReal.comp hfInf_cont).aemeasurable
  have hmass : μ Set.univ = 1 := by
    rw [show μ = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (fInf x)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        hfInf_int, ENNReal.ofReal_one]
    · exact hfInf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        hfInf_nn x (Ioo_subset_Icc_self hx)
  have hprob : IsProbabilityMeasure μ := ⟨hmass⟩
  have hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    change ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (fInf x))) (Icc 0 1)ᶜ = 0
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.inter_comm, ← Set.sdiff_eq,
      Set.sdiff_eq_empty.mpr Ioo_subset_Icc_self, measure_empty]
  have hμ_int : ∀ {g : ℝ → ℝ}, Continuous g →
      ∫ x, g x ∂μ = ∫ x in (0 : ℝ)..1, (fInf x * g x) := fun {g} hg ↦ by
    change ∫ x, g x ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (fInf x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : EqOn (fun x ↦ (ENNReal.ofReal (fInf x)).toReal • g x)
        (fun x ↦ fInf x * g x) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hfInf_nn x (Ioo_subset_Icc_self hx)), smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hsteady : TauCeti.PDE.IsKimuraWeakSteadyState M μ := by
    refine ⟨hprob, hsupp, fun φ hφ ↦ ?_⟩
    have hback_cont : Continuous (TauCeti.PDE.kimuraBackwardOp M φ) := by
      rw [show TauCeti.PDE.kimuraBackwardOp M φ = fun x ↦
          TauCeti.PDE.kimuraDiffCoeff x * deriv (deriv φ) x + M x * deriv φ x from
        funext (TauCeti.PDE.kimuraBackwardOp_apply M φ)]
      have hcd1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv' (n := 1)
      have hdd : Continuous (deriv (deriv φ)) := hcd1.continuous_deriv le_rfl
      have hd : Continuous (deriv φ) := hφ.continuous_deriv one_le_two
      exact ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.mul hdd).add
        (((TauCeti.PDE.contDiff_kimuraMutationDrift 1 2 (n := 0)).continuous).mul hd)
    rw [hμ_int hback_cont]
    have hfInf_cd : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 fInf x := fun _ _ ↦
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt
    have hibp := TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp
      (fun _ _ ↦ (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2).contDiffAt)
      hfInf_cd (fun _ _ ↦ hφ.contDiffAt) (hflux 0) (hflux 1)
    have h0 : ∫ x in (0 : ℝ)..1, TauCeti.PDE.kimuraForwardOp M fInf x * φ x = 0 := by
      simp_rw [hfwd, zero_mul, intervalIntegral.integral_zero]
    rw [show M = TauCeti.PDE.kimuraMutationDrift 1 2 from rfl] at h0
    dsimp only [fInf] at h0 hibp ⊢
    rw [h0] at hibp
    exact neg_eq_zero.mp hibp.symm
  have hweak : TauCeti.PDE.IsKimuraWeakSolution M μ (fun _ ↦ μ) := hsteady.isKimuraWeakSolution
  have hnot_wrong : ¬ TauCeti.PDE.IsKimuraWrongSignWeakSolution M μ (fun _ ↦ μ) := by
    intro hws
    let bTime : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let bSpace : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : ℝ × ℝ → ℝ := fun p ↦ bTime p.1 * (bSpace p.2 * p.2 ^ 2)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (bTime.contDiff.comp contDiff_fst).mul
        ((bSpace.contDiff.comp contDiff_snd).mul (contDiff_snd.pow 2))
    have hφ_supp : HasCompactSupport φ := by
      have hψ_supp : HasCompactSupport (fun x : ℝ ↦ bSpace x * x ^ 2) :=
        bSpace.hasCompactSupport.mul_right
      refine HasCompactSupport.of_support_subset_isCompact
        (bTime.hasCompactSupport.isCompact.prod hψ_supp.isCompact) fun p hp ↦ ?_
      rw [Function.mem_support] at hp
      exact ⟨subset_tsupport (bTime : ℝ → ℝ) fun h0 ↦ hp (by simp [φ, h0]),
        subset_tsupport (fun x : ℝ ↦ bSpace x * x ^ 2) fun h0 ↦ hp (by simp [φ, h0])⟩
    have hbSpace_one : ∀ x ∈ Icc (0 : ℝ) 1, (bSpace : ℝ → ℝ) =ᶠ[𝓝 x] 1 := fun x hx ↦ by
      refine bSpace.eventuallyEq_one_of_mem_ball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(1 : ℝ) < x - 1 / 2 ∧ x - 1 / 2 < 1
      constructor <;> linarith [hx.1, hx.2]
    have hweak_id := hweak.weak_eq hφ_cd hφ_supp
    have hwrong_id := hws.weak_eq hφ_cd hφ_supp
    have hae_μ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hsupp
    have hwrong_int_eq_zero :
        ∫ t in Ici (0 : ℝ), ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
          0 := by
      have hweak_zero :
          ∫ t in Ici (0 : ℝ), ∫ x, TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 := by
        have hpt : ∀ t : ℝ, ∫ x, TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 :=
          fun t ↦ hsteady.integral_kimuraBackwardOp
            ((hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
              (contDiff_const.prodMk contDiff_id))
        simp_rw [hpt, integral_zero]
      linarith
    have h2M : ∀ t : ℝ,
        ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
          -4 * bTime t * ∫ x in (0 : ℝ)..1, (fInf x * (x * M x)) := fun t ↦ by
      have hback0 : ∫ x, TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 :=
        hsteady.integral_kimuraBackwardOp
          ((hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
            (contDiff_const.prodMk contDiff_id))
      have hdiff_pt : ∀ᵐ x ∂μ,
          TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x =
            TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y)) x -
              4 * bTime t * (x * M x) := by
        filter_upwards [hae_μ] with x hx
        have hloc : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] fun y ↦ bTime t * y ^ 2 := by
          filter_upwards [hbSpace_one x hx] with y hy
          have hy1 : bSpace y = 1 := hy
          simp [φ, hy1]
        have hd1 : deriv (fun y ↦ φ (t, y)) x = 2 * bTime t * x := by
          rw [hloc.deriv_eq]
          have hd_sq : HasDerivAt (fun y : ℝ ↦ bTime t * y ^ 2) (2 * bTime t * x) x :=
            ((hasDerivAt_pow 2 x).const_mul (bTime t)).congr_deriv (by ring)
          exact hd_sq.deriv
        rw [TauCeti.PDE.kimuraWrongSignBackwardOp_apply, TauCeti.PDE.kimuraBackwardOp_apply, hd1]
        ring
      have hback_int : Integrable (TauCeti.PDE.kimuraBackwardOp M (fun y ↦ φ (t, y))) μ := by
        have hψ : ContDiff ℝ 2 (fun y ↦ φ (t, y)) :=
          (hφ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp (contDiff_const.prodMk contDiff_id)
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · have hdd : Continuous (deriv (deriv (fun y ↦ φ (t, y)))) :=
            (hψ.deriv' (n := 1)).continuous_deriv le_rfl
          have hd : Continuous (deriv (fun y ↦ φ (t, y))) := hψ.continuous_deriv one_le_two
          rw [TauCeti.PDE.kimuraBackwardOp_def]
          exact ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.mul hdd).add
            ((TauCeti.PDE.contDiff_kimuraMutationDrift 1 2 (n := 0)).continuous.mul hd)
        · refine HasCompactSupport.of_support_subset_isCompact bSpace.hasCompactSupport.isCompact
            fun x hx ↦ ?_
          by_contra hx'
          have hvan : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport (bSpace : ℝ → ℝ)).isOpen_compl.mem_nhds hx']
              with y hy
            simp [φ, image_eq_zero_of_notMem_tsupport hy]
          have hd1 : deriv (fun y ↦ φ (t, y)) x = 0 := by rw [hvan.deriv_eq]; simp
          have hd2 : deriv (deriv (fun y ↦ φ (t, y))) x = 0 := by
            have hvan' : deriv (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 :=
              hvan.eventuallyEq_nhds.mono fun _ hy ↦ by rw [hy.deriv_eq]; simp
            rw [hvan'.deriv_eq]; simp
          exact hx (by simp [TauCeti.PDE.kimuraBackwardOp_apply, hd1, hd2])
      have hM_cont : Continuous (fun x : ℝ ↦ x * M x) :=
        continuous_id.mul (TauCeti.PDE.contDiff_kimuraMutationDrift 1 2 (n := 0)).continuous
      have hM_int : Integrable (fun x ↦ 4 * bTime t * (x * M x)) μ := by
        obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont.continuousOn
        refine Integrable.of_bound
          (continuous_const.mul hM_cont).aestronglyMeasurable
          (|4 * bTime t| * max CM 0) (hae_μ.mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hCM x hx).trans (le_max_left _ _)) (abs_nonneg _)
      rw [integral_congr_ae hdiff_pt, integral_sub hback_int hM_int, hback0, zero_sub,
        integral_const_mul, hμ_int hM_cont]
      ring
    have hM_val : ∫ x in (0 : ℝ)..1, (fInf x * (x * M x)) = -1 / 6 := by
      have hfn : (fun x : ℝ ↦ fInf x * (x * M x)) = fun x : ℝ ↦ 2 * x - 8 * x ^ 2 + 6 * x ^ 3 :=
        funext fun x ↦ by
          simp only [fInf, M, TauCeti.PDE.kimuraMutationDrift_apply]; ring
      have h_int12 : IntervalIntegrable (fun x : ℝ ↦ 2 * x - 8 * x ^ 2) volume 0 1 :=
        ((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1
      have h_int3 : IntervalIntegrable (fun x : ℝ ↦ 6 * x ^ 3) volume 0 1 :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
      have h_int1 : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume 0 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 1
      have h_int2 : IntervalIntegrable (fun x : ℝ ↦ 8 * x ^ 2) volume 0 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add h_int12 h_int3,
        intervalIntegral.integral_sub h_int1 h_int2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
      norm_num
    have hIci_pos : 0 < ∫ t in Ici (0 : ℝ), (bTime t : ℝ) := by
      have h_int : IntegrableOn (bTime : ℝ → ℝ) (Ici (0 : ℝ)) :=
        (bTime.continuous.integrable_of_hasCompactSupport bTime.hasCompactSupport).integrableOn
      have hle : ∫ t in Icc (0 : ℝ) 1, (bTime t : ℝ) ≤ ∫ t in Ici (0 : ℝ), (bTime t : ℝ) :=
        setIntegral_mono_set h_int (ae_of_all _ fun _ ↦ bTime.nonneg)
          (ae_of_all _ fun _ ht ↦ ht.1)
      have h1 : ∫ t in Icc (0 : ℝ) 1, (bTime t : ℝ) = 1 := by
        have hcon : ∀ t ∈ Icc (0 : ℝ) 1, (bTime t : ℝ) = 1 := fun t ht ↦
          bTime.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2)
        rw [setIntegral_congr_fun measurableSet_Icc hcon, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one]
      linarith
    have hcalc : ∫ t in Ici (0 : ℝ),
        ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
        (2 / 3 : ℝ) * ∫ t in Ici (0 : ℝ), (bTime t : ℝ) := by
      have hpt : ∀ t : ℝ,
          ∫ x, TauCeti.PDE.kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂μ =
            (2 / 3 : ℝ) * bTime t := fun t ↦ by
        rw [h2M t, hM_val]; ring
      simp_rw [hpt, integral_const_mul]
    rw [hwrong_int_eq_zero] at hcalc
    linarith
  exact ⟨hfInf_nn, hfInf_int, hflux, hfwd, hprob, hsupp, hsteady, hweak, hnot_wrong⟩

end CaseOne

/-! ### 3. Case 2: One-Way Mutation (Muller's Ratchet) -/

section CaseTwo

/-- Case 2 unique steady state (`\eqref{equ:SteadyMO}`): for $\gamma > 0$, a Borel probability
measure $\mu$ supported on $[0, 1]$ is a weak steady state for one-way mutation
$M(x) = \gamma(1 - x)$ (`TauCeti.PDE.kimuraMutationDrift γ 0`) if and only if $\mu = \delta_1$. -/
theorem kimura_oneWayMutation_weakSteadyState_iff {γ : ℝ} (hγ : 0 < γ) {μ : Measure ℝ} :
    TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ 0) μ ↔
      μ = Measure.dirac 1 := by
  constructor
  · intro hμ
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have hsupp := hμ.compl_Icc
    have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hsupp
    have hx_id : ∫ x, TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ 0) id x ∂μ =
        0 := hμ.integral_kimuraBackwardOp contDiff_id
    have hfn : (fun x : ℝ ↦
        TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ 0) id x) =
        fun x : ℝ ↦ γ * (1 - x) := funext fun x ↦ by
      rw [TauCeti.PDE.kimuraBackwardOp_apply, TauCeti.PDE.kimuraMutationDrift_apply]
      have hd1 : deriv (id : ℝ → ℝ) x = 1 := deriv_id x
      have hd2 : deriv (deriv (id : ℝ → ℝ)) x = 0 := by
        have hid : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext deriv_id
        rw [hid]; simp
      rw [hd1, hd2]
      ring
    rw [hfn, integral_const_mul] at hx_id
    have hint_one_sub : ∫ x, (1 - x) ∂μ = 0 := (mul_eq_zero.mp hx_id).resolve_left hγ.ne'
    have hi_sub : Integrable (fun x : ℝ ↦ 1 - x) μ := by
      refine Integrable.of_bound (continuous_const.sub continuous_id).aestronglyMeasurable 1
        (hae.mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      linarith [hx.1]
    have hae_zero : (fun x : ℝ ↦ 1 - x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hae.mono fun x hx ↦ sub_nonneg.mpr hx.2) hi_sub).mp
        hint_one_sub
    have hae_one : ∀ᵐ x ∂μ, x = 1 := hae_zero.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx
      linarith
    have hμ_sing : μ ({1} : Set ℝ)ᶜ = 0 :=
      ae_iff.mp (hae_one.mono fun x hx ↦ by simpa using hx)
    have hmass : μ {1} = 1 := by
      have h := measure_univ (μ := μ)
      rw [← measure_add_measure_compl (measurableSet_singleton (1 : ℝ)), hμ_sing, add_zero] at h
      exact h
    ext s hs
    by_cases h1 : (1 : ℝ) ∈ s
    · have hsub : ({1} : Set ℝ) ⊆ s := singleton_subset_iff.mpr h1
      have hs_ge : 1 ≤ μ s := hmass ▸ measure_mono hsub
      have hs_le : μ s ≤ 1 := (measure_mono (subset_univ s)).trans_eq measure_univ
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h1, Pi.one_apply, le_antisymm hs_le hs_ge]
    · have hsub : s ⊆ ({1} : Set ℝ)ᶜ := subset_compl_singleton_iff.mpr h1
      have hs0 : μ s = 0 := measure_mono_null hsub hμ_sing
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1, hs0]
  · rintro rfl
    have hsupp : Measure.dirac (1 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
    refine ⟨inferInstance, hsupp, fun φ _ ↦ ?_⟩
    rw [integral_dirac]
    simp [TauCeti.PDE.kimuraBackwardOp_apply, TauCeti.PDE.kimuraMutationDrift_apply]

end CaseTwo

/-! ### 4. Case 3: Two-Way Mutation Beta Steady State and Uniqueness -/

section CaseThree

private lemma deriv_beta_cutoff_product {γ μ : ℝ} (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun s : ℝ ↦ s ^ γ * (1 - s) ^ μ * deriv φ s)
      (x ^ (γ - 1) * (1 - x) ^ (μ - 1) *
        TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ x) x := by
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ μ) (-μ * (1 - x) ^ (μ - 1)) x := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := (hasDerivAt_id x).const_sub 1
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx1_pos.ne')).comp x hsub).congr_deriv (by ring)
  have h12 : HasDerivAt (fun s : ℝ ↦ s ^ γ * (1 - s) ^ μ)
      (x ^ (γ - 1) * (1 - x) ^ (μ - 1) * (γ * (1 - x) - μ * x)) x := by
    refine (h1.mul h2).congr_deriv ?_
    have hxpow : x ^ γ = x * x ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
      rw [Real.rpow_add hx0, Real.rpow_one]
    have h1xpow : (1 - x) ^ μ = (1 - x) * (1 - x) ^ (μ - 1) := by
      conv_lhs => rw [show μ = 1 + (μ - 1) by ring]
      rw [Real.rpow_add hx1_pos, Real.rpow_one]
    rw [hxpow, h1xpow]
    ring
  have h3 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    ((hφ.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
  refine (h12.mul h3).congr_deriv ?_
  have hxpow : x ^ γ = x * x ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hx0, Real.rpow_one]
  have h1xpow : (1 - x) ^ μ = (1 - x) * (1 - x) ^ (μ - 1) := by
    conv_lhs => rw [show μ = 1 + (μ - 1) by ring]
    rw [Real.rpow_add hx1_pos, Real.rpow_one]
  rw [TauCeti.PDE.kimuraBackwardOp_apply, TauCeti.PDE.kimuraDiffCoeff_apply,
    TauCeti.PDE.kimuraMutationDrift_apply, hxpow, h1xpow]
  ring

/-- Case 3 steady-state existence (`\eqref{MutationS}`): for any $\gamma, \mu > 0$, the canonical
Beta distribution `ProbabilityTheory.betaMeasure γ μ` (whose density on $(0, 1)$ is
$B(\gamma, \mu)^{-1} x^{\gamma - 1} (1 - x)^{\mu - 1}$) is a weak steady state of the Kimura
equation with two-way mutation drift `TauCeti.PDE.kimuraMutationDrift γ μ`. -/
theorem kimura_twoWayMutation_betaMeasure_isWeakSteadyState {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ)
      (ProbabilityTheory.betaMeasure γ μ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure γ μ) :=
    ProbabilityTheory.isProbabilityMeasureBeta hγ hμ
  have hsupp : ProbabilityTheory.betaMeasure γ μ (Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure γ μ)
  refine ⟨inferInstance, hsupp, fun φ hφ ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦
    x ^ (γ - 1) * (1 - x) ^ (μ - 1) *
      TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ x
  let G : ℝ → ℝ := fun x ↦ x ^ γ * (1 - x) ^ μ * deriv φ x
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hγ hμ, smul_eq_mul]
  have hswap : (∫ x in Ioo (0 : ℝ) 1,
      (x ^ (γ - 1) * (1 - x) ^ (μ - 1)) •
        TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ x) =
      ∫ x in Ioo (0 : ℝ) 1, g x :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ rfl
  rw [hswap]
  have hg_int_Icc : IntervalIntegrable g volume 0 1 := by
    have hker : IntervalIntegrable (fun x : ℝ ↦ x ^ (γ - 1) * (1 - x) ^ (μ - 1)) volume 0 1 := by
      have hc := Complex.betaIntegral_convergent (u := γ) (v := μ) (by simpa) (by simpa)
      rw [intervalIntegrable_iff] at hc ⊢
      have hre : IntegrableOn (fun x : ℝ ↦
          ((x : ℂ) ^ ((γ : ℂ) - 1) * (1 - (x : ℂ)) ^ ((μ : ℂ) - 1)).re)
          (uIoc 0 1) volume := hc.re
      refine hre.congr_fun (fun x hx ↦ ?_) measurableSet_uIoc
      rw [uIoc_of_le zero_le_one] at hx
      dsimp only
      rw [show ((γ : ℂ) - 1) = (((γ - 1 : ℝ) : ℂ)) by push_cast; ring,
        show ((1 - (x : ℂ)) ^ ((μ : ℂ) - 1)) = (((1 - x : ℝ) : ℂ) ^ (((μ - 1 : ℝ) : ℂ))) by
          push_cast; ring,
        ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hback_cont :
        Continuous (TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ) φ) := by
      have hd1 : Continuous (deriv φ) := hφ.continuous_deriv one_le_two
      have hd2 : Continuous (deriv (deriv φ)) := (hφ.deriv' (n := 1)).continuous_deriv le_rfl
      rw [TauCeti.PDE.kimuraBackwardOp_def]
      exact ((TauCeti.PDE.contDiff_kimuraDiffCoeff (n := 0)).continuous.mul hd2).add
        ((TauCeti.PDE.contDiff_kimuraMutationDrift γ μ (n := 0)).continuous.mul hd1)
    exact hker.mul_continuousOn hback_cont.continuousOn
  have htend : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 - ε), g x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, g x)) := by
    have hg_on : IntegrableOn g [[(0 : ℝ), 1]] volume := by
      rw [uIcc_of_le zero_le_one]
      have h1 : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
        simpa [uIoc_of_le zero_le_one] using hg_int_Icc.1
      exact h1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hprim := intervalIntegral.continuousOn_primitive_interval hg_on
    rw [uIcc_of_le zero_le_one] at hprim
    have ht1 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..(1 - ε), g x) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
      have hc := (hprim.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto
      have h_sub : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝[(Icc (0 : ℝ) 1)] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hlim : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
          simpa using hlim
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      exact hc.comp h_sub
    have ht0 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε, g x) (𝓝[>] 0) (𝓝 0) := by
      have hc := (hprim.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto
      rw [intervalIntegral.integral_same] at hc
      refine hc.comp (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x in ε..(1 - ε), g x = (∫ x in (0 : ℝ)..(1 - ε), g x) - ∫ x in (0 : ℝ)..ε, g x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h2 : IntervalIntegrable g volume 0 ε :=
        hg_int_Icc.mono_set (by
          rw [uIcc_of_le hε.1.le, uIcc_of_le zero_le_one]
          exact fun x hx ↦ ⟨hx.1, hx.2.trans hε.2.le⟩)
      have h3 : IntervalIntegrable g volume ε (1 - ε) :=
        hg_int_Icc.mono_set (by
          rw [uIcc_of_le zero_le_one]
          intro x hx
          rcases le_or_gt ε (1 - ε) with hle | hgt
          · rw [uIcc_of_le hle] at hx
            exact ⟨by linarith [hε.1, hx.1], by linarith [hε.1, hx.2]⟩
          · rw [uIcc_of_ge hgt.le] at hx
            exact ⟨by linarith [hε.2, hx.1], by linarith [hε.2, hx.2]⟩)
      have hsum := intervalIntegral.integral_add_adjacent_intervals h2 h3
      linarith
    have hsub := ht1.sub ht0
    rw [sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hsub
    exact hsub.congr' (hcongr.mono fun _ h ↦ h.symm)
  have hG_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∫ x in ε..(1 - ε), g x = G (1 - ε) - G ε := by
    intro ε hε
    have hε_lt : ε < 1 - ε := by linarith [hε.2]
    have hsub : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨by linarith [hε.1, hx.1], by linarith [hε.1, hx.2]⟩
    have hG_deriv : ∀ x ∈ [[ε, 1 - ε]], HasDerivAt G (g x) x := fun x hx ↦ by
      rw [uIcc_of_le hε_lt.le] at hx
      exact deriv_beta_cutoff_product φ hφ (hsub hx).1 (hsub hx).2
    have hg_eps : IntervalIntegrable g volume ε (1 - ε) :=
      hg_int_Icc.mono_set (by
        rw [uIcc_of_le hε_lt.le, uIcc_of_le zero_le_one]
        exact fun x hx ↦ ⟨(hsub hx).1.le, (hsub hx).2.le⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_eps
  have hG_lim_left : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝 0) (𝓝 ((0 : ℝ) ^ γ)) :=
        (Real.continuous_rpow_const hγ.le).continuousAt.tendsto
      simpa [Real.zero_rpow hγ.ne'] using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ μ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun x : ℝ ↦ (1 - x) ^ μ) (𝓝 0) (𝓝 ((1 - 0) ^ μ)) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hμ.le)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 (deriv φ 0)) :=
      (hφ.continuous_deriv one_le_two).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using ((h1.mul h2).mul h3)
  have hG_lim_right : Tendsto (fun ε : ℝ ↦ G (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ γ) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ γ) (𝓝 0) (𝓝 ((1 - 0) ^ γ)) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hγ.le)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ (1 - (1 - ε)) ^ μ) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun ε : ℝ ↦ (1 - (1 - ε)) ^ μ) = fun ε : ℝ ↦ ε ^ μ := funext fun ε ↦ by ring_nf
      rw [heq]
      have : Tendsto (fun ε : ℝ ↦ ε ^ μ) (𝓝 0) (𝓝 ((0 : ℝ) ^ μ)) :=
        (Real.continuous_rpow_const hμ.le).continuousAt.tendsto
      simpa [Real.zero_rpow hμ.ne'] using this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε : ℝ ↦ deriv φ (1 - ε)) (𝓝[>] 0) (𝓝 (deriv φ 1)) := by
      have : Tendsto (fun ε : ℝ ↦ deriv φ (1 - ε)) (𝓝 0) (𝓝 (deriv φ (1 - 0))) :=
        ((hφ.continuous_deriv one_le_two).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa [G] using ((h1.mul h2).mul h3)
  have hG_sub_lim : Tendsto (fun ε : ℝ ↦ G (1 - ε) - G ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hG_lim_right.sub hG_lim_left
  have htend_G : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 - ε), g x) (𝓝[>] 0) (𝓝 0) :=
    hG_sub_lim.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact (hG_eps ε hε).symm)
  rw [tendsto_nhds_unique htend htend_G, mul_zero]

/-- Monomial moment recursion satisfied by every weak steady state $\nu$ of the two-way mutation
Kimura equation with drift `TauCeti.PDE.kimuraMutationDrift γ μ`: for every $k \in \mathbb{N}$,
$$(\gamma + \mu + k) \int x^{k+1}\,d\nu(x) = (\gamma + k) \int x^k\,d\nu(x).$$ -/
theorem kimura_twoWayMutation_moment_rec {γ μ : ℝ} {ν : Measure ℝ}
    (hν : TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν)
    (k : ℕ) :
    (γ + μ + k) * ∫ x, x ^ (k + 1) ∂ν = (γ + k) * ∫ x, x ^ k ∂ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hae : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hν.compl_Icc
  have hint_pow : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) ν := fun m ↦
    Integrable.of_bound (continuous_pow m).aestronglyMeasurable 1 (hae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
      exact pow_le_one₀ hx.1 hx.2)
  have hback0 : ∫ x, TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ)
      (fun y : ℝ ↦ y ^ (k + 1)) x ∂ν = 0 :=
    hν.integral_kimuraBackwardOp (contDiff_id.pow (k + 1) : ContDiff ℝ 2 _)
  have hd1 : deriv (fun x : ℝ ↦ x ^ (k + 1)) = fun x : ℝ ↦ ((k + 1 : ℝ) * x ^ k) :=
    funext fun x ↦ by simp
  have hd2 : deriv (fun x : ℝ ↦ ((k + 1 : ℝ) * x ^ k)) =
      fun x : ℝ ↦ ((k + 1 : ℝ) * (k : ℝ) * x ^ (k - 1)) := funext fun x ↦ by
    rcases k with _ | k'
    · simp
    · simp; ring
  have hpt : (fun x : ℝ ↦
      TauCeti.PDE.kimuraBackwardOp (TauCeti.PDE.kimuraMutationDrift γ μ)
        (fun y : ℝ ↦ y ^ (k + 1)) x) =
      fun x : ℝ ↦ ((k + 1 : ℝ) * (γ + k)) * x ^ k -
        ((k + 1 : ℝ) * (γ + μ + k)) * x ^ (k + 1) := funext fun x ↦ by
    rw [TauCeti.PDE.kimuraBackwardOp_apply, hd1, hd2, TauCeti.PDE.kimuraDiffCoeff_apply,
      TauCeti.PDE.kimuraMutationDrift_apply]
    rcases k with _ | k'
    · simp; ring
    · simp only [Nat.add_one_sub_one, Nat.cast_succ]
      ring
  rw [hpt, integral_sub ((hint_pow k).const_mul _) ((hint_pow (k + 1)).const_mul _),
    integral_const_mul, integral_const_mul, sub_eq_zero] at hback0
  have hstep : (k + 1 : ℝ) * ((γ + μ + k) * ∫ x, x ^ (k + 1) ∂ν) =
      (k + 1 : ℝ) * ((γ + k) * ∫ x, x ^ k ∂ν) := by linarith
  exact mul_left_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0) hstep

/-- All polynomial moments of any two-way mutation weak steady state agree with those of
`ProbabilityTheory.betaMeasure γ μ` whenever $\gamma > 0$ and $\mu > 0$. -/
theorem kimura_twoWayMutation_moment_eq_betaMeasure {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {ν : Measure ℝ}
    (hν : TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν)
    (k : ℕ) :
    ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂(ProbabilityTheory.betaMeasure γ μ) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hbeta := kimura_twoWayMutation_betaMeasure_isWeakSteadyState hγ hμ
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure γ μ) := hbeta.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : γ + μ + k ≠ 0 := by positivity
    have hrec_ν := kimura_twoWayMutation_moment_rec hν k
    have hrec_β := kimura_twoWayMutation_moment_rec hbeta k
    rw [ih, ← hrec_β] at hrec_ν
    exact mul_left_cancel₀ hpos hrec_ν

/-- Uniqueness of the Case 3 steady state (`\eqref{MutationS}`): for any $\gamma, \mu > 0$, any
weak steady state $\nu$ of `kimuraMutationDrift γ μ` equals `ProbabilityTheory.betaMeasure γ μ`,
proved via compact-support moment determinacy
(`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`) under standard Lean axioms. -/
theorem kimura_twoWayMutation_weakSteadyState_unique {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {ν : Measure ℝ}
    (hν : TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν) :
    ν = ProbabilityTheory.betaMeasure γ μ := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hbeta := kimura_twoWayMutation_betaMeasure_isWeakSteadyState hγ hμ
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure γ μ) := hbeta.isProbabilityMeasure
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hν.compl_Icc
    hbeta.compl_Icc (kimura_twoWayMutation_moment_eq_betaMeasure hγ hμ hν)

/-- Exact characterization of Case 3 weak steady states (`\eqref{MutationS}`): for
$\gamma, \mu > 0$, a Borel measure $\nu$ is a weak steady state of `kimuraMutationDrift γ μ` if and
only if $\nu = \mathrm{betaMeasure}\;\gamma\;\mu$. -/
theorem kimura_twoWayMutation_weakSteadyState_iff {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {ν : Measure ℝ} :
    TauCeti.PDE.IsKimuraWeakSteadyState (TauCeti.PDE.kimuraMutationDrift γ μ) ν ↔
      ν = ProbabilityTheory.betaMeasure γ μ :=
  ⟨kimura_twoWayMutation_weakSteadyState_unique hγ hμ,
    fun h ↦ h ▸ kimura_twoWayMutation_betaMeasure_isWeakSteadyState hγ hμ⟩

end CaseThree

end Papers.arxiv_2310_17117
