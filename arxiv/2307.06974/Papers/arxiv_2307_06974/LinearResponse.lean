module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v1), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06974.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Linear Response Theory and Practical Resilience Approximation (`arXiv:2307.06974v1`)

Formalizes Section 3 and Section 3.1 of:
Jorge M. Ramirez, Juan M. Restrepo, Valerio Lucarini, and David Weston,
*Probabilistic Measures for Biological Adaptation and Resilience*, `arXiv:2307.06974v1`
(`q-bio.QM`, 2023; DOI: `10.1103/PhysRevE.109.024413`).

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.adaptedProcessExpectation_zero`,
  `Papers.arxiv_2307_06974.tendsto_adaptedProcessExpectation_atTop`: initial and asymptotic
  expectations of the invariance–perturbation–adaptation process.
* `Papers.arxiv_2307_06974.resilienceAdaptation_neg_iff`,
  `Papers.arxiv_2307_06974.resilienceAdaptation_mem_Ioo_iff`,
  `Papers.arxiv_2307_06974.one_lt_resilienceAdaptation_iff`: sign and magnitude regimes of
  $R_\tau$ under detrimental environmental perturbations.
* `Papers.arxiv_2307_06974.expectedAtAdaptation_eq_resolvent`: resolvent representation of
  $\bar{S}^\tau_{\epsilon_1,\alpha_0}$.
* `Papers.arxiv_2307_06974.stressorPartialDrift`,
  `Papers.arxiv_2307_06974.adaptationPartialDrift`,
  `Papers.arxiv_2307_06974.linearResponseOperator`,
  `Papers.arxiv_2307_06974.neg_eucDiv_smul_jacobian_eq_inner_linearResponseOperator`,
  `Papers.arxiv_2307_06974.integral_linearResponseOperator_eq_zero`,
  `Papers.arxiv_2307_06974.relativeLinearResponse`,
  `Papers.arxiv_2307_06974.linearResponseTimeCorrection`,
  `Papers.arxiv_2307_06974.linearResponseTimeCorrection_eq_relative`,
  `Papers.arxiv_2307_06974.linearResponseResolventCorrection`,
  `Papers.arxiv_2307_06974.integral_expMeasure_linearResponseTimeCorrection_eq_resolvent`,
  `Papers.arxiv_2307_06974.integral_expMeasure_relativeLinearResponse_eq_mul_resolvent`,
  `Papers.arxiv_2307_06974.linearResponseResolventCorrection_eq_inv_mul_expected_relative`:
  first-order linear response operators $\ell_\epsilon$, $r_\epsilon$, time-dependent correction
  $\Delta_\epsilon \bar{S}_{\epsilon_0,\alpha_0}(t)$, and resolvent correction
  $\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0}$ (`\label{def:ell}`, repaired
  `\label{eq:LRTtauE}`).
* `Papers.arxiv_2307_06974.tildeResilience`,
  `Papers.arxiv_2307_06974.tildeResilience_eq_resilienceAdaptation`,
  `Papers.arxiv_2307_06974.isLittleO_stationaryMean_sub_grad`,
  `Papers.arxiv_2307_06974.hatResilience`,
  `Papers.arxiv_2307_06974.tildeResilience_eq_hatResilience`,
  `Papers.arxiv_2307_06974.abs_tildeResilience_sub_hatResilience`,
  `Papers.arxiv_2307_06974.envResilienceComponent`,
  `Papers.arxiv_2307_06974.adaptResilienceComponent`,
  `Papers.arxiv_2307_06974.hatResilience_eq_one_sub_env_add_adapt`: linear response approximations
  $\tilde{R}_\tau$, $\hat{R}_\tau$, and 1D decomposition.

## Formalization Notes

1. In `resilience.tex`, line 288 (`\label{eq:LRTtauE}`, Eq. (3.17)), the simulation expectation
   formula writes $\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0} =
   \mathbb{E}_{\bar{p}_{\epsilon_0,\alpha_0}}[r_\epsilon[\bar{p}_{\epsilon_0,\alpha_0}](X(0))\,
   S(X(\tau))]$ without the factor $\lambda^{-1}$ arising from the exponential density
   $\lambda e^{-\lambda t}$. Formalized via the repaired identity
   `linearResponseResolventCorrection_eq_inv_mul_expected_relative`; see
   `ResponseCounterexample.lean` for the Ornstein–Uhlenbeck counterexample
   `errata_eq_LRTtauE_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section SwitchedBoundaryAndRegimes

variable {N P Q : ℕ}

/-- Initial expectation identity $\bar{S}(0) = \bar{S}_{\epsilon_0,\alpha_0}$ at $t = 0$. -/
theorem adaptedProcessExpectation_zero
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₁ : StressorSpace P} {α₀ α₁ : AdaptationSpace Q}
    (hP₀ : Psem ε₁ α₀ 0 = Kernel.id) {pbar₀ : StateSpace N → ℝ}
    (hpbar_cont : Continuous pbar₀) (hpbar_pos : ∀ x, 0 < pbar₀ x) (hpbar_one : ∫ x, pbar₀ x = 1)
    (lam : ℝ) {S : StateSpace N → ℝ} (hS : Measurable S) :
    adaptedProcessExpectation Psem (lebesgueDensityMeasure pbar₀) lam ε₁ α₀ α₁ S 0 =
      stationaryMean pbar₀ S := by
  rw [adaptedProcessExpectation_def,
    switchedSemigroupExpectation_zero (Psem ε₁ α₁) hP₀ (lebesgueDensityMeasure pbar₀) lam hS,
    ← stationaryMean_eq_integral_lebesgueDensityMeasure hpbar_cont hpbar_pos hpbar_one S]

/-- Asymptotic convergence $\lim_{t \to \infty} \mathbb{E}[S(X(t))] = \bar{S}_{\epsilon_1,\alpha_1}$
when $P_{\epsilon_1,\alpha_1}$ is ergodic with density $\bar{p}_{\epsilon_1,\alpha_1}$. -/
theorem tendsto_adaptedProcessExpectation_atTop
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₁ : StressorSpace P} {α₀ α₁ : AdaptationSpace Q}
    (hP₀ : IsMarkovSemigroup (Psem ε₁ α₀)) (hP₁ : IsMarkovSemigroup (Psem ε₁ α₁))
    {pbar₀ pbar₁ : StateSpace N → ℝ}
    (hpbar₀_cont : Continuous pbar₀) (hpbar₀_pos : ∀ x, 0 < pbar₀ x) (hpbar₀_one : ∫ x, pbar₀ x = 1)
    (hpbar₁_cont : Continuous pbar₁) (hpbar₁_pos : ∀ x, 0 < pbar₁ x) (hpbar₁_one : ∫ x, pbar₁ x = 1)
    {lam : ℝ} (hlam : 0 < lam) {S : StateSpace N → ℝ} (hS : Measurable S)
    (hbdd : ∃ M, ∀ y, |S y| ≤ M)
    (hm : ∀ t ≥ 0, AEStronglyMeasurable
      (fun s ↦ ∫ x, (∫ z, (∫ y, S y ∂(Psem ε₁ α₁ (t - s) z)) ∂(Psem ε₁ α₀ s x))
        ∂(lebesgueDensityMeasure pbar₀)) (volume.restrict (Ioi (0 : ℝ))))
    (herg : ∀ x, Tendsto (fun t ↦ ∫ y, S y ∂(Psem ε₁ α₁ t x))
      atTop (𝓝 (∫ y, S y ∂(lebesgueDensityMeasure pbar₁)))) :
    Tendsto (adaptedProcessExpectation Psem (lebesgueDensityMeasure pbar₀) lam ε₁ α₀ α₁ S)
      atTop (𝓝 (stationaryMean pbar₁ S)) := by
  have : IsProbabilityMeasure (lebesgueDensityMeasure pbar₀) :=
    isProbabilityMeasure_lebesgueDensityMeasure hpbar₀_cont hpbar₀_pos
      (integrable_of_integral_eq_one hpbar₀_one)
  rw [adaptedProcessExpectation_def,
    stationaryMean_eq_integral_lebesgueDensityMeasure hpbar₁_cont hpbar₁_pos hpbar₁_one S]
  exact tendsto_switchedSemigroupExpectation_atTop hP₀ hP₁ hlam hS hbdd hm herg

/-- Under a detrimental perturbation ($\bar{S}^\tau_{\epsilon_1,\alpha_0} <
\bar{S}_{\epsilon_0,\alpha_0}$), $R_\tau < 0 \iff \bar{S}_{\epsilon_1,\alpha_1} <
\bar{S}^\tau_{\epsilon_1,\alpha_0}$. -/
theorem resilienceAdaptation_neg_iff {S00 S11 Stau : ℝ} (hdetr : Stau < S00) :
    resilienceAdaptation S00 S11 Stau < 0 ↔ S11 < Stau := by
  rw [resilienceAdaptation_apply, div_neg_iff]
  have hden : 0 < S00 - Stau := sub_pos.mpr hdetr
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact sub_neg.mp h1
  · intro hS11; exact Or.inr ⟨sub_neg.mpr hS11, hden⟩

/-- Under a detrimental perturbation ($\bar{S}^\tau_{\epsilon_1,\alpha_0} <
\bar{S}_{\epsilon_0,\alpha_0}$), $0 < R_\tau < 1 \iff \bar{S}^\tau_{\epsilon_1,\alpha_0} <
\bar{S}_{\epsilon_1,\alpha_1} < \bar{S}_{\epsilon_0,\alpha_0}$. -/
theorem resilienceAdaptation_mem_Ioo_iff {S00 S11 Stau : ℝ} (hdetr : Stau < S00) :
    (0 < resilienceAdaptation S00 S11 Stau ∧ resilienceAdaptation S00 S11 Stau < 1) ↔
      (Stau < S11 ∧ S11 < S00) := by
  have hden : 0 < S00 - Stau := sub_pos.mpr hdetr
  rw [resilienceAdaptation_apply, div_pos_iff_of_pos_right hden, div_lt_one hden,
    sub_pos, sub_lt_sub_iff_right]

/-- Under a detrimental perturbation ($\bar{S}^\tau_{\epsilon_1,\alpha_0} <
\bar{S}_{\epsilon_0,\alpha_0}$), $1 < R_\tau \iff \bar{S}_{\epsilon_0,\alpha_0} <
\bar{S}_{\epsilon_1,\alpha_1}$. -/
theorem one_lt_resilienceAdaptation_iff {S00 S11 Stau : ℝ} (hdetr : Stau < S00) :
    1 < resilienceAdaptation S00 S11 Stau ↔ S00 < S11 := by
  have hden : 0 < S00 - Stau := sub_pos.mpr hdetr
  rw [resilienceAdaptation_apply, one_lt_div hden, sub_lt_sub_iff_right]

/-- Resolvent representation $\bar{S}^\tau_{\epsilon_1,\alpha_0} = \lambda \int
\mathcal{R}^{(\lambda)}_{\epsilon_1,\alpha_0}[S](x)\,\bar{p}_{\epsilon_0,\alpha_0}(x)\,
\mathrm{d}x$. -/
theorem expectedAtAdaptation_eq_resolvent
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₁ : StressorSpace P} {α₀ : AdaptationSpace Q} (hP : IsMarkovSemigroup (Psem ε₁ α₀))
    {pbar₀ : StateSpace N → ℝ} (hpbar_cont : Continuous pbar₀)
    (hpbar_pos : ∀ x, 0 < pbar₀ x) (hpbar_one : ∫ x, pbar₀ x = 1)
    {lam : ℝ} (hlam : 0 < lam) {S : StateSpace N → ℝ} (hS : Measurable S)
    (hbdd : ∃ M, ∀ y, |S y| ≤ M)
    (hm : Measurable (fun p : ℝ × StateSpace N ↦ ∫ y, S y ∂(Psem ε₁ α₀ p.1 p.2))) :
    expectedAtAdaptation Psem (lebesgueDensityMeasure pbar₀) lam ε₁ α₀ S =
      expectedAtAdaptationResolvent Psem pbar₀ lam ε₁ α₀ S := by
  have : IsProbabilityMeasure (lebesgueDensityMeasure pbar₀) :=
    isProbabilityMeasure_lebesgueDensityMeasure hpbar_cont hpbar_pos
      (integrable_of_integral_eq_one hpbar_one)
  rw [expectedAtAdaptation_def, integral_prod_expMeasure_semigroup hP hlam hS hbdd hm,
    ← semigroupResolvent_def,
    ← stationaryMean_eq_integral_lebesgueDensityMeasure hpbar_cont hpbar_pos hpbar_one _,
    stationaryMean_apply, expectedAtAdaptationResolvent_def]

end SwitchedBoundaryAndRegimes

section LinearResponseOperators

variable {N P Q : ℕ}

/-- Coordinate partial derivative $\partial_{\epsilon^{(i)}} F_{\epsilon_0,\alpha_0}(x) \in
\mathbb{R}^N$. -/
noncomputable def stressorPartialDrift
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin P) (x : StateSpace N) :
    StateSpace N :=
  WithLp.toLp 2 (fun j : Fin N ↦ eucPartial i (fun ε ↦ F ε α₀ x j) ε₀)

/-- Coordinate evaluation of `stressorPartialDrift`. -/
@[simp, grind =]
theorem stressorPartialDrift_apply
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin P)
    (x : StateSpace N) (j : Fin N) :
    stressorPartialDrift F ε₀ α₀ i x j = eucPartial i (fun ε ↦ F ε α₀ x j) ε₀ := by
  unfold stressorPartialDrift; rfl

/-- Coordinate partial derivative $\partial_{\alpha^{(i)}} F_{\epsilon_0,\alpha_0}(x) \in
\mathbb{R}^N$. -/
noncomputable def adaptationPartialDrift
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin Q) (x : StateSpace N) :
    StateSpace N :=
  WithLp.toLp 2 (fun j : Fin N ↦ eucPartial i (fun α ↦ F ε₀ α x j) α₀)

/-- Coordinate evaluation of `adaptationPartialDrift`. -/
@[simp, grind =]
theorem adaptationPartialDrift_apply
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin Q)
    (x : StateSpace N) (j : Fin N) :
    adaptationPartialDrift F ε₀ α₀ i x j = eucPartial i (fun α ↦ F ε₀ α x j) α₀ := by
  unfold adaptationPartialDrift; rfl

/-- First-order linear response operator $\ell_\epsilon[p]^{(i)}(x) =
-\sum_{j=1}^N \partial_{x^{(j)}}\bigl(p(x)\,\partial_{\epsilon^{(i)}}
F^{(j)}_{\epsilon_0,\alpha_0}(x)\bigr)$. -/
noncomputable def linearResponseOperator
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (i : Fin P) (x : StateSpace N) : ℝ :=
  - eucDiv (fun y ↦ p y • stressorPartialDrift F ε₀ α₀ i y) x

/-- Definitional equality for `linearResponseOperator`. -/
theorem linearResponseOperator_def
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (p : StateSpace N → ℝ) (i : Fin P) :
    linearResponseOperator F ε₀ α₀ p i =
      fun x ↦ - eucDiv (fun y ↦ p y • stressorPartialDrift F ε₀ α₀ i y) x := by
  unfold linearResponseOperator; rfl

/-- Pointwise evaluation of `linearResponseOperator`. -/
@[simp, grind =]
theorem linearResponseOperator_apply
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (i : Fin P) (x : StateSpace N) :
    linearResponseOperator F ε₀ α₀ p i x =
      - eucDiv (fun y ↦ p y • stressorPartialDrift F ε₀ α₀ i y) x := by
  unfold linearResponseOperator; rfl

/-- Coordinate-sum expansion of `linearResponseOperator`. -/
theorem linearResponseOperator_apply_sum
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (i : Fin P) (x : StateSpace N) :
    linearResponseOperator F ε₀ α₀ p i x =
      - ∑ j : Fin N, eucPartial j (fun y ↦ p y * eucPartial i (fun ε ↦ F ε α₀ y j) ε₀) x := by
  simp only [linearResponseOperator_apply, eucDiv_apply, PiLp.smul_apply,
    stressorPartialDrift_apply, smul_eq_mul]

/-- Divergence identity for the stressor-Jacobian drift perturbation:
$-\mathrm{div}(p\,\boldsymbol{\nabla}_\epsilon F_{\epsilon_0,\alpha_0}\,\Delta\epsilon)(x) =
\langle \Delta\epsilon, \ell_\epsilon[p](x) \rangle$. -/
theorem neg_eucDiv_smul_jacobian_eq_inner_linearResponseOperator
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {ε₀ : StressorSpace P} {α₀ : AdaptationSpace Q}
    {p : StateSpace N → ℝ} {x : StateSpace N}
    (hp : DifferentiableAt ℝ p x)
    (hdF : ∀ (i : Fin P) (j : Fin N),
      DifferentiableAt ℝ (fun y ↦ eucPartial i (fun ε ↦ F ε α₀ y j) ε₀) x)
    (Δε : StressorSpace P) :
    - eucDiv (fun y ↦ p y • WithLp.toLp 2 (fun j : Fin N ↦
        ∑ i : Fin P, eucPartial i (fun ε ↦ F ε α₀ y j) ε₀ * Δε i)) x =
      ⟪Δε, WithLp.toLp 2 (fun i : Fin P ↦ linearResponseOperator F ε₀ α₀ p i x)⟫ := by
  have hterm : ∀ j : Fin N,
      eucPartial j (fun y ↦ p y *
        ∑ i : Fin P, eucPartial i (fun ε ↦ F ε α₀ y j) ε₀ * Δε i) x =
      ∑ i : Fin P,
        Δε i * eucPartial j (fun y ↦ p y * eucPartial i (fun ε ↦ F ε α₀ y j) ε₀) x := by
    intro j
    let u : Fin P → StateSpace N → ℝ := fun i y ↦ p y * eucPartial i (fun ε ↦ F ε α₀ y j) ε₀
    have hu : ∀ i : Fin P, DifferentiableAt ℝ (u i) x := fun i ↦ hp.mul (hdF i j)
    have hfun : (fun y ↦ p y * ∑ i : Fin P, eucPartial i (fun ε ↦ F ε α₀ y j) ε₀ * Δε i) =
        fun y ↦ ∑ i ∈ (Finset.univ : Finset (Fin P)), Δε i * u i y := by
      ext y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u]; ring
    have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ (Finset.univ : Finset (Fin P)), Δε i * u i y)
        (∑ i ∈ (Finset.univ : Finset (Fin P)), Δε i • fderiv ℝ (u i) x) x :=
      HasFDerivAt.fun_sum (fun i _ ↦ (hu i).hasFDerivAt.const_mul (Δε i))
    rw [hfun, eucPartial_apply, hsum.fderiv]
    simp [u, eucPartial_apply]
  rw [eucDiv_apply]
  simp_rw [PiLp.smul_apply, smul_eq_mul, hterm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [← Finset.mul_sum]
  ring

/-- Total spatial integral of $\ell_\epsilon[p]^{(i)}$ vanishes. -/
theorem integral_linearResponseOperator_eq_zero
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {ε₀ : StressorSpace P} {α₀ : AdaptationSpace Q} {p : StateSpace N → ℝ} {i : Fin P}
    (hp : ContDiff ℝ 1 p)
    (hdF : ∀ j : Fin N, ContDiff ℝ 1 (fun y ↦ eucPartial i (fun ε ↦ F ε α₀ y j) ε₀))
    (hpF_int : ∀ j : Fin N,
      Integrable (fun y ↦ p y * eucPartial i (fun ε ↦ F ε α₀ y j) ε₀) volume)
    (hdiv_int : ∀ j : Fin N,
      Integrable (eucPartial j (fun y ↦ p y * eucPartial i (fun ε ↦ F ε α₀ y j) ε₀)) volume) :
    ∫ x, linearResponseOperator F ε₀ α₀ p i x = 0 := by
  simp_rw [linearResponseOperator_apply]
  rw [integral_neg, integral_eucDiv_eq_zero (fun j ↦ hp.mul (hdF j)) hpF_int hdiv_int, neg_zero]

/-- Relative linear response observable $r_\epsilon[p]^{(i)}(x) = \ell_\epsilon[p]^{(i)}(x) /
p(x)$. -/
noncomputable def relativeLinearResponse
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (i : Fin P) (x : StateSpace N) : ℝ :=
  linearResponseOperator F ε₀ α₀ p i x / p x

/-- Definitional equality for `relativeLinearResponse`. -/
theorem relativeLinearResponse_def
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (p : StateSpace N → ℝ) (i : Fin P) :
    relativeLinearResponse F ε₀ α₀ p i =
      fun x ↦ linearResponseOperator F ε₀ α₀ p i x / p x := by
  unfold relativeLinearResponse; rfl

/-- Pointwise evaluation of `relativeLinearResponse`. -/
@[simp, grind =]
theorem relativeLinearResponse_apply
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (i : Fin P) (x : StateSpace N) :
    relativeLinearResponse F ε₀ α₀ p i x =
      linearResponseOperator F ε₀ α₀ p i x / p x := by
  unfold relativeLinearResponse; rfl

/-- Cancellation identity $r_\epsilon[p]^{(i)}(x)\,p(x) = \ell_\epsilon[p]^{(i)}(x)$ for
$p(x) \ne 0$. -/
theorem relativeLinearResponse_mul_eq
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    {p : StateSpace N → ℝ} {x : StateSpace N} (hp : p x ≠ 0) (i : Fin P) :
    relativeLinearResponse F ε₀ α₀ p i x * p x =
      linearResponseOperator F ε₀ α₀ p i x :=
  div_mul_cancel₀ _ hp

/-- Time-dependent first-order linear response correction
$\Delta_\epsilon \bar{S}_{\epsilon_0,\alpha_0}(t)^{(i)}$. -/
noncomputable def linearResponseTimeCorrection
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (pbar₀ : StateSpace N → ℝ) (S : StateSpace N → ℝ) (i : Fin P) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ x,
    (∫ y, S y ∂(Psem ε₀ α₀ s x)) * linearResponseOperator F ε₀ α₀ pbar₀ i x

/-- Definitional equality for `linearResponseTimeCorrection`. -/
theorem linearResponseTimeCorrection_def
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (pbar₀ : StateSpace N → ℝ) (S : StateSpace N → ℝ) (i : Fin P) :
    linearResponseTimeCorrection F Psem ε₀ α₀ pbar₀ S i =
      fun t ↦ ∫ s in (0 : ℝ)..t, ∫ x,
        (∫ y, S y ∂(Psem ε₀ α₀ s x)) * linearResponseOperator F ε₀ α₀ pbar₀ i x := by
  unfold linearResponseTimeCorrection; rfl

/-- Path-observable form of `linearResponseTimeCorrection` using `relativeLinearResponse`. -/
theorem linearResponseTimeCorrection_eq_relative
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    {pbar₀ : StateSpace N → ℝ} (hpbar : ∀ x, pbar₀ x ≠ 0)
    (S : StateSpace N → ℝ) (i : Fin P) (t : ℝ) :
    linearResponseTimeCorrection F Psem ε₀ α₀ pbar₀ S i t =
      ∫ s in (0 : ℝ)..t, ∫ x,
        (relativeLinearResponse F ε₀ α₀ pbar₀ i x * (∫ y, S y ∂(Psem ε₀ α₀ s x))) * pbar₀ x := by
  rw [linearResponseTimeCorrection_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← relativeLinearResponse_mul_eq F ε₀ α₀ (hpbar x) i]; ring

/-- Resolvent-form linear response correction
$\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0}{}^{(i)} =
\int \mathcal{R}^{(\lambda)}_{\epsilon_0,\alpha_0}[S](x)\,
\ell_\epsilon[\bar{p}_{\epsilon_0,\alpha_0}]^{(i)}(x)\,\mathrm{d}x$. -/
noncomputable def linearResponseResolventCorrection
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (lam : ℝ) (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (pbar₀ : StateSpace N → ℝ) (S : StateSpace N → ℝ) (i : Fin P) : ℝ :=
  ∫ x, semigroupResolvent Psem lam ε₀ α₀ S x * linearResponseOperator F ε₀ α₀ pbar₀ i x

/-- Definitional equality for `linearResponseResolventCorrection`. -/
theorem linearResponseResolventCorrection_def
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (lam : ℝ) (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (pbar₀ : StateSpace N → ℝ) (S : StateSpace N → ℝ) (i : Fin P) :
    linearResponseResolventCorrection F Psem lam ε₀ α₀ pbar₀ S i =
      ∫ x, semigroupResolvent Psem lam ε₀ α₀ S x *
        linearResponseOperator F ε₀ α₀ pbar₀ i x := by
  unfold linearResponseResolventCorrection; rfl

private lemma linearResponse_integrand_fubini_props
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₀ : StressorSpace P} {α₀ : AdaptationSpace Q}
    (hP : IsMarkovSemigroup (Psem ε₀ α₀)) {lam : ℝ} (hlam : 0 < lam)
    {pbar₀ : StateSpace N → ℝ} {S : StateSpace N → ℝ}
    (hS : Measurable S) (hbdd : ∃ M, ∀ y, |S y| ≤ M)
    (hm : Measurable (fun p : ℝ × StateSpace N ↦ ∫ y, S y ∂(Psem ε₀ α₀ p.1 p.2)))
    (i : Fin P) (hL_int : Integrable (linearResponseOperator F ε₀ α₀ pbar₀ i) volume) :
    let L : StateSpace N → ℝ := linearResponseOperator F ε₀ α₀ pbar₀ i
    let g : ℝ → ℝ := fun s ↦ ∫ x, (∫ y, S y ∂(Psem ε₀ α₀ s x)) * L x
    AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) ∧
      (∃ C, ∀ s > 0, |g s| ≤ C) ∧
      laplaceResolventScalar lam g =
        linearResponseResolventCorrection F Psem lam ε₀ α₀ pbar₀ S i := by
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ y, |S y| ≤ |M| := fun y ↦ (hM y).trans (le_abs_self M)
  let L : StateSpace N → ℝ := linearResponseOperator F ε₀ α₀ pbar₀ i
  let g : ℝ → ℝ := fun s ↦ ∫ x, (∫ y, S y ∂(Psem ε₀ α₀ s x)) * L x
  let H : ℝ × StateSpace N → ℝ :=
    fun p ↦ (Real.exp (-(lam * p.1)) * (∫ y, S y ∂(Psem ε₀ α₀ p.1 p.2))) * L p.2
  have hsem_bdd : ∀ s > 0, ∀ x, |∫ y, S y ∂(Psem ε₀ α₀ s x)| ≤ |M| := fun s hs x ↦ by
    have : IsMarkovKernel (Psem ε₀ α₀ s) := hP.isMarkovKernel hs.le
    calc |∫ y, S y ∂(Psem ε₀ α₀ s x)|
        ≤ ∫ y, ‖S y‖ ∂(Psem ε₀ α₀ s x) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : StateSpace N, |M| ∂(Psem ε₀ α₀ s x) :=
          integral_mono (Integrable.of_bound hS.aestronglyMeasurable |M|
            (Filter.Eventually.of_forall hM')).norm (integrable_const |M|) hM'
      _ = |M| := by simp
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-(lam * s)) * |M|)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hlam (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).const_mul (|M| * lam⁻¹)
    refine IntegrableOn.congr_fun h1 (fun s _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_one]; field_simp [hlam.ne']
  have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (((by fun_prop : Measurable fun p : ℝ × StateSpace N ↦ Real.exp (-(lam * p.1))).mul
      hm).aestronglyMeasurable).mul (hL_int.aestronglyMeasurable.comp_snd)
  have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hexp_int.mul_prod hL_int.norm).mono' hH_meas ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)).ae
        (ae_restrict_mem measurableSet_Ioi)] with p (hp : 0 < p.1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsem_bdd p.1 hp p.2) (Real.exp_pos _).le) (abs_nonneg _)
  have hm_g : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 := hH_int.integral_prod_left
    have heq : (fun s : ℝ ↦ Real.exp (lam * s) * ∫ x, H (s, x)) = g := by
      ext s
      have hpull : (∫ x, H (s, x)) = Real.exp (-(lam * s)) * g s := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [H, g]; ring
      rw [hpull, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← heq]
    exact ((by fun_prop : Measurable fun s : ℝ ↦ Real.exp (lam * s)).aestronglyMeasurable).mul
      h1.aestronglyMeasurable
  have hbdd_g : ∀ s > 0, |g s| ≤ |M| * ∫ x, |L x| := fun s hs ↦ by
    calc |g s| ≤ ∫ x, ‖(∫ y, S y ∂(Psem ε₀ α₀ s x)) * L x‖ := abs_integral_le_integral_abs
      _ ≤ ∫ x, |M| * |L x| := by
          have hsm_norm : AEStronglyMeasurable
              (fun x ↦ ‖(∫ y, S y ∂(Psem ε₀ α₀ s x)) * L x‖) volume :=
            ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
              hL_int.aestronglyMeasurable).norm
          refine integral_mono ((hL_int.norm.const_mul |M|).mono' hsm_norm
            (Filter.Eventually.of_forall fun x ↦ ?_)) (hL_int.norm.const_mul |M|) (fun x ↦ ?_)
          · rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hsem_bdd s hs x) (abs_nonneg _)
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hsem_bdd s hs x) (abs_nonneg _)
      _ = |M| * ∫ x, |L x| := integral_const_mul _ _
  refine ⟨hm_g, ⟨|M| * ∫ x, |L x|, hbdd_g⟩, ?_⟩
  rw [laplaceResolventScalar_def]
  have hpull_in : (∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * g s) =
      ∫ s in Ioi (0 : ℝ), ∫ x, H (s, x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [H, g]; ring
  rw [hpull_in, integral_integral_swap hH_int, linearResponseResolventCorrection_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [semigroupResolvent_apply, ← integral_mul_const]

/-- Derivation of the resolvent linear-response correction by integrating
the time-dependent correction against $\tau \sim \mathrm{Exp}(\lambda)$ via
Laplace integration by parts and Fubini. -/
theorem integral_expMeasure_linearResponseTimeCorrection_eq_resolvent
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₀ : StressorSpace P} {α₀ : AdaptationSpace Q}
    (hP : IsMarkovSemigroup (Psem ε₀ α₀)) {lam : ℝ} (hlam : 0 < lam)
    {pbar₀ : StateSpace N → ℝ} {S : StateSpace N → ℝ}
    (hS : Measurable S) (hbdd : ∃ M, ∀ y, |S y| ≤ M)
    (hm : Measurable (fun p : ℝ × StateSpace N ↦ ∫ y, S y ∂(Psem ε₀ α₀ p.1 p.2)))
    (i : Fin P) (hL_int : Integrable (linearResponseOperator F ε₀ α₀ pbar₀ i) volume) :
    ∫ t, linearResponseTimeCorrection F Psem ε₀ α₀ pbar₀ S i t ∂(expMeasure lam) =
      linearResponseResolventCorrection F Psem lam ε₀ α₀ pbar₀ S i := by
  obtain ⟨hm_g, ⟨_, hbdd_g⟩, hlap_eq⟩ :=
    linearResponse_integrand_fubini_props hP hlam hS hbdd hm i hL_int
  have hlap := integral_expMeasure_intervalIntegral_eq_laplaceResolventScalar_of_bounded
    hlam hm_g hbdd_g
  change ∫ t, (∫ s in (0 : ℝ)..t, _) ∂(expMeasure lam) = _
  rw [hlap, hlap_eq]

/-- Path-observable expectation identity (repaired `\label{eq:LRTtauE}`, correcting the missing
factor $\lambda^{-1}$ in Eq. (3.17)):
$\mathbb{E}_{\bar{p}_{\epsilon_0,\alpha_0}}[r_\epsilon[\bar{p}_{\epsilon_0,\alpha_0}](X(0))\,
S(X_{\epsilon_0,\alpha_0}(\tau))] = \lambda\,\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0}$.
-/
theorem integral_expMeasure_relativeLinearResponse_eq_mul_resolvent
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₀ : StressorSpace P} {α₀ : AdaptationSpace Q}
    (hP : IsMarkovSemigroup (Psem ε₀ α₀)) {lam : ℝ} (hlam : 0 < lam)
    {pbar₀ : StateSpace N → ℝ} (hpbar : ∀ x, pbar₀ x ≠ 0) {S : StateSpace N → ℝ}
    (hS : Measurable S) (hbdd : ∃ M, ∀ y, |S y| ≤ M)
    (hm : Measurable (fun p : ℝ × StateSpace N ↦ ∫ y, S y ∂(Psem ε₀ α₀ p.1 p.2)))
    (i : Fin P) (hL_int : Integrable (linearResponseOperator F ε₀ α₀ pbar₀ i) volume) :
    ∫ t, (∫ x, (relativeLinearResponse F ε₀ α₀ pbar₀ i x *
        (∫ y, S y ∂(Psem ε₀ α₀ t x))) * pbar₀ x) ∂(expMeasure lam) =
      lam * linearResponseResolventCorrection F Psem lam ε₀ α₀ pbar₀ S i := by
  obtain ⟨_, _, hlap_eq⟩ :=
    linearResponse_integrand_fubini_props hP hlam hS hbdd hm i hL_int
  have heq :
      (fun t : ℝ ↦ ∫ x, (relativeLinearResponse F ε₀ α₀ pbar₀ i x *
        (∫ y, S y ∂(Psem ε₀ α₀ t x))) * pbar₀ x) =
      fun t : ℝ ↦ ∫ x, (∫ y, S y ∂(Psem ε₀ α₀ t x)) *
        linearResponseOperator F ε₀ α₀ pbar₀ i x := by
    ext t
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← relativeLinearResponse_mul_eq F ε₀ α₀ (hpbar x) i]; ring
  rw [heq, integral_expMeasure_eq_mul_laplaceResolventScalar hlam, hlap_eq]

/-- Repaired Eq. (3.17):
$\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0} = \lambda^{-1}\,
\mathbb{E}_{\bar{p}_{\epsilon_0,\alpha_0}}[r_\epsilon[\bar{p}_{\epsilon_0,\alpha_0}](X(0))\,
S(X_{\epsilon_0,\alpha_0}(\tau))]$. -/
theorem linearResponseResolventCorrection_eq_inv_mul_expected_relative
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N)}
    {ε₀ : StressorSpace P} {α₀ : AdaptationSpace Q}
    (hP : IsMarkovSemigroup (Psem ε₀ α₀)) {lam : ℝ} (hlam : 0 < lam)
    {pbar₀ : StateSpace N → ℝ} (hpbar : ∀ x, pbar₀ x ≠ 0) {S : StateSpace N → ℝ}
    (hS : Measurable S) (hbdd : ∃ M, ∀ y, |S y| ≤ M)
    (hm : Measurable (fun p : ℝ × StateSpace N ↦ ∫ y, S y ∂(Psem ε₀ α₀ p.1 p.2)))
    (i : Fin P) (hL_int : Integrable (linearResponseOperator F ε₀ α₀ pbar₀ i) volume) :
    linearResponseResolventCorrection F Psem lam ε₀ α₀ pbar₀ S i =
      lam⁻¹ * ∫ t, (∫ x, (relativeLinearResponse F ε₀ α₀ pbar₀ i x *
        (∫ y, S y ∂(Psem ε₀ α₀ t x))) * pbar₀ x) ∂(expMeasure lam) := by
  rw [integral_expMeasure_relativeLinearResponse_eq_mul_resolvent
    hP hlam hpbar hS hbdd hm i hL_int, inv_mul_cancel_left₀ hlam.ne']

end LinearResponseOperators

section LinearResponseApproximations

variable {P Q : ℕ}

/-- First-order linear-response resilience approximation $\tilde{R}_\tau$. -/
noncomputable def tildeResilience (S00 S11 : ℝ) (Δε ΔεStau : StressorSpace P) : ℝ :=
  1 - (S00 - S11) / (-⟪Δε, ΔεStau⟫)

/-- Definitional equality for `tildeResilience`. -/
theorem tildeResilience_def (S00 S11 : ℝ) (Δε ΔεStau : StressorSpace P) :
    tildeResilience S00 S11 Δε ΔεStau = 1 - (S00 - S11) / (-⟪Δε, ΔεStau⟫) := by
  unfold tildeResilience; rfl

/-- Pointwise evaluation of `tildeResilience`. -/
@[simp, grind =]
theorem tildeResilience_apply (S00 S11 : ℝ) (Δε ΔεStau : StressorSpace P) :
    tildeResilience S00 S11 Δε ΔεStau = 1 - (S00 - S11) / (-⟪Δε, ΔεStau⟫) := by
  unfold tildeResilience; rfl

/-- Equivalence $\tilde{R}_\tau = R_\tau(\bar{S}_{\epsilon_0,\alpha_0} +
\Delta\epsilon \cdot \Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0})$ when
$\Delta\epsilon \cdot \Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0} \ne 0$. -/
theorem tildeResilience_eq_resilienceAdaptation
    (S00 S11 : ℝ) {Δε ΔεStau : StressorSpace P} (h : ⟪Δε, ΔεStau⟫ ≠ 0) :
    tildeResilience S00 S11 Δε ΔεStau =
      resilienceAdaptation S00 S11 (S00 + ⟪Δε, ΔεStau⟫) := by
  simp only [tildeResilience_apply, resilienceAdaptation_apply]
  have hden : S00 - (S00 + ⟪Δε, ΔεStau⟫) = -⟪Δε, ΔεStau⟫ := by ring
  rw [hden]
  have hneg : -⟪Δε, ΔεStau⟫ ≠ 0 := neg_ne_zero.mpr h
  field_simp [hneg]; ring

/-- Gradient-based linear-response resilience approximation $\hat{R}_\tau$. -/
noncomputable def hatResilience
    (Δε : StressorSpace P) (Δα : AdaptationSpace Q)
    (gradεS : StressorSpace P) (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace P) : ℝ :=
  1 - ⟪Δε, gradεS⟫ / ⟪Δε, ΔεStau⟫ - ⟪Δα, gradαS⟫ / ⟪Δε, ΔεStau⟫

/-- Definitional equality for `hatResilience`. -/
theorem hatResilience_def
    (Δε : StressorSpace P) (Δα : AdaptationSpace Q)
    (gradεS : StressorSpace P) (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace P) :
    hatResilience Δε Δα gradεS gradαS ΔεStau =
      1 - ⟪Δε, gradεS⟫ / ⟪Δε, ΔεStau⟫ - ⟪Δα, gradαS⟫ / ⟪Δε, ΔεStau⟫ := by
  unfold hatResilience; rfl

/-- Pointwise evaluation of `hatResilience`. -/
@[simp, grind =]
theorem hatResilience_apply
    (Δε : StressorSpace P) (Δα : AdaptationSpace Q)
    (gradεS : StressorSpace P) (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace P) :
    hatResilience Δε Δα gradεS gradαS ΔεStau =
      1 - ⟪Δε, gradεS⟫ / ⟪Δε, ΔεStau⟫ - ⟪Δα, gradαS⟫ / ⟪Δε, ΔεStau⟫ := by
  unfold hatResilience; rfl

/-- First-order gradient expansion of the long-term stationary mean change: if $(\epsilon,
\alpha) \mapsto \bar{S}_{\epsilon,\alpha}$ is
differentiable at $(\epsilon_0, \alpha_0)$, then
$\bar{S}_{\epsilon,\alpha} - \bar{S}_{\epsilon_0,\alpha_0} -
(\langle \epsilon - \epsilon_0, \nabla_\epsilon \bar{S}_{\epsilon_0,\alpha_0} \rangle +
\langle \alpha - \alpha_0, \nabla_\alpha \bar{S}_{\epsilon_0,\alpha_0} \rangle) =
o(\|(\epsilon - \epsilon_0, \alpha - \alpha_0)\|)$. -/
theorem isLittleO_stationaryMean_sub_grad {N : ℕ}
    (pbar : StressorSpace P → AdaptationSpace Q → StateSpace N → ℝ) (S : StateSpace N → ℝ)
    (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q)
    (hd : DifferentiableAt ℝ
      (fun q : StressorSpace P × AdaptationSpace Q ↦ stationaryMean (pbar q.1 q.2) S)
      (ε₀, α₀)) :
    (fun q : StressorSpace P × AdaptationSpace Q ↦
      stationaryMean (pbar q.1 q.2) S - stationaryMean (pbar ε₀ α₀) S -
        (⟪q.1 - ε₀, eucGrad (fun ε ↦ stationaryMean (pbar ε α₀) S) ε₀⟫ +
         ⟪q.2 - α₀, eucGrad (fun α ↦ stationaryMean (pbar ε₀ α) S) α₀⟫)) =o[𝓝 (ε₀, α₀)]
      fun q ↦ q - (ε₀, α₀) := by
  let g : StressorSpace P × AdaptationSpace Q → ℝ := fun q ↦ stationaryMean (pbar q.1 q.2) S
  have hf : HasFDerivAt g (fderiv ℝ g (ε₀, α₀)) (ε₀, α₀) := hd.hasFDerivAt
  have hlin : ∀ v : StressorSpace P × AdaptationSpace Q,
      fderiv ℝ g (ε₀, α₀) v =
        ⟪v.1, eucGrad (fun ε ↦ stationaryMean (pbar ε α₀) S) ε₀⟫ +
          ⟪v.2, eucGrad (fun α ↦ stationaryMean (pbar ε₀ α) S) α₀⟫ := by
    intro v
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    have hpair1 : HasFDerivAt (fun ε : StressorSpace P ↦ (ε, α₀))
        (ContinuousLinearMap.inl ℝ (StressorSpace P) (AdaptationSpace Q)) ε₀ :=
      (hasFDerivAt_id ε₀).prodMk (hasFDerivAt_const α₀ ε₀)
    have hpair2 : HasFDerivAt (fun α : AdaptationSpace Q ↦ (ε₀, α))
        (ContinuousLinearMap.inr ℝ (StressorSpace P) (AdaptationSpace Q)) α₀ :=
      (hasFDerivAt_const ε₀ α₀).prodMk (hasFDerivAt_id α₀)
    have h1 := hf.comp ε₀ hpair1
    have h2 := hf.comp α₀ hpair2
    have hf1 : fderiv ℝ (fun ε ↦ g (ε, α₀)) ε₀ v.1 = fderiv ℝ g (ε₀, α₀) (v.1, 0) := by
      change fderiv ℝ (g ∘ fun ε ↦ (ε, α₀)) ε₀ v.1 = _
      rw [h1.fderiv]; simp
    have hf2 : fderiv ℝ (fun α ↦ g (ε₀, α)) α₀ v.2 = fderiv ℝ g (ε₀, α₀) (0, v.2) := by
      change fderiv ℝ (g ∘ fun α ↦ (ε₀, α)) α₀ v.2 = _
      rw [h2.fderiv]; simp
    conv_lhs => rw [hv, map_add, ← hf1, ← hf2]
    rw [← inner_eucGrad, ← inner_eucGrad, real_inner_comm v.1, real_inner_comm v.2]
  simpa only [hlin, Prod.fst_sub, Prod.snd_sub] using hf.isLittleO

/-- Exact agreement between $\tilde{R}_\tau$ and $\hat{R}_\tau$ under the first-order
stationary-mean identity. -/
theorem tildeResilience_eq_hatResilience
    {S00 S11 : ℝ} {Δε ΔεStau : StressorSpace P} {Δα : AdaptationSpace Q}
    {gradεS : StressorSpace P} {gradαS : AdaptationSpace Q}
    (hgrad : S11 - S00 = ⟪Δε, gradεS⟫ + ⟪Δα, gradαS⟫) :
    tildeResilience S00 S11 Δε ΔεStau = hatResilience Δε Δα gradεS gradαS ΔεStau := by
  rw [tildeResilience_apply, hatResilience_apply, show S00 - S11 = -(S11 - S00) by ring, hgrad,
    neg_div_neg_eq, add_div]
  ring

/-- Error identity for $|\tilde{R}_\tau - \hat{R}_\tau|$ from the first-order remainder in
Eq. (3.19). -/
theorem abs_tildeResilience_sub_hatResilience
    (S00 S11 : ℝ) (Δε ΔεStau : StressorSpace P) (Δα : AdaptationSpace Q)
    (gradεS : StressorSpace P) (gradαS : AdaptationSpace Q) :
    |tildeResilience S00 S11 Δε ΔεStau - hatResilience Δε Δα gradεS gradαS ΔεStau| =
      |S11 - S00 - (⟪Δε, gradεS⟫ + ⟪Δα, gradαS⟫)| / |⟪Δε, ΔεStau⟫| := by
  rw [tildeResilience_apply, hatResilience_apply,
    show 1 - (S00 - S11) / (-⟪Δε, ΔεStau⟫) -
      (1 - ⟪Δε, gradεS⟫ / ⟪Δε, ΔεStau⟫ - ⟪Δα, gradαS⟫ / ⟪Δε, ΔεStau⟫) =
      -(S11 - S00 - (⟪Δε, gradεS⟫ + ⟪Δα, gradαS⟫)) / ⟪Δε, ΔεStau⟫ by
      rw [show S00 - S11 = -(S11 - S00) by ring, neg_div_neg_eq]; ring,
    abs_div, abs_neg]

/-- Environmental sensitivity component $R_\tau^{\mathrm{Env}}$ for $P = 1$. -/
noncomputable def envResilienceComponent (gradεS ΔεStau : StressorSpace 1) : ℝ :=
  gradεS 0 / ΔεStau 0

/-- Definitional equality for `envResilienceComponent`. -/
theorem envResilienceComponent_def (gradεS ΔεStau : StressorSpace 1) :
    envResilienceComponent gradεS ΔεStau = gradεS 0 / ΔεStau 0 := by
  unfold envResilienceComponent; rfl

/-- Pointwise evaluation of `envResilienceComponent`. -/
@[simp, grind =]
theorem envResilienceComponent_apply (gradεS ΔεStau : StressorSpace 1) :
    envResilienceComponent gradεS ΔεStau = gradεS 0 / ΔεStau 0 := by
  unfold envResilienceComponent; rfl

/-- Adaptation efficacy component $R_\tau^{\mathrm{Ad}}$ for $P = 1$. -/
noncomputable def adaptResilienceComponent
    (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace 1) : AdaptationSpace Q :=
  (1 / (-ΔεStau 0)) • gradαS

/-- Definitional equality for `adaptResilienceComponent`. -/
theorem adaptResilienceComponent_def
    (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace 1) :
    adaptResilienceComponent gradαS ΔεStau = (1 / (-ΔεStau 0)) • gradαS := by
  unfold adaptResilienceComponent; rfl

/-- Pointwise evaluation of `adaptResilienceComponent`. -/
@[simp, grind =]
theorem adaptResilienceComponent_apply
    (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace 1) :
    adaptResilienceComponent gradαS ΔεStau = (1 / (-ΔεStau 0)) • gradαS := by
  unfold adaptResilienceComponent; rfl

/-- One-dimensional ($P = 1$) decomposition $\hat{R}_\tau = 1 - R_\tau^{\mathrm{Env}} +
R_\tau^{\mathrm{Ad}} \cdot \frac{\Delta\alpha}{\Delta\epsilon}$. -/
theorem hatResilience_eq_one_sub_env_add_adapt
    {Δε : StressorSpace 1} (hΔε : Δε 0 ≠ 0) (Δα : AdaptationSpace Q)
    (gradεS : StressorSpace 1) (gradαS : AdaptationSpace Q) (ΔεStau : StressorSpace 1) :
    hatResilience Δε Δα gradεS gradαS ΔεStau =
      1 - envResilienceComponent gradεS ΔεStau +
        ⟪adaptResilienceComponent gradαS ΔεStau, (1 / Δε 0) • Δα⟫ := by
  have hinner1 : ⟪Δε, gradεS⟫ = Δε 0 * gradεS 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  have hinner2 : ⟪Δε, ΔεStau⟫ = Δε 0 * ΔεStau 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  rw [hatResilience_apply, envResilienceComponent_apply, adaptResilienceComponent_apply,
    hinner1, hinner2, mul_div_mul_left _ _ hΔε, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm]
  by_cases h0 : ΔεStau 0 = 0
  · simp [h0]
  · field_simp [hΔε, h0]; ring

end LinearResponseApproximations

end Papers.arxiv_2307_06974
