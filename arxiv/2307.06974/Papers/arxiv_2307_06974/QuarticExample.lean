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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quartic Potential Example and Saddle-Node Bifurcation Analysis (`arXiv:2307.06974v1`)

Formalizes Section 4 and Section 4.1 of:
Jorge M. Ramirez, Juan M. Restrepo, Valerio Lucarini, and David Weston,
*Probabilistic Measures for Biological Adaptation and Resilience*, `arXiv:2307.06974v1`
(`q-bio.QM`, 2023; DOI: `10.1103/PhysRevE.109.024413`).

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.quarticPotentialScalar`,
  `Papers.arxiv_2307_06974.quarticPotential`,
  `Papers.arxiv_2307_06974.quarticPotential_nonneg_exists`,
  `Papers.arxiv_2307_06974.quarticDrift`: quartic potential
  $V_{\epsilon,\alpha}(x) = \alpha^{(1)} x^4 - \alpha^{(2)} x^3 + \epsilon x - c$, existence of a
  nonnegativity shift $c$, and gradient drift $F_{\epsilon,\alpha}(x) = -\partial_x V(x)$.
* `Papers.arxiv_2307_06974.quarticGibbsUnnorm`,
  `Papers.arxiv_2307_06974.quarticPartitionFunction`,
  `Papers.arxiv_2307_06974.quarticStationaryDensity`,
  `Papers.arxiv_2307_06974.quarticStationaryDensity_indep_const`,
  `Papers.arxiv_2307_06974.fokkerPlanckOperator_quarticStationaryDensity_eq_zero`:
  Gibbs–Boltzmann stationary density $\bar{p}_{\epsilon,\alpha}$,
  independence of shift constant $c$, and Fokker–Planck stationarity
  $\mathcal{L}^*_{\epsilon,\alpha}[\bar{p}_{\epsilon,\alpha}] = 0$.
* `Papers.arxiv_2307_06974.exampleSuccess`: Gaussian-well success observable
  $S(x) = e^{-(x + 1/2)^2}$.
* `Papers.arxiv_2307_06974.saddleNodeThreshold`,
  `Papers.arxiv_2307_06974.quartic_unique_equilibrium_of_gt_saddleNodeThreshold`,
  `Papers.arxiv_2307_06974.quartic_three_equilibria_of_lt_saddleNodeThreshold`,
  `Papers.arxiv_2307_06974.quarticStationaryDensity_critical_iff`,
  `Papers.arxiv_2307_06974.errata_def_ebifur_counterexample`,
  `Papers.arxiv_2307_06974.figure1_regime_thresholds`: saddle-node bifurcation analysis at
  $\epsilon_{\mathrm{sn}}(\alpha) = (\alpha^{(2)})^3 / (4(\alpha^{(1)})^2)$, critical-point
  correspondence, Figure 1 regime thresholds, and counterexample to Eq. (4.4).
* `Papers.arxiv_2307_06974.stationaryMean1D`,
  `Papers.arxiv_2307_06974.stationaryVariance1D`,
  `Papers.arxiv_2307_06974.varianceResilience_eq_stationaryVariance1D_resilienceAdaptation`:
  one-dimensional stationary variance and variance-based resilience.

## Source correspondence

Compiled source `resilience.tex` (`arXiv:2307.06974v1`):
* `\label{eq:gradientexample}` (lines 405–409): `quarticPotentialScalar`, `quarticPotential`,
  `quarticPotential_nonneg_exists`, `contDiff_quarticPotential`,
  `hasDerivAt_quarticPotentialScalar`, `quarticDrift`, `quarticDrift_apply`.
* `\label{def:pbarPot}` (lines 411–414): `quarticGibbsUnnorm`, `quarticPartitionFunction`,
  `quarticStationaryDensity`, `integrable_quarticGibbsUnnorm`, `quarticPartitionFunction_pos`,
  `integral_quarticStationaryDensity_eq_one`, `quarticStationaryDensity_indep_const`,
  `fokkerPlanckOperator_quarticStationaryDensity_eq_zero`, `hasDerivAt_quarticStationaryDensity`,
  `quarticStationaryDensity_critical_iff`.
* `\label{def:ebifur}` (lines 415–418): `quarticDeriv`, `quarticSecondDeriv`,
  `saddleNodeThreshold`, `quarticDeriv_pos_of_nonneg_of_gt_saddleNodeThreshold`,
  `quartic_unique_equilibrium_of_gt_saddleNodeThreshold`,
  `quartic_three_equilibria_of_lt_saddleNodeThreshold`, `errata_def_ebifur_counterexample`.
* `\label{fig:example}` (line 424): `figure1_regime_thresholds`.
* `\label{def:Sexample}` (lines 437–439): `exampleSuccess`, `exampleSuccess_pos`,
  `exampleSuccess_le_one`, `exampleSuccess_at_neg_half`, `contDiff_exampleSuccess`,
  `integrable_exampleSuccess_mul_quarticStationaryDensity`.
* `\label{def:Rvar}` (lines 505–508): `stationaryMean1D`, `stationaryVariance1D`,
  `stationaryVariance1D_nonneg`, `stationaryVariance1D_eq_sub_sq`,
  `varianceResilience_eq_stationaryVariance1D_resilienceAdaptation`.

## Formalization Notes

1. In `resilience.tex`, line 416, the bifurcation threshold of
   $V_{\epsilon,\alpha}(x) = \alpha^{(1)} x^4 - \alpha^{(2)} x^3 + \epsilon x - c$ is stated as
   $\epsilon_b(\alpha) = (\alpha^{(2)})^3 / (2(\alpha^{(1)})^2)$ with two stable equilibria for
   $\epsilon < \epsilon_b$. Since $V'_{\epsilon,\alpha}$ attains its positive-axis minimum at
   $x = \alpha^{(2)} / (2\alpha^{(1)})$ with value
   $\epsilon - (\alpha^{(2)})^3 / (4(\alpha^{(1)})^2)$, the true saddle-node threshold is
   $\epsilon_{\mathrm{sn}}(\alpha) = (\alpha^{(2)})^3 / (4(\alpha^{(1)})^2)$ (consistent with
   Figure 1: $\alpha_0 = (0.56, 1.12)$, $\epsilon_0 = 1.2 > 1.12$, $\epsilon_1 = 0.8 < 1.12$).
   Disproved in-domain at $(\alpha^{(1)}, \alpha^{(2)}, \epsilon) = (0.56, 1.12, 1.2)$ in
   `errata_def_ebifur_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section PrivateHelpers

private def fin1MeasEquiv : StateSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_fin1MeasEquiv :
    MeasurePreserving fin1MeasEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma fin1MeasEquiv_symm_coord (t : ℝ) : (fin1MeasEquiv.symm t) 0 = t := by
  simp [fin1MeasEquiv]

private noncomputable def coord0CLM : StateSpace 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap

private lemma contDiff_coord0_stateSpace1 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : StateSpace 1 ↦ x 0) :=
  coord0CLM.contDiff

private lemma eucPartial_coord0_stateSpace1 (x : StateSpace 1) :
    eucPartial 0 (fun y : StateSpace 1 ↦ y 0) x = 1 := by
  change eucPartial 0 coord0CLM x = 1
  rw [eucPartial_apply, coord0CLM.fderiv]
  simp [coord0CLM]

end PrivateHelpers

section QuarticPotentialAndDrift

/-- Scalar one-dimensional quartic potential
$V_{\epsilon,\alpha}(x) = \alpha^{(1)} x^4 - \alpha^{(2)} x^3 + \epsilon x - c$. -/
def quarticPotentialScalar (α₁ α₂ ε c x : ℝ) : ℝ :=
  α₁ * x ^ 4 - α₂ * x ^ 3 + ε * x - c

/-- Definitional equality for `quarticPotentialScalar`. -/
theorem quarticPotentialScalar_def (α₁ α₂ ε c : ℝ) :
    quarticPotentialScalar α₁ α₂ ε c = fun x ↦ α₁ * x ^ 4 - α₂ * x ^ 3 + ε * x - c := by
  unfold quarticPotentialScalar; rfl

/-- Pointwise evaluation of `quarticPotentialScalar`. -/
@[simp, grind =]
theorem quarticPotentialScalar_apply (α₁ α₂ ε c x : ℝ) :
    quarticPotentialScalar α₁ α₂ ε c x = α₁ * x ^ 4 - α₂ * x ^ 3 + ε * x - c := by
  unfold quarticPotentialScalar; rfl

/-- Quartic potential $V_{\epsilon,\alpha} : \mathbb{R} \to \mathbb{R}$ on `StateSpace 1`. -/
noncomputable def quarticPotential
    (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) (x : StateSpace 1) : ℝ :=
  quarticPotentialScalar (α 0) (α 1) (ε 0) c (x 0)

/-- Definitional equality for `quarticPotential`. -/
theorem quarticPotential_def (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) :
    quarticPotential ε α c =
      fun x : StateSpace 1 ↦ quarticPotentialScalar (α 0) (α 1) (ε 0) c (x 0) := by
  unfold quarticPotential; rfl

/-- Pointwise evaluation of `quarticPotential`. -/
@[simp, grind =]
theorem quarticPotential_apply
    (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) (x : StateSpace 1) :
    quarticPotential ε α c x = quarticPotentialScalar (α 0) (α 1) (ε 0) c (x 0) := by
  unfold quarticPotential; rfl

/-- Smoothness $V_{\epsilon,\alpha} \in C^\infty(\mathbb{R})$ of the quartic potential. -/
theorem contDiff_quarticPotential (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) :
    ContDiff ℝ ⊤ (quarticPotential ε α c) := by
  have hx : ContDiff ℝ ⊤ (fun x : StateSpace 1 ↦ x 0) := contDiff_coord0_stateSpace1
  have heq : quarticPotential ε α c =
      fun x : StateSpace 1 ↦ α 0 * (x 0) ^ 4 - α 1 * (x 0) ^ 3 + ε 0 * x 0 - c := rfl
  rw [heq]
  exact (((contDiff_const.mul (hx.pow 4)).sub (contDiff_const.mul (hx.pow 3))).add
    (contDiff_const.mul hx)).sub contDiff_const

/-- Scalar derivative $\partial_x V_{\epsilon,\alpha}(x) =
4\alpha^{(1)} x^3 - 3\alpha^{(2)} x^2 + \epsilon$. -/
theorem hasDerivAt_quarticPotentialScalar (α₁ α₂ ε c x : ℝ) :
    HasDerivAt (quarticPotentialScalar α₁ α₂ ε c) (4 * α₁ * x ^ 3 - 3 * α₂ * x ^ 2 + ε) x :=
  (((((hasDerivAt_pow 4 x).const_mul α₁).sub ((hasDerivAt_pow 3 x).const_mul α₂)).add
    ((hasDerivAt_id x).const_mul ε)).sub (hasDerivAt_const x c)).congr_deriv (by
    simp only [Nat.cast_ofNat]; ring)

/-- Gradient-driven Smoluchowski / Langevin drift
$F_{\epsilon,\alpha}(x) = -\nabla V_{\epsilon,\alpha}(x)$ on `StateSpace 1`. -/
noncomputable def quarticDrift
    (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) (x : StateSpace 1) : StateSpace 1 :=
  - eucGrad (quarticPotential ε α c) x

/-- Definitional equality for `quarticDrift`. -/
theorem quarticDrift_def (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) :
    quarticDrift ε α c = fun x : StateSpace 1 ↦ - eucGrad (quarticPotential ε α c) x := by
  unfold quarticDrift; rfl

/-- Coordinate formula
$F_{\epsilon,\alpha}(x)_0 = -(4\alpha^{(1)} x_0^3 - 3\alpha^{(2)} x_0^2 + \epsilon_0)$. -/
@[simp, grind =]
theorem quarticDrift_apply
    (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) (x : StateSpace 1) :
    (quarticDrift ε α c x) 0 = -(4 * α 0 * (x 0) ^ 3 - 3 * α 1 * (x 0) ^ 2 + ε 0) := by
  have hφ := hasDerivAt_quarticPotentialScalar (α 0) (α 1) (ε 0) c (x 0)
  have hx : DifferentiableAt ℝ (fun y : StateSpace 1 ↦ y 0) x :=
    ((contDiff_coord0_stateSpace1 (n := 1)).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hcomp : quarticPotential ε α c =
      fun y : StateSpace 1 ↦ quarticPotentialScalar (α 0) (α 1) (ε 0) c (y 0) := rfl
  rw [quarticDrift_def, PiLp.neg_apply, eucGrad_coord, hcomp,
    eucPartial_comp_scalar 0 hφ.differentiableAt hx, hφ.deriv,
    eucPartial_coord0_stateSpace1, mul_one]

end QuarticPotentialAndDrift

section StationaryDistribution

/-- Unnormalized Gibbs–Boltzmann weight
$\exp\!\bigl(-\frac{2}{\sigma^2} V_{\epsilon,\alpha}(x)\bigr)$. -/
noncomputable def quarticGibbsUnnorm
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) : StateSpace 1 → ℝ :=
  gibbsBoltzmannUnnorm (quarticPotential ε α c) σ

/-- Definitional equality for `quarticGibbsUnnorm`. -/
theorem quarticGibbsUnnorm_def
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) :
    quarticGibbsUnnorm σ ε α c = gibbsBoltzmannUnnorm (quarticPotential ε α c) σ := by
  unfold quarticGibbsUnnorm; rfl

/-- Pointwise evaluation of `quarticGibbsUnnorm`. -/
@[simp, grind =]
theorem quarticGibbsUnnorm_apply
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) (x : StateSpace 1) :
    quarticGibbsUnnorm σ ε α c x =
      Real.exp (- (2 / σ ^ 2) * quarticPotential ε α c x) := by
  unfold quarticGibbsUnnorm; rfl

/-- Partition function $Z_{\epsilon,\alpha} = \int_{\mathbb{R}}
\exp\!\bigl(-\frac{2}{\sigma^2} V_{\epsilon,\alpha}(x)\bigr)\,\mathrm{d}x$. -/
noncomputable def quarticPartitionFunction
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) : ℝ :=
  gibbsBoltzmannPartition (quarticPotential ε α c) σ

/-- Definitional equality for `quarticPartitionFunction`. -/
theorem quarticPartitionFunction_def
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) :
    quarticPartitionFunction σ ε α c = gibbsBoltzmannPartition (quarticPotential ε α c) σ := by
  unfold quarticPartitionFunction; rfl

/-- Stationary Gibbs–Boltzmann probability density
$\bar{p}_{\epsilon,\alpha}(x) = Z_{\epsilon,\alpha}^{-1}
\exp\!\bigl(-\frac{2}{\sigma^2} V_{\epsilon,\alpha}(x)\bigr)$. -/
noncomputable def quarticStationaryDensity
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) : StateSpace 1 → ℝ :=
  gibbsBoltzmannDensity (quarticPotential ε α c) σ

/-- Definitional equality for `quarticStationaryDensity`. -/
theorem quarticStationaryDensity_def
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) :
    quarticStationaryDensity σ ε α c = gibbsBoltzmannDensity (quarticPotential ε α c) σ := by
  unfold quarticStationaryDensity; rfl

/-- Pointwise evaluation of `quarticStationaryDensity`. -/
@[simp, grind =]
theorem quarticStationaryDensity_apply
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ) (x : StateSpace 1) :
    quarticStationaryDensity σ ε α c x =
      (quarticPartitionFunction σ ε α c)⁻¹ * quarticGibbsUnnorm σ ε α c x := by
  unfold quarticStationaryDensity quarticPartitionFunction quarticGibbsUnnorm; rfl

private lemma quarticPotentialScalar_ge_quadratic {α₁ α₂ ε c : ℝ} (hα₁ : 0 < α₁) :
    ∃ M : ℝ, ∀ t : ℝ, (α₁ / 2) * t ^ 2 - M ≤ quarticPotentialScalar α₁ α₂ ε c t := by
  let L : ℝ := α₁ / 2 + α₂ ^ 2 / (2 * α₁) + 1 / 2
  refine ⟨c + L ^ 2 / (2 * α₁) + ε ^ 2 / 2, fun t ↦ ?_⟩
  have hid : quarticPotentialScalar α₁ α₂ ε c t - ((α₁ / 2) * t ^ 2 -
      (c + L ^ 2 / (2 * α₁) + ε ^ 2 / 2)) = (α₁ / 2) * (t ^ 2 - (α₂ / α₁) * t) ^ 2 +
      (α₁ / 2) * (t ^ 2 - L / α₁) ^ 2 + (1 / 2 : ℝ) * (t + ε) ^ 2 := by
    dsimp only [quarticPotentialScalar, L]; field_simp [hα₁.ne']; ring
  nlinarith [sq_nonneg (t ^ 2 - (α₂ / α₁) * t), sq_nonneg (t ^ 2 - L / α₁), sq_nonneg (t + ε)]

/-- Existence of a shift constant $c \in \mathbb{R}$ making $V_{\epsilon,\alpha}(x) \ge 0$
for all $x \in \mathbb{R}$ when $\alpha^{(1)} > 0$. -/
theorem quarticPotential_nonneg_exists
    (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) :
    ∃ c : ℝ, ∀ x : StateSpace 1, 0 ≤ quarticPotential ε α c x := by
  obtain ⟨M, hM⟩ := quarticPotentialScalar_ge_quadratic (α₂ := α 1) (ε := ε 0) (c := 0) hα₀
  refine ⟨-M, fun x ↦ ?_⟩
  have ht := hM (x 0)
  simp only [quarticPotential_apply, quarticPotentialScalar_apply] at ht ⊢
  nlinarith [sq_nonneg (x 0)]

/-- Lebesgue integrability of the unnormalized Gibbs–Boltzmann weight for the confining quartic
potential whenever $\alpha^{(1)} > 0$ and $\sigma \ne 0$. -/
theorem integrable_quarticGibbsUnnorm
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) (c : ℝ) :
    Integrable (quarticGibbsUnnorm σ ε α c) volume := by
  obtain ⟨M, hM⟩ := quarticPotentialScalar_ge_quadratic (α₂ := α 1) (ε := ε 0) (c := c) hα₀
  have heq : (fun t : ℝ ↦ quarticGibbsUnnorm σ ε α c (fin1MeasEquiv.symm t)) = fun t : ℝ ↦
      Real.exp (- (2 / σ ^ 2) * quarticPotentialScalar (α 0) (α 1) (ε 0) c t) := by
    ext t; rw [quarticGibbsUnnorm_apply, quarticPotential_apply, fin1MeasEquiv_symm_coord]
  rw [← (measurePreserving_fin1MeasEquiv.symm.integrable_comp_emb
    fin1MeasEquiv.symm.measurableEmbedding), Function.comp_def, heq]
  have hdom : Integrable (fun t : ℝ ↦
      Real.exp ((2 / σ ^ 2) * M) * Real.exp (- (α 0 / σ ^ 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (div_pos hα₀ (sq_pos_of_ne_zero hσ))).const_mul _
  have hcont_pot : Continuous (quarticPotentialScalar (α 0) (α 1) (ε 0) c) := by
    rw [quarticPotentialScalar_def]; fun_prop
  refine hdom.mono' ((Real.continuous_exp.comp
      (continuous_const.mul hcont_pot)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left (hM t) (show 0 ≤ 2 / σ ^ 2 by positivity)
  have hlin : (2 / σ ^ 2) * M + - (α 0 / σ ^ 2) * t ^ 2 =
      - ((2 / σ ^ 2) * ((α 0 / 2) * t ^ 2 - M)) := by field_simp [hσ]; ring
  linarith

/-- Strict positivity $Z_{\epsilon,\alpha} > 0$ of the quartic partition function. -/
theorem quarticPartitionFunction_pos
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) (c : ℝ) :
    0 < quarticPartitionFunction σ ε α c :=
  gibbsBoltzmannPartition_pos ((contDiff_quarticPotential ε α c).continuous) σ
    (integrable_quarticGibbsUnnorm hσ ε hα₀ c)

/-- Total probability normalization
$\int_{\mathbb{R}} \bar{p}_{\epsilon,\alpha}(x)\,\mathrm{d}x = 1$. -/
theorem integral_quarticStationaryDensity_eq_one
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) (c : ℝ) :
    ∫ x, quarticStationaryDensity σ ε α c x = 1 :=
  integral_gibbsBoltzmannDensity_eq_one ((contDiff_quarticPotential ε α c).continuous) σ
    (integrable_quarticGibbsUnnorm hσ ε hα₀ c)

/-- Independence of the normalized stationary density $\bar{p}_{\epsilon,\alpha}$ from the
potential shift constant $c \in \mathbb{R}$. -/
theorem quarticStationaryDensity_indep_const
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0)
    (c₁ c₂ : ℝ) :
    quarticStationaryDensity σ ε α c₁ = quarticStationaryDensity σ ε α c₂ := by
  let a : ℝ := Real.exp ((2 / σ ^ 2) * (c₁ - c₂))
  have ha : a ≠ 0 := Real.exp_ne_zero _
  have hZ₂ : quarticPartitionFunction σ ε α c₂ ≠ 0 :=
    (quarticPartitionFunction_pos hσ ε hα₀ c₂).ne'
  have hg : ∀ x : StateSpace 1,
      quarticGibbsUnnorm σ ε α c₁ x = a * quarticGibbsUnnorm σ ε α c₂ x := fun x ↦ by
    rw [quarticGibbsUnnorm_apply, quarticGibbsUnnorm_apply, ← Real.exp_add]
    congr 1; simp only [quarticPotential_apply, quarticPotentialScalar_apply]; ring
  have hZ₁ : quarticPartitionFunction σ ε α c₁ = a * quarticPartitionFunction σ ε α c₂ := by
    simp_rw [quarticPartitionFunction_def, gibbsBoltzmannPartition_def, ← quarticGibbsUnnorm_def,
      hg, integral_const_mul]
  ext x
  rw [quarticStationaryDensity_apply, quarticStationaryDensity_apply, hZ₁, hg x]
  field_simp [ha, hZ₂]

/-- Pointwise Fokker–Planck stationarity
$\mathcal{L}^*_{\epsilon,\alpha}[\bar{p}_{\epsilon,\alpha}](x) = 0$ for the quartic Langevin
diffusion. -/
theorem fokkerPlanckOperator_quarticStationaryDensity_eq_zero
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c : ℝ)
    (x : StateSpace 1) :
    fokkerPlanckOperator (fun e a y ↦ quarticDrift e a c y) σ ε α
      (quarticStationaryDensity σ ε α c) x = 0 := by
  rw [fokkerPlanckOperator_def, quarticStationaryDensity_def]
  exact isotropicFokkerPlanckOp_gibbsBoltzmannDensity_eq_zero hσ
    ((contDiff_quarticPotential ε α c).of_le (by norm_num))

end StationaryDistribution

section SuccessObservable

/-- Gaussian-well success observable $S(x) = e^{-(x + 1/2)^2}$ peaking at the preferred homeostatic
state $x = -1/2$. -/
noncomputable def exampleSuccess (x : StateSpace 1) : ℝ :=
  Real.exp (- ((x 0 + 1 / 2) ^ 2))

/-- Definitional equality for `exampleSuccess`. -/
theorem exampleSuccess_def :
    exampleSuccess = fun x : StateSpace 1 ↦ Real.exp (- ((x 0 + 1 / 2) ^ 2)) := by
  unfold exampleSuccess; rfl

/-- Pointwise evaluation of `exampleSuccess`. -/
@[simp, grind =]
theorem exampleSuccess_apply (x : StateSpace 1) :
    exampleSuccess x = Real.exp (- ((x 0 + 1 / 2) ^ 2)) := by
  unfold exampleSuccess; rfl

/-- Strict positivity $S(x) > 0$ of `exampleSuccess`. -/
theorem exampleSuccess_pos (x : StateSpace 1) : 0 < exampleSuccess x :=
  Real.exp_pos _

/-- Upper bound $S(x) \le 1$ of `exampleSuccess`. -/
theorem exampleSuccess_le_one (x : StateSpace 1) : exampleSuccess x ≤ 1 := by
  rw [exampleSuccess_apply, Real.exp_le_one_iff]
  nlinarith [sq_nonneg (x 0 + 1 / 2)]

/-- Maximum value $S(-1/2) = 1$ at the preferred state $x_0 = -1/2$. -/
theorem exampleSuccess_at_neg_half {x : StateSpace 1} (hx : x 0 = -1 / 2) :
    exampleSuccess x = 1 := by
  simp only [exampleSuccess_apply, hx]
  have hzero : (-1 / 2 + 1 / 2 : ℝ) = 0 := by norm_num
  rw [hzero]; simp

/-- Smoothness $S \in C^\infty(\mathbb{R})$ of `exampleSuccess`. -/
theorem contDiff_exampleSuccess : ContDiff ℝ ⊤ exampleSuccess := by
  have hx : ContDiff ℝ ⊤ (fun x : StateSpace 1 ↦ x 0) := contDiff_coord0_stateSpace1
  have heq : exampleSuccess =
      fun x : StateSpace 1 ↦ Real.exp (- ((x 0 + 1 / 2) ^ 2)) := rfl
  rw [heq]
  exact Real.contDiff_exp.comp (((hx.add contDiff_const).pow 2).neg)

/-- Integrability of $x \mapsto S(x)\,\bar{p}_{\epsilon,\alpha}(x)$ against Lebesgue measure for
the quartic stationary density. -/
theorem integrable_exampleSuccess_mul_quarticStationaryDensity
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) (c : ℝ) :
    Integrable (fun x ↦ exampleSuccess x * quarticStationaryDensity σ ε α c x) volume := by
  have hZ := integrable_quarticGibbsUnnorm hσ ε hα₀ c
  have hpbar : Integrable (quarticStationaryDensity σ ε α c) volume := by
    rw [quarticStationaryDensity_def, gibbsBoltzmannDensity_def]
    exact hZ.const_mul _
  refine hpbar.mono'
    ((contDiff_exampleSuccess.continuous.mul
      ((contDiff_gibbsBoltzmannUnnorm (contDiff_quarticPotential ε α c) σ).continuous.const_mul
        _)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hp_nonneg : 0 ≤ quarticStationaryDensity σ ε α c x :=
    (gibbsBoltzmannDensity_pos ((contDiff_quarticPotential ε α c).continuous) σ hZ x).le
  rw [Real.norm_of_nonneg (mul_nonneg (exampleSuccess_pos x).le hp_nonneg)]
  exact mul_le_of_le_one_left hp_nonneg (exampleSuccess_le_one x)

end SuccessObservable

section SaddleNodeBifurcation

/-- First derivative $V'_{\epsilon,\alpha}(x) = 4\alpha^{(1)} x^3 - 3\alpha^{(2)} x^2 + \epsilon$
whose roots are the deterministic equilibria of \eqref{eq:gradientexample}. -/
def quarticDeriv (α₁ α₂ ε x : ℝ) : ℝ :=
  4 * α₁ * x ^ 3 - 3 * α₂ * x ^ 2 + ε

/-- Definitional equality for `quarticDeriv`. -/
theorem quarticDeriv_def (α₁ α₂ ε : ℝ) :
    quarticDeriv α₁ α₂ ε = fun x ↦ 4 * α₁ * x ^ 3 - 3 * α₂ * x ^ 2 + ε := by
  unfold quarticDeriv; rfl

/-- Pointwise evaluation of `quarticDeriv`. -/
@[simp, grind =]
theorem quarticDeriv_apply (α₁ α₂ ε x : ℝ) :
    quarticDeriv α₁ α₂ ε x = 4 * α₁ * x ^ 3 - 3 * α₂ * x ^ 2 + ε := by
  unfold quarticDeriv; rfl

/-- Second derivative $V''_{\epsilon,\alpha}(x) = 12\alpha^{(1)} x^2 - 6\alpha^{(2)} x$
determining linear stability of deterministic equilibria ($V'' > 0$ stable, $V'' < 0$ unstable). -/
def quarticSecondDeriv (α₁ α₂ x : ℝ) : ℝ :=
  12 * α₁ * x ^ 2 - 6 * α₂ * x

/-- Definitional equality for `quarticSecondDeriv`. -/
theorem quarticSecondDeriv_def (α₁ α₂ : ℝ) :
    quarticSecondDeriv α₁ α₂ = fun x ↦ 12 * α₁ * x ^ 2 - 6 * α₂ * x := by
  unfold quarticSecondDeriv; rfl

/-- Pointwise evaluation of `quarticSecondDeriv`. -/
@[simp, grind =]
theorem quarticSecondDeriv_apply (α₁ α₂ x : ℝ) :
    quarticSecondDeriv α₁ α₂ x = 12 * α₁ * x ^ 2 - 6 * α₂ * x := by
  unfold quarticSecondDeriv; rfl

/-- Exact saddle-node bifurcation threshold
$\epsilon_{\mathrm{sn}}(\alpha) = \frac{(\alpha^{(2)})^3}{4(\alpha^{(1)})^2}$ of the quartic
potential $V_{\epsilon,\alpha}$. -/
noncomputable def saddleNodeThreshold (α₁ α₂ : ℝ) : ℝ :=
  α₂ ^ 3 / (4 * α₁ ^ 2)

/-- Definitional equality for `saddleNodeThreshold`. -/
theorem saddleNodeThreshold_def (α₁ α₂ : ℝ) :
    saddleNodeThreshold α₁ α₂ = α₂ ^ 3 / (4 * α₁ ^ 2) := by
  unfold saddleNodeThreshold; rfl

/-- Pointwise evaluation of `saddleNodeThreshold`. -/
@[simp, grind =]
theorem saddleNodeThreshold_apply (α₁ α₂ : ℝ) :
    saddleNodeThreshold α₁ α₂ = α₂ ^ 3 / (4 * α₁ ^ 2) := by
  unfold saddleNodeThreshold; rfl

private lemma quarticDeriv_sub_threshold_identity {α₁ : ℝ} (hα₁ : α₁ ≠ 0) (α₂ ε x : ℝ) :
    quarticDeriv α₁ α₂ ε x - (ε - saddleNodeThreshold α₁ α₂) =
      (2 * α₁ * x - α₂) ^ 2 * (4 * α₁ * x + α₂) / (4 * α₁ ^ 2) := by
  simp only [quarticDeriv_apply, saddleNodeThreshold_apply]
  field_simp [hα₁]; ring

/-- Strict positivity $V'_{\epsilon,\alpha}(x) > 0$ on $[0, \infty)$ above the saddle-node
threshold $\epsilon > \epsilon_{\mathrm{sn}}(\alpha)$ when $\alpha^{(1)}, \alpha^{(2)} > 0$. -/
theorem quarticDeriv_pos_of_nonneg_of_gt_saddleNodeThreshold
    {α₁ α₂ ε : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : saddleNodeThreshold α₁ α₂ < ε)
    (x : ℝ) (hx : 0 ≤ x) :
    0 < quarticDeriv α₁ α₂ ε x := by
  have hid := quarticDeriv_sub_threshold_identity hα₁.ne' α₂ ε x
  have hrhs : 0 ≤ (2 * α₁ * x - α₂) ^ 2 * (4 * α₁ * x + α₂) / (4 * α₁ ^ 2) := by positivity
  linarith

private lemma quarticDeriv_at_local_min {α₁ : ℝ} (hα₁ : α₁ ≠ 0) (α₂ ε : ℝ) :
    quarticDeriv α₁ α₂ ε (α₂ / (2 * α₁)) = ε - saddleNodeThreshold α₁ α₂ := by
  have h := quarticDeriv_sub_threshold_identity hα₁ α₂ ε (α₂ / (2 * α₁))
  have hzero : 2 * α₁ * (α₂ / (2 * α₁)) - α₂ = 0 := by field_simp [hα₁]; ring
  rw [hzero] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div] at h
  linarith

private lemma quarticDeriv_strictMono_nonpos {α₁ α₂ : ℝ} (ε : ℝ) {y z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hyz : y < z) (hz : z ≤ 0) :
    quarticDeriv α₁ α₂ ε y < quarticDeriv α₁ α₂ ε z := by
  have hy : y < 0 := lt_of_lt_of_le hyz hz
  have hdiff : quarticDeriv α₁ α₂ ε z - quarticDeriv α₁ α₂ ε y =
      (z - y) * (4 * α₁ * (z ^ 2 + z * y + y ^ 2) + 3 * α₂ * (-(z + y))) := by
    simp only [quarticDeriv_apply]; ring
  have hzy : 0 < z - y := sub_pos.mpr hyz
  have hsq : 0 < z ^ 2 + z * y + y ^ 2 := by
    nlinarith [sq_nonneg z, sq_nonneg y, mul_nonneg_of_nonpos_of_nonpos hz hy.le]
  have hsum : 0 < -(z + y) := by linarith
  have hfac : 0 < 4 * α₁ * (z ^ 2 + z * y + y ^ 2) + 3 * α₂ * (-(z + y)) := by positivity
  linarith [mul_pos hzy hfac]

private lemma quarticDeriv_neg_at_neg_bound {α₁ α₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : 0 < ε) :
    quarticDeriv α₁ α₂ ε (-(1 + ε / (4 * α₁))) < 0 := by
  set R : ℝ := 1 + ε / (4 * α₁)
  have hR_gt_one : 1 < R := by linarith [div_pos hε (show 0 < 4 * α₁ by positivity)]
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
  simp only [quarticDeriv_apply]
  have hR3 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
  have h4R : ε < 4 * α₁ * R := by
    have hdiv : ε / (4 * α₁) * (4 * α₁) = ε := div_mul_cancel₀ ε (by positivity)
    dsimp only [R]; nlinarith
  have h4R3 : ε < 4 * α₁ * R ^ 3 := by nlinarith
  have h3R2 : 0 < 3 * α₂ * R ^ 2 := by positivity
  have hodd : (-R) ^ 3 = -(R ^ 3) := by ring
  have heven : (-R) ^ 2 = R ^ 2 := by ring
  rw [hodd, heven]; linarith

/-- **Unimodal regime ($\epsilon > \epsilon_{\mathrm{sn}}(\alpha)$)**: when $\alpha^{(1)} > 0$,
$\alpha^{(2)} > 0$, and $\epsilon > \frac{(\alpha^{(2)})^3}{4(\alpha^{(1)})^2}$, the quartic
potential $V_{\epsilon,\alpha}$ has a unique deterministic equilibrium $x_* \in \mathbb{R}$,
which satisfies $x_* < 0$ and is linearly stable ($V''_{\epsilon,\alpha}(x_*) > 0$). -/
theorem quartic_unique_equilibrium_of_gt_saddleNodeThreshold
    {α₁ α₂ ε : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : saddleNodeThreshold α₁ α₂ < ε) :
    (∃! x : ℝ, quarticDeriv α₁ α₂ ε x = 0) ∧
      (∀ x : ℝ, quarticDeriv α₁ α₂ ε x = 0 → x < 0 ∧ 0 < quarticSecondDeriv α₁ α₂ x) := by
  have hsn_pos : 0 < saddleNodeThreshold α₁ α₂ := by rw [saddleNodeThreshold_apply]; positivity
  have hε_pos : 0 < ε := lt_trans hsn_pos hε
  let R : ℝ := 1 + ε / (4 * α₁)
  have h_negR : quarticDeriv α₁ α₂ ε (-R) < 0 := quarticDeriv_neg_at_neg_bound hα₁ hα₂ hε_pos
  have h_zero : 0 < quarticDeriv α₁ α₂ ε 0 := by simp only [quarticDeriv_apply]; linarith
  have hcont : Continuous (quarticDeriv α₁ α₂ ε) := by rw [quarticDeriv_def]; fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc
    (show -R ≤ 0 by linarith [div_pos hε_pos (show 0 < 4 * α₁ by positivity)])
    hcont.continuousOn ⟨h_negR.le, h_zero.le⟩
  have hroot_neg : ∀ y : ℝ, quarticDeriv α₁ α₂ ε y = 0 → y < 0 := fun y hy ↦ by
    by_contra hy_nonneg; push Not at hy_nonneg
    linarith [quarticDeriv_pos_of_nonneg_of_gt_saddleNodeThreshold hα₁ hα₂ hε y hy_nonneg]
  have hx₀_neg : x₀ < 0 := hroot_neg x₀ hx₀_root
  refine ⟨⟨x₀, hx₀_root, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hy_neg : y < 0 := hroot_neg y hy
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · linarith [quarticDeriv_strictMono_nonpos ε hα₁ hα₂ hlt hx₀_neg.le]
    · rfl
    · linarith [quarticDeriv_strictMono_nonpos ε hα₁ hα₂ hgt hy_neg.le]
  · have hy_neg : y < 0 := hroot_neg y hy
    exact ⟨hy_neg, by simp only [quarticSecondDeriv_apply]; nlinarith [sq_pos_of_neg hy_neg]⟩

/-- **Bimodal regime ($0 < \epsilon < \epsilon_{\mathrm{sn}}(\alpha)$)**: when $\alpha^{(1)} > 0$,
$\alpha^{(2)} > 0$, and $0 < \epsilon < \frac{(\alpha^{(2)})^3}{4(\alpha^{(1)})^2}$, the quartic
potential $V_{\epsilon,\alpha}$ admits three distinct deterministic equilibria
$x_1 < 0 < x_2 < \frac{\alpha^{(2)}}{2\alpha^{(1)}} < x_3$, with $x_1, x_3$ linearly stable
($V'' > 0$) and $x_2$ linearly unstable ($V'' < 0$). -/
theorem quartic_three_equilibria_of_lt_saddleNodeThreshold
    {α₁ α₂ ε : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hε_pos : 0 < ε) (hε_lt : ε < saddleNodeThreshold α₁ α₂) :
    ∃ x₁ x₂ x₃ : ℝ,
      x₁ < 0 ∧
      0 < x₂ ∧ x₂ < α₂ / (2 * α₁) ∧
      α₂ / (2 * α₁) < x₃ ∧
      quarticDeriv α₁ α₂ ε x₁ = 0 ∧
      quarticDeriv α₁ α₂ ε x₂ = 0 ∧
      quarticDeriv α₁ α₂ ε x₃ = 0 ∧
      0 < quarticSecondDeriv α₁ α₂ x₁ ∧
      quarticSecondDeriv α₁ α₂ x₂ < 0 ∧
      0 < quarticSecondDeriv α₁ α₂ x₃ := by
  have hcont : Continuous (quarticDeriv α₁ α₂ ε) := by rw [quarticDeriv_def]; fun_prop
  have h_zero : 0 < quarticDeriv α₁ α₂ ε 0 := by simp only [quarticDeriv_apply]; linarith
  let xmid : ℝ := α₂ / (2 * α₁)
  have hxmid_pos : 0 < xmid := div_pos hα₂ (by positivity)
  have h_mid : quarticDeriv α₁ α₂ ε xmid < 0 := by
    dsimp only [xmid]; rw [quarticDeriv_at_local_min hα₁.ne' α₂ ε]; linarith
  let R₁ : ℝ := 1 + ε / (4 * α₁)
  have h_negR₁ : quarticDeriv α₁ α₂ ε (-R₁) < 0 := quarticDeriv_neg_at_neg_bound hα₁ hα₂ hε_pos
  obtain ⟨x₁, hx₁_mem, hx₁_root⟩ := intermediate_value_Icc
    (show -R₁ ≤ 0 by linarith [div_pos hε_pos (show 0 < 4 * α₁ by positivity)])
    hcont.continuousOn ⟨h_negR₁.le, h_zero.le⟩
  have hx₁_lt_zero : x₁ < 0 := lt_of_le_of_ne hx₁_mem.2 fun h ↦ by rw [h] at hx₁_root; linarith
  obtain ⟨x₂, hx₂_mem, hx₂_root⟩ :=
    intermediate_value_Icc' hxmid_pos.le hcont.continuousOn ⟨h_mid.le, h_zero.le⟩
  have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_mem.1 fun h ↦ by rw [← h] at hx₂_root; linarith
  have hx₂_lt_mid : x₂ < xmid := lt_of_le_of_ne hx₂_mem.2 fun h ↦ by rw [h] at hx₂_root; linarith
  let R₃ : ℝ := 1 + (3 * α₂) / (4 * α₁)
  have hdiv3 : (3 * α₂) / (4 * α₁) * (4 * α₁) = 3 * α₂ := div_mul_cancel₀ _ (by positivity)
  have hR₃_gt_mid : xmid < R₃ := by
    have hdiv1 : α₂ / (2 * α₁) * (4 * α₁) = 2 * α₂ := by field_simp [hα₁.ne']; ring
    dsimp only [xmid, R₃]; nlinarith
  have hR₃_pos : 0 < R₃ := hxmid_pos.trans hR₃_gt_mid
  have h_posR₃ : 0 < quarticDeriv α₁ α₂ ε R₃ := by
    simp only [quarticDeriv_apply]
    have hlin : 3 * α₂ < 4 * α₁ * R₃ := by dsimp only [R₃]; nlinarith
    have hterm : 0 < R₃ ^ 2 * (4 * α₁ * R₃ - 3 * α₂) := by positivity
    nlinarith
  obtain ⟨x₃, hx₃_mem, hx₃_root⟩ :=
    intermediate_value_Icc hR₃_gt_mid.le hcont.continuousOn ⟨h_mid.le, h_posR₃.le⟩
  have hx₃_gt_mid : xmid < x₃ := lt_of_le_of_ne hx₃_mem.1 fun h ↦ by rw [← h] at hx₃_root; linarith
  have h2α_eq : 2 * α₁ * xmid = α₂ := mul_div_cancel₀ α₂ (by positivity)
  simp only [quarticSecondDeriv_apply]
  exact ⟨x₁, x₂, x₃, hx₁_lt_zero, hx₂_pos, hx₂_lt_mid, hx₃_gt_mid,
    hx₁_root, hx₂_root, hx₃_root, by nlinarith [sq_pos_of_neg hx₁_lt_zero],
    by nlinarith [mul_lt_mul_of_pos_left hx₂_lt_mid (show 0 < 2 * α₁ by positivity)],
    by nlinarith [mul_lt_mul_of_pos_left hx₃_gt_mid (show 0 < 2 * α₁ by positivity)]⟩

/-- **Counterexample to `\label{def:ebifur}` (`resilience.tex`, line 416)**:
The compiled formula writes $\epsilon_b(\alpha) = \frac{(\alpha^{(2)})^3}{2(\alpha^{(1)})^2}$
for $\alpha \in [0.5, 1] \times [1, 2]$ and $\epsilon \in [0, 2]$ (`resilience.tex`, line 410),
and states that the quartic potential has two stable equilibria for $\epsilon < \epsilon_b$.
At the Figure 1 baseline $\alpha^{(1)} = 0.56$, $\alpha^{(2)} = 1.12$, and $\epsilon = 1.2$
(strictly inside $[0.5, 1] \times [1, 2] \times [0, 2]$), we have
$\epsilon = 1.2 < 2.24 = \frac{(\alpha^{(2)})^3}{2(\alpha^{(1)})^2}$, yet
$\epsilon > 1.12 = \epsilon_{\mathrm{sn}}(\alpha)$ so $V'_{\epsilon,\alpha}(x) > 0$ for all
$x \ge 0$ and $V_{\epsilon,\alpha}$ admits only a single equilibrium (with $x < 0$), not two. -/
theorem errata_def_ebifur_counterexample :
    let α₁ : ℝ := 0.56
    let α₂ : ℝ := 1.12
    let ε : ℝ := 1.2
    (0.5 ≤ α₁ ∧ α₁ ≤ 1) ∧ (1 ≤ α₂ ∧ α₂ ≤ 2) ∧ (0 ≤ ε ∧ ε ≤ 2) ∧
      ε < α₂ ^ 3 / (2 * α₁ ^ 2) ∧
      (∀ x : ℝ, 0 ≤ x → 0 < quarticDeriv α₁ α₂ ε x) ∧
      (∃! x : ℝ, quarticDeriv α₁ α₂ ε x = 0) := by
  intro α₁ α₂ ε
  have hgt : saddleNodeThreshold 0.56 1.12 < 1.2 := by
    norm_num [saddleNodeThreshold_apply]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num [α₁, α₂, ε],
    quarticDeriv_pos_of_nonneg_of_gt_saddleNodeThreshold (by norm_num) (by norm_num) hgt,
    (quartic_unique_equilibrium_of_gt_saddleNodeThreshold (by norm_num) (by norm_num) hgt).1⟩

/-- Verification of the three operating regimes in Figure 1 (`\label{fig:example}`, line 424)
with $\epsilon_0 = 1.2$, $\epsilon_1 = 0.8$, $\alpha_0 = (0.56, 1.12)$, and
$\alpha_1 = (0.63, 1.07)$:
- Unperturbed $(\epsilon_0, \alpha_0)$ is unimodal:
  $\epsilon_{\mathrm{sn}}(\alpha_0) = 1.12 < 1.2 = \epsilon_0$.
- Perturbed unadapted $(\epsilon_1, \alpha_0)$ is bimodal:
  $\epsilon_1 = 0.8 < 1.12 = \epsilon_{\mathrm{sn}}(\alpha_0)$.
- Perturbed adapted $(\epsilon_1, \alpha_1)$ reverts to unimodal:
  $\epsilon_{\mathrm{sn}}(\alpha_1) < 0.8 = \epsilon_1$. -/
theorem figure1_regime_thresholds :
    saddleNodeThreshold 0.56 1.12 < 1.2 ∧
      0.8 < saddleNodeThreshold 0.56 1.12 ∧
      saddleNodeThreshold 0.63 1.07 < 0.8 := by
  simp only [saddleNodeThreshold_apply]
  norm_num

/-- Coordinate-line derivative of the stationary density $\bar{p}_{\epsilon,\alpha}$:
$\partial_t \bar{p}_{\epsilon,\alpha}(t) =
-\frac{2}{\sigma^2} V'_{\epsilon,\alpha}(t)\,\bar{p}_{\epsilon,\alpha}(t)$
(`resilience.tex`, line 414). -/
theorem hasDerivAt_quarticStationaryDensity
    (σ : ℝ) (ε : StressorSpace 1) (α : AdaptationSpace 2) (c x₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ quarticStationaryDensity σ ε α c (WithLp.toLp 2 (fun _ ↦ t)))
      (-(2 / σ ^ 2) * quarticDeriv (α 0) (α 1) (ε 0) x₀ *
        quarticStationaryDensity σ ε α c (WithLp.toLp 2 (fun _ ↦ x₀))) x₀ := by
  have hpot : HasDerivAt (quarticPotentialScalar (α 0) (α 1) (ε 0) c)
      (quarticDeriv (α 0) (α 1) (ε 0) x₀) x₀ := by
    simpa [quarticDeriv_apply] using
      hasDerivAt_quarticPotentialScalar (α 0) (α 1) (ε 0) c x₀
  have hexp := (hpot.const_mul (-(2 / σ ^ 2))).exp
  have hfun : (fun t : ℝ ↦ quarticStationaryDensity σ ε α c (WithLp.toLp 2 (fun _ ↦ t))) =
      fun t : ℝ ↦ (quarticPartitionFunction σ ε α c)⁻¹ *
        Real.exp (-(2 / σ ^ 2) * quarticPotentialScalar (α 0) (α 1) (ε 0) c t) := by
    ext t; simp [quarticStationaryDensity_apply]
  rw [hfun]
  refine (hexp.const_mul _).congr_deriv ?_
  simp only [quarticStationaryDensity_apply, quarticGibbsUnnorm_apply, quarticPotential_apply]
  ring

/-- Critical points of the stationary density $\bar{p}_{\epsilon,\alpha}$ correspond exactly to
roots of $V'_{\epsilon,\alpha}$ when $\sigma \ne 0$ and $\alpha^{(1)} > 0$
(`resilience.tex`, line 414). -/
theorem quarticStationaryDensity_critical_iff
    {σ : ℝ} (hσ : σ ≠ 0) (ε : StressorSpace 1) {α : AdaptationSpace 2} (hα₀ : 0 < α 0) (c : ℝ)
    {d x₀ : ℝ}
    (hd : HasDerivAt
      (fun t : ℝ ↦ quarticStationaryDensity σ ε α c (WithLp.toLp 2 (fun _ ↦ t))) d x₀) :
    d = 0 ↔ quarticDeriv (α 0) (α 1) (ε 0) x₀ = 0 := by
  rw [hd.unique (hasDerivAt_quarticStationaryDensity σ ε α c x₀)]
  have hZ : 0 < quarticPartitionFunction σ ε α c := quarticPartitionFunction_pos hσ ε hα₀ c
  have hp : quarticStationaryDensity σ ε α c (WithLp.toLp 2 (fun _ ↦ x₀)) ≠ 0 := by
    rw [quarticStationaryDensity_apply, quarticGibbsUnnorm_apply]
    exact mul_ne_zero (inv_ne_zero hZ.ne') (Real.exp_ne_zero _)
  have hc : -(2 / σ ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero two_ne_zero (pow_ne_zero 2 hσ))
  simp only [mul_eq_zero, hc, hp, false_or, or_false]

end SaddleNodeBifurcation

section VarianceResilience

/-- Stationary mean state
$\bar{x}_{\epsilon,\alpha} = \int_{\mathbb{R}} x\,\bar{p}_{\epsilon,\alpha}(x)\,\mathrm{d}x$
on `StateSpace 1` (Section 4.1, line 508). -/
noncomputable def stationaryMean1D (pbar : StateSpace 1 → ℝ) : ℝ :=
  stationaryMean pbar (fun x ↦ x 0)

/-- Definitional equality for `stationaryMean1D`. -/
theorem stationaryMean1D_def (pbar : StateSpace 1 → ℝ) :
    stationaryMean1D pbar = stationaryMean pbar (fun x ↦ x 0) := by
  unfold stationaryMean1D; rfl

/-- Pointwise evaluation of `stationaryMean1D`. -/
@[simp, grind =]
theorem stationaryMean1D_apply (pbar : StateSpace 1 → ℝ) :
    stationaryMean1D pbar = ∫ x : StateSpace 1, x 0 * pbar x := by
  unfold stationaryMean1D; rw [stationaryMean_apply]

/-- Stationary variance $\mathrm{Var}_{\bar{p}_{\epsilon,\alpha}}(X) =
\int_{\mathbb{R}} (x - \bar{x}_{\epsilon,\alpha})^2 \bar{p}_{\epsilon,\alpha}(x)\,\mathrm{d}x$
on `StateSpace 1` (`\label{def:Rvar}`, line 508). -/
noncomputable def stationaryVariance1D (pbar : StateSpace 1 → ℝ) : ℝ :=
  stationaryMean pbar (fun x ↦ (x 0 - stationaryMean1D pbar) ^ 2)

/-- Definitional equality for `stationaryVariance1D`. -/
theorem stationaryVariance1D_def (pbar : StateSpace 1 → ℝ) :
    stationaryVariance1D pbar =
      stationaryMean pbar (fun x ↦ (x 0 - stationaryMean1D pbar) ^ 2) := by
  unfold stationaryVariance1D; rfl

/-- Pointwise evaluation of `stationaryVariance1D`. -/
@[simp, grind =]
theorem stationaryVariance1D_apply (pbar : StateSpace 1 → ℝ) :
    stationaryVariance1D pbar = ∫ x : StateSpace 1, (x 0 - stationaryMean1D pbar) ^ 2 * pbar x := by
  unfold stationaryVariance1D; rw [stationaryMean_apply]

/-- Nonnegativity $\mathrm{Var}_{\bar{p}}(X) \ge 0$ of the stationary variance when $\bar{p} \ge
0$. -/
theorem stationaryVariance1D_nonneg {pbar : StateSpace 1 → ℝ} (hpbar : ∀ x, 0 ≤ pbar x) :
    0 ≤ stationaryVariance1D pbar := by
  rw [stationaryVariance1D_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpbar x)

/-- Parallel-axis identity $\mathrm{Var}_{\bar{p}}(X) = \mathbb{E}_{\bar{p}}[X^2] - \bar{x}^2$
for a normalized stationary density $\int \bar{p}(x)\,\mathrm{d}x = 1$. -/
theorem stationaryVariance1D_eq_sub_sq {pbar : StateSpace 1 → ℝ}
    (hpbar_int : Integrable pbar volume)
    (hx_int : Integrable (fun x : StateSpace 1 ↦ x 0 * pbar x) volume)
    (hx2_int : Integrable (fun x : StateSpace 1 ↦ (x 0) ^ 2 * pbar x) volume)
    (hpbar_one : ∫ x, pbar x = 1) :
    stationaryVariance1D pbar =
      stationaryMean pbar (fun x ↦ (x 0) ^ 2) - (stationaryMean1D pbar) ^ 2 := by
  set μ : ℝ := stationaryMean1D pbar
  have hμ : ∫ x : StateSpace 1, x 0 * pbar x = μ := by simp [μ, stationaryMean1D_apply]
  have hexp : (fun x : StateSpace 1 ↦ (x 0 - μ) ^ 2 * pbar x) =
      fun x ↦ ((x 0) ^ 2 * pbar x - 2 * μ * (x 0 * pbar x)) + μ ^ 2 * pbar x := by
    ext x; ring
  rw [stationaryVariance1D_apply, hexp,
    integral_add (f := fun x ↦ (x 0) ^ 2 * pbar x - 2 * μ * (x 0 * pbar x))
      (g := fun x ↦ μ ^ 2 * pbar x)
      (hx2_int.sub (hx_int.const_mul (2 * μ))) (hpbar_int.const_mul (μ ^ 2)),
    integral_sub (f := fun x ↦ (x 0) ^ 2 * pbar x) (g := fun x ↦ 2 * μ * (x 0 * pbar x))
      hx2_int (hx_int.const_mul (2 * μ)),
    integral_const_mul, integral_const_mul, hμ, hpbar_one, stationaryMean_apply]
  ring

/-- Equivalence between variance-based resilience $R^{\mathrm{Var}}_\tau$ and
adaptation resilience $R_\tau$ evaluated on negated stationary variances
$-\mathrm{Var}_{\bar{p}_{\epsilon_0,\alpha_0}}(X)$,
$-\mathrm{Var}_{\bar{p}_{\epsilon_1,\alpha_1}}(X)$, and $-\mathrm{Var}(X(\tau))$
(Section 4.1, lines 505–508). -/
theorem varianceResilience_eq_stationaryVariance1D_resilienceAdaptation
    (pbar00 pbar11 : StateSpace 1 → ℝ) (varTau : ℝ) :
    varianceResilience (stationaryVariance1D pbar00) (stationaryVariance1D pbar11) varTau =
      resilienceAdaptation (-stationaryVariance1D pbar00)
        (-stationaryVariance1D pbar11) (-varTau) :=
  varianceResilience_eq_resilienceAdaptation_neg
    (stationaryVariance1D pbar00) (stationaryVariance1D pbar11) varTau

end VarianceResilience

end Papers.arxiv_2307_06974
