module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Xu, Jialin Zheng, Guannan Qu, "A
   Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for Decentralized
   Inverter-based Voltage Control", arXiv:2312.04371 (v1), https://arxiv.org/abs/2312.04371v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Boltzmann-Gibbs Tilted Measures, MASAC-SNA Objectives, and KL Perturbation Bounds

This module formalizes the analytical core of the Multi-Agent Soft Actor-Critic algorithm under
the Scalable Network-Aware (SNA) framework from Section IV-B, Section IV-C, and the Appendix of
Han Xu, Jialin Zheng, and Guannan Qu, *"A Scalable Network-Aware Multi-Agent Reinforcement
Learning Framework for Decentralized Inverter-based Voltage Control"* (`arXiv:2312.04371`), in
standard Lean axioms.

Specifically, we formalize:
1. **Squashed Gaussian actor reparameterization and soft critic/actor training objectives**:
   the coordinatewise hyperbolic-tangent reparameterization map and scalar voltage-reference
   specialization, the spherical Gaussian noise law $\mathcal{N}(0, I_d)$ and induced pushforward
   policy distribution supported strictly inside $(-1, 1)^d$, Polyak soft target updates, the soft
   Bellman critic target and mean-squared critic loss, and the local and replay-buffer SNA soft
   actor objectives expressed via `MeasureTheory.llr`.
2. **Boltzmann-Gibbs tilted measures, partition functions, and KL-divergence reformulation**:
   the partition function $Z(f) = \int \exp(f(a))\,d\nu(a)$, the normalized Boltzmann-Gibbs
   distribution `MeasureTheory.Measure.tilted ν f`, automatic integrability for measurable
   potentials bounded above on finite base measures, and the exact identity rewriting the soft
   actor objective as Kullback-Leibler divergence `InformationTheory.klDiv` against the
   temperature-scaled Gibbs distribution up to the policy-independent log-partition constant.
3. **Oscillation-based log-partition ratio and KL-divergence perturbation bounds**:
   multiplicative partition-function ratio bounds under uniform potential-difference oscillation,
   pointwise and integrated log-ratio bounds, single-step and two-step Gibbs KL-divergence
   perturbation theorems (via an intermediate potential $\overline{f}$), bounded-measurable
   specializations on finite base measures requiring zero manual integrability hypotheses, and
   the Jensen expectation wrapper over an arbitrary replay-buffer probability measure.

## Main declarations

* `Papers.arxiv_2312_04371.squashedGaussianMap` / `squashedGaussianScalar`: squashed Gaussian
  reparameterization $\tanh(\mu + \sigma \odot \epsilon)$ on `Fin d → ℝ` and on `ℝ`.
* `Papers.arxiv_2312_04371.stdNormalVecMeasure` / `squashedGaussianLaw`: spherical Gaussian
  noise measure $\mathcal{N}(0, I_d)$ and pushforward squashed Gaussian action law.
* `Papers.arxiv_2312_04371.softTargetUpdate`: Polyak target update
  $\tau \theta + (1 - \tau)\overline{\theta}$.
* `Papers.arxiv_2312_04371.sacCriticTarget` / `sacCriticLoss`: soft Bellman critic target and
  mean-squared critic regression objective.
* `Papers.arxiv_2312_04371.snaActorPointObjective` / `snaActorObjective`: per-observation and
  replay-buffer SNA soft actor objectives.
* `Papers.arxiv_2312_04371.partitionFunction` / `gibbsDistribution` / `gibbsKLReal`:
  partition function $Z(f)$, Boltzmann-Gibbs tilted measure $\nu.\mathrm{tilted}(f)$, and
  real-valued Kullback-Leibler divergence $D_{\mathrm{KL}}(\mu \Vert e^f \nu / Z(f))$.
* `Papers.arxiv_2312_04371.gibbsKLReal_eq` / `snaActorPointObjective_eq_gibbsKLReal`: exact
  decomposition of Gibbs KL divergence and equivalence with the soft actor objective.
* `Papers.arxiv_2312_04371.abs_gibbsKLReal_sub_le` / `abs_gibbsKLReal_sub_le_two_step` /
  `abs_gibbsKLReal_sub_le_two_step_of_bounded`: single-step and two-step oscillation bounds for
  Gibbs KL divergences.
* `Papers.arxiv_2312_04371.abs_integral_sub_integral_le` / `abs_expectedGibbsKL_sub_le`:
  Jensen expectation perturbation bounds over replay-buffer observation distributions.

## Source correspondence

* Section IV-B, Eqs. (9)–(10): `squashedGaussianMap`, `squashedGaussianScalar`,
  `stdNormalVecMeasure`, `squashedGaussianLaw`, `squashedGaussianScalarLaw`,
  `ae_squashedGaussianLaw_mem_Ioo`.
* Section IV-B, line 344 (Polyak target network update): `softTargetUpdate`,
  `norm_softTargetUpdate_le`.
* Section IV-B, Eqs. (11)–(12):
  `sacCriticTarget`, `sacCriticLoss`, `sacCriticLoss_nonneg`, `sacCriticLoss_eq_zero_iff`.
* Section IV-B, Eq. (13): `snaActorPointObjective`,
  `snaActorObjective`.
* Section IV-C, Eqs. (14)–(16): `partitionFunction`, `gibbsDistribution`, `gibbsKLReal`,
  `expectedGibbsKL`, `gibbsKLReal_eq`, `snaActorPointObjective_eq_gibbsKLReal`.
* Appendix, Eqs. (21)–(24) and Jensen step in
  Proposition 2:
  `partitionFunction_ge_exp_mul`, `partitionFunction_le_exp_mul`,
  `abs_log_exp_sub_mul_partitionFunction_div_le`,
  `abs_integral_sub_add_log_partitionFunction_le`, `gibbsKLReal_sub_eq_neg_integral_two_step`,
  `abs_gibbsKLReal_sub_le`, `abs_gibbsKLReal_sub_le_two_step`,
  `abs_gibbsKLReal_sub_le_two_step_of_bounded`, `abs_integral_sub_integral_le`,
  `abs_expectedGibbsKL_sub_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_04371

noncomputable section

/-! ### Squashed Gaussian Actor Reparameterization -/

/-- Continuity of the real hyperbolic tangent function $\tanh : \mathbb{R} \to \mathbb{R}$. -/
private lemma continuous_real_tanh : Continuous Real.tanh := by
  have h_eq : Real.tanh = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) /
      (Real.exp x + Real.exp (-x)) := funext Real.tanh_eq
  rw [h_eq]
  refine Continuous.div ?_ ?_ (fun x ↦ by positivity)
  · exact Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)
  · exact Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)

/-- Coordinatewise squashed Gaussian reparameterization map
$\epsilon \mapsto (\tanh(\mu_k + \sigma_k \epsilon_k))_{k < d}$ into $(-1, 1)^d$. -/
def squashedGaussianMap {d : ℕ} (μ σ ε : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ Real.tanh (μ k + σ k * ε k)

/-- Explicit unfolding of `squashedGaussianMap`. -/
lemma squashedGaussianMap_def {d : ℕ} (μ σ ε : Fin d → ℝ) :
    squashedGaussianMap μ σ ε = fun k ↦ Real.tanh (μ k + σ k * ε k) := by rfl

/-- Coordinatewise evaluation of `squashedGaussianMap`. -/
@[simp, grind =] lemma squashedGaussianMap_apply {d : ℕ} (μ σ ε : Fin d → ℝ) (k : Fin d) :
    squashedGaussianMap μ σ ε k = Real.tanh (μ k + σ k * ε k) := by rfl

/-- Evaluating `squashedGaussianMap` at zero noise yields $\tanh(\mu_k)$ in each coordinate. -/
lemma squashedGaussianMap_zero_noise {d : ℕ} (μ σ : Fin d → ℝ) (k : Fin d) :
    squashedGaussianMap μ σ 0 k = Real.tanh (μ k) := by simp [squashedGaussianMap]

/-- Evaluating `squashedGaussianMap` at zero scale yields $\tanh(\mu_k)$ in each coordinate. -/
lemma squashedGaussianMap_zero_scale {d : ℕ} (μ ε : Fin d → ℝ) (k : Fin d) :
    squashedGaussianMap μ 0 ε k = Real.tanh (μ k) := by simp [squashedGaussianMap]

/-- Every coordinate of `squashedGaussianMap` has absolute value strictly less than $1$. -/
lemma abs_squashedGaussianMap_lt_one {d : ℕ} (μ σ ε : Fin d → ℝ) (k : Fin d) :
    |squashedGaussianMap μ σ ε k| < 1 :=
  Real.abs_tanh_lt_one (μ k + σ k * ε k)

/-- Every coordinate of `squashedGaussianMap` lies strictly inside $(-1, 1)$. -/
lemma squashedGaussianMap_mem_Ioo {d : ℕ} (μ σ ε : Fin d → ℝ) (k : Fin d) :
    squashedGaussianMap μ σ ε k ∈ Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- `squashedGaussianMap` maps every noise vector into the open unit hypercube $(-1, 1)^d$. -/
lemma squashedGaussianMap_mem_pi_Ioo {d : ℕ} (μ σ ε : Fin d → ℝ) :
    squashedGaussianMap μ σ ε ∈ Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1) :=
  fun k _ ↦ squashedGaussianMap_mem_Ioo μ σ ε k

/-- Continuity of `squashedGaussianMap` with respect to the noise vector $\epsilon$. -/
lemma continuous_squashedGaussianMap {d : ℕ} (μ σ : Fin d → ℝ) :
    Continuous (squashedGaussianMap μ σ) :=
  continuous_pi fun k ↦
    continuous_real_tanh.comp (continuous_const.add (continuous_const.mul (continuous_apply k)))

/-- Measurability of `squashedGaussianMap` with respect to the noise vector $\epsilon$. -/
@[fun_prop] lemma measurable_squashedGaussianMap {d : ℕ} (μ σ : Fin d → ℝ) :
    Measurable (squashedGaussianMap μ σ) :=
  (continuous_squashedGaussianMap μ σ).measurable

/-- Scalar squashed Gaussian reparameterization $\epsilon \mapsto \tanh(\mu + \sigma \epsilon)$
modeling one-dimensional inverter voltage-reference actions. -/
def squashedGaussianScalar (μ σ ε : ℝ) : ℝ := Real.tanh (μ + σ * ε)

/-- Explicit unfolding of `squashedGaussianScalar`. -/
lemma squashedGaussianScalar_def (μ σ ε : ℝ) :
    squashedGaussianScalar μ σ ε = Real.tanh (μ + σ * ε) := by rfl

/-- Evaluating `squashedGaussianScalar` at zero noise yields $\tanh(\mu)$. -/
@[simp, grind =] lemma squashedGaussianScalar_zero_noise (μ σ : ℝ) :
    squashedGaussianScalar μ σ 0 = Real.tanh μ := by simp [squashedGaussianScalar]

/-- Evaluating `squashedGaussianScalar` at zero scale yields $\tanh(\mu)$. -/
@[simp, grind =] lemma squashedGaussianScalar_zero_scale (μ ε : ℝ) :
    squashedGaussianScalar μ 0 ε = Real.tanh μ := by simp [squashedGaussianScalar]

/-- In dimension $d = 1$, `squashedGaussianMap` agrees with `squashedGaussianScalar` at $0$. -/
lemma squashedGaussianMap_one_zero (μ σ ε : Fin 1 → ℝ) :
    squashedGaussianMap μ σ ε 0 = squashedGaussianScalar (μ 0) (σ 0) (ε 0) := by rfl

/-- The scalar squashed Gaussian action has absolute value strictly less than $1$. -/
lemma abs_squashedGaussianScalar_lt_one (μ σ ε : ℝ) :
    |squashedGaussianScalar μ σ ε| < 1 :=
  Real.abs_tanh_lt_one (μ + σ * ε)

/-- The scalar squashed Gaussian action lies strictly inside $(-1, 1)$. -/
lemma squashedGaussianScalar_mem_Ioo (μ σ ε : ℝ) :
    squashedGaussianScalar μ σ ε ∈ Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Continuity of `squashedGaussianScalar` in the noise variable $\epsilon$. -/
lemma continuous_squashedGaussianScalar (μ σ : ℝ) : Continuous (squashedGaussianScalar μ σ) :=
  continuous_real_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))

/-- Measurability of `squashedGaussianScalar` in the noise variable $\epsilon$. -/
@[fun_prop] lemma measurable_squashedGaussianScalar (μ σ : ℝ) :
    Measurable (squashedGaussianScalar μ σ) :=
  (continuous_squashedGaussianScalar μ σ).measurable

/-- Standard spherical Gaussian noise distribution $\mathcal{N}(0, I_d)$ on $\mathbb{R}^d$. -/
def stdNormalVecMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)

/-- Explicit unfolding of `stdNormalVecMeasure`. -/
lemma stdNormalVecMeasure_def (d : ℕ) :
    stdNormalVecMeasure d = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by rfl

/-- The spherical Gaussian noise distribution $\mathcal{N}(0, I_d)$ is a probability measure. -/
instance instIsProbabilityMeasureStdNormalVecMeasure (d : ℕ) :
    IsProbabilityMeasure (stdNormalVecMeasure d) := by
  unfold stdNormalVecMeasure; infer_instance

/-- Pushforward squashed Gaussian policy distribution on $\mathbb{R}^d$. -/
def squashedGaussianLaw {d : ℕ} (μ σ : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  (stdNormalVecMeasure d).map (squashedGaussianMap μ σ)

/-- Explicit unfolding of `squashedGaussianLaw`. -/
lemma squashedGaussianLaw_def {d : ℕ} (μ σ : Fin d → ℝ) :
    squashedGaussianLaw μ σ = (stdNormalVecMeasure d).map (squashedGaussianMap μ σ) := by rfl

/-- The squashed Gaussian policy law on $\mathbb{R}^d$ is a probability measure. -/
instance instIsProbabilityMeasureSquashedGaussianLaw {d : ℕ} (μ σ : Fin d → ℝ) :
    IsProbabilityMeasure (squashedGaussianLaw μ σ) := by
  unfold squashedGaussianLaw; infer_instance

/-- Reparameterization identity rewriting expectation under `squashedGaussianLaw μ σ` as an
expectation over standard Gaussian noise $\epsilon \sim \mathcal{N}(0, I_d)$. -/
lemma integral_squashedGaussianLaw {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ σ : Fin d → ℝ) {h : (Fin d → ℝ) → E}
    (hh : AEStronglyMeasurable h (squashedGaussianLaw μ σ)) :
    ∫ a, h a ∂(squashedGaussianLaw μ σ) =
      ∫ ε, h (squashedGaussianMap μ σ ε) ∂(stdNormalVecMeasure d) :=
  integral_map (measurable_squashedGaussianMap μ σ).aemeasurable hh

/-- `squashedGaussianLaw` assigns full probability $1$ to the open unit hypercube $(-1, 1)^d$. -/
@[simp, grind =] lemma squashedGaussianLaw_pi_Ioo {d : ℕ} (μ σ : Fin d → ℝ) :
    squashedGaussianLaw μ σ (Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1)) = 1 := by
  have hs : MeasurableSet (Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [squashedGaussianLaw, Measure.map_apply (measurable_squashedGaussianMap μ σ) hs]
  have hpre : squashedGaussianMap μ σ ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1) = Set.univ :=
    Set.eq_univ_of_forall fun ε ↦ squashedGaussianMap_mem_pi_Ioo μ σ ε
  rw [hpre, measure_univ]

/-- `squashedGaussianLaw` assigns measure zero outside the open unit hypercube $(-1, 1)^d$. -/
@[simp, grind =] lemma squashedGaussianLaw_compl_pi_Ioo {d : ℕ} (μ σ : Fin d → ℝ) :
    squashedGaussianLaw μ σ (Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1))ᶜ = 0 := by
  have hs : MeasurableSet (Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [prob_compl_eq_one_sub hs, squashedGaussianLaw_pi_Ioo, tsub_self]

/-- Almost every action sampled from `squashedGaussianLaw` has all coordinates in $(-1, 1)$. -/
lemma ae_squashedGaussianLaw_mem_Ioo {d : ℕ} (μ σ : Fin d → ℝ) :
    ∀ᵐ a ∂(squashedGaussianLaw μ σ), ∀ k : Fin d, a k ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff]
  have hset : {a : Fin d → ℝ | ¬ ∀ k : Fin d, a k ∈ Ioo (-1 : ℝ) 1} =
      (Set.pi Set.univ (fun _ : Fin d ↦ Ioo (-1 : ℝ) 1))ᶜ := by ext a; simp
  rw [hset]
  exact squashedGaussianLaw_compl_pi_Ioo μ σ

/-- Scalar one-dimensional squashed Gaussian policy distribution on $\mathbb{R}$. -/
def squashedGaussianScalarLaw (μ σ : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map (squashedGaussianScalar μ σ)

/-- Explicit unfolding of `squashedGaussianScalarLaw`. -/
lemma squashedGaussianScalarLaw_def (μ σ : ℝ) :
    squashedGaussianScalarLaw μ σ = (gaussianReal 0 1).map (squashedGaussianScalar μ σ) := by rfl

/-- The scalar squashed Gaussian policy law on $\mathbb{R}$ is a probability measure. -/
instance instIsProbabilityMeasureSquashedGaussianScalarLaw (μ σ : ℝ) :
    IsProbabilityMeasure (squashedGaussianScalarLaw μ σ) := by
  unfold squashedGaussianScalarLaw; infer_instance

/-- `squashedGaussianScalarLaw` assigns full probability $1$ to the open interval $(-1, 1)$. -/
@[simp, grind =] lemma squashedGaussianScalarLaw_Ioo (μ σ : ℝ) :
    squashedGaussianScalarLaw μ σ (Ioo (-1 : ℝ) 1) = 1 := by
  rw [squashedGaussianScalarLaw,
    Measure.map_apply (measurable_squashedGaussianScalar μ σ) measurableSet_Ioo]
  have hpre : squashedGaussianScalar μ σ ⁻¹' Ioo (-1 : ℝ) 1 = Set.univ :=
    Set.eq_univ_of_forall fun ε ↦ squashedGaussianScalar_mem_Ioo μ σ ε
  rw [hpre, measure_univ]

/-- Almost every scalar action sampled from `squashedGaussianScalarLaw` lies in $(-1, 1)$. -/
lemma ae_squashedGaussianScalarLaw_mem_Ioo (μ σ : ℝ) :
    ∀ᵐ a ∂(squashedGaussianScalarLaw μ σ), a ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff]
  change squashedGaussianScalarLaw μ σ (Ioo (-1 : ℝ) 1)ᶜ = 0
  rw [prob_compl_eq_one_sub measurableSet_Ioo, squashedGaussianScalarLaw_Ioo, tsub_self]

/-! ### Polyak Target Update and Soft Critic / SNA Actor Objectives -/

/-- Polyak target parameter update $\tau \theta + (1 - \tau) \overline{\theta}$ in a real module. -/
def softTargetUpdate {E : Type*} [AddCommGroup E] [Module ℝ E] (τ : ℝ) (θ θBar : E) : E :=
  τ • θ + (1 - τ) • θBar

/-- Explicit unfolding of `softTargetUpdate`. -/
lemma softTargetUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E] (τ : ℝ) (θ θBar : E) :
    softTargetUpdate τ θ θBar = τ • θ + (1 - τ) • θBar := by rfl

/-- At step size $\tau = 0$, `softTargetUpdate` leaves the target parameter unchanged. -/
@[simp, grind =] lemma softTargetUpdate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ θBar : E) : softTargetUpdate 0 θ θBar = θBar := by simp [softTargetUpdate]

/-- At step size $\tau = 1$, `softTargetUpdate` performs a hard copy of the online parameter. -/
@[simp, grind =] lemma softTargetUpdate_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ θBar : E) : softTargetUpdate 1 θ θBar = θ := by simp [softTargetUpdate]

/-- Equal online and target parameters form a fixed point of `softTargetUpdate` for all $\tau$. -/
@[simp, grind =] lemma softTargetUpdate_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (θ : E) : softTargetUpdate τ θ θ = θ := by
  rw [softTargetUpdate, ← add_smul, add_sub_cancel, one_smul]

/-- Increment form of `softTargetUpdate` relative to the previous target parameter. -/
lemma softTargetUpdate_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (θ θBar : E) : softTargetUpdate τ θ θBar - θBar = τ • (θ - θBar) := by
  rw [softTargetUpdate, sub_smul, one_smul, smul_sub]; abel

/-- Convex-combination norm bound for `softTargetUpdate` when $\tau \in [0, 1]$. -/
lemma norm_softTargetUpdate_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (θ θBar : E) :
    ‖softTargetUpdate τ θ θBar‖ ≤ τ * ‖θ‖ + (1 - τ) * ‖θBar‖ := by
  calc
    ‖softTargetUpdate τ θ θBar‖ ≤ ‖τ • θ‖ + ‖(1 - τ) • θBar‖ := norm_add_le _ _
    _ = |τ| * ‖θ‖ + |1 - τ| * ‖θBar‖ := by simp [norm_smul]
    _ = τ * ‖θ‖ + (1 - τ) * ‖θBar‖ := by
      rw [abs_of_nonneg hτ₀, abs_of_nonneg (sub_nonneg.mpr hτ₁)]

/-- Maximum-norm stability of `softTargetUpdate` when $\tau \in [0, 1]$. -/
lemma norm_softTargetUpdate_le_max {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (θ θBar : E) :
    ‖softTargetUpdate τ θ θBar‖ ≤ max ‖θ‖ ‖θBar‖ := by
  calc
    ‖softTargetUpdate τ θ θBar‖ ≤ τ * ‖θ‖ + (1 - τ) * ‖θBar‖ :=
      norm_softTargetUpdate_le hτ₀ hτ₁ θ θBar
    _ ≤ τ * max ‖θ‖ ‖θBar‖ + (1 - τ) * max ‖θ‖ ‖θBar‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ₀)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hτ₁))
    _ = max ‖θ‖ ‖θBar‖ := by ring

/-- Soft Bellman critic target $\hat{y} = r + \gamma (q_{\mathrm{next}} - \alpha \log \pi)$. -/
def sacCriticTarget (r γ qNext αTemp logPi : ℝ) : ℝ := r + γ * (qNext - αTemp * logPi)

/-- Explicit unfolding of `sacCriticTarget`. -/
lemma sacCriticTarget_def (r γ qNext αTemp logPi : ℝ) :
    sacCriticTarget r γ qNext αTemp logPi = r + γ * (qNext - αTemp * logPi) := by rfl

/-- With discount factor $\gamma = 0$, `sacCriticTarget` reduces to the immediate stage reward. -/
@[simp, grind =] lemma sacCriticTarget_zero_discount (r qNext αTemp logPi : ℝ) :
    sacCriticTarget r 0 qNext αTemp logPi = r := by simp [sacCriticTarget]

/-- With temperature $\alpha = 0$, `sacCriticTarget` reduces to the unregularized Bellman target. -/
@[simp, grind =] lemma sacCriticTarget_zero_temp (r γ qNext logPi : ℝ) :
    sacCriticTarget r γ qNext 0 logPi = r + γ * qNext := by simp [sacCriticTarget]

/-- Sensitivity of `sacCriticTarget` to perturbations in the next-state critic value. -/
lemma abs_sacCriticTarget_sub_sacCriticTarget (r γ q₁ q₂ αTemp logPi : ℝ) :
    |sacCriticTarget r γ q₁ αTemp logPi - sacCriticTarget r γ q₂ αTemp logPi| =
      |γ| * |q₁ - q₂| := by
  have hsub : sacCriticTarget r γ q₁ αTemp logPi - sacCriticTarget r γ q₂ αTemp logPi =
      γ * (q₁ - q₂) := by simp only [sacCriticTarget]; ring
  rw [hsub, abs_mul]

/-- Mean-squared critic training objective
$J_Q = \int \frac{1}{2}(q_{\mathrm{pred}}(x) - \hat{y}(x))^2\,d\mathcal{D}(x)$. -/
def sacCriticLoss {X : Type*} [MeasurableSpace X] (𝒟 : Measure X) (qPred yHat : X → ℝ) : ℝ :=
  ∫ x, (1 / 2 : ℝ) * (qPred x - yHat x) ^ 2 ∂𝒟

/-- Explicit unfolding of `sacCriticLoss`. -/
lemma sacCriticLoss_def {X : Type*} [MeasurableSpace X] (𝒟 : Measure X) (qPred yHat : X → ℝ) :
    sacCriticLoss 𝒟 qPred yHat = ∫ x, (1 / 2 : ℝ) * (qPred x - yHat x) ^ 2 ∂𝒟 := by rfl

/-- `sacCriticLoss` vanishes when the predicted critic equals the target identically. -/
@[simp, grind =] lemma sacCriticLoss_self {X : Type*} [MeasurableSpace X]
    (𝒟 : Measure X) (q : X → ℝ) : sacCriticLoss 𝒟 q q = 0 := by simp [sacCriticLoss]

/-- Symmetry of `sacCriticLoss` in its prediction and target arguments. -/
lemma sacCriticLoss_comm {X : Type*} [MeasurableSpace X] (𝒟 : Measure X) (qPred yHat : X → ℝ) :
    sacCriticLoss 𝒟 qPred yHat = sacCriticLoss 𝒟 yHat qPred := by
  unfold sacCriticLoss; congr with x; ring

/-- Nonnegativity of the soft critic loss `sacCriticLoss`. -/
lemma sacCriticLoss_nonneg {X : Type*} [MeasurableSpace X] (𝒟 : Measure X) (qPred yHat : X → ℝ) :
    0 ≤ sacCriticLoss 𝒟 qPred yHat :=
  integral_nonneg fun _ ↦ by positivity

/-- Under square-integrability of the Bellman residual, `sacCriticLoss` vanishes if and only if
the predicted critic matches the target $\mathcal{D}$-almost everywhere. -/
lemma sacCriticLoss_eq_zero_iff {X : Type*} [MeasurableSpace X] {𝒟 : Measure X}
    {qPred yHat : X → ℝ} (hInt : Integrable (fun x ↦ (qPred x - yHat x) ^ 2) 𝒟) :
    sacCriticLoss 𝒟 qPred yHat = 0 ↔ qPred =ᵐ[𝒟] yHat := by
  rw [sacCriticLoss, integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ by positivity) (hInt.const_mul (1 / 2 : ℝ))]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with x hx
    simp only [Pi.zero_apply, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
      sq_eq_zero_iff, sub_eq_zero] at hx
    exact hx
  · filter_upwards [h] with x hx; simp [hx]

/-- Per-observation SNA soft actor objective
$\int_{\mathcal{A}_i} (\alpha \mathrm{llr}_{\mu_\pi/\nu}(a) - g(a))\,d\mu_\pi(a)$ relative to base
measure $\nu$, temperature $\alpha$, local policy $\mu_\pi$, and neighbor-critic sum $g$. -/
def snaActorPointObjective {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (αTemp : ℝ) (μ_π : Measure α) (g : α → ℝ) : ℝ :=
  ∫ a, (αTemp * llr μ_π ν a - g a) ∂μ_π

/-- Explicit unfolding of `snaActorPointObjective`. -/
lemma snaActorPointObjective_def {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (αTemp : ℝ) (μ_π : Measure α) (g : α → ℝ) :
    snaActorPointObjective ν αTemp μ_π g = ∫ a, (αTemp * llr μ_π ν a - g a) ∂μ_π := by rfl

/-- At zero temperature $\alpha = 0$, `snaActorPointObjective` reduces to $-\int g\,d\mu_\pi$. -/
@[simp, grind =] lemma snaActorPointObjective_zero_temp {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (μ_π : Measure α) (g : α → ℝ) :
    snaActorPointObjective ν 0 μ_π g = -∫ a, g a ∂μ_π := by
  simp [snaActorPointObjective, integral_neg]

/-- Unit-temperature ($\alpha = 1$) expression for `snaActorPointObjective`. -/
lemma snaActorPointObjective_one {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (μ_π : Measure α) (g : α → ℝ) :
    snaActorPointObjective ν 1 μ_π g = ∫ a, (llr μ_π ν a - g a) ∂μ_π := by
  simp [snaActorPointObjective]

/-- Linearity decomposition of `snaActorPointObjective` when both terms are $\mu_\pi$-integrable. -/
lemma snaActorPointObjective_eq_sub {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (αTemp : ℝ) {μ_π : Measure α} {g : α → ℝ}
    (hllr : Integrable (llr μ_π ν) μ_π) (hg : Integrable g μ_π) :
    snaActorPointObjective ν αTemp μ_π g =
      αTemp * (∫ a, llr μ_π ν a ∂μ_π) - ∫ a, g a ∂μ_π := by
  rw [snaActorPointObjective, integral_sub (hllr.const_mul αTemp) hg, integral_const_mul]

/-- Replay-buffer expectation of the SNA soft actor objective over $(\Omega, \mathcal{D})$. -/
def snaActorObjective {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (𝒟 : Measure Ω) (ν : Measure α) (αTemp : ℝ) (π : Ω → Measure α) (G : Ω → α → ℝ) : ℝ :=
  ∫ o, snaActorPointObjective ν αTemp (π o) (G o) ∂𝒟

/-- Explicit unfolding of `snaActorObjective`. -/
lemma snaActorObjective_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (𝒟 : Measure Ω) (ν : Measure α) (αTemp : ℝ) (π : Ω → Measure α) (G : Ω → α → ℝ) :
    snaActorObjective 𝒟 ν αTemp π G = ∫ o, snaActorPointObjective ν αTemp (π o) (G o) ∂𝒟 := by rfl

/-- Under a Dirac replay measure at observation $o$, `snaActorObjective` evaluates at $o$. -/
@[simp, grind =] lemma snaActorObjective_dirac {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace α] (o : Ω) (ν : Measure α) (αTemp : ℝ)
    (π : Ω → Measure α) (G : Ω → α → ℝ) :
    snaActorObjective (Measure.dirac o) ν αTemp π G =
      snaActorPointObjective ν αTemp (π o) (G o) := by simp [snaActorObjective]

/-! ### Partition Function, Boltzmann-Gibbs Tilted Measure, and Bounded-Potential Helpers -/

/-- Partition function $Z_\nu(f) = \int \exp(f(a))\,d\nu(a)$ normalizing the Boltzmann-Gibbs
tilted distribution of potential $f$ with respect to base measure $\nu$. -/
def partitionFunction {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) : ℝ :=
  ∫ a, Real.exp (f a) ∂ν

/-- Explicit unfolding of `partitionFunction`. -/
lemma partitionFunction_def {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) :
    partitionFunction ν f = ∫ a, Real.exp (f a) ∂ν := by rfl

/-- The partition function of the zero potential equals the real total mass $\nu(\mathrm{univ})$. -/
@[simp, grind =] lemma partitionFunction_zero {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    partitionFunction ν 0 = ν.real Set.univ := by simp [partitionFunction]

/-- The partition function of a constant potential $c$ equals $e^c \nu(\mathrm{univ})$. -/
@[simp] lemma partitionFunction_const {α : Type*} [MeasurableSpace α] (ν : Measure α) (c : ℝ) :
    partitionFunction ν (fun _ ↦ c) = ν.real Set.univ * Real.exp c := by simp [partitionFunction]

/-- Nonnegativity of `partitionFunction` for arbitrary measures and potentials. -/
lemma partitionFunction_nonneg {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) :
    0 ≤ partitionFunction ν f :=
  integral_nonneg fun a ↦ (Real.exp_pos (f a)).le

/-- Strict positivity of `partitionFunction ν f` when $\nu \ne 0$ and $\exp \circ f$ is
$\nu$-integrable. -/
lemma partitionFunction_pos {α : Type*} [MeasurableSpace α] (ν : Measure α) [NeZero ν]
    {f : α → ℝ} (hf : Integrable (fun a ↦ Real.exp (f a)) ν) :
    0 < partitionFunction ν f :=
  integral_exp_pos hf

/-- Nonvanishing of `partitionFunction ν f` when $\nu \ne 0$ and $\exp \circ f$ is
$\nu$-integrable. -/
lemma partitionFunction_ne_zero {α : Type*} [MeasurableSpace α] (ν : Measure α) [NeZero ν]
    {f : α → ℝ} (hf : Integrable (fun a ↦ Real.exp (f a)) ν) :
    partitionFunction ν f ≠ 0 :=
  (partitionFunction_pos ν hf).ne'

/-- Congruence of `partitionFunction` under $\nu$-almost-everywhere equality of potentials. -/
lemma partitionFunction_congr_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hfg : f =ᵐ[ν] g) :
    partitionFunction ν f = partitionFunction ν g := by
  unfold partitionFunction
  refine integral_congr_ae ?_
  filter_upwards [hfg] with a ha; rw [ha]

/-- Shifting a potential by an additive constant $c$ scales `partitionFunction` by $e^c$. -/
lemma partitionFunction_add_const {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (f : α → ℝ) (c : ℝ) :
    partitionFunction ν (fun a ↦ f a + c) = Real.exp c * partitionFunction ν f := by
  unfold partitionFunction
  have h_eq : (fun a ↦ Real.exp (f a + c)) = fun a ↦ Real.exp c * Real.exp (f a) := by
    ext a; rw [Real.exp_add, mul_comm]
  rw [h_eq, integral_const_mul]

/-- Boltzmann-Gibbs tilted distribution with density $\exp(f(a)) / Z_\nu(f)$ relative to $\nu$. -/
def gibbsDistribution {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) : Measure α :=
  ν.tilted f

/-- Explicit unfolding of `gibbsDistribution`. -/
lemma gibbsDistribution_def {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) :
    gibbsDistribution ν f = ν.tilted f := by rfl

/-- For a probability base measure $\nu$, tilting by a constant potential leaves $\nu$ unchanged. -/
@[simp] lemma gibbsDistribution_const {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (c : ℝ) :
    gibbsDistribution ν (fun _ ↦ c) = ν :=
  tilted_const ν c

/-- When $\nu \ne 0$ and $\exp \circ f$ is $\nu$-integrable, `gibbsDistribution ν f` is a
probability measure. -/
lemma isProbabilityMeasure_gibbsDistribution {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [NeZero ν] {f : α → ℝ} (hf : Integrable (fun a ↦ Real.exp (f a)) ν) :
    IsProbabilityMeasure (gibbsDistribution ν f) :=
  isProbabilityMeasure_tilted hf

/-- `gibbsDistribution ν f` is always absolutely continuous with respect to $\nu$. -/
lemma gibbsDistribution_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (f : α → ℝ) : gibbsDistribution ν f ≪ ν :=
  tilted_absolutelyContinuous ν f

/-- When $\exp \circ f$ is $\nu$-integrable, $\nu$ is absolutely continuous with respect to
`gibbsDistribution ν f`. -/
lemma absolutelyContinuous_gibbsDistribution {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : Integrable (fun a ↦ Real.exp (f a)) ν) :
    ν ≪ gibbsDistribution ν f :=
  absolutelyContinuous_tilted hf

/-- Baseline-shift invariance: adding a constant $c$ to $f$ leaves `gibbsDistribution ν f`
unchanged when $\nu \ne 0$ and $\exp \circ f$ is $\nu$-integrable. -/
lemma gibbsDistribution_add_const {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {f : α → ℝ} (hf : Integrable (fun a ↦ Real.exp (f a)) ν) (c : ℝ) :
    gibbsDistribution ν (fun a ↦ f a + c) = gibbsDistribution ν f := by
  have hprob : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hf
  unfold gibbsDistribution
  have hfun : (fun a ↦ f a + c) = f + fun _ ↦ c := rfl
  rw [hfun, ← tilted_tilted hf (fun _ ↦ c), tilted_const (ν.tilted f) c]

private lemma integrable_exp_of_le_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf_meas : AEMeasurable f ν) {M : ℝ}
    (hf_le : ∀ᵐ a ∂ν, f a ≤ M) : Integrable (fun a ↦ Real.exp (f a)) ν := by
  refine Integrable.mono' (integrable_const (Real.exp M))
    (Real.measurable_exp.comp_aemeasurable hf_meas).aestronglyMeasurable ?_
  filter_upwards [hf_le] with a ha
  rw [Real.norm_of_nonneg (Real.exp_pos (f a)).le]
  exact Real.exp_le_exp.mpr ha

private lemma integrable_exp_of_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_le : ∀ a, f a ≤ M) :
    Integrable (fun a ↦ Real.exp (f a)) ν :=
  integrable_exp_of_le_ae hf_meas.aemeasurable (ae_of_all ν hf_le)

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bound : ∀ a, |f a| ≤ B) :
    Integrable f μ := by
  refine Integrable.mono' (integrable_const B) hf_meas.aestronglyMeasurable ?_
  exact ae_of_all μ fun a ↦ by simpa [Real.norm_eq_abs] using hf_bound a

private lemma integrable_exp_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bound : ∀ a, |f a| ≤ B) :
    Integrable (fun a ↦ Real.exp (f a)) ν :=
  integrable_exp_of_le hf_meas fun a ↦ (le_abs_self (f a)).trans (hf_bound a)

/-! ### KL Divergence Against Boltzmann-Gibbs Measures and Actor Objective Bridge -/

/-- Real-valued Kullback-Leibler divergence
$D_{\mathrm{KL}}(\mu \Vert \mathrm{gibbsDistribution}\,\nu\,f)$ against the Gibbs distribution. -/
def gibbsKLReal {α : Type*} [MeasurableSpace α] (ν μ : Measure α) (f : α → ℝ) : ℝ :=
  (klDiv μ (gibbsDistribution ν f)).toReal

/-- Explicit unfolding of `gibbsKLReal`. -/
lemma gibbsKLReal_def {α : Type*} [MeasurableSpace α] (ν μ : Measure α) (f : α → ℝ) :
    gibbsKLReal ν μ f = (klDiv μ (gibbsDistribution ν f)).toReal := by rfl

/-- Nonnegativity of `gibbsKLReal`. -/
lemma gibbsKLReal_nonneg {α : Type*} [MeasurableSpace α] (ν μ : Measure α) (f : α → ℝ) :
    0 ≤ gibbsKLReal ν μ f :=
  ENNReal.toReal_nonneg

/-- Taking `gibbsKLReal` of a Gibbs distribution against itself gives zero. -/
@[simp, grind =] lemma gibbsKLReal_self {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (f : α → ℝ) : gibbsKLReal ν (gibbsDistribution ν f) f = 0 := by
  have hfin : IsFiniteMeasure (gibbsDistribution ν f) := by
    unfold gibbsDistribution; infer_instance
  simp [gibbsKLReal]

/-- Absolute continuity of $\mu$ with respect to `gibbsDistribution ν f` when $\mu \ll \nu$ and
$\exp \circ f$ is $\nu$-integrable. -/
lemma absolutelyContinuous_gibbsDistribution_of_ac {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} {f : α → ℝ} (hμν : μ ≪ ν)
    (hfν : Integrable (fun a ↦ Real.exp (f a)) ν) :
    μ ≪ gibbsDistribution ν f :=
  hμν.trans (absolutelyContinuous_gibbsDistribution hfν)

/-- Integrability of the log-likelihood ratio against `gibbsDistribution ν f` under $\mu$. -/
lemma integrable_llr_gibbsDistribution {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsFiniteMeasure μ] [SigmaFinite ν] {f : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfν : Integrable (fun a ↦ Real.exp (f a)) ν) :
    Integrable (llr μ (gibbsDistribution ν f)) μ :=
  integrable_llr_tilted_right hμν hfμ hllr hfν

/-- Finiteness (`≠ ⊤`) of `klDiv μ (gibbsDistribution ν f)`. -/
lemma klDiv_gibbsDistribution_ne_top {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsFiniteMeasure μ] [SigmaFinite ν] {f : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfν : Integrable (fun a ↦ Real.exp (f a)) ν) :
    klDiv μ (gibbsDistribution ν f) ≠ ⊤ :=
  klDiv_ne_top (absolutelyContinuous_gibbsDistribution_of_ac hμν hfν)
    (integrable_llr_gibbsDistribution hμν hllr hfμ hfν)

/-- Exact decomposition of `gibbsKLReal ν μ f` into the policy log-likelihood integral minus the
expected potential plus the log-partition constant $\log Z_\nu(f)$. -/
theorem gibbsKLReal_eq {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν] {f : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfν : Integrable (fun a ↦ Real.exp (f a)) ν) :
    gibbsKLReal ν μ f =
      (∫ a, llr μ ν a ∂μ) - (∫ a, f a ∂μ) + Real.log (partitionFunction ν f) := by
  have hprob : IsProbabilityMeasure (gibbsDistribution ν f) :=
    isProbabilityMeasure_gibbsDistribution ν hfν
  have hac : μ ≪ gibbsDistribution ν f :=
    absolutelyContinuous_gibbsDistribution_of_ac hμν hfν
  have hint : Integrable (llr μ (gibbsDistribution ν f)) μ :=
    integrable_llr_gibbsDistribution hμν hllr hfμ hfν
  rw [gibbsKLReal, toReal_klDiv hac hint]
  simp only [probReal_univ, add_sub_cancel_right]
  exact integral_llr_tilted_right hμν hfμ hfν hllr

/-- Extended-real KL divergence formula against `gibbsDistribution ν f`. -/
lemma klDiv_gibbsDistribution_eq_ofReal {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν] {f : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfν : Integrable (fun a ↦ Real.exp (f a)) ν) :
    klDiv μ (gibbsDistribution ν f) =
      ENNReal.ofReal ((∫ a, llr μ ν a ∂μ) - (∫ a, f a ∂μ) + Real.log (partitionFunction ν f)) := by
  rw [← gibbsKLReal_eq hμν hllr hfμ hfν, gibbsKLReal,
    ENNReal.ofReal_toReal (klDiv_gibbsDistribution_ne_top hμν hllr hfμ hfν)]

/-- Exact equivalence between the unit-temperature soft actor objective and `gibbsKLReal` up to
the policy-independent log-partition constant $\log Z_\nu(g)$. -/
theorem snaActorPointObjective_one_eq_gibbsKLReal {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν] {g : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hgμ : Integrable g μ) (hgν : Integrable (fun a ↦ Real.exp (g a)) ν) :
    snaActorPointObjective ν 1 μ g = gibbsKLReal ν μ g - Real.log (partitionFunction ν g) := by
  rw [snaActorPointObjective_eq_sub 1 hllr hgμ, one_mul, gibbsKLReal_eq hμν hllr hgμ hgν]; ring

/-- Exact equivalence between the general-temperature SNA soft actor objective ($\alpha \ne 0$) and
the temperature-scaled Kullback-Leibler divergence against the Gibbs distribution of $g / \alpha$,
up to $-\alpha \log Z_\nu(g / \alpha)$. -/
theorem snaActorPointObjective_eq_gibbsKLReal {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν]
    {αTemp : ℝ} (hα : αTemp ≠ 0) {g : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ) (hgμ : Integrable g μ)
    (hgν : Integrable (fun a ↦ Real.exp (g a / αTemp)) ν) :
    snaActorPointObjective ν αTemp μ g =
      αTemp * gibbsKLReal ν μ (fun a ↦ g a / αTemp) -
        αTemp * Real.log (partitionFunction ν (fun a ↦ g a / αTemp)) := by
  rw [snaActorPointObjective_eq_sub αTemp hllr hgμ,
    gibbsKLReal_eq hμν hllr (hgμ.div_const αTemp) hgν, integral_div αTemp g]
  field_simp [hα]; ring

/-- Positive-temperature specialization ($\alpha > 0$) rewriting `snaActorPointObjective` in terms
of `gibbsKLReal` for the scaled critic potential $a \mapsto g(a) / \alpha$. -/
lemma snaActorPointObjective_eq_gibbsKLReal_of_pos {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν]
    {αTemp : ℝ} (hα : 0 < αTemp) {g : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ) (hgμ : Integrable g μ)
    (hgν : Integrable (fun a ↦ Real.exp (g a / αTemp)) ν) :
    snaActorPointObjective ν αTemp μ g =
      αTemp * gibbsKLReal ν μ (fun a ↦ g a / αTemp) -
        αTemp * Real.log (partitionFunction ν (fun a ↦ g a / αTemp)) :=
  snaActorPointObjective_eq_gibbsKLReal hα.ne' hμν hllr hgμ hgν

/-- Replay-buffer expectation of `gibbsKLReal` over observation space $(\Omega, \mathcal{D})$. -/
def expectedGibbsKL {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (𝒟 : Measure Ω) (ν : Measure α) (π : Ω → Measure α) (F : Ω → α → ℝ) : ℝ :=
  ∫ o, gibbsKLReal ν (π o) (F o) ∂𝒟

/-- Explicit unfolding of `expectedGibbsKL`. -/
lemma expectedGibbsKL_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (𝒟 : Measure Ω) (ν : Measure α) (π : Ω → Measure α) (F : Ω → α → ℝ) :
    expectedGibbsKL 𝒟 ν π F = ∫ o, gibbsKLReal ν (π o) (F o) ∂𝒟 := by rfl

/-- Nonnegativity of `expectedGibbsKL`. -/
lemma expectedGibbsKL_nonneg {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (𝒟 : Measure Ω) (ν : Measure α) (π : Ω → Measure α) (F : Ω → α → ℝ) :
    0 ≤ expectedGibbsKL 𝒟 ν π F :=
  integral_nonneg fun o ↦ gibbsKLReal_nonneg ν (π o) (F o)

/-! ### Log-Partition Ratio and KL-Divergence Perturbation Bounds -/

/-- Lower partition-function ratio bound under an a.e. lower bound $c_{\min} \le g - h$:
$e^{c_{\min}} Z_\nu(h) \le Z_\nu(g)$. -/
lemma partitionFunction_ge_exp_mul_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g h : α → ℝ} (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) {cMin : ℝ} (hMin : ∀ᵐ a ∂ν, cMin ≤ g a - h a) :
    Real.exp cMin * partitionFunction ν h ≤ partitionFunction ν g := by
  unfold partitionFunction
  rw [← integral_const_mul]
  refine integral_mono_ae (hh.const_mul (Real.exp cMin)) hg ?_
  filter_upwards [hMin] with a ha
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- Upper partition-function ratio bound under an a.e. upper bound $g - h \le c_{\max}$:
$Z_\nu(g) \le e^{c_{\max}} Z_\nu(h)$. -/
lemma partitionFunction_le_exp_mul_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g h : α → ℝ} (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) {cMax : ℝ} (hMax : ∀ᵐ a ∂ν, g a - h a ≤ cMax) :
    partitionFunction ν g ≤ Real.exp cMax * partitionFunction ν h := by
  unfold partitionFunction
  rw [← integral_const_mul]
  refine integral_mono_ae hg (hh.const_mul (Real.exp cMax)) ?_
  filter_upwards [hMax] with a ha
  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- Pointwise lower partition-function ratio bound: if $c_{\min} \le g(a) - h(a)$ for all $a$, then
$e^{c_{\min}} Z_\nu(h) \le Z_\nu(g)$. -/
theorem partitionFunction_ge_exp_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g h : α → ℝ} (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) {cMin : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) :
    Real.exp cMin * partitionFunction ν h ≤ partitionFunction ν g :=
  partitionFunction_ge_exp_mul_ae hg hh (ae_of_all ν hMin)

/-- Pointwise upper partition-function ratio bound: if $g(a) - h(a) \le c_{\max}$ for all $a$, then
$Z_\nu(g) \le e^{c_{\max}} Z_\nu(h)$. -/
theorem partitionFunction_le_exp_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g h : α → ℝ} (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) {cMax : ℝ} (hMax : ∀ a, g a - h a ≤ cMax) :
    partitionFunction ν g ≤ Real.exp cMax * partitionFunction ν h :=
  partitionFunction_le_exp_mul_ae hg hh (ae_of_all ν hMax)

/-- Lower bound on the log-partition difference $\log Z_\nu(g) - \log Z_\nu(h) \ge c_{\min}$. -/
lemma log_partitionFunction_sub_ge_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} [NeZero ν]
    {g h : α → ℝ} (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) {cMin : ℝ} (hMin : ∀ᵐ a ∂ν, cMin ≤ g a - h a) :
    cMin ≤ Real.log (partitionFunction ν g) - Real.log (partitionFunction ν h) := by
  have hZh : 0 < partitionFunction ν h := partitionFunction_pos ν hh
  have hle := Real.log_le_log (mul_pos (Real.exp_pos cMin) hZh)
    (partitionFunction_ge_exp_mul_ae hg hh hMin)
  rw [Real.log_mul (Real.exp_pos cMin).ne' hZh.ne', Real.log_exp] at hle; linarith

/-- Upper bound on the log-partition difference $\log Z_\nu(g) - \log Z_\nu(h) \le c_{\max}$. -/
lemma log_partitionFunction_sub_le_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} [NeZero ν]
    {g h : α → ℝ} (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) {cMax : ℝ} (hMax : ∀ᵐ a ∂ν, g a - h a ≤ cMax) :
    Real.log (partitionFunction ν g) - Real.log (partitionFunction ν h) ≤ cMax := by
  have hZg : 0 < partitionFunction ν g := partitionFunction_pos ν hg
  have hZh : 0 < partitionFunction ν h := partitionFunction_pos ν hh
  have hle := Real.log_le_log hZg (partitionFunction_le_exp_mul_ae hg hh hMax)
  rw [Real.log_mul (Real.exp_pos cMax).ne' hZh.ne', Real.log_exp] at hle; linarith

/-- Algebraic expansion of the log-density ratio
$\log(e^{g(a) - h(a)} Z_\nu(h) / Z_\nu(g)) = g(a) - h(a) + \log Z_\nu(h) - \log Z_\nu(g)$. -/
lemma log_exp_sub_mul_partitionFunction_div {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {g h : α → ℝ}
    (hg : Integrable (fun a ↦ Real.exp (g a)) ν)
    (hh : Integrable (fun a ↦ Real.exp (h a)) ν) (a : α) :
    Real.log (Real.exp (g a - h a) * partitionFunction ν h / partitionFunction ν g) =
      g a - h a + Real.log (partitionFunction ν h) - Real.log (partitionFunction ν g) := by
  have hZg : (partitionFunction ν g) ≠ 0 := partitionFunction_ne_zero ν hg
  have hZh : (partitionFunction ν h) ≠ 0 := partitionFunction_ne_zero ν hh
  have hexp : Real.exp (g a - h a) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_div (mul_ne_zero hexp hZh) hZg, Real.log_mul hexp hZh, Real.log_exp]

/-- Equivalent ratio-of-densities form
$\log((e^{g(a)} Z_\nu(h)) / (e^{h(a)} Z_\nu(g))) =
\log(e^{g(a) - h(a)} Z_\nu(h) / Z_\nu(g))$. -/
lemma log_exp_mul_partitionFunction_div_exp_mul {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (g h : α → ℝ) (a : α) :
    Real.log ((Real.exp (g a) * partitionFunction ν h) /
        (Real.exp (h a) * partitionFunction ν g)) =
      Real.log (Real.exp (g a - h a) * partitionFunction ν h / partitionFunction ν g) := by
  congr 1; rw [Real.exp_sub]; field_simp [(Real.exp_pos (h a)).ne']

/-- Pointwise upper bound on the Gibbs log-density ratio: if $c_{\min} \le g - h \le c_{\max}$
everywhere, then $\log(e^{g(a) - h(a)} Z_\nu(h) / Z_\nu(g)) \le c_{\max} - c_{\min}$. -/
theorem log_exp_sub_mul_partitionFunction_div_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {g h : α → ℝ}
    (hg : Integrable (fun a ↦ Real.exp (g a)) ν) (hh : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) (a : α) :
    Real.log (Real.exp (g a - h a) * partitionFunction ν h / partitionFunction ν g) ≤
      cMax - cMin := by
  rw [log_exp_sub_mul_partitionFunction_div hg hh a]
  linarith [log_partitionFunction_sub_ge_ae hg hh (ae_of_all ν hMin), hMax a]

/-- Pointwise lower bound on the Gibbs log-density ratio: if $c_{\min} \le g - h \le c_{\max}$
everywhere, then $-(c_{\max} - c_{\min}) \le \log(e^{g(a) - h(a)} Z_\nu(h) / Z_\nu(g))$. -/
theorem neg_sub_le_log_exp_sub_mul_partitionFunction_div {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {g h : α → ℝ}
    (hg : Integrable (fun a ↦ Real.exp (g a)) ν) (hh : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) (a : α) :
    -(cMax - cMin) ≤
      Real.log (Real.exp (g a - h a) * partitionFunction ν h / partitionFunction ν g) := by
  rw [log_exp_sub_mul_partitionFunction_div hg hh a]
  linarith [log_partitionFunction_sub_le_ae hg hh (ae_of_all ν hMax), hMin a]

/-- Pointwise absolute-value bound on the Gibbs log-density ratio by the oscillation
$c_{\max} - c_{\min}$ of $g - h$. -/
theorem abs_log_exp_sub_mul_partitionFunction_div_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {g h : α → ℝ}
    (hg : Integrable (fun a ↦ Real.exp (g a)) ν) (hh : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) (a : α) :
    |Real.log (Real.exp (g a - h a) * partitionFunction ν h / partitionFunction ν g)| ≤
      cMax - cMin :=
  abs_le.mpr ⟨neg_sub_le_log_exp_sub_mul_partitionFunction_div hg hh hMin hMax a,
    log_exp_sub_mul_partitionFunction_div_le hg hh hMin hMax a⟩

/-- Pointwise absolute-value bound on $g(a) - h(a) + \log Z_\nu(h) - \log Z_\nu(g)$ by the
oscillation $c_{\max} - c_{\min}$ of $g - h$. -/
lemma abs_sub_add_log_partitionFunction_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [NeZero ν] {g h : α → ℝ}
    (hg : Integrable (fun a ↦ Real.exp (g a)) ν) (hh : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) (a : α) :
    |g a - h a + Real.log (partitionFunction ν h) - Real.log (partitionFunction ν g)| ≤
      cMax - cMin := by
  rw [← log_exp_sub_mul_partitionFunction_div hg hh a]
  exact abs_log_exp_sub_mul_partitionFunction_div_le hg hh hMin hMax a

/-- Integrated log-partition perturbation bound over any probability measure $\mu$:
$|\int (g(a) - h(a) + \log Z_\nu(h) - \log Z_\nu(g))\,d\mu(a)| \le c_{\max} - c_{\min}$. -/
theorem abs_integral_sub_add_log_partitionFunction_le {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [NeZero ν] {g h : α → ℝ}
    (hgμ : Integrable g μ) (hhμ : Integrable h μ)
    (hgν : Integrable (fun a ↦ Real.exp (g a)) ν) (hhν : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) :
    |∫ a, (g a - h a + Real.log (partitionFunction ν h) -
        Real.log (partitionFunction ν g)) ∂μ| ≤ cMax - cMin := by
  have hInt : Integrable (fun a ↦ g a - h a + Real.log (partitionFunction ν h) -
      Real.log (partitionFunction ν g)) μ :=
    (((hgμ.sub hhμ).add (integrable_const _)).sub (integrable_const _))
  calc
    |∫ a, (g a - h a + Real.log (partitionFunction ν h) -
        Real.log (partitionFunction ν g)) ∂μ|
      ≤ ∫ a, |g a - h a + Real.log (partitionFunction ν h) -
          Real.log (partitionFunction ν g)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : α, (cMax - cMin) ∂μ :=
        integral_mono hInt.abs (integrable_const (cMax - cMin))
          (abs_sub_add_log_partitionFunction_le hgν hhν hMin hMax)
    _ = cMax - cMin := by simp

/-- Integrated Gibbs log-density ratio bound over any probability measure $\mu$:
$|\int \log(e^{g(a) - h(a)} Z_\nu(h) / Z_\nu(g))\,d\mu(a)| \le c_{\max} - c_{\min}$. -/
theorem abs_integral_log_exp_sub_mul_partitionFunction_div_le {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [NeZero ν] {g h : α → ℝ}
    (hgμ : Integrable g μ) (hhμ : Integrable h μ)
    (hgν : Integrable (fun a ↦ Real.exp (g a)) ν) (hhν : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) :
    |∫ a, Real.log (Real.exp (g a - h a) * partitionFunction ν h /
        partitionFunction ν g) ∂μ| ≤ cMax - cMin := by
  have hcongr : (fun a ↦ Real.log (Real.exp (g a - h a) * partitionFunction ν h /
        partitionFunction ν g)) =
      fun a ↦ g a - h a + Real.log (partitionFunction ν h) -
        Real.log (partitionFunction ν g) :=
    funext (log_exp_sub_mul_partitionFunction_div hgν hhν)
  rw [hcongr]
  exact abs_integral_sub_add_log_partitionFunction_le hgμ hhμ hgν hhν hMin hMax

/-! ### Single-Step and Two-Step Gibbs KL-Divergence Perturbation Theorems -/

/-- Exact cancellation of the policy log-likelihood integral in the difference of two Gibbs KL
divergences:
$D_{\mathrm{KL}}(\mu \Vert \frac{e^g}{Z(g)}\nu) - D_{\mathrm{KL}}(\mu \Vert \frac{e^h}{Z(h)}\nu) =
-\int (g(a) - h(a) + \log Z_\nu(h) - \log Z_\nu(g))\,d\mu(a)$. -/
theorem gibbsKLReal_sub_gibbsKLReal {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν] {g h : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hgμ : Integrable g μ) (hhμ : Integrable h μ)
    (hgν : Integrable (fun a ↦ Real.exp (g a)) ν) (hhν : Integrable (fun a ↦ Real.exp (h a)) ν) :
    gibbsKLReal ν μ g - gibbsKLReal ν μ h =
      -∫ a, (g a - h a + Real.log (partitionFunction ν h) -
        Real.log (partitionFunction ν g)) ∂μ := by
  rw [gibbsKLReal_eq hμν hllr hgμ hgν, gibbsKLReal_eq hμν hllr hhμ hhν]
  have hIntSub : Integrable (fun a ↦ g a - h a) μ := hgμ.sub hhμ
  have hIntAdd : Integrable (fun a ↦ g a - h a + Real.log (partitionFunction ν h)) μ :=
    hIntSub.add (integrable_const _)
  rw [integral_sub hIntAdd (integrable_const _),
    integral_add hIntSub (integrable_const _), integral_sub hgμ hhμ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

/-- Two-step telescopic decomposition of `gibbsKLReal ν μ f - gibbsKLReal ν μ fHat` through an
intermediate potential `fBar` in terms of Gibbs log-density ratio integrals. -/
theorem gibbsKLReal_sub_eq_neg_integral_two_step {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν]
    {f fBar fHat : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfBarμ : Integrable fBar μ) (hfHatμ : Integrable fHat μ)
    (hfν : Integrable (fun a ↦ Real.exp (f a)) ν)
    (hfBarν : Integrable (fun a ↦ Real.exp (fBar a)) ν)
    (hfHatν : Integrable (fun a ↦ Real.exp (fHat a)) ν) :
    gibbsKLReal ν μ f - gibbsKLReal ν μ fHat =
      -(∫ a, Real.log (Real.exp (f a - fBar a) * partitionFunction ν fBar /
          partitionFunction ν f) ∂μ) -
      ∫ a, Real.log (Real.exp (fBar a - fHat a) * partitionFunction ν fHat /
          partitionFunction ν fBar) ∂μ := by
  have h1 := gibbsKLReal_sub_gibbsKLReal hμν hllr hfμ hfBarμ hfν hfBarν
  have h2 := gibbsKLReal_sub_gibbsKLReal hμν hllr hfBarμ hfHatμ hfBarν hfHatν
  have hc1 : (fun a ↦ Real.log (Real.exp (f a - fBar a) * partitionFunction ν fBar /
        partitionFunction ν f)) =
      fun a ↦ f a - fBar a + Real.log (partitionFunction ν fBar) -
        Real.log (partitionFunction ν f) :=
    funext (log_exp_sub_mul_partitionFunction_div hfν hfBarν)
  have hc2 : (fun a ↦ Real.log (Real.exp (fBar a - fHat a) * partitionFunction ν fHat /
        partitionFunction ν fBar)) =
      fun a ↦ fBar a - fHat a + Real.log (partitionFunction ν fHat) -
        Real.log (partitionFunction ν fBar) :=
    funext (log_exp_sub_mul_partitionFunction_div hfBarν hfHatν)
  rw [hc1, hc2]; linarith

/-- Single-step Gibbs KL-divergence perturbation bound: if $c_{\min} \le g(a) - h(a) \le c_{\max}$
for every $a$, then $|D_{\mathrm{KL}}(\mu \Vert e^g \nu / Z(g)) -
D_{\mathrm{KL}}(\mu \Vert e^h \nu / Z(h))| \le c_{\max} - c_{\min}$. -/
theorem abs_gibbsKLReal_sub_le {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν] {g h : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hgμ : Integrable g μ) (hhμ : Integrable h μ)
    (hgν : Integrable (fun a ↦ Real.exp (g a)) ν) (hhν : Integrable (fun a ↦ Real.exp (h a)) ν)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) :
    |gibbsKLReal ν μ g - gibbsKLReal ν μ h| ≤ cMax - cMin := by
  rw [gibbsKLReal_sub_gibbsKLReal hμν hllr hgμ hhμ hgν hhν, abs_neg]
  exact abs_integral_sub_add_log_partitionFunction_le hgμ hhμ hgν hhν hMin hMax

/-- Two-step Gibbs KL-divergence perturbation bound via an intermediate potential `fBar`: if
$m_1 \le f - \overline{f} \le M_1$ and $m_2 \le \overline{f} - \hat{f} \le M_2$ everywhere, then
$|D_{\mathrm{KL}}(\mu \Vert \frac{e^f}{Z(f)}\nu) -
D_{\mathrm{KL}}(\mu \Vert \frac{e^{\hat{f}}}{Z(\hat{f})}\nu)| \le (M_1 - m_1) + (M_2 - m_2)$. -/
theorem abs_gibbsKLReal_sub_le_two_step {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν]
    {f fBar fHat : α → ℝ}
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfBarμ : Integrable fBar μ) (hfHatμ : Integrable fHat μ)
    (hfν : Integrable (fun a ↦ Real.exp (f a)) ν)
    (hfBarν : Integrable (fun a ↦ Real.exp (fBar a)) ν)
    (hfHatν : Integrable (fun a ↦ Real.exp (fHat a)) ν)
    {m1 M1 m2 M2 : ℝ}
    (hm1 : ∀ a, m1 ≤ f a - fBar a) (hM1 : ∀ a, f a - fBar a ≤ M1)
    (hm2 : ∀ a, m2 ≤ fBar a - fHat a) (hM2 : ∀ a, fBar a - fHat a ≤ M2) :
    |gibbsKLReal ν μ f - gibbsKLReal ν μ fHat| ≤ (M1 - m1) + (M2 - m2) := by
  have hsplit : gibbsKLReal ν μ f - gibbsKLReal ν μ fHat =
      (gibbsKLReal ν μ f - gibbsKLReal ν μ fBar) +
        (gibbsKLReal ν μ fBar - gibbsKLReal ν μ fHat) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_gibbsKLReal_sub_le hμν hllr hfμ hfBarμ hfν hfBarν hm1 hM1)
    (abs_gibbsKLReal_sub_le hμν hllr hfBarμ hfHatμ hfBarν hfHatν hm2 hM2))

/-- Intermediate-potential oscillation bound for `gibbsKLReal` without requiring integrability of
the intermediate function `fBar` itself. -/
theorem abs_gibbsKLReal_sub_le_of_intermediate {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν] [NeZero ν]
    {f fHat : α → ℝ} (fBar : α → ℝ)
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hfμ : Integrable f μ) (hfHatμ : Integrable fHat μ)
    (hfν : Integrable (fun a ↦ Real.exp (f a)) ν)
    (hfHatν : Integrable (fun a ↦ Real.exp (fHat a)) ν)
    {m1 M1 m2 M2 : ℝ}
    (hm1 : ∀ a, m1 ≤ f a - fBar a) (hM1 : ∀ a, f a - fBar a ≤ M1)
    (hm2 : ∀ a, m2 ≤ fBar a - fHat a) (hM2 : ∀ a, fBar a - fHat a ≤ M2) :
    |gibbsKLReal ν μ f - gibbsKLReal ν μ fHat| ≤ (M1 - m1) + (M2 - m2) := by
  have hsum : (M1 - m1) + (M2 - m2) = (M1 + M2) - (m1 + m2) := by ring
  rw [hsum]
  exact abs_gibbsKLReal_sub_le hμν hllr hfμ hfHatμ hfν hfHatν
    (fun a ↦ by linarith [hm1 a, hm2 a]) (fun a ↦ by linarith [hM1 a, hM2 a])

/-! ### Specializations to Bounded Measurable Potentials on Finite Base Measures -/

/-- Exact decomposition of `gibbsKLReal ν μ g` on a finite nonzero base measure $\nu$ for any
bounded measurable potential $g$, discharging integrability automatically. -/
lemma gibbsKLReal_eq_of_bounded {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [NeZero ν]
    {g : α → ℝ} (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hg_meas : Measurable g) (hg_bdd : ∃ B, ∀ a, |g a| ≤ B) :
    gibbsKLReal ν μ g =
      (∫ a, llr μ ν a ∂μ) - (∫ a, g a ∂μ) + Real.log (partitionFunction ν g) := by
  rcases hg_bdd with ⟨B, hB⟩
  exact gibbsKLReal_eq hμν hllr (integrable_of_abs_le hg_meas hB)
    (integrable_exp_of_abs_le hg_meas hB)

/-- Single-step Gibbs KL-divergence perturbation bound for bounded measurable potentials on a
finite nonzero base measure $\nu$, requiring zero explicit potential-integrability hypotheses. -/
theorem abs_gibbsKLReal_sub_le_of_bounded {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [NeZero ν]
    {g h : α → ℝ} (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_bdd : ∃ B, ∀ a, |g a| ≤ B) (hh_bdd : ∃ B, ∀ a, |h a| ≤ B)
    {cMin cMax : ℝ} (hMin : ∀ a, cMin ≤ g a - h a) (hMax : ∀ a, g a - h a ≤ cMax) :
    |gibbsKLReal ν μ g - gibbsKLReal ν μ h| ≤ cMax - cMin := by
  rcases hg_bdd with ⟨Bg, hBg⟩; rcases hh_bdd with ⟨Bh, hBh⟩
  exact abs_gibbsKLReal_sub_le hμν hllr
    (integrable_of_abs_le hg_meas hBg) (integrable_of_abs_le hh_meas hBh)
    (integrable_exp_of_abs_le hg_meas hBg) (integrable_exp_of_abs_le hh_meas hBh) hMin hMax

/-- Two-step Gibbs KL-divergence perturbation bound for bounded measurable potentials $f, \hat{f}$
on a finite nonzero base measure $\nu$ via an intermediate function $\overline{f}$, requiring zero
explicit integrability hypotheses on $f$, $\overline{f}$, or $\hat{f}$. -/
theorem abs_gibbsKLReal_sub_le_two_step_of_bounded {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [NeZero ν]
    {f fHat : α → ℝ} (fBar : α → ℝ)
    (hμν : μ ≪ ν) (hllr : Integrable (llr μ ν) μ)
    (hf_meas : Measurable f) (hfHat_meas : Measurable fHat)
    (hf_bdd : ∃ B, ∀ a, |f a| ≤ B) (hfHat_bdd : ∃ B, ∀ a, |fHat a| ≤ B)
    {m1 M1 m2 M2 : ℝ}
    (hm1 : ∀ a, m1 ≤ f a - fBar a) (hM1 : ∀ a, f a - fBar a ≤ M1)
    (hm2 : ∀ a, m2 ≤ fBar a - fHat a) (hM2 : ∀ a, fBar a - fHat a ≤ M2) :
    |gibbsKLReal ν μ f - gibbsKLReal ν μ fHat| ≤ (M1 - m1) + (M2 - m2) := by
  rcases hf_bdd with ⟨Bf, hBf⟩; rcases hfHat_bdd with ⟨BfHat, hBfHat⟩
  exact abs_gibbsKLReal_sub_le_of_intermediate fBar hμν hllr
    (integrable_of_abs_le hf_meas hBf) (integrable_of_abs_le hfHat_meas hBfHat)
    (integrable_exp_of_abs_le hf_meas hBf) (integrable_exp_of_abs_le hfHat_meas hBfHat)
    hm1 hM1 hm2 hM2

/-! ### Jensen Expectation Perturbation Wrappers over Replay-Buffer Measures -/

private lemma abs_integral_sub_integral_le_ae {Ω : Type*} [MeasurableSpace Ω]
    {𝒟 : Measure Ω} [IsProbabilityMeasure 𝒟] {F G : Ω → ℝ}
    (hF : Integrable F 𝒟) (hG : Integrable G 𝒟) {B : ℝ} (hB : ∀ᵐ o ∂𝒟, |F o - G o| ≤ B) :
    |(∫ o, F o ∂𝒟) - (∫ o, G o ∂𝒟)| ≤ B := by
  calc
    |(∫ o, F o ∂𝒟) - (∫ o, G o ∂𝒟)|
      = |∫ o, (F o - G o) ∂𝒟| := by rw [integral_sub hF hG]
    _ ≤ ∫ o, |F o - G o| ∂𝒟 := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, B ∂𝒟 := integral_mono_ae (hF.sub hG).abs (integrable_const B) hB
    _ = B := by simp

/-- Pointwise Jensen expectation perturbation bound over $(\Omega, \mathcal{D})$: if
$|F(o) - G(o)| \le B$ for every $o \in \Omega$, then
$|(\int F\,d\mathcal{D}) - (\int G\,d\mathcal{D})| \le B$. -/
theorem abs_integral_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {𝒟 : Measure Ω} [IsProbabilityMeasure 𝒟] {F G : Ω → ℝ}
    (hF : Integrable F 𝒟) (hG : Integrable G 𝒟) {B : ℝ} (hB : ∀ o, |F o - G o| ≤ B) :
    |(∫ o, F o ∂𝒟) - (∫ o, G o ∂𝒟)| ≤ B :=
  abs_integral_sub_integral_le_ae hF hG (ae_of_all 𝒟 hB)

/-- Replay-buffer expectation perturbation bound for `expectedGibbsKL`: if the per-observation
Gibbs KL-divergence difference is uniformly bounded by $B$, then the difference of their
expectations under $\mathcal{D}$ is also bounded by $B$. -/
theorem abs_expectedGibbsKL_sub_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {𝒟 : Measure Ω} [IsProbabilityMeasure 𝒟] {ν : Measure α}
    {π : Ω → Measure α} {F G : Ω → α → ℝ}
    (hF : Integrable (fun o ↦ gibbsKLReal ν (π o) (F o)) 𝒟)
    (hG : Integrable (fun o ↦ gibbsKLReal ν (π o) (G o)) 𝒟)
    {B : ℝ} (hB : ∀ o, |gibbsKLReal ν (π o) (F o) - gibbsKLReal ν (π o) (G o)| ≤ B) :
    |expectedGibbsKL 𝒟 ν π F - expectedGibbsKL 𝒟 ν π G| ≤ B :=
  abs_integral_sub_integral_le hF hG hB

end

end Papers.arxiv_2312_04371
