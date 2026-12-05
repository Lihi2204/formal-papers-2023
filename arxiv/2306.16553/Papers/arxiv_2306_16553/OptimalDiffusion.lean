module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2306_16553.GeometricInfluencer

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Optimal Opinion Diffusion and Bang-Bang Switching Control

This module formalizes Example 4.3 of `arXiv:2306.16553v1` under standard Lean axioms: a single
community ($K = 1$) with initial public opinion $P_{\mathrm{mkv}}(0) = 0$, peer weight
$c \in (0, 1)$, influencer weight $c^0 = 1 - c$, and a two-state Markov major influencer starting
at $X^0(0) = 0$ with fixed forgetting rate $\alpha \in (0, 1)$ and controlled promotion rate
$\beta \in [0, 1]$. We derive the exact expected step difference
$\mathbb{E}[P_{\mathrm{mkv}}(s) - X^0(s)]$, both Case I ($\alpha + \beta = 1 - c$) and Case II
($\alpha + \beta \neq 1 - c$) closed forms, the discounted net-benefit series $g(\beta)$, its
rational form, strict decrease and strict convexity on $[0, 1]$, the bang-bang optimal control
thresholds for both the $s \ge 1$ and $s \ge 0$ indexing conventions, almost sure non-diffusion
at $\beta = 0$, and the canonical-model counterexample witnessing the missing factor of $\rho$ in
the printed threshold.

## Main declarations

* `Papers.«arxiv-2306.16553».q01Pow`,
  `Papers.«arxiv-2306.16553».twoState_diracZero_prob_one_eq_q01Pow`,
  `Papers.«arxiv-2306.16553».diffusionStepDiff`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_integral_diff_eq`: $t$-step transition probability
  $q^{(t)}_{0,1}$ from $X^0(0) = 0$ and exact integral formula for
  $\mathbb{E}[P_{\mathrm{mkv}}(t) - X^0(t)]$.
* `Papers.«arxiv-2306.16553».diffusionStepDiff_case_eq`,
  `Papers.«arxiv-2306.16553».diffusionStepDiff_case_ne`: closed-form step differences in Case I
  ($\alpha + \beta = 1 - c$) and Case II ($\alpha + \beta \neq 1 - c$).
* `Papers.«arxiv-2306.16553».diffusionNetBenefit`,
  `Papers.«arxiv-2306.16553».hasSum_optimalDiffusion_discounted_diff`,
  `Papers.«arxiv-2306.16553».tsum_optimalDiffusion_discounted_diff_eq`,
  `Papers.«arxiv-2306.16553».diffusionNetBenefit_eq_inv_one_add_mul`: discounted net-benefit
  series $g(\beta) = -\frac{\beta}{1 - \rho c}\frac{\rho}{1 - \rho(1 - \alpha - \beta)}$ and its
  rational representation.
* `Papers.«arxiv-2306.16553».strictAntiOn_diffusionNetBenefit`,
  `Papers.«arxiv-2306.16553».strictConvexOn_diffusionNetBenefit`: strict decrease and strict
  convexity of $g$ on $[0, 1]$.
* `Papers.«arxiv-2306.16553».diffusionObjective`,
  `Papers.«arxiv-2306.16553».diffusionThreshold`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_bangBang_zero`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_beta_zero_no_diffusion`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_bangBang_one`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_bangBang_tie`: bang-bang optimal control for the
  $s \ge 1$ objective with exact threshold $\frac{1 - \rho}{(1 - \rho c)(1 + \alpha \rho)}$ and
  almost sure non-diffusion when $\beta = 0$.
* `Papers.«arxiv-2306.16553».diffusionObjectiveZeroStart`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_zeroStart_bangBang`,
  `Papers.«arxiv-2306.16553».optimalDiffusion_threshold_erratum`: bang-bang optimal control under
  the $s \ge 0$ missed-opportunity convention with threshold
  $\frac{\rho(1 - \rho)}{(1 - \rho c)(1 + \alpha \rho)}$ and canonical-model counterexample.

## Source correspondence

* Subsection 4.1, Example 4.3 (lines 1112--1190): optimal opinion diffusion control problem,
  Case I & Case II step formulas, discounted series $g(\beta)$, strict convexity, and bang-bang
  maximizer characterization.

## Formalization notes

In Example 4.3 of `arXiv:2306.16553v1`, line 1118 defines the influencer's objective starting at
$s = 1$: $\sup_{\beta \in [0, 1]} \sum_{s=1}^\infty \rho^s \mathbb{E}[P_{\mathrm{mkv}}(s) -
X^0(s) + \theta \beta]$. Since $\sum_{s=1}^\infty \rho^s \theta \beta = \frac{\rho}{1 - \rho}
\theta \beta$, the reduced objective is $g(\beta) + \frac{\rho}{1 - \rho}\theta \beta$, whose
bang-bang switching threshold is $\theta = \frac{1 - \rho}{(1 - \rho c)(1 + \alpha \rho)}$
(`diffusionThreshold`). Line 1177 instead writes $g(\beta) + \frac{\theta}{1 - \rho}\beta$
(corresponding to indexing the missed-opportunity term from $s = 0$, since
$P_{\mathrm{mkv}}(0) - X^0(0) = 0$), yielding the threshold
$\frac{\rho(1 - \rho)}{(1 - \rho c)(1 + \alpha \rho)}$ in lines 1182--1188. At
$\alpha = c = \rho = 1/2$ and $\theta = 3/8$, $\theta > 4/15$ exceeds the printed threshold, yet
the line-1118 objective at $\beta = 1$ equals $-19/120 < 0$ and is uniquely maximized at
$\beta = 0$ (`optimalDiffusion_threshold_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Finset Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ProbabilityTheory

private lemma fin1_fin2_zero_or_one (x : Fin 1 → Fin 2) :
    x = (fun _ ↦ 0) ∨ x = (fun _ ↦ 1) := by
  rcases (by generalize hz : x 0 = z; fin_cases z <;> simp : x 0 = 0 ∨ x 0 = 1) with h0 | h1
  · left; ext i; rw [Subsingleton.elim i 0, h0]
  · right; ext i; rw [Subsingleton.elim i 0, h1]

private lemma singleton_zero_ne_one' :
    (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) :=
  fun h ↦ Fin.zero_ne_one (congrFun h 0)

/-! ### Transition probability from state `0` and expected step difference -/

section StepDifference

/-- Exact $t$-step transition probability $q^{(t)}_{0,1} = \frac{\beta}{\alpha + \beta}
(1 - (1 - \alpha - \beta)^t)$ from state `0` to state `1`. -/
def q01Pow (α β : ℝ) (t : ℕ) : ℝ :=
  (β / (α + β)) * (1 - (1 - α - β) ^ t)

lemma q01Pow_def (α β : ℝ) (t : ℕ) :
    q01Pow α β t = (β / (α + β)) * (1 - (1 - α - β) ^ t) := by rfl

@[simp, grind =] lemma q01Pow_zero (α β : ℝ) : q01Pow α β 0 = 0 := by
  simp [q01Pow_def]

@[simp, grind =] lemma q01Pow_zero_beta (α : ℝ) (t : ℕ) : q01Pow α 0 t = 0 := by
  simp [q01Pow_def]

private lemma q01Pow_sub_succ {α β : ℝ} (hαβ : α + β ≠ 0) (t : ℕ) :
    q01Pow α β t - q01Pow α β (t + 1) = -β * (1 - α - β) ^ t := by
  rw [q01Pow_def, q01Pow_def, pow_succ]
  field_simp [hαβ]; ring

/-- Distribution and expectation of $X^0(t)$ when the two-state Markov influencer starts
deterministically at $X^0(0) = 0$: $\mathbb{P}(X^0(t) = 1) = \mathbb{E}[X^0(t)] =
q^{(t)}_{0,1}$. -/
theorem twoState_diracZero_prob_one_eq_q01Pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : unitInterval}
    (hαβ : 0 < (α : ℝ) + (β : ℝ)) {X0 : ℕ → Ω → Fin 1 → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P)
    (hX0_m : ∀ t, Measurable (X0 t)) (t : ℕ) :
    P.real {ω | X0 t ω 0 = 1} = q01Pow α β t ∧
      ∫ ω, opinionVal (X0 t ω 0) ∂P = q01Pow α β t := by
  let s0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let s1 : Fin 1 → Fin 2 := fun _ ↦ 1
  let κ := Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β)
  have hset_eq : {ω | X0 t ω 0 = 1} = {ω | X0 t ω = s1} := by
    ext ω; simp only [Set.mem_ofPred_eq, funext_iff, s1]
    exact ⟨fun h i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ h 0⟩
  have hprob : P.real {ω | X0 t ω = s1} = q01Pow α β t := by
    have hpre : P.real {ω | X0 t ω = s1} =
        (markovChainLaw (Measure.dirac s0) κ).real {w | w t = s1} :=
      hX0.measureReal_eq (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)
    rw [hpre, measureReal_def,
      Measure.markovChainLaw_setOf_apply_eq_comp (ν := Measure.dirac s0) (κ := κ) t s1,
      Measure.dirac_bind (κ ^ t).measurable s0, twoStateInfluencerKernel_pow_zero_one hαβ t,
      q01Pow_def]
  refine ⟨by rwa [hset_eq], ?_⟩
  have hind : (fun ω ↦ opinionVal (X0 t ω 0)) =
      {ω | X0 t ω = s1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases fin1_fin2_zero_or_one (X0 t ω) with h0 | h1
    · simp [Set.indicator, s1, h0, singleton_zero_ne_one']
    · simp [Set.indicator, s1, h1]
  rw [hind, integral_indicator_const _ (measurableSet_eq_fun (hX0_m t) measurable_const),
    smul_eq_mul, mul_one, hprob]

/-- Expected difference $\mathbb{E}[P_{\mathrm{mkv}}(t) - X^0(t)] =
(1 - c) \sum_{s=0}^{t-1} c^s q^{(t - 1 - s)}_{0,1} - q^{(t)}_{0,1}$ at step $t$. -/
def diffusionStepDiff (α c β : ℝ) (t : ℕ) : ℝ :=
  (1 - c) * (∑ s ∈ Finset.range t, c ^ s * q01Pow α β (t - 1 - s)) - q01Pow α β t

lemma diffusionStepDiff_def (α c β : ℝ) (t : ℕ) :
    diffusionStepDiff α c β t =
      (1 - c) * (∑ s ∈ Finset.range t, c ^ s * q01Pow α β (t - 1 - s)) - q01Pow α β t := by rfl

@[simp, grind =] lemma diffusionStepDiff_zero (α c β : ℝ) :
    diffusionStepDiff α c β 0 = 0 := by
  simp [diffusionStepDiff_def]

/-- Equivalent reflected-index form
$(1 - c) \sum_{k=0}^{t-1} c^{t - 1 - k} q^{(k)}_{0,1} - q^{(t)}_{0,1}$ of `diffusionStepDiff`. -/
theorem diffusionStepDiff_eq_reflect (α c β : ℝ) (t : ℕ) :
    (1 - c) * (∑ k ∈ Finset.range t, c ^ (t - 1 - k) * q01Pow α β k) - q01Pow α β t =
      diffusionStepDiff α c β t := by
  rw [diffusionStepDiff_def]; congr 2
  refine Finset.sum_bij (fun k _ ↦ t - 1 - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun s hs ↦ ⟨t - 1 - s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega),
      by have := Finset.mem_range.mp hs; omega⟩)
    fun k hk ↦ by have := Finset.mem_range.mp hk; rw [show t - 1 - (t - 1 - k) = k by omega]

private lemma integrable_and_integral_range_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ s, Integrable (f s) P) (d : ℕ) :
    Integrable (fun ω ↦ ∑ s ∈ Finset.range d, f s ω) P ∧
      ∫ ω, (∑ s ∈ Finset.range d, f s ω) ∂P = ∑ s ∈ Finset.range d, ∫ ω, f s ω ∂P := by
  induction d with
  | zero => simp
  | succ d ih =>
      simp_rw [Finset.sum_range_succ]
      exact ⟨ih.1.add (hf d), by rw [integral_add ih.1 (hf d), ih.2]⟩

private lemma optimalDiffusion_diff_ae_and_integrable {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ}
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0) (t : ℕ) :
    (∀ᵐ ω ∂P, mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B t ω 0 -
        opinionVal (X0 t ω 0) =
      (1 - c) * (∑ s ∈ Finset.range t, c ^ s * opinionVal (X0 (t - 1 - s) ω 0)) -
        opinionVal (X0 t ω 0)) ∧
    Integrable (fun ω ↦ mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B t ω 0 -
      opinionVal (X0 t ω 0)) P := by
  let C1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let C0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 - c
  have hcomm1 : P.real {ω | (χ 0 ω).community = 0} = 1 := by
    simpa using sum_community_probReal_eq_one P hlin.measurable_features
  have hC_eq : linearPeerMatrix P C1 (χ 0) = C1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [C1, hcomm1]
  have hC0_eq : linearInfluencerMatrix P C0 (χ 0) = C0 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [C0, hcomm1]
  have hp0_eq : (fun k : Fin 1 ↦ P.real {ω' | (χ 0 ω').initOpinion = 1 ∧
      (χ 0 ω').community = k}) = 0 := by
    ext k; rw [Subsingleton.elim k 0, Pi.zero_apply,
      show {ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = 0} =
        {ω' | (χ 0 ω').initOpinion = 1} by ext ω'; simp [Subsingleton.elim ((χ 0 ω').community) 0],
      hinit]
  have hpow_mulVec (s : ℕ) (v : Fin 1 → ℝ) : ((C1 ^ s).mulVec v) 0 = c ^ s * v 0 := by
    induction s with
    | zero => simp [Matrix.one_mulVec]
    | succ s ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        simp only [C1, Matrix.of_apply, ih]; ring
  have hae : ∀ᵐ ω ∂P, mkvPublicOpinion P C1 χ X0 B t ω 0 - opinionVal (X0 t ω 0) =
      (1 - c) * (∑ s ∈ Finset.range t, c ^ s * opinionVal (X0 (t - 1 - s) ω 0)) -
        opinionVal (X0 t ω 0) := by
    filter_upwards [mkvPublicOpinion_ae_eq_linearMkvProcess hiid hclocks hlin t] with ω hω
    have h0 := congrFun hω 0
    rw [hC_eq, hp0_eq, linearMkvProcess_eq_add_sum, Pi.add_apply, Matrix.mulVec_zero,
      Pi.zero_apply, zero_add, Finset.sum_apply] at h0
    rw [h0, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hpow_mulVec, weightedInfluencerProcess_def, hC0_eq]
    simp [C0, Matrix.mulVec, dotProduct]; ring
  have hop_int (k : ℕ) : Integrable (fun ω ↦ opinionVal (X0 k ω 0)) P :=
    Integrable.of_bound
      (measurable_opinionVal.comp ((measurable_pi_apply 0).comp (hiid.2.1 k))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _)
  have hsum_int := (integrable_and_integral_range_sum
    (fun s ω ↦ c ^ s * opinionVal (X0 (t - 1 - s) ω 0))
    (fun s ↦ (hop_int _).const_mul (c ^ s)) t).1
  exact ⟨hae, ((hsum_int.const_mul (1 - c)).sub (hop_int t)).congr (hae.mono fun _ h ↦ h.symm)⟩

/-- Exact integral formula $\mathbb{E}[P_{\mathrm{mkv}}(t) - X^0(t)] =
\mathrm{diffusionStepDiff}(\alpha, c, \beta, t)$ for the single-community linear mean-field model
starting from $P_{\mathrm{mkv}}(0) = 0$ and $X^0(0) = 0$ with $c^0 = 1 - c$. -/
theorem optimalDiffusion_integral_diff_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hαβ : 0 < (α : ℝ) + (β : ℝ)) {c : ℝ}
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) (t : ℕ) :
    ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B t ω 0 -
        opinionVal (X0 t ω 0)) ∂P =
      diffusionStepDiff α c β t := by
  have ⟨hae, _⟩ := optimalDiffusion_diff_ae_and_integrable hiid hclocks hlin hinit t
  rw [integral_congr_ae hae]
  have hop_int (k : ℕ) : Integrable (fun ω ↦ opinionVal (X0 k ω 0)) P :=
    Integrable.of_bound
      (measurable_opinionVal.comp ((measurable_pi_apply 0).comp (hiid.2.1 k))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_range_sum
    (fun s ω ↦ c ^ s * opinionVal (X0 (t - 1 - s) ω 0))
    (fun s ↦ (hop_int _).const_mul (c ^ s)) t
  rw [integral_sub (hsum_int.const_mul (1 - c)) (hop_int t), integral_const_mul, hsum_eq,
    (twoState_diracZero_prob_one_eq_q01Pow hαβ hX0 hiid.2.1 t).2, diffusionStepDiff_def]
  congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, (twoState_diracZero_prob_one_eq_q01Pow hαβ hX0 hiid.2.1 _).2]

/-! ### Case I, Case II, and discounted net-benefit series $g(\beta)$ -/

private lemma diffusionStepDiff_succ {α c β : ℝ} (hαβ : α + β ≠ 0) (t : ℕ) :
    diffusionStepDiff α c β (t + 1) =
      c * diffusionStepDiff α c β t - β * (1 - α - β) ^ t := by
  have hshift : (∑ s ∈ Finset.range (t + 1), c ^ s * q01Pow α β (t - s)) =
      q01Pow α β t + c * ∑ s ∈ Finset.range t, c ^ s * q01Pow α β (t - 1 - s) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_succ', show t - (s + 1) = t - 1 - s by omega]; ring
  have hsub := q01Pow_sub_succ (β := β) hαβ t
  rw [diffusionStepDiff_def, Nat.add_sub_cancel, hshift, diffusionStepDiff_def]
  linear_combination hsub

/-- Case I ($\alpha + \beta = 1 - c$): for all $t \ge 0$,
$\mathrm{diffusionStepDiff}(\alpha, c, \beta, t) = -\beta t c^{t - 1}$ (nonpositive whenever
$\beta \ge 0$ and $c \ge 0$). -/
theorem diffusionStepDiff_case_eq {α c β : ℝ} (hαβ : 0 < α + β) (heq : α + β = 1 - c) (t : ℕ) :
    diffusionStepDiff α c β t = -β * (t : ℝ) * c ^ (t - 1) := by
  have hrc : 1 - α - β = c := by linarith
  induction t with
  | zero => simp
  | succ m ih =>
      rw [diffusionStepDiff_succ hαβ.ne' m, ih, hrc, Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, pow_succ']; push_cast; ring

/-- Case I nonpositivity: when $\alpha + \beta = 1 - c > 0$, $\beta \ge 0$, and $c \ge 0$,
every step difference is nonpositive. -/
theorem diffusionStepDiff_case_eq_nonpos {α c β : ℝ} (hαβ : 0 < α + β) (heq : α + β = 1 - c)
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (t : ℕ) :
    diffusionStepDiff α c β t ≤ 0 := by
  rw [diffusionStepDiff_case_eq hαβ heq t]
  have : 0 ≤ β * (t : ℝ) * c ^ (t - 1) := by positivity
  linarith

/-- Case II ($\alpha + \beta \neq 1 - c$): for all $t \ge 0$,
$\mathrm{diffusionStepDiff}(\alpha, c, \beta, t) =
\frac{\beta}{1 - \alpha - \beta - c} (c^t - (1 - \alpha - \beta)^t)$. -/
theorem diffusionStepDiff_case_ne {α c β : ℝ} (hαβ : 0 < α + β) (hne : α + β ≠ 1 - c) (t : ℕ) :
    diffusionStepDiff α c β t =
      (β / (1 - α - β - c)) * (c ^ t - (1 - α - β) ^ t) := by
  have hd : 1 - α - β - c ≠ 0 := fun h0 ↦ hne (by linarith)
  induction t with
  | zero => simp
  | succ m ih =>
      rw [diffusionStepDiff_succ hαβ.ne' m, ih, pow_succ, pow_succ]
      generalize 1 - α - β = r at hd ⊢
      field_simp [hd]; ring

/-- Closed-form discounted net benefit
$g(\beta) = -\frac{\beta}{1 - \rho c} \frac{\rho}{1 - \rho (1 - \alpha - \beta)}$. -/
def diffusionNetBenefit (α c ρ β : ℝ) : ℝ :=
  -(β / (1 - ρ * c)) * (ρ / (1 - ρ * (1 - α - β)))

lemma diffusionNetBenefit_def (α c ρ β : ℝ) :
    diffusionNetBenefit α c ρ β =
      -(β / (1 - ρ * c)) * (ρ / (1 - ρ * (1 - α - β))) := by rfl

/-- Exact summation $\sum_{s=0}^\infty \rho^{s+1} \mathrm{diffusionStepDiff}(\alpha, c, \beta,
s + 1) = g(\beta)$ across both Case I ($\alpha + \beta = 1 - c$) and Case II
($\alpha + \beta \neq 1 - c$). -/
theorem hasSum_diffusionNetBenefit {α c ρ β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : β ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    HasSum (fun s : ℕ ↦ ρ ^ (s + 1) * diffusionStepDiff α c β (s + 1))
      (diffusionNetBenefit α c ρ β) := by
  have hαβ : 0 < α + β := by linarith [hβ.1]
  let r : ℝ := 1 - α - β
  have hr_abs : |r| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [r]; linarith [hβ.2], by dsimp [r]; linarith [hβ.1]⟩
  have hρc_lt : ‖ρ * c‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ.1.le hc.1.le)]
    nlinarith [hρ.1, hρ.2, hc.1, hc.2]
  have hρr_lt : ‖ρ * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1.le]
    exact (mul_le_mul_of_nonneg_left hr_abs hρ.1.le).trans_lt (by linarith [hρ.2])
  have h1ρc : 1 - ρ * c ≠ 0 := by
    have := (abs_lt.mp (by rwa [Real.norm_eq_abs] at hρc_lt)).2; linarith
  have h1cρ : 1 - c * ρ ≠ 0 := by rw [mul_comm]; exact h1ρc
  have h1ρr : 1 - ρ * r ≠ 0 := by
    have := (abs_lt.mp (by rwa [Real.norm_eq_abs] at hρr_lt)).2; linarith
  have h1rρ : 1 - r * ρ ≠ 0 := by rw [mul_comm]; exact h1ρr
  by_cases heq : α + β = 1 - c
  · have hrc : r = c := by dsimp [r]; linarith
    simp_rw [diffusionStepDiff_case_eq hαβ heq, Nat.add_sub_cancel,
      show ∀ s : ℕ, ρ ^ (s + 1) * (-β * ((s + 1 : ℕ) : ℝ) * c ^ s) =
        (-β * ρ) * ((s : ℝ) * (ρ * c) ^ s + (ρ * c) ^ s) from fun s ↦ by
        rw [pow_succ', mul_pow]; push_cast; ring]
    have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hρc_lt).add
      (hasSum_geometric_of_norm_lt_one hρc_lt)).mul_left (-β * ρ)
    have hval : (-β * ρ) * (ρ * c / (1 - ρ * c) ^ 2 + (1 - ρ * c)⁻¹) =
        diffusionNetBenefit α c ρ β := by
      rw [diffusionNetBenefit_def, show 1 - α - β = r from rfl, hrc, inv_eq_one_div]
      field_simp [h1ρc, h1cρ]; ring
    rwa [← hval]
  · have hd : r - c ≠ 0 := fun h0 ↦ heq (by dsimp [r] at h0; linarith)
    simp_rw [diffusionStepDiff_case_ne hαβ heq, show 1 - α - β = r from rfl,
      show ∀ s : ℕ, ρ ^ (s + 1) * ((β / (r - c)) * (c ^ (s + 1) - r ^ (s + 1))) =
        (β * ρ * c / (r - c)) * (ρ * c) ^ s - (β * ρ * r / (r - c)) * (ρ * r) ^ s from fun s ↦ by
        rw [pow_succ', pow_succ', pow_succ', mul_pow, mul_pow]; ring]
    have hs := ((hasSum_geometric_of_norm_lt_one hρc_lt).mul_left (β * ρ * c / (r - c))).sub
      ((hasSum_geometric_of_norm_lt_one hρr_lt).mul_left (β * ρ * r / (r - c)))
    have hval : (β * ρ * c / (r - c)) * (1 - ρ * c)⁻¹ -
        (β * ρ * r / (r - c)) * (1 - ρ * r)⁻¹ = diffusionNetBenefit α c ρ β := by
      rw [diffusionNetBenefit_def, show 1 - α - β = r from rfl, inv_eq_one_div, inv_eq_one_div]
      field_simp [hd, h1ρc, h1cρ, h1ρr, h1rρ]; ring
    rwa [← hval]

/-- Integral-level `HasSum` for the discounted expected opinion-minus-influencer difference
$\sum_{s=1}^\infty \rho^s \mathbb{E}[P_{\mathrm{mkv}}(s) - X^0(s)] = g(\beta)$. -/
theorem hasSum_optimalDiffusion_discounted_diff {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    HasSum (fun s : ℕ ↦ ρ ^ (s + 1) *
        ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
          opinionVal (X0 (s + 1) ω 0)) ∂P)
      (diffusionNetBenefit α c ρ β) := by
  have hαβ : 0 < (α : ℝ) + (β : ℝ) := by linarith [β.2.1]
  simp_rw [optimalDiffusion_integral_diff_eq hαβ hiid hclocks hlin hinit hX0]
  exact hasSum_diffusionNetBenefit hα0 hα1 ⟨β.2.1, β.2.2⟩ hc hρ

/-- Summability of the discounted expected differences
$\rho^{s+1} \mathbb{E}[P_{\mathrm{mkv}}(s + 1) - X^0(s + 1)]$. -/
theorem summable_optimalDiffusion_discounted_diff {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    Summable (fun s : ℕ ↦ ρ ^ (s + 1) *
      ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
        opinionVal (X0 (s + 1) ω 0)) ∂P) :=
  (hasSum_optimalDiffusion_discounted_diff hα0 hα1 hc hρ hiid hclocks hlin hinit hX0).summable

/-- Evaluation of the `tsum` of discounted expected differences to `diffusionNetBenefit`. -/
theorem tsum_optimalDiffusion_discounted_diff_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    (∑' s : ℕ, ρ ^ (s + 1) *
        ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
          opinionVal (X0 (s + 1) ω 0)) ∂P) =
      diffusionNetBenefit α c ρ β :=
  (hasSum_optimalDiffusion_discounted_diff hα0 hα1 hc hρ hiid hclocks hlin hinit hX0).tsum_eq

end StepDifference

/-! ### Rational representation, strict monotonicity, convexity, and bang-bang optimal control -/

section ConvexityAndBangBang

/-- Rational decomposition $g(\beta) = \frac{1}{1 - \rho c}
\left(\frac{1}{1 + \frac{\rho}{1 - \rho + \alpha \rho} \beta} - 1\right)$ with positive slope
parameter $M = \frac{\rho}{1 - \rho + \alpha \rho} > 0$. -/
theorem diffusionNetBenefit_eq_inv_one_add_mul {α c ρ β : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (hβ0 : 0 ≤ β) :
    0 < ρ / (1 - ρ + α * ρ) ∧
      diffusionNetBenefit α c ρ β =
        (1 - ρ * c)⁻¹ * ((1 + (ρ / (1 - ρ + α * ρ)) * β)⁻¹ - 1) := by
  have hd_pos : 0 < 1 - ρ + α * ρ := by nlinarith [hρ.1, hρ.2, hα0]
  have hd_ne : 1 - ρ + α * ρ ≠ 0 := hd_pos.ne'
  have hd_ne' : 1 - ρ + ρ * α ≠ 0 := by rw [mul_comm]; exact hd_ne
  have hM_pos : 0 < ρ / (1 - ρ + α * ρ) := div_pos hρ.1 hd_pos
  have h1ρc : 1 - ρ * c ≠ 0 := by nlinarith [hρ.1, hρ.2, hc.1, hc.2]
  have h1cρ : 1 - c * ρ ≠ 0 := by rw [mul_comm]; exact h1ρc
  have hfac : 1 - ρ * (1 - α - β) =
      (1 - ρ + α * ρ) * (1 + (ρ / (1 - ρ + α * ρ)) * β) := by
    field_simp [hd_ne, hd_ne']; ring
  refine ⟨hM_pos, ?_⟩
  rw [diffusionNetBenefit_def, hfac]
  have h1Mβ : 1 + (ρ / (1 - ρ + α * ρ)) * β ≠ 0 := by positivity
  have hw : (1 - ρ + α * ρ) * ((1 + (ρ / (1 - ρ + α * ρ)) * β) - 1) = ρ * β := by
    field_simp [hd_ne, hd_ne']; ring
  generalize 1 + (ρ / (1 - ρ + α * ρ)) * β = w at h1Mβ hw ⊢
  rw [inv_eq_one_div, inv_eq_one_div]
  field_simp [hd_ne, hd_ne', h1ρc, h1cρ, h1Mβ]; linear_combination hw

@[simp, grind =] lemma diffusionNetBenefit_zero (α c ρ : ℝ) :
    diffusionNetBenefit α c ρ 0 = 0 := by
  simp [diffusionNetBenefit_def]

/-- Nonpositivity $g(\beta) \le 0$ on $[0, 1]$. -/
theorem diffusionNetBenefit_nonpos {α c ρ β : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (hβ0 : 0 ≤ β) :
    diffusionNetBenefit α c ρ β ≤ 0 := by
  obtain ⟨hM, hform⟩ := diffusionNetBenefit_eq_inv_one_add_mul hα0 hc hρ hβ0
  rw [hform]
  have h1ρc : 0 < 1 - ρ * c := by nlinarith [hρ.1, hρ.2, hc.1, hc.2]
  have hinv_le : (1 + (ρ / (1 - ρ + α * ρ)) * β)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [hM, hβ0])
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1ρc.le) (sub_nonpos.mpr hinv_le)

/-- Strict decrease (`StrictAntiOn`) of $g(\beta)$ on $[0, 1]$. -/
theorem strictAntiOn_diffusionNetBenefit {α c ρ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    StrictAntiOn (diffusionNetBenefit α c ρ) (Set.Icc 0 1) := by
  rintro x ⟨hx0, _⟩ y ⟨hy0, _⟩ hxy
  obtain ⟨hM, hfx⟩ := diffusionNetBenefit_eq_inv_one_add_mul hα0 hc hρ hx0
  obtain ⟨_, hfy⟩ := diffusionNetBenefit_eq_inv_one_add_mul hα0 hc hρ hy0
  rw [hfx, hfy]
  have h1ρc : 0 < (1 - ρ * c)⁻¹ := inv_pos.mpr (by nlinarith [hρ.1, hρ.2, hc.1, hc.2])
  refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) h1ρc
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- Strict convexity (`StrictConvexOn`) of $g(\beta)$ on $[0, 1]$. -/
theorem strictConvexOn_diffusionNetBenefit {α c ρ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ (Set.Icc 0 1) (diffusionNetBenefit α c ρ) := by
  refine LinearOrder.strictConvexOn_of_lt (convex_Icc 0 1) ?_
  intro x hx y hy hxy a b ha hb hab
  have hcomb_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)
  obtain ⟨hM, hfx⟩ := diffusionNetBenefit_eq_inv_one_add_mul hα0 hc hρ hx.1
  obtain ⟨_, hfy⟩ := diffusionNetBenefit_eq_inv_one_add_mul hα0 hc hρ hy.1
  obtain ⟨_, hfc⟩ := diffusionNetBenefit_eq_inv_one_add_mul hα0 hc hρ hcomb_nn
  simp only [smul_eq_mul]
  rw [hfc, hfx, hfy]
  let M : ℝ := ρ / (1 - ρ + α * ρ)
  let u : ℝ := 1 + M * x
  let v : ℝ := 1 + M * y
  have hu : 0 < u := by dsimp [u, M]; nlinarith [hM, hx.1]
  have hv : 0 < v := by dsimp [v, M]; nlinarith [hM, hy.1]
  have huv_lt : u < v := by dsimp [u, v, M]; nlinarith
  have hlin_u : 1 + M * (a * x + b * y) = a * u + b * v := by
    dsimp [u, v]; linear_combination -hab
  have hauv : 0 < a * u + b * v := by positivity
  have h1ρc : 0 < (1 - ρ * c)⁻¹ := inv_pos.mpr (by nlinarith [hρ.1, hρ.2, hc.1, hc.2])
  rw [show a * ((1 - ρ * c)⁻¹ * (u⁻¹ - 1)) + b * ((1 - ρ * c)⁻¹ * (v⁻¹ - 1)) =
      (1 - ρ * c)⁻¹ * ((a * u⁻¹ + b * v⁻¹) - (a + b)) by ring, hab,
    show 1 + (ρ / (1 - ρ + α * ρ)) * (a * x + b * y) = a * u + b * v from hlin_u]
  refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) h1ρc
  rw [inv_eq_one_div, inv_eq_one_div u, inv_eq_one_div v, mul_one_div, mul_one_div,
    div_add_div _ _ hu.ne' hv.ne', div_lt_div_iff₀ hauv (mul_pos hu hv)]
  have hpos : 0 < a * b * (v - u) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (sub_pos.mpr huv_lt))
  calc
    1 * (u * v) = (a + b) ^ 2 * (u * v) := by rw [hab]; ring
    _ < (a * v + u * b) * (a * u + b * v) :=
      sub_pos.mp (by
        rw [show (a * v + u * b) * (a * u + b * v) - (a + b) ^ 2 * (u * v) =
          a * b * (v - u) ^ 2 by ring]; exact hpos)

private lemma strictConvexOn_add_linear {s : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ s g) (m : ℝ) :
    StrictConvexOn ℝ s (fun β ↦ g β + m * β) := by
  refine ⟨hg.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hstrict := hg.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hstrict ⊢
  linarith [show m * (a * x + b * y) = a * (m * x) + b * (m * y) by ring]

private lemma bangBang_of_strictConvexOn {F : ℝ → ℝ} (hF : StrictConvexOn ℝ (Set.Icc 0 1) F)
    (hF0 : F 0 = 0) :
    (F 1 < 0 → ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 0 → F β < F 0) ∧
      (0 < F 1 → ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 1 → F β < F 1) ∧
      (F 1 = 0 → F 0 = 0 ∧ F 1 = 0 ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, F β < 0) := by
  have hint : ∀ β ∈ Set.Ioo (0 : ℝ) 1, F β < β * F 1 := by
    rintro β ⟨hβ0, hβ1⟩
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have h := hF.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_ne_one h1β hβ0 (sub_add_cancel 1 β)
    simpa [smul_eq_mul, hF0] using h
  refine ⟨fun h1 β hβ hne0 ↦ ?_, fun h1 β hβ hne1 ↦ ?_, fun h1 ↦ ⟨hF0, h1, fun β hβ ↦ ?_⟩⟩
  · rw [hF0]
    rcases eq_or_lt_of_le hβ.2 with rfl | hlt1
    · exact h1
    · exact (hint β ⟨lt_of_le_of_ne hβ.1 hne0.symm, hlt1⟩).trans
        (mul_neg_of_pos_of_neg (lt_of_le_of_ne hβ.1 hne0.symm) h1)
  · rcases eq_or_lt_of_le hβ.1 with rfl | hgt0
    · rwa [hF0]
    · exact (hint β ⟨hgt0, lt_of_le_of_ne hβ.2 hne1⟩).trans
        (mul_lt_of_lt_one_left h1 (lt_of_le_of_ne hβ.2 hne1))
  · simpa [h1] using hint β hβ

/-- Reduced $s \ge 1$ discounted objective
$J_1(\beta) = g(\beta) + \frac{\rho}{1 - \rho} \theta \beta =
\sum_{s=1}^\infty \rho^s \mathbb{E}[P_{\mathrm{mkv}}(s) - X^0(s) + \theta \beta]$. -/
def diffusionObjective (α c ρ θ β : ℝ) : ℝ :=
  diffusionNetBenefit α c ρ β + (ρ / (1 - ρ)) * θ * β

lemma diffusionObjective_def (α c ρ θ β : ℝ) :
    diffusionObjective α c ρ θ β =
      diffusionNetBenefit α c ρ β + (ρ / (1 - ρ)) * θ * β := by rfl

@[simp, grind =] lemma diffusionObjective_zero (α c ρ θ : ℝ) :
    diffusionObjective α c ρ θ 0 = 0 := by
  simp [diffusionObjective_def]

/-- Exact bang-bang switching threshold $\frac{1 - \rho}{(1 - \rho c)(1 + \alpha \rho)}$ for the
$s \ge 1$ discounted objective `diffusionObjective`. -/
def diffusionThreshold (α c ρ : ℝ) : ℝ :=
  (1 - ρ) / ((1 - ρ * c) * (1 + α * ρ))

lemma diffusionThreshold_def (α c ρ : ℝ) :
    diffusionThreshold α c ρ = (1 - ρ) / ((1 - ρ * c) * (1 + α * ρ)) := by rfl

/-- Identification of `diffusionObjective` with the infinite discounted series
$\sum_{s=1}^\infty \rho^s \mathbb{E}[P_{\mathrm{mkv}}(s) - X^0(s) + \theta \beta]$. -/
theorem hasSum_optimalDiffusion_objective {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (θ : ℝ)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    HasSum (fun s : ℕ ↦ ρ ^ (s + 1) *
        ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
          opinionVal (X0 (s + 1) ω 0) + θ * (β : ℝ)) ∂P)
      (diffusionObjective α c ρ θ β) := by
  have hd_int (s : ℕ) :=
    (optimalDiffusion_diff_ae_and_integrable hiid hclocks hlin hinit (s + 1)).2
  simp_rw [show ∀ s : ℕ, ρ ^ (s + 1) *
      (∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
        opinionVal (X0 (s + 1) ω 0) + θ * (β : ℝ)) ∂P) =
      ρ ^ (s + 1) * (∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
        opinionVal (X0 (s + 1) ω 0)) ∂P) + (ρ * θ * (β : ℝ)) * ρ ^ s from fun s ↦ by
    rw [integral_add (hd_int s) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, pow_succ']; ring]
  have hs_diff := hasSum_optimalDiffusion_discounted_diff hα0 hα1 hc hρ hiid hclocks hlin hinit hX0
  have hs_pen := (hasSum_geometric_of_lt_one hρ.1.le hρ.2).mul_left (ρ * θ * (β : ℝ))
  have hval : diffusionNetBenefit α c ρ β + (ρ * θ * (β : ℝ)) * (1 - ρ)⁻¹ =
      diffusionObjective α c ρ θ β := by
    rw [diffusionObjective_def, div_eq_mul_inv]; ring
  exact hval ▸ hs_diff.add hs_pen

/-- `tsum` form of `hasSum_optimalDiffusion_objective`. -/
theorem tsum_optimalDiffusion_objective_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (θ : ℝ)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    (∑' s : ℕ, ρ ^ (s + 1) *
        ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B (s + 1) ω 0 -
          opinionVal (X0 (s + 1) ω 0) + θ * (β : ℝ)) ∂P) =
      diffusionObjective α c ρ θ β :=
  (hasSum_optimalDiffusion_objective hα0 hα1 hc hρ θ hiid hclocks hlin hinit hX0).tsum_eq

/-- Strict convexity of `diffusionObjective α c ρ θ` on $[0, 1]$. -/
theorem strictConvexOn_diffusionObjective {α c ρ θ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ (Set.Icc 0 1) (diffusionObjective α c ρ θ) :=
  strictConvexOn_add_linear (strictConvexOn_diffusionNetBenefit hα0 hc hρ) ((ρ / (1 - ρ)) * θ)

private lemma diffusionObjective_one_eq {α c ρ θ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    diffusionObjective α c ρ θ 1 =
      (ρ / (1 - ρ)) * (θ - diffusionThreshold α c ρ) := by
  have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
  have h1ρc : 1 - ρ * c ≠ 0 := by nlinarith [hρ.1, hρ.2, hc.1, hc.2]
  have h1cρ : 1 - c * ρ ≠ 0 := by rw [mul_comm]; exact h1ρc
  have h1αρ : 1 + α * ρ ≠ 0 := by nlinarith [hα0, hρ.1]
  have h1ρα : 1 + ρ * α ≠ 0 := by rw [mul_comm]; exact h1αρ
  rw [diffusionObjective_def, diffusionNetBenefit_def, diffusionThreshold_def,
    show 1 - ρ * (1 - α - 1) = 1 + α * ρ by ring]
  field_simp [h1ρ, h1ρc, h1cρ, h1αρ, h1ρα]; ring

/-- Bang-bang optimal control below threshold ($\theta < \mathrm{diffusionThreshold}$):
$\beta^* = 0$ is the unique global maximizer of `diffusionObjective` on $[0, 1]$. -/
theorem optimalDiffusion_bangBang_zero {α c ρ θ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1)
    (hθ : θ < diffusionThreshold α c ρ) :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 0 →
      diffusionObjective α c ρ θ β < diffusionObjective α c ρ θ 0 := by
  refine (bangBang_of_strictConvexOn (strictConvexOn_diffusionObjective hα0 hc hρ)
    (diffusionObjective_zero α c ρ θ)).1 ?_
  rw [diffusionObjective_one_eq hα0 hc hρ]
  exact mul_neg_of_pos_of_neg (div_pos hρ.1 (sub_pos.mpr hρ.2)) (sub_neg.mpr hθ)

/-- Almost sure non-diffusion when $\beta = 0$: both the major-influencer opinion $X^0(t)$ and the
McKean--Vlasov public opinion $P_{\mathrm{mkv}}(t)$ remain identically `0` for all $t \ge 0$ almost
surely. -/
theorem optimalDiffusion_beta_zero_no_diffusion {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} (hα0 : 0 < (α : ℝ)) {c : ℝ}
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α 0))) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ,
      X0 t ω = 0 ∧ mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B t ω = 0 := by
  have hαβ : 0 < (α : ℝ) + ((0 : unitInterval) : ℝ) := by simpa using hα0
  have hX0_zero (t : ℕ) : ∀ᵐ ω ∂P, X0 t ω = 0 := by
    have hp := (twoState_diracZero_prob_one_eq_q01Pow hαβ hX0 hiid.2.1 t).1
    simp only [Set.Icc.coe_zero, q01Pow_zero_beta] at hp
    have hnull : P {ω | X0 t ω 0 = 1} = 0 :=
      (measureReal_eq_zero_iff (μ := P) (s := {ω | X0 t ω 0 = 1})).mp hp
    have hae_ne : ∀ᵐ ω ∂P, X0 t ω 0 ≠ 1 := by
      rw [ae_iff]; simpa [Classical.not_not] using hnull
    filter_upwards [hae_ne] with ω hω
    funext i; rw [Subsingleton.elim i 0, Pi.zero_apply]
    rcases fin1_fin2_zero_or_one (X0 t ω) with h0 | h1
    · exact congrFun h0 0
    · exact False.elim (hω (congrFun h1 0))
  rw [ae_all_iff]; intro t
  filter_upwards [ae_all_iff.mpr hX0_zero,
    mkvPublicOpinion_ae_eq_linearMkvProcess hiid hclocks hlin t] with ω hX_all hmkv
  refine ⟨hX_all t, ?_⟩
  have hp0_eq : (fun k : Fin 1 ↦ P.real {ω' | (χ 0 ω').initOpinion = 1 ∧
      (χ 0 ω').community = k}) = 0 := by
    ext k; rw [Subsingleton.elim k 0, Pi.zero_apply,
      show {ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = 0} =
        {ω' | (χ 0 ω').initOpinion = 1} by ext ω'; simp [Subsingleton.elim ((χ 0 ω').community) 0],
      hinit]
  rw [hmkv, hp0_eq, linearMkvProcess_eq_add_sum, Matrix.mulVec_zero, zero_add]
  ext k; rw [Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hw0 : weightedInfluencerProcess P (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0) X0
      (t - 1 - s) ω = 0 := by
    rw [weightedInfluencerProcess_def, hX_all (t - 1 - s)]
    ext j; simp [Matrix.mulVec, dotProduct]
  rw [hw0, Matrix.mulVec_zero, Pi.zero_apply]

/-- Bang-bang optimal control above threshold ($\theta > \mathrm{diffusionThreshold}$):
$\beta^* = 1$ is the unique global maximizer of `diffusionObjective` on $[0, 1]$. -/
theorem optimalDiffusion_bangBang_one {α c ρ θ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1)
    (hθ : diffusionThreshold α c ρ < θ) :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 1 →
      diffusionObjective α c ρ θ β < diffusionObjective α c ρ θ 1 := by
  refine (bangBang_of_strictConvexOn (strictConvexOn_diffusionObjective hα0 hc hρ)
    (diffusionObjective_zero α c ρ θ)).2.1 ?_
  rw [diffusionObjective_one_eq hα0 hc hρ]
  exact mul_pos (div_pos hρ.1 (sub_pos.mpr hρ.2)) (sub_pos.mpr hθ)

/-- Bang-bang optimal control at the critical threshold ($\theta = \mathrm{diffusionThreshold}$):
both endpoints $\beta = 0$ and $\beta = 1$ achieve optimal value `0`, while every interior rate
$\beta \in (0, 1)$ yields strictly negative objective value. -/
theorem optimalDiffusion_bangBang_tie {α c ρ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    diffusionObjective α c ρ (diffusionThreshold α c ρ) 0 = 0 ∧
      diffusionObjective α c ρ (diffusionThreshold α c ρ) 1 = 0 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, diffusionObjective α c ρ (diffusionThreshold α c ρ) β < 0 := by
  refine (bangBang_of_strictConvexOn (strictConvexOn_diffusionObjective hα0 hc hρ)
    (diffusionObjective_zero α c ρ _)).2.2 ?_
  rw [diffusionObjective_one_eq hα0 hc hρ, sub_self, mul_zero]

/-- Alternative $s \ge 0$ discounted objective
$J_0(\beta) = g(\beta) + \frac{\theta}{1 - \rho} \beta =
\sum_{s=0}^\infty \rho^s \mathbb{E}[P_{\mathrm{mkv}}(s) - X^0(s) + \theta \beta]$. -/
def diffusionObjectiveZeroStart (α c ρ θ β : ℝ) : ℝ :=
  diffusionNetBenefit α c ρ β + (θ / (1 - ρ)) * β

lemma diffusionObjectiveZeroStart_def (α c ρ θ β : ℝ) :
    diffusionObjectiveZeroStart α c ρ θ β =
      diffusionNetBenefit α c ρ β + (θ / (1 - ρ)) * β := by rfl

@[simp, grind =] lemma diffusionObjectiveZeroStart_zero (α c ρ θ : ℝ) :
    diffusionObjectiveZeroStart α c ρ θ 0 = 0 := by
  simp [diffusionObjectiveZeroStart_def]

/-- Series representation $\sum_{s=0}^\infty \rho^s \mathbb{E}[P_{\mathrm{mkv}}(s) - X^0(s) +
\theta \beta] = \mathrm{diffusionObjectiveZeroStart}(\alpha, c, \rho, \theta, \beta)$. -/
theorem hasSum_optimalDiffusion_objectiveZeroStart {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (θ : ℝ)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    HasSum (fun s : ℕ ↦ ρ ^ s *
        ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B s ω 0 -
          opinionVal (X0 s ω 0) + θ * (β : ℝ)) ∂P)
      (diffusionObjectiveZeroStart α c ρ θ β) := by
  rw [← hasSum_nat_add_iff' 1]
  have hαβ : 0 < (α : ℝ) + (β : ℝ) := by linarith [β.2.1]
  have hd0 := (optimalDiffusion_diff_ae_and_integrable hiid hclocks hlin hinit 0).2
  have h0_int : ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B 0 ω 0 -
      opinionVal (X0 0 ω 0) + θ * (β : ℝ)) ∂P = θ * (β : ℝ) := by
    rw [integral_add hd0 (integrable_const _),
      optimalDiffusion_integral_diff_eq hαβ hiid hclocks hlin hinit hX0 0,
      diffusionStepDiff_zero, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [Finset.sum_range_one, pow_zero, one_mul, h0_int]
  have hs := hasSum_optimalDiffusion_objective hα0 hα1 hc hρ θ hiid hclocks hlin hinit hX0
  have hval : diffusionObjective α c ρ θ β =
      diffusionObjectiveZeroStart α c ρ θ β - θ * (β : ℝ) := by
    rw [diffusionObjectiveZeroStart_def, diffusionObjective_def]
    have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
    field_simp [h1ρ]; ring
  exact hval ▸ hs

/-- `tsum` form of `hasSum_optimalDiffusion_objectiveZeroStart`. -/
theorem tsum_optimalDiffusion_objectiveZeroStart_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c ρ : ℝ} (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) (θ : ℝ)
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - c) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : HasLaw (fun ω n ↦ X0 n ω)
      (markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))) P) :
    (∑' s : ℕ, ρ ^ s *
        ∫ ω, (mkvPublicOpinion P (Matrix.of fun _ _ : Fin 1 ↦ c) χ X0 B s ω 0 -
          opinionVal (X0 s ω 0) + θ * (β : ℝ)) ∂P) =
      diffusionObjectiveZeroStart α c ρ θ β :=
  (hasSum_optimalDiffusion_objectiveZeroStart hα0 hα1 hc hρ θ hiid hclocks hlin hinit hX0).tsum_eq

/-- Bang-bang trichotomy for the $s \ge 0$ objective `diffusionObjectiveZeroStart` around the
printed threshold $\rho \cdot \mathrm{diffusionThreshold}(\alpha, c, \rho) =
\frac{\rho (1 - \rho)}{(1 - \rho c)(1 + \alpha \rho)}$. -/
theorem optimalDiffusion_zeroStart_bangBang {α c ρ θ : ℝ}
    (hα0 : 0 < α) (hc : c ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ioo 0 1) :
    (θ < ρ * diffusionThreshold α c ρ →
      ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 0 →
        diffusionObjectiveZeroStart α c ρ θ β < diffusionObjectiveZeroStart α c ρ θ 0) ∧
    (ρ * diffusionThreshold α c ρ < θ →
      ∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 1 →
        diffusionObjectiveZeroStart α c ρ θ β < diffusionObjectiveZeroStart α c ρ θ 1) ∧
    (θ = ρ * diffusionThreshold α c ρ →
      diffusionObjectiveZeroStart α c ρ θ 0 = 0 ∧
        diffusionObjectiveZeroStart α c ρ θ 1 = 0 ∧
        ∀ β ∈ Set.Ioo (0 : ℝ) 1, diffusionObjectiveZeroStart α c ρ θ β < 0) := by
  have hconv : StrictConvexOn ℝ (Set.Icc 0 1) (diffusionObjectiveZeroStart α c ρ θ) :=
    strictConvexOn_add_linear (strictConvexOn_diffusionNetBenefit hα0 hc hρ) (θ / (1 - ρ))
  have hbb := bangBang_of_strictConvexOn hconv (diffusionObjectiveZeroStart_zero α c ρ θ)
  have h1_eq : diffusionObjectiveZeroStart α c ρ θ 1 =
      (1 - ρ)⁻¹ * (θ - ρ * diffusionThreshold α c ρ) := by
    have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
    have h1ρc : 1 - ρ * c ≠ 0 := by nlinarith [hρ.1, hρ.2, hc.1, hc.2]
    have h1cρ : 1 - c * ρ ≠ 0 := by rw [mul_comm]; exact h1ρc
    have h1αρ : 1 + α * ρ ≠ 0 := by nlinarith [hα0, hρ.1]
    have h1ρα : 1 + ρ * α ≠ 0 := by rw [mul_comm]; exact h1αρ
    rw [diffusionObjectiveZeroStart_def, diffusionNetBenefit_def, diffusionThreshold_def,
      show 1 - ρ * (1 - α - 1) = 1 + α * ρ by ring, inv_eq_one_div]
    field_simp [h1ρ, h1ρc, h1cρ, h1αρ, h1ρα]; ring
  have hinv_pos : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (sub_pos.mpr hρ.2)
  refine ⟨fun hlt ↦ hbb.1 (by rw [h1_eq]; exact mul_neg_of_pos_of_neg hinv_pos (sub_neg.mpr hlt)),
    fun hgt ↦ hbb.2.1 (by rw [h1_eq]; exact mul_pos hinv_pos (sub_pos.mpr hgt)),
    fun heq ↦ hbb.2.2 (by rw [h1_eq, heq, sub_self, mul_zero])⟩

/-- Canonical-model counterexample to the printed switching threshold on `CanonicalSpace N 1 1`:
at $\alpha = 1/2$, $c = 1/2$, $\rho = 1/2$, and $\theta = 3/8$, every promotion rate
$\beta \in [0, 1]$ defines a valid multi-agent canonical realization satisfying all linear
mean-field and Markov influencer hypotheses with $P_{\mathrm{mkv}}(0) = 0$ and $X^0(0) = 0$;
moreover $\theta = 3/8 > 4/15 = \frac{\rho(1 - \rho)}{(1 - \rho c)(1 + \alpha \rho)}$, yet the
exact $s \ge 1$ expected discounted objective evaluates to $-19/120 < 0$ at $\beta = 1$ and is
uniquely maximized on $[0, 1]$ at $\beta = 0$. -/
theorem optimalDiffusion_threshold_erratum {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let c : ℝ := 1 / 2
    let ρ : ℝ := 1 / 2
    let θ : ℝ := 3 / 8
    (∀ β : unitInterval,
      let μX := markovChainLaw (Measure.dirac (fun _ ↦ 0))
        (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))
      let P_β := canonicalMeasure (N := N) (scalarLinearFeatureMeasure (1 - c)) μX 1 M
      IsCanonicalModelRealization (N := N) (scalarLinearFeatureMeasure (1 - c)) μX 1 M ∧
      (∑' s : ℕ, ρ ^ (s + 1) *
          ∫ ω, (mkvPublicOpinion P_β (Matrix.of fun _ _ : Fin 1 ↦ c) canonicalFeatures
            canonicalInfluencers canonicalClocks (s + 1) ω 0 -
            opinionVal (canonicalInfluencers (s + 1) ω 0) + θ * (β : ℝ)) ∂P_β) =
        diffusionObjective α c ρ θ β) ∧
    ρ * diffusionThreshold α c ρ = 4 / 15 ∧
    diffusionThreshold α c ρ = 8 / 15 ∧
    ρ * diffusionThreshold α c ρ < θ ∧
    diffusionObjective α c ρ θ 1 = -19 / 120 ∧
    (∀ β ∈ Set.Icc (0 : ℝ) 1, β ≠ 0 →
      diffusionObjective α c ρ θ β < diffusionObjective α c ρ θ 0) := by
  intro α c ρ θ
  have hα0 : 0 < (α : ℝ) := by dsimp [α]; norm_num
  have hα1 : (α : ℝ) < 1 := by dsimp [α]; norm_num
  have hc : c ∈ Set.Ioo 0 1 := ⟨by dsimp [c]; norm_num, by dsimp [c]; norm_num⟩
  have hρ : ρ ∈ Set.Ioo 0 1 := ⟨by dsimp [ρ]; norm_num, by dsimp [ρ]; norm_num⟩
  have hth_eq : diffusionThreshold α c ρ = 8 / 15 := by
    rw [diffusionThreshold_def]; dsimp [α, c, ρ]; norm_num
  refine ⟨fun β ↦ ?_, by rw [hth_eq]; dsimp [ρ]; norm_num, hth_eq,
    by rw [hth_eq]; dsimp [ρ, θ]; norm_num,
    by rw [diffusionObjective_def, diffusionNetBenefit_def]; dsimp [α, c, ρ, θ]; norm_num,
    optimalDiffusion_bangBang_zero hα0 hc hρ (by rw [hth_eq]; dsimp [θ]; norm_num)⟩
  let μX := markovChainLaw (Measure.dirac (fun _ ↦ 0))
    (Matrix.rowStochastic.toKernel (twoStateInfluencerMatrix α β))
  let P_β := canonicalMeasure (N := N) (scalarLinearFeatureMeasure (1 - c)) μX 1 M
  have _ : IsProbabilityMeasure P_β :=
    isProbabilityMeasure_canonicalMeasure (scalarLinearFeatureMeasure (1 - c)) μX 1 hMN
  have hreal := canonicalMeasure_realizes_all (N := N) (scalarLinearFeatureMeasure (1 - c)) μX 1
    zero_lt_one hM1 hMN
  have ⟨hiid, hclocks, _, _, hlaw_χ, hlaw_X0⟩ := hreal
  have hlin := isLinearMeanFieldSetup_of_hasLaw_scalarLinear (measurable_canonicalFeatures 0)
    hc.1.le (by dsimp [c]; norm_num) (by linarith) (hlaw_χ 0)
  have hinit : P_β.real {ω | (canonicalFeatures 0 ω).initOpinion = 1} = 0 := by
    rw [(hlaw_χ 0).measureReal_eq
      (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const)]
    exact scalarLinearFeatureMeasure_initOpinion_probReal (1 - c)
  exact ⟨hreal, tsum_optimalDiffusion_objective_eq hα0 hα1 hc hρ θ hiid hclocks hlin hinit hlaw_X0⟩

end ConvexityAndBangBang

end Papers.arxiv_2306_16553
