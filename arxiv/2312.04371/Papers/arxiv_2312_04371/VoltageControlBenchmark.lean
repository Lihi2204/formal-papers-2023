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

public import Papers.arxiv_2312_04371.ActorRationale
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Soft Actor Corollaries, Bounded Auto-Integrability, and Multi-DG Voltage-Control Benchmark

This module completes the actor-training analysis and instantiates the full Scalable Network-Aware
(SNA) theoretical pipeline — exponential Q-function decay, $\kappa$-hop critic truncation, and
Kullback-Leibler actor perturbation bounds — on the multi-DG inverter-based voltage-control
benchmark under standard Lean axioms:

1. **Bounded auto-integrability and end-to-end `NetworkedMDP` KL bounds**: automatic discharge of
   critic-potential, partition-function, and replay-buffer KL integrabilities on any finite nonzero
   reference measure `ν`, together with end-to-end KL approximation theorems for state-action
   Q-functions (`NetworkedMDP.stateIndividualQ`) and observation-action Q-functions
   (`NetworkedMDP.obsIndividualQ`) truncated via `truncatedQ`.
2. **Soft actor objective corollaries**: temperature-scaled potentials (`scaledCtdeCriticPotential`,
   `scaledSnaCriticPotential`), normalized pointwise and replay-buffer soft actor objective
   perturbation bounds at arbitrary temperature $\alpha > 0$, and policy-difference approximation
   bounds for the unnormalized soft actor objective.
3. **Critic input-dimension scalability and 6-DG radial path topology**: centralized vs. SNA
   $\kappa$-hop critic input dimensions (`ctdeCriticInputDim`, `snaCriticInputDim`,
   `snaMaxCriticInputDim`, `snaAvgCriticInputDim`), exact dimensions `60, 540, 840, 1140` for
   `N = 6, 54, 84, 114` DGs, and strict separation $\mathcal{N}_i^1 \subsetneq \mathcal{N}$ on the
   6-DG path network (`sixDGPathGraph`).
4. **End-to-end 6-DG inverter voltage-control MDP instantiation**: restricted Lebesgue reference
   measure `dgActionBaseMeasure` on $[-1, 1]$, continuous-action localized policy `dgUniformPolicy`,
   an explicit closed-form discounted Q-function witness (`sixDGCriticQ`), and the unconditional
   end-to-end trajectory theorem (`sixDG_canonicalMDP_jointExpectedKL_bound`) on
   `canonicalDGVoltageMDP sixDGPathGraph` connecting exponential decay, `truncatedQ`, and the KL
   actor bound directly on `(canonicalDGVoltageMDP sixDGPathGraph γ hγ₀ hγ₁).stateIndividualQ`.

## Main declarations

- `Papers.arxiv_2312_04371.abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_of_bounded`,
  `Papers.arxiv_2312_04371.abs_ctdeExpectedKL_sub_snaExpectedKL_le_of_bounded`,
  `abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_of_bounded`
- `Papers.arxiv_2312_04371.NetworkedMDP.abs_stateIndividualQ_jointExpectedKL_sub_le`,
  `Papers.arxiv_2312_04371.NetworkedMDP.abs_obsIndividualQ_jointExpectedKL_sub_le`
- `Papers.arxiv_2312_04371.scaledCtdeCriticPotential`,
  `Papers.arxiv_2312_04371.scaledSnaCriticPotential`,
  `Papers.arxiv_2312_04371.abs_normalizedActorPointObjective_sub_le`,
  `Papers.arxiv_2312_04371.abs_snaActorPointObjective_policy_diff_sub_le`,
  `Papers.arxiv_2312_04371.abs_normalizedActorObjective_sub_le`
- `Papers.arxiv_2312_04371.ctdeCriticInputDim`, `Papers.arxiv_2312_04371.snaCriticInputDim`,
  `Papers.arxiv_2312_04371.table1_ctdeCriticInputDims`,
  `Papers.arxiv_2312_04371.sixDGPathGraph`,
  `Papers.arxiv_2312_04371.sixDGPathGraph_hopOne_strict_separation`
- `Papers.arxiv_2312_04371.dgActionBaseMeasure`, `Papers.arxiv_2312_04371.dgUniformPolicy`,
  `Papers.arxiv_2312_04371.canonicalDGVoltageMDP_jointExpectedKL_bound_tight`,
  `Papers.arxiv_2312_04371.sixDG_canonicalMDP_jointExpectedKL_bound`,
  `Papers.arxiv_2312_04371.sixDGCriticQ`, `Papers.arxiv_2312_04371.sixDG_jointExpectedKL_bound`,
  `Papers.arxiv_2312_04371.dgNominalRefPolicy`,
  `Papers.arxiv_2312_04371.not_hasExponentialDecay_sixDG_canonicalMDP_of_upper_bound_only`

## Source correspondence

Corresponds to Section IV-A--IV-C (`main.tex` lines 205--405), Section V-A--V-C Table I (`main.tex`
lines 410--486), and the Appendix (`main.tex` lines 506--595) of Han Xu, Jialin Zheng, and
Guannan Qu, *A Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for
Decentralized Inverter-based Voltage Control*, `arXiv:2312.04371v1`:
- Section IV-A Proposition 1 (`main.tex` lines 232--234) + Eq. (6) + Eq. (7) composed with
  Section IV-C Proposition 2: `NetworkedMDP.abs_stateIndividualQ_jointExpectedKL_sub_le`,
  `NetworkedMDP.abs_obsIndividualQ_jointExpectedKL_sub_le`,
  `canonicalDGVoltageMDP_jointExpectedKL_bound_tight`,
  `sixDG_canonicalMDP_jointExpectedKL_bound`, `dgNominalRefPolicy`,
  `not_hasExponentialDecay_sixDG_canonicalMDP_of_upper_bound_only`.
- Section IV-B, Eq. (13) and temperature scaling (line 370):
  `abs_normalizedActorPointObjective_sub_le`, `abs_normalizedActorObjective_sub_le`,
  `abs_snaActorPointObjective_policy_diff_sub_le`.
- Section V-C, Table I (, lines 456--486): `ctdeCriticInputDim`,
  `snaCriticInputDim`, `snaMaxCriticInputDim`, `snaAvgCriticInputDim`,
  `table1_ctdeCriticInputDims`, `sixDGPathGraph_hopOne_strict_separation`,
  `sixDGPathGraph_max_inputDim`, `sixDGPathGraph_avg_inputDim`.

## Formalization Notes

- **Section IV-A, Proposition 1 (`main.tex` lines 232--234, `arXiv:2312.04371v1`)**: Proposition 1
  states that if $\forall i$, $r_i \le \overline{r}$, then $(\frac{\overline{r}}{1 - \gamma},
  \gamma)$-exponential decay holds, citing Lemma 2 of Qu, Wierman, and Li (`arXiv:1912.02906`).
  That lemma assumes $0 \le r_i \le \overline{r}$ so the stage-reward oscillation is at most
  $\overline{r}$, whereas Eq. (3) (`dgStageReward`, `main.tex` lines 128--136) takes values in
  $[-10, 0.05]$. `not_hasExponentialDecay_sixDG_canonicalMDP_of_upper_bound_only` shows on
  `canonicalDGVoltageMDP sixDGPathGraph` ($\gamma = 1 / 2$, `dgNominalRefPolicy`) that
  $r_i \le 1 / 20$ and $r_i \le 1$ hold globally while neither $(\frac{1 / 20}{1 - 1 / 2},
  \frac{1}{2})$-decay nor $(\frac{1}{1 - 1 / 2}, \frac{1}{2})$-decay holds; replacing
  $\overline{r}$ by the oscillation span $\overline{r} - \underline{r}$ ($201 / 20$ for Eq. (3))
  restores decay (`canonicalDGVoltageMDP_hasExponentialDecay`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_04371

/-! ### 1. Bounded Auto-Integrability and End-to-End `NetworkedMDP` KL Bounds -/

section BoundedAutoIntegrable

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bound : ∀ a, |f a| ≤ B) :
    Integrable f μ := by
  refine Integrable.mono' (integrable_const B) hf_meas.aestronglyMeasurable ?_
  exact ae_of_all μ fun a ↦ by simpa [Real.norm_eq_abs] using hf_bound a

private lemma integrable_exp_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bound : ∀ a, |f a| ≤ B) :
    Integrable (fun a ↦ Real.exp (f a)) ν := by
  refine Integrable.mono' (integrable_const (Real.exp B))
    (Real.measurable_exp.comp hf_meas).aestronglyMeasurable ?_
  exact ae_of_all ν fun a ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos (f a)).le]
    exact Real.exp_le_exp.mpr ((le_abs_self (f a)).trans (hf_bound a))

private lemma integrable_gibbsKLReal_of_bounded_kernel {W α : Type*}
    [MeasurableSpace W] [MeasurableSpace α] {𝒟 : Measure W} [IsProbabilityMeasure 𝒟]
    {ν : Measure α} [IsFiniteMeasure ν] [NeZero ν] (κ : Kernel W α) [IsMarkovKernel κ]
    (hμν : ∀ w, κ w ≪ ν) (hllr : ∀ w, Integrable (llr (κ w) ν) (κ w))
    (hEntInt : Integrable (fun w ↦ ∫ a, llr (κ w) ν a ∂κ w) 𝒟)
    {F : W → α → ℝ} (hF_meas : Measurable (Function.uncurry F)) {B : ℝ}
    (hF_bdd : ∀ w a, |F w a| ≤ B) : Integrable (fun w ↦ gibbsKLReal ν (κ w) (F w)) 𝒟 := by
  have hFun : (fun w ↦ gibbsKLReal ν (κ w) (F w)) = fun w ↦
      (∫ a, llr (κ w) ν a ∂κ w) - (∫ a, F w a ∂κ w) + Real.log (partitionFunction ν (F w)) := by
    ext w
    have hFw : Measurable (F w) := hF_meas.comp (measurable_const.prodMk measurable_id)
    exact gibbsKLReal_eq (hμν w) (hllr w)
      (integrable_of_abs_le hFw (hF_bdd w)) (integrable_exp_of_abs_le hFw (hF_bdd w))
  rw [hFun]
  have hMeanMeas : Measurable (fun w ↦ ∫ a, F w a ∂κ w) :=
    hF_meas.stronglyMeasurable.integral_kernel_prod_right.measurable
  have hMeanInt : Integrable (fun w ↦ ∫ a, F w a ∂κ w) 𝒟 := by
    refine integrable_of_abs_le hMeanMeas (B := B) fun w ↦ ?_
    have hFw : Measurable (F w) := hF_meas.comp (measurable_const.prodMk measurable_id)
    calc |∫ a, F w a ∂κ w|
        ≤ ∫ a, |F w a| ∂κ w := abs_integral_le_integral_abs
      _ ≤ ∫ _ : α, B ∂κ w :=
          integral_mono (integrable_of_abs_le hFw (hF_bdd w)).abs (integrable_const B) (hF_bdd w)
      _ = B := by simp
  have hPartMeas : Measurable (fun w ↦ Real.log (partitionFunction ν (F w))) := by
    have hExpMeas : Measurable (Function.uncurry fun w a ↦ Real.exp (F w a)) :=
      Real.measurable_exp.comp hF_meas
    have hIntMeas : Measurable (fun w ↦ ∫ a, Real.exp (F w a) ∂(Kernel.const W ν w)) :=
      hExpMeas.stronglyMeasurable.integral_kernel_prod_right.measurable
    have hLog : Measurable (fun w ↦ Real.log (∫ a, Real.exp (F w a) ∂(Kernel.const W ν w))) :=
      Real.measurable_log.comp hIntMeas
    simpa only [partitionFunction_def, Kernel.const_apply] using hLog
  have hν_ne : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr ‹NeZero ν›.out
  have hν_pos : 0 < ν.real Set.univ := ENNReal.toReal_pos hν_ne (measure_lt_top ν Set.univ).ne
  have hLogInt : Integrable (fun w ↦ Real.log (partitionFunction ν (F w))) 𝒟 := by
    refine integrable_of_abs_le hPartMeas (B := |Real.log (ν.real Set.univ)| + B) fun w ↦ ?_
    have hFw : Measurable (F w) := hF_meas.comp (measurable_const.prodMk measurable_id)
    have hExpInt := integrable_exp_of_abs_le (ν := ν) hFw (hF_bdd w)
    have hExpZero : Integrable (fun a ↦ Real.exp ((0 : α → ℝ) a)) ν :=
      integrable_exp_of_abs_le (ν := ν) measurable_const (B := 0) fun _ ↦ by norm_num
    have hLow : Real.exp (-B) * partitionFunction ν 0 ≤ partitionFunction ν (F w) :=
      partitionFunction_ge_exp_mul hExpInt hExpZero fun a ↦ by
        simpa [Pi.zero_apply] using (abs_le.mp (hF_bdd w a)).1
    have hHigh : partitionFunction ν (F w) ≤ Real.exp B * partitionFunction ν 0 :=
      partitionFunction_le_exp_mul hExpInt hExpZero fun a ↦ by
        simpa [Pi.zero_apply] using (abs_le.mp (hF_bdd w a)).2
    rw [partitionFunction_zero] at hLow hHigh
    have hZpos : 0 < partitionFunction ν (F w) := partitionFunction_pos ν hExpInt
    have hLogLow := Real.log_le_log (mul_pos (Real.exp_pos (-B)) hν_pos) hLow
    have hLogHigh := Real.log_le_log hZpos hHigh
    rw [Real.log_mul (Real.exp_pos (-B)).ne' hν_pos.ne', Real.log_exp] at hLogLow
    rw [Real.log_mul (Real.exp_pos B).ne' hν_pos.ne', Real.log_exp] at hLogHigh
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (ν.real Set.univ))],
      by linarith [le_abs_self (Real.log (ν.real Set.univ))]⟩
  exact (hEntInt.sub hMeanInt).add hLogInt

variable {ι : Type*} [Fintype ι] {S O A : ι → Type*}
  [∀ m, MeasurableSpace (S m)] [∀ m, MeasurableSpace (O m)] [∀ m, MeasurableSpace (A m)]

/-- Self-contained joint replay-buffer KL approximation theorem on any finite nonzero base measure
`ν` for a decentralized `LocalizedPolicy` and bounded measurable Q-functions, discharging all
potential, partition-function, and replay-buffer KL integrabilities automatically. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight_of_bounded
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))}
    [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν]
    (π : LocalizedPolicy ι O A) {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {M c ρ : ℝ}
    (hqInd_meas : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hqTrunc_meas : ∀ j, Measurable (Function.uncurry (qTrunc j)))
    (hqInd_bdd : ∀ j o a, |qInd j o a| ≤ M) (hμν : ∀ oi, π.kernel i oi ≪ ν)
    (hllr : ∀ oi, Integrable (llr (π.kernel i oi) ν) (π.kernel i oi))
    (hEntInt : Integrable (fun oa : (∀ m, O m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) ν ai ∂π.kernel i (oa.1 i)) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a : ∀ m, A m),
      |qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| ≤ c * ρ ^ (κ + 1)) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) qInd -
        snaJointExpectedKL G κ i 𝒟 ν (π.kernel i) qTrunc| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  have hqTrunc_at : ∀ j (o : ∀ m, O m) (a : ∀ m, A m),
      |qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| ≤ M + c * ρ ^ (κ + 1) := fun j o a ↦ by
    have h1 := hqInd_bdd j o a; have h2 := hTrunc j o a
    linarith [abs_sub_abs_le_abs_sub (qTrunc j (restrictHop G j κ o) (restrictHop G j κ a))
      (qInd j o a), abs_sub_comm (qInd j o a)
      (qTrunc j (restrictHop G j κ o) (restrictHop G j κ a))]
  have hf_bdd : ∀ o a ai, |ctdeCriticPotential qInd o a i ai| ≤ M :=
    fun o a ai ↦ abs_ctdeCriticPotential_le (fun j ↦ hqInd_bdd j o (updateCoord a i ai))
  have hfHat_bdd : ∀ o a ai, |snaCriticPotential G κ qTrunc o a i ai| ≤ M + c * ρ ^ (κ + 1) :=
    fun o a ai ↦ abs_snaCriticPotential_le (fun j _ ↦ hqTrunc_at j o (updateCoord a i ai))
  let κPol : Kernel ((∀ m, O m) × (∀ m, A m)) (A i) :=
    (π.kernel i).comap (fun oa ↦ oa.1 i) ((measurable_pi_apply i).comp measurable_fst)
  have hIntCTDE : Integrable (fun oa ↦ ctdePointKL i ν (π.kernel i (oa.1 i)) qInd oa.1 oa.2) 𝒟 := by
    simp_rw [ctdePointKL_def]
    exact integrable_gibbsKLReal_of_bounded_kernel κPol (fun oa ↦ hμν (oa.1 i))
      (fun oa ↦ hllr (oa.1 i)) hEntInt (measurable_ctdeCriticPotential_joint hqInd_meas i)
      (fun oa ai ↦ hf_bdd oa.1 oa.2 ai)
  have hIntSNA : Integrable
      (fun oa ↦ snaPointKL G κ i ν (π.kernel i (oa.1 i)) qTrunc oa.1 oa.2) 𝒟 := by
    simp_rw [snaPointKL_def]
    exact integrable_gibbsKLReal_of_bounded_kernel κPol (fun oa ↦ hμν (oa.1 i))
      (fun oa ↦ hllr (oa.1 i)) hEntInt (measurable_snaCriticPotential_joint hqTrunc_meas i)
      (fun oa ai ↦ hfHat_bdd oa.1 oa.2 ai)
  exact abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight G κ i hμν hllr
    (fun o a ↦ integrable_of_abs_le (measurable_ctdeCriticPotential_action hqInd_meas o a i)
      (hf_bdd o a))
    (fun o a ↦ integrable_of_abs_le (measurable_snaCriticPotential_action hqTrunc_meas o a i)
      (hfHat_bdd o a))
    (fun o a ↦ integrable_exp_of_abs_le (measurable_ctdeCriticPotential_action hqInd_meas o a i)
      (hf_bdd o a))
    (fun o a ↦ integrable_exp_of_abs_le (measurable_snaCriticPotential_action hqTrunc_meas o a i)
      (hfHat_bdd o a))
    hIntCTDE hIntSNA hDecay hTrunc

/-- Uniform $2 c \rho^{\kappa+1}$ joint replay-buffer KL approximation theorem on any finite
nonzero base measure `ν` for a decentralized `LocalizedPolicy` and bounded measurable
Q-functions. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_of_bounded
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))}
    [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν]
    (π : LocalizedPolicy ι O A) {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {M c ρ : ℝ}
    (hqInd_meas : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hqTrunc_meas : ∀ j, Measurable (Function.uncurry (qTrunc j)))
    (hqInd_bdd : ∀ j o a, |qInd j o a| ≤ M) (hμν : ∀ oi, π.kernel i oi ≪ ν)
    (hllr : ∀ oi, Integrable (llr (π.kernel i oi) ν) (π.kernel i oi))
    (hEntInt : Integrable (fun oa : (∀ m, O m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) ν ai ∂π.kernel i (oa.1 i)) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a : ∀ m, A m),
      |qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| ≤ c * ρ ^ (κ + 1)) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) qInd -
        snaJointExpectedKL G κ i 𝒟 ν (π.kernel i) qTrunc| ≤ 2 * c * ρ ^ (κ + 1) := by
  obtain ⟨oa₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure 𝒟
  have hB₀ : 0 ≤ c * ρ ^ (κ + 1) := (abs_nonneg _).trans (hTrunc i oa₀.1 oa₀.2)
  exact (abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight_of_bounded G κ i π hqInd_meas
    hqTrunc_meas hqInd_bdd hμν hllr hEntInt hDecay hTrunc).trans
    ((one_add_card_hopNeighborhood_div_mul_le G i κ hB₀).trans_eq (by ring))

/-- Self-contained fixed-baseline-action replay-buffer KL approximation theorem on any finite
nonzero base measure `ν` for a decentralized `LocalizedPolicy` and bounded measurable
Q-functions. -/
theorem abs_ctdeExpectedKL_sub_snaExpectedKL_le_of_bounded
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) {𝒟 : Measure (∀ m, O m)} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν] (π : LocalizedPolicy ι O A)
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} (a : ∀ m, A m) {M c ρ : ℝ}
    (hqInd_meas : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hqTrunc_meas : ∀ j, Measurable (Function.uncurry (qTrunc j)))
    (hqInd_bdd : ∀ j o a', |qInd j o a'| ≤ M) (hμν : ∀ oi, π.kernel i oi ≪ ν)
    (hllr : ∀ oi, Integrable (llr (π.kernel i oi) ν) (π.kernel i oi))
    (hEntInt : Integrable (fun o : ∀ m, O m ↦
      ∫ ai, llr (π.kernel i (o i)) ν ai ∂π.kernel i (o i)) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o a' - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |ctdeExpectedKL i 𝒟 ν (π.kernel i) qInd a -
        snaExpectedKL G κ i 𝒟 ν (π.kernel i) qTrunc a| ≤ 2 * c * ρ ^ (κ + 1) := by
  have hqTrunc_at : ∀ j (o : ∀ m, O m) (a' : ∀ m, A m),
      |qTrunc j (restrictHop G j κ o) (restrictHop G j κ a')| ≤
        M + c * ρ ^ (κ + 1) := fun j o a' ↦ by
    have h1 := hqInd_bdd j o a'; have h2 := hTrunc j o a'
    linarith [abs_sub_abs_le_abs_sub (qTrunc j (restrictHop G j κ o) (restrictHop G j κ a'))
      (qInd j o a'), abs_sub_comm (qInd j o a')
      (qTrunc j (restrictHop G j κ o) (restrictHop G j κ a'))]
  have hf_bdd : ∀ o ai, |ctdeCriticPotential qInd o a i ai| ≤ M :=
    fun o ai ↦ abs_ctdeCriticPotential_le (fun j ↦ hqInd_bdd j o (updateCoord a i ai))
  have hfHat_bdd : ∀ o ai, |snaCriticPotential G κ qTrunc o a i ai| ≤ M + c * ρ ^ (κ + 1) :=
    fun o ai ↦ abs_snaCriticPotential_le (fun j _ ↦ hqTrunc_at j o (updateCoord a i ai))
  let κPol : Kernel (∀ m, O m) (A i) := (π.kernel i).comap (fun o ↦ o i) (measurable_pi_apply i)
  have hF_meas : Measurable (Function.uncurry fun o ai ↦ ctdeCriticPotential qInd o a i ai) :=
    (measurable_ctdeCriticPotential_joint hqInd_meas i).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hFHat_meas : Measurable (Function.uncurry
      fun o ai ↦ snaCriticPotential G κ qTrunc o a i ai) :=
    (measurable_snaCriticPotential_joint hqTrunc_meas i).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hIntCTDE : Integrable (fun o ↦ ctdePointKL i ν (π.kernel i (o i)) qInd o a) 𝒟 := by
    simp_rw [ctdePointKL_def]
    exact integrable_gibbsKLReal_of_bounded_kernel κPol (fun o ↦ hμν (o i)) (fun o ↦ hllr (o i))
      hEntInt hF_meas hf_bdd
  have hIntSNA : Integrable (fun o ↦ snaPointKL G κ i ν (π.kernel i (o i)) qTrunc o a) 𝒟 := by
    simp_rw [snaPointKL_def]
    exact integrable_gibbsKLReal_of_bounded_kernel κPol (fun o ↦ hμν (o i)) (fun o ↦ hllr (o i))
      hEntInt hFHat_meas hfHat_bdd
  exact abs_ctdeExpectedKL_sub_snaExpectedKL_le G κ i hμν hllr
    (fun o ↦ integrable_of_abs_le (measurable_ctdeCriticPotential_action hqInd_meas o a i)
      (hf_bdd o))
    (fun o ↦ integrable_of_abs_le (measurable_snaCriticPotential_action hqTrunc_meas o a i)
      (hfHat_bdd o))
    (fun o ↦ integrable_exp_of_abs_le (measurable_ctdeCriticPotential_action hqInd_meas o a i)
      (hf_bdd o))
    (fun o ↦ integrable_exp_of_abs_le (measurable_snaCriticPotential_action hqTrunc_meas o a i)
      (hfHat_bdd o))
    hIntCTDE hIntSNA hDecay hTrunc

/-- Self-contained tight joint replay-buffer KL bound directly for `HasExponentialDecay G c ρ qInd`
and expectation-truncated critics `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_tight_of_bounded
    {G : SimpleGraph ι} (κ : ℕ) (i : ι) {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))}
    [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν]
    (π : LocalizedPolicy ι O A) {M c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hqInd_meas : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hqInd_bdd : ∀ j o a, |qInd j o a| ≤ M) (hμν : ∀ oi, π.kernel i oi ≪ ν)
    (hllr : ∀ oi, Integrable (llr (π.kernel i oi) ν) (π.kernel i oi))
    (hEntInt : Integrable (fun oa : (∀ m, O m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) ν ai ∂π.kernel i (oa.1 i)) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) qInd -
        snaJointExpectedKL G κ i 𝒟 ν (π.kernel i)
          (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j))| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) :=
  abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_tight_of_bounded G κ i π hqInd_meas
    (fun j ↦ measurable_uncurry_truncatedQ G j κ (μRem j κ) (hqInd_meas j)) hqInd_bdd hμν hllr
    hEntInt (fun j ↦ hdec.abs_sub_le j κ) fun j o a ↦
      abs_sub_truncatedQ_restrictHop_le_of_bounded hdec μRem (hqInd_meas j) (hqInd_bdd j) κ o a

/-- Self-contained uniform $2 c \rho^{\kappa+1}$ joint replay-buffer KL bound directly for
`HasExponentialDecay G c ρ qInd` and `truncatedQ G j κ (μRem j κ) (qInd j)`. -/
theorem abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_of_bounded
    {G : SimpleGraph ι} (κ : ℕ) (i : ι) {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))}
    [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν]
    (π : LocalizedPolicy ι O A) {M c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdec : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement G j r, O m) × (∀ m : hopComplement G j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hqInd_meas : ∀ j, Measurable (Function.uncurry (qInd j)))
    (hqInd_bdd : ∀ j o a, |qInd j o a| ≤ M) (hμν : ∀ oi, π.kernel i oi ≪ ν)
    (hllr : ∀ oi, Integrable (llr (π.kernel i oi) ν) (π.kernel i oi))
    (hEntInt : Integrable (fun oa : (∀ m, O m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) ν ai ∂π.kernel i (oa.1 i)) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) qInd -
        snaJointExpectedKL G κ i 𝒟 ν (π.kernel i)
          (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j))| ≤ 2 * c * ρ ^ (κ + 1) :=
  abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_of_bounded G κ i π hqInd_meas
    (fun j ↦ measurable_uncurry_truncatedQ G j κ (μRem j κ) (hqInd_meas j)) hqInd_bdd hμν hllr
    hEntInt (fun j ↦ hdec.abs_sub_le j κ) fun j o a ↦
      abs_sub_truncatedQ_restrictHop_le_of_bounded hdec μRem (hqInd_meas j) (hqInd_bdd j) κ o a

private lemma uniform_stageReward_bound_of_oscillation {J : Type*} [Finite J]
    {X Y : J → Type*} {stageReward : ∀ i, X i → Y i → ℝ} {rBar : ℝ}
    (hosc : ∀ j, ∃ m : ℝ, ∀ o a, m ≤ stageReward j o a ∧ stageReward j o a ≤ m + rBar) :
    ∃ R : ℝ, ∀ j o a, |stageReward j o a| ≤ R := by
  classical
  let _ := Fintype.ofFinite J
  choose mFn hmFn using hosc
  let R : ℝ := ∑ j : J, (|mFn j| + |mFn j + rBar|)
  refine ⟨R, fun j o a ↦ ?_⟩
  have hj : |mFn j| + |mFn j + rBar| ≤ R :=
    Finset.single_le_sum (f := fun k : J ↦ |mFn k| + |mFn k + rBar|)
      (fun k _ ↦ by positivity) (Finset.mem_univ j)
  have hbounds := hmFn j o a
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le (mFn j), abs_nonneg (mFn j + rBar)],
      by linarith [le_abs_self (mFn j + rBar), abs_nonneg (mFn j)]⟩

/-- End-to-end state-action KL approximation theorem for any fully state-observed `NetworkedMDP`
with stage-reward oscillation at most `rBar`: composes exponential Q-function decay,
`truncatedQ` approximation, and the tight Boltzmann-Gibbs KL bound. -/
theorem NetworkedMDP.abs_stateIndividualQ_jointExpectedKL_sub_le_tight
    (M : NetworkedMDP ι S S A) (π : LocalizedPolicy ι S A) (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, S m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν] {rBar : ℝ}
    (hosc : ∀ j, ∃ m : ℝ, ∀ s a, m ≤ M.stageReward j s a ∧ M.stageReward j s a ≤ m + rBar)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement M.graph j r, S m) × (∀ m : hopComplement M.graph j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hμν : ∀ si, π.kernel i si ≪ ν)
    (hllr : ∀ si, Integrable (llr (π.kernel i si) ν) (π.kernel i si))
    (hEntInt : Integrable (fun sa : (∀ m, S m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (sa.1 i)) ν ai ∂π.kernel i (sa.1 i)) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) (M.stateIndividualQ π) -
        snaJointExpectedKL M.graph κ i 𝒟 ν (π.kernel i)
          (fun j ↦ truncatedQ M.graph j κ (μRem j κ) (M.stateIndividualQ π j))| ≤
      (1 + ((hopNeighborhood M.graph i κ).card : ℝ) / (Fintype.card ι : ℝ)) *
        ((rBar / (1 - M.discount)) * M.discount ^ (κ + 1)) := by
  obtain ⟨R, hR⟩ := uniform_stageReward_bound_of_oscillation hosc
  exact abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_tight_of_bounded κ i π
    (M.hasExponentialDecay_stateIndividualQ_of_oscillation_le π hosc) μRem
    (M.measurable_uncurry_stateIndividualQ π) (M.abs_stateIndividualQ_le π hR) hμν hllr hEntInt

/-- Uniform $2 \frac{\overline{r}}{1 - \gamma} \gamma^{\kappa+1}$ state-action KL approximation
theorem for any fully state-observed `NetworkedMDP` with stage-reward oscillation at most `rBar`. -/
theorem NetworkedMDP.abs_stateIndividualQ_jointExpectedKL_sub_le
    (M : NetworkedMDP ι S S A) (π : LocalizedPolicy ι S A) (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, S m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν] {rBar : ℝ}
    (hosc : ∀ j, ∃ m : ℝ, ∀ s a, m ≤ M.stageReward j s a ∧ M.stageReward j s a ≤ m + rBar)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement M.graph j r, S m) × (∀ m : hopComplement M.graph j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hμν : ∀ si, π.kernel i si ≪ ν)
    (hllr : ∀ si, Integrable (llr (π.kernel i si) ν) (π.kernel i si))
    (hEntInt : Integrable (fun sa : (∀ m, S m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (sa.1 i)) ν ai ∂π.kernel i (sa.1 i)) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) (M.stateIndividualQ π) -
        snaJointExpectedKL M.graph κ i 𝒟 ν (π.kernel i)
          (fun j ↦ truncatedQ M.graph j κ (μRem j κ) (M.stateIndividualQ π j))| ≤
      2 * (rBar / (1 - M.discount)) * M.discount ^ (κ + 1) := by
  obtain ⟨R, hR⟩ := uniform_stageReward_bound_of_oscillation hosc
  exact abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_of_bounded κ i π
    (M.hasExponentialDecay_stateIndividualQ_of_oscillation_le π hosc) μRem
    (M.measurable_uncurry_stateIndividualQ π) (M.abs_stateIndividualQ_le π hR) hμν hllr hEntInt

/-- End-to-end observation-action KL approximation theorem for any partially observed
`NetworkedMDP` under local initial state belief kernels `β₀` and stage-reward oscillation at most
`rBar`. -/
theorem NetworkedMDP.abs_obsIndividualQ_jointExpectedKL_sub_le
    (M : NetworkedMDP ι S O A) (β₀ : ∀ j, Kernel (O j) (S j)) [∀ j, IsMarkovKernel (β₀ j)]
    (π : LocalizedPolicy ι O A) (κ : ℕ) (i : ι)
    {𝒟 : Measure ((∀ m, O m) × (∀ m, A m))} [IsProbabilityMeasure 𝒟]
    {ν : Measure (A i)} [IsFiniteMeasure ν] [NeZero ν] {rBar : ℝ}
    (hosc : ∀ j, ∃ m : ℝ, ∀ o a, m ≤ M.stageReward j o a ∧ M.stageReward j o a ≤ m + rBar)
    (μRem : ∀ j : ι, ∀ r : ℕ,
      Measure ((∀ m : hopComplement M.graph j r, O m) × (∀ m : hopComplement M.graph j r, A m)))
    [∀ j r, IsProbabilityMeasure (μRem j r)]
    (hμν : ∀ oi, π.kernel i oi ≪ ν)
    (hllr : ∀ oi, Integrable (llr (π.kernel i oi) ν) (π.kernel i oi))
    (hEntInt : Integrable (fun oa : (∀ m, O m) × (∀ m, A m) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) ν ai ∂π.kernel i (oa.1 i)) 𝒟) :
    |ctdeJointExpectedKL i 𝒟 ν (π.kernel i) (M.obsIndividualQ β₀ π) -
        snaJointExpectedKL M.graph κ i 𝒟 ν (π.kernel i)
          (fun j ↦ truncatedQ M.graph j κ (μRem j κ) (M.obsIndividualQ β₀ π j))| ≤
      2 * (rBar / (1 - M.discount)) * M.discount ^ (κ + 1) := by
  obtain ⟨R, hR⟩ := uniform_stageReward_bound_of_oscillation hosc
  exact abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_of_bounded κ i π
    (M.hasExponentialDecay_obsIndividualQ_of_oscillation_le β₀ π hosc) μRem
    (M.measurable_uncurry_obsIndividualQ β₀ π) (M.abs_obsIndividualQ_le β₀ π hR) hμν hllr hEntInt

end BoundedAutoIntegrable

/-! ### 2. Soft Actor Objective Corollaries (Section IV-B, Eq. (13)) -/

section ActorObjectiveCorollaries

variable {ι : Type*} [Fintype ι] {O A : ι → Type*}

/-- Temperature-scaled CTDE critic potential $\alpha^{-1} f$ entering the soft actor-critic
Boltzmann-Gibbs objective. -/
noncomputable def scaledCtdeCriticPotential (αTemp : ℝ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  ctdeCriticPotential qInd o a i ai / αTemp

theorem scaledCtdeCriticPotential_def (αTemp : ℝ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    scaledCtdeCriticPotential αTemp qInd o a i ai = ctdeCriticPotential qInd o a i ai / αTemp := by
  rfl

/-- Temperature-scaled SNA $\kappa$-hop truncated-critic potential $\alpha^{-1} \hat{f}$ entering
the soft actor-critic Boltzmann-Gibbs objective. -/
noncomputable def scaledSnaCriticPotential (G : SimpleGraph ι) (κ : ℕ) (αTemp : ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) : ℝ :=
  snaCriticPotential G κ qTrunc o a i ai / αTemp

theorem scaledSnaCriticPotential_def (G : SimpleGraph ι) (κ : ℕ) (αTemp : ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) (ai : A i) :
    scaledSnaCriticPotential G κ αTemp qTrunc o a i ai =
      snaCriticPotential G κ qTrunc o a i ai / αTemp := by rfl

private lemma ctdeCriticPotential_div (αTemp : ℝ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) :
    ctdeCriticPotential (fun j o' a' ↦ qInd j o' a' / αTemp) o a i =
      fun ai ↦ ctdeCriticPotential qInd o a i ai / αTemp := by
  ext ai; simp only [ctdeCriticPotential_def, ← Finset.sum_div]; ring

private lemma snaCriticPotential_div (G : SimpleGraph ι) (κ : ℕ) (αTemp : ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) (i : ι) :
    snaCriticPotential G κ (fun j oLoc aLoc ↦ qTrunc j oLoc aLoc / αTemp) o a i =
      fun ai ↦ snaCriticPotential G κ qTrunc o a i ai / αTemp := by
  ext ai; simp only [snaCriticPotential_def, ← Finset.sum_div]; ring

/-- Soft actor objective difference at temperature $\alpha > 0$ after adding the action-independent
log-partition normalization $\alpha \log Z_\nu(\cdot / \alpha)$: the discrepancy between the
normalized CTDE and SNA soft actor objectives equals $\alpha (D_{\mathrm{KL}}^{\mathrm{CTDE}} -
D_{\mathrm{KL}}^{\mathrm{SNA}})$ and is bounded by
$(1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$ for any fixed $\alpha > 0$. -/
theorem abs_normalizedActorPointObjective_sub_le (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ_i : Measure (A i)} [IsProbabilityMeasure μ_i]
    [SigmaFinite ν] [NeZero ν] {αTemp : ℝ} (hα : 0 < αTemp)
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : μ_i ≪ ν) (hllr : Integrable (llr μ_i ν) μ_i)
    (hfμ : Integrable (ctdeCriticPotential qInd o a i) μ_i)
    (hfHatμ : Integrable (snaCriticPotential G κ qTrunc o a i) μ_i)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai / αTemp)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai / αTemp)) ν)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o' : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o' a' - qTrunc j (restrictHop G j κ o') (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |(snaActorPointObjective ν αTemp μ_i (ctdeCriticPotential qInd o a i) +
        αTemp * Real.log (partitionFunction ν (scaledCtdeCriticPotential αTemp qInd o a i))) -
      (snaActorPointObjective ν αTemp μ_i (snaCriticPotential G κ qTrunc o a i) +
        αTemp * Real.log
          (partitionFunction ν (scaledSnaCriticPotential G κ αTemp qTrunc o a i)))| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  have h1 := snaActorPointObjective_eq_gibbsKLReal_of_pos hα hμν hllr hfμ hfν
  have h2 := snaActorPointObjective_eq_gibbsKLReal_of_pos hα hμν hllr hfHatμ hfHatν
  have hZ1 := ctdeCriticPotential_div αTemp qInd o a i
  have hZ2 := snaCriticPotential_div G κ αTemp qTrunc o a i
  have hDiff : (snaActorPointObjective ν αTemp μ_i (ctdeCriticPotential qInd o a i) +
        αTemp * Real.log (partitionFunction ν (scaledCtdeCriticPotential αTemp qInd o a i))) -
      (snaActorPointObjective ν αTemp μ_i (snaCriticPotential G κ qTrunc o a i) +
        αTemp * Real.log
          (partitionFunction ν (scaledSnaCriticPotential G κ αTemp qTrunc o a i))) =
      αTemp * (ctdePointKL i ν μ_i (fun j o' a' ↦ qInd j o' a' / αTemp) o a -
        snaPointKL G κ i ν μ_i (fun j oLoc aLoc ↦ qTrunc j oLoc aLoc / αTemp) o a) := by
    have hs1 : scaledCtdeCriticPotential αTemp qInd o a i =
        fun ai ↦ ctdeCriticPotential qInd o a i ai / αTemp := rfl
    have hs2 : scaledSnaCriticPotential G κ αTemp qTrunc o a i =
        fun ai ↦ snaCriticPotential G κ qTrunc o a i ai / αTemp := rfl
    rw [hs1, hs2, h1, h2, ctdePointKL_def, snaPointKL_def, hZ1, hZ2]; ring
  rw [hDiff, abs_mul, abs_of_pos hα]
  have hScale :
      |ctdePointKL i ν μ_i (fun j o' a' ↦ qInd j o' a' / αTemp) o a -
        snaPointKL G κ i ν μ_i (fun j oLoc aLoc ↦ qTrunc j oLoc aLoc / αTemp) o a| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) *
        ((c / αTemp) * ρ ^ (κ + 1)) := by
    refine abs_ctdePointKL_sub_snaPointKL_le_tight G κ i hμν hllr ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hZ1]; exact hfμ.div_const αTemp
    · rw [hZ2]; exact hfHatμ.div_const αTemp
    · simp_rw [hZ1]; exact hfν
    · simp_rw [hZ2]; exact hfHatν
    · intro j oLoc oRem oRem' aLoc aRem aRem'
      rw [← sub_div, abs_div, abs_of_pos hα, div_le_iff₀ hα]
      calc |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
              qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')|
          ≤ c * ρ ^ (κ + 1) := hDecay j oLoc oRem oRem' aLoc aRem aRem'
        _ = c / αTemp * ρ ^ (κ + 1) * αTemp := by field_simp [hα.ne']
    · intro j o' a'
      rw [← sub_div, abs_div, abs_of_pos hα, div_le_iff₀ hα]
      calc |qInd j o' a' - qTrunc j (restrictHop G j κ o') (restrictHop G j κ a')|
          ≤ c * ρ ^ (κ + 1) := hTrunc j o' a'
        _ = c / αTemp * ρ ^ (κ + 1) * αTemp := by field_simp [hα.ne']
  exact (mul_le_mul_of_nonneg_left hScale hα.le).trans_eq (by field_simp [hα.ne'])

/-- Policy-difference corollary for the unnormalized soft actor objective: because the
log-partition normalization $\alpha \log Z_\nu(\cdot / \alpha)$ does not depend on the actor
policy, the difference between two policies $\mu_1$ and $\mu_2$ under the CTDE soft actor
objective agrees with their difference under the SNA soft actor objective up to
$2 (1 + |\mathcal{N}_i^\kappa| / N) c \rho^{\kappa+1}$. -/
theorem abs_snaActorPointObjective_policy_diff_sub_le (G : SimpleGraph ι) (κ : ℕ) (i : ι)
    [MeasurableSpace (A i)] {ν μ₁ μ₂ : Measure (A i)} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [SigmaFinite ν] [NeZero ν] {αTemp : ℝ} (hα : 0 < αTemp)
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {o : ∀ m, O m} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν₁ : μ₁ ≪ ν) (hllr₁ : Integrable (llr μ₁ ν) μ₁)
    (hμν₂ : μ₂ ≪ ν) (hllr₂ : Integrable (llr μ₂ ν) μ₂)
    (hfμ₁ : Integrable (ctdeCriticPotential qInd o a i) μ₁)
    (hfHatμ₁ : Integrable (snaCriticPotential G κ qTrunc o a i) μ₁)
    (hfμ₂ : Integrable (ctdeCriticPotential qInd o a i) μ₂)
    (hfHatμ₂ : Integrable (snaCriticPotential G κ qTrunc o a i) μ₂)
    (hfν : Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai / αTemp)) ν)
    (hfHatν : Integrable (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai / αTemp)) ν)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o' : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o' a' - qTrunc j (restrictHop G j κ o') (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |(snaActorPointObjective ν αTemp μ₁ (ctdeCriticPotential qInd o a i) -
        snaActorPointObjective ν αTemp μ₂ (ctdeCriticPotential qInd o a i)) -
      (snaActorPointObjective ν αTemp μ₁ (snaCriticPotential G κ qTrunc o a i) -
        snaActorPointObjective ν αTemp μ₂ (snaCriticPotential G κ qTrunc o a i))| ≤
      2 * (1 + ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ)) * (c * ρ ^ (κ + 1)) := by
  have hb₁ := abs_normalizedActorPointObjective_sub_le G κ i hα hμν₁ hllr₁ hfμ₁ hfHatμ₁
    hfν hfHatν hDecay hTrunc
  have hb₂ := abs_normalizedActorPointObjective_sub_le G κ i hα hμν₂ hllr₂ hfμ₂ hfHatμ₂
    hfν hfHatν hDecay hTrunc
  have hId :
      (snaActorPointObjective ν αTemp μ₁ (ctdeCriticPotential qInd o a i) -
          snaActorPointObjective ν αTemp μ₂ (ctdeCriticPotential qInd o a i)) -
        (snaActorPointObjective ν αTemp μ₁ (snaCriticPotential G κ qTrunc o a i) -
          snaActorPointObjective ν αTemp μ₂ (snaCriticPotential G κ qTrunc o a i)) =
      ((snaActorPointObjective ν αTemp μ₁ (ctdeCriticPotential qInd o a i) +
          αTemp * Real.log (partitionFunction ν (scaledCtdeCriticPotential αTemp qInd o a i))) -
        (snaActorPointObjective ν αTemp μ₁ (snaCriticPotential G κ qTrunc o a i) +
          αTemp * Real.log
            (partitionFunction ν (scaledSnaCriticPotential G κ αTemp qTrunc o a i)))) -
      ((snaActorPointObjective ν αTemp μ₂ (ctdeCriticPotential qInd o a i) +
          αTemp * Real.log (partitionFunction ν (scaledCtdeCriticPotential αTemp qInd o a i))) -
        (snaActorPointObjective ν αTemp μ₂ (snaCriticPotential G κ qTrunc o a i) +
          αTemp * Real.log
            (partitionFunction ν (scaledSnaCriticPotential G κ αTemp qTrunc o a i)))) := by ring
  rw [hId]
  exact (abs_sub _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))

/-- Expected temperature-scaled CTDE vs. SNA soft actor objective bound over a replay-buffer
observation probability measure `𝒟`. -/
theorem abs_normalizedActorObjective_sub_le [∀ m, MeasurableSpace (O m)]
    (G : SimpleGraph ι) (κ : ℕ) (i : ι) [MeasurableSpace (A i)]
    {𝒟 : Measure (∀ m, O m)} [IsProbabilityMeasure 𝒟] {ν : Measure (A i)} [SigmaFinite ν]
    [NeZero ν] {π_i : O i → Measure (A i)} [∀ oi, IsProbabilityMeasure (π_i oi)]
    {αTemp : ℝ} (hα : 0 < αTemp) {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ} {a : ∀ m, A m} {c ρ : ℝ}
    (hμν : ∀ oi, π_i oi ≪ ν) (hllr : ∀ oi, Integrable (llr (π_i oi) ν) (π_i oi))
    (hfμ : ∀ o, Integrable (ctdeCriticPotential qInd o a i) (π_i (o i)))
    (hfHatμ : ∀ o, Integrable (snaCriticPotential G κ qTrunc o a i) (π_i (o i)))
    (hfν : ∀ o, Integrable (fun ai ↦ Real.exp (ctdeCriticPotential qInd o a i ai / αTemp)) ν)
    (hfHatν : ∀ o, Integrable
      (fun ai ↦ Real.exp (snaCriticPotential G κ qTrunc o a i ai / αTemp)) ν)
    (hIntCTDE : Integrable (fun o ↦
      snaActorPointObjective ν αTemp (π_i (o i)) (ctdeCriticPotential qInd o a i) +
        αTemp * Real.log
          (partitionFunction ν (scaledCtdeCriticPotential αTemp qInd o a i))) 𝒟)
    (hIntSNA : Integrable (fun o ↦
      snaActorPointObjective ν αTemp (π_i (o i)) (snaCriticPotential G κ qTrunc o a i) +
        αTemp * Real.log
          (partitionFunction ν (scaledSnaCriticPotential G κ αTemp qTrunc o a i))) 𝒟)
    (hDecay : ∀ (j : ι) (oLoc : ∀ m : hopNeighborhood G j κ, O m)
      (oRem oRem' : ∀ m : hopComplement G j κ, O m) (aLoc : ∀ m : hopNeighborhood G j κ, A m)
      (aRem aRem' : ∀ m : hopComplement G j κ, A m),
      |qInd j (mergeHop G j κ oLoc oRem) (mergeHop G j κ aLoc aRem) -
        qInd j (mergeHop G j κ oLoc oRem') (mergeHop G j κ aLoc aRem')| ≤ c * ρ ^ (κ + 1))
    (hTrunc : ∀ (j : ι) (o' : ∀ m, O m) (a' : ∀ m, A m),
      |qInd j o' a' - qTrunc j (restrictHop G j κ o') (restrictHop G j κ a')| ≤ c * ρ ^ (κ + 1)) :
    |(∫ o, (snaActorPointObjective ν αTemp (π_i (o i)) (ctdeCriticPotential qInd o a i) +
          αTemp * Real.log
            (partitionFunction ν (scaledCtdeCriticPotential αTemp qInd o a i))) ∂𝒟) -
      (∫ o, (snaActorPointObjective ν αTemp (π_i (o i)) (snaCriticPotential G κ qTrunc o a i) +
          αTemp * Real.log
            (partitionFunction ν (scaledSnaCriticPotential G κ αTemp qTrunc o a i))) ∂𝒟)| ≤
      2 * c * ρ ^ (κ + 1) := by
  obtain ⟨o₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure 𝒟
  have hB : 0 ≤ c * ρ ^ (κ + 1) := (abs_nonneg _).trans (hTrunc i o₀ a)
  refine (abs_integral_sub_integral_le hIntCTDE hIntSNA fun o ↦
    abs_normalizedActorPointObjective_sub_le G κ i hα (hμν (o i)) (hllr (o i)) (hfμ o)
      (hfHatμ o) (hfν o) (hfHatν o) hDecay hTrunc).trans ?_
  exact (one_add_card_hopNeighborhood_div_mul_le G i κ hB).trans_eq (by ring)

end ActorObjectiveCorollaries

/-! ### 3. Critic Input-Dimension Scalability and 6-DG Radial Path Network -/

section CriticInputDimensions

/-- CTDE critic input dimension `(obsDim + actDim) * N` for a network of `N` agents (equals `10 * N`
in the inverter-based voltage-control benchmark with 9 local measurements and 1 voltage reference
action per DG). -/
def ctdeCriticInputDim (N obsDim actDim : ℕ) : ℕ := (obsDim + actDim) * N

theorem ctdeCriticInputDim_def (N obsDim actDim : ℕ) :
    ctdeCriticInputDim N obsDim actDim = (obsDim + actDim) * N := by rfl

/-- SNA $\kappa$-hop critic input dimension `(obsDim + actDim) * |\mathcal{N}_i^\kappa|` for agent
`i` in a network graph `G`. -/
noncomputable def snaCriticInputDim {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (κ : ℕ)
    (obsDim actDim : ℕ) (i : ι) : ℕ := (obsDim + actDim) * (hopNeighborhood G i κ).card

theorem snaCriticInputDim_def {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (κ : ℕ)
    (obsDim actDim : ℕ) (i : ι) :
    snaCriticInputDim G κ obsDim actDim i = (obsDim + actDim) * (hopNeighborhood G i κ).card := by
  rfl

/-- Maximum SNA critic input dimension across all agents in `G`. -/
noncomputable def snaMaxCriticInputDim {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (κ : ℕ)
    (obsDim actDim : ℕ) : ℕ :=
  (Finset.univ.image (snaCriticInputDim G κ obsDim actDim)).max.getD 0

/-- Average SNA critic input dimension across all agents in `G`. -/
noncomputable def snaAvgCriticInputDim {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (κ : ℕ)
    (obsDim actDim : ℕ) : ℚ :=
  (∑ i : ι, (snaCriticInputDim G κ obsDim actDim i : ℚ)) / (Fintype.card ι : ℚ)

theorem snaCriticInputDim_le_ctdeCriticInputDim {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (κ obsDim actDim : ℕ) (i : ι) :
    snaCriticInputDim G κ obsDim actDim i ≤ ctdeCriticInputDim (Fintype.card ι) obsDim actDim :=
  Nat.mul_le_mul_left _ (card_hopNeighborhood_le_card G i κ)

theorem snaCriticInputDim_lt_ctdeCriticInputDim {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    {κ obsDim actDim : ℕ} (hDim : 0 < obsDim + actDim) {i : ι}
    (hComp : (hopComplement G i κ).Nonempty) :
    snaCriticInputDim G κ obsDim actDim i < ctdeCriticInputDim (Fintype.card ι) obsDim actDim := by
  refine Nat.mul_lt_mul_of_pos_left ?_ hDim
  have hsum := card_hopNeighborhood_add_card_hopComplement G i κ
  have hpos := hComp.card_pos; omega

/-- Exact CTDE critic input dimensions `60, 540, 840, 1140` for `N = 6, 54, 84, 114` DGs with 9
local observations and 1 scalar voltage-reference action per DG. -/
theorem table1_ctdeCriticInputDims :
    ctdeCriticInputDim 6 9 1 = 60 ∧ ctdeCriticInputDim 54 9 1 = 540 ∧
      ctdeCriticInputDim 84 9 1 = 840 ∧ ctdeCriticInputDim 114 9 1 = 1140 := by decide

/-- Concrete 6-bus path network $0 - 1 - 2 - 3 - 4 - 5$ modeling a 6-DG radial feeder. -/
abbrev sixDGPathGraph : SimpleGraph (Fin 6) := SimpleGraph.pathGraph 6

/-- Exact graph distance on the 6-DG path graph: `edist i j = |i - j|`. -/
theorem sixDGPathGraph_edist (i j : Fin 6) :
    sixDGPathGraph.edist i j = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ∞) :=
  SimpleGraph.edist_pathGraph i j

private lemma sixDGPathGraph_mem_hopOne_iff (i j : Fin 6) :
    j ∈ hopNeighborhood sixDGPathGraph i 1 ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1 := by
  rw [mem_hopNeighborhood, sixDGPathGraph_edist]; exact_mod_cast Iff.rfl

private lemma sixDGPathGraph_card_hopOne_cases (i : Fin 6) :
    (hopNeighborhood sixDGPathGraph i 1).card = if i = 0 ∨ i = 5 then 2 else 3 := by
  have heq : hopNeighborhood sixDGPathGraph i 1 =
      Finset.univ.filter (fun j : Fin 6 ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1) := by
    ext j
    rw [Finset.mem_filter]
    simp
  rw [heq]; fin_cases i <;> decide

/-- For every generator $i \in \mathrm{Fin}\,6$ in the 6-DG path graph with $\kappa = 1$,
$|\mathcal{N}_i^1| \in \{2, 3\} < 6$, so $\mathcal{N}_{-i}^1$ is strictly nonempty everywhere and
the 1-hop SNA critic input dimension is strictly less than 60 (maximum 30, average $80/3$). -/
theorem sixDGPathGraph_hopOne_strict_separation (i : Fin 6) :
    (hopComplement sixDGPathGraph i 1).Nonempty ∧
      snaCriticInputDim sixDGPathGraph 1 9 1 i ≤ 30 ∧
      snaCriticInputDim sixDGPathGraph 1 9 1 i < ctdeCriticInputDim 6 9 1 := by
  have hcard : (hopNeighborhood sixDGPathGraph i 1).card ≤ 3 := by
    rw [sixDGPathGraph_card_hopOne_cases]; split_ifs <;> norm_num
  have hcomp_card : 3 ≤ (hopComplement sixDGPathGraph i 1).card := by
    have hsum := card_hopNeighborhood_add_card_hopComplement sixDGPathGraph i 1
    simp only [Fintype.card_fin] at hsum; omega
  have hne : (hopComplement sixDGPathGraph i 1).Nonempty := Finset.card_pos.mp (by omega)
  have hdim_le : snaCriticInputDim sixDGPathGraph 1 9 1 i ≤ 30 := by
    unfold snaCriticInputDim; omega
  have hdim_lt : snaCriticInputDim sixDGPathGraph 1 9 1 i < ctdeCriticInputDim 6 9 1 := by
    simpa [Fintype.card_fin] using
      snaCriticInputDim_lt_ctdeCriticInputDim sixDGPathGraph (κ := 1) (by norm_num) hne
  exact ⟨hne, hdim_le, hdim_lt⟩

/-- Maximum 1-hop SNA critic input dimension across all 6 DGs on `sixDGPathGraph` equals `30`. -/
theorem sixDGPathGraph_max_inputDim : snaMaxCriticInputDim sixDGPathGraph 1 9 1 = 30 := by
  unfold snaMaxCriticInputDim snaCriticInputDim
  have h1 : (hopNeighborhood sixDGPathGraph 1 1).card = 3 := by
    rw [sixDGPathGraph_card_hopOne_cases]; decide
  have hle : ∀ i : Fin 6, (9 + 1) * (hopNeighborhood sixDGPathGraph i 1).card ≤ 30 := fun i ↦ by
    have hc : (hopNeighborhood sixDGPathGraph i 1).card ≤ 3 := by
      rw [sixDGPathGraph_card_hopOne_cases]; split_ifs <;> norm_num
    omega
  have hmem : 30 ∈ Finset.univ.image
      (fun i : Fin 6 ↦ (9 + 1) * (hopNeighborhood sixDGPathGraph i 1).card) :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by omega⟩
  have hmax : (Finset.univ.image
      (fun i : Fin 6 ↦ (9 + 1) * (hopNeighborhood sixDGPathGraph i 1).card)).max = some 30 := by
    refine le_antisymm (Finset.max_le fun x hx ↦ ?_) (Finset.le_max hmem)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact WithBot.coe_le_coe.mpr (hle i)
  rw [hmax]; rfl

/-- Average 1-hop SNA critic input dimension across all 6 DGs on `sixDGPathGraph` equals `80 / 3`.
-/
theorem sixDGPathGraph_avg_inputDim : snaAvgCriticInputDim sixDGPathGraph 1 9 1 = (80 / 3 : ℚ) := by
  unfold snaAvgCriticInputDim snaCriticInputDim
  simp_rw [sixDGPathGraph_card_hopOne_cases]
  rw [Fin.sum_univ_six, Fintype.card_fin]; simp; norm_num

end CriticInputDimensions

/-! ### 4. Continuous-Action Localized Policy and End-to-End 6-DG Voltage-Control MDP Theorems -/

section VoltageControlMDPInstantiation

/-- Finite nonzero continuous reference measure $\nu_{\mathrm{DG}} = \mathrm{Lebesgue}|_{[-1, 1]}$
on scalar inverter voltage-reference actions $V_{mi} \in [-1, 1]$. -/
noncomputable def dgActionBaseMeasure : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)

theorem dgActionBaseMeasure_univ : dgActionBaseMeasure Set.univ = 2 := by
  rw [dgActionBaseMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]
  norm_num

/-- Finite-measure instance for `dgActionBaseMeasure`
($\nu_{\mathrm{DG}}(\mathbb{R}) = 2 < \infty$). -/
instance instIsFiniteMeasureDgActionBaseMeasure : IsFiniteMeasure dgActionBaseMeasure :=
  ⟨by rw [dgActionBaseMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

/-- Nonzero-measure instance for `dgActionBaseMeasure` ($\nu_{\mathrm{DG}}(\mathbb{R}) = 2 \ne 0$).
-/
instance instNeZeroDgActionBaseMeasure : NeZero dgActionBaseMeasure :=
  ⟨fun h ↦ by
    have huniv : dgActionBaseMeasure Set.univ = 0 := by simp [h]
    rw [dgActionBaseMeasure_univ] at huniv; norm_num at huniv⟩

/-- Uniform normalized density `(1/2) * 1_{[-1,1]}` wrt `dgActionBaseMeasure`, realizing a
concrete continuous-action localized policy $\pi_{\mathrm{DG}}$ on `Fin N → ℝ` voltage-reference
controls. -/
noncomputable def dgUniformPolicy (N : ℕ) :
    LocalizedPolicy (Fin N) (fun _ ↦ DGObservation) (fun _ ↦ ℝ) :=
  LocalizedPolicy.ofDensity (fun _ ↦ dgActionBaseMeasure)
    (fun _ _ _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) (fun _ ↦ measurable_const) fun _ _ ↦ by
      rw [lintegral_const, dgActionBaseMeasure_univ, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

theorem dgUniformPolicy_kernel_apply (N : ℕ) (i : Fin N) (o : DGObservation) :
    (dgUniformPolicy N).kernel i o =
      dgActionBaseMeasure.withDensity (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) := by
  unfold dgUniformPolicy
  exact LocalizedPolicy.ofDensity_kernel_apply (O := fun _ ↦ DGObservation)
    (A := fun _ ↦ ℝ) _ _ _ _ i o

private lemma dgUniformPolicy_kernel_eq_smul (N : ℕ) (i : Fin N) (o : DGObservation) :
    (dgUniformPolicy N).kernel i o = (ENNReal.ofReal (1 / 2 : ℝ)) • dgActionBaseMeasure := by
  rw [dgUniformPolicy_kernel_apply]
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_const, smul_apply, smul_eq_mul, mul_comm]

theorem dgUniformPolicy_absolutelyContinuous (N : ℕ) (i : Fin N) (o : DGObservation) :
    (dgUniformPolicy N).kernel i o ≪ dgActionBaseMeasure := by
  rw [dgUniformPolicy_kernel_apply]; exact withDensity_absolutelyContinuous _ _

private lemma llr_dgUniformPolicy_ae (N : ℕ) (i : Fin N) (o : DGObservation) :
    llr ((dgUniformPolicy N).kernel i o) dgActionBaseMeasure =ᵐ[(dgUniformPolicy N).kernel i o]
      fun _ ↦ Real.log (1 / 2 : ℝ) := by
  have h12_ne_zero : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h12_ne_top : ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmul := llr_smul_left (Measure.AbsolutelyContinuous.rfl (μ := dgActionBaseMeasure))
    (ENNReal.ofReal (1 / 2 : ℝ)) h12_ne_zero h12_ne_top
  have hEq0 : llr ((ENNReal.ofReal (1 / 2 : ℝ)) • dgActionBaseMeasure) dgActionBaseMeasure
      =ᵐ[dgActionBaseMeasure] fun _ ↦ Real.log (1 / 2 : ℝ) := by
    filter_upwards [hsmul, llr_self dgActionBaseMeasure] with a ha1 ha2
    have htoReal : (ENNReal.ofReal (1 / 2 : ℝ)).toReal = (1 / 2 : ℝ) :=
      ENNReal.toReal_ofReal (by norm_num)
    simp only [ha1, ha2, Pi.zero_apply, zero_add, htoReal]
  have hac : (dgUniformPolicy N).kernel i o ≪ dgActionBaseMeasure :=
    dgUniformPolicy_absolutelyContinuous N i o
  rw [dgUniformPolicy_kernel_eq_smul] at hac ⊢
  exact hac.ae_le hEq0

theorem integrable_llr_dgUniformPolicy (N : ℕ) (i : Fin N) (o : DGObservation) :
    Integrable (llr ((dgUniformPolicy N).kernel i o) dgActionBaseMeasure)
      ((dgUniformPolicy N).kernel i o) :=
  (integrable_const (Real.log (1 / 2 : ℝ))).congr (llr_dgUniformPolicy_ae N i o).symm

theorem integral_llr_dgUniformPolicy (N : ℕ) (i : Fin N) (o : DGObservation) :
    ∫ ai, llr ((dgUniformPolicy N).kernel i o) dgActionBaseMeasure ai
      ∂(dgUniformPolicy N).kernel i o = Real.log (1 / 2 : ℝ) := by
  rw [integral_congr_ae (llr_dgUniformPolicy_ae N i o), integral_const, probReal_univ, one_smul]

/-- End-to-end multi-DG voltage-control KL bound on `canonicalDGVoltageMDP G γ hγ₀ hγ₁` for any
$N$-DG network graph `G : SimpleGraph (Fin N)`, truncation radius `κ : ℕ`, time step `t : ℕ`, and
remote probability distribution family `μRem`: applies `canonicalDGVoltageMDP_hasExponentialDecay`
and `truncatedQ` directly to `M.stateIndividualQ (dgUniformPolicy N)`. -/
theorem canonicalDGVoltageMDP_jointExpectedKL_bound_tight {N : ℕ} (G : SimpleGraph (Fin N))
    (κ : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : Measure (Fin N → DGObservation)) [IsProbabilityMeasure μ₀]
    (μRem : ∀ j : Fin N, ∀ r : ℕ,
      Measure ((∀ _ : hopComplement G j r, DGObservation) × (∀ _ : hopComplement G j r, ℝ)))
    [∀ j r, IsProbabilityMeasure (μRem j r)] (t : ℕ) (i : Fin N) :
    let M := canonicalDGVoltageMDP G γ hγ₀ hγ₁
    let π := dgUniformPolicy N
    let 𝒟 : Measure ((Fin N → DGObservation) × (Fin N → ℝ)) :=
      (M.trajMeasure μ₀ π).map (fun ω ↦ ω t)
    |ctdeJointExpectedKL i 𝒟 dgActionBaseMeasure (π.kernel i) (M.stateIndividualQ π) -
        snaJointExpectedKL G κ i 𝒟 dgActionBaseMeasure (π.kernel i)
          (fun j ↦ truncatedQ G j κ (μRem j κ) (M.stateIndividualQ π j))| ≤
      (1 + ((hopNeighborhood G i κ).card : ℝ) / (N : ℝ)) *
        (((201 / 20 : ℝ) / (1 - γ)) * γ ^ (κ + 1)) := by
  intro M π 𝒟
  have hEvalMeas : Measurable (fun ω : ℕ → (Fin N → DGObservation) × (Fin N → ℝ) ↦ ω t) :=
    measurable_pi_apply t
  have hProbD : IsProbabilityMeasure 𝒟 :=
    ⟨by rw [Measure.map_apply hEvalMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hEntInt : Integrable (fun oa : (Fin N → DGObservation) × (Fin N → ℝ) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) dgActionBaseMeasure ai ∂π.kernel i (oa.1 i)) 𝒟 := by
    have hconst : (fun oa : (Fin N → DGObservation) × (Fin N → ℝ) ↦
        ∫ ai, llr (π.kernel i (oa.1 i)) dgActionBaseMeasure ai ∂π.kernel i (oa.1 i)) =
        fun _ ↦ Real.log (1 / 2 : ℝ) := by
      ext oa; exact integral_llr_dgUniformPolicy N i (oa.1 i)
    rw [hconst]; exact integrable_const _
  have hb := abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_truncatedQ_le_tight_of_bounded κ i π
    (canonicalDGVoltageMDP_hasExponentialDecay G γ hγ₀ hγ₁ π) μRem
    (M.measurable_uncurry_stateIndividualQ π)
    (M.abs_stateIndividualQ_le π fun _ o a ↦ abs_dgStageReward_le_ten o a)
    (fun o ↦ dgUniformPolicy_absolutelyContinuous N i o)
    (fun o ↦ integrable_llr_dgUniformPolicy N i o) hEntInt
  simpa only [Fintype.card_fin] using hb

/-- Unconditional end-to-end 6-DG voltage-control theorem on `canonicalDGVoltageMDP sixDGPathGraph`
at 1-hop truncation (`κ = 1`) using the trajectory-induced remote marginal
`replayRemoteMarginal sixDGPathGraph 𝒟`: simultaneously establishes both the sharper 6-DG path
bound $\frac{3}{2} \frac{201 / 20}{1 - \gamma} \gamma^2$ (reflecting $|\mathcal{N}_i^1| \le 3 < 6$)
and the uniform $2 \frac{201 / 20}{1 - \gamma} \gamma^2$ actor-rationale bound on the MDP's actual
discounted individual Q-functions `M.stateIndividualQ (dgUniformPolicy 6)`. -/
theorem sixDG_canonicalMDP_jointExpectedKL_bound {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : Measure (Fin 6 → DGObservation)) [IsProbabilityMeasure μ₀] (t : ℕ) (i : Fin 6) :
    let M := canonicalDGVoltageMDP sixDGPathGraph γ hγ₀ hγ₁
    let π := dgUniformPolicy 6
    let 𝒟 : Measure ((Fin 6 → DGObservation) × (Fin 6 → ℝ)) :=
      (M.trajMeasure μ₀ π).map (fun ω ↦ ω t)
    let qTrunc := fun j : Fin 6 ↦
      truncatedQ sixDGPathGraph j 1 (replayRemoteMarginal sixDGPathGraph 𝒟 j 1)
        (M.stateIndividualQ π j)
    |ctdeJointExpectedKL i 𝒟 dgActionBaseMeasure (π.kernel i) (M.stateIndividualQ π) -
        snaJointExpectedKL sixDGPathGraph 1 i 𝒟 dgActionBaseMeasure (π.kernel i) qTrunc| ≤
      (3 / 2 : ℝ) * (((201 / 20 : ℝ) / (1 - γ)) * γ ^ (1 + 1)) ∧
    |ctdeJointExpectedKL i 𝒟 dgActionBaseMeasure (π.kernel i) (M.stateIndividualQ π) -
        snaJointExpectedKL sixDGPathGraph 1 i 𝒟 dgActionBaseMeasure (π.kernel i) qTrunc| ≤
      2 * ((201 / 20 : ℝ) / (1 - γ)) * γ ^ (1 + 1) := by
  intro M π 𝒟 qTrunc
  have hEvalMeas : Measurable (fun ω : ℕ → (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦ ω t) :=
    measurable_pi_apply t
  have hProbD : IsProbabilityMeasure 𝒟 :=
    ⟨by rw [Measure.map_apply hEvalMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have htight := canonicalDGVoltageMDP_jointExpectedKL_bound_tight sixDGPathGraph 1 hγ₀ hγ₁ μ₀
    (replayRemoteMarginal sixDGPathGraph 𝒟) t i
  have hcard : ((hopNeighborhood sixDGPathGraph i 1).card : ℝ) ≤ 3 := by
    have hc : (hopNeighborhood sixDGPathGraph i 1).card ≤ 3 := by
      rw [sixDGPathGraph_card_hopOne_cases]; split_ifs <;> norm_num
    exact_mod_cast hc
  have hErrNonneg : 0 ≤ ((201 / 20 : ℝ) / (1 - γ)) * γ ^ (1 + 1) :=
    mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hγ₁.le)) (pow_nonneg hγ₀ _)
  have hSharp := htight.trans (mul_le_mul_of_nonneg_right
    (by linarith : 1 + ((hopNeighborhood sixDGPathGraph i 1).card : ℝ) / 6 ≤ 3 / 2) hErrNonneg)
  exact ⟨hSharp, hSharp.trans (by nlinarith)⟩

/-- Explicit closed-form individual Q-function witness on the 6-DG system:
$Q_j(o, a) = r_j(o_j, a_j) + \frac{1}{10} \sum_{k} \gamma^{\mathrm{dist}(j, k) + 1}
\tanh(a_k)$. -/
noncomputable def sixDGCriticQ (γ : ℝ) (j : Fin 6) (o : Fin 6 → DGObservation)
    (a : Fin 6 → ℝ) : ℝ :=
  dgStageReward (o j) (a j) +
    (1 / 10 : ℝ) * ∑ k : Fin 6, γ ^ ((sixDGPathGraph.dist j k) + 1) * Real.tanh (a k)

/-- Explicit 1-hop truncated critic $\hat{Q}_j$ for `sixDGCriticQ` keeping only agents in
$\mathcal{N}_j^1$. -/
noncomputable def sixDGTruncCriticQ (γ : ℝ) (j : Fin 6)
    (oLoc : ∀ _m : hopNeighborhood sixDGPathGraph j 1, DGObservation)
    (aLoc : ∀ _m : hopNeighborhood sixDGPathGraph j 1, ℝ) : ℝ :=
  dgStageReward (oLoc ⟨j, self_mem_hopNeighborhood sixDGPathGraph j 1⟩)
    (aLoc ⟨j, self_mem_hopNeighborhood sixDGPathGraph j 1⟩) +
    (1 / 10 : ℝ) * ∑ k : hopNeighborhood sixDGPathGraph j 1,
      γ ^ ((sixDGPathGraph.dist j k.1) + 1) * Real.tanh (aLoc k)

private lemma sixDGPathGraph_dist (i j : Fin 6) :
    sixDGPathGraph.dist i j = Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  SimpleGraph.dist_pathGraph i j

private lemma continuous_real_tanh : Continuous Real.tanh := by
  have h_eq : Real.tanh = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) /
      (Real.exp x + Real.exp (-x)) := funext Real.tanh_eq
  rw [h_eq]
  exact Continuous.div (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg))
    (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) (fun x ↦ by positivity)

theorem measurable_sixDGCriticQ (γ : ℝ) (j : Fin 6) :
    Measurable (Function.uncurry (sixDGCriticQ γ j)) := by
  have hrew : Measurable (fun p : (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦
      dgStageReward (p.1 j) (p.2 j)) := by
    have hmap : Measurable (fun p : (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦ (p.1 j, p.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    simpa [Function.comp_def, Function.uncurry] using measurable_dgStageReward.comp hmap
  have hsum : Measurable (fun p : (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦
      (1 / 10 : ℝ) * ∑ k : Fin 6, γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (p.2 k)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul
        (continuous_real_tanh.measurable.comp ((measurable_pi_apply k).comp measurable_snd)))
  exact hrew.add hsum

theorem measurable_sixDGTruncCriticQ (γ : ℝ) (j : Fin 6) :
    Measurable (Function.uncurry (sixDGTruncCriticQ γ j)) := by
  let jj : hopNeighborhood sixDGPathGraph j 1 := ⟨j, self_mem_hopNeighborhood sixDGPathGraph j 1⟩
  have hrew : Measurable (fun p : (∀ _ : hopNeighborhood sixDGPathGraph j 1, DGObservation) ×
      (∀ _ : hopNeighborhood sixDGPathGraph j 1, ℝ) ↦ dgStageReward (p.1 jj) (p.2 jj)) := by
    have hmap : Measurable (fun p : (∀ _ : hopNeighborhood sixDGPathGraph j 1, DGObservation) ×
        (∀ _ : hopNeighborhood sixDGPathGraph j 1, ℝ) ↦ (p.1 jj, p.2 jj)) :=
      ((measurable_pi_apply jj).comp measurable_fst).prodMk
        ((measurable_pi_apply jj).comp measurable_snd)
    simpa [Function.comp_def, Function.uncurry] using measurable_dgStageReward.comp hmap
  have hsum : Measurable (fun p : (∀ _ : hopNeighborhood sixDGPathGraph j 1, DGObservation) ×
      (∀ _ : hopNeighborhood sixDGPathGraph j 1, ℝ) ↦
      (1 / 10 : ℝ) * ∑ k : hopNeighborhood sixDGPathGraph j 1,
        γ ^ (sixDGPathGraph.dist j k.1 + 1) * Real.tanh (p.2 k)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul
        (continuous_real_tanh.measurable.comp ((measurable_pi_apply k).comp measurable_snd)))
  exact hrew.add hsum

theorem abs_sixDGCriticQ_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j : Fin 6)
    (o : Fin 6 → DGObservation) (a : Fin 6 → ℝ) : |sixDGCriticQ γ j o a| ≤ 11 := by
  unfold sixDGCriticQ
  have hRew : |dgStageReward (o j) (a j)| ≤ 10 := abs_dgStageReward_le_ten _ _
  have hSum : |∑ k : Fin 6, γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a k)| ≤ 6 := by
    calc |∑ k : Fin 6, γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a k)|
        ≤ ∑ k : Fin 6, |γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ _)]
          exact (mul_le_mul (pow_le_one₀ hγ₀ hγ₁.le) (Real.abs_tanh_lt_one _).le
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = 6 := by simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith

private lemma two_le_sixDGPathGraph_dist_of_mem {j k : Fin 6}
    (hk : k ∈ hopComplement sixDGPathGraph j 1) : 2 ≤ sixDGPathGraph.dist j k := by
  have hed : (1 : ℕ∞) < sixDGPathGraph.edist j k := mem_hopComplement.mp hk
  rw [sixDGPathGraph_dist]; rw [sixDGPathGraph_edist] at hed; exact_mod_cast hed

/-- Exponential decay `(6 / 5, γ)` of `sixDGCriticQ γ` on `sixDGPathGraph` for $\kappa = 1$
and $\gamma \in [0, 1)$. -/
theorem sixDGCriticQ_exponentialDecay {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j : Fin 6)
    (oLoc : ∀ _ : hopNeighborhood sixDGPathGraph j 1, DGObservation)
    (oRem oRem' : ∀ _ : hopComplement sixDGPathGraph j 1, DGObservation)
    (aLoc : ∀ _ : hopNeighborhood sixDGPathGraph j 1, ℝ)
    (aRem aRem' : ∀ _ : hopComplement sixDGPathGraph j 1, ℝ) :
    |sixDGCriticQ γ j (mergeHop sixDGPathGraph j 1 oLoc oRem)
          (mergeHop sixDGPathGraph j 1 aLoc aRem) -
        sixDGCriticQ γ j (mergeHop sixDGPathGraph j 1 oLoc oRem')
          (mergeHop sixDGPathGraph j 1 aLoc aRem')| ≤ (6 / 5 : ℝ) * γ ^ (1 + 1) := by
  let o₁ : Fin 6 → DGObservation := mergeHop sixDGPathGraph j 1 oLoc oRem
  let o₂ : Fin 6 → DGObservation := mergeHop sixDGPathGraph j 1 oLoc oRem'
  let a₁ : Fin 6 → ℝ := mergeHop sixDGPathGraph j 1 aLoc aRem
  let a₂ : Fin 6 → ℝ := mergeHop sixDGPathGraph j 1 aLoc aRem'
  have hj_mem : j ∈ hopNeighborhood sixDGPathGraph j 1 :=
    self_mem_hopNeighborhood sixDGPathGraph j 1
  have ho_eq : o₁ j = o₂ j := by simp only [o₁, o₂, mergeHop_apply_of_mem _ _ _ _ _ hj_mem]
  have ha_eq : a₁ j = a₂ j := by simp only [a₁, a₂, mergeHop_apply_of_mem _ _ _ _ _ hj_mem]
  have hDiff : sixDGCriticQ γ j o₁ a₁ - sixDGCriticQ γ j o₂ a₂ =
      (1 / 10 : ℝ) * ∑ k ∈ hopComplement sixDGPathGraph j 1,
        γ ^ (sixDGPathGraph.dist j k + 1) * (Real.tanh (a₁ k) - Real.tanh (a₂ k)) := by
    unfold sixDGCriticQ
    rw [ho_eq, ha_eq, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [← hopNeighborhood_union_hopComplement sixDGPathGraph j 1,
      Finset.sum_union (disjoint_hopNeighborhood_hopComplement sixDGPathGraph j 1)]
    have hLocZero : ∑ k ∈ hopNeighborhood sixDGPathGraph j 1,
        (γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a₁ k) -
          γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a₂ k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [a₁, a₂, mergeHop_apply_of_mem _ _ _ _ _ hk]
    rw [hLocZero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hDiff, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 10 : ℝ) * |∑ k ∈ hopComplement sixDGPathGraph j 1,
          γ ^ (sixDGPathGraph.dist j k + 1) * (Real.tanh (a₁ k) - Real.tanh (a₂ k))|
      ≤ (1 / 10 : ℝ) * ∑ k ∈ hopComplement sixDGPathGraph j 1,
          |γ ^ (sixDGPathGraph.dist j k + 1) * (Real.tanh (a₁ k) - Real.tanh (a₂ k))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 10 : ℝ) * ∑ _k ∈ hopComplement sixDGPathGraph j 1, (2 * γ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by norm_num)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ _), mul_comm]
        have htanh : |Real.tanh (a₁ k) - Real.tanh (a₂ k)| ≤ 2 := by
          linarith [abs_sub (Real.tanh (a₁ k)) (Real.tanh (a₂ k)),
            (Real.abs_tanh_lt_one (a₁ k)).le, (Real.abs_tanh_lt_one (a₂ k)).le]
        have hdist_ge := two_le_sixDGPathGraph_dist_of_mem hk
        have hpow_le : γ ^ (sixDGPathGraph.dist j k + 1) ≤ γ ^ 2 :=
          pow_le_pow_of_le_one hγ₀ hγ₁.le (by omega)
        exact mul_le_mul htanh hpow_le (pow_nonneg hγ₀ _) (by norm_num)
    _ = (1 / 10 : ℝ) * (((hopComplement sixDGPathGraph j 1).card : ℝ) * (2 * γ ^ 2)) := by simp
    _ ≤ (1 / 10 : ℝ) * (6 * (2 * γ ^ 2)) := by
        have hcard : ((hopComplement sixDGPathGraph j 1).card : ℝ) ≤ 6 := by
          exact_mod_cast (by
            simpa [Fintype.card_fin] using Finset.card_le_univ (hopComplement sixDGPathGraph j 1))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
          (by norm_num)
    _ = (6 / 5 : ℝ) * γ ^ (1 + 1) := by ring

/-- Exact 1-hop truncation error bound `(6 / 5) * γ ^ 2` for `sixDGTruncCriticQ` relative to
`sixDGCriticQ` on `sixDGPathGraph`. -/
theorem abs_sixDGCriticQ_sub_sixDGTruncCriticQ_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (j : Fin 6) (o : Fin 6 → DGObservation) (a : Fin 6 → ℝ) :
    |sixDGCriticQ γ j o a - sixDGTruncCriticQ γ j (restrictHop sixDGPathGraph j 1 o)
        (restrictHop sixDGPathGraph j 1 a)| ≤ (6 / 5 : ℝ) * γ ^ (1 + 1) := by
  have hDiff : sixDGCriticQ γ j o a -
      sixDGTruncCriticQ γ j (restrictHop sixDGPathGraph j 1 o)
        (restrictHop sixDGPathGraph j 1 a) =
      (1 / 10 : ℝ) * ∑ k ∈ hopComplement sixDGPathGraph j 1,
        γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a k) := by
    unfold sixDGCriticQ sixDGTruncCriticQ
    simp only [restrictHop_apply, add_sub_add_left_eq_sub, ← mul_sub]
    congr 1
    rw [← hopNeighborhood_union_hopComplement sixDGPathGraph j 1,
      Finset.sum_union (disjoint_hopNeighborhood_hopComplement sixDGPathGraph j 1),
      ← Finset.sum_coe_sort (hopNeighborhood sixDGPathGraph j 1)]
    ring
  rw [hDiff, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 10 : ℝ) * |∑ k ∈ hopComplement sixDGPathGraph j 1,
          γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a k)|
      ≤ (1 / 10 : ℝ) * ∑ k ∈ hopComplement sixDGPathGraph j 1,
          |γ ^ (sixDGPathGraph.dist j k + 1) * Real.tanh (a k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 10 : ℝ) * ∑ _k ∈ hopComplement sixDGPathGraph j 1, γ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by norm_num)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ _), mul_comm]
        have htanh : |Real.tanh (a k)| ≤ 1 := (Real.abs_tanh_lt_one (a k)).le
        have hdist_ge := two_le_sixDGPathGraph_dist_of_mem hk
        have hpow_le : γ ^ (sixDGPathGraph.dist j k + 1) ≤ γ ^ 2 :=
          pow_le_pow_of_le_one hγ₀ hγ₁.le (by omega)
        exact (mul_le_mul htanh hpow_le (pow_nonneg hγ₀ _) zero_le_one).trans_eq (one_mul _)
    _ = (1 / 10 : ℝ) * (((hopComplement sixDGPathGraph j 1).card : ℝ) * γ ^ 2) := by simp
    _ ≤ (1 / 10 : ℝ) * (6 * γ ^ 2) := by
        have hcard : ((hopComplement sixDGPathGraph j 1).card : ℝ) ≤ 6 := by
          exact_mod_cast (by
            simpa [Fintype.card_fin] using Finset.card_le_univ (hopComplement sixDGPathGraph j 1))
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (pow_nonneg hγ₀ 2)) (by norm_num)
    _ ≤ (6 / 5 : ℝ) * γ ^ (1 + 1) := by have : (0 : ℝ) ≤ γ ^ 2 := pow_nonneg hγ₀ 2; linarith

/-- Explicit closed-form 6-DG KL bound for `sixDGCriticQ` and `sixDGTruncCriticQ` along trajectories
of `canonicalDGVoltageMDP sixDGPathGraph`. -/
theorem sixDG_jointExpectedKL_bound {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : Measure (Fin 6 → DGObservation)) [IsProbabilityMeasure μ₀] (t : ℕ) (i : Fin 6) :
    let M := canonicalDGVoltageMDP sixDGPathGraph γ hγ₀ hγ₁
    let π := dgUniformPolicy 6
    let 𝒟 : Measure ((Fin 6 → DGObservation) × (Fin 6 → ℝ)) :=
      ((M.trajMeasure μ₀ π).map (fun ω ↦ ω t)).map (Prod.map M.jointObs id)
    |ctdeJointExpectedKL i 𝒟 dgActionBaseMeasure (π.kernel i) (sixDGCriticQ γ) -
        snaJointExpectedKL sixDGPathGraph 1 i 𝒟 dgActionBaseMeasure (π.kernel i)
          (sixDGTruncCriticQ γ)| ≤ 2 * (6 / 5 : ℝ) * γ ^ (1 + 1) := by
  intro M π 𝒟
  have hMapMeas : Measurable (Prod.map M.jointObs (id : (Fin 6 → ℝ) → (Fin 6 → ℝ))) :=
    M.measurable_jointObs.prodMap measurable_id
  have hEvalMeas : Measurable (fun ω : ℕ → (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦ ω t) :=
    measurable_pi_apply t
  have hProbT : IsProbabilityMeasure ((M.trajMeasure μ₀ π).map (fun ω ↦ ω t)) :=
    ⟨by rw [Measure.map_apply hEvalMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hProbD : IsProbabilityMeasure 𝒟 :=
    ⟨by rw [Measure.map_apply hMapMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hEntInt : Integrable (fun oa : (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦
      ∫ ai, llr (π.kernel i (oa.1 i)) dgActionBaseMeasure ai ∂π.kernel i (oa.1 i)) 𝒟 := by
    have hconst : (fun oa : (Fin 6 → DGObservation) × (Fin 6 → ℝ) ↦
        ∫ ai, llr (π.kernel i (oa.1 i)) dgActionBaseMeasure ai ∂π.kernel i (oa.1 i)) =
        fun _ ↦ Real.log (1 / 2 : ℝ) := by
      ext oa; exact integral_llr_dgUniformPolicy 6 i (oa.1 i)
    rw [hconst]; exact integrable_const _
  exact abs_ctdeJointExpectedKL_sub_snaJointExpectedKL_le_of_bounded sixDGPathGraph 1 i π
    (measurable_sixDGCriticQ γ) (measurable_sixDGTruncCriticQ γ)
    (abs_sixDGCriticQ_le hγ₀ hγ₁) (fun o ↦ dgUniformPolicy_absolutelyContinuous 6 i o)
    (fun o ↦ integrable_llr_dgUniformPolicy 6 i o) hEntInt
    (sixDGCriticQ_exponentialDecay hγ₀ hγ₁)
    (abs_sixDGCriticQ_sub_sixDGTruncCriticQ_le hγ₀ hγ₁)

/-- Deterministic localized policy outputting nominal reference $V_{mi} = 1$ at every DG. -/
noncomputable def dgNominalRefPolicy :
    LocalizedPolicy (Fin 6) (fun _ ↦ DGObservation) (fun _ ↦ ℝ) :=
  ⟨fun _ ↦ Kernel.const DGObservation (Measure.dirac (1 : ℝ)), fun _ ↦ inferInstance⟩

@[simp, grind =] theorem dgNominalRefPolicy_kernel_apply (i : Fin 6) (o : DGObservation) :
    dgNominalRefPolicy.kernel i o = Measure.dirac (1 : ℝ) := by simp [dgNominalRefPolicy]

private lemma measure_pi_dirac {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, MeasurableSpace (X j)] (x : ∀ j, X j) :
    Measure.pi (fun j ↦ Measure.dirac (x j)) = Measure.dirac x := by
  refine Measure.pi_eq fun E hE ↦ ?_; classical
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hE), Set.mem_univ_pi, Set.indicator]
  split_ifs with hx
  · exact (Finset.prod_eq_one fun j _ ↦ by simp [Measure.dirac_apply' _ (hE j), hx j]).symm
  · obtain ⟨j, hj⟩ := not_forall.mp hx
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [Measure.dirac_apply' _ (hE j), hj])).symm

/-- On `canonicalDGVoltageMDP sixDGPathGraph` at $\gamma = 1 / 2$, every stage reward satisfies
$r_i \le 1 / 20$ and $r_i \le 1$, yet under `dgNominalRefPolicy` neither
$(\frac{1 / 20}{1 - 1 / 2}, \frac{1}{2})$- nor $(\frac{1}{1 - 1 / 2}, \frac{1}{2})$-exponential
decay holds because `dgStageReward` takes penalty values down to $-10$. -/
theorem not_hasExponentialDecay_sixDG_canonicalMDP_of_upper_bound_only :
    let M := canonicalDGVoltageMDP sixDGPathGraph (1 / 2 : ℝ) (by norm_num) (by norm_num)
    let π := dgNominalRefPolicy
    (∀ i o a, M.stageReward i o a ≤ (1 / 20 : ℝ)) ∧ (∀ i o a, M.stageReward i o a ≤ (1 : ℝ)) ∧
      ¬ HasExponentialDecay sixDGPathGraph ((1 / 20 : ℝ) / (1 - (1 / 2 : ℝ))) (1 / 2 : ℝ)
        (M.stateIndividualQ π) ∧
      ¬ HasExponentialDecay sixDGPathGraph ((1 : ℝ) / (1 - (1 / 2 : ℝ))) (1 / 2 : ℝ)
        (M.stateIndividualQ π) := by
  intro M π
  have hRew20 : ∀ i o a, M.stageReward i o a ≤ (1 / 20 : ℝ) := fun _ o a ↦ by
    change dgStageReward o a ≤ _; rw [dgStageReward_def]; exact dgVoltageReward_le_one_twentieth _
  suffices hNot1 : ¬ HasExponentialDecay sixDGPathGraph ((1 : ℝ) / (1 - (1 / 2 : ℝ))) (1 / 2 : ℝ)
      (M.stateIndividualQ π) from ⟨hRew20, fun i o a ↦ (hRew20 i o a).trans (by norm_num),
    fun h20 ↦ hNot1 (h20.mono (by norm_num) (by norm_num) le_rfl (by norm_num)), hNot1⟩
  intro hDecay
  let a₀ : Fin 6 → ℝ := fun _ ↦ 1
  let stepObs (s : Fin 6 → DGObservation) (i : Fin 6) : DGObservation :=
    { s i with vod := (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * ((∑ j : hopNeighborhood sixDGPathGraph i 1,
        (s j.1).vod) / ((hopNeighborhood sixDGPathGraph i 1).card : ℝ)), voq := 1 / 2 * (s i).voq }
  have hStep : ∀ s, M.stepKernel π (s, a₀) = Measure.dirac (stepObs s, a₀) := fun s ↦ by
    have hNext : M.globalNextStateMeasure s a₀ = Measure.dirac (stepObs s) := by
      rw [M.globalNextStateMeasure_def, ← measure_pi_dirac (stepObs s)]; congr 1; ext1 i
      have hr : restrictHop M.graph i 1 s = fun j ↦ s j.1 :=
        funext (restrictHop_apply M.graph i 1 s)
      dsimp only [M, a₀] at hr ⊢; change Measure.dirac _ = _; simp only [hr, stepObs]
    have hAct : M.stateActionKernel π = Kernel.const _ (Measure.dirac a₀) := by
      ext1 x; rw [M.stateActionKernel_apply, Kernel.const_apply, ← measure_pi_dirac a₀]; rfl
    rw [M.stepKernel_apply, hNext, hAct, Measure.compProd_const, Measure.dirac_prod_dirac]
  have hEval : ∀ s t, (M.trajMeasureFrom π (s, a₀)).map (fun ω ↦ ω t) =
      Measure.dirac (stepObs^[t] s, a₀) := fun s t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [M.trajMeasureFrom_map_eval_succ, ih,
        Measure.dirac_bind (Kernel.measurable _) _, hStep, Function.iterate_succ_apply']
  have hStageExp : ∀ s t, ∫ ω, M.trajIndividualReward 0 t ω ∂M.trajMeasureFrom π (s, a₀) =
      dgVoltageReward (busVoltageMagnitude (stepObs^[t] s 0)) := fun s t ↦ by
    let f (p : (Fin 6 → DGObservation) × (Fin 6 → ℝ)) :=
      dgVoltageReward (busVoltageMagnitude (p.1 0))
    have hf : Measurable f := measurable_dgVoltageReward.comp
      (measurable_busVoltageMagnitude.comp ((measurable_pi_apply 0).comp measurable_fst))
    rw [show M.trajIndividualReward 0 t = fun ω ↦ f (ω t) by
        ext ω; rw [M.trajIndividualReward_apply]; exact dgStageReward_def _ _,
      ← integral_map (measurable_pi_apply t).aemeasurable hf.aestronglyMeasurable, hEval s t,
      integral_dirac' f _ hf.stronglyMeasurable]
  let oNom : DGObservation := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩; let s₁ : Fin 6 → _ := fun _ ↦ oNom
  let oFault : DGObservation := ⟨0, 0, 0, 0, 0, 0, 0, -3, 0⟩; let s₂ := updateCoord s₁ 1 oFault
  have hs₁_fix : stepObs s₁ = s₁ := by
    ext i <;> simp only [stepObs, s₁, oNom, mul_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_one]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (one_le_card_hopNeighborhood sixDGPathGraph i 1)))]; norm_num
  have hNomRew : dgVoltageReward (busVoltageMagnitude (s₁ 0)) = 1 / 20 := by
    simp [busVoltageMagnitude_def, s₁, oNom]
  have hFaultRew : dgVoltageReward (busVoltageMagnitude (stepObs s₂ 0)) = -10 := by
    have hHop01 : hopNeighborhood sixDGPathGraph 0 1 = {0, 1} := by
      ext j; simp only [sixDGPathGraph_mem_hopOne_iff, Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> decide
    have hvod : (stepObs s₂ 0).vod = 0 := by
      dsimp only [stepObs, s₂]
      rw [Finset.sum_coe_sort _ (fun j ↦ (updateCoord s₁ 1 oFault j).vod), hHop01]
      simp [s₁, oNom, oFault]; norm_num
    have hvoq : (stepObs s₂ 0).voq = 0 := by simp [stepObs, s₂, s₁, oNom]
    rw [busVoltageMagnitude_def, hvod, hvoq]
    simpa using dgVoltageReward_of_gt_one_fifth (v := 0) (by norm_num)
  let g (s : Fin 6 → DGObservation) (t : ℕ) : ℝ :=
    (1 / 2 : ℝ) ^ t * dgVoltageReward (busVoltageMagnitude (stepObs^[t] s 0))
  have hg : ∀ s, Summable (g s) := fun s ↦ Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 10)
    fun t ↦ by
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := pow_nonneg (by norm_num) t
      simpa [Real.norm_eq_abs, g, abs_of_nonneg hp, mul_comm] using
        mul_le_mul_of_nonneg_right (abs_dgVoltageReward_le_ten _) hp
  have hLower : (201 / 40 : ℝ) ≤ M.stateIndividualQ π 0 s₁ a₀ - M.stateIndividualQ π 0 s₂ a₀ := by
    rw [M.stateIndividualQ_eq_tsum π (fun _ o a ↦ abs_dgStageReward_le_ten o a),
      M.stateIndividualQ_eq_tsum π (fun _ o a ↦ abs_dgStageReward_le_ten o a)]
    simp_rw [hStageExp]; change (∑' t, g s₁ t) - (∑' t, g s₂ t) ≥ _
    rw [← (hg s₁).tsum_sub (hg s₂)]
    refine (?_ : (201 / 40 : ℝ) = g s₁ 1 - g s₂ 1).trans_le
      (((hg s₁).sub (hg s₂)).le_tsum 1 fun t _ ↦ ?_)
    · simp only [g, Function.iterate_fixed hs₁_fix, Function.iterate_one, hNomRew, hFaultRew]
      norm_num
    · simp only [g, Function.iterate_fixed hs₁_fix, hNomRew, ← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (dgVoltageReward_le_one_twentieth _))
  have h0_mem : (0 : Fin 6) ∈ hopComplement sixDGPathGraph 1 0 := by
    rw [mem_hopComplement, sixDGPathGraph_edist]; decide
  have hUpper := hDecay.abs_sub_le_of_restrictHop_eq (i := 0) (κ := 0) (a := a₀) (a' := a₀)
    (restrictHop_updateCoord_of_mem_hopComplement h0_mem s₁ oFault).symm rfl
  norm_num at hUpper
  linarith [le_abs_self (M.stateIndividualQ π 0 s₁ a₀ - M.stateIndividualQ π 0 s₂ a₀)]

end VoltageControlMDPInstantiation

end Papers.arxiv_2312_04371
