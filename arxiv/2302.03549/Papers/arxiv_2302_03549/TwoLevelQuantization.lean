module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v1), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03549.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Topology.Order.IntermediateValue

/-!
# Achievable Information Bottleneck via Two-Level Random Quantization

This module formalizes the two-level (sign-threshold) random quantization scheme and its binary
classification error analysis for the scalar symmetric Gaussian mixture information bottleneck (IB)
problem under standard Lean axioms, corresponding to Subsection III-A, Subsection V-A, Appendix A,
and Appendix D of `arXiv:2302.03549v1`.

## Main declarations

* `Papers.arxiv_2302_03549.hardThreshold`, `missProb`, `missProb_eq_gaussianQ`,
  `map_hardThreshold_gmmMeasure`: hard threshold $\overline{X} = \mathbf{1}_{X \ge 0}$, miss
  probability $p = Q(\beta)$, conditional error rates, and marginal law $\mathrm{Bern}(1/2)$.
* `Papers.arxiv_2302_03549.ibTwoLevelAchievableSet`, `ibTwoLevelOptimalRate`,
  `ibComplexity_comap_hardThreshold`, `ibTwoLevelOptimalRate_le_ibOptimalRate`: two-level
  preprocessed IB subproblem and its data-processing lower bound on `ibOptimalRate`.
* `Papers.arxiv_2302_03549.xorBernoulliKernel`, `twoLevelKernel`, `twoLevelAchievableRate`,
  `ibComplexity_twoLevelKernel`, `ibRelevance_twoLevelKernel`: binary symmetric XOR channel,
  induced representation kernel, and exact complexity and relevance formulas.
* `Papers.arxiv_2302_03549.existsUnique_twoLevelFlipProb`, `twoLevelFlipProb`, `twoLevelRateAt`,
  `prop_one_bit_of_eq`, `prop_one_bit`, `twoLevelRateAt_le_ibOptimalRate`: unique flip-probability
  inversion on $[0, 1/2]$ and achievable IB rate lower bounds.
* `Papers.arxiv_2302_03549.misclassProb_twoLevelKernel`,
  `twoLevelAchievableRate_eq_log_two_sub_binEntropy_misclass`: exact classification error rate
  $(1 - p)q + p(1 - q)$ and its binary-entropy link to $I_1(q)$.

## Source correspondence

* `\label{subsec:one-bit}`, `\label{eq:IB_HQ_LB}` (`paper_v7.tex:407-422`): `hardThreshold`,
  `missProb`, `missProb_eq_gaussianQ`, `map_hardThreshold_gmmMeasure`, `ibTwoLevelAchievableSet`,
  `ibTwoLevelOptimalRate`, `ibComplexity_comap_hardThreshold`,
  `ibTwoLevelOptimalRate_le_ibOptimalRate`.
* `\label{prop:one-bit}`, `\label{sec:proof_one_bit}`
  (`paper_v7.tex:424-441, 3377-3400`): `xorBernoulliKernel`, `twoLevelKernel`,
  `twoLevelAchievableRate`, `ibComplexity_twoLevelKernel`, `ibRelevance_twoLevelKernel`,
  `existsUnique_twoLevelFlipProb`, `twoLevelFlipProb`, `twoLevelRateAt`, `prop_one_bit_of_eq`,
  `prop_one_bit`, `twoLevelRateAt_le_ibOptimalRate`.
* `\label{rem:one-bit}` (`paper_v7.tex:448-450`): `log_two_sub_binEntropy_eq_zero_iff`,
  `twoLevelFlipProb_zero`, `twoLevelAchievableRate_half`, `twoLevelRateAt_zero`,
  `log_two_sub_binEntropy_eq_log_two_iff`, `twoLevelAchievableRate_zero`,
  `twoLevelAchievableRate_one`, `twoLevelAchievableRate_zero_ne_one_sub_binEntropy`.
* `\label{prop:one-bit_2}`, `\label{sec:proof_one_bit_2}` (`paper_v7.tex:741-758, 3547-3566`):
  `misclassProb_twoLevelKernel`, `twoLevelAchievableRate_eq_log_two_sub_binEntropy_misclass`.

## Formalization Notes

In `\label{rem:one-bit}` (`paper_v7.tex:449`), at $R = \ln 2$ nats (where $q \in \{0, 1\}$ and
$H(q) = 0$), substituting into $I_1(q) = \ln 2 - H(p(1 - q) + q(1 - p))$ yields $\ln 2 - H(p)$ nats
(equal to $1 - H_2(p)$ in bits), whereas the text mixes units and writes $1 - H(p)$ with the
natural-logarithm binary entropy $H$. We prove `twoLevelAchievableRate_zero` ($\ln 2 - H(p)$) and
`twoLevelAchievableRate_zero_ne_one_sub_binEntropy` ($\ln 2 - H(p) \ne 1 - H(p)$ for all $\beta$).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_03549

/-! ### Two-level hard threshold and miss detection probability -/

/-- Hard sign-threshold quantizer $\overline{X} = \mathbf{1}_{X \ge 0}$ mapping nonnegative real
observations to `true` and negative observations to `false`. -/
noncomputable def hardThreshold (x : ℝ) : Bool := decide (0 ≤ x)

lemma hardThreshold_def (x : ℝ) : hardThreshold x = decide (0 ≤ x) := by rfl

@[simp] theorem hardThreshold_eq_true_iff (x : ℝ) : hardThreshold x = true ↔ 0 ≤ x := by
  simp [hardThreshold]

@[simp] theorem hardThreshold_eq_false_iff (x : ℝ) : hardThreshold x = false ↔ x < 0 := by
  simp [hardThreshold]

private lemma setOf_hardThreshold_eq_true : {x : ℝ | hardThreshold x = true} = Set.Ici 0 := by
  ext x; simp

@[fun_prop] theorem measurable_hardThreshold : Measurable hardThreshold := by
  have hfun : hardThreshold = fun x : ℝ ↦ if 0 ≤ x then true else false := by
    ext x; simp [hardThreshold]
  rw [hfun]; exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Miss detection probability $p = \int_0^\infty (2\pi)^{-1/2} \exp(-(x + \beta)^2 / 2)\,dx$
of the hard sign threshold under $X \mid (Y = -1) \sim \mathcal{N}(-\beta, 1)$. -/
noncomputable def missProb (β : ℝ) : ℝ :=
  ∫ x in Set.Ici (0 : ℝ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + β) ^ 2 / 2)

lemma missProb_def (β : ℝ) :
    missProb β =
      ∫ x in Set.Ici (0 : ℝ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + β) ^ 2 / 2) := by rfl

/-- The miss detection integral equals the standard Gaussian tail probability $Q(\beta)$. -/
theorem missProb_eq_gaussianQ (β : ℝ) : missProb β = gaussianQ β := by
  rw [missProb_def, ← setIntegral_congr_set Ioi_ae_eq_Ici]
  have hpdf : (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + β) ^ 2 / 2)) =
      gaussianPDFReal (-β) 1 := by ext x; simp [gaussianPDFReal, sub_neg_eq_add, div_eq_inv_mul]
  rw [hpdf, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf (-β) one_ne_zero 0,
    gaussianQ_eq_cdf_neg]; simp

theorem missProb_pos (β : ℝ) : 0 < missProb β := by
  rw [missProb_eq_gaussianQ]; exact gaussianQ_pos β

theorem missProb_lt_one (β : ℝ) : missProb β < 1 := by
  rw [missProb_eq_gaussianQ]; exact gaussianQ_lt_one β

@[simp] theorem missProb_zero : missProb 0 = 1 / 2 := by rw [missProb_eq_gaussianQ, gaussianQ_zero]

theorem missProb_le_half {β : ℝ} (hβ : 0 ≤ β) : missProb β ≤ 1 / 2 := by
  rw [missProb_eq_gaussianQ, ← gaussianQ_zero]; exact antitone_gaussianQ hβ

private lemma gaussianReal_real_Ici_zero (m : ℝ) :
    (gaussianReal m 1).real (Set.Ici 0) = gaussianQ (-m) := by
  have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ eq_or_lt_of_le' h, fun h ↦ h.elim ge_of_eq le_of_lt⟩
  have hsing : (gaussianReal m 1).real {(0 : ℝ)} = 0 := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero m one_ne_zero,
      withDensity_apply _ (measurableSet_singleton 0)]; simp
  rw [hunion, measureReal_union (by simp) measurableSet_Ioi, hsing, zero_add,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero 0, gaussianQ_eq_cdf_neg]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, neg_neg]

/-- Conditional false-positive rate $\mathbb{P}(\overline{X} = 1 \mid Y = -1) = p$. -/
theorem awgnBpskKernel_false_real_hardThreshold_true (β : ℝ) :
    (awgnBpskKernel β false).real {x : ℝ | hardThreshold x = true} = missProb β := by
  rw [awgnBpskKernel_false, setOf_hardThreshold_eq_true, gaussianReal_real_Ici_zero, neg_neg,
    missProb_eq_gaussianQ]

/-- Conditional true-negative rate $\mathbb{P}(\overline{X} = 0 \mid Y = -1) = 1 - p$. -/
theorem awgnBpskKernel_false_real_hardThreshold_false (β : ℝ) :
    (awgnBpskKernel β false).real {x : ℝ | hardThreshold x = false} = 1 - missProb β := by
  have hcompl : {x : ℝ | hardThreshold x = false} = (Set.Ici (0 : ℝ))ᶜ := by ext x; simp
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ici, ← setOf_hardThreshold_eq_true,
    awgnBpskKernel_false_real_hardThreshold_true]

/-- Conditional true-positive rate $\mathbb{P}(\overline{X} = 1 \mid Y = 1) = 1 - p$. -/
theorem awgnBpskKernel_true_real_hardThreshold_true (β : ℝ) :
    (awgnBpskKernel β true).real {x : ℝ | hardThreshold x = true} = 1 - missProb β := by
  rw [awgnBpskKernel_true, setOf_hardThreshold_eq_true, gaussianReal_real_Ici_zero,
    gaussianQ_neg, missProb_eq_gaussianQ]

/-- Conditional miss rate $\mathbb{P}(\overline{X} = 0 \mid Y = 1) = p$. -/
theorem awgnBpskKernel_true_real_hardThreshold_false (β : ℝ) :
    (awgnBpskKernel β true).real {x : ℝ | hardThreshold x = false} = missProb β := by
  have hcompl : {x : ℝ | hardThreshold x = false} = (Set.Ici (0 : ℝ))ᶜ := by ext x; simp
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ici, ← setOf_hardThreshold_eq_true,
    awgnBpskKernel_true_real_hardThreshold_true]; ring

private lemma measure_bool_eq_add_dirac (ν : Measure Bool) :
    ν = ν {false} • Measure.dirac false + ν {true} • Measure.dirac true := by
  classical
  ext s _
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hs : s = (if false ∈ s then {false} else ∅) ∪ (if true ∈ s then {true} else ∅) := by
    ext b; cases b <;> by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht]
  have hdisj : Disjoint (if false ∈ s then ({false} : Set Bool) else ∅)
      (if true ∈ s then {true} else ∅) := by
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht]
  conv_lhs => rw [hs]
  rw [measure_union hdisj MeasurableSet.of_discrete]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [Set.indicator, hf, ht]

private lemma measureReal_bool_false_eq_one_sub (ν : Measure Bool) [IsProbabilityMeasure ν] :
    ν.real {false} = 1 - ν.real {true} := by
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]

private lemma eq_uniformBoolMeasure_of_real_true (ν : Measure Bool) [IsProbabilityMeasure ν]
    (ht : ν.real {true} = 1 / 2) : ν = uniformBoolMeasure := by
  have hf : ν.real {false} = 1 / 2 := by rw [measureReal_bool_false_eq_one_sub, ht]; norm_num
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [one_div, ← NNReal.coe_two, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  have hνt : ν {true} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {true}), ← measureReal_def, ht, hhalf]
  have hνf : ν {false} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {false}), ← measureReal_def, hf, hhalf]
  rw [measure_bool_eq_add_dirac ν, uniformBoolMeasure_def, hνf, hνt, ENNReal.smul_def,
    ENNReal.smul_def]

/-- Under $X \sim \mathrm{gmmMeasure}\ \beta$, the hard-thresholded observation
$\overline{X} = \mathbf{1}_{X \ge 0}$ follows $\mathrm{Bern}(1/2)$. -/
@[simp] theorem map_hardThreshold_gmmMeasure (β : ℝ) :
    (gmmMeasure β).map hardThreshold = uniformBoolMeasure := by
  have : IsProbabilityMeasure ((gmmMeasure β).map hardThreshold) :=
    ⟨by rw [Measure.map_apply measurable_hardThreshold MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  apply eq_uniformBoolMeasure_of_real_true
  rw [map_measureReal_apply measurable_hardThreshold MeasurableSet.of_discrete]
  have hpre : hardThreshold ⁻¹' ({true} : Set Bool) = {x : ℝ | hardThreshold x = true} := rfl
  rw [hpre, measureReal_def, gmmMeasure_eq_smul_add, add_apply, smul_apply, smul_apply]
  have hfin1 : (2⁻¹ : ℝ≥0) • gaussianReal (-β) 1 {x : ℝ | hardThreshold x = true} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hfin2 : (2⁻¹ : ℝ≥0) • gaussianReal β 1 {x : ℝ | hardThreshold x = true} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_smul, ENNReal.toReal_smul]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_two, ← measureReal_def]
  rw [← awgnBpskKernel_false, ← awgnBpskKernel_true,
    awgnBpskKernel_false_real_hardThreshold_true, awgnBpskKernel_true_real_hardThreshold_true]; ring

/-! ### Two-level preprocessed IB subproblem and data processing -/

/-- Achievable relevance values $I(Y; T)$ obtained by Markov channels factoring through
$X \mapsto \overline{X} = \mathbf{1}_{X \ge 0}$ under constraint $I(\overline{X}; T) \le R$. -/
def ibTwoLevelAchievableSet (β R : ℝ) : Set ℝ :=
  { v : ℝ | ∃ η : Kernel Bool ℝ,
      IsMarkovKernel η ∧ mutualInfo (uniformBoolMeasure ⊗ₘ η) ≤ ENNReal.ofReal R ∧
        v = ibRelevance β (η.comap hardThreshold measurable_hardThreshold) }

lemma mem_ibTwoLevelAchievableSet_iff (β R v : ℝ) :
    v ∈ ibTwoLevelAchievableSet β R ↔
      ∃ η : Kernel Bool ℝ,
        IsMarkovKernel η ∧ mutualInfo (uniformBoolMeasure ⊗ₘ η) ≤ ENNReal.ofReal R ∧
          v = ibRelevance β (η.comap hardThreshold measurable_hardThreshold) := by rfl

/-- Optimal relevance value of the two-level quantized IB subproblem
$\sup_{P_{T \mid \overline{X}} : I(\overline{X}; T) \le R} I(Y; T)$. -/
noncomputable def ibTwoLevelOptimalRate (β R : ℝ) : ℝ := sSup (ibTwoLevelAchievableSet β R)

lemma ibTwoLevelOptimalRate_def (β R : ℝ) :
    ibTwoLevelOptimalRate β R = sSup (ibTwoLevelAchievableSet β R) := by rfl

/-- Compression complexity of any Markov channel factoring through `hardThreshold` equals the
mutual information $I(\overline{X}; T)$ out of `uniformBoolMeasure`. -/
theorem ibComplexity_comap_hardThreshold {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountableOrCountablyGenerated ℝ α]
    [MeasurableSpace.CountableOrCountablyGenerated Bool α]
    (β : ℝ) (η : Kernel Bool α) [IsMarkovKernel η] :
    ibComplexity β (η.comap hardThreshold measurable_hardThreshold) =
      mutualInfo (uniformBoolMeasure ⊗ₘ η) := by
  rw [ibComplexity_comap_eq β measurable_hardThreshold η, map_hardThreshold_gmmMeasure]

theorem zero_mem_ibTwoLevelAchievableSet (β R : ℝ) : (0 : ℝ) ∈ ibTwoLevelAchievableSet β R := by
  refine ⟨Kernel.const Bool (Measure.dirac (0 : ℝ)), inferInstance, ?_, ?_⟩
  · rw [← channelMutualInfo_def, channelMutualInfo_const]; simp
  · have hconst : (Kernel.const Bool (Measure.dirac (0 : ℝ))).comap
        hardThreshold measurable_hardThreshold = Kernel.const ℝ (Measure.dirac (0 : ℝ)) := by
      ext x s _; rfl
    rw [hconst, ibRelevance_const]

theorem ibTwoLevelAchievableSet_nonempty (β R : ℝ) :
    (ibTwoLevelAchievableSet β R).Nonempty := ⟨0, zero_mem_ibTwoLevelAchievableSet β R⟩

theorem ibTwoLevelAchievableSet_subset_ibAchievableSet (β R : ℝ) :
    ibTwoLevelAchievableSet β R ⊆ ibAchievableSet β R := by
  rintro v ⟨η, hη, hR, rfl⟩
  have := hη; rw [mem_ibAchievableSet_iff]
  exact ⟨η.comap hardThreshold measurable_hardThreshold, inferInstance,
    by rwa [ibComplexity_comap_hardThreshold], rfl⟩

theorem bddAbove_ibTwoLevelAchievableSet (β R : ℝ) : BddAbove (ibTwoLevelAchievableSet β R) :=
  (bddAbove_ibAchievableSet β R).mono (ibTwoLevelAchievableSet_subset_ibAchievableSet β R)

/-- Restricting $T$ to depend on $X$ only through $\overline{X} = \mathbf{1}_{X \ge 0}$ yields an
achievable lower bound on the full IB optimal rate $I^\star(Y; T)$. -/
theorem ibTwoLevelOptimalRate_le_ibOptimalRate (β R : ℝ) :
    ibTwoLevelOptimalRate β R ≤ ibOptimalRate β R := by
  rw [ibTwoLevelOptimalRate_def, ibOptimalRate_def]
  exact csSup_le_csSup (bddAbove_ibAchievableSet β R) (ibTwoLevelAchievableSet_nonempty β R)
    (ibTwoLevelAchievableSet_subset_ibAchievableSet β R)

/-! ### Random XOR Bernoulli channel and exact mutual informations -/

/-- Binary symmetric channel $T = \overline{X} \oplus \overline{N}$ on `Bool` with flip probability
clamped to $[0, 1]$, unconditionally a Markov kernel for all $q \in \mathbb{R}$. -/
noncomputable def xorBernoulliKernel (q : ℝ) : Kernel Bool Bool where
  toFun b :=
    let c := max 0 (min 1 q)
    ENNReal.ofReal (1 - c) • Measure.dirac b + ENNReal.ofReal c • Measure.dirac (!b)
  measurable' := measurable_of_countable _

lemma xorBernoulliKernel_def (q : ℝ) (b : Bool) :
    xorBernoulliKernel q b =
      ENNReal.ofReal (1 - max 0 (min 1 q)) • Measure.dirac b +
        ENNReal.ofReal (max 0 (min 1 q)) • Measure.dirac (!b) := by rfl

@[simp] theorem xorBernoulliKernel_apply (q : ℝ) (b : Bool) :
    xorBernoulliKernel q b =
      ENNReal.ofReal (1 - max 0 (min 1 q)) • Measure.dirac b +
        ENNReal.ofReal (max 0 (min 1 q)) • Measure.dirac (!b) := by rfl

/-- Representation of `xorBernoulliKernel q b` as the XOR pushforward $b \oplus \overline{N}$ of a
clamped Bernoulli noise variable $\overline{N} \sim \mathrm{Bern}(\max(0, \min(1, q)))$. -/
theorem xorBernoulliKernel_apply_eq_map_bne (q : ℝ) (b : Bool) :
    xorBernoulliKernel q b =
      (ENNReal.ofReal (1 - max 0 (min 1 q)) • Measure.dirac false +
        ENNReal.ofReal (max 0 (min 1 q)) • Measure.dirac true).map (fun n ↦ bne b n) := by
  classical
  ext s _
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    xorBernoulliKernel_apply]
  cases b <;> by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator, hf, ht]

instance instIsMarkovKernelXorBernoulliKernel (q : ℝ) :
    IsMarkovKernel (xorBernoulliKernel q) := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  have hc0 : 0 ≤ max 0 (min 1 q) := le_max_left 0 (min 1 q)
  have hc1 : max 0 (min 1 q) ≤ 1 := max_le zero_le_one (min_le_left 1 q)
  rw [xorBernoulliKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hc1) hc0, sub_add_cancel, ENNReal.ofReal_one]

/-- Crossover probability $\mathbb{P}(T = \neg b \mid \overline{X} = b) = q$ for $q \in [0, 1]$. -/
theorem xorBernoulliKernel_real_not {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (b : Bool) :
    (xorBernoulliKernel q b).real {!b} = q := by
  have hc : max 0 (min 1 q) = q := by rw [min_eq_right hq₁, max_eq_right hq₀]
  have hne : b ≠ !b := by cases b <;> decide
  rw [measureReal_def, xorBernoulliKernel_apply, hc, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp [Set.indicator, hne, ENNReal.toReal_ofReal hq₀]

/-- Retention probability $\mathbb{P}(T = b \mid \overline{X} = b) = 1 - q$ for $q \in [0, 1]$. -/
theorem xorBernoulliKernel_real_self {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (b : Bool) :
    (xorBernoulliKernel q b).real {b} = 1 - q := by
  have hc : max 0 (min 1 q) = q := by rw [min_eq_right hq₁, max_eq_right hq₀]
  have hne : (!b) ≠ b := by cases b <;> decide
  rw [measureReal_def, xorBernoulliKernel_apply, hc, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp [Set.indicator, hne, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₁)]

/-- Two-level randomized representation kernel $X \mapsto \mathbf{1}_{X \ge 0} \oplus \overline{N}$
obtained by composing `hardThreshold` with `xorBernoulliKernel q`. -/
noncomputable def twoLevelKernel (q : ℝ) : Kernel ℝ Bool :=
  (xorBernoulliKernel q).comap hardThreshold measurable_hardThreshold

lemma twoLevelKernel_def (q : ℝ) :
    twoLevelKernel q = (xorBernoulliKernel q).comap hardThreshold measurable_hardThreshold := by rfl

instance instIsMarkovKernelTwoLevelKernel (q : ℝ) : IsMarkovKernel (twoLevelKernel q) := by
  rw [twoLevelKernel_def]; infer_instance

/-- Analytic achievable relevance rate $I_1(q) = \ln 2 - H(p(1 - q) + q(1 - p))$ (in nats) of the
two-level random quantization scheme with miss probability $p = \mathrm{missProb}\ \beta$. -/
noncomputable def twoLevelAchievableRate (β q : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy (missProb β * (1 - q) + q * (1 - missProb β))

lemma twoLevelAchievableRate_def (β q : ℝ) :
    twoLevelAchievableRate β q =
      Real.log 2 - Real.binEntropy (missProb β * (1 - q) + q * (1 - missProb β)) := by rfl

/-- Symmetry $I_1(1 - q) = I_1(q)$ under bit-flip complementation. -/
theorem twoLevelAchievableRate_one_sub (β q : ℝ) :
    twoLevelAchievableRate β (1 - q) = twoLevelAchievableRate β q := by
  rw [twoLevelAchievableRate_def, twoLevelAchievableRate_def]
  have harg : missProb β * (1 - (1 - q)) + (1 - q) * (1 - missProb β) =
      1 - (missProb β * (1 - q) + q * (1 - missProb β)) := by ring
  rw [harg, Real.binEntropy_one_sub]

private lemma compProd_uniformBoolMeasure_real_singleton (η : Kernel Bool Bool) [IsMarkovKernel η]
    (b₁ b₂ : Bool) : (uniformBoolMeasure ⊗ₘ η).real {(b₁, b₂)} = (1 / 2) * (η b₁).real {b₂} := by
  rw [measureReal_def, Measure.compProd_apply MeasurableSet.of_discrete, uniformBoolMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have hfin1 : (2⁻¹ : ℝ≥0) • η false (Prod.mk false ⁻¹' {(b₁, b₂)}) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hfin2 : (2⁻¹ : ℝ≥0) • η true (Prod.mk true ⁻¹' {(b₁, b₂)}) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_smul, ENNReal.toReal_smul]
  have hpre (a : Bool) : Prod.mk a ⁻¹' ({(b₁, b₂)} : Set (Bool × Bool)) =
      if a = b₁ then {b₂} else ∅ := by ext c; simp [eq_comm]
  cases b₁ <;>
    simp only [hpre, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, measure_empty, smul_zero,
      ENNReal.toReal_zero, add_zero, zero_add, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
      NNReal.coe_two, ← measureReal_def] <;> ring

private lemma shannonEntropyReal_uniformBoolMeasure :
    shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
  have hcard : Real.log (Fintype.card Bool) = Real.log 2 := by simp
  rw [← hcard, shannonEntropyReal_eq_log_card_iff]; intro b; simp [uniformBoolMeasure_singleton]

private lemma toReal_mutualInfo_symmBool (η : Kernel Bool Bool) [IsMarkovKernel η] {r : ℝ}
    (hf : (η false).real {true} = r) (ht : (η true).real {false} = r) :
    (mutualInfo (uniformBoolMeasure ⊗ₘ η)).toReal = Real.log 2 - Real.binEntropy r := by
  have hff : (η false).real {false} = 1 - r := by rw [measureReal_bool_false_eq_one_sub, hf]
  have htt : (η true).real {true} = 1 - r := by
    have h := measureReal_bool_false_eq_one_sub (η true); linarith
  have hfst : (uniformBoolMeasure ⊗ₘ η).fst = uniformBoolMeasure := Measure.fst_compProd _ _
  have hsnd : (uniformBoolMeasure ⊗ₘ η).snd = uniformBoolMeasure := by
    apply eq_uniformBoolMeasure_of_real_true
    have hpre : Prod.snd ⁻¹' ({true} : Set Bool) = ({(false, true)} : Set (Bool × Bool)) ∪
        {(true, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [Measure.snd, map_measureReal_apply measurable_snd MeasurableSet.of_discrete, hpre,
      measureReal_union (by simp) MeasurableSet.of_discrete,
      compProd_uniformBoolMeasure_real_singleton, compProd_uniformBoolMeasure_real_singleton,
      hf, htt]; ring
  have hjoint : shannonEntropyReal (uniformBoolMeasure ⊗ₘ η) =
      Real.log 2 + Real.binEntropy r := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [compProd_uniformBoolMeasure_real_singleton, hf, ht, hff, htt]
    have hhalf_ent : 2 * Real.negMulLog (1 / 2 : ℝ) = Real.log 2 := by
      have h := Real.binEntropy_two_inv
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, show (2⁻¹ : ℝ) = 1 / 2 by norm_num] at h
      linarith
    rw [Real.negMulLog_mul, Real.negMulLog_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith
  rw [toReal_mutualInfo_eq (uniformBoolMeasure ⊗ₘ η), hfst, hsnd,
    shannonEntropyReal_uniformBoolMeasure, hjoint]; ring

private lemma mutualInfo_symmBool (η : Kernel Bool Bool) [IsMarkovKernel η] {r : ℝ}
    (hf : (η false).real {true} = r) (ht : (η true).real {false} = r) :
    mutualInfo (uniformBoolMeasure ⊗ₘ η) = ENNReal.ofReal (Real.log 2 - Real.binEntropy r) := by
  rw [← toReal_mutualInfo_symmBool η hf ht,
    ENNReal.ofReal_toReal (mutualInfo_uniformBoolMeasure_compProd_ne_top η)]

/-- Mutual information $I(\overline{X}; T) = \ln 2 - H(q)$ across `xorBernoulliKernel q` for a
symmetric Bernoulli input $\overline{X} \sim \mathrm{Bern}(1/2)$ and $q \in [0, 1]$. -/
theorem mutualInfo_uniformBoolMeasure_xorBernoulliKernel {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    mutualInfo (uniformBoolMeasure ⊗ₘ xorBernoulliKernel q) =
      ENNReal.ofReal (Real.log 2 - Real.binEntropy q) :=
  mutualInfo_symmBool (xorBernoulliKernel q)
    (xorBernoulliKernel_real_not hq₀ hq₁ false) (xorBernoulliKernel_real_not hq₀ hq₁ true)

/-- Exact compression complexity $I(X; T) = \ln 2 - H(q)$ of `twoLevelKernel q` for
$q \in [0, 1]$. -/
theorem ibComplexity_twoLevelKernel (β : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ibComplexity β (twoLevelKernel q) = ENNReal.ofReal (Real.log 2 - Real.binEntropy q) := by
  rw [twoLevelKernel_def, ibComplexity_comap_hardThreshold,
    mutualInfo_uniformBoolMeasure_xorBernoulliKernel hq₀ hq₁]

private lemma comp_twoLevelKernel_real_singleton (β q : ℝ) (y t : Bool) :
    ((twoLevelKernel q ∘ₖ awgnBpskKernel β) y).real {t} =
      (awgnBpskKernel β y).real {x : ℝ | hardThreshold x = false} *
          (xorBernoulliKernel q false).real {t} +
        (awgnBpskKernel β y).real {x : ℝ | hardThreshold x = true} *
          (xorBernoulliKernel q true).real {t} := by
  have hm : Measurable (fun b : Bool ↦ xorBernoulliKernel q b {t}) := measurable_of_countable _
  have hfun : (fun x : ℝ ↦ twoLevelKernel q x {t}) =
      fun x : ℝ ↦ xorBernoulliKernel q (hardThreshold x) {t} := by
    ext x; rw [twoLevelKernel_def, Kernel.comap_apply]
  rw [measureReal_def, Kernel.comp_apply' _ _ _ MeasurableSet.of_discrete, hfun,
    ← lintegral_map hm measurable_hardThreshold]
  set ν := (awgnBpskKernel β y).map hardThreshold
  conv_lhs => rw [measure_bool_eq_add_dirac ν]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hν (b : Bool) :
      (ν {b}).toReal = (awgnBpskKernel β y).real {x : ℝ | hardThreshold x = b} := by
    rw [← measureReal_def, map_measureReal_apply measurable_hardThreshold MeasurableSet.of_discrete]
    rfl
  rw [hν false, hν true, ← measureReal_def, ← measureReal_def]

private lemma comp_twoLevelKernel_false_real_true (β : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ((twoLevelKernel q ∘ₖ awgnBpskKernel β) false).real {true} =
      missProb β * (1 - q) + q * (1 - missProb β) := by
  have hnf : (xorBernoulliKernel q false).real {true} = q :=
    xorBernoulliKernel_real_not hq₀ hq₁ false
  rw [comp_twoLevelKernel_real_singleton, awgnBpskKernel_false_real_hardThreshold_false,
    awgnBpskKernel_false_real_hardThreshold_true, hnf, xorBernoulliKernel_real_self hq₀ hq₁ true]
  ring

private lemma comp_twoLevelKernel_true_real_false (β : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ((twoLevelKernel q ∘ₖ awgnBpskKernel β) true).real {false} =
      missProb β * (1 - q) + q * (1 - missProb β) := by
  have hnt : (xorBernoulliKernel q true).real {false} = q :=
    xorBernoulliKernel_real_not hq₀ hq₁ true
  rw [comp_twoLevelKernel_real_singleton, awgnBpskKernel_true_real_hardThreshold_false,
    awgnBpskKernel_true_real_hardThreshold_true, xorBernoulliKernel_real_self hq₀ hq₁ false, hnt]
  ring

/-- Exact prediction relevance $I(Y; T) = \ln 2 - H(p(1 - q) + q(1 - p))$ of `twoLevelKernel q`
for $q \in [0, 1]$. -/
theorem ibRelevance_twoLevelKernel (β : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ibRelevance β (twoLevelKernel q) = twoLevelAchievableRate β q := by
  rw [ibRelevance_def, twoLevelAchievableRate_def]
  exact toReal_mutualInfo_symmBool (twoLevelKernel q ∘ₖ awgnBpskKernel β)
    (comp_twoLevelKernel_false_real_true β hq₀ hq₁)
    (comp_twoLevelKernel_true_real_false β hq₀ hq₁)

/-! ### Existence and uniqueness of flip probability and achievable IB bounds -/

private lemma strictAntiOn_log_two_sub_binEntropy :
    StrictAntiOn (fun q : ℝ ↦ Real.log 2 - Real.binEntropy q) (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at ha hb
  exact sub_lt_sub_left (Real.binEntropy_strictMonoOn ha hb hab) (Real.log 2)

/-- For every rate $R \in [0, \ln 2]$, there exists a unique flip probability $q \in [0, 1/2]$
solving $\ln 2 - H(q) = R$. -/
theorem existsUnique_twoLevelFlipProb {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ Real.log 2) :
    ∃! q : ℝ, q ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Real.log 2 - Real.binEntropy q = R := by
  let g : ℝ → ℝ := fun q ↦ Real.log 2 - Real.binEntropy q
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    (continuous_const.sub Real.binEntropy_continuous).continuousOn
  have hmem : R ∈ Set.Icc (g (1 / 2)) (g 0) := by
    simp only [g, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv, sub_self,
      Real.binEntropy_zero, sub_zero]
    exact ⟨hR₀, hR₁⟩
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hg_cont hmem
  refine ⟨q, ⟨hq_mem, hq_eq⟩, fun q' ⟨hq'_mem, hq'_eq⟩ ↦ ?_⟩
  exact strictAntiOn_log_two_sub_binEntropy.injOn hq'_mem hq_mem (hq'_eq.trans hq_eq.symm)

/-- Canonical flip probability $q(R) \in [0, 1/2]$ solving $\ln 2 - H(q) = R$ for
$R \in [0, \ln 2]$, clamped to $1/2$ for $R < 0$ and to $0$ for $R > \ln 2$. -/
noncomputable def twoLevelFlipProb (R : ℝ) : ℝ :=
  if h : 0 ≤ R ∧ R ≤ Real.log 2 then (existsUnique_twoLevelFlipProb h.1 h.2).choose
  else if R < 0 then 1 / 2 else 0

lemma twoLevelFlipProb_def (R : ℝ) :
    twoLevelFlipProb R =
      if h : 0 ≤ R ∧ R ≤ Real.log 2 then (existsUnique_twoLevelFlipProb h.1 h.2).choose
      else if R < 0 then 1 / 2 else 0 := by rfl

theorem twoLevelFlipProb_mem_Icc (R : ℝ) :
    twoLevelFlipProb R ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [twoLevelFlipProb_def]; split_ifs with h
  · exact (existsUnique_twoLevelFlipProb h.1 h.2).choose_spec.1.1
  · constructor <;> norm_num
  · constructor <;> norm_num

theorem twoLevelFlipProb_nonneg (R : ℝ) : 0 ≤ twoLevelFlipProb R := (twoLevelFlipProb_mem_Icc R).1

theorem twoLevelFlipProb_le_one (R : ℝ) : twoLevelFlipProb R ≤ 1 :=
  (twoLevelFlipProb_mem_Icc R).2.trans (by norm_num)

/-- Defining rate inversion identity $\ln 2 - H(q(R)) = R$ for $R \in [0, \ln 2]$. -/
theorem log_two_sub_binEntropy_twoLevelFlipProb {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ Real.log 2) :
    Real.log 2 - Real.binEntropy (twoLevelFlipProb R) = R := by
  rw [twoLevelFlipProb_def]; split_ifs with h
  · exact (existsUnique_twoLevelFlipProb h.1 h.2).choose_spec.1.2
  · exact False.elim (h ⟨hR₀, hR₁⟩)
  · exact False.elim (h ⟨hR₀, hR₁⟩)

theorem twoLevelFlipProb_eq_iff {R q : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ Real.log 2)
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    twoLevelFlipProb R = q ↔ Real.log 2 - Real.binEntropy q = R := by
  refine ⟨fun h ↦ h ▸ log_two_sub_binEntropy_twoLevelFlipProb hR₀ hR₁, fun hqR ↦ ?_⟩
  exact (existsUnique_twoLevelFlipProb hR₀ hR₁).unique
    ⟨twoLevelFlipProb_mem_Icc R, log_two_sub_binEntropy_twoLevelFlipProb hR₀ hR₁⟩ ⟨hq, hqR⟩

theorem twoLevelFlipProb_of_neg {R : ℝ} (hR : R < 0) : twoLevelFlipProb R = 1 / 2 := by
  rw [twoLevelFlipProb_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge h.1 hR)
  · rfl

theorem twoLevelFlipProb_of_log_two_lt {R : ℝ} (hR : Real.log 2 < R) :
    twoLevelFlipProb R = 0 := by
  rw [twoLevelFlipProb_def]; split_ifs with h hneg
  · exact False.elim (not_lt_of_ge h.2 hR)
  · exact False.elim (not_lt_of_ge ((Real.log_pos (by norm_num)).trans hR).le hneg)
  · rfl

/-- Achievable relevance curve $I_1(q(R))$ of the two-level random quantization scheme as a
function of the complexity budget $R$, saturating at $\ln 2 - H(p)$ for $R > \ln 2$. -/
noncomputable def twoLevelRateAt (β R : ℝ) : ℝ := twoLevelAchievableRate β (twoLevelFlipProb R)

lemma twoLevelRateAt_def (β R : ℝ) :
    twoLevelRateAt β R = twoLevelAchievableRate β (twoLevelFlipProb R) := by rfl

/-- Canonical `{0, 1} ⊂ ℝ` embedding of `Bool` sending `false` to `0` and `true` to `1`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[fun_prop] theorem measurable_boolToReal : Measurable boolToReal := measurable_of_countable _

/-- Threshold retraction `ℝ → Bool` at `1 / 2`, providing a measurable left-inverse to
`boolToReal`. -/
noncomputable def realToBool (t : ℝ) : Bool := decide (1 / 2 ≤ t)

@[fun_prop] theorem measurable_realToBool : Measurable realToBool := by
  have hfun : realToBool = fun t : ℝ ↦ if 1 / 2 ≤ t then true else false := by
    ext t; simp [realToBool]
  rw [hfun]; exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem leftInverse_realToBool_boolToReal : Function.LeftInverse realToBool boolToReal := by
  intro b; cases b <;> simp [boolToReal, realToBool]; norm_num

private lemma map_comap_hardThreshold_boolToReal (η : Kernel Bool Bool) :
    (η.map boolToReal).comap hardThreshold measurable_hardThreshold =
      (η.comap hardThreshold measurable_hardThreshold).map boolToReal := by
  ext x s hs
  rw [Kernel.comap_apply, Kernel.map_apply' _ measurable_boolToReal _ hs,
    Kernel.map_apply' _ measurable_boolToReal _ hs, Kernel.comap_apply]

/-- Any flip parameter $q \in [0, 1]$ with $\ln 2 - H(q) \le R$ yields a lower bound
$I_1(q) \le \mathrm{ibTwoLevelOptimalRate}\ \beta\ R$. -/
theorem twoLevelAchievableRate_le_ibTwoLevelOptimalRate (β R : ℝ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hqR : Real.log 2 - Real.binEntropy q ≤ R) :
    twoLevelAchievableRate β q ≤ ibTwoLevelOptimalRate β R := by
  let η : Kernel Bool ℝ := (xorBernoulliKernel q).map boolToReal
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map (xorBernoulliKernel q) measurable_boolToReal
  refine le_csSup (bddAbove_ibTwoLevelAchievableSet β R) ⟨η, inferInstance, ?_, ?_⟩
  · rw [← ibComplexity_comap_hardThreshold 0 η, map_comap_hardThreshold_boolToReal,
      ← twoLevelKernel_def,
      ibComplexity_map_of_leftInverse 0 (twoLevelKernel q)
        measurable_boolToReal measurable_realToBool leftInverse_realToBool_boolToReal,
      ibComplexity_twoLevelKernel 0 hq₀ hq₁]
    exact ENNReal.ofReal_le_ofReal hqR
  · rw [map_comap_hardThreshold_boolToReal, ← twoLevelKernel_def,
      ibRelevance_map_of_leftInverse β (twoLevelKernel q)
        measurable_boolToReal measurable_realToBool leftInverse_realToBool_boolToReal,
      ibRelevance_twoLevelKernel β hq₀ hq₁]

/-- Any flip parameter $q \in [0, 1]$ with $\ln 2 - H(q) \le R$ yields a lower bound
$I_1(q) \le I^\star(Y; T)$. -/
theorem twoLevelAchievableRate_le_ibOptimalRate (β R : ℝ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hqR : Real.log 2 - Real.binEntropy q ≤ R) :
    twoLevelAchievableRate β q ≤ ibOptimalRate β R :=
  (twoLevelAchievableRate_le_ibTwoLevelOptimalRate β R hq₀ hq₁ hqR).trans
    (ibTwoLevelOptimalRate_le_ibOptimalRate β R)

/-- Both solutions $q \in [0, 1]$ to $\ln 2 - H(q) = R$ for $R \in [0, \ln 2]$ achieve the same
two-level rate `twoLevelRateAt β R`. -/
theorem twoLevelAchievableRate_eq_twoLevelRateAt (β : ℝ) {R q : ℝ}
    (hR₀ : 0 ≤ R) (hR₁ : R ≤ Real.log 2) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : Real.log 2 - Real.binEntropy q = R) :
    twoLevelAchievableRate β q = twoLevelRateAt β R := by
  rw [twoLevelRateAt_def]
  by_cases hle : q ≤ 1 / 2
  · rw [(twoLevelFlipProb_eq_iff hR₀ hR₁ ⟨hq₀, hle⟩).mpr hq]
  · push Not at hle
    have h1q_R : Real.log 2 - Real.binEntropy (1 - q) = R := by rwa [Real.binEntropy_one_sub]
    rw [(twoLevelFlipProb_eq_iff hR₀ hR₁ ⟨by linarith, by linarith⟩).mpr h1q_R,
      twoLevelAchievableRate_one_sub]

/-- Achievable IB bound for any solution $q \in [0, 1]$ of $\ln 2 - H(q) = R$ on
$R \in [0, \ln 2]$: $I_1(q)$ bounds both the two-level subproblem optimum and the full IB optimal
curve $I^\star(Y; T)$ from below. -/
theorem prop_one_bit_of_eq (β : ℝ) {R q : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ Real.log 2)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : Real.log 2 - Real.binEntropy q = R) :
    twoLevelAchievableRate β q ≤ ibTwoLevelOptimalRate β R ∧
      twoLevelAchievableRate β q ≤ ibOptimalRate β R := by
  have hle_two : twoLevelAchievableRate β (twoLevelFlipProb R) ≤ ibTwoLevelOptimalRate β R :=
    twoLevelAchievableRate_le_ibTwoLevelOptimalRate β R
      (twoLevelFlipProb_nonneg R) (twoLevelFlipProb_le_one R)
      (log_two_sub_binEntropy_twoLevelFlipProb hR₀ hR₁).le
  rw [twoLevelAchievableRate_eq_twoLevelRateAt β hR₀ hR₁ hq₀ hq₁ hq, twoLevelRateAt_def]
  exact ⟨hle_two, hle_two.trans (ibTwoLevelOptimalRate_le_ibOptimalRate β R)⟩

/-- On $[0, \ln 2]$, `twoLevelFlipProb R` solves $\ln 2 - H(q) = R$ and `twoLevelRateAt β R`
lower-bounds both `ibTwoLevelOptimalRate β R` and `ibOptimalRate β R`. -/
theorem prop_one_bit (β : ℝ) {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ Real.log 2) :
    Real.log 2 - Real.binEntropy (twoLevelFlipProb R) = R ∧
      twoLevelRateAt β R ≤ ibTwoLevelOptimalRate β R ∧
      twoLevelRateAt β R ≤ ibOptimalRate β R := by
  have hq := log_two_sub_binEntropy_twoLevelFlipProb hR₀ hR₁
  have hb := prop_one_bit_of_eq β hR₀ hR₁ (twoLevelFlipProb_nonneg R) (twoLevelFlipProb_le_one R) hq
  exact ⟨hq, hb.1, hb.2⟩

/-- For every rate budget $R \ge 0$ (including $R > \ln 2$, where $q(R) = 0$ achieves
$I(X; T) = \ln 2 \le R$), `twoLevelRateAt β R` lower-bounds `ibTwoLevelOptimalRate β R`. -/
theorem twoLevelRateAt_le_ibTwoLevelOptimalRate (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    twoLevelRateAt β R ≤ ibTwoLevelOptimalRate β R := by
  by_cases hle : R ≤ Real.log 2
  · exact (prop_one_bit β hR hle).2.1
  · push Not at hle
    rw [twoLevelRateAt_def, twoLevelFlipProb_of_log_two_lt hle]
    refine twoLevelAchievableRate_le_ibTwoLevelOptimalRate β R le_rfl zero_le_one ?_
    rw [Real.binEntropy_zero, sub_zero]; exact hle.le

/-- For every rate budget $R \ge 0$, `twoLevelRateAt β R` lower-bounds `ibOptimalRate β R`. -/
theorem twoLevelRateAt_le_ibOptimalRate (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    twoLevelRateAt β R ≤ ibOptimalRate β R :=
  (twoLevelRateAt_le_ibTwoLevelOptimalRate β hR).trans (ibTwoLevelOptimalRate_le_ibOptimalRate β R)

/-! ### Boundary rate evaluations and natural-unit remark check -/

/-- At zero rate budget $R = 0$, $\ln 2 - H(q) = 0$ holds if and only if $q = 1 / 2$. -/
theorem log_two_sub_binEntropy_eq_zero_iff (q : ℝ) :
    Real.log 2 - Real.binEntropy q = 0 ↔ q = 1 / 2 := by
  rw [sub_eq_zero, eq_comm, Real.binEntropy_eq_log_two, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]

@[simp] theorem twoLevelFlipProb_zero : twoLevelFlipProb 0 = 1 / 2 :=
  (twoLevelFlipProb_eq_iff le_rfl (Real.log_nonneg (by norm_num))
    ⟨by norm_num, by norm_num⟩).mpr ((log_two_sub_binEntropy_eq_zero_iff (1 / 2)).mpr rfl)

@[simp] theorem twoLevelAchievableRate_two_inv (β : ℝ) : twoLevelAchievableRate β 2⁻¹ = 0 := by
  rw [twoLevelAchievableRate_def,
    show missProb β * (1 - 2⁻¹) + 2⁻¹ * (1 - missProb β) = 2⁻¹ by ring,
    Real.binEntropy_two_inv, sub_self]

theorem twoLevelAchievableRate_half (β : ℝ) : twoLevelAchievableRate β (1 / 2) = 0 := by
  simp

@[simp] theorem twoLevelRateAt_zero (β : ℝ) : twoLevelRateAt β 0 = 0 := by
  rw [twoLevelRateAt_def, twoLevelFlipProb_zero, twoLevelAchievableRate_half]

/-- At rate budget $R = \ln 2$, $\ln 2 - H(q) = \ln 2$ holds if and only if $q = 0$ or $q = 1$. -/
theorem log_two_sub_binEntropy_eq_log_two_iff (q : ℝ) :
    Real.log 2 - Real.binEntropy q = Real.log 2 ↔ q = 0 ∨ q = 1 := by
  rw [sub_eq_self, Real.binEntropy_eq_zero]

@[simp] theorem twoLevelFlipProb_log_two : twoLevelFlipProb (Real.log 2) = 0 :=
  (twoLevelFlipProb_eq_iff (Real.log_nonneg (by norm_num)) le_rfl
    ⟨le_rfl, by norm_num⟩).mpr ((log_two_sub_binEntropy_eq_log_two_iff 0).mpr (Or.inl rfl))

@[simp] theorem twoLevelAchievableRate_zero (β : ℝ) :
    twoLevelAchievableRate β 0 = Real.log 2 - Real.binEntropy (missProb β) := by
  simp [twoLevelAchievableRate_def]

@[simp] theorem twoLevelAchievableRate_one (β : ℝ) :
    twoLevelAchievableRate β 1 = Real.log 2 - Real.binEntropy (missProb β) := by
  have h := twoLevelAchievableRate_one_sub β 0; simpa using h

/-- Natural-unit witness at $R = \ln 2$ ($q = 0$): $I_1(0) = \ln 2 - H(p) \ne 1 - H(p)$. -/
theorem twoLevelAchievableRate_zero_ne_one_sub_binEntropy (β : ℝ) :
    twoLevelAchievableRate β 0 ≠ 1 - Real.binEntropy (missProb β) := by
  rw [twoLevelAchievableRate_zero]; intro heq
  have hexp1 : Real.exp (Real.log 2) = Real.exp 1 := congrArg Real.exp (by linarith)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp1
  linarith [Real.add_one_lt_exp one_ne_zero]

/-! ### Binary classification error of the two-level random quantization scheme -/

/-- Exact symmetric misclassification probability $\mathbb{P}(\widehat{Y} \ne Y) =
(1 - p)q + p(1 - q)$ of the direct estimator $\widehat{Y}(T) = T$ (`id : Bool → Bool`). -/
theorem misclassProb_twoLevelKernel (β : ℝ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    misclassProb β (twoLevelKernel q) id = (1 - missProb β) * q + missProb β * (1 - q) := by
  rw [misclassProb_eq_half_add_half β (twoLevelKernel q) measurable_id]
  have ht : {t : Bool | id t = true} = {true} := by ext t; simp
  have hf : {t : Bool | id t = false} = {false} := by ext t; simp
  rw [ht, hf, comp_twoLevelKernel_false_real_true β hq₀ hq₁,
    comp_twoLevelKernel_true_real_false β hq₀ hq₁]; ring

/-- Functional link $I_1(q) = \ln 2 - H(\mathbb{P}(\widehat{Y} \ne Y))$ between achievable IB
relevance and binary classification error. -/
theorem twoLevelAchievableRate_eq_log_two_sub_binEntropy_misclass (β : ℝ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    twoLevelAchievableRate β q =
      Real.log 2 - Real.binEntropy (misclassProb β (twoLevelKernel q) id) := by
  rw [misclassProb_twoLevelKernel β hq₀ hq₁, twoLevelAchievableRate_def]; congr 2; ring

end Papers.arxiv_2302_03549
