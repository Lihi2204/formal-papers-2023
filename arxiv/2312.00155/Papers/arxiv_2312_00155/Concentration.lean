module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Shuo Xing, Victoria G.
   Crawford, "A Threshold Greedy Algorithm for Noisy Submodular Maximization", arXiv:2312.00155,
   https://arxiv.org/abs/2312.00155. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Analytical Lemmas (`arXiv:2312.00155`)

Formalization of the probabilistic concentration inequalities, analytical bounds, and noisy
evaluation lemmas from Sections 6–7 of *A Threshold Greedy Algorithm for Noisy Submodular
Maximization* (`arXiv:2312.00155`, `main.tex`).

## Main definitions

* `Papers.arxiv_2312_00155.empiricalMean`: empirical average `N⁻¹ ∑ i, X i ω` of `N` samples.
* `Papers.arxiv_2312_00155.hAlpha`: the iteration-count parameter `h(α) = log (κ / α) / α`
  (`main.tex:401`).
* `Papers.arxiv_2312_00155.anytimeConfidenceRadius`: the anytime Hoeffding confidence radius `C_t`
  used in `Confident Sample` (`main.tex:95, 322, 348`).
* `Papers.arxiv_2312_00155.instSampleBound`: the instance-dependent sample complexity bound from
  `main.tex:322`.

## Main results

* `Papers.arxiv_2312_00155.hoeffding_mean_abs_ge_le`: Lemma 1 (`\label{hoeffding}`,
  `main.tex:362–368`), two-sided Hoeffding inequality for independent `[0, R]` random variables.
* `Papers.arxiv_2312_00155.hoeffding_sample_complexity_literal_counterexample`,
  `hoeffding_sample_complexity_of_le_half`, `hoeffding_sample_complexity_sharp`: counterexample to
  the literal Appendix Lemma 2 (`main.tex:411–417`) for `δ ∈ (e^(-1/4), 1)` together with its two
  sharp repairs (`δ ≤ 1 / 2` and `N ≥ R ^ 2 * log (2 / δ) / (2 * t ^ 2)`).
* `Papers.arxiv_2312_00155.hoeffding_confidence_interval_literal_counterexample`,
  `hoeffding_confidence_interval`: counterexample to the membership-inverted Appendix Lemma 3
  (`main.tex:422–432`) together with its sharp repair `P(μ ∉ [X̄ - c, X̄ + c]) ≤ δ`.
* `Papers.arxiv_2312_00155.log_div_le_of_ge`: Appendix Lemma 4 (`\label{lem:logx_over_x}`,
  `main.tex:437–452`).
* `Papers.arxiv_2312_00155.subGaussian_marginalGain_of_indep_noisy_eval`: Section 6 ("Other Noisy
  Model", `main.tex:359`), sub-Gaussianity of the difference of two independent noisy evaluations.
* `Papers.arxiv_2312_00155.approx_max_singleton_prob`: restated Lemma
  `\ref{lem:approx_max_singleton}` (`main.tex:370–394`).
* `Papers.arxiv_2312_00155.clean_event_fixed_size_prob`: restated Lemma
  `\ref{lem:clean_event_fixed_size}` (`main.tex:396–409`).
* `Papers.arxiv_2312_00155.hoeffding_anytime_slot_prob` and
  `anytimeConfidenceRadius_le_of_ge`: single-slot anytime Hoeffding bound (`≤ δ / (3 M)`) and its
  inversion via `log_div_le_of_ge` matching `main.tex:322`.
-/

public section

namespace Papers.arxiv_2312_00155

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.Submodular
open scoped NNReal

/-! ## Empirical mean and Hoeffding's inequality -/

/-- Prefix average `(1 / t) ∑ i : Fin t, s ⟨i, ...⟩` of a deterministic sample stream `s`. -/
noncomputable def streamPrefixMean {N : ℕ} (s : Fin N → ℝ) (t : ℕ) (ht : t ≤ N) : ℝ :=
  (∑ i : Fin t, s ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩) / (t : ℝ)

/-- Empirical average `(1 / N) ∑ i : Fin N, X i ω` of `N` real-valued samples. -/
noncomputable def empiricalMean {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin N, X i ω) / (N : ℝ)

/-- Prefix empirical average `(1 / t) ∑ i : Fin t, X ⟨i, ...⟩ ω` of the first `t` samples from a
stream of length `N`. -/
noncomputable def prefixMean {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (t : ℕ) (ht : t ≤ N)
    (ω : Ω) : ℝ :=
  (∑ i : Fin t, X ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ ω) / (t : ℝ)

@[simp]
theorem prefixMean_self {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (ω : Ω) :
    prefixMean X N le_rfl ω = empiricalMean X ω := by
  simp only [prefixMean, empiricalMean, Fin.eta]

/-- `prefixMean` evaluates `streamPrefixMean` pointwise at `ω`. -/
theorem prefixMean_eq_streamPrefixMean {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (t : ℕ)
    (ht : t ≤ N) (ω : Ω) :
    prefixMean X t ht ω = streamPrefixMean (fun i ↦ X i ω) t ht := by
  simp only [prefixMean, streamPrefixMean]

/-- `empiricalMean` evaluates `streamPrefixMean` at full length `N` pointwise at `ω`. -/
theorem empiricalMean_eq_streamPrefixMean {Ω : Type*} {N : ℕ} (X : Fin N → Ω → ℝ) (ω : Ω) :
    empiricalMean X ω = streamPrefixMean (fun i ↦ X i ω) N le_rfl := by
  rw [← prefixMean_self, prefixMean_eq_streamPrefixMean]

/-- Measurability of `empiricalMean` for measurable sample streams. -/
@[fun_prop]
theorem measurable_empiricalMean {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX : ∀ i : Fin N, Measurable (X i)) :
    Measurable (empiricalMean X) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ hX i).div_const _

/-- Measurability of `streamPrefixMean` composed with measurable coordinates. -/
@[fun_prop]
theorem measurable_streamPrefixMean {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {X : Ω → Fin N → ℝ} (hX : ∀ i : Fin N, Measurable (fun ω ↦ X ω i)) (t : ℕ) (ht : t ≤ N) :
    Measurable (fun ω ↦ streamPrefixMean (X ω) t ht) :=
  (Finset.measurable_sum Finset.univ fun _ _ ↦ hX _).div_const _

/-- **Lemma 1 (Hoeffding's Inequality, `main.tex:362–368`)**:
Let `X₁, …, X_N` be independent random variables on a probability space `(Ω, μ)` with values a.e.
in `[0, R]` (`0 < R`, `0 < N`) and common expectation `m`. Then for every `t > 0`,
`μ.real {ω | t ≤ |empiricalMean X ω - m|} ≤ 2 * exp (-(2 * N * t ^ 2 / R ^ 2))`. -/
theorem hoeffding_mean_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {R m t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N, AEMeasurable (X i) μ)
    (hbound : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂μ = m) :
    μ.real {ω | t ≤ |empiricalMean X ω - m|} ≤
      2 * Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set c : ℝ≥0 := (‖R - (0 : ℝ)‖₊ / 2) ^ 2
  have hc_real : (c : ℝ) = R ^ 2 / 4 := by
    simp only [c, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg hR.le]
    ring
  have hY_subG : ∀ i : Fin N, HasSubgaussianMGF (fun ω ↦ X i ω - m) c μ := fun i ↦ by
    simpa only [hmean i] using hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hY_indep : iIndepFun (fun i ω ↦ X i ω - m) μ :=
    hindep.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_sub_const m)
  have hnegY_subG : ∀ i : Fin N, HasSubgaussianMGF (fun ω ↦ m - X i ω) c μ := fun i ↦ by
    have h := (hY_subG i).neg
    have heq : (-(fun ω ↦ X i ω - m)) = (fun ω ↦ m - X i ω) := by
      funext ω; simp
    rwa [heq] at h
  have hnegY_indep : iIndepFun (fun i ω ↦ m - X i ω) μ :=
    hindep.comp (fun _ x ↦ m - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hsum_eq : ∀ ω, ∑ i : Fin N, (X i ω - m) = (N : ℝ) * (empiricalMean X ω - m) := by
    intro ω
    simp only [empiricalMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hneg_sum_eq : ∀ ω, ∑ i : Fin N, (m - X i ω) = (N : ℝ) * (m - empiricalMean X ω) := by
    intro ω
    have h := hsum_eq ω
    have h1 : ∑ i : Fin N, (m - X i ω) = -(∑ i : Fin N, (X i ω - m)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep
    (s := Finset.univ) (c := fun _ ↦ c) (fun i _ ↦ hY_subG i) (ε := (N : ℝ) * t) (by positivity)
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnegY_indep
    (s := Finset.univ) (c := fun _ ↦ c) (fun i _ ↦ hnegY_subG i) (ε := (N : ℝ) * t) (by positivity)
  have hexp :
      -((N : ℝ) * t) ^ 2 / (2 * (∑ _i : Fin N, (c : ℝ))) =
        -(2 * (N : ℝ) * t ^ 2 / R ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_real]
    field_simp
    ring
  simp only [NNReal.coe_sum] at hupper hlower
  rw [hexp] at hupper hlower
  have hsub : {ω | t ≤ |empiricalMean X ω - m|} ⊆
      {ω | (N : ℝ) * t ≤ ∑ i : Fin N, (X i ω - m)} ∪
      {ω | (N : ℝ) * t ≤ ∑ i : Fin N, (m - X i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, hsum_eq, hneg_sum_eq] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; nlinarith
    · right; nlinarith
  calc
    μ.real {ω | t ≤ |empiricalMean X ω - m|}
        ≤ μ.real ({ω | (N : ℝ) * t ≤ ∑ i : Fin N, (X i ω - m)} ∪
            {ω | (N : ℝ) * t ≤ ∑ i : Fin N, (m - X i ω)}) :=
          measureReal_mono hsub
    _ ≤ μ.real {ω | (N : ℝ) * t ≤ ∑ i : Fin N, (X i ω - m)} +
          μ.real {ω | (N : ℝ) * t ≤ ∑ i : Fin N, (m - X i ω)} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2)) +
          Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2)) :=
          add_le_add hupper hlower
    _ = 2 * Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2)) := by ring

/-! ## Appendix Lemmas 2 and 3: counterexamples to literal statements and sharp repairs -/

/-- Fair Bernoulli(1/2) probability measure on `Bool` used as a concrete non-degenerate witness. -/
private noncomputable def fairBoolMeasure : Measure Bool :=
  ((1 / 2 : ENNReal) • Measure.dirac false) + ((1 / 2 : ENNReal) • Measure.dirac true)

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma iIndepFun_fin_one {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → β) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
  · simp [measure_univ]
  · have hSeq : S = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ hi⟩
    rw [hSeq]
    simp

private lemma integral_fairBool_indicator :
    ∫ b, (if b then (1 : ℝ) else 0) ∂fairBoolMeasure = (1 / 2 : ℝ) := by
  have hint_f : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      ((1 / 2 : ENNReal) • Measure.dirac false) := by
    have : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := by
      refine ⟨?_⟩
      simp
    exact Integrable.of_finite
  have hint_t : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      ((1 / 2 : ENNReal) • Measure.dirac true) := by
    have : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := by
      refine ⟨?_⟩
      simp
    exact Integrable.of_finite
  rw [fairBoolMeasure, integral_add_measure hint_f hint_t, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul, mul_zero, mul_one, zero_add]

/-- **Counterexample to literal Appendix Lemma 2 (`main.tex:411–417`)**:
The literal condition `N ≥ R ^ 2 * Real.log (1 / δ) / t ^ 2` fails to imply
`P(|X̄ - m| ≥ t) ≤ δ` when `δ ∈ (exp (-1/4), 1)`. For `N = 1`, `R = 1`, `t = 1/2`, `δ = 4/5`,
and `X₀ ~ Bernoulli(1/2)` on `Bool`, the hypothesis `N ≥ R ^ 2 * log (1 / δ) / t ^ 2` holds
because `4 * log (5 / 4) ≤ 1`, while `|X₀ - 1/2| = 1/2 ≥ t` everywhere, giving probability
`1 > 4/5 = δ`. -/
theorem hoeffding_sample_complexity_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (N : ℕ) (R m t δ : ℝ) (X : Fin N → Ω → ℝ),
      0 < N ∧ 0 < R ∧ 0 < t ∧ 0 < δ ∧ δ < 1 ∧
      iIndepFun X μ ∧
      (∀ i, AEMeasurable (X i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R) ∧
      (∀ i, ∫ ω, X i ω ∂μ = m) ∧
      R ^ 2 * Real.log (1 / δ) / t ^ 2 ≤ (N : ℝ) ∧
      δ < μ.real {ω | t ≤ |empiricalMean X ω - m|} := by
  refine ⟨Bool, inferInstance, fairBoolMeasure, isProbabilityMeasure_fairBoolMeasure,
    1, 1, 1 / 2, 1 / 2, 4 / 5, fun _ b ↦ if b then (1 : ℝ) else 0, ?_⟩
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_fin_one _
  · intro _; exact (Measurable.of_discrete).aemeasurable
  · intro _
    filter_upwards with b
    cases b <;> norm_num
  · intro _
    exact integral_fairBool_indicator
  · have hlog : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      linarith
    have hdiv : (1 : ℝ) / (4 / 5 : ℝ) = 5 / 4 := by norm_num
    rw [hdiv]
    norm_num
    linarith
  · have hset : {b : Bool | (1 / 2 : ℝ) ≤ |empiricalMean (fun (_ : Fin 1) b ↦
        if b then (1 : ℝ) else 0) b - 1 / 2|} = Set.univ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, empiricalMean, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, div_one]
      cases b <;> norm_num
    rw [hset, probReal_univ]
    norm_num

/-- **Repaired Appendix Lemma 2a (`main.tex:411–420`, for `δ ≤ 1 / 2`)**:
With the exact sample-count formula `N ≥ R ^ 2 * log (1 / δ) / t ^ 2` of `main.tex:414`,
Hoeffding's inequality yields `P(|X̄ - m| ≥ t) ≤ 2 δ ^ 2 ≤ δ` whenever `0 < δ ≤ 1 / 2`. -/
theorem hoeffding_sample_complexity_of_le_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {R m t δ : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N, AEMeasurable (X i) μ)
    (hbound : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂μ = m)
    (hN_ge : R ^ 2 * Real.log (1 / δ) / t ^ 2 ≤ (N : ℝ)) :
    μ.real {ω | t ≤ |empiricalMean X ω - m|} ≤ δ := by
  have h1 := hoeffding_mean_abs_ge_le hN hR ht hindep hmeas hbound hmean
  have hexp_le : -(2 * (N : ℝ) * t ^ 2 / R ^ 2) ≤ Real.log (δ ^ 2) := by
    have hlog_eq : Real.log (δ ^ 2) = -2 * Real.log (1 / δ) := by
      rw [Real.log_pow, Nat.cast_ofNat, one_div, Real.log_inv]
      ring
    rw [hlog_eq]
    have hmul : R ^ 2 * Real.log (1 / δ) ≤ (N : ℝ) * t ^ 2 := (div_le_iff₀ (by positivity)).mp hN_ge
    have hdiv : Real.log (1 / δ) ≤ (N : ℝ) * t ^ 2 / R ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h2 : 2 * (N : ℝ) * t ^ 2 / R ^ 2 = 2 * ((N : ℝ) * t ^ 2 / R ^ 2) := by ring
    linarith
  have h2 : 2 * Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2)) ≤ 2 * δ ^ 2 := by
    calc
      2 * Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2))
          ≤ 2 * Real.exp (Real.log (δ ^ 2)) := by gcongr
      _ = 2 * δ ^ 2 := by rw [Real.exp_log (by positivity)]
  have h3 : 2 * δ ^ 2 ≤ δ := by nlinarith
  exact h1.trans (h2.trans h3)

/-- **Repaired Appendix Lemma 2b (sharp Hoeffding sample complexity, all `δ > 0`)**:
For every `t > 0` and `δ > 0`, if `N ≥ R ^ 2 * log (2 / δ) / (2 * t ^ 2)`, then
`P(|X̄ - m| ≥ t) ≤ δ`. -/
theorem hoeffding_sample_complexity_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {R m t δ : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hδ : 0 < δ)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N, AEMeasurable (X i) μ)
    (hbound : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂μ = m)
    (hN_ge : R ^ 2 * Real.log (2 / δ) / (2 * t ^ 2) ≤ (N : ℝ)) :
    μ.real {ω | t ≤ |empiricalMean X ω - m|} ≤ δ := by
  have h1 := hoeffding_mean_abs_ge_le hN hR ht hindep hmeas hbound hmean
  have hexp_le : -(2 * (N : ℝ) * t ^ 2 / R ^ 2) ≤ Real.log (δ / 2) := by
    have hlog_eq : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_eq]
    have hmul : R ^ 2 * Real.log (2 / δ) ≤ (N : ℝ) * (2 * t ^ 2) :=
      (div_le_iff₀ (by positivity)).mp hN_ge
    have hdiv : Real.log (2 / δ) ≤ 2 * (N : ℝ) * t ^ 2 / R ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  calc
    μ.real {ω | t ≤ |empiricalMean X ω - m|}
        ≤ 2 * Real.exp (-(2 * (N : ℝ) * t ^ 2 / R ^ 2)) := h1
    _ ≤ 2 * Real.exp (Real.log (δ / 2)) := by gcongr
    _ = 2 * (δ / 2) := by rw [Real.exp_log (by positivity)]
    _ = δ := by ring

/-- **Counterexample to literal Appendix Lemma 3 (`main.tex:422–432`)**:
The literal inequality `P(m ∈ [X̄ - c, X̄ + c]) ≤ δ` in `main.tex:430` inverts set membership
(`∈` for `∉`). For `N = 1`, `R = 1`, `δ = 1/2`, `c = 1`, and `X₀ ~ Bernoulli(1/2)`, we have
`c ≥ R * sqrt (log (2 / δ) / (2 * N))` yet `P(m ∈ [X̄ - c, X̄ + c]) = 1 > 1/2 = δ`. -/
theorem hoeffding_confidence_interval_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (N : ℕ) (R m c δ : ℝ) (X : Fin N → Ω → ℝ),
      0 < N ∧ 0 < R ∧ 0 < δ ∧ δ < 1 ∧
      iIndepFun X μ ∧
      (∀ i, AEMeasurable (X i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R) ∧
      (∀ i, ∫ ω, X i ω ∂μ = m) ∧
      R * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ))) ≤ c ∧
      δ < μ.real {ω | m ∈ Set.Icc (empiricalMean X ω - c) (empiricalMean X ω + c)} := by
  refine ⟨Bool, inferInstance, fairBoolMeasure, isProbabilityMeasure_fairBoolMeasure,
    1, 1, 1 / 2, 1, 1 / 2, fun _ b ↦ if b then (1 : ℝ) else 0, ?_⟩
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_fin_one _
  · intro _; exact (Measurable.of_discrete).aemeasurable
  · intro _
    filter_upwards with b
    cases b <;> norm_num
  · intro _
    exact integral_fairBool_indicator
  · have h4 : (2 : ℝ) / (1 / 2 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hle : ((2 : ℕ) : ℝ) * Real.log 2 / (2 * ((1 : ℕ) : ℝ)) ≤ 1 := by
      norm_num
      linarith
    simpa [one_mul] using Real.sqrt_le_one.mpr hle
  · have hset : {b : Bool | (1 / 2 : ℝ) ∈ Set.Icc
        (empiricalMean (fun (_ : Fin 1) b ↦ if b then (1 : ℝ) else 0) b - 1)
        (empiricalMean (fun (_ : Fin 1) b ↦ if b then (1 : ℝ) else 0) b + 1)} = Set.univ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_univ, iff_true, empiricalMean,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, div_one]
      cases b <;> norm_num
    rw [hset, probReal_univ]
    norm_num

/-- **Repaired Appendix Lemma 3 (`main.tex:422–435`)**:
For any `δ > 0`, if `c ≥ R * sqrt (log (2 / δ) / (2 * N))`, then the probability that the true
mean `m` lies outside `[X̄ - c, X̄ + c]` is at most `δ`. -/
theorem hoeffding_confidence_interval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {R m c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N, AEMeasurable (X i) μ)
    (hbound : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂μ = m)
    (hc : R * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ))) ≤ c) :
    μ.real {ω | m ∉ Set.Icc (empiricalMean X ω - c) (empiricalMean X ω + c)} ≤ δ := by
  by_cases hδ2 : 2 ≤ δ
  · exact (measureReal_le_one (μ := μ)).trans (by linarith)
  · push Not at hδ2
    have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ]; exact hδ2)
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
    have hc_sq : R ^ 2 * (Real.log (2 / δ) / (2 * (N : ℝ))) ≤ c ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hc 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    have hN_ge : R ^ 2 * Real.log (2 / δ) / (2 * c ^ 2) ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hrew : Real.log (2 / δ) * R ^ 2 / (2 * (N : ℝ)) ≤ c ^ 2 := by
        linarith [show R ^ 2 * (Real.log (2 / δ) / (2 * (N : ℝ))) =
          Real.log (2 / δ) * R ^ 2 / (2 * (N : ℝ)) by ring]
      have hmul := (div_le_iff₀ (by positivity)).mp hrew
      linarith
    have hsub : {ω | m ∉ Set.Icc (empiricalMean X ω - c) (empiricalMean X ω + c)} ⊆
        {ω | c ≤ |empiricalMean X ω - m|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hω ⊢
      rcases hω with hlt | hgt
      · exact le_of_lt (lt_abs.mpr (Or.inl (by linarith)))
      · exact le_of_lt (lt_abs.mpr (Or.inr (by linarith)))
    exact (measureReal_mono hsub).trans
      (hoeffding_sample_complexity_sharp hN hR hc_pos hδ hindep hmeas hbound hmean hN_ge)

/-! ## Appendix Lemma 4 (`\label{lem:logx_over_x}`, `main.tex:437–452`) -/

/-- `t ↦ Real.log t / t` is antitone on `[e, ∞)`. -/
theorem antitoneOn_log_div_self :
    AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici (Real.exp 1)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · refine ContinuousOn.div
      (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht))
      continuousOn_id fun t ht ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht)
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (interior_subset ht)
    exact ((Real.differentiableAt_log ht_pos.ne').div
      differentiableAt_id ht_pos.ne').differentiableWithinAt
  · intro t ht
    have ht_ge : Real.exp 1 ≤ t := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht_ge
    have hderiv : HasDerivAt (fun s : ℝ ↦ Real.log s / s) ((1 - Real.log t) / t ^ 2) t := by
      have h := (Real.hasDerivAt_log ht_pos.ne').fun_div (hasDerivAt_id t) ht_pos.ne'
      have hval : (t⁻¹ * t - Real.log t * 1) / t ^ 2 = (1 - Real.log t) / t ^ 2 := by
        field_simp
      simpa only [id_eq, hval] using h
    rw [hderiv.deriv]
    have hlog_ge : 1 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos 1) ht_ge
      rwa [Real.log_exp] at this
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)

/-- **Strengthened Appendix Lemma 4**: for all `a > 0` and `x > 0`, if
`x ≥ (2 / a) * log (2 / a)`, then `log x / x ≤ a`. -/
theorem log_div_le_of_pos_of_ge {x a : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hge : (2 / a) * Real.log (2 / a) ≤ x) :
    Real.log x / x ≤ a := by
  by_cases hae : Real.exp (-1) ≤ a
  · have hstep : Real.log (x / Real.exp 1) ≤ x / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
    rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at hstep
    have hlogx : Real.log x ≤ x * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      linarith
    exact ((div_le_iff₀ hx).mpr (by linarith)).trans hae
  · push Not at hae
    have h2a_gt : Real.exp 1 < 2 / a := by
      rw [lt_div_iff₀ ha]
      have h1 : a * Real.exp 1 < 1 := by
        have hmul := mul_lt_mul_of_pos_right hae (Real.exp_pos 1)
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hL_gt : 1 < Real.log (2 / a) := by
      have h := Real.log_lt_log (Real.exp_pos 1) h2a_gt
      rwa [Real.log_exp] at h
    set L : ℝ := Real.log (2 / a)
    set u : ℝ := (2 / a) * L
    have hu_ge : Real.exp 1 ≤ u := by
      have : Real.exp 1 * 1 ≤ (2 / a) * L :=
        mul_le_mul h2a_gt.le hL_gt.le zero_le_one (by positivity)
      linarith
    have hmono : Real.log x / x ≤ Real.log u / u :=
      antitoneOn_log_div_self hu_ge (hu_ge.trans hge) hge
    have hlog_u : Real.log u ≤ 2 * L := by
      have hu_eq : Real.log u = L + Real.log L := by
        rw [Real.log_mul (by positivity) (by positivity)]
      have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have hu_pos : 0 < u := by positivity
    have hbound : Real.log u / u ≤ a := by
      rw [div_le_iff₀ hu_pos]
      have hprod : a * u = 2 * L := by
        simp only [u]
        field_simp
      linarith
    exact hmono.trans hbound

/-- **Appendix Lemma 4 (`\label{lem:logx_over_x}`, `main.tex:437–452`)**:
Suppose `x ∈ ℝ`, `x ≥ 2`, and `a > 0`. If `x ≥ (2 / a) * log (2 / a)`, then `log x / x ≤ a`. -/
theorem log_div_le_of_ge {x a : ℝ} (ha : 0 < a) (hx : 2 ≤ x)
    (hge : (2 / a) * Real.log (2 / a) ≤ x) :
    Real.log x / x ≤ a :=
  log_div_le_of_pos_of_ge ha (by linarith) hge

/-! ## Section 6 ("Other Noisy Model", `main.tex:359`) -/

/-- **Section 6 ("Other Noisy Model", `main.tex:359`)**:
If noisy value evaluations `X` of `f (insert u S)` and `Y` of `f S` are independent and each
centered evaluation is `c`-sub-Gaussian, then `X - Y` has mean `marginalGain f S u` and its
centering is `(2 * c)`-sub-Gaussian. -/
theorem subGaussian_marginalGain_of_indep_noisy_eval {α Ω : Type*} [DecidableEq α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Finset α → ℝ} {S : Finset α} {u : α} {c : ℝ≥0}
    {X Y : Ω → ℝ} (hindep : IndepFun X Y μ)
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - f (insert u S)) c μ)
    (hY : HasSubgaussianMGF (fun ω ↦ Y ω - f S) c μ)
    (hEX : ∫ ω, X ω ∂μ = f (insert u S)) (hEY : ∫ ω, Y ω ∂μ = f S) :
    (∫ ω, (X ω - Y ω) ∂μ = marginalGain f S u) ∧
      HasSubgaussianMGF (fun ω ↦ (X ω - Y ω) - marginalGain f S u) (2 * c) μ := by
  have hXint : Integrable X μ := by
    have h := hX.integrable.add (integrable_const (f (insert u S)))
    have heq : (fun ω ↦ (X ω - f (insert u S)) + f (insert u S)) = X := by
      funext ω; ring
    rwa [← heq]
  have hYint : Integrable Y μ := by
    have h := hY.integrable.add (integrable_const (f S))
    have heq : (fun ω ↦ (Y ω - f S) + f S) = Y := by
      funext ω; ring
    rwa [← heq]
  constructor
  · rw [integral_sub hXint hYint, hEX, hEY, marginalGain]
  · have hindep' : IndepFun (fun ω ↦ X ω - f (insert u S)) (fun ω ↦ Y ω - f S) μ :=
      hindep.comp (measurable_sub_const (f (insert u S))) (measurable_sub_const (f S))
    have hsub := hX.sub_of_indepFun hY hindep'
    have heq : (fun ω ↦ (X ω - f (insert u S)) - (Y ω - f S)) =
        (fun ω ↦ (X ω - Y ω) - marginalGain f S u) := by
      funext ω
      simp only [marginalGain]
      ring
    rw [heq, ← two_mul] at hsub
    exact hsub

/-! ## Restated Appendix Lemmas: singleton estimation and fixed-size clean event -/

/-- The outer-iteration complexity factor `h(α) = log (κ / α) / α` (`main.tex:401`). -/
noncomputable def hAlpha (κ : ℕ) (α : ℝ) : ℝ :=
  Real.log ((κ : ℝ) / α) / α

/-- Monotonicity comparison against `hAlpha` when the denominator `b` satisfies `α ≤ b`. -/
theorem log_div_le_hAlpha {κ : ℕ} {α b : ℝ} (hκ : 0 < κ) (hα0 : 0 < α) (hα1 : α < 1)
    (hb : α ≤ b) :
    Real.log ((κ : ℝ) / α) / b ≤ hAlpha κ α := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hlog_nonneg : 0 ≤ Real.log ((κ : ℝ) / α) :=
    Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  exact div_le_div_of_nonneg_left hlog_nonneg hα0 hb

/-- Comparison `log (κ / α) / b + 1 ≤ hAlpha κ α` when `b > 0`, `log (κ / α) ≥ 3`, and
`1 / α - 1 / b ≥ 1 / 3`. -/
theorem log_div_add_one_le_hAlpha {κ : ℕ} {α b : ℝ}
    (hlog : 3 ≤ Real.log ((κ : ℝ) / α)) (hgap : 1 / 3 ≤ 1 / α - 1 / b) :
    Real.log ((κ : ℝ) / α) / b + 1 ≤ hAlpha κ α := by
  have hdiff : Real.log ((κ : ℝ) / α) / α - Real.log ((κ : ℝ) / α) / b =
      Real.log ((κ : ℝ) / α) * (1 / α - 1 / b) := by ring
  have h1 : 1 ≤ Real.log ((κ : ℝ) / α) / α - Real.log ((κ : ℝ) / α) / b := by
    rw [hdiff]; nlinarith
  simp only [hAlpha]
  linarith

/-- **Restated Lemma `\ref{lem:approx_max_singleton}` (`main.tex:370–394`)**:
Given a nonempty finite universe `U` of size `n = U.card` and noisy empirical singleton estimates
`fHat s ω` of `f {s}` each formed from `N₁` independent `[0, R]` samples with
`N₁ ≥ R ^ 2 * log (6 * n / δ) / (2 * ε ^ 2)`, the maximum estimate `d ω = sup' U (fHat · ω)`
satisfies `max_{s ∈ U} f {s} - ε ≤ d ω ≤ max_{s ∈ U} f {s} + ε` with probability at least
`1 - δ / 3`. -/
theorem approx_max_singleton_prob {α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Finset α} (hU : U.Nonempty) {f : Finset α → ℝ}
    {N₁ : ℕ} (hN₁ : 0 < N₁) {R ε δ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ)
    {Y : α → Fin N₁ → Ω → ℝ}
    (hindep : ∀ s ∈ U, iIndepFun (Y s) μ)
    (hmeas : ∀ s ∈ U, ∀ i : Fin N₁, AEMeasurable (Y s i) μ)
    (hbound : ∀ s ∈ U, ∀ i : Fin N₁, ∀ᵐ ω ∂μ, Y s i ω ∈ Set.Icc 0 R)
    (hmean : ∀ s ∈ U, ∀ i : Fin N₁, ∫ ω, Y s i ω ∂μ = f {s})
    (hN₁_ge : R ^ 2 * Real.log (6 * (U.card : ℝ) / δ) / (2 * ε ^ 2) ≤ (N₁ : ℝ)) :
    μ.real {ω | ¬ (U.sup' hU (fun s ↦ f {s}) - ε ≤
        U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ∧
        U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ≤
        U.sup' hU (fun s ↦ f {s}) + ε)} ≤ δ / 3 := by
  have hn_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hbad_sub :
      {ω | ¬ (U.sup' hU (fun s ↦ f {s}) - ε ≤
          U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ∧
          U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ≤
          U.sup' hU (fun s ↦ f {s}) + ε)} ⊆
      ⋃ s ∈ U, {ω | ε ≤ |empiricalMean (Y s) ω - f {s}|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have h_all : ∀ s ∈ U, f {s} - ε ≤ empiricalMean (Y s) ω ∧
        empiricalMean (Y s) ω ≤ f {s} + ε := fun s hs ↦ by
      have habs := (hnot s hs).le
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hlow : U.sup' hU (fun s ↦ f {s}) - ε ≤ U.sup' hU (fun s ↦ empiricalMean (Y s) ω) := by
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le hU _ fun s hs ↦ ?_
      have h1 := (h_all s hs).1
      have h2 := Finset.le_sup' (f := fun s ↦ empiricalMean (Y s) ω) hs
      linarith
    have hhigh : U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ≤ U.sup' hU (fun s ↦ f {s}) + ε := by
      refine Finset.sup'_le hU _ fun s hs ↦ ?_
      have h1 := (h_all s hs).2
      have h2 := Finset.le_sup' (f := fun s ↦ f {s}) hs
      linarith
    exact hω ⟨hlow, hhigh⟩
  have hsingle : ∀ s ∈ U, μ.real {ω | ε ≤ |empiricalMean (Y s) ω - f {s}|} ≤
      δ / (3 * (U.card : ℝ)) := by
    intro s hs
    have hdiv_eq : 2 / (δ / (3 * (U.card : ℝ))) = 6 * (U.card : ℝ) / δ := by
      field_simp
      ring
    refine hoeffding_sample_complexity_sharp hN₁ hR hε (by positivity)
      (hindep s hs) (hmeas s hs) (hbound s hs) (hmean s hs) ?_
    rwa [hdiv_eq]
  calc
    μ.real {ω | ¬ (U.sup' hU (fun s ↦ f {s}) - ε ≤
        U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ∧
        U.sup' hU (fun s ↦ empiricalMean (Y s) ω) ≤
        U.sup' hU (fun s ↦ f {s}) + ε)}
        ≤ μ.real (⋃ s ∈ U, {ω | ε ≤ |empiricalMean (Y s) ω - f {s}|}) :=
          measureReal_mono hbad_sub (measure_ne_top μ _)
    _ ≤ ∑ s ∈ U, μ.real {ω | ε ≤ |empiricalMean (Y s) ω - f {s}|} :=
          measureReal_biUnion_finset_le U _
    _ ≤ ∑ _s ∈ U, (δ / (3 * (U.card : ℝ))) := Finset.sum_le_sum hsingle
    _ = (U.card : ℝ) * (δ / (3 * (U.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = δ / 3 := by field_simp

/-- **Restated Lemma `\ref{lem:clean_event_fixed_size}` (`main.tex:396–409`)**:
For any finite family of `M` marginal gain evaluations with `(M : ℝ) ≤ n * h(α)` (`0 < n`,
`0 < h(α)`) and `N₂ ≥ R ^ 2 * log (6 * n * h(α) / δ) / (2 * ε ^ 2)` independent `[0, R]` samples
per evaluation, all `M` empirical averages lie within `ε` of their means outside an event of
probability at most `δ / 3`. -/
theorem clean_event_fixed_size_prob {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n κ : ℕ} (hn : 0 < n) {α R ε δ : ℝ} (hh : 0 < hAlpha κ α)
    (hcard : (Fintype.card ι : ℝ) ≤ (n : ℝ) * hAlpha κ α)
    {N₂ : ℕ} (hN₂ : 0 < N₂) (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ)
    {target : ι → ℝ} {Z : ι → Fin N₂ → Ω → ℝ}
    (hindep : ∀ q : ι, iIndepFun (Z q) μ)
    (hmeas : ∀ q : ι, ∀ i : Fin N₂, AEMeasurable (Z q i) μ)
    (hbound : ∀ q : ι, ∀ i : Fin N₂, ∀ᵐ ω ∂μ, Z q i ω ∈ Set.Icc 0 R)
    (hmean : ∀ q : ι, ∀ i : Fin N₂, ∫ ω, Z q i ω ∂μ = target q)
    (hN₂_ge : R ^ 2 * Real.log (6 * (n : ℝ) * hAlpha κ α / δ) / (2 * ε ^ 2) ≤ (N₂ : ℝ)) :
    μ.real {ω | ¬ ∀ q : ι, |empiricalMean (Z q) ω - target q| ≤ ε} ≤ δ / 3 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbad_sub : {ω | ¬ ∀ q : ι, |empiricalMean (Z q) ω - target q| ≤ ε} ⊆
      ⋃ q ∈ (Finset.univ : Finset ι), {ω | ε ≤ |empiricalMean (Z q) ω - target q|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨q, hq⟩
    exact Set.mem_biUnion (Finset.mem_univ q) hq.le
  have hsingle : ∀ q : ι, μ.real {ω | ε ≤ |empiricalMean (Z q) ω - target q|} ≤
      δ / (3 * ((n : ℝ) * hAlpha κ α)) := by
    intro q
    have hdiv_eq : 2 / (δ / (3 * ((n : ℝ) * hAlpha κ α))) = 6 * (n : ℝ) * hAlpha κ α / δ := by
      field_simp
      ring
    refine hoeffding_sample_complexity_sharp hN₂ hR hε (by positivity)
      (hindep q) (hmeas q) (hbound q) (hmean q) ?_
    rwa [hdiv_eq]
  calc
    μ.real {ω | ¬ ∀ q : ι, |empiricalMean (Z q) ω - target q| ≤ ε}
        ≤ μ.real (⋃ q ∈ (Finset.univ : Finset ι),
            {ω | ε ≤ |empiricalMean (Z q) ω - target q|}) :=
          measureReal_mono hbad_sub (measure_ne_top μ _)
    _ ≤ ∑ q ∈ (Finset.univ : Finset ι), μ.real {ω | ε ≤ |empiricalMean (Z q) ω - target q|} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (Finset.univ : Finset ι), (δ / (3 * ((n : ℝ) * hAlpha κ α))) :=
          Finset.sum_le_sum fun q _ ↦ hsingle q
    _ = (Fintype.card ι : ℝ) * (δ / (3 * ((n : ℝ) * hAlpha κ α))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((n : ℝ) * hAlpha κ α) * (δ / (3 * ((n : ℝ) * hAlpha κ α))) := by
          gcongr
    _ = δ / 3 := by field_simp

/-! ## Anytime Hoeffding confidence radius and sample-complexity inversion -/

/-- Elementary telescoping bound: `∑_{k=0}^{N-1} 1 / (2 (k + 1)^2) ≤ 1`. -/
theorem sum_inv_two_mul_sq_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
    intro k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
        1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
      field_simp
      push_cast
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hk_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    nlinarith
  have htele : ∑ k ∈ Finset.range N,
      ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 1 - 1 / ((N + 1 : ℕ) : ℝ) := htele
    _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
          linarith

/-- The anytime Hoeffding confidence radius
`C_t = R * sqrt (log (12 * M * t ^ 2 / δ) / (2 * t))` for `M` total call slots and failure
parameter `δ` (`main.tex:95, 322, 348`). -/
noncomputable def anytimeConfidenceRadius (R δ : ℝ) (M t : ℕ) : ℝ :=
  R * Real.sqrt (Real.log (12 * (M : ℝ) * ((t : ℝ) ^ 2) / δ) / (2 * (t : ℝ)))

/-- Equivalent single-log form of `anytimeConfidenceRadius`:
`C_t ^ 2 = R ^ 2 * log (2 * t * sqrt (3 * M / δ)) / t`. -/
theorem anytimeConfidenceRadius_sq (R δ : ℝ) {M t : ℕ} (hR : 0 < R) (hδ : 0 < δ)
    (hM : 0 < M) (ht : 0 < t) (hδ1 : δ ≤ 1) :
    (anytimeConfidenceRadius R δ M t) ^ 2 =
      R ^ 2 * Real.log (2 * (t : ℝ) * Real.sqrt (3 * (M : ℝ) / δ)) / (t : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h12 : 1 ≤ 12 * (M : ℝ) * ((t : ℝ) ^ 2) / δ := by
    rw [le_div_iff₀ hδ]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (12 * (M : ℝ) * ((t : ℝ) ^ 2) / δ) := Real.log_nonneg h12
  simp only [anytimeConfidenceRadius, mul_pow]
  rw [Real.sq_sqrt (by positivity)]
  have hsq : (2 * (t : ℝ) * Real.sqrt (3 * (M : ℝ) / δ)) ^ 2 =
      12 * (M : ℝ) * ((t : ℝ) ^ 2) / δ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← hsq, Real.log_pow]
  push_cast
  field_simp

/-- Single-slot anytime Hoeffding bound: for a stream `X : Fin N₂ → Ω → ℝ` of independent `[0, R]`
samples with mean `m`, the probability that any prefix average `t ∈ {1, …, N₂}` deviates from `m`
by at least `anytimeConfidenceRadius R δ M t` is at most `δ / (3 * M)`. -/
theorem hoeffding_anytime_slot_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N₂ M : ℕ} (hM : 0 < M) {R m δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X : Fin N₂ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i : Fin N₂, AEMeasurable (X i) μ)
    (hbound : ∀ i : Fin N₂, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 R)
    (hmean : ∀ i : Fin N₂, ∫ ω, X i ω ∂μ = m) :
    μ.real {ω | ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ N₂),
        anytimeConfidenceRadius R δ M t ≤ |prefixMean X t htN ω - m|} ≤
      δ / (3 * (M : ℝ)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let bad : ℕ → Set Ω := fun k ↦
    if hk : k + 1 ≤ N₂ then
      {ω | anytimeConfidenceRadius R δ M (k + 1) ≤ |prefixMean X (k + 1) hk ω - m|}
    else ∅
  have hsub :
      {ω | ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ N₂),
          anytimeConfidenceRadius R δ M t ≤ |prefixMean X t htN ω - m|} ⊆
      ⋃ k ∈ Finset.range N₂, bad k := by
    intro ω ⟨t, ht0, htN, hge⟩
    have hmem : t - 1 ∈ Finset.range N₂ := Finset.mem_range.mpr (by omega)
    refine Set.mem_biUnion hmem ?_
    have hteq : t - 1 + 1 = t := Nat.sub_add_cancel ht0
    simp only [bad, hteq, htN, ↓reduceDIte, Set.mem_ofPred_eq]
    exact hge
  have hterm : ∀ k ∈ Finset.range N₂,
      μ.real (bad k) ≤ (δ / (3 * (M : ℝ))) * (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k hk
    have hkN : k + 1 ≤ N₂ := Finset.mem_range.mp hk
    simp only [bad, hkN, ↓reduceDIte]
    let Xk : Fin (k + 1) → Ω → ℝ := fun i ↦ X ⟨i.1, Nat.lt_of_lt_of_le i.2 hkN⟩
    have hinj : Function.Injective
        (fun i : Fin (k + 1) ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hkN⟩ : Fin N₂)) := by
      intro a b hab
      exact Fin.ext (Fin.mk.inj hab)
    have hindep_k : iIndepFun Xk μ := hindep.precomp hinj
    have harg_gt : 1 < 12 * (M : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2) / δ := by
      rw [one_lt_div hδ]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hC_pos : 0 < anytimeConfidenceRadius R δ M (k + 1) := by
      refine mul_pos hR (Real.sqrt_pos.mpr ?_)
      exact div_pos (Real.log_pos harg_gt) (by positivity)
    have hhoeff := hoeffding_mean_abs_ge_le (Nat.succ_pos k) hR hC_pos hindep_k
      (fun i ↦ hmeas _) (fun i ↦ hbound _) (fun i ↦ hmean _)
    have hexp_eq :
        2 * ((k + 1 : ℕ) : ℝ) * (anytimeConfidenceRadius R δ M (k + 1)) ^ 2 / R ^ 2 =
          Real.log (12 * (M : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2) / δ) := by
      simp only [anytimeConfidenceRadius, mul_pow]
      rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg harg_gt.le) (by positivity))]
      field_simp
    have hmean_eq : ∀ ω, prefixMean X (k + 1) hkN ω = empiricalMean Xk ω := fun _ ↦ rfl
    simp_rw [hmean_eq]
    refine hhoeff.trans_eq ?_
    rw [hexp_eq, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one harg_gt)]
    field_simp
    ring
  calc
    μ.real {ω | ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ N₂),
        anytimeConfidenceRadius R δ M t ≤ |prefixMean X t htN ω - m|}
        ≤ μ.real (⋃ k ∈ Finset.range N₂, bad k) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.range N₂, μ.real (bad k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N₂,
          (δ / (3 * (M : ℝ))) * (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
    _ = (δ / (3 * (M : ℝ))) * ∑ k ∈ Finset.range N₂, (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]
    _ ≤ (δ / (3 * (M : ℝ))) * 1 := by
          gcongr
          exact sum_inv_two_mul_sq_le_one N₂
    _ = δ / (3 * (M : ℝ)) := mul_one _

/-- Instance-dependent per-call sample complexity bound (`main.tex:322`):
`max 1 ⌈(2 R^2 / φ^2) * log (4 R^2 * sqrt (3 M / δ) / φ^2)⌉` where `φ = |Δf(S, u) - w| / 2`. -/
noncomputable def instSampleBound (R δ : ℝ) (M : ℕ) (φ : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * R ^ 2 / φ ^ 2 *
    Real.log (4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2)))

/-- `instSampleBound` is always at least `1`. -/
theorem one_le_instSampleBound (R δ : ℝ) (M : ℕ) (φ : ℝ) :
    1 ≤ instSampleBound R δ M φ :=
  le_max_left _ _

/-- `anytimeConfidenceRadius` is strictly positive for `R > 0`, `δ ∈ (0, 1]`, `M ≥ 1`, `t ≥ 1`. -/
theorem anytimeConfidenceRadius_pos {R δ : ℝ} {M t : ℕ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 < M) (ht : 0 < t) :
    0 < anytimeConfidenceRadius R δ M t := by
  have harg : 1 < 12 * (M : ℝ) * ((t : ℝ) ^ 2) / δ := by
    rw [one_lt_div hδ]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  exact mul_pos hR (Real.sqrt_pos.mpr (div_pos (Real.log_pos harg) (by positivity)))

/-- **Inversion of `anytimeConfidenceRadius` via Lemma 4 (`lem:logx_over_x`)**:
Whenever `t ≥ instSampleBound R δ M φ` (`φ > 0`, `M ≥ 1`, `δ ∈ (0, 1]`), the anytime confidence
radius satisfies `anytimeConfidenceRadius R δ M t ≤ φ`, matching the exact expression in
`main.tex:322`. -/
theorem anytimeConfidenceRadius_le_of_ge {R δ φ : ℝ} {M t : ℕ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 < M) (hφ : 0 < φ)
    (ht : instSampleBound R δ M φ ≤ t) :
    anytimeConfidenceRadius R δ M t ≤ φ := by
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := ht1
  have ht_ceil : 2 * R ^ 2 / φ ^ 2 *
      Real.log (4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2) ≤ (t : ℝ) := by
    have h1 : Nat.ceil (2 * R ^ 2 / φ ^ 2 *
        Real.log (4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2)) ≤ t :=
      le_trans (le_max_right _ _) ht
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set c : ℝ := 2 * Real.sqrt (3 * (M : ℝ) / δ)
  have hc_ge_two : 2 ≤ c := by
    have h3 : 1 ≤ 3 * (M : ℝ) / δ := by
      rw [le_div_iff₀ hδ]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hsq : 1 ≤ Real.sqrt (3 * (M : ℝ) / δ) := by
      simpa using Real.sqrt_le_sqrt h3
    simp only [c]
    linarith
  have hc_pos : 0 < c := by linarith
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hct_ge_two : 2 ≤ c * (t : ℝ) := by nlinarith
  set a : ℝ := φ ^ 2 / (R ^ 2 * c)
  have ha_pos : 0 < a := by positivity
  have h2a_eq : 2 / a = 4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2 := by
    simp only [a, c]
    field_simp
    ring
  have hge_x : (2 / a) * Real.log (2 / a) ≤ c * (t : ℝ) := by
    rw [h2a_eq]
    have hmul := mul_le_mul_of_nonneg_left ht_ceil hc_pos.le
    calc
      4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2 *
          Real.log (4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2)
          = c * (2 * R ^ 2 / φ ^ 2 *
              Real.log (4 * R ^ 2 * Real.sqrt (3 * (M : ℝ) / δ) / φ ^ 2)) := by
            simp only [c]; ring
      _ ≤ c * (t : ℝ) := hmul
  have hlem4 := log_div_le_of_ge ha_pos hct_ge_two hge_x
  have hC_sq : (anytimeConfidenceRadius R δ M t) ^ 2 ≤ φ ^ 2 := by
    rw [anytimeConfidenceRadius_sq R δ hR hδ hM ht0 hδ1]
    have hct_eq : 2 * (t : ℝ) * Real.sqrt (3 * (M : ℝ) / δ) = c * (t : ℝ) := by
      simp only [c]; ring
    rw [hct_eq]
    have h1 : Real.log (c * (t : ℝ)) / (t : ℝ) ≤ φ ^ 2 / R ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlem4 hc_pos.le
      have hlhs : c * (Real.log (c * (t : ℝ)) / (c * (t : ℝ))) =
          Real.log (c * (t : ℝ)) / (t : ℝ) := by
        field_simp
      have hrhs : c * a = φ ^ 2 / R ^ 2 := by
        simp only [a]
        field_simp
      linarith
    have hmulR := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    have h2 : R ^ 2 * (Real.log (c * (t : ℝ)) / (t : ℝ)) =
        R ^ 2 * Real.log (c * (t : ℝ)) / (t : ℝ) := by ring
    have h3 : R ^ 2 * (φ ^ 2 / R ^ 2) = φ ^ 2 := by field_simp
    linarith
  have hC_nonneg : 0 ≤ anytimeConfidenceRadius R δ M t := by
    simp only [anytimeConfidenceRadius]
    positivity
  nlinarith [sq_nonneg (φ - anytimeConfidenceRadius R δ M t)]

end Papers.arxiv_2312_00155
