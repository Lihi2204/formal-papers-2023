module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09940.CatastropheChain
public import Papers.arxiv_2307_09940.PoissonLimitPowerLaw
public import Papers.arxiv_2307_09940.PopulationSize

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2307.09940`

This module formalizes compiling counterexamples on genuine population-model carriers for the
compiled-source discrepancies documented in `README.md#formalization-notes` against
`main.tex` (`arXiv:2307.09940`):

1. `ne_distrib_aliveSet_reversedAliveSet_two` (`main.tex` lines 67 and 184): at $n = 2$,
   $A_2$ and $\tilde{A}_2$ do not have the same distribution as point measures (whereas
   `ageAliveSet` $\hat{A}_n$ and total cardinality $|A_n|$ do).
2. `not_tendstoInMeasure_aliveSet_card_div_mul_log` (`main.tex` lines 122, 127, 133, 134):
   in Theorem 2 with $C \sim \mathrm{Unif}(0, a)$ ($a = 1/2$), $|A_n| / (a \ln n)$ does not
   converge in probability to $1$ (it converges in probability to $1 / a^2 = 4$; the correct
   normalization is $(1 / a) \ln n$).
3. `not_self_referential_binomial_succ` (`main.tex` lines 143–145): under $Z \equiv 1$ and
   $c = 1/2$, no probability space and random variable $B$ can realize the self-referential law
   $B \mid X \sim \mathrm{Binomial}(X, 1 - c)$ with $X = B + 1$, at $n = 1$ deterministic
   $B_0 = 0$ cannot follow $\mathrm{Binomial}(1, 1/2)$, and no probability measure $Q$ on
   $\mathbb{N}$ satisfies $Q\{k\} = \mathrm{Binomial}(k + 1, 1/2)\{k\}$ for all $k$.
4. `not_tendsto_powerLaw_rect_expected_count_inv_sub_exp` (`main.tex` line 306): with
   $C \sim \mathrm{Beta}(1 - \alpha, 1)$ at $\alpha = 1/2$ and un-repaired exponent
   $\beta = 1 / (1 - \alpha) = 2$, the expected rectangle count over $[1, 2] \times (1/L,
   1/L + 1/L^2)$ converges to $0$, strictly below the stated limiting intensity integral.
5. `tendsto_uniform_laplace_rects_ne_unsigned` (`main.tex` lines 265 and 287): on a rectangle of
   positive intensity $\lambda > 0$ with $t = 1$, the Laplace transform converges to
   $\exp(-(1 - e^{-1})\lambda) < 1$ rather than the unsigned $\exp(+(1 - e^{-1})\lambda) > 1$.

## Main declarations

* `Papers.arxiv_2307_09940.ne_distrib_aliveSet_reversedAliveSet_two`
* `Papers.arxiv_2307_09940.not_tendstoInMeasure_aliveSet_card_div_mul_log`
* `Papers.arxiv_2307_09940.not_self_referential_binomial_succ`
* `Papers.arxiv_2307_09940.not_tendsto_powerLaw_rect_expected_count_inv_sub_exp`
* `Papers.arxiv_2307_09940.tendsto_uniform_laplace_rects_ne_unsigned`
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_09940

private lemma uniformMeasure_zero_half_Ioo :
    TauCeti.Probability.uniformMeasure 0 (1 / 2) (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc 0 (1 / 2) = Set.Ioc 0 (1 / 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, ⟨hx0, hx1⟩⟩⟩
  rw [hinter, Real.volume_Ioc]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma measurable_finsetPointMeasure_aliveSet {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k)) (n : ℕ) :
    Measurable (fun ω ↦ finsetPointMeasure (aliveSet c G n ω)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hev : (fun ω ↦ finsetPointMeasure (aliveSet c G n ω) S) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        if n - k ≤ G k ω then S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (k, c k ω) else 0 := by
    ext ω
    rw [finsetPointMeasure_aliveSet, measure_finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact Measure.dirac_apply' _ hS
    · simp
  rw [hev]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact Measurable.ite (measurableSet_Ici.preimage (hG k))
    ((measurable_const.indicator hS).comp (measurable_const.prodMk (hc k))) measurable_const

private lemma measurable_finsetPointMeasure_reversedAliveSet {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k)) (n : ℕ) :
    Measurable (fun ω ↦ finsetPointMeasure (reversedAliveSet c G n ω)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hev : (fun ω ↦ finsetPointMeasure (reversedAliveSet c G n ω) S) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        if k ≤ G k ω then S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (k, c k ω) else 0 := by
    ext ω
    rw [finsetPointMeasure_reversedAliveSet, measure_finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact Measure.dirac_apply' _ hS
    · simp
  rw [hev]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact Measurable.ite (measurableSet_Ici.preimage (hG k))
    ((measurable_const.indicator hS).comp (measurable_const.prodMk (hc k))) measurable_const

/-! ### Counterexample 1: $A_2 \not\stackrel{\mathrm{d}}{=} \tilde{A}_2$ (`main.tex` lines 67, 184)
-/

/-- Counterexample for `main.tex` lines 67 and 184: on `CanonicalOmega` with
$C \sim \mathrm{Unif}(0, 1/2)$, the point measures `finsetPointMeasure (aliveSet ... 2)` and
`finsetPointMeasure (reversedAliveSet ... 2)` do not have the same probability distribution
(distinguished on the set of point measures assigning mass $1$ to $\{0\} \times \mathbb{R}$:
under $A_2$ this event has probability $\mathbb{E}[1 - C] = 3/4 < 1$, whereas under $\tilde{A}_2$
it holds with probability $1$). -/
theorem ne_distrib_aliveSet_reversedAliveSet_two :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 2)
    let P : Measure CanonicalOmega := canonicalMeasure μ
    P.map (fun ω ↦ finsetPointMeasure (aliveSet canonicalMarker canonicalSurvival 2 ω)) ≠
      P.map (fun ω ↦
        finsetPointMeasure (reversedAliveSet canonicalMarker canonicalSurvival 2 ω)) := by
  intro μ P h_eq
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalMeasure μ
  let E : Set (ℕ × ℝ) := ({0} : Set ℕ) ×ˢ Set.univ
  have hE : MeasurableSet E := (measurableSet_singleton 0).prod MeasurableSet.univ
  let T : Set (Measure (ℕ × ℝ)) := {ν : Measure (ℕ × ℝ) | ν E = 1}
  have hT : MeasurableSet T :=
    (measurableSet_singleton 1).preimage (Measure.measurable_coe hE)
  have h_alive_meas : Measurable
      (fun ω ↦ finsetPointMeasure (aliveSet canonicalMarker canonicalSurvival 2 ω)) :=
    measurable_finsetPointMeasure_aliveSet measurable_canonicalMarker measurable_canonicalSurvival 2
  have h_rev_meas : Measurable
      (fun ω ↦ finsetPointMeasure (reversedAliveSet canonicalMarker canonicalSurvival 2 ω)) :=
    measurable_finsetPointMeasure_reversedAliveSet
      measurable_canonicalMarker measurable_canonicalSurvival 2
  have h_pre_eq : P ((fun ω ↦
        finsetPointMeasure (aliveSet canonicalMarker canonicalSurvival 2 ω)) ⁻¹' T) =
      P ((fun ω ↦
        finsetPointMeasure (reversedAliveSet canonicalMarker canonicalSurvival 2 ω)) ⁻¹' T) := by
    rw [← Measure.map_apply h_alive_meas hT, ← Measure.map_apply h_rev_meas hT, h_eq]
  have heval_alive : ∀ ω, finsetPointMeasure (aliveSet canonicalMarker canonicalSurvival 2 ω) E =
      if 2 ≤ canonicalSurvival 0 ω then 1 else 0 := fun ω ↦ by
    rw [finsetPointMeasure_aliveSet, measure_finsetSum_apply]
    have hsum : ∑ k ∈ Finset.range 3,
          (if 2 - k ≤ canonicalSurvival k ω then
            Measure.dirac (k, canonicalMarker k ω) else 0) E =
        (if 2 - 0 ≤ canonicalSurvival 0 ω then
          Measure.dirac (0, canonicalMarker 0 ω) else 0) E := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro k _ hk0
        split_ifs
        · rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem]
          simp [E, hk0]
        · simp
      · simp
    rw [hsum]
    split_ifs with h0
    · rw [Measure.dirac_apply' _ hE, Set.indicator_of_mem (by simp [E])]
      rfl
    · simp
  have heval_rev : ∀ ω,
      finsetPointMeasure (reversedAliveSet canonicalMarker canonicalSurvival 2 ω) E = 1 :=
    fun ω ↦ by
      rw [finsetPointMeasure_reversedAliveSet, measure_finsetSum_apply]
      have hsum : ∑ k ∈ Finset.range 3,
            (if k ≤ canonicalSurvival k ω then
              Measure.dirac (k, canonicalMarker k ω) else 0) E =
          (if 0 ≤ canonicalSurvival 0 ω then
            Measure.dirac (0, canonicalMarker 0 ω) else 0) E := by
        refine Finset.sum_eq_single 0 ?_ ?_
        · intro k _ hk0
          split_ifs
          · rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem]
            simp [E, hk0]
          · simp
        · simp
      have h0_ite :
          (if 0 ≤ canonicalSurvival 0 ω then
            Measure.dirac (0, canonicalMarker 0 ω) else 0) =
            Measure.dirac (0, canonicalMarker 0 ω) := by
        simp
      rw [hsum, h0_ite, Measure.dirac_apply' _ hE, Set.indicator_of_mem (by simp [E])]
      rfl
  have hpre_alive :
      (fun ω ↦ finsetPointMeasure (aliveSet canonicalMarker canonicalSurvival 2 ω)) ⁻¹' T =
        {ω | 2 ≤ canonicalSurvival 0 ω} := by
    ext ω
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, heval_alive]
    split_ifs <;> simp [*]
  have hpre_rev :
      (fun ω ↦ finsetPointMeasure (reversedAliveSet canonicalMarker canonicalSurvival 2 ω)) ⁻¹' T =
        Set.univ := by
    ext ω
    simp [T, heval_rev]
  rw [hpre_alive, hpre_rev, measure_univ] at h_pre_eq
  have hreal_prob : P.real {ω | 2 ≤ canonicalSurvival 0 ω} = 3 / 4 := by
    have hpair := hasLaw_pair (hasLaw_canonicalMarker μ) (hasCondDistrib_canonicalSurvival μ) 0
    have hprob_2 : P {ω | 2 ≤ canonicalSurvival 0 ω} =
        ∫⁻ x, ENNReal.ofReal (1 - x) ∂μ := by
      have hset : {ω | 2 ≤ canonicalSurvival 0 ω} =
          (fun ω ↦ (canonicalMarker 0 ω, canonicalSurvival 0 ω)) ⁻¹'
            (Set.univ ×ˢ {m : ℕ | 2 ≤ m}) := by
        ext ω; simp
      rw [hset, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable
          (MeasurableSet.univ.prod MeasurableSet.of_discrete),
        hpair.map_eq, Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.of_discrete,
        Measure.restrict_univ]
      refine lintegral_congr_ae ?_
      have hae : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff]
        change μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0
        rw [prob_compl_eq_one_sub measurableSet_Ioo, uniformMeasure_zero_half_Ioo, tsub_self]
      filter_upwards [hae] with x hx
      simpa using shiftedGeometricKernel_Ici_succ hx.1 hx.2.le 1
    rw [Measure.real_def, hprob_2]
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      change μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0
      rw [prob_compl_eq_one_sub measurableSet_Ioo, uniformMeasure_zero_half_Ioo, tsub_self]
    have hint_eval : ∫ x in (0 : ℝ)..(1 / 2), (1 - x) = 3 / 8 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
        convert h1.sub h2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable 0 (1 / 2))]
      norm_num
    rw [← integral_eq_lintegral_of_nonneg_ae
        (hae.mono fun x hx ↦ sub_nonneg.mpr hx.2.le)
        (Continuous.aestronglyMeasurable (by fun_prop)),
      TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero,
      smul_eq_mul, hint_eval]
    norm_num
  have hprob_real_one : P.real {ω | 2 ≤ canonicalSurvival 0 ω} = 1 := by
    rw [Measure.real_def, h_pre_eq, ENNReal.toReal_one]
  linarith

/-! ### Counterexample 2: Theorem 2 denominator $a \ln n$ vs $(1/a) \ln n$
(`main.tex` lines 122–134) -/

/-- Counterexample for `main.tex` lines 122, 127, 133, 134: on `CanonicalOmega` with
$C \sim \mathrm{Unif}(0, 1/2)$ ($a = 1/2$), the stated ratio $|A_n| / (a \ln n)$ converges in
probability to $1 / a^2 = 4 \ne 1$, so it does not converge in probability to $1$. -/
theorem not_tendstoInMeasure_aliveSet_card_div_mul_log :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 2)
    let P : Measure CanonicalOmega := canonicalMeasure μ
    ¬ TendstoInMeasure P
        (fun n ω ↦ ((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
          ((1 / 2 : ℝ) * Real.log n))
        atTop (fun _ ↦ (1 : ℝ)) := by
  intro μ P htend
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalMeasure μ
  have hrep : TendstoInMeasure P
      (fun n ω ↦ ((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
        ((1 / (1 / 2 : ℝ)) * Real.log n))
      atTop (fun _ ↦ (1 : ℝ)) :=
    tendstoInMeasure_aliveSet_card_div_uniform (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) rfl
      (iIndepFun_canonical μ) (hasLaw_canonicalMarker μ) (hasCondDistrib_canonicalSurvival μ)
  rw [tendstoInMeasure_iff_norm] at htend hrep
  have h1 := htend 1 zero_lt_one
  have h2 := hrep (1 / 4) (by norm_num)
  have hhalf : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ≥0∞)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 2,
        h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))]
      with n hn hn2
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsub : {ω : CanonicalOmega |
        ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
          ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖ < 1 / 4} ⊆
        {ω : CanonicalOmega |
          1 ≤ ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
            ((1 / 2 : ℝ) * Real.log n) - 1‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have hratio : ((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
            ((1 / 2 : ℝ) * Real.log n) =
          4 * (((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
            ((1 / (1 / 2 : ℝ)) * Real.log n)) := by
        have hlog_ne : Real.log n ≠ 0 := hlog_pos.ne'
        field_simp
        norm_num
      rw [hratio]
      have hlow : 3 / 4 < ((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
          ((1 / (1 / 2 : ℝ)) * Real.log n) := by
        linarith [(abs_lt.mp hω).1]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hge_half : (1 / 2 : ℝ≥0∞) ≤ P {ω : CanonicalOmega |
        1 ≤ ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
          ((1 / 2 : ℝ) * Real.log n) - 1‖} := by
      have hcompl_eq :
          {ω : CanonicalOmega |
            ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
              ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖ < 1 / 4} =
          {ω : CanonicalOmega |
            1 / 4 ≤ ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
              ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖}ᶜ := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have hmeas : MeasurableSet {ω : CanonicalOmega |
          1 / 4 ≤ ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
            ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖} := by
        have hm : Measurable (fun ω : CanonicalOmega ↦
            ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
              ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖) :=
          (((Measurable.of_discrete.comp (measurable_aliveSet_card canonicalMarker
              measurable_canonicalSurvival n)).div_const _).sub_const _).norm
        exact measurableSet_Ici.preimage hm
      have hP_lt : (1 / 2 : ℝ≥0∞) <
          P {ω : CanonicalOmega |
            ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
              ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖ < 1 / 4} := by
        rw [hcompl_eq, prob_compl_eq_one_sub hmeas, ← ENNReal.add_halves 1]
        refine lt_tsub_iff_left.mpr ?_
        have hsum1 : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
        rw [hsum1]
        have hlt1 : P {ω : CanonicalOmega |
              1 / 4 ≤ ‖((aliveSet canonicalMarker canonicalSurvival n ω).card : ℝ) /
                ((1 / (1 / 2 : ℝ)) * Real.log n) - 1‖} + (1 / 2 : ℝ≥0∞) <
            (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) :=
          ENNReal.add_lt_add_right (by simp) hn2
        rwa [hsum1] at hlt1
      exact hP_lt.le.trans (measure_mono hsub)
    exact hge_half
  have h10 : (1 / 2 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hhalf
  norm_num at h10

/-! ### Counterexample 3: Binomial parameter $X_n$ vs $X_{n-1}$ (`main.tex` lines 143–145) -/

/-- Counterexample for `main.tex` lines 143–145: under $Z \equiv 1$ and $c = 1/2$, taking the
binomial parameter of $B_{n-1}$ to be the new population size $X_n = B_{n-1} + 1$ rather than
the previous size $X_{n-1}$ is impossible under any interpretation:
1. No probability space `(Ω, P)` and measurable `B : Ω → ℕ` can satisfy
   `HasCondDistrib B (fun ω ↦ B ω + 1) (Kernel.ofFunOfCountable (fun x ↦ binomial x (1/2))) P`,
   because `P(B + 1 ≤ B) = 0` while `(P.map (B + 1) ⊗ₘ κ){(x, k) | x ≤ k} > 0`.
2. At `n = 1` (`B₀ = 0`, `Z₁ = 1`, `X₁ = 1`), deterministic `B₀ ≡ 0` cannot have law
   `binomial 1 (1/2)`.
3. No probability measure `Q : Measure ℕ` satisfies `Q {k} = binomial (k + 1) (1/2) {k}` for all
   `k : ℕ` (already `Q {0, 1, 2} = 11/8 > 1`). -/
theorem not_self_referential_binomial_succ
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ B : Ω → ℕ, Measurable B →
      ¬ HasCondDistrib B (fun ω ↦ B ω + 1)
          (Kernel.ofFunOfCountable (fun x : ℕ ↦ binomial x p)) P) ∧
      (¬ HasLaw (fun _ : Ω ↦ (0 : ℕ)) (binomial 1 p) P) ∧
      (¬ ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧
        ∀ k : ℕ, Q {k} = binomial (k + 1) p {k}) := by
  intro p
  let κ : Kernel ℕ ℕ := Kernel.ofFunOfCountable (fun x : ℕ ↦ binomial x p)
  have hpcoe : (p : ℝ) = 1 / 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro B hB hcond
    let E : Set (ℕ × ℕ) := {q : ℕ × ℕ | q.1 ≤ q.2}
    have hE : MeasurableSet E := measurableSet_le measurable_fst measurable_snd
    have hpre_empty : (fun ω ↦ (B ω + 1, B ω)) ⁻¹' E = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Set.mem_empty_iff_false, iff_false]
      omega
    have hLHS : P.map (fun ω ↦ (B ω + 1, B ω)) E = 0 := by
      rw [Measure.map_apply (((hB.add_const 1).prodMk hB)) hE, hpre_empty, measure_empty]
    have hRHS_eq : P.map (fun ω ↦ (B ω + 1, B ω)) E =
        ∫⁻ ω, κ (B ω + 1) {k : ℕ | B ω + 1 ≤ k} ∂P := by
      let _ : IsMarkovKernel (Kernel.ofFunOfCountable (fun x : ℕ ↦ binomial x p)) :=
        ⟨fun x ↦ ⟨(measure_univ : binomial x p Set.univ = 1)⟩⟩
      rw [hcond.map_eq, Measure.compProd_apply hE,
        lintegral_map (Measurable.of_discrete (f := fun x : ℕ ↦ κ x (Prod.mk x ⁻¹' E)))
          (hB.add_const 1)]
      rfl
    have hRHS_pos : 0 < ∫⁻ ω, κ (B ω + 1) {k : ℕ | B ω + 1 ≤ k} ∂P := by
      have hle : ∀ ω, ENNReal.ofReal ((1 / 2 : ℝ) ^ (B ω + 1)) ≤
          κ (B ω + 1) {k : ℕ | B ω + 1 ≤ k} := fun ω ↦ by
        have hmem : B ω + 1 ∈ {k : ℕ | B ω + 1 ≤ k} := Set.mem_ofPred_eq.mpr le_rfl
        have hbin : binomial (B ω + 1) p {B ω + 1} =
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (B ω + 1)) := by
          simp [binomial_singleton, hpcoe]
        exact hbin.symm.trans_le
          ((κ (B ω + 1)).mono (Set.singleton_subset_iff.mpr hmem))
      refine lt_of_lt_of_le ?_ (lintegral_mono hle)
      have hm : Measurable (fun ω ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (B ω + 1))) :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)))).comp hB
      rw [lintegral_pos_iff_support hm]
      have hsupp : Function.support (fun ω ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (B ω + 1))) =
          Set.univ := by
        ext ω
        simp
      rw [hsupp, measure_univ]
      exact zero_lt_one
    exact absurd (hLHS.symm.trans hRHS_eq) hRHS_pos.ne
  · intro hlaw
    have h0 := congrArg (fun ν : Measure ℕ ↦ ν {0}) hlaw.map_eq
    have hpre : (fun _ : Ω ↦ (0 : ℕ)) ⁻¹' ({0} : Set ℕ) = Set.univ := by
      ext ω; simp
    rw [Measure.map_apply measurable_const (measurableSet_singleton 0), hpre, measure_univ,
      binomial_singleton] at h0
    have hval : ENNReal.ofReal ((Nat.choose 1 0 : ℝ) * (p : ℝ) ^ 0 *
        (1 - (p : ℝ)) ^ (1 - 0)) = ENNReal.ofReal (1 / 2) := by
      rw [hpcoe]
      congr 1
      norm_num
    rw [hval] at h0
    have hreal : (1 : ℝ) = 1 / 2 := by
      simpa using congrArg ENNReal.toReal h0
    norm_num at hreal
  · rintro ⟨Q, hQ, hsing⟩
    have h01 : Q (({0} : Set ℕ) ∪ ({1} : Set ℕ)) = Q {0} + Q {1} :=
      measure_union (by simp) (measurableSet_singleton 1)
    have h012 : Q (({0} : Set ℕ) ∪ ({1} : Set ℕ) ∪ ({2} : Set ℕ)) =
        Q {0} + Q {1} + Q {2} := by
      rw [measure_union (by simp) (measurableSet_singleton 2), h01]
    have hsum_3 : Q {0} + Q {1} + Q {2} = ENNReal.ofReal (11 / 8) := by
      rw [hsing 0, hsing 1, hsing 2]
      simp only [binomial_singleton, hpcoe, Nat.choose_zero_right, Nat.cast_one,
        one_mul, pow_zero, mul_one]
      have hch1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
      have hch2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
      have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hsub, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      norm_num [hch1, hch2]
    have hle : Q ({0} ∪ {1} ∪ {2} : Set ℕ) ≤ 1 := by
      calc Q ({0} ∪ {1} ∪ {2} : Set ℕ) ≤ Q Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    rw [h012, hsum_3] at hle
    have hreal : (11 / 8 : ℝ) ≤ 1 := by
      have hto := ENNReal.toReal_mono ENNReal.one_ne_top hle
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hto
      exact hto
    norm_num at hreal

/-! ### Counterexample 4: Power-law exponent $\beta = 1 / (1 - \alpha)$ vs $\beta = 1 + \alpha$
(`main.tex` line 306) -/

/-- Counterexample for `main.tex` line 306: for $C \sim \mathrm{Beta}(1 - \alpha, 1)$ at
$\alpha = 1/2$, using the stated exponent $\beta = 1 / (1 - \alpha) = 2$ on `CanonicalOmega` over
$[1, 2] \times (1/L, 1/L + 1/L^2)$ drives the expected point count to $0$, strictly below the
stated limiting intensity $\int_0^1 \int_1^2 (1 - 1/2) e^{-s}\, ds\, dy = (e^{-1} - e^{-2})/2 > 0$.
-/
theorem not_tendsto_powerLaw_rect_expected_count_inv_sub_exp :
    let α : ℝ := 1 / 2
    let β_stated : ℝ := 1 / (1 - α)
    let μ : Measure ℝ := betaMeasure (1 - α) 1
    let P : Measure CanonicalOmega := canonicalMeasure μ
    Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * 2⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * 1 ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ canonicalSurvival ℓ ω ∧
          canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)}) atTop (𝓝 0) ∧
      (0 : ℝ) < ∫ _ in (0 : ℝ)..1, ∫ s in (1 : ℝ)..2,
        ((1 - α) / (1 : ℝ) ^ α) * Real.exp (-(s * 1)) := by
  intro α β_stated μ P
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by norm_num) zero_lt_one
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalMeasure μ
  have hβ_eq : β_stated = 2 := by dsimp [β_stated, α]; norm_num
  have htend0 : Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * 2⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * 1 ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ canonicalSurvival ℓ ω ∧
          canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)}) atTop (𝓝 0) := by
    have hupper : Tendsto (fun L : ℝ ↦ 2 / Real.sqrt L) atTop (𝓝 0) := by
      have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
      simpa using tendsto_const_nhds.div_atTop hsqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun L ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with L hL4
      have hLpos : 0 < L := by linarith
      have hLsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
      have hL_sq : L ^ β_stated = L ^ 2 := by rw [hβ_eq]; norm_cast
      have hterm : ∀ ℓ ∈ (Finset.range (⌊L * 2⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * 1 ≤ (ℓ : ℝ)),
          P.real {ω | ℓ ≤ canonicalSurvival ℓ ω ∧
            canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)} ≤
            1 / (L ^ (3 / 2 : ℝ)) := by
        intro ℓ _
        have hsub : {ω : CanonicalOmega | ℓ ≤ canonicalSurvival ℓ ω ∧
              canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)} ⊆
            canonicalMarker ℓ ⁻¹' Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated) := fun _ h ↦ h.2
        have hP_le : P.real {ω | ℓ ≤ canonicalSurvival ℓ ω ∧
              canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)} ≤
            μ.real (Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)) := by
          rw [Measure.real, Measure.real]
          have hlaw := (hasLaw_canonicalMarker μ ℓ).map_eq
          have hmap : Measure.map (canonicalMarker ℓ) P = μ := hlaw
          calc (P {ω | ℓ ≤ canonicalSurvival ℓ ω ∧
                canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)}).toReal
              ≤ (P (canonicalMarker ℓ ⁻¹' Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated))).toReal :=
                ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
            _ = (μ (Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated))).toReal := by
                rw [← Measure.map_apply (measurable_canonicalMarker ℓ) measurableSet_Ioo, hmap]
        refine hP_le.trans ?_
        have hu : (1 / L : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨one_div_pos.mpr hLpos, (div_lt_one hLpos).mpr (by linarith)⟩
        have hv : 1 / L + 1 / L ^ β_stated < 1 := by
          rw [hL_sq]
          have h1 : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
          have h2 : 1 / L ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
          linarith
        have hdens : μ = volume.withDensity (fun x : ℝ ↦
            ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x)) := by
          change betaMeasure (1 - α) 1 = _
          rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
          congr 1; ext x
          rw [betaPDFReal_one_sub_one (by norm_num : α < 1)]
        have hIoo_le : μ (Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)) ≤
            ENNReal.ofReal (1 / L ^ (3 / 2 : ℝ)) := by
          rw [hdens, withDensity_apply _ measurableSet_Ioo]
          have hM : ∀ x ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated),
              ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x) ≤
                ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt L) := by
            intro x hx
            have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans hx.1, hx.2.trans hv⟩
            rw [Set.indicator_of_mem hx01]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrpow : x ^ (-α) ≤ (1 / L) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hLpos) hx.1.le (by norm_num [α])
            have hinv : (1 / L) ^ (-α) = Real.sqrt L := by
              rw [one_div, Real.inv_rpow hLpos.le, Real.rpow_neg hLpos.le α, inv_inv,
                show α = 1 / 2 by rfl, Real.sqrt_eq_rpow]
            have hα_sub : 1 - α = 1 / 2 := by dsimp [α]; norm_num
            have hmul := mul_le_mul_of_nonneg_left (hrpow.trans_eq hinv)
              (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [hα_sub]
            exact hmul
          have hM_ae :
              ∀ᵐ x ∂volume, x ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated) →
                ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x) ≤
                  ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt L) :=
            ae_of_all _ hM
          calc ∫⁻ x in Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated),
                ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - α) * t ^ (-α)) x)
              ≤ ∫⁻ _ in Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated),
                  ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt L) :=
                setLIntegral_mono_ae measurable_const.aemeasurable hM_ae
            _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt L) *
                  volume (Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)) := by
                rw [setLIntegral_const, mul_comm]
            _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt L) *
                  ENNReal.ofReal (1 / L ^ β_stated) := by
                rw [Real.volume_Ioo]; ring_nf
            _ = ENNReal.ofReal (((1 / 2 : ℝ) * Real.sqrt L) * (1 / L ^ β_stated)) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ ≤ ENNReal.ofReal (1 / L ^ (3 / 2 : ℝ)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [hL_sq, Real.sqrt_eq_rpow]
                have hpow32 : L ^ (3 / 2 : ℝ) = L * L ^ (1 / 2 : ℝ) := by
                  have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
                  rw [h32, Real.rpow_add hLpos 1 (1 / 2), Real.rpow_one]
                have hLsq_eq : L ^ 2 = L * L := sq L
                have hL21 : L * L = L * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by
                  rw [← Real.rpow_add hLpos (1 / 2) (1 / 2)]
                  norm_num
                rw [hpow32, hLsq_eq, hL21]
                have hsqrt_pos : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos (1 / 2)
                have hcalc : (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) *
                      (1 / (L * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)))) =
                    (1 / 2 : ℝ) * (1 / (L * L ^ (1 / 2 : ℝ))) := by
                  field_simp [hLpos.ne', hsqrt_pos.ne']
                rw [hcalc]
                have hnn : 0 ≤ 1 / (L * L ^ (1 / 2 : ℝ)) := by positivity
                linarith
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hIoo_le).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      let S := (Finset.range (⌊L * 2⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * 1 ≤ (ℓ : ℝ))
      have hcard : (S.card : ℝ) ≤ 2 * L := by
        have hsub2 : S ⊆ Finset.Ico ⌈L⌉₊ (⌊L * 2⌋₊ + 1) := by
          intro ℓ hℓ
          rw [Finset.mem_filter, Finset.mem_range] at hℓ
          exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (by linarith), hℓ.1⟩
        have hle_ico : S.card ≤ ⌊L * 2⌋₊ + 1 - ⌈L⌉₊ :=
          (Finset.card_le_card hsub2).trans_eq (Nat.card_Ico _ _)
        have hceil_ge : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
        have hfloor_le : (⌊L * 2⌋₊ : ℝ) ≤ L * 2 := Nat.floor_le (by linarith)
        by_cases hcmp : ⌈L⌉₊ ≤ ⌊L * 2⌋₊ + 1
        · have h_cast : (S.card : ℝ) ≤ (⌊L * 2⌋₊ : ℝ) + 1 - (⌈L⌉₊ : ℝ) := by
            have hle_r : (S.card : ℝ) ≤ ((⌊L * 2⌋₊ + 1 - ⌈L⌉₊ : ℕ) : ℝ) := by
              exact_mod_cast hle_ico
            rw [Nat.cast_sub hcmp, Nat.cast_add, Nat.cast_one] at hle_r
            exact hle_r
          linarith
        · have h0 : ⌊L * 2⌋₊ + 1 - ⌈L⌉₊ = 0 := Nat.sub_eq_zero_of_le (not_le.mp hcmp).le
          rw [h0] at hle_ico
          have hS0 : (S.card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle_ico
          linarith
      calc ∑ ℓ ∈ S, P.real {ω | ℓ ≤ canonicalSurvival ℓ ω ∧
              canonicalMarker ℓ ω ∈ Set.Ioo (1 / L) (1 / L + 1 / L ^ β_stated)}
          ≤ ∑ _ℓ ∈ S, (1 / L ^ (3 / 2 : ℝ)) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (1 / L ^ (3 / 2 : ℝ)) := by simp
        _ ≤ (2 * L) * (1 / L ^ (3 / 2 : ℝ)) := by gcongr
        _ = 2 / Real.sqrt L := by
            rw [Real.sqrt_eq_rpow]
            have hpow32 : L ^ (3 / 2 : ℝ) = L * L ^ (1 / 2 : ℝ) := by
              have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
              rw [h32, Real.rpow_add hLpos 1 (1 / 2), Real.rpow_one]
            rw [hpow32]
            field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos (1 / 2)).ne']
  refine ⟨htend0, ?_⟩
  have hinter : ∫ s in (1 : ℝ)..2, ((1 - α) / (1 : ℝ) ^ α) * Real.exp (-(s * 1)) =
      (1 / 2 : ℝ) * (Real.exp (-1) - Real.exp (-2)) := by
    have hcoeff : (1 - α) / (1 : ℝ) ^ α = 1 / 2 := by dsimp [α]; norm_num
    simp_rw [hcoeff, mul_one, intervalIntegral.integral_const_mul]
    have hneg : ∫ s in (1 : ℝ)..2, Real.exp (-s) = Real.exp (-1) - Real.exp (-2) := by
      have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) 2,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) s := (hasDerivAt_id s).neg
        have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (-(Real.exp (-s) * (-1))) s :=
          h1.exp.neg
        simpa using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Real.continuous_exp.comp continuous_neg).continuousOn.intervalIntegrable]
      ring
    rw [hneg]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hinter]
  have hexp_lt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### Counterexample 5: Laplace limit sign (`main.tex` lines 265, 287) -/

/-- Counterexample for `main.tex` lines 265 and 287: on $[1, 2] \times (0, 1)$ with $t = 1$ and
$C \sim \mathrm{Unif}(0, 1)$, the limiting Laplace transform $M^{(L)}(1)$ equals
$\exp(-(1 - e^{-1}) \lambda) < 1$ rather than the unsigned $\exp(+(1 - e^{-1}) \lambda) > 1$
because $\lambda = \int_0^1 \int_1^2 e^{-sy}\,ds\,dy > 0$. -/
theorem tendsto_uniform_laplace_rects_ne_unsigned :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let P : Measure CanonicalOmega := canonicalMeasure μ
    let R : Set (ℝ≥0 × ℝ≥0) :=
      {p : ℝ≥0 × ℝ≥0 |
        (1 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 ∧ (0 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
    let lam : ℝ := uniformIntensityMeasure.real R
    (0 < lam) ∧
      Tendsto (fun L : ℝ ↦ ∫ ω, Real.exp (-(1 * (uniformRescaledPointMeasure
        canonicalMarker canonicalSurvival L ω : Measure (ℝ≥0 × ℝ≥0)).real R)) ∂P)
        atTop (𝓝 (Real.exp (-(1 - Real.exp (-1)) * lam))) ∧
      Real.exp (-(1 - Real.exp (-1)) * lam) ≠ Real.exp ((1 - Real.exp (-1)) * lam) := by
  intro μ P R lam
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalMeasure μ
  let R_box : Set (ℝ≥0 × ℝ≥0) :=
    {p : ℝ≥0 × ℝ≥0 |
      (1 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1}
  have hR_box_int : uniformIntensityMeasure.real R_box =
      ∫ y in (0 : ℝ)..1, ∫ s in (1 : ℝ)..2, Real.exp (-(s * y)) := by
    rw [uniformIntensityMeasure_def]
    exact nnvolume_prod_nnvolume_real_rect (g := fun s y : ℝ ↦ Real.exp (-(s * y)))
      zero_le_one (by norm_num) le_rfl zero_le_one
      (Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg)
      (fun _ _ _ _ ↦ (Real.exp_pos _).le)
  have hdiff_zero : uniformIntensityMeasure (R_box \ R) = 0 := by
    have hsub : R_box \ R ⊆
        {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = 0} ∪ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = 1} := by
      rintro ⟨s, y⟩ ⟨⟨hs1, hs2, hy0, hy1⟩, hnot⟩
      by_cases h0 : (y : ℝ) = 0
      · exact Or.inl h0
      · have hy0_lt : 0 < (y : ℝ) := lt_of_le_of_ne hy0 (Ne.symm h0)
        by_cases h1 : (y : ℝ) = 1
        · exact Or.inr h1
        · exact False.elim (hnot ⟨hs1, hs2, hy0_lt, lt_of_le_of_ne hy1 h1⟩)
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)) bot_le
    rw [uniformIntensityMeasure_slice_eq_zero 0, uniformIntensityMeasure_slice_eq_zero 1, add_zero]
  have hR_sub : R ⊆ R_box := fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩
  have hR_meas : MeasurableSet R := by
    have heq : R = ({p : ℝ≥0 × ℝ≥0 | (1 : ℝ) ≤ (p.1 : ℝ)} ∩
          {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ 2}) ∩
        ({p : ℝ≥0 × ℝ≥0 | (0 : ℝ) < (p.2 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) < 1}) := by
      ext ⟨s, y⟩; exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩,
        fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
    rw [heq]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      (((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Ioi).inter
        ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iio))
  have hR_box_meas : MeasurableSet R_box := by
    have heq : R_box = ({p : ℝ≥0 × ℝ≥0 | (1 : ℝ) ≤ (p.1 : ℝ)} ∩
          {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ 2}) ∩
        ({p : ℝ≥0 × ℝ≥0 | (0 : ℝ) ≤ (p.2 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ 1}) := by
      ext ⟨s, y⟩; exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩,
        fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
    rw [heq]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      (((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic))
  have hlam_eq : lam = uniformIntensityMeasure.real R_box := by
    dsimp only [lam]
    rw [Measure.real, Measure.real]
    conv_rhs =>
      rw [(Set.union_sdiff_cancel hR_sub).symm,
        measure_union disjoint_sdiff_self_right (hR_box_meas.diff hR_meas), hdiff_zero, add_zero]
  have hlam_pos : 0 < lam := by
    rw [hlam_eq, hR_box_int]
    have hinner_lb : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        Real.exp (-2) ≤ ∫ s in (1 : ℝ)..2, Real.exp (-(s * y)) := by
      intro y hy
      rw [Set.uIcc_of_le zero_le_one] at hy
      have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(s * y))) :=
        Real.continuous_exp.comp (continuous_id.mul continuous_const).neg
      have hle : ∀ s ∈ Set.Icc (1 : ℝ) 2, Real.exp (-2) ≤ Real.exp (-(s * y)) := fun s hs ↦
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hy.1, hy.2])
      have h1 : (∫ _ in (1 : ℝ)..2, Real.exp (-2)) ≤ ∫ s in (1 : ℝ)..2, Real.exp (-(s * y)) :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          hcont.continuousOn.intervalIntegrable hle
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hcont_outer : Continuous (fun y : ℝ ↦ ∫ s in (1 : ℝ)..2, Real.exp (-(s * y))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y s : ℝ ↦ Real.exp (-(s * y)))
        (by fun_prop : Continuous (Function.uncurry (fun y s : ℝ ↦ Real.exp (-(s * y))))) 1 2
    have h1 : (∫ _ in (0 : ℝ)..1, Real.exp (-2)) ≤
        ∫ y in (0 : ℝ)..1, ∫ s in (1 : ℝ)..2, Real.exp (-(s * y)) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        hcont_outer.continuousOn.intervalIntegrable fun y hy ↦
          hinner_lb y ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hy)
    have hpos_exp : 0 < ∫ _ in (0 : ℝ)..1, Real.exp (-2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      exact Real.exp_pos _
    exact lt_of_lt_of_le hpos_exp h1
  let w0 : Fin 1 → ℝ := fun _ ↦ 1
  let z0 : Fin 1 → ℝ := fun _ ↦ 2
  let a0 : Fin 1 → ℝ := fun _ ↦ 0
  let b0 : Fin 1 → ℝ := fun _ ↦ 1
  let t0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hw_pos : ∀ j, 0 < w0 j := fun _ ↦ zero_lt_one
  have hwz_lt : ∀ j, w0 j < z0 j := fun _ ↦ by norm_num
  have hI_disj : Pairwise (Disjoint on fun j ↦ Set.Icc (w0 j) (z0 j)) := Subsingleton.pairwise
  have ha0_nn : ∀ k, 0 ≤ a0 k := fun _ ↦ le_rfl
  have hab_lt : ∀ k, a0 k < b0 k := fun _ ↦ zero_lt_one
  have hJ_disj : Pairwise (Disjoint on fun k ↦ Set.Ioo (a0 k) (b0 k)) := Subsingleton.pairwise
  have ht_nn : ∀ j k, 0 ≤ t0 j k := fun _ _ ↦ zero_le_one
  have hlim := tendsto_uniform_laplace_rects measurable_canonicalMarker measurable_canonicalSurvival
    (iIndepFun_canonical μ) (hasLaw_canonicalMarker μ) (hasCondDistrib_canonicalSurvival μ)
    hw_pos hwz_lt hI_disj ha0_nn hab_lt hJ_disj ht_nn
  have hlim' : Tendsto (fun L : ℝ ↦ ∫ ω, Real.exp (-(1 * (uniformRescaledPointMeasure
        canonicalMarker canonicalSurvival L ω : Measure (ℝ≥0 × ℝ≥0)).real R)) ∂P)
      atTop (𝓝 (Real.exp (-(1 - Real.exp (-1)) * lam))) := by
    have heq_seq : (fun L : ℝ ↦ ∫ ω, Real.exp (- ∑ j : Fin 1, ∑ k : Fin 1,
        t0 j k * (uniformRescaledPointMeasure canonicalMarker canonicalSurvival L ω :
          Measure (ℝ≥0 × ℝ≥0)).real
          {p : ℝ≥0 × ℝ≥0 | w0 j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z0 j ∧
            a0 k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b0 k}) ∂P) =
        fun L : ℝ ↦ ∫ ω, Real.exp (-(1 * (uniformRescaledPointMeasure
          canonicalMarker canonicalSurvival L ω : Measure (ℝ≥0 × ℝ≥0)).real R)) ∂P := by
      funext L; congr 1; ext ω; congr 2
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rfl
    have heq_lim :
        Real.exp (- ∑ j : Fin 1, ∑ k : Fin 1, (1 - Real.exp (-t0 j k)) *
          uniformIntensityMeasure.real {p : ℝ≥0 × ℝ≥0 | w0 j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z0 j ∧
            a0 k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b0 k}) =
        Real.exp (-(1 - Real.exp (-1)) * lam) := by
      congr 1
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      change -((1 - Real.exp (-t0 0 0)) * lam) = _
      rw [show t0 0 0 = 1 from rfl, neg_mul]
    rw [heq_seq, heq_lim] at hlim
    exact hlim
  have hneg_ne : Real.exp (-(1 - Real.exp (-1)) * lam) ≠ Real.exp ((1 - Real.exp (-1)) * lam) := by
    have hcoeff : 0 < 1 - Real.exp (-1 : ℝ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlt : -(1 - Real.exp (-1 : ℝ)) * lam < (1 - Real.exp (-1 : ℝ)) * lam := by nlinarith
    exact (Real.exp_lt_exp.mpr hlt).ne
  exact ⟨hlam_pos, hlim', hneg_ne⟩

end Papers.arxiv_2307_09940
