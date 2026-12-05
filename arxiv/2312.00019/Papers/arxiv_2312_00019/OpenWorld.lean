module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaëlle Candel, "The theoretical limits of
   biometry", arXiv:2312.00019 (v1), https://arxiv.org/abs/2312.00019. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00019.Defs
public import Mathlib.InformationTheory.Hamming
import PaperLib.Probability.Distributions.BinomialSampling
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Open-World Identification Bounds, Gaussian Tail Inversion, and Search Termination

This module formalizes Sections 5 and 6 of Gaëlle Candel, *The Theoretical Limits of Biometry*
(`arXiv:2312.00019v1`):

* Exact generative probability identities for open-world non-return false negative rate
  (`fnirNone`), false positive identification rate (`fpir`), and multi-transaction unenrolled
  identification error (`unenrolledBatchErrorProb`).
* Monotonicity, exact upper bounds (`fnirNone_le_binomGtProb`, `fnirConfusion_le_fnirConfusionInf`),
  strict versus non-strict boundary characterizations, and Boole/Bernoulli linear upper bounds
  (`fpir_le_mul_binomLeProb`, `unenrolledBatchErrorProb_le_mul_binomLeProb`).
* Standard normal upper-tail quantile inversion (`measureReal_Ioi_stdNormalUpperInv`) and the
  Gaussian tail threshold equivalence (`gaussian_fpir_tail_lt_iff`, Eq. `\label{eq:FPIR_approx}`).
* Optimality of `fnirOptThreshold` and soundness and termination of the parameter search loop
  `searchFrom` (Algorithm `\label{alg:search}`).
* Analytical slope-intercept inversion and numerical values from Section 6
  (`\label{getting-slope-coefficients-as-a-function-of-noise}`, `\label{paccept-fn-pk}`).

## Main declarations

* `Papers.arxiv_2312_00019.prob_no_return_eq_fnirNone`: Generative event probability for `FNIR_n`.
* `Papers.arxiv_2312_00019.prob_false_positive_eq_fpir`: Generative event probability for `FPIR`.
* `Papers.arxiv_2312_00019.prob_unenrolled_batch_eq`: Multi-transaction false-positive event law.
* `Papers.arxiv_2312_00019.fnirNone_le_binomGtProb`,
  `Papers.arxiv_2312_00019.fnirNone_lt_binomGtProb_iff`: Upper bound and strictness
  characterization for `FNIR_n` (Eq. `\label{eq:fnir_n}`).
* `Papers.arxiv_2312_00019.fnirConfusion_le_fnirConfusionInf`,
  `Papers.arxiv_2312_00019.fnirConfusion_lt_fnirConfusionInf_iff`: Upper bound and strictness
  characterization for `FNIR_i` (Section `\label{fnir_i}`).
* `Papers.arxiv_2312_00019.fpir_le_mul_binomLeProb`,
  `Papers.arxiv_2312_00019.unenrolledBatchErrorProb_le_mul_binomLeProb`: Linearized FPIR bounds.
* `Papers.arxiv_2312_00019.gaussian_fpir_tail_lt_iff`: Gaussian tail threshold equivalence
  (Eq. `\label{eq:FPIR_approx}`).
* `Papers.arxiv_2312_00019.searchFrom_sound`,
  `Papers.arxiv_2312_00019.exists_fuel_searchFrom_terminates`: Soundness and termination of
  Algorithm `\label{alg:search}`.
* `Papers.arxiv_2312_00019.reciprocal_linear_relation`,
  `Papers.arxiv_2312_00019.slopePolyA_zero`, `Papers.arxiv_2312_00019.interceptPolyB_zero`,
  `Papers.arxiv_2312_00019.log10_two_pow_twenty_bounds`: Section 6 analytical identities.

## Source correspondence

* `template.tex`, Section `\label{open-world}` (lines 972–1182)
  and Section `\label{numerical-results}` (lines 1186–1450).
-/

public section

namespace Papers.arxiv_2312_00019

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal unitInterval

/-! ### Private Helpers for Binomial Hamming Laws and Product Events -/

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma measureReal_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.coe_insert, Finset.sum_insert ha, insert_eq,
        measureReal_union (disjoint_singleton_left.mpr ha) (Finset.measurableSet t), ih]

private lemma hasLaw_hammingDist_noisyProbe {k : ℕ} (p : unitInterval) (t₀ : Template k) :
    HasLaw (fun e : Template k ↦ hammingDist (noisyProbe t₀ e) t₀)
      Bin(k, p) (bernoulliHomMeasure (Fin k) p) := by
  have hlaw := hasLaw_card_sampleFinset_bernoulliHomMeasure (Finset.univ : Finset (Fin k)) p
  rw [Finset.card_fin k] at hlaw
  have heq : (fun e : Template k ↦ hammingDist (noisyProbe t₀ e) t₀) =
      fun e : Template k ↦ (sampleFinset (Finset.univ : Finset (Fin k)) e).card := by
    ext e
    rw [hammingDist, sampleFinset_def]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, noisyProbe_apply]
    cases t₀ i <;> cases e i <;> decide
  rwa [heq]

private lemma noisyProbe_left_cancel {k : ℕ} (w u : Template k) :
    noisyProbe w (noisyProbe w u) = u := by
  ext i
  simp only [noisyProbe_apply]
  cases w i <;> cases u i <;> rfl

private lemma templateMeasure_real_singleton {k : ℕ} (t : Template k) :
    (templateMeasure k).real {t} = (1 / 2 : ℝ) ^ k := by
  rw [templateMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  have hterm : ∀ i : Fin k, (if t i then (halfProb : ℝ) else 1 - (halfProb : ℝ)) = 1 / 2 := by
    intro i; cases t i <;> simp only [coe_halfProb, Bool.false_eq_true, ↓reduceIte]; norm_num
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma map_noisyProbe_templateMeasure {k : ℕ} (w : Template k) :
    (templateMeasure k).map (noisyProbe w) = templateMeasure k := by
  have hmeas : Measurable (noisyProbe w) := Measurable.of_discrete
  ext s hs
  have hne1 : ((templateMeasure k).map (noisyProbe w)) s ≠ ⊤ := by
    rw [Measure.map_apply hmeas hs]; exact measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hne1 (measure_ne_top _ _)]
  change ((templateMeasure k).map (noisyProbe w)).real s = (templateMeasure k).real s
  have hfin : s = (s.toFinite.toFinset : Set (Template k)) := by simp
  rw [hfin, measureReal_finset_eq_sum ((templateMeasure k).map (noisyProbe w)) s.toFinite.toFinset,
    measureReal_finset_eq_sum (templateMeasure k) s.toFinite.toFinset]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpre : noisyProbe w ⁻¹' ({t} : Set (Template k)) = {noisyProbe w t} := by
    ext u; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, noisyProbe_left_cancel], fun h ↦ by rw [h, noisyProbe_left_cancel]⟩
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton t), hpre]
  change (templateMeasure k).real {noisyProbe w t} = (templateMeasure k).real {t}
  rw [templateMeasure_real_singleton, templateMeasure_real_singleton]

private lemma hasLaw_hammingDist_templateMeasure {k : ℕ} (w : Template k) :
    HasLaw (fun t : Template k ↦ hammingDist w t) Bin(k, halfProb) (templateMeasure k) := by
  have hlaw : HasLaw (fun u : Template k ↦ hammingDist (noisyProbe w u) w)
      Bin(k, halfProb) (templateMeasure k) := by
    rw [templateMeasure_def]; exact hasLaw_hammingDist_noisyProbe halfProb w
  have hcomp : (fun u : Template k ↦ hammingDist (noisyProbe w u) w) =
      (fun t : Template k ↦ hammingDist w t) ∘ noisyProbe w := by
    ext u; exact hammingDist_comm (noisyProbe w u) w
  have hmeas2 : Measurable (fun t : Template k ↦ hammingDist w t) := Measurable.of_discrete
  refine ⟨hmeas2.aemeasurable, ?_⟩
  rw [← map_noisyProbe_templateMeasure w, Measure.map_map hmeas2 Measurable.of_discrete,
    ← hcomp, hlaw.map_eq]

private lemma templateMeasure_real_Ioi_hammingDist {k : ℕ} (w : Template k) (thr : ℕ) :
    (templateMeasure k).real {u : Template k | thr < hammingDist w u} =
      binomGtProb k halfProb thr := by
  rw [binomGtProb_def]
  have hlaw := hasLaw_hammingDist_templateMeasure w
  have hpre : (fun u : Template k ↦ hammingDist w u) ⁻¹' Ioi thr =
      {u : Template k | thr < hammingDist w u} := rfl
  rw [← hpre]
  change ((templateMeasure k) ((fun u : Template k ↦ hammingDist w u) ⁻¹' Ioi thr)).toReal =
    Bin(k, halfProb).real (Ioi thr)
  rw [← Measure.map_apply Measurable.of_discrete measurableSet_Ioi, hlaw.map_eq]; rfl

private lemma bernoulliHomMeasure_real_Ioi_hammingDist
    {k : ℕ} (p : unitInterval) (t₀ : Template k) (thr : ℕ) :
    (bernoulliHomMeasure (Fin k) p).real {e : Template k | thr < hammingDist (noisyProbe t₀ e) t₀} =
      binomGtProb k p thr := by
  rw [binomGtProb_def]
  have hlaw := hasLaw_hammingDist_noisyProbe p t₀
  have hpre : (fun e : Template k ↦ hammingDist (noisyProbe t₀ e) t₀) ⁻¹' Ioi thr =
      {e : Template k | thr < hammingDist (noisyProbe t₀ e) t₀} := rfl
  rw [← hpre]
  change ((bernoulliHomMeasure (Fin k) p)
    ((fun e : Template k ↦ hammingDist (noisyProbe t₀ e) t₀) ⁻¹' Ioi thr)).toReal =
    Bin(k, p).real (Ioi thr)
  rw [← Measure.map_apply Measurable.of_discrete measurableSet_Ioi, hlaw.map_eq]; rfl

private lemma binomGtProb_nonneg (k : ℕ) (p : unitInterval) (thr : ℕ) :
    0 ≤ binomGtProb k p thr := by
  rw [binomGtProb_def]; exact measureReal_nonneg

private lemma binomGtProb_le_one (k : ℕ) (p : unitInterval) (thr : ℕ) :
    binomGtProb k p thr ≤ 1 := by
  rw [binomGtProb_def]; exact measureReal_le_one _ _

private lemma binomGtProb_halfProb_lt_one (k thr : ℕ) :
    binomGtProb k halfProb thr < 1 := by
  rw [binomGtProb_def]
  have hdisj : Disjoint (Ioi thr) ({0} : Set ℕ) := by rw [disjoint_singleton_right]; simp
  have hunion := measureReal_union (μ := Bin(k, halfProb)) hdisj (measurableSet_singleton 0)
  have hzero : Bin(k, halfProb).real {0} = (1 / 2 : ℝ) ^ k := by
    rw [binomial_real_zero, coe_halfProb]; norm_num
  have hpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hle : Bin(k, halfProb).real (Ioi thr ∪ {0}) ≤ 1 := measureReal_le_one _ _
  linarith

private lemma binomGtProb_pos_iff (k : ℕ) (p : unitInterval) (thr : ℕ) :
    0 < binomGtProb k p thr ↔ thr < k ∧ 0 < (p : ℝ) := by
  rw [binomGtProb_def]
  constructor
  · intro hpos
    by_contra hnot
    rw [not_and_or] at hnot
    have hfin : Ioi thr ∩ (Finset.range (k + 1) : Set ℕ) =
        (((Finset.range (k + 1)).filter (fun d ↦ thr < d)) : Set ℕ) := by ext d; simp [and_comm]
    have hdiff : Ioi thr \ (Ioi thr ∩ (Finset.range (k + 1) : Set ℕ)) ⊆
        ((Finset.range (k + 1) : Set ℕ))ᶜ := by
      intro d hd
      simp only [mem_sdiff, mem_inter_iff, Finset.mem_coe, Finset.mem_range, not_and,
        mem_compl_iff] at hd ⊢
      exact hd.2 hd.1
    have hcompl : Bin(k, p).real ((Finset.range (k + 1) : Set ℕ))ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (Finset.measurableSet _), measureReal_finset_eq_sum]
      have hsum : ∑ d ∈ Finset.range (k + 1), Bin(k, p).real {d} = 1 := by
        simp_rw [binomial_real_singleton]
        calc ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (k - d)
            = ∑ m ∈ Finset.range (k + 1),
                (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (k - m) * (k.choose m : ℝ) :=
              Finset.sum_congr rfl fun d _ ↦ by ring
          _ = ((p : ℝ) + (1 - (p : ℝ))) ^ k := (add_pow _ _ _).symm
          _ = 1 := by rw [add_sub_cancel, one_pow]
      linarith
    have hle0 : Bin(k, p).real (Ioi thr \ (Ioi thr ∩ (Finset.range (k + 1) : Set ℕ))) ≤ 0 :=
      (measureReal_mono hdiff).trans hcompl.le
    rw [measureReal_sdiff inter_subset_left (MeasurableSet.inter measurableSet_Ioi
      (Finset.measurableSet _))] at hle0
    have hsub : Bin(k, p).real (Ioi thr) ≤
        Bin(k, p).real (Ioi thr ∩ (Finset.range (k + 1) : Set ℕ)) := by linarith
    rw [hfin, measureReal_finset_eq_sum] at hsub
    have hsum0 : ∑ d ∈ (Finset.range (k + 1)).filter (fun d ↦ thr < d),
        Bin(k, p).real {d} = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      rcases hnot with hle | hp0
      · omega
      · rw [binomial_real_singleton, le_antisymm (not_lt.mp hp0) p.2.1,
          zero_pow (by omega : d ≠ 0)]
        ring
    rw [hsum0] at hsub
    linarith [le_antisymm hsub measureReal_nonneg]
  · rintro ⟨hthr, hp⟩
    have hmem : ({k} : Set ℕ) ⊆ Ioi thr := singleton_subset_iff.mpr hthr
    have hle : Bin(k, p).real {k} ≤ Bin(k, p).real (Ioi thr) := measureReal_mono hmem
    rw [binomial_real_self] at hle
    exact lt_of_lt_of_le (pow_pos hp k) hle

/-! ### Part 1: Generative Event Identities for Open-World Error Rates -/

/-- The open-world non-return false negative rate `fnirNone k p N thr` equals the probability
that a noisy probe `noisyProbe t₀ e` exceeds distance `thr` from both the enrolled user's
template `t₀` and all `N - 1` other enrolled templates (`\label{fnir}`). -/
theorem prob_no_return_eq_fnirNone (k : ℕ) (p : unitInterval) (N thr : ℕ) (t₀ : Template k) :
    ((bernoulliHomMeasure (Fin k) p).prod
      (Measure.pi fun _ : Fin (N - 1) ↦ templateMeasure k)).real
      {ω : Template k × (Fin (N - 1) → Template k) |
        thr < hammingDist (noisyProbe t₀ ω.1) t₀ ∧
        ∀ j : Fin (N - 1), thr < hammingDist (noisyProbe t₀ ω.1) (ω.2 j)} =
      fnirNone k p N thr := by
  set μ₁ : Measure (Fin (N - 1) → Template k) :=
    Measure.pi fun _ : Fin (N - 1) ↦ templateMeasure k
  set E : Set (Template k × (Fin (N - 1) → Template k)) :=
    {ω | thr < hammingDist (noisyProbe t₀ ω.1) t₀ ∧
      ∀ j : Fin (N - 1), thr < hammingDist (noisyProbe t₀ ω.1) (ω.2 j)}
  rw [Measure.real, Measure.prod_apply E.toFinite.measurableSet]
  have hslice : ∀ e : Template k,
      μ₁ (Prod.mk e ⁻¹' E) =
        ({e' : Template k | thr < hammingDist (noisyProbe t₀ e') t₀}.indicator
          (fun _ ↦ (Bin(k, halfProb) (Ioi thr)) ^ (N - 1))) e := by
    intro e
    by_cases he : thr < hammingDist (noisyProbe t₀ e) t₀
    · simp only [mem_ofPred_eq, he, indicator_of_mem]
      have hpre : Prod.mk e ⁻¹' E =
          Set.univ.pi fun _ : Fin (N - 1) ↦
            {u : Template k | thr < hammingDist (noisyProbe t₀ e) u} := by ext t; simp [E, he]
      rw [hpre, Measure.pi_pi]
      have hcard : ∀ _ : Fin (N - 1),
          templateMeasure k {u : Template k | thr < hammingDist (noisyProbe t₀ e) u} =
            Bin(k, halfProb) (Ioi thr) := by
        intro _
        have hlaw := hasLaw_hammingDist_templateMeasure (noisyProbe t₀ e)
        have hpre' : (fun u : Template k ↦ hammingDist (noisyProbe t₀ e) u) ⁻¹' Ioi thr =
            {u : Template k | thr < hammingDist (noisyProbe t₀ e) u} := rfl
        rw [← hpre', ← Measure.map_apply Measurable.of_discrete measurableSet_Ioi, hlaw.map_eq]
      rw [Finset.prod_eq_pow_card (fun j _ ↦ hcard j), Finset.card_fin]
    · have he' : e ∉ {e' : Template k | thr < hammingDist (noisyProbe t₀ e') t₀} := he
      rw [indicator_of_notMem he']
      have hpre : Prod.mk e ⁻¹' E = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro t h
        exact absurd h.1 he
      rw [hpre, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator_const (Set.toFinite _).measurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_pow, mul_comm, fnirNone_def]
  congr 1
  · exact bernoulliHomMeasure_real_Ioi_hammingDist p t₀ thr
  · congr 1
    rw [binomGtProb_def]
    rfl

/-- For any fixed probe `w`, the open-world false positive identification rate `fpir k N thr`
equals the probability under `N` independent uniform enrolled templates that at least one
enrolled template lies within Hamming distance `thr` of `w` (`\label{fpir}`). -/
theorem prob_false_positive_eq_fpir (k N thr : ℕ) (w : Template k) :
    (Measure.pi fun _ : Fin N ↦ templateMeasure k).real
      {t : Fin N → Template k | ∃ i : Fin N, hammingDist w (t i) ≤ thr} =
      fpir k N thr := by
  set μ : Measure (Fin N → Template k) := Measure.pi fun _ : Fin N ↦ templateMeasure k
  set A : Set (Fin N → Template k) :=
    {t : Fin N → Template k | ∃ i : Fin N, hammingDist w (t i) ≤ thr}
  have hcompl : Aᶜ = Set.univ.pi fun _ : Fin N ↦ {u : Template k | thr < hammingDist w u} := by
    ext t; simp [A]
  have h1 := probReal_compl_eq_one_sub (μ := μ) A.toFinite.measurableSet
  rw [hcompl, Measure.real, Measure.pi_pi] at h1
  simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow] at h1
  have hsingle : ((templateMeasure k) {u : Template k | thr < hammingDist w u}).toReal =
      binomGtProb k halfProb thr := templateMeasure_real_Ioi_hammingDist w thr
  rw [hsingle] at h1
  rw [fpir_def]; linarith

/-- Across `Nminus` independent open-world identification trials against `N` uniform enrolled
templates, the probability that at least one trial yields a false positive match at distance
`≤ thr` from a fixed probe `w` equals `unenrolledBatchErrorProb k N Nminus thr`
(`\label{fpir_i}`). -/
theorem prob_unenrolled_batch_eq (k N Nminus thr : ℕ) (w : Template k) :
    (Measure.pi fun _ : Fin Nminus ↦ Measure.pi fun _ : Fin N ↦ templateMeasure k).real
      {db : Fin Nminus → Fin N → Template k |
        ∃ m : Fin Nminus, ∃ i : Fin N, hammingDist w (db m i) ≤ thr} =
      unenrolledBatchErrorProb k N Nminus thr := by
  set μ0 : Measure (Fin N → Template k) := Measure.pi fun _ : Fin N ↦ templateMeasure k
  set μ : Measure (Fin Nminus → Fin N → Template k) := Measure.pi fun _ : Fin Nminus ↦ μ0
  set A0 : Set (Fin N → Template k) :=
    {t : Fin N → Template k | ∃ i : Fin N, hammingDist w (t i) ≤ thr}
  set B : Set (Fin Nminus → Fin N → Template k) :=
    {db : Fin Nminus → Fin N → Template k |
      ∃ m : Fin Nminus, ∃ i : Fin N, hammingDist w (db m i) ≤ thr}
  have hcompl : Bᶜ = Set.univ.pi fun _ : Fin Nminus ↦ A0ᶜ := by ext db; simp [B, A0]
  have h1 := probReal_compl_eq_one_sub (μ := μ) B.toFinite.measurableSet
  rw [hcompl, Measure.real, Measure.pi_pi] at h1
  simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow] at h1
  have hsingle : (μ0 A0ᶜ).toReal = 1 - fpir k N thr := by
    change μ0.real A0ᶜ = 1 - fpir k N thr
    rw [probReal_compl_eq_one_sub A0.toFinite.measurableSet, prob_false_positive_eq_fpir]
  rw [hsingle] at h1
  rw [unenrolledBatchErrorProb_def]; linarith

/-! ### Part 2: Upper Bounds, Strict/Non-Strict Boundaries, and Linearized FPIR Bounds -/

/-- Non-negativity of `fnirNone`. -/
theorem fnirNone_nonneg (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    0 ≤ fnirNone k p N thr := by
  rw [fnirNone_def]
  exact mul_nonneg (binomGtProb_nonneg k p thr)
    (pow_nonneg (binomGtProb_nonneg k halfProb thr) (N - 1))

/-- Upper bound `fnirNone k p N thr ≤ 1`. -/
theorem fnirNone_le_one (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirNone k p N thr ≤ 1 := by
  rw [fnirNone_def]
  have h1 := binomGtProb_le_one k p thr
  have h2 := pow_le_one₀ (binomGtProb_nonneg k halfProb thr) (binomGtProb_le_one k halfProb thr)
    (n := N - 1)
  nlinarith [binomGtProb_nonneg k p thr, pow_nonneg (binomGtProb_nonneg k halfProb thr) (N - 1)]

/-- Non-strict upper bound `FNIR_n ≤ P(D > thr; p)` (`\label{eq:fnir_n}`). -/
theorem fnirNone_le_binomGtProb (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirNone k p N thr ≤ binomGtProb k p thr := by
  rw [fnirNone_def]
  have h1 := binomGtProb_nonneg k p thr
  have h2 := pow_le_one₀ (binomGtProb_nonneg k halfProb thr) (binomGtProb_le_one k halfProb thr)
    (n := N - 1)
  nlinarith

/-- Exact characterization of strict inequality in Eq. `\label{eq:fnir_n}`:
`FNIR_n < P(D > thr; p)` holds if and only if `thr < k`, `0 < p`, and `2 ≤ N`. -/
theorem fnirNone_lt_binomGtProb_iff (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirNone k p N thr < binomGtProb k p thr ↔ thr < k ∧ 0 < (p : ℝ) ∧ 2 ≤ N := by
  rw [fnirNone_def]
  have h0 := binomGtProb_nonneg k p thr
  constructor
  · intro hlt
    have hpos : 0 < binomGtProb k p thr := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) h0, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    obtain ⟨hthr, hp⟩ := (binomGtProb_pos_iff k p thr).mp hpos
    have hpow : binomGtProb k halfProb thr ^ (N - 1) < 1 := by nlinarith
    have hN1 : 1 ≤ N - 1 := by
      by_contra h0'
      have heq : N - 1 = 0 := by omega
      rw [heq, pow_zero] at hpow
      exact lt_irrefl 1 hpow
    exact ⟨hthr, hp, by omega⟩
  · rintro ⟨hthr, hp, hN⟩
    have hpos := (binomGtProb_pos_iff k p thr).mpr ⟨hthr, hp⟩
    have hpow := pow_lt_one₀ (binomGtProb_nonneg k halfProb thr)
      (binomGtProb_halfProb_lt_one k thr) (by omega : N - 1 ≠ 0)
    nlinarith

/-- `fnirConfusion k p N` is monotone non-decreasing in the threshold `thr` (`\label{fnir_i}`). -/
theorem monotone_fnirConfusion_thr (k : ℕ) (p : unitInterval) (N : ℕ) :
    Monotone (fnirConfusion k p N) := by
  intro thr₁ thr₂ hle
  rw [fnirConfusion_def, fnirConfusion_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) fun d _ _ ↦ ?_
  rw [binomEqProb_apply]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hterm1 : 0 ≤ (k.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (k - d) := by positivity
  have hpow := pow_le_one₀ (binomGtProb_nonneg k halfProb d) (binomGtProb_le_one k halfProb d)
    (n := N - 1)
  exact mul_nonneg hterm1 (sub_nonneg.mpr hpow)

/-- Non-strict upper bound `FNIR_i(thr) ≤ FNIR_i^∞` for all thresholds `thr` (`\label{fnir_i}`). -/
theorem fnirConfusion_le_fnirConfusionInf (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirConfusion k p N thr ≤ fnirConfusionInf k p N := by
  rw [fnirConfusionInf_def]
  rcases le_or_gt thr k with hle | hgt
  · exact monotone_fnirConfusion_thr k p N hle
  · rw [fnirConfusion_def, fnirConfusion_def,
      ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hgt.le)]
    have hzero : ∑ d ∈ Finset.Icc 1 thr \ Finset.Icc 1 k,
        binomEqProb k p d * (1 - binomGtProb k halfProb d ^ (N - 1)) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_Icc] at hd
      rw [binomEqProb_apply, Nat.choose_eq_zero_of_lt (by omega : k < d)]
      simp
    rw [hzero, zero_add]

/-- Exact characterization of strict inequality in Section `\label{fnir_i}`:
`FNIR_i(thr) < FNIR_i^∞` holds if and only if `thr < k`, `0 < p`, and `2 ≤ N`. -/
theorem fnirConfusion_lt_fnirConfusionInf_iff (k : ℕ) (p : unitInterval) (N thr : ℕ) :
    fnirConfusion k p N thr < fnirConfusionInf k p N ↔ thr < k ∧ 0 < (p : ℝ) ∧ 2 ≤ N := by
  constructor
  · intro hlt
    have hthr : thr < k := by
      by_contra hle
      have hge := monotone_fnirConfusion_thr k p N (not_lt.mp hle)
      rw [fnirConfusionInf_def] at hlt; linarith
    have hp : 0 < (p : ℝ) := by
      by_contra hp0
      have hp0' := le_antisymm (not_lt.mp hp0) p.2.1
      have hzero : ∀ t : ℕ, fnirConfusion k p N t = 0 := fun t ↦ by
        rw [fnirConfusion_def]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        simp only [Finset.mem_Icc] at hd
        rw [binomEqProb_apply, hp0', zero_pow (by omega : d ≠ 0)]; ring
      rw [fnirConfusionInf_def, hzero thr, hzero k] at hlt
      exact lt_irrefl 0 hlt
    have hN : 2 ≤ N := by
      by_contra hN2
      have hN1 : N - 1 = 0 := by omega
      have hzero : ∀ t : ℕ, fnirConfusion k p N t = 0 := fun t ↦ by
        rw [fnirConfusion_def]
        refine Finset.sum_eq_zero fun d _ ↦ by rw [hN1, pow_zero, sub_self, mul_zero]
      rw [fnirConfusionInf_def, hzero thr, hzero k] at hlt
      exact lt_irrefl 0 hlt
    exact ⟨hthr, hp, hN⟩
  · rintro ⟨hthr, hp, hN⟩
    rw [fnirConfusionInf_def, fnirConfusion_def, fnirConfusion_def,
      ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hthr.le)]
    have hkmem : k ∈ Finset.Icc 1 k \ Finset.Icc 1 thr :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by
        simp only [Finset.mem_Icc]; omega⟩
    have hnonneg : ∀ d ∈ Finset.Icc 1 k \ Finset.Icc 1 thr,
        0 ≤ binomEqProb k p d * (1 - binomGtProb k halfProb d ^ (N - 1)) := by
      intro d _
      rw [binomEqProb_apply]
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      have h1 : 0 ≤ (k.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (k - d) := by positivity
      have h2 := pow_le_one₀ (binomGtProb_nonneg k halfProb d) (binomGtProb_le_one k halfProb d)
        (n := N - 1)
      exact mul_nonneg h1 (sub_nonneg.mpr h2)
    have hkpos : 0 < binomEqProb k p k * (1 - binomGtProb k halfProb k ^ (N - 1)) := by
      rw [binomEqProb_apply, Nat.choose_self, Nat.sub_self, pow_zero]
      have hgt0 : binomGtProb k halfProb k = 0 := by
        by_contra hne
        have hlt := ((binomGtProb_pos_iff k halfProb k).mp
          (lt_of_le_of_ne (binomGtProb_nonneg k halfProb k) (Ne.symm hne))).1
        omega
      rw [hgt0, zero_pow (by omega : N - 1 ≠ 0)]
      simp only [Nat.cast_one, one_mul, mul_one, sub_zero]
      exact pow_pos hp k
    have hsumpos := Finset.sum_pos' hnonneg ⟨k, hkmem, hkpos⟩
    linarith

/-- `fpir k N` is monotone non-decreasing in the threshold `thr` (`\label{fpir_i}`). -/
theorem monotone_fpir_thr (k N : ℕ) : Monotone (fpir k N) := by
  intro thr₁ thr₂ hle
  rw [fpir_def, fpir_def]
  have hgt : binomGtProb k halfProb thr₂ ≤ binomGtProb k halfProb thr₁ := by
    rw [binomGtProb_def, binomGtProb_def]
    exact measureReal_mono (Ioi_subset_Ioi hle)
  have hpow := pow_le_pow_left₀ (binomGtProb_nonneg k halfProb thr₂) hgt N
  linarith

/-- `fun k ↦ fpir k N thr` is antitone in the bit length `k` (`\label{fpir_i}`). -/
theorem antitone_fpir_k (N thr : ℕ) : Antitone (fun k ↦ fpir k N thr) := by
  intro k₁ k₂ hle
  dsimp only
  rw [fpir_def, fpir_def]
  have hgt : binomGtProb k₁ halfProb thr ≤ binomGtProb k₂ halfProb thr := by
    rw [binomGtProb_def, binomGtProb_def, show Ioi thr = {d : ℕ | (thr : ℝ) < (d : ℝ)} by
      ext d; simp [Nat.cast_lt]]
    exact binomial_real_gt_le_of_le hle halfProb (thr : ℝ)
  have hpow := pow_le_pow_left₀ (binomGtProb_nonneg k₁ halfProb thr) hgt N
  linarith

/-- Complementary representation `FPIR = 1 - (1 - P(D ≤ thr; 1/2))^N` (`\label{fpir_i}`). -/
theorem fpir_eq_one_sub_one_sub_binomLeProb_pow (k N thr : ℕ) :
    fpir k N thr = 1 - (1 - binomLeProb k halfProb thr) ^ N := by
  rw [fpir_def, binomGtProb_def, binomLeProb_def, show Ioi thr = (Iic thr)ᶜ by ext d; simp,
    probReal_compl_eq_one_sub measurableSet_Iic]

/-- Bernoulli linear upper bound `FPIR ≤ N * P(D ≤ thr; 1/2)` (`\label{fpir_i}`). -/
theorem fpir_le_mul_binomLeProb (k N thr : ℕ) :
    fpir k N thr ≤ (N : ℝ) * binomLeProb k halfProb thr := by
  rw [fpir_eq_one_sub_one_sub_binomLeProb_pow]
  set q : ℝ := binomLeProb k halfProb thr
  have hq1 : q ≤ 1 := by
    rw [show q = Bin(k, halfProb).real (Iic thr) from binomLeProb_def k halfProb thr]
    exact measureReal_le_one _ _
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) N
  rw [show 1 + -q = 1 - q by ring] at hbern
  linarith

/-- Bernoulli linear upper bound `1 - (1 - FPIR)^{N⁻} ≤ N * N⁻ * P(D ≤ thr; 1/2)`
(`\label{fpir_i}`). -/
theorem unenrolledBatchErrorProb_le_mul_binomLeProb (k N Nminus thr : ℕ) :
    unenrolledBatchErrorProb k N Nminus thr ≤
      (N : ℝ) * (Nminus : ℝ) * binomLeProb k halfProb thr := by
  rw [unenrolledBatchErrorProb_def]
  set r : ℝ := fpir k N thr
  have hr1 : r ≤ 1 := by
    rw [show r = 1 - binomGtProb k halfProb thr ^ N from fpir_def k N thr]
    linarith [pow_nonneg (binomGtProb_nonneg k halfProb thr) N]
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -r by linarith) Nminus
  rw [show 1 + -r = 1 - r by ring] at hbern
  have hstep1 : 1 - (1 - r) ^ Nminus ≤ (Nminus : ℝ) * r := by linarith
  calc 1 - (1 - r) ^ Nminus
      ≤ (Nminus : ℝ) * r := hstep1
    _ ≤ (Nminus : ℝ) * ((N : ℝ) * binomLeProb k halfProb thr) :=
        mul_le_mul_of_nonneg_left (fpir_le_mul_binomLeProb k N thr) (Nat.cast_nonneg Nminus)
    _ = (N : ℝ) * (Nminus : ℝ) * binomLeProb k halfProb thr := by ring

/-! ### Part 3: Normal Approximation Tail Inversion (`\label{eq:FPIR_approx}`) -/

/-- For `0 < η < 1`, the standard normal upper-tail quantile `stdNormalUpperInv η` satisfies
`P(Y > stdNormalUpperInv η) = η` for `Y ~ N(0, 1)` (`\label{fpir_i}`). -/
theorem measureReal_Ioi_stdNormalUpperInv {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    (gaussianReal 0 1).real (Ioi (stdNormalUpperInv η)) = η := by
  rw [stdNormalUpperInv_def,
    show Ioi ((gaussianReal 0 1).quantile (1 - η)) =
      (Iic ((gaussianReal 0 1).quantile (1 - η)))ᶜ by ext x; simp,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hcdf := Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1)
    (show 0 < 1 - η by linarith) (show 1 - η < 1 by linarith)
  linarith

/-- Equivalence between the Gaussian false-positive tail inequality
`N * N⁻ * P_{N(k/2, k/4)}(X ≤ thr) < γ` and the explicit upper-tail quantile bound
`thr < k / 2 - f⁻¹(γ / (N * N⁻)) * √(k / 4)` (Eq. `\label{eq:FPIR_approx}`). -/
theorem gaussian_fpir_tail_lt_iff {k N Nminus thr : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hNm : 1 ≤ Nminus)
    (hγ0 : 0 < γ) (hγ1 : γ < (N : ℝ) * (Nminus : ℝ)) :
    (thr : ℝ) < fpirNormalThresholdBound γ N Nminus k ↔
      (N : ℝ) * (Nminus : ℝ) *
        (gaussianReal ((k : ℝ) / 2) ⟨(k : ℝ) / 4, by positivity⟩).real (Iic (thr : ℝ)) < γ := by
  set m : ℝ := (k : ℝ) / 2
  set v : ℝ≥0 := ⟨(k : ℝ) / 4, by positivity⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_coe : (v : ℝ) = (k : ℝ) / 4 := rfl
  have hv : v ≠ 0 := fun hveq ↦ by
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal hveq
    linarith
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := by rw [Real.sqrt_pos]; linarith
  have hNNpos : 0 < (N : ℝ) * (Nminus : ℝ) := by positivity
  set η : ℝ := γ / ((N : ℝ) * (Nminus : ℝ))
  have hη0 : 0 < η := div_pos hγ0 hNNpos
  have hη1 : η < 1 := (div_lt_one hNNpos).mpr hγ1
  set z : ℝ := stdNormalUpperInv η
  have hgauss : (gaussianReal m v).real (Iic (thr : ℝ)) =
      1 - cdf (gaussianReal 0 1) ((m - (thr : ℝ)) / Real.sqrt (v : ℝ)) := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv (thr : ℝ)]
    have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg
      (((thr : ℝ) - m) / Real.sqrt (v : ℝ))
    rw [show -(((thr : ℝ) - m) / Real.sqrt (v : ℝ)) = (m - (thr : ℝ)) / Real.sqrt (v : ℝ) by
      ring] at hsym
    linarith
  have hquant : 1 - cdf (gaussianReal 0 1) z = η := by
    have hioi := measureReal_Ioi_stdNormalUpperInv hη0 hη1
    rw [show stdNormalUpperInv η = z from rfl, show Ioi z = (Iic z)ᶜ by ext x; simp,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real] at hioi
    exact hioi
  rw [fpirNormalThresholdBound_def, hgauss]
  change (thr : ℝ) < m - z * Real.sqrt (v : ℝ) ↔
    (N : ℝ) * (Nminus : ℝ) *
      (1 - cdf (gaussianReal 0 1) ((m - (thr : ℝ)) / Real.sqrt (v : ℝ))) < γ
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  constructor
  · intro hlt
    have hcdf := hmono ((lt_div_iff₀ hsqrt_pos).mpr (by linarith : z * Real.sqrt (v : ℝ) < m - thr))
    exact (lt_div_iff₀' hNNpos).mp (by linarith)
  · intro hlt
    have hlt3 := (lt_div_iff₀' hNNpos).mpr hlt
    have hlt2 := hmono.lt_iff_lt.mp (by linarith : cdf (gaussianReal 0 1) z <
      cdf (gaussianReal 0 1) ((m - (thr : ℝ)) / Real.sqrt (v : ℝ)))
    have hlt1 := (lt_div_iff₀ hsqrt_pos).mp hlt2
    linarith

/-! ### Part 4: Optimal `FNIR_n` Threshold and `Algorithm 1` Soundness & Termination -/

/-- For `0 ≤ β`, `fnirOptThreshold β p k ≤ k`. -/
theorem fnirOptThreshold_le_self {β : ℝ} (hβ : 0 ≤ β) (p : unitInterval) (k : ℕ) :
    fnirOptThreshold β p k ≤ k := by
  rw [fnirOptThreshold_def]
  refine Nat.sInf_le ⟨le_rfl, ?_⟩
  have hzero : binomGtProb k p k = 0 := by
    by_contra hne
    have hlt := ((binomGtProb_pos_iff k p k).mp
      (lt_of_le_of_ne (binomGtProb_nonneg k p k) (Ne.symm hne))).1
    omega
  linarith

/-- For `0 ≤ β`, `fnirOptThreshold β p k` satisfies `P(D > thr; p) ≤ β` (`\label{eq:fnir_n}`). -/
theorem binomGtProb_fnirOptThreshold_le {β : ℝ} (hβ : 0 ≤ β) (p : unitInterval) (k : ℕ) :
    binomGtProb k p (fnirOptThreshold β p k) ≤ β := by
  rw [fnirOptThreshold_def]
  have hzero : binomGtProb k p k = 0 := by
    by_contra hne
    have hlt := ((binomGtProb_pos_iff k p k).mp
      (lt_of_le_of_ne (binomGtProb_nonneg k p k) (Ne.symm hne))).1
    omega
  have hne : {thr : ℕ | thr ≤ k ∧ binomGtProb k p thr ≤ β}.Nonempty :=
    ⟨k, ⟨le_rfl, by linarith⟩⟩
  exact (Nat.sInf_mem hne).2

/-- For `0 ≤ β`, `fnirOptThreshold β p k` guarantees `FNIR_n ≤ β` (`\label{eq:fnir_n}`). -/
theorem fnirNone_fnirOptThreshold_le {β : ℝ} (hβ : 0 ≤ β) (p : unitInterval) (N k : ℕ) :
    fnirNone k p N (fnirOptThreshold β p k) ≤ β :=
  (fnirNone_le_binomGtProb k p N _).trans (binomGtProb_fnirOptThreshold_le hβ p k)

/-- Minimality of `fnirOptThreshold β p k`: any `thr < fnirOptThreshold β p k` violates
`P(D > thr; p) ≤ β` (`\label{eq:fnir_n}`). -/
theorem lt_binomGtProb_of_lt_fnirOptThreshold {β : ℝ} (hβ : 0 ≤ β) (p : unitInterval) {k thr : ℕ}
    (hlt : thr < fnirOptThreshold β p k) :
    β < binomGtProb k p thr := by
  by_contra hle
  have hsInf : fnirOptThreshold β p k ≤ thr := by
    rw [fnirOptThreshold_def]
    exact Nat.sInf_le ⟨le_trans hlt.le (fnirOptThreshold_le_self hβ p k), not_lt.mp hle⟩
  omega

/-- Soundness of Algorithm `\label{alg:search}`: whenever `searchFrom` returns `(k, thr)` with
`thr < thr₁(k)`, the pair satisfies `k₀ ≤ k`, `thr = fnirOptThreshold β p k ≤ k`,
`FNIR_n ≤ β`, and the Gaussian FPIR threshold condition (`\label{alg:search}`). -/
theorem searchFrom_sound {β γ : ℝ} {N Nminus : ℕ} {p : unitInterval} :
    ∀ {fuel k₀ k thr : ℕ},
      searchFrom β γ N Nminus p fuel k₀ = (k, thr) →
      0 ≤ β →
      (thr : ℝ) < fpirNormalThresholdBound γ N Nminus k →
      k₀ ≤ k ∧ thr = fnirOptThreshold β p k ∧ thr ≤ k ∧
        fnirNone k p N thr ≤ β ∧ (thr : ℝ) < fpirNormalThresholdBound γ N Nminus k
  | 0, k₀, k, thr, hres, hβ, hfp => by
      rw [searchFrom_zero] at hres; cases hres
      exact ⟨le_rfl, rfl, fnirOptThreshold_le_self hβ p k₀,
        fnirNone_fnirOptThreshold_le hβ p N k₀, hfp⟩
  | fuel + 1, k₀, k, thr, hres, hβ, hfp => by
      rw [searchFrom_succ] at hres
      split_ifs at hres with hcond
      · cases hres
        exact ⟨le_rfl, rfl, fnirOptThreshold_le_self hβ p k₀,
          fnirNone_fnirOptThreshold_le hβ p N k₀, hfp⟩
      · obtain ⟨hk, hthr, hle, hfn, hfp'⟩ := searchFrom_sound hres hβ hfp
        exact ⟨by omega, hthr, hle, hfn, hfp'⟩

private lemma searchFrom_terminates_of_exists_step
    {β γ : ℝ} {N Nminus : ℕ} {p : unitInterval} :
    ∀ (fuel k₀ : ℕ),
      (∃ m ≤ fuel,
        (fnirOptThreshold β p (k₀ + m) : ℝ) < fpirNormalThresholdBound γ N Nminus (k₀ + m)) →
      let res := searchFrom β γ N Nminus p fuel k₀
      (res.2 : ℝ) < fpirNormalThresholdBound γ N Nminus res.1
  | 0, k₀, ⟨m, hm, hex⟩ => by
      have hm0 : m = 0 := by omega
      subst hm0; rw [searchFrom_zero]; exact hex
  | fuel + 1, k₀, ⟨m, hm, hex⟩ => by
      dsimp only; rw [searchFrom_succ]
      split_ifs with hcond
      · exact hcond
      · rcases eq_or_ne m 0 with rfl | hm0
        · simp only [add_zero] at hex; exact absurd hex hcond
        · refine searchFrom_terminates_of_exists_step fuel (k₀ + 1) ⟨m - 1, by omega, ?_⟩
          have hidx : (k₀ + 1) + (m - 1) = k₀ + m := by omega
          rwa [hidx]

/-- Termination of Algorithm `\label{alg:search}`: for every positive `FNIR_n` tolerance `β > 0`,
positive `FPIR` tolerance `γ ∈ (0, N * N⁻)`, and noise rate `p < 1 / 2`, there exists a finite
step budget `fuel` for which `searchFrom` terminates at a valid `(k, thr)` pair
(`\label{alg:search}`). -/
theorem exists_fuel_searchFrom_terminates {β γ : ℝ} {N Nminus : ℕ} {p : unitInterval}
    (hβ : 0 < β) (hp : (p : ℝ) < 1 / 2) (k₀ : ℕ) :
    ∃ fuel : ℕ,
      let res := searchFrom β γ N Nminus p fuel k₀
      (res.2 : ℝ) < fpirNormalThresholdBound γ N Nminus res.1 := by
  set z : ℝ := stdNormalUpperInv (γ / ((N : ℝ) * (Nminus : ℝ)))
  rcases eq_or_lt_of_le p.2.1 with hp0 | hppos
  · obtain ⟨K0, hK0⟩ := exists_nat_gt (max (k₀ : ℝ) ((2 * |z| + 2) ^ 2))
    have hK0_ge : k₀ ≤ K0 :=
      (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hK0)).le
    have hidx : k₀ + (K0 - k₀) = K0 := by omega
    refine ⟨K0 - k₀, searchFrom_terminates_of_exists_step (K0 - k₀) k₀ ⟨K0 - k₀, le_rfl, ?_⟩⟩
    rw [hidx]
    have hthr0 : fnirOptThreshold β p K0 = 0 := by
      rw [fnirOptThreshold_def]
      refine le_antisymm (Nat.sInf_le ⟨Nat.zero_le K0, ?_⟩) (Nat.zero_le _)
      have hnot : ¬ (0 < binomGtProb K0 p 0) := by
        rw [binomGtProb_pos_iff]
        rintro ⟨_, hp'⟩
        linarith
      linarith [le_antisymm (not_lt.mp hnot) (binomGtProb_nonneg K0 p 0)]
    rw [hthr0, Nat.cast_zero, fpirNormalThresholdBound_def]
    change 0 < (K0 : ℝ) / 2 - z * Real.sqrt ((K0 : ℝ) / 4)
    have hK0_pos : (0 : ℝ) < (K0 : ℝ) := lt_of_le_of_lt (by positivity) hK0
    have hsqrt_gt : 2 * |z| + 2 < Real.sqrt (K0 : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |z| + 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (lt_of_le_of_lt (le_max_right _ _) hK0)
    rw [Real.sqrt_div hK0_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hz_le := le_abs_self z
    have hsq_eq := (Real.mul_self_sqrt hK0_pos.le).symm
    nlinarith [Real.sqrt_nonneg (K0 : ℝ)]
  · set δ : ℝ := min 1 ((1 / 2 - (p : ℝ)) / (2 * (p : ℝ)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    set c : ℝ := (1 + δ) * (p : ℝ)
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < 1 / 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (p : ℝ))).mp
        (min_le_right (1 : ℝ) ((1 / 2 - (p : ℝ)) / (2 * (p : ℝ))))
      dsimp only [c]; linarith
    set rate : ℝ := (p : ℝ) * δ ^ 2 / 3
    have hrate_pos : 0 < rate := by positivity
    have hgap_pos : 0 < 1 / 2 - c := by linarith
    obtain ⟨K0, hK0⟩ := exists_nat_gt
      (max (k₀ : ℝ) (max (β⁻¹ / rate) (((|z| + 2) / (1 / 2 - c)) ^ 2)))
    have hK0_ge : k₀ ≤ K0 :=
      (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hK0)).le
    have hidx : k₀ + (K0 - k₀) = K0 := by omega
    refine ⟨K0 - k₀, searchFrom_terminates_of_exists_step (K0 - k₀) k₀ ⟨K0 - k₀, le_rfl, ?_⟩⟩
    rw [hidx]
    set thr : ℕ := Nat.floor (c * (K0 : ℝ))
    have hthr_le : (thr : ℝ) ≤ c * (K0 : ℝ) := Nat.floor_le (by positivity)
    have hK0_nonneg : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
    have hthr_le_K0 : thr ≤ K0 := Nat.cast_le.mp (le_trans hthr_le (by nlinarith))
    have htail : binomGtProb K0 p thr ≤ β := by
      rw [binomGtProb_def]
      have hsub : Ioi thr ⊆ {d : ℕ | (1 + δ) * ((p : ℝ) * (K0 : ℝ)) < (d : ℝ)} := by
        intro d hd
        have hd1 : (thr : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (mem_Ioi.mp hd))
        have hfl : c * (K0 : ℝ) < (thr : ℝ) + 1 := Nat.lt_floor_add_one _
        have hck : (1 + δ) * ((p : ℝ) * (K0 : ℝ)) = c * (K0 : ℝ) := by dsimp only [c]; ring
        rw [hck]; exact lt_of_lt_of_le hfl hd1
      have hchernoff := binomial_real_gt_one_add_mul_le_exp_div_three K0 p hδ_pos.le hδ_le1
      rw [show -((p : ℝ) * (K0 : ℝ)) * δ ^ 2 / 3 = -(rate * (K0 : ℝ)) by
        dsimp only [rate]; ring] at hchernoff
      have hrx : β⁻¹ < rate * (K0 : ℝ) := by
        have h1 := (div_lt_iff₀ hrate_pos).mp
          (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hK0)
        linarith
      have hexp_lt : Real.exp (-(rate * (K0 : ℝ))) < β := by
        rw [Real.exp_neg]
        have hlin : β⁻¹ < Real.exp (rate * (K0 : ℝ)) := by
          linarith [Real.add_one_le_exp (rate * (K0 : ℝ))]
        calc (Real.exp (rate * (K0 : ℝ)))⁻¹
            < (β⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hβ) hlin
          _ = β := inv_inv β
      exact ((measureReal_mono hsub (μ := Bin(K0, p))).trans hchernoff).trans hexp_lt.le
    have hopt_le : (fnirOptThreshold β p K0 : ℝ) ≤ c * (K0 : ℝ) := by
      have hle_nat : fnirOptThreshold β p K0 ≤ thr := by
        rw [fnirOptThreshold_def]; exact Nat.sInf_le ⟨hthr_le_K0, htail⟩
      exact (Nat.cast_le.mpr hle_nat).trans hthr_le
    rw [fpirNormalThresholdBound_def]
    change (fnirOptThreshold β p K0 : ℝ) < (K0 : ℝ) / 2 - z * Real.sqrt ((K0 : ℝ) / 4)
    have hK0_pos : (0 : ℝ) < (K0 : ℝ) := lt_of_le_of_lt (by positivity) hK0
    have hsqrt_gt : (|z| + 2) / (1 / 2 - c) < Real.sqrt (K0 : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (|z| + 2) / (1 / 2 - c))]
      exact Real.sqrt_lt_sqrt (by positivity)
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK0)
    have hsqrt_mul : |z| + 2 < (1 / 2 - c) * Real.sqrt (K0 : ℝ) := by
      have h1 := (div_lt_iff₀ hgap_pos).mp hsqrt_gt; linarith
    rw [Real.sqrt_div hK0_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hz_le := le_abs_self z
    have hsq_eq := (Real.mul_self_sqrt hK0_pos.le).symm
    exact lt_of_le_of_lt hopt_le (by nlinarith [Real.sqrt_nonneg (K0 : ℝ)])

/-! ### Part 5: Section 6 Analytical Identities -/

/-- Reciprocal inversion of the linear scaling law `log₂ N = a * k + b` (`a ≠ 0`) into
`k = (1 / a) * log₂ N + (-b / a)` (`\label{getting-slope-coefficients-as-a-function-of-noise}`). -/
theorem reciprocal_linear_relation {N : ℕ} {k a b : ℝ}
    (h : Real.logb 2 (N : ℝ) = a * k + b) (ha : a ≠ 0) :
    k = (1 / a) * Real.logb 2 (N : ℝ) + (-b / a) := by
  calc k = (a * k + b - b) / a := by field_simp; ring
    _ = (Real.logb 2 (N : ℝ) - b) / a := by rw [h]
    _ = (1 / a) * Real.logb 2 (N : ℝ) + (-b / a) := by ring

/-- Zero-noise evaluation `A(0) = 2.17` of the empirical cubic slope polynomial
(`\label{getting-slope-coefficients-as-a-function-of-noise}`). -/
theorem slopePolyA_zero : slopePolyA 0 = 2.17 := by
  rw [slopePolyA_def]; norm_num

/-- Zero-noise evaluation `B(0) = 12.1` of the empirical cubic intercept polynomial
(`\label{getting-slope-coefficients-as-a-function-of-noise}`). -/
theorem interceptPolyB_zero : interceptPolyB 0 = 12.1 := by
  rw [interceptPolyB_def]; norm_num

/-- Decimal logarithm bounds `6 < log₁₀(2²⁰) < 6.1` justifying `log₁₀(2^{40/2}) ≈ 6` in
Section `\label{paccept-fn-pk}`. -/
theorem log10_two_pow_twenty_bounds :
    6 < Real.logb 10 ((2 : ℝ) ^ (20 : ℝ)) ∧ Real.logb 10 ((2 : ℝ) ^ (20 : ℝ)) < 6.1 := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [show (2 : ℝ) ^ (20 : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_num, Real.logb]
  constructor
  · rw [lt_div_iff₀ hlog10]
    have h1 : (6 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ (6 : ℕ)) := by
      symm; exact Real.log_pow 10 6
    rw [h1]; exact Real.log_lt_log (by positivity) (by norm_num)
  · rw [div_lt_iff₀ hlog10]
    have h1 : (10 : ℝ) * Real.log ((2 : ℝ) ^ (20 : ℕ)) =
        Real.log (((2 : ℝ) ^ (20 : ℕ)) ^ (10 : ℕ)) := by
      symm; exact Real.log_pow ((2 : ℝ) ^ (20 : ℕ)) 10
    have h2 : (61 : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ (61 : ℕ)) := by
      symm; exact Real.log_pow 10 61
    have h3 : Real.log (((2 : ℝ) ^ (20 : ℕ)) ^ (10 : ℕ)) < Real.log ((10 : ℝ) ^ (61 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    by_contra hge
    have hmul := mul_le_mul_of_nonneg_left (not_lt.mp hge) (show (0 : ℝ) ≤ 10 by norm_num)
    have h61 : (10 : ℝ) * (6.1 * Real.log 10) = 61 * Real.log 10 := by ring
    rw [h61] at hmul
    linarith

end Papers.arxiv_2312_00019
