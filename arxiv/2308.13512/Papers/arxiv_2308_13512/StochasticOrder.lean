module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kanas, Krzysztof Rzadca, "A
   Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items",
   arXiv:2308.13512, https://arxiv.org/abs/2308.13512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2308_13512.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Bernoulli.Cdf
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Quantile

/-!
# Proof of Correctness (Viability) of RPAP

This module formalizes Section 5 (and the corresponding appendix proofs) of
Tomasz Kanas and Krzysztof Rzadca,
*A Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items*
(`arXiv:2308.13512`):

* Section 5.1 (Lemma, L445): viability of confident and minor item bins via deterministic sum
  bounds and Chebyshev's inequality.
* Section 5.2 (Lemmas `lem_bern_poiss`, `lem_cdf_sum`, `stochmajorizationlem`, and the scaled
  Poisson viability equivalence): stochastic majorization of scaled Bernoulli sums by scaled
  Poisson sums, and viability of standard item bins.
* Overall RPAP correctness theorem: `rpap_isViablePacking`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

public section

namespace Papers.arxiv_2308_13512

/-! ### Support, mean, and variance of scaled Bernoulli bins -/

/-- The support of `scaledBernoulliLaw p s` lies in `[0, s]` when `0 ≤ s`. -/
theorem ae_mem_Icc_scaledBernoulliLaw (p : I) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂(scaledBernoulliLaw p s), x ∈ Icc (0 : ℝ) s := by
  rw [ae_iff, scaledBernoulliLaw_eq_bernoulliMeasure]
  have hset : {a : ℝ | a ∉ Icc (0 : ℝ) s} = (Icc (0 : ℝ) s)ᶜ := rfl
  rw [hset]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl
    (by simp [hs]) (by simp [hs])

/-- A `BernoulliItem` load lies almost surely in `[0, x.s]`. -/
theorem ae_mem_Icc_bernoulliItem_law (x : BernoulliItem) :
    ∀ᵐ t ∂x.law, t ∈ Icc (0 : ℝ) x.s := by
  rw [x.law_eq]
  exact ae_mem_Icc_scaledBernoulliLaw x.prob x.hs_pos.le

/-- The load of a bin lies almost surely in `[0, ∑_{x ∈ bin} x.s]`. -/
theorem ae_mem_Icc_binLaw (bin : List BernoulliItem) :
    ∀ᵐ t ∂(binLaw bin), t ∈ Icc (0 : ℝ) (bin.map BernoulliItem.s).sum := by
  induction bin with
  | nil =>
    simp only [binLaw_nil, List.map_nil, List.sum_nil]
    rw [ae_iff]
    have hset : {a : ℝ | a ∉ Icc (0 : ℝ) 0} = (Icc (0 : ℝ) 0)ᶜ := rfl
    rw [hset, Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp
  | cons x xs ih =>
    simp only [binLaw_cons, List.map_cons, List.sum_cons]
    have hadd : x.law ∗ binLaw xs =
        (x.law.prod (binLaw xs)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
    rw [hadd]
    have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (x.law.prod (binLaw xs)) :=
      (measurable_fst.add measurable_snd).aemeasurable
    refine (ae_map_iff hmeas measurableSet_Icc).mpr ?_
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(x.law.prod (binLaw xs)), p.1 ∈ Icc (0 : ℝ) x.s :=
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_Icc_bernoulliItem_law x)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(x.law.prod (binLaw xs)),
        p.2 ∈ Icc (0 : ℝ) (xs.map BernoulliItem.s).sum :=
      Measure.quasiMeasurePreserving_snd.ae ih
    filter_upwards [h1, h2] with p ⟨h1l, h1u⟩ ⟨h2l, h2u⟩
    exact ⟨by linarith, by linarith⟩

/-- A bin load is nonnegative almost surely. -/
theorem ae_nonneg_binLaw (bin : List BernoulliItem) :
    ∀ᵐ t ∂(binLaw bin), 0 ≤ t :=
  (ae_mem_Icc_binLaw bin).mono fun _ h ↦ h.1

/-- A bin load is bounded above by the sum of item sizes almost surely. -/
theorem ae_le_sum_sizes_binLaw (bin : List BernoulliItem) :
    ∀ᵐ t ∂(binLaw bin), t ≤ (bin.map BernoulliItem.s).sum :=
  (ae_mem_Icc_binLaw bin).mono fun _ h ↦ h.2

/-- Every bin load belongs to `L²`. -/
theorem memLp_id_binLaw (bin : List BernoulliItem) :
    MemLp (id : ℝ → ℝ) 2 (binLaw bin) := by
  refine MemLp.of_bound aestronglyMeasurable_id (bin.map BernoulliItem.s).sum ?_
  filter_upwards [ae_mem_Icc_binLaw bin] with t ⟨ht0, ht1⟩
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

/-- Every bin load is integrable. -/
theorem integrable_id_binLaw (bin : List BernoulliItem) :
    Integrable (id : ℝ → ℝ) (binLaw bin) :=
  (memLp_id_binLaw bin).integrable one_le_two

/-- Every single `BernoulliItem` load belongs to `L²`. -/
theorem memLp_id_bernoulliItem_law (x : BernoulliItem) :
    MemLp (id : ℝ → ℝ) 2 x.law := by
  simpa [binLaw_singleton] using memLp_id_binLaw [x]

/-- Integral of any function against `scaledBernoulliLaw p s`. -/
theorem integral_scaledBernoulliLaw (p : I) (s : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(scaledBernoulliLaw p s) = (p : ℝ) * f s + (1 - (p : ℝ)) * f 0 := by
  rw [scaledBernoulliLaw_eq_bernoulliMeasure, ProbabilityTheory.integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- The mean of a single `BernoulliItem` load is `x.p * x.s`. -/
theorem integral_id_bernoulliItem_law (x : BernoulliItem) :
    ∫ t, t ∂x.law = x.expected := by
  rw [x.law_eq, x.expected_eq]
  have h := integral_scaledBernoulliLaw x.prob x.s id
  simpa using h

/-- The variance of a single `BernoulliItem` load is `x.s ^ 2 * x.p * (1 - x.p)`. -/
theorem variance_id_bernoulliItem_law (x : BernoulliItem) :
    variance (id : ℝ → ℝ) x.law = x.s ^ 2 * x.p * (1 - x.p) := by
  rw [variance_eq_sub (memLp_id_bernoulliItem_law x)]
  have h1 : ∫ t, t ∂x.law = x.p * x.s := by
    rw [integral_id_bernoulliItem_law, x.expected_eq]
  have h2 : ∫ t, t ^ 2 ∂x.law = x.p * x.s ^ 2 := by
    rw [x.law_eq]
    have h := integral_scaledBernoulliLaw x.prob x.s (fun t ↦ t ^ 2)
    simpa using h
  change (∫ t, t ^ 2 ∂x.law) - (∫ t, t ∂x.law) ^ 2 = x.s ^ 2 * x.p * (1 - x.p)
  rw [h2, h1]
  ring

/-- The mean of a convolution of integrable probability measures is the sum of their means. -/
theorem integral_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν) :
    ∫ t, t ∂(μ ∗ ν) = (∫ a, a ∂μ) + (∫ b, b ∂ν) := by
  have hdef : μ ∗ ν = (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) :=
    (show Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) by fun_prop).aemeasurable
  rw [hdef]
  have hmap : ∫ t, t ∂((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) =
      ∫ p : ℝ × ℝ, p.1 + p.2 ∂(μ.prod ν) :=
    integral_map hm (f := fun t : ℝ ↦ t) aestronglyMeasurable_id
  rw [hmap]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) := hμ.comp_fst ν
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := hν.comp_snd μ
  rw [integral_add h1 h2, integral_prod_symm _ h1, integral_prod _ h2]
  simp [integral_const]

/-- The variance of a convolution of `L²` probability measures is the sum of their variances. -/
theorem variance_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) (hν : MemLp (id : ℝ → ℝ) 2 ν) :
    variance (id : ℝ → ℝ) (μ ∗ ν) = variance (id : ℝ → ℝ) μ + variance (id : ℝ → ℝ) ν := by
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) :=
    (show Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) by fun_prop).aemeasurable
  rw [Measure.conv, variance_map aemeasurable_id hm]
  have hfn : (id ∘ fun p : ℝ × ℝ ↦ p.1 + p.2) = (fun p : ℝ × ℝ ↦ id p.1 + id p.2) := rfl
  rw [hfn]
  exact ProbabilityTheory.variance_add_prod hμ hν

/-- The expected load of a bin is the sum of `p_i * s_i` over its items. -/
theorem integral_id_binLaw (bin : List BernoulliItem) :
    ∫ t, t ∂(binLaw bin) = (bin.map BernoulliItem.expected).sum := by
  induction bin with
  | nil => simp [binLaw_nil]
  | cons x xs ih =>
    rw [binLaw_cons, integral_id_conv ((memLp_id_bernoulliItem_law x).integrable one_le_two)
      (integrable_id_binLaw xs), integral_id_bernoulliItem_law, ih, List.map_cons, List.sum_cons]

/-- The variance of a bin load is `∑_{i ∈ bin} s_i² p_i (1 - p_i)`. -/
theorem variance_id_binLaw (bin : List BernoulliItem) :
    variance (id : ℝ → ℝ) (binLaw bin) = (bin.map fun x ↦ x.s ^ 2 * x.p * (1 - x.p)).sum := by
  induction bin with
  | nil =>
    rw [variance_eq_sub (memLp_id_binLaw [])]
    simp [binLaw_nil]
  | cons x xs ih =>
    rw [binLaw_cons, variance_id_conv (memLp_id_bernoulliItem_law x) (memLp_id_binLaw xs),
      variance_id_bernoulliItem_law, ih, List.map_cons, List.sum_cons]

/-! ### Section 5.1: Viability of confident and minor items -/

/-- Confident bin viability: if `∑_{i ∈ bin} s_i ≤ 1`, then `P(B > 1) = 0 ≤ α`. -/
theorem overflowProb_eq_zero_of_sum_sizes_le_one {bin : List BernoulliItem}
    (hsum : (bin.map BernoulliItem.s).sum ≤ 1) :
    overflowProb bin = 0 := by
  rw [overflowProb_eq, Measure.real]
  have hzero : binLaw bin (Ioi 1) = 0 := by
    have hae : ∀ᵐ t ∂(binLaw bin), t ∉ Ioi (1 : ℝ) :=
      (ae_le_sum_sizes_binLaw bin).mono fun _ ht ↦ not_lt.mpr (ht.trans hsum)
    have hset : {t : ℝ | ¬ t ∉ Ioi (1 : ℝ)} = Ioi (1 : ℝ) := by ext t; simp
    rw [← hset]
    exact ae_iff.mp hae
  simp [hzero]

/-- Any bin whose item sizes sum to at most `1` is viable for any `α ≥ 0`. -/
theorem isViableBin_of_sum_sizes_le_one {α : ℝ} (hα : 0 ≤ α) {bin : List BernoulliItem}
    (hsum : (bin.map BernoulliItem.s).sum ≤ 1) :
    IsViableBin α bin := by
  rw [isViableBin_iff, overflowProb_eq_zero_of_sum_sizes_le_one hsum]
  exact hα

/-- Minor bin viability (Section 5.1, Chebyshev bound): if every item in `bin` has
`s_i ≤ s_min` and `∑ p_i s_i ≤ μ_0`, then `P(B > 1) ≤ α`. -/
theorem isViableBin_minor (P : RPAPParams) {bin : List BernoulliItem}
    (hsize : ∀ x ∈ bin, x.s ≤ P.sMin)
    (hmean : (bin.map BernoulliItem.expected).sum ≤ P.mu0) :
    IsViableBin P.α bin := by
  rw [isViableBin_iff, overflowProb_eq]
  set μ := (bin.map BernoulliItem.expected).sum
  have hμ_nonneg : 0 ≤ μ := List.sum_nonneg (by
    intro r hr
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact x.expected_nonneg)
  have hμ_lt : μ < 1 := lt_of_le_of_lt hmean P.mu0_lt_one
  have hc : 0 < 1 - μ := by linarith
  have hsub : Ioi (1 : ℝ) ⊆ {t : ℝ | 1 - μ ≤ |id t - (binLaw bin)[id]|} := by
    intro t ht
    simp only [mem_Ioi] at ht
    simp only [Set.mem_ofPred_eq, id_eq]
    have hint : ∫ x : ℝ, x ∂(binLaw bin) = μ := integral_id_binLaw bin
    rw [hint]
    exact le_trans (by linarith) (le_abs_self (t - μ))
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_id_binLaw bin) hc
  have hmeas_le : binLaw bin (Ioi 1) ≤ ENNReal.ofReal (variance (id : ℝ → ℝ) (binLaw bin) /
      (1 - μ) ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hvar_nonneg : 0 ≤ variance (id : ℝ → ℝ) (binLaw bin) / (1 - μ) ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hreal_le : (binLaw bin).real (Ioi 1) ≤ variance (id : ℝ → ℝ) (binLaw bin) / (1 - μ) ^ 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hvar_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  have hvar_sum_bound : ∀ l : List BernoulliItem, (∀ x ∈ l, x.s ≤ P.sMin) →
      (l.map fun x ↦ x.s ^ 2 * x.p * (1 - x.p)).sum ≤
        P.sMin * (l.map BernoulliItem.expected).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx_s : x.s ≤ P.sMin := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y.s ≤ P.sMin := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      have hterm : x.s ^ 2 * x.p * (1 - x.p) ≤ P.sMin * x.expected := by
        rw [x.expected_eq]
        have h1 : x.s ^ 2 * x.p * (1 - x.p) ≤ x.s ^ 2 * x.p :=
          mul_le_of_le_one_right (mul_nonneg (sq_nonneg x.s) x.hp_pos.le) (by linarith [x.hp_pos])
        have h2 : x.s ^ 2 * x.p ≤ P.sMin * (x.p * x.s) := by
          have : x.s ^ 2 * x.p = x.s * (x.p * x.s) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hx_s (mul_nonneg x.hp_pos.le x.hs_pos.le)
        exact h1.trans h2
      linarith [ih hxs]
  have hvar_bound : variance (id : ℝ → ℝ) (binLaw bin) ≤ P.sMin * μ := by
    rw [variance_id_binLaw]
    exact hvar_sum_bound bin hsize
  have hfrac_mono : μ / (1 - μ) ^ 2 ≤ P.mu0 / (1 - P.mu0) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hc) (sq_pos_of_pos (by linarith [P.mu0_lt_one]))]
    have hprod : μ * P.mu0 ≤ 1 := by nlinarith [P.mu0_lt_one, hμ_lt]
    nlinarith [hmean, hprod]
  have hα_eq : P.sMin * (P.mu0 / (1 - P.mu0) ^ 2) = P.α := by
    have hchar := P.mu0_characteristic_eq
    have hμ0 : P.mu0 ≠ 0 := ne_of_gt P.mu0_pos
    have h1m : (1 - P.mu0) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (by linarith [P.mu0_lt_one]))
    have hα0 : P.α ≠ 0 := ne_of_gt P.hα_pos
    rw [div_eq_div_iff hμ0 hα0] at hchar
    rw [← mul_div_assoc, div_eq_iff h1m]
    linarith
  calc (binLaw bin).real (Ioi 1)
      ≤ variance (id : ℝ → ℝ) (binLaw bin) / (1 - μ) ^ 2 := hreal_le
    _ ≤ (P.sMin * μ) / (1 - μ) ^ 2 :=
        div_le_div_of_nonneg_right hvar_bound (sq_nonneg _)
    _ = P.sMin * (μ / (1 - μ) ^ 2) := mul_div_assoc _ _ _
    _ ≤ P.sMin * (P.mu0 / (1 - P.mu0) ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac_mono P.hsMin_pos.le
    _ = P.α := hα_eq

/-- Section 5.1 Lemma (`main.tex:445`): the packing of confident and minor items produced by RPAP
is viable. -/
theorem viable_confident_and_minor_bins (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) :
    (∀ b ∈ (P.rpapPack A items).confidentBins, IsViableBin P.α b) ∧
    (∀ b ∈ (P.rpapPack A items).minorBins, IsViableBin P.α b) := by
  constructor
  · intro b hb
    rw [P.rpapPack_confidentBins, RPAPParams.mem_packSubgroup_iff] at hb
    rcases hb with ⟨bw, hbw, rfl⟩
    rcases A.bin_singleton_or_sum_le_one _ bw hbw with hlen | hsum
    · rcases List.length_eq_one_iff.mp hlen with ⟨xw, rfl⟩
      exact isViableBin_singleton P.hα_pos.le xw.1
    · apply isViableBin_of_sum_sizes_le_one P.hα_pos.le
      have hmem : ∀ z ∈ bw, z.2 = z.1.s := by
        intro z hz
        have hfl := (A.perm_flatten_run _).subset (List.mem_flatten.mpr ⟨bw, hbw, hz⟩)
        rcases List.mem_map.mp hfl with ⟨x, _, rfl⟩
        rfl
      have hmap : (bw.map Prod.fst).map BernoulliItem.s = bw.map Prod.snd := by
        rw [List.map_map]
        exact List.map_congr_left fun z hz ↦ (hmem z hz).symm
      rw [hmap]
      exact hsum
  · intro b hb
    rw [P.rpapPack_minorBins, RPAPParams.mem_packSubgroup_iff] at hb
    rcases hb with ⟨bw, hbw, rfl⟩
    rcases A.bin_singleton_or_sum_le_one _ bw hbw with hlen | hsum
    · rcases List.length_eq_one_iff.mp hlen with ⟨xw, rfl⟩
      exact isViableBin_singleton P.hα_pos.le xw.1
    · have hmem : ∀ z ∈ bw, P.isMinor z.1 ∧ z.2 = z.1.p * z.1.s / P.mu0 := by
        intro z hz
        have hfl := (A.perm_flatten_run _).subset (List.mem_flatten.mpr ⟨bw, hbw, hz⟩)
        rcases List.mem_map.mp hfl with ⟨x, hx, rfl⟩
        exact ⟨((P.mem_minorItems_iff items x).mp hx).2, rfl⟩
      apply isViableBin_minor P
      · intro x hx
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        exact ((P.isMinor_iff z.1).mp (hmem z hz).1).2
      · have hmap : (bw.map Prod.snd).sum =
            ((bw.map Prod.fst).map BernoulliItem.expected).sum / P.mu0 := by
          have h1 : bw.map Prod.snd =
              ((bw.map Prod.fst).map BernoulliItem.expected).map (· / P.mu0) := by
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun z hz ↦ ?_
            simp only [Function.comp_apply, BernoulliItem.expected_eq]
            exact (hmem z hz).2
          rw [h1]
          clear h1 hmem hsum hbw
          induction ((bw.map Prod.fst).map BernoulliItem.expected) with
          | nil => simp
          | cons a as ih => simp [ih, add_div]
        rw [hmap, div_le_one P.mu0_pos] at hsum
        exact hsum

/-! ### Section 5.2: Stochastic majorization and Poisson bin packing -/

/-- CDF dominance for a scaled Bernoulli item vs. a scaled Poisson variable (`lem_bern_poiss`
with scaling): if `p < 1`, `log (1 / (1 - p)) ≤ r`, and `0 ≤ s ≤ sbar`, then
`cdf (scaledPoissonLaw r sbar) t ≤ cdf (scaledBernoulliLaw p s) t` for all `t : ℝ`. -/
theorem cdf_scaledPoisson_le_scaledBernoulli {p : I} (hp : (p : ℝ) < 1) {r : ℝ≥0}
    (hr : Real.log (1 / (1 - (p : ℝ))) ≤ (r : ℝ)) {s sbar : ℝ} (hs : 0 ≤ s) (hss : s ≤ sbar)
    (t : ℝ) :
    cdf (scaledPoissonLaw r sbar) t ≤ cdf (scaledBernoulliLaw p s) t := by
  have hsbar : 0 ≤ sbar := hs.trans hss
  by_cases ht0 : t < 0
  · have hpoi : cdf (scaledPoissonLaw r sbar) t = 0 := by
      rw [cdf_eq_real, scaledPoissonLaw_eq_map, Measure.real,
        Measure.map_apply (by fun_prop) measurableSet_Iic]
      have hemp : (fun n : ℕ ↦ sbar * (n : ℝ)) ⁻¹' Iic t = ∅ := by
        ext n
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        have : 0 ≤ sbar * (n : ℝ) := mul_nonneg hsbar (Nat.cast_nonneg n)
        linarith
      simp [hemp]
    rw [hpoi]
    exact cdf_nonneg _ _
  · push Not at ht0
    by_cases hts : s ≤ t
    · have hber : cdf (scaledBernoulliLaw p s) t = 1 := by
        rw [scaledBernoulliLaw_eq_bernoulliMeasure, TauCeti.Probability.cdf_bernoulliMeasure]
        simp [hts, ht0]
      rw [hber]
      exact cdf_le_one _ _
    · push Not at hts
      have hsbar_pos : 0 < sbar := lt_of_le_of_lt ht0 (hts.trans_le hss)
      have hber : cdf (scaledBernoulliLaw p s) t = 1 - (p : ℝ) := by
        rw [scaledBernoulliLaw_eq_bernoulliMeasure, TauCeti.Probability.cdf_bernoulliMeasure]
        simp [not_le.mpr hts, ht0]
      have hpoi : cdf (scaledPoissonLaw r sbar) t = Real.exp (-(r : ℝ)) := by
        rw [cdf_eq_real, scaledPoissonLaw_eq_map, Measure.real,
          Measure.map_apply (by fun_prop) measurableSet_Iic]
        have hpre : (fun n : ℕ ↦ sbar * (n : ℝ)) ⁻¹' Iic t = {0} := by
          ext n
          simp only [mem_preimage, mem_Iic, mem_singleton_iff]
          constructor
          · intro hn
            by_contra hne
            have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
            have : sbar ≤ sbar * (n : ℝ) := le_mul_of_one_le_right hsbar_pos.le h1
            linarith
          · rintro rfl
            simpa using ht0
        rw [hpre]
        simpa [Measure.real] using TauCeti.Probability.poissonMeasure_real_singleton_zero r
      rw [hber, hpoi]
      have h1mp : 0 < 1 - (p : ℝ) := by linarith
      have hexp : Real.exp (-(r : ℝ)) ≤ Real.exp (-Real.log (1 / (1 - (p : ℝ)))) :=
        Real.exp_le_exp.mpr (neg_le_neg hr)
      have hlog : Real.exp (-Real.log (1 / (1 - (p : ℝ)))) = 1 - (p : ℝ) := by
        rw [Real.log_div one_ne_zero (ne_of_gt h1mp), Real.log_one, zero_sub, neg_neg,
          Real.exp_log h1mp]
      linarith

/-- Lemma `lem_bern_poiss` (`main.tex:472`): if `X ~ Ber(p)` (`p < 1`), `Y ~ Poi(λ)`, and
`λ ≥ ln(1 / (1 - p))`, then `F_X(t) ≥ F_Y(t)` for all `t : ℝ`. -/
theorem lem_bern_poiss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p : I} (hp : (p : ℝ) < 1) {r : ℝ≥0}
    (hr : Real.log (1 / (1 - (p : ℝ))) ≤ (r : ℝ))
    (hX : HasLaw X (scaledBernoulliLaw p 1) P)
    (hY : HasLaw Y (scaledPoissonLaw r 1) P) (t : ℝ) :
    cdf (P.map Y) t ≤ cdf (P.map X) t := by
  rw [hX.map_eq, hY.map_eq]
  exact cdf_scaledPoisson_le_scaledBernoulli hp hr zero_le_one le_rfl t

/-- Convolution preserves stochastic dominance (`cdf` ordering): if `F_{ν₁} ≤ F_{μ₁}` and
`F_{ν₂} ≤ F_{μ₂}` everywhere, then `F_{ν₁ ∗ ν₂} ≤ F_{μ₁ ∗ μ₂}` everywhere. -/
theorem cdf_conv_le_of_cdf_le {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ t, cdf ν₁ t ≤ cdf μ₁ t) (h₂ : ∀ t, cdf ν₂ t ≤ cdf μ₂ t) (t : ℝ) :
    cdf (ν₁ ∗ ν₂) t ≤ cdf (μ₁ ∗ μ₂) t := by
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hq₁ : ∀ u, 0 < u → u < 1 → μ₁.quantile u ≤ ν₁.quantile u :=
    (Measure.cdf_le_iff_quantile_le μ₁ ν₁).mp h₁
  have hq₂ : ∀ u, 0 < u → u < 1 → μ₂.quantile u ≤ ν₂.quantile u :=
    (Measure.cdf_le_iff_quantile_le μ₂ ν₂).mp h₂
  have hmap_conv : ∀ (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      α ∗ β = (U.prod U).map (fun p : ℝ × ℝ ↦ α.quantile p.1 + β.quantile p.2) := by
    intro α β _ _
    have hdef : α ∗ β = (α.prod β).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
    rw [hdef]
    have hα : U.map α.quantile = α := Measure.map_quantile_volume_Ioo α
    have hβ : U.map β.quantile = β := Measure.map_quantile_volume_Ioo β
    conv_lhs => rw [← hα, ← hβ]
    rw [Measure.map_prod_map U U (Measure.measurable_quantile α) (Measure.measurable_quantile β),
      Measure.map_map (by fun_prop)
        ((Measure.measurable_quantile α).prodMap (Measure.measurable_quantile β))]
    rfl
  rw [cdf_eq_real, cdf_eq_real, hmap_conv ν₁ ν₂, hmap_conv μ₁ μ₂]
  have hmeas_ν : Measurable (fun p : ℝ × ℝ ↦ ν₁.quantile p.1 + ν₂.quantile p.2) :=
    ((Measure.measurable_quantile ν₁).comp measurable_fst).add
      ((Measure.measurable_quantile ν₂).comp measurable_snd)
  have hmeas_μ : Measurable (fun p : ℝ × ℝ ↦ μ₁.quantile p.1 + μ₂.quantile p.2) :=
    ((Measure.measurable_quantile μ₁).comp measurable_fst).add
      ((Measure.measurable_quantile μ₂).comp measurable_snd)
  rw [Measure.real, Measure.real,
    Measure.map_apply hmeas_ν measurableSet_Iic,
    Measure.map_apply hmeas_μ measurableSet_Iic]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have h1 : ∀ᵐ u ∂U, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ p : ℝ × ℝ ∂(U.prod U), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
  refine measure_mono_ae ?_
  filter_upwards [hae] with p ⟨hp1, hp2⟩ hmem
  simp only [mem_preimage, mem_Iic] at hmem ⊢
  linarith [hq₁ p.1 hp1.1 hp1.2, hq₂ p.2 hp2.1 hp2.2]

/-- Lemma `lem_cdf_sum` (`main.tex:477`, generalized to arbitrary independent real random
variables): if `X₁ ⟂ X₂`, `Y₁ ⟂ Y₂`, and `F_{Xᵢ}(t) ≥ F_{Yᵢ}(t)` for `i ∈ {1, 2}` and all `t`,
then `F_{X₁ + X₂}(t) ≥ F_{Y₁ + Y₂}(t)` for all `t`. -/
theorem lem_cdf_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hXind : IndepFun X₁ X₂ P) (hYind : IndepFun Y₁ Y₂ P)
    (h₁ : ∀ t, cdf (P.map Y₁) t ≤ cdf (P.map X₁) t)
    (h₂ : ∀ t, cdf (P.map Y₂) t ≤ cdf (P.map X₂) t) (t : ℝ) :
    cdf (P.map (Y₁ + Y₂)) t ≤ cdf (P.map (X₁ + X₂)) t := by
  have : IsProbabilityMeasure (P.map X₁) := (Measure.isProbabilityMeasure_map_iff hX₁).mpr ‹_›
  have : IsProbabilityMeasure (P.map X₂) := (Measure.isProbabilityMeasure_map_iff hX₂).mpr ‹_›
  have : IsProbabilityMeasure (P.map Y₁) := (Measure.isProbabilityMeasure_map_iff hY₁).mpr ‹_›
  have : IsProbabilityMeasure (P.map Y₂) := (Measure.isProbabilityMeasure_map_iff hY₂).mpr ‹_›
  have hXlaw : HasLaw (X₁ + X₂) ((P.map X₁) ∗ (P.map X₂)) P :=
    hXind.hasLaw_add ⟨hX₁, rfl⟩ ⟨hX₂, rfl⟩
  have hYlaw : HasLaw (Y₁ + Y₂) ((P.map Y₁) ∗ (P.map Y₂)) P :=
    hYind.hasLaw_add ⟨hY₁, rfl⟩ ⟨hY₂, rfl⟩
  rw [hXlaw.map_eq, hYlaw.map_eq]
  exact cdf_conv_le_of_cdf_le h₁ h₂ t

/-- Scaling preserves Poisson convolution: `Poi(r₁, s) ∗ Poi(r₂, s) = Poi(r₁ + r₂, s)`. -/
theorem scaledPoissonLaw_conv (r₁ r₂ : ℝ≥0) (s : ℝ) :
    scaledPoissonLaw r₁ s ∗ scaledPoissonLaw r₂ s = scaledPoissonLaw (r₁ + r₂) s := by
  rw [scaledPoissonLaw_eq_map, scaledPoissonLaw_eq_map, scaledPoissonLaw_eq_map]
  have hcast : ∀ r : ℝ≥0,
      (ProbabilityTheory.poissonMeasure r).map (fun n : ℕ ↦ s * (n : ℝ)) =
        ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)).map
          (fun x : ℝ ↦ 0 + s * x) := by
    intro r
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext n
    simp
  rw [hcast r₁, hcast r₂, Measure.conv_map_affine,
    ProbabilityTheory.map_cast_poissonMeasure_conv r₁ r₂,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext n
  simp

/-- Finite list convolution of scaled Poisson laws with common scale `s` equals a single scaled
Poisson law whose rate is the sum of rates. -/
theorem foldr_scaledPoissonLaw (rates : List ℝ≥0) (s : ℝ) :
    rates.foldr (fun r μ ↦ scaledPoissonLaw r s ∗ μ) (Measure.dirac 0) =
      scaledPoissonLaw rates.sum s := by
  induction rates with
  | nil =>
    rw [List.foldr_nil, List.sum_nil, scaledPoissonLaw_eq_map,
      TauCeti.Probability.poissonMeasure_zero, Measure.map_dirac]
    simp
  | cons r rs ih =>
    simp only [List.foldr_cons, List.sum_cons, ih, scaledPoissonLaw_conv]

/-- Iterated convolution of independent laws of a finite family of random variables. -/
private theorem hasLaw_fin_sum_foldr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ (m : ℕ) (X : Fin m → Ω → ℝ) (μ : Fin m → Measure ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) →
      iIndepFun X P →
      (∀ i, HasLaw (X i) (μ i) P) →
      HasLaw (fun ω ↦ ∑ i : Fin m, X i ω)
        ((List.ofFn μ).foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) P
  | 0, _, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero, List.foldr_nil]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | m + 1, X, μ, hprob, hindep, hlaw => by
    have : ∀ i, IsProbabilityMeasure (μ i) := hprob
    have hX0 : HasLaw (X 0) (μ 0) P := hlaw 0
    have htail := hasLaw_fin_sum_foldr m (fun i ↦ X i.succ) (fun i ↦ μ i.succ)
      (fun i ↦ hprob i.succ) (hindep.precomp (Fin.succ_injective _)) (fun i ↦ hlaw i.succ)
    have : IsProbabilityMeasure ((List.ofFn (fun i : Fin m ↦ μ i.succ)).foldr
        (fun a b ↦ a ∗ b) (Measure.dirac 0)) := htail.isProbabilityMeasure_iff.mp inferInstance
    have hind : IndepFun (X 0) (fun ω ↦ ∑ i : Fin m, X i.succ ω) P := by
      have hnotmem : (0 : Fin (m + 1)) ∉ (Finset.univ.erase 0) :=
        Finset.notMem_erase 0 Finset.univ
      have hsum_eq : (fun ω ↦ ∑ i : Fin m, X i.succ ω) =
          (∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), X i) := by
        funext ω
        rw [Finset.sum_apply]
        have h1 : ∑ i : Fin (m + 1), X i ω =
            X 0 ω + ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), X i ω :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ X i ω) (Finset.mem_univ 0)).symm
        rw [Fin.sum_univ_succ] at h1
        linarith
      rw [hsum_eq]
      exact (ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_notMem₀ hindep
        (fun i ↦ (hlaw i).aemeasurable) hnotmem).symm
    have hconv := hind.hasLaw_add hX0 htail
    have hfun : (fun ω ↦ ∑ i : Fin (m + 1), X i ω) =
        X 0 + (fun ω ↦ ∑ i : Fin m, X i.succ ω) := by
      funext ω
      exact Fin.sum_univ_succ (fun i ↦ X i ω)
    rw [hfun, List.ofFn_succ, List.foldr_cons]
    exact hconv

/-- Iterated convolution preserves CDF dominance across lists of matching length. -/
theorem cdf_foldr_conv_le {μs νs : List (Measure ℝ)}
    (hlen : μs.length = νs.length)
    (hμ : ∀ μ ∈ μs, IsProbabilityMeasure μ)
    (hν : ∀ ν ∈ νs, IsProbabilityMeasure ν)
    (hdom : ∀ (i : ℕ) (hi₁ : i < μs.length) (hi₂ : i < νs.length) (t : ℝ),
      cdf νs[i] t ≤ cdf μs[i] t) (t : ℝ) :
    cdf (νs.foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) t ≤
      cdf (μs.foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) t := by
  induction μs generalizing νs t with
  | nil =>
    cases νs with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons μ μrest ih =>
    cases νs with
    | nil => simp at hlen
    | cons ν νrest =>
      have : IsProbabilityMeasure μ := hμ μ List.mem_cons_self
      have : IsProbabilityMeasure ν := hν ν List.mem_cons_self
      have hprob_list : ∀ (ls : List (Measure ℝ)),
          (∀ ρ ∈ ls, IsProbabilityMeasure ρ) →
          IsProbabilityMeasure (ls.foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) := by
        intro ls hls
        induction ls with
        | nil => simp only [List.foldr_nil]; infer_instance
        | cons ρ ρs ihr =>
          have : IsProbabilityMeasure ρ := hls ρ List.mem_cons_self
          have : IsProbabilityMeasure (ρs.foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) :=
            ihr fun a ha ↦ hls a (List.mem_cons_of_mem ρ ha)
          simp only [List.foldr_cons]
          infer_instance
      have : IsProbabilityMeasure (μrest.foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) :=
        hprob_list μrest fun a ha ↦ hμ a (List.mem_cons_of_mem μ ha)
      have : IsProbabilityMeasure (νrest.foldr (fun a b ↦ a ∗ b) (Measure.dirac 0)) :=
        hprob_list νrest fun a ha ↦ hν a (List.mem_cons_of_mem ν ha)
      simp only [List.foldr_cons]
      have hhead : ∀ u, cdf ν u ≤ cdf μ u := fun u ↦ by
        simpa using hdom 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) u
      refine cdf_conv_le_of_cdf_le hhead
        (fun u ↦ ih (Nat.succ.inj hlen) (fun a ha ↦ hμ a (List.mem_cons_of_mem μ ha))
          (fun a ha ↦ hν a (List.mem_cons_of_mem ν ha))
          (fun i hi₁ hi₂ u' ↦ hdom (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) u') u) t

/-- Lemma `stochmajorizationlem` (`main.tex:485`): if `X_i ~ Ber(p_i, s_i)` and
`P_i ~ Poi(ln(1 / (1 - p_i)), s̄_i)` are independent with `s_i ≤ s̄_i` (and `p_i < 1`, `0 ≤ s_i`),
then `P(∑ X_i > 1) ≤ P(∑ P_i > 1)`. -/
theorem overflow_sum_bernoulli_le_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ}
    {p : Fin m → I} (hp : ∀ i, (p i : ℝ) < 1)
    {s sbar : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i) (hss : ∀ i, s i ≤ sbar i)
    {r : Fin m → ℝ≥0} (hr : ∀ i, Real.log (1 / (1 - (p i : ℝ))) ≤ (r i : ℝ))
    {X Y : Fin m → Ω → ℝ}
    (hXind : iIndepFun X P) (hYind : iIndepFun Y P)
    (hX : ∀ i, HasLaw (X i) (scaledBernoulliLaw (p i) (s i)) P)
    (hY : ∀ i, HasLaw (Y i) (scaledPoissonLaw (r i) (sbar i)) P) :
    P.real {ω | 1 < ∑ i : Fin m, X i ω} ≤ P.real {ω | 1 < ∑ i : Fin m, Y i ω} := by
  have hXsum := hasLaw_fin_sum_foldr m X (fun i ↦ scaledBernoulliLaw (p i) (s i))
    (fun i ↦ inferInstance) hXind hX
  have hYsum := hasLaw_fin_sum_foldr m Y (fun i ↦ scaledPoissonLaw (r i) (sbar i))
    (fun i ↦ inferInstance) hYind hY
  have hIoi : ∀ (Z : Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      HasLaw Z μ P → P.real {ω | 1 < Z ω} = 1 - cdf μ 1 := by
    intro Z μ _ hZ
    have h1 : P.real {ω | 1 < Z ω} = μ.real (Ioi 1) := by
      have hset : {ω | 1 < Z ω} = Z ⁻¹' Ioi 1 := rfl
      rw [hset, ← hZ.map_eq, Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi]
    rw [h1, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  have : IsProbabilityMeasure
      ((List.ofFn fun i ↦ scaledBernoulliLaw (p i) (s i)).foldr (· ∗ ·) (Measure.dirac 0)) :=
    hXsum.isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure
      ((List.ofFn fun i ↦ scaledPoissonLaw (r i) (sbar i)).foldr (· ∗ ·) (Measure.dirac 0)) :=
    hYsum.isProbabilityMeasure_iff.mp inferInstance
  rw [hIoi _ _ hXsum, hIoi _ _ hYsum]
  have hcdf : cdf ((List.ofFn fun i ↦ scaledPoissonLaw (r i) (sbar i)).foldr
      (· ∗ ·) (Measure.dirac 0)) 1 ≤
      cdf ((List.ofFn fun i ↦ scaledBernoulliLaw (p i) (s i)).foldr
        (· ∗ ·) (Measure.dirac 0)) 1 := by
    refine cdf_foldr_conv_le (by simp) ?_ ?_ ?_ 1
    · intro μ hμ
      rcases List.mem_ofFn.mp hμ with ⟨i, rfl⟩
      infer_instance
    · intro ν hν
      rcases List.mem_ofFn.mp hν with ⟨i, rfl⟩
      infer_instance
    · intro i hi₁ hi₂ t
      simp only [List.length_ofFn] at hi₁ hi₂
      simp only [List.getElem_ofFn]
      exact cdf_scaledPoisson_le_scaledBernoulli (hp ⟨i, hi₁⟩) (hr ⟨i, hi₁⟩)
        (hs ⟨i, hi₁⟩) (hss ⟨i, hi₁⟩) t
  linarith

/-- Overflow probability of a single scaled Poisson variable `Poi(r, s)` equals
`1 - Q(⌊1 / s⌋ + 1, r)`. -/
theorem scaledPoissonLaw_overflow_eq {r : ℝ≥0} {s : ℝ} (hs : 0 < s) :
    (scaledPoissonLaw r s).real (Ioi 1) =
      1 - poissonCDF ((⌊1 / s⌋₊ : ℝ) + 1) (r : ℝ) := by
  rw [scaledPoissonLaw_eq_map, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun n : ℕ ↦ s * (n : ℝ)) ⁻¹' Ioi 1 = (Iic ⌊1 / s⌋₊)ᶜ := by
    ext n
    simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_Iic, not_le]
    constructor
    · intro h
      have h1 : 1 / s < (n : ℝ) := (div_lt_iff₀ hs).mpr (by linarith)
      exact (Nat.floor_lt (div_nonneg zero_le_one hs.le)).mpr h1
    · intro h
      have h1 : 1 / s < (n : ℝ) := by
        have := Nat.lt_floor_add_one (1 / s)
        have h2 : (⌊1 / s⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
        linarith
      have h2 := (div_lt_iff₀ hs).mp h1
      linarith
  rw [hpre]
  change (ProbabilityTheory.poissonMeasure r).real (Iic ⌊1 / s⌋₊)ᶜ = _
  rw [probReal_compl_eq_one_sub measurableSet_Iic, poissonCDF_nat_add_one]

/-- Scaled Poisson viability iff for a single `Poi(r, s)`:
`P(Poi(r, s) > 1) ≤ α ↔ r ≤ Q⁻¹(⌊1 / s⌋ + 1, 1 - α)`. -/
theorem scaledPoissonLaw_overflow_le_iff {r : ℝ≥0} {s α : ℝ} (hs : 0 < s)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (scaledPoissonLaw r s).real (Ioi 1) ≤ α ↔
      (r : ℝ) ≤ poissonCDFInv ((⌊1 / s⌋₊ : ℝ) + 1) (1 - α) := by
  rw [scaledPoissonLaw_overflow_eq hs,
    le_poissonCDFInv_iff (by positivity) (by linarith) (by linarith) r.coe_nonneg]
  constructor <;> intro h <;> linarith

/-- Section 5.2 Lemma (`main.tex:491`): packing of independent scaled Poisson variables
`P_i ~ Poi(λ_i, s)` is viable iff `∑ λ_i ≤ Q⁻¹(⌊1 / s⌋ + 1, 1 - α)`. -/
theorem viable_scaled_poisson_sum_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {r : Fin m → ℝ≥0} {s α : ℝ} (hs : 0 < s)
    (hα0 : 0 < α) (hα1 : α < 1)
    {Y : Fin m → Ω → ℝ} (hYind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (scaledPoissonLaw (r i) s) P) :
    P.real {ω | 1 < ∑ i : Fin m, Y i ω} ≤ α ↔
      (∑ i : Fin m, (r i : ℝ)) ≤ poissonCDFInv ((⌊1 / s⌋₊ : ℝ) + 1) (1 - α) := by
  have hsum := hasLaw_fin_sum_foldr m Y (fun i ↦ scaledPoissonLaw (r i) s)
    (fun i ↦ inferInstance) hYind hY
  have hfold : (List.ofFn fun i : Fin m ↦ scaledPoissonLaw (r i) s).foldr
      (fun a b ↦ a ∗ b) (Measure.dirac 0) = scaledPoissonLaw (∑ i : Fin m, r i) s := by
    have hmap : (List.ofFn fun i : Fin m ↦ scaledPoissonLaw (r i) s) =
        (List.ofFn r).map (fun x ↦ scaledPoissonLaw x s) := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hmap, List.foldr_map, foldr_scaledPoissonLaw, List.sum_ofFn]
  rw [hfold] at hsum
  have hprob : P.real {ω | 1 < ∑ i : Fin m, Y i ω} =
      (scaledPoissonLaw (∑ i : Fin m, r i) s).real (Ioi 1) := by
    have hset : {ω | 1 < ∑ i : Fin m, Y i ω} = (fun ω ↦ ∑ i : Fin m, Y i ω) ⁻¹' Ioi 1 := rfl
    rw [hset, ← hsum.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hsum.aemeasurable measurableSet_Ioi]
  rw [hprob, scaledPoissonLaw_overflow_le_iff hs hα0 hα1, NNReal.coe_sum]

/-- Standard bin viability: if every item in `bin` has `p_i < 1`, `s_i ≤ 1 / k` (`k ≥ 1`), and
`∑ log(1 / (1 - p_i)) ≤ Q⁻¹(k + 1, 1 - α)`, then `bin` is viable for `α`. -/
theorem isViableBin_standard (P : RPAPParams) {k : ℕ} (hk : 1 ≤ k) {bin : List BernoulliItem}
    (hp : ∀ x ∈ bin, x.p < 1)
    (hs : ∀ x ∈ bin, x.s ≤ 1 / (k : ℝ))
    (hlog : (bin.map fun x ↦ Real.log (1 / (1 - x.p))).sum ≤ P.lambdaK k) :
    IsViableBin P.α bin := by
  rw [isViableBin_iff, overflowProb_eq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsbar_pos : 0 < 1 / (k : ℝ) := div_pos zero_lt_one hk_pos
  let rateOf : BernoulliItem → ℝ≥0 := fun x ↦ Real.toNNReal (Real.log (1 / (1 - x.p)))
  have hrate_eq : ∀ x ∈ bin, (rateOf x : ℝ) = Real.log (1 / (1 - x.p)) := by
    intro x hx
    apply Real.coe_toNNReal
    apply Real.log_nonneg
    rw [one_le_div (by linarith [hp x hx])]
    linarith [x.hp_pos]
  have hbin_eq : ∀ l : List BernoulliItem,
      binLaw l = (l.map BernoulliItem.law).foldr (· ∗ ·) (Measure.dirac 0) := by
    intro l
    induction l with
    | nil => simp [binLaw_nil]
    | cons x xs ih => simp [binLaw_cons, ih]
  have hpoi_eq : scaledPoissonLaw (bin.map rateOf).sum (1 / (k : ℝ)) =
      (bin.map fun x ↦ scaledPoissonLaw (rateOf x) (1 / (k : ℝ))).foldr
        (· ∗ ·) (Measure.dirac 0) := by
    rw [← foldr_scaledPoissonLaw (bin.map rateOf) (1 / (k : ℝ)), List.foldr_map, List.foldr_map]
  have hcdf_le : cdf (scaledPoissonLaw (bin.map rateOf).sum (1 / (k : ℝ))) 1 ≤
      cdf (binLaw bin) 1 := by
    rw [hbin_eq bin, hpoi_eq]
    refine cdf_foldr_conv_le (by simp) ?_ ?_ ?_ 1
    · intro μ hμ
      rcases List.mem_map.mp hμ with ⟨x, _, rfl⟩
      infer_instance
    · intro ν hν
      rcases List.mem_map.mp hν with ⟨x, _, rfl⟩
      infer_instance
    · intro i hi₁ hi₂ t
      simp only [List.length_map] at hi₁ hi₂
      simp only [List.getElem_map]
      have hxmem : bin[i] ∈ bin := List.getElem_mem hi₁
      rw [(bin[i]).law_eq]
      exact cdf_scaledPoisson_le_scaledBernoulli (by simpa using hp _ hxmem)
        (by simpa using le_of_eq (hrate_eq _ hxmem).symm) (bin[i]).hs_pos.le (hs _ hxmem) t
  have hover_le : (binLaw bin).real (Ioi 1) ≤
      (scaledPoissonLaw (bin.map rateOf).sum (1 / (k : ℝ))).real (Ioi 1) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
    linarith
  have hrate_sum : ((bin.map rateOf).sum : ℝ) ≤ P.lambdaK k := by
    have h1 : ((bin.map rateOf).sum : ℝ) = (bin.map fun x ↦ Real.log (1 / (1 - x.p))).sum := by
      rw [NNReal.coe_list_sum, List.map_map]
      congr 1
      exact List.map_congr_left fun x hx ↦ hrate_eq x hx
    rw [h1]
    exact hlog
  have hfloor : ⌊1 / (1 / (k : ℝ))⌋₊ = k := by
    rw [one_div_one_div]
    exact Nat.floor_natCast k
  have hpoi_viable : (scaledPoissonLaw (bin.map rateOf).sum (1 / (k : ℝ))).real (Ioi 1) ≤ P.α := by
    rw [scaledPoissonLaw_overflow_le_iff hsbar_pos P.hα_pos (by linarith [P.hα_le]), hfloor,
      ← P.lambdaK_eq k]
    exact hrate_sum
  exact hover_le.trans hpoi_viable

/-- Every standard bin in subgroup `k ∈ [k_min, k_max]` produced by RPAP is viable. -/
theorem viable_standard_bins (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items)
    {k : ℕ} (hk : k ∈ P.standardIndices) :
    ∀ b ∈ (P.rpapPack A items).standardBins k, IsViableBin P.α b := by
  intro b hb
  rw [P.rpapPack_standardBins, RPAPParams.mem_packSubgroup_iff] at hb
  rcases hb with ⟨bw, hbw, rfl⟩
  rcases A.bin_singleton_or_sum_le_one _ bw hbw with hlen | hsum
  · rcases List.length_eq_one_iff.mp hlen with ⟨xw, rfl⟩
    exact isViableBin_singleton P.hα_pos.le xw.1
  · have hk_ge : 1 ≤ k := P.kMin_pos.trans ((P.mem_standardIndices_iff k).mp hk).1
    have hmem : ∀ z ∈ bw, P.isStandardIn k z.1 ∧ z.1.s ≤ P.sMax ∧
        z.2 = Real.log (1 / (1 - z.1.p)) / P.lambdaK k := by
      intro z hz
      have hfl := (A.perm_flatten_run _).subset (List.mem_flatten.mpr ⟨bw, hbw, hz⟩)
      rcases List.mem_map.mp hfl with ⟨x, hx, rfl⟩
      have ⟨hx_orig, hst⟩ := (P.mem_standardItems_iff k items x).mp hx
      exact ⟨hst, (P.validItems_iff items).mp hvalid x hx_orig, rfl⟩
    apply isViableBin_standard P hk_ge
    · intro x hx
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact lt_of_le_of_lt ((P.isStandardIn_iff k z.1).mp (hmem z hz).1).1 P.hpMax_lt
    · intro x hx
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      have ⟨hst, hsle, _⟩ := hmem z hz
      have ⟨_, hs_gt, hfl_eq⟩ := (P.isStandardIn_iff k z.1).mp hst
      have hbnd := P.standard_index_bounds hs_gt hsle
      rw [← hfl_eq]
      exact hbnd.2.2.2
    · have hmap : (bw.map Prod.snd).sum =
          ((bw.map Prod.fst).map fun x ↦ Real.log (1 / (1 - x.p))).sum / P.lambdaK k := by
        have h1 : bw.map Prod.snd =
            ((bw.map Prod.fst).map fun x ↦ Real.log (1 / (1 - x.p))).map (· / P.lambdaK k) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun z hz ↦ (hmem z hz).2.2
        rw [h1]
        clear h1 hmem hsum hbw
        induction ((bw.map Prod.fst).map fun x ↦ Real.log (1 / (1 - x.p))) with
        | nil => simp
        | cons a as ih => simp [ih, add_div]
      rw [hmap, div_le_one (P.lambdaK_pos k)] at hsum
      exact hsum

/-- **RPAP Correctness Theorem (Section 5 of `arXiv:2308.13512`)**: for any valid parameter
bundle `P`, any `RealAnyFitPacker A`, and any sequence of items with `s_i ≤ s_max`, RPAP
outputs a viable packing. -/
theorem rpap_isViablePacking (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) :
    IsViablePacking P.α items (P.allBins (P.rpapPack A items)) where
  perm := P.perm_flatten_rpapPack A hvalid
  viable := by
    intro b hb
    rw [P.mem_allBins_iff] at hb
    rcases hb with hb | hb | ⟨k, hk, hbb⟩
    · exact (viable_confident_and_minor_bins P A items).1 b hb
    · exact (viable_confident_and_minor_bins P A items).2 b hb
    · exact viable_standard_bins P A hvalid hk b hbb

end Papers.arxiv_2308_13512
