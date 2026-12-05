module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.Identityless.Basic
public import Papers.arxiv_2309_12687.LowerBounds.Common

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.StrongLaw

/-!
# Asymptotic Optimality of the NI-ME Algorithm

This module formalizes Section 3.2 (`thm:optimality_identityless`) and the corresponding
appendix proofs of Pai–Karamchandani–Nair (`arXiv:2309.12687v1`). We establish Hoeffding
concentration on the typical empirical-frequency event `propEvent` (`lemma_bound_on_prop_event`),
a deterministic Stirling lower bound on the stopping statistic `nimeZ` (avoiding tie-breaking
ambiguity when runner-up communities have equal true sizes), almost-sure finiteness and optimal
asymptotic scaling (`nimeStop_ae_finite`, `thm_optimality_identityless_ae`), finite expected
stopping time (`nimeStop_lintegral_ne_top`), and optimal asymptotic expected sample complexity
(`thm_optimality_identityless_exp`, `thm_optimality_identityless`).

## Main declarations

- `propEvent`, `propEvent_def`: typical empirical-frequency event on
  `[Nat.ceil (T ^ ζ) + 1, T]`.
- `lemma_bound_on_prop_event`: Hoeffding and geometric-series bound on
  `(identitylessMeasure d).real (propEvent d ζ ξ T)ᶜ`.
- `nimeRateLower`, `nimeRateLower_def`, `tendsto_nimeRateLower`, `nimeZ_ge_of_empFreq_mem`:
  explicit rate lower bound via Stirling's formula.
- `ae_tendsto_empFreq`, `nimeStop_ae_finite`, `thm_optimality_identityless_ae`: almost-sure
  finiteness and asymptotic sample-complexity optimality (`eq:asymp_op_1_iless`).
- `nimeStop_lintegral_ne_top`, `thm_optimality_identityless_exp`,
  `thm_optimality_identityless`: finite expectation and expected sample-complexity optimality
  (`eq:asymp_op_2_iless`).

## Source correspondence

From `revised_identityless.tex` and
`revised_appendix_identityless.tex` (`arXiv:2309.12687v1`):

- `\label{lemma_bound_on_prop_event}`: `propEvent`, `lemma_bound_on_prop_event`.
- `\label{thm:optimality_identityless}`: `thm_optimality_identityless`.
- `\label{eq:asymp_op_1_iless}`: `thm_optimality_identityless_ae`.
- `\label{eq:asymp_op_2_iless}`: `thm_optimality_identityless_exp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_12687

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### Concentration on the empirical-frequency event -/

section Concentration

/-- Good empirical-frequency event `\mathcal{E}_T`: for every `t` in `[Nat.ceil (T ^ ζ) + 1, T]`
and every community `a`, `empFreq a t ω` stays within `ξ` of `d.prob a`. -/
noncomputable def propEvent {K : ℕ} (d : CommunityPartition K) (ζ ξ : ℝ) (T : ℕ) :
    Set (ℕ → Fin K) :=
  ⋂ t ∈ Finset.Icc (Nat.ceil ((T : ℝ) ^ ζ) + 1) T,
    {ω : ℕ → Fin K | ∀ a : Fin K, empFreq a t ω ∈ Set.Icc (d.prob a - ξ) (d.prob a + ξ)}

theorem propEvent_def {K : ℕ} (d : CommunityPartition K) (ζ ξ : ℝ) (T : ℕ) :
    propEvent d ζ ξ T = ⋂ t ∈ Finset.Icc (Nat.ceil ((T : ℝ) ^ ζ) + 1) T,
      {ω : ℕ → Fin K | ∀ a : Fin K, empFreq a t ω ∈ Set.Icc (d.prob a - ξ) (d.prob a + ξ)} :=
  rfl

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ x ∈ s, f x) ≤ ∑ x ∈ s, μ.real (f x) := by
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)

private lemma integral_indicator_identityless {K : ℕ} [NeZero K] (d : CommunityPartition K)
    (a : Fin K) (s : ℕ) :
    (identitylessMeasure d)[fun ω : ℕ → Fin K ↦ if ω s = a then (1 : ℝ) else 0] = d.prob a := by
  have hmap : (identitylessMeasure d).map (fun ω : ℕ → Fin K ↦ ω s) =
      TauCeti.Probability.categoricalMeasure d.popSimplex :=
    identitylessMeasure_def d ▸ Measure.infinitePi_map_eval _ s
  have hint : ∫ y : Fin K, (if y = a then (1 : ℝ) else 0)
      ∂(identitylessMeasure d).map (fun ω : ℕ → Fin K ↦ ω s) =
      ∫ ω : ℕ → Fin K, (if ω s = a then (1 : ℝ) else 0) ∂identitylessMeasure d :=
    integral_map (measurable_pi_apply s).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable
  change ∫ ω : ℕ → Fin K, (if ω s = a then (1 : ℝ) else 0) ∂identitylessMeasure d = d.prob a
  rw [← hint, hmap, TauCeti.Probability.integral_categoricalMeasure]; simp [smul_eq_mul]

private lemma empFreq_tail_bound {K : ℕ} [NeZero K] (d : CommunityPartition K) (a : Fin K)
    {t : ℕ} (ht : 1 ≤ t) {ξ : ℝ} (hξ : 0 < ξ) :
    (identitylessMeasure d).real {ω : ℕ → Fin K | empFreq a t ω < d.prob a - ξ} ≤
        Real.exp (-2 * (t : ℝ) * ξ ^ 2) ∧
      (identitylessMeasure d).real {ω : ℕ → Fin K | d.prob a + ξ < empFreq a t ω} ≤
        Real.exp (-2 * (t : ℝ) * ξ ^ 2) := by
  let g : Fin K → ℝ := fun x ↦ if x = a then (1 : ℝ) else 0
  let f : Fin K → ℝ := fun x ↦ g x - d.prob a
  let Y : ℕ → (ℕ → Fin K) → ℝ := fun s ω ↦ f (ω s)
  have hf_meas : Measurable f := measurable_of_countable f
  have hsubG : ∀ s < t, HasSubgaussianMGF (Y s) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
      (identitylessMeasure d) := fun s _ ↦ by
    have h1 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := identitylessMeasure d)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (X := fun ω : ℕ → Fin K ↦ g (ω s))
      ((measurable_of_countable g).comp (measurable_pi_apply s)).aemeasurable
      (Eventually.of_forall fun ω ↦ by dsimp [g]; split_ifs <;> simp)
    have hint : ∫ ω : ℕ → Fin K, g (ω s) ∂identitylessMeasure d = d.prob a :=
      integral_indicator_identityless d a s
    rwa [hint] at h1
  have hindep : iIndepFun Y (identitylessMeasure d) := by
    rw [identitylessMeasure_def]; exact iIndepFun_infinitePi (fun _ ↦ hf_meas)
  have hindep_neg : iIndepFun (fun s ω ↦ -Y s ω) (identitylessMeasure d) := by
    rw [identitylessMeasure_def]; exact iIndepFun_infinitePi (fun _ ↦ hf_meas.neg)
  have hε : 0 ≤ (t : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg t) hξ.le
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsum_eq : ∀ ω, ∑ s ∈ Finset.range t, Y s ω =
      (countAt a t ω : ℝ) - (t : ℝ) * d.prob a := fun ω ↦ by
    simp only [Y, f, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      countAt_eq_sum]; push_cast; rfl
  have hexp_eq : -((t : ℝ) * ξ) ^ 2 / (2 * (t : ℝ) *
      (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = -2 * (t : ℝ) * ξ ^ 2 := by
    rw [show (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
    field_simp [ht_pos.ne']; ring
  refine ⟨(measureReal_mono fun ω hω ↦ ?_).trans
      ((HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep_neg
        (fun s hs ↦ (hsubG s hs).neg) hε).trans_eq (congrArg Real.exp hexp_eq)),
    (measureReal_mono fun ω hω ↦ ?_).trans
      ((HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep hsubG hε).trans_eq
        (congrArg Real.exp hexp_eq))⟩
  · simp only [Set.mem_ofPred_eq, empFreq_def] at hω ⊢
    rw [Finset.sum_neg_distrib, hsum_eq]; linarith [(div_lt_iff₀ ht_pos).mp hω]
  · simp only [Set.mem_ofPred_eq, empFreq_def] at hω ⊢
    rw [hsum_eq]; linarith [(lt_div_iff₀ ht_pos).mp hω]

/-- Hoeffding concentration bound on the complement of `propEvent d ζ ξ T`. -/
theorem lemma_bound_on_prop_event {K : ℕ} [NeZero K] (d : CommunityPartition K) (ζ : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℕ) :
    (identitylessMeasure d).real (propEvent d ζ ξ T)ᶜ ≤
      (2 * (K : ℝ) / (1 - Real.exp (-2 * ξ ^ 2))) *
        Real.exp (-2 * ξ ^ 2 * ((T : ℝ) ^ ζ + 1)) := by
  let m : ℕ := Nat.ceil ((T : ℝ) ^ ζ) + 1
  let r : ℝ := Real.exp (-2 * ξ ^ 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have h1r_pos : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hcompl : (propEvent d ζ ξ T)ᶜ =
      ⋃ t ∈ Finset.Icc m T, ⋃ a : Fin K,
        ({ω : ℕ → Fin K | empFreq a t ω < d.prob a - ξ} ∪
          {ω : ℕ → Fin K | d.prob a + ξ < empFreq a t ω}) := by
    ext ω
    simp only [propEvent_def, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_iUnion, Set.mem_union, not_forall, not_and, not_le, m]
    exact ⟨fun ⟨t, ht, a, ha⟩ ↦ ⟨t, ht, a, or_iff_not_imp_left.mpr fun h ↦ ha (not_lt.mp h)⟩,
      fun ⟨t, ht, a, h⟩ ↦ ⟨t, ht, a, fun hge ↦ h.elim (fun h1 ↦ absurd hge h1.not_ge) id⟩⟩
  have hterm : ∀ t ∈ Finset.Icc m T, (identitylessMeasure d).real (⋃ a : Fin K,
        ({ω : ℕ → Fin K | empFreq a t ω < d.prob a - ξ} ∪
          {ω : ℕ → Fin K | d.prob a + ξ < empFreq a t ω})) ≤ 2 * (K : ℝ) * r ^ t := by
    intro t ht
    have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    calc (identitylessMeasure d).real (⋃ a : Fin K, _)
        = (identitylessMeasure d).real (⋃ a ∈ (Finset.univ : Finset (Fin K)), _) := by simp
      _ ≤ ∑ a : Fin K, (identitylessMeasure d).real
            ({ω : ℕ → Fin K | empFreq a t ω < d.prob a - ξ} ∪
              {ω : ℕ → Fin K | d.prob a + ξ < empFreq a t ω}) :=
          measureReal_biUnion_finset_le _ _ _
      _ ≤ ∑ _a : Fin K, (2 * Real.exp (-2 * (t : ℝ) * ξ ^ 2)) :=
          Finset.sum_le_sum fun a _ ↦ by
            obtain ⟨h1, h2⟩ := empFreq_tail_bound d a ht1 hξ
            exact (measureReal_union_le _ _).trans (by linarith)
      _ = 2 * (K : ℝ) * r ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show r ^ t = Real.exp (-2 * (t : ℝ) * ξ ^ 2) by rw [← Real.exp_nat_mul]; congr 1; ring]
          ring
  have hsum_geom : ∑ t ∈ Finset.Icc m T, r ^ t ≤ r ^ m / (1 - r) := by
    by_cases hmT : m ≤ T
    · rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp_rw [pow_add, ← Finset.mul_sum]
      have hgeom : (∑ k ∈ Finset.range (T + 1 - m), r ^ k) * (1 - r) ≤ 1 := by
        rw [geom_sum_mul_neg]; linarith [pow_nonneg hr_pos.le (T + 1 - m)]
      exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ h1r_pos).mpr hgeom)
        (pow_nonneg hr_pos.le m)).trans_eq (mul_one_div _ _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact div_nonneg (pow_nonneg hr_pos.le m) h1r_pos.le
  have hm_exp : r ^ m ≤ Real.exp (-2 * ξ ^ 2 * ((T : ℝ) ^ ζ + 1)) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hm_le : (T : ℝ) ^ ζ + 1 ≤ (m : ℝ) := by
      have hceil : (T : ℝ) ^ ζ ≤ (Nat.ceil ((T : ℝ) ^ ζ) : ℝ) := Nat.le_ceil _
      push_cast [m]; linarith
    nlinarith [show -2 * ξ ^ 2 ≤ 0 by nlinarith]
  calc (identitylessMeasure d).real (propEvent d ζ ξ T)ᶜ
      ≤ ∑ t ∈ Finset.Icc m T, _ := hcompl ▸ measureReal_biUnion_finset_le _ _ _
    _ ≤ ∑ t ∈ Finset.Icc m T, 2 * (K : ℝ) * r ^ t := Finset.sum_le_sum hterm
    _ = 2 * (K : ℝ) * ∑ t ∈ Finset.Icc m T, r ^ t := by rw [← Finset.mul_sum]
    _ ≤ 2 * (K : ℝ) * (r ^ m / (1 - r)) := mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ = (2 * (K : ℝ) / (1 - r)) * r ^ m := by ring
    _ ≤ (2 * (K : ℝ) / (1 - r)) * Real.exp (-2 * ξ ^ 2 * ((T : ℝ) ^ ζ + 1)) :=
        mul_le_mul_of_nonneg_left hm_exp (div_nonneg (by positivity) h1r_pos.le)

end Concentration

/-! ### Stirling lower bound on the stopping statistic `nimeZ` -/

section StirlingLowerBound

/-- Explicit conservative lower bound on `gStar hK d.prob` over a `ξ`-box around
`(d.prob 0, d.prob 1)` that converges to `gStar hK d.prob` as `ξ → 0`. -/
noncomputable def nimeRateLower {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) (ξ : ℝ) : ℝ :=
  let p₀ := d.prob ⟨0, by omega⟩
  let p₁ := d.prob ⟨1, by omega⟩
  (p₀ - ξ) * Real.log ((p₀ - ξ) / ((p₀ + p₁) / 2)) +
    (p₁ + ξ) * Real.log ((p₁ - ξ) / ((p₀ + p₁) / 2))

theorem nimeRateLower_def {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) (ξ : ℝ) :
    nimeRateLower hK d ξ =
      let p₀ := d.prob ⟨0, by omega⟩
      let p₁ := d.prob ⟨1, by omega⟩
      (p₀ - ξ) * Real.log ((p₀ - ξ) / ((p₀ + p₁) / 2)) +
        (p₁ + ξ) * Real.log ((p₁ - ξ) / ((p₀ + p₁) / 2)) := rfl

/-- As `ξ → 0`, `nimeRateLower hK d ξ` converges to `gStar hK d.prob`. -/
theorem tendsto_nimeRateLower {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) :
    Tendsto (nimeRateLower hK d) (𝓝 0) (𝓝 (gStar hK d.prob)) := by
  obtain ⟨hp0, hp1, _⟩ := ordered_top_two_probs hK hd
  set p₀ := d.prob ⟨0, by omega⟩; set p₁ := d.prob ⟨1, by omega⟩
  have hhalf : 0 < (p₀ + p₁) / 2 := half_pos (add_pos hp0 hp1)
  have hc0 : ContinuousAt (fun x : ℝ ↦ (p₀ - x) * Real.log ((p₀ - x) / ((p₀ + p₁) / 2))) 0 :=
    (continuousAt_const.sub continuousAt_id).mul
      ((Real.continuousAt_log (by simpa using (div_pos hp0 hhalf).ne')).comp
        ((continuousAt_const.sub continuousAt_id).div_const _))
  have hc1 : ContinuousAt (fun x : ℝ ↦ (p₁ + x) * Real.log ((p₁ - x) / ((p₀ + p₁) / 2))) 0 :=
    (continuousAt_const.add continuousAt_id).mul
      ((Real.continuousAt_log (by simpa using (div_pos hp1 hhalf).ne')).comp
        ((continuousAt_const.sub continuousAt_id).div_const _))
  rw [show gStar hK d.prob = (p₀ - 0) * Real.log ((p₀ - 0) / ((p₀ + p₁) / 2)) +
      (p₁ + 0) * Real.log ((p₁ - 0) / ((p₀ + p₁) / 2)) by
    rw [gStar_eq_sum_log hK d]; simp [p₀, p₁]]
  exact hc0.tendsto.add hc1.tendsto

private lemma mul_log_sub_le_log_factorial (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log ((n ! : ℕ) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hst := Stirling.le_log_factorial_stirling hn
    have h1 : 0 ≤ Real.log (n : ℝ) / 2 :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))) zero_le_two
    have h2 : 0 ≤ Real.log (2 * Real.pi) / 2 :=
      div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
    linarith

private lemma log_factorial_le_stirling {M : ℕ} (hM : 1 ≤ M) :
    Real.log ((M ! : ℕ) : ℝ) ≤
      (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + (1 / 2) * Real.log (M : ℝ) + 1 := by
  have hanti : Stirling.stirlingSeq M ≤ Stirling.stirlingSeq 1 := by
    simpa [Nat.sub_add_cancel hM] using Stirling.stirlingSeq'_antitone (Nat.zero_le (M - 1))
  have hpos : 0 < Stirling.stirlingSeq M := by
    simpa [Nat.sub_add_cancel hM] using Stirling.stirlingSeq'_pos (M - 1)
  have hlog_le : Real.log (Stirling.stirlingSeq M) ≤ 1 - Real.log 2 / 2 := by
    refine (Real.log_le_log hpos hanti).trans_eq ?_
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos _).ne'
      (Real.sqrt_pos.mpr zero_lt_two).ne', Real.log_exp, Real.log_sqrt zero_le_two]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Stirling.log_stirlingSeq_formula M, Real.log_mul two_ne_zero hM_pos.ne',
    Real.log_div hM_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_le
  linarith

private lemma log_multinomialBeta_ratio_ge {K : ℕ} (hK : 2 ≤ K) {t : ℕ} (ht : 1 ≤ t)
    (ω : ℕ → Fin K) :
    (∑ i : Fin K, (countAt i t ω : ℝ) * Real.log (empFreq i t ω)) -
        (K : ℝ) * Real.log ((t : ℝ) + K) - 1 ≤
      Real.log (multinomialBeta (fun i ↦ (countAt i t ω : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1)) := by
  have : NeZero K := ⟨by omega⟩
  let N := fun i : Fin K ↦ countAt i t ω; let M : ℕ := t + K - 1
  have hM : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsumN : ∑ i : Fin K, N i = t := sum_countAt t ω
  have hlog_eq : Real.log (multinomialBeta (fun i ↦ (N i : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1)) =
      Real.log (((K - 1)! : ℕ) : ℝ) + ∑ i : Fin K, Real.log (((N i)! : ℕ) : ℝ) -
        Real.log ((M ! : ℕ) : ℝ) := by
    have hK_pos : (((K - 1)! : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hP_pos : (∏ i : Fin K, (((N i)! : ℕ) : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    rw [show multinomialBeta (fun i ↦ (N i : ℝ) + 1) / multinomialBeta (fun _ : Fin K ↦ 1) =
        (((K - 1)! : ℕ) : ℝ) * (∏ i : Fin K, (((N i)! : ℕ) : ℝ)) / ((M ! : ℕ) : ℝ) by
      rw [multinomialBeta_nat_add_one, multinomialBeta_ones, hsumN, div_div_eq_mul_div, div_one]
      ring, Real.log_div (mul_ne_zero hK_pos hP_pos)
        (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', Real.log_mul hK_pos hP_pos,
      Real.log_prod fun i _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  have hsum_stirling : (∑ i : Fin K, (N i : ℝ) * Real.log (N i : ℝ)) - (t : ℝ) ≤
      ∑ i : Fin K, Real.log (((N i)! : ℕ) : ℝ) := by
    rw [show (∑ i : Fin K, (N i : ℝ) * Real.log (N i : ℝ)) - (t : ℝ) =
        ∑ i : Fin K, ((N i : ℝ) * Real.log (N i : ℝ) - (N i : ℝ)) by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hsumN]]
    exact Finset.sum_le_sum fun i _ ↦ mul_log_sub_le_log_factorial (N i)
  have hlog_emp : (∑ i : Fin K, (N i : ℝ) * Real.log (N i : ℝ)) - (t : ℝ) * Real.log (t : ℝ) =
      ∑ i : Fin K, (N i : ℝ) * Real.log (empFreq i t ω) := by
    have hsplit : ∑ i : Fin K, (N i : ℝ) * Real.log (N i : ℝ) =
        ∑ i : Fin K, ((N i : ℝ) * Real.log (empFreq i t ω) + (N i : ℝ) * Real.log (t : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hNi : N i = 0
        · simp [N, hNi]
        · have hNi_pos : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)
          simp only [empFreq_def, N]; rw [Real.log_div hNi_pos.ne' ht_pos.ne']; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, hsumN]; ring
  have hMt_diff : (M : ℝ) - (t : ℝ) = (K : ℝ) - 1 := by
    simp only [M, Nat.cast_sub (by omega : 1 ≤ t + K), Nat.cast_add, Nat.cast_one]; ring
  have hMt_log : (M : ℝ) * Real.log (M : ℝ) - (t : ℝ) * Real.log (t : ℝ) ≤
      ((K : ℝ) - 1) + ((K : ℝ) - 1) * Real.log (M : ℝ) := by
    have hmul : (t : ℝ) * Real.log ((M : ℝ) / (t : ℝ)) ≤ (K : ℝ) - 1 :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hM_pos ht_pos))
        ht_pos.le).trans_eq (by field_simp [ht_pos.ne']; linarith)
    rw [Real.log_div hM_pos.ne' ht_pos.ne'] at hmul
    calc (M : ℝ) * Real.log (M : ℝ) - (t : ℝ) * Real.log (t : ℝ)
        = ((M : ℝ) - (t : ℝ)) * Real.log (M : ℝ) +
            (t : ℝ) * (Real.log (M : ℝ) - Real.log (t : ℝ)) := by ring
      _ ≤ ((K : ℝ) - 1) + ((K : ℝ) - 1) * Real.log (M : ℝ) := by rw [hMt_diff]; linarith
  have hM_le_tK : Real.log (M : ℝ) ≤ Real.log ((t : ℝ) + K) :=
    Real.log_le_log hM_pos (by
      simp only [M, Nat.cast_sub (by omega : 1 ≤ t + K), Nat.cast_add, Nat.cast_one]; linarith)
  have hstep1 := mul_le_mul (by linarith : ((K : ℝ) - 1) + 1 / 2 ≤ K) hM_le_tK
    (Real.log_nonneg (Nat.one_le_cast.mpr hM)) (by positivity)
  linarith [log_factorial_le_stirling hM, hMt_log, hMt_diff, hlog_emp, hsum_stirling, hlog_eq,
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos (K - 1)))]

private lemma box_kl_lower_bound {p₀ p₁ ξ x y : ℝ} (hp1 : 0 < p₁) (hlt : p₁ < p₀)
    (hξ : ξ < min ((p₀ - p₁) / 4) (p₁ / 2))
    (hx : x ∈ Set.Icc (p₀ - ξ) (p₀ + ξ)) (hy : y ∈ Set.Icc (p₁ - ξ) (p₁ + ξ)) :
    (p₀ - ξ) * Real.log ((p₀ - ξ) / ((p₀ + p₁) / 2)) +
        (p₁ + ξ) * Real.log ((p₁ - ξ) / ((p₀ + p₁) / 2)) ≤
      x * Real.log (x / ((x + y) / 2)) + y * Real.log (y / ((x + y) / 2)) := by
  have hξ0 : 0 ≤ ξ := by linarith [hx.1, hx.2]
  have hξ_gap : ξ < (p₀ - p₁) / 4 := lt_of_lt_of_le hξ (min_le_left _ _)
  have hξ_p1 : ξ < p₁ / 2 := lt_of_lt_of_le hξ (min_le_right _ _)
  have hx0_pos : 0 < p₀ - ξ := by linarith
  have hy0_pos : 0 < p₁ - ξ := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx.1
  have hy_pos : 0 < y := lt_of_lt_of_le hy0_pos hy.1
  have hsum_p : 0 < (p₀ + p₁) / 2 := by linarith
  have hsum_xy : 0 < (x + y) / 2 := by linarith
  have hratio_x : (p₀ - ξ) / ((p₀ + p₁) / 2) ≤ x / ((x + y) / 2) := by
    rw [div_le_div_iff₀ hsum_p hsum_xy]; linarith [mul_le_mul hx.1 hy.2 hy_pos.le hx_pos.le]
  have hterm1 : (p₀ - ξ) * Real.log ((p₀ - ξ) / ((p₀ + p₁) / 2)) ≤
      x * Real.log (x / ((x + y) / 2)) :=
    mul_le_mul hx.1 (Real.log_le_log (div_pos hx0_pos hsum_p) hratio_x)
      (Real.log_pos ((one_lt_div hsum_p).mpr (by linarith))).le hx_pos.le
  have hratio_y : (p₁ - ξ) / ((p₀ + p₁) / 2) ≤ y / ((x + y) / 2) := by
    rw [div_le_div_iff₀ hsum_p hsum_xy]; linarith [mul_le_mul hy.1 hx.2 hx_pos.le hy_pos.le]
  have hlog_y_neg : Real.log ((p₁ - ξ) / ((p₀ + p₁) / 2)) < 0 :=
    Real.log_neg (div_pos hy0_pos hsum_p) ((div_lt_one hsum_p).mpr (by linarith))
  have hterm2 : (p₁ + ξ) * Real.log ((p₁ - ξ) / ((p₀ + p₁) / 2)) ≤
      y * Real.log (y / ((x + y) / 2)) :=
    (mul_le_mul_of_nonpos_right hy.2 hlog_y_neg.le).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hy0_pos hsum_p) hratio_y) hy_pos.le)
  exact add_le_add hterm1 hterm2

/-- Deterministic Stirling lower bound on `nimeZ hK t ω` whenever all empirical frequencies at time
`t ≥ 1` lie within `ξ` of `d.prob` (valid even with ties among non-mode communities). -/
theorem nimeZ_ge_of_empFreq_mem {K : ℕ} [NeZero K] (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) (ξ : ℝ)
    (hξ : ξ < min ((d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) / 4)
      (d.prob ⟨1, by omega⟩ / 2))
    {t : ℕ} (ht : 1 ≤ t) {ω : ℕ → Fin K}
    (hω : ∀ a : Fin K, empFreq a t ω ∈ Set.Icc (d.prob a - ξ) (d.prob a + ξ)) :
    (t : ℝ) * nimeRateLower hK d ξ - (K : ℝ) * Real.log ((t : ℝ) + K) - 1 ≤ nimeZ hK t ω := by
  classical
  obtain ⟨_, hp1, hlt10⟩ := ordered_top_two_probs hK hd
  let i0 : Fin K := ⟨0, by omega⟩; let i1 : Fin K := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hξ_gap : ξ < (d.prob i0 - d.prob i1) / 4 := lt_of_lt_of_le hξ (min_le_left _ _)
  have hξ_p1 : ξ < d.prob i1 / 2 := lt_of_lt_of_le hξ (min_le_right _ _)
  have hprob_le_one : ∀ {j : Fin K}, j ≠ i0 → d.prob j ≤ d.prob i1 := fun {j} hj ↦ by
    rw [CommunityPartition.prob_def, CommunityPartition.prob_def]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hd.sizes_le_one hK fun hval ↦ hj (Fin.ext hval))) (Nat.cast_nonneg _)
  have hmode : empMode t ω = i0 := by
    by_contra hne; have hle_mode := empFreq_le_empMode t ω i0
    linarith [(hω i0).1, (hω (empMode t ω)).2, hprob_le_one hne]
  let b := empRunnerUp hK t ω
  have hbi0 : b ≠ i0 := by simpa only [hmode] using empRunnerUp_ne hK t ω
  have hb_mem : empFreq b t ω ∈ Set.Icc (d.prob i1 - ξ) (d.prob i1 + ξ) := by
    have hle_b := empFreq_le_empRunnerUp hK t ω (by rw [hmode]; exact h01.symm)
    exact ⟨(hω i1).1.trans hle_b, (hω b).2.trans (add_le_add_left (hprob_le_one hbi0) ξ)⟩
  have ha_pos : 0 < empFreq i0 t ω := lt_of_lt_of_le (by linarith) (hω i0).1
  have hb_pos : 0 < empFreq b t ω := lt_of_lt_of_le (by linarith) hb_mem.1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsplit : ∑ i : Fin K, (countAt i t ω : ℝ) * Real.log (empFreq i t ω) =
      (countAt i0 t ω : ℝ) * Real.log (empFreq i0 t ω) +
        (countAt b t ω : ℝ) * Real.log (empFreq b t ω) +
        ∑ i ∈ Finset.univ \ {i0, b}, (countAt i t ω : ℝ) * Real.log (empFreq i t ω) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hbi0, Finset.mem_univ b⟩),
      show (Finset.univ.erase i0).erase b = Finset.univ \ {i0, b} by ext i; simp [and_comm]]; ring
  have hkl_id :
      (countAt i0 t ω : ℝ) * Real.log (empFreq i0 t ω) +
          (countAt b t ω : ℝ) * Real.log (empFreq b t ω) -
          ((countAt i0 t ω : ℝ) + (countAt b t ω : ℝ)) *
            Real.log ((empFreq i0 t ω + empFreq b t ω) / 2) =
        (t : ℝ) * (empFreq i0 t ω *
            Real.log (empFreq i0 t ω / ((empFreq i0 t ω + empFreq b t ω) / 2)) +
          empFreq b t ω *
            Real.log (empFreq b t ω / ((empFreq i0 t ω + empFreq b t ω) / 2))) := by
    have hhalf : 0 < (empFreq i0 t ω + empFreq b t ω) / 2 := half_pos (add_pos ha_pos hb_pos)
    rw [show (countAt i0 t ω : ℝ) = (t : ℝ) * empFreq i0 t ω by
        rw [empFreq_def, mul_div_cancel₀ _ ht_pos.ne'],
      show (countAt b t ω : ℝ) = (t : ℝ) * empFreq b t ω by
        rw [empFreq_def, mul_div_cancel₀ _ ht_pos.ne'],
      Real.log_div ha_pos.ne' hhalf.ne', Real.log_div hb_pos.ne' hhalf.ne']; ring
  have hbox_t := mul_le_mul_of_nonneg_left
    (box_kl_lower_bound hp1 hlt10 hξ (hω i0) hb_mem) ht_pos.le
  rw [nimeZ_def, nimeZFormula_def, nimeRateLower_def, hmode]
  dsimp only [b] at hsplit hkl_id hbox_t
  linarith [log_multinomialBeta_ratio_ge hK ht ω, hsplit, hkl_id, hbox_t]

private lemma tendsto_log_add_div_nat (K : ℕ) :
    Tendsto (fun t : ℕ ↦ ((K : ℝ) * Real.log ((t : ℝ) + K) + 1) / (t : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun t : ℕ ↦ Real.log ((t : ℝ) + K) / ((t : ℝ) + K)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun t : ℕ ↦ ((t : ℝ) + K) / (t : ℝ)) atTop (𝓝 1) := by
    refine (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (K : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)).congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with t ht
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (t : ℝ) ≠ 0)]
  have hcomb := ((tendsto_const_nhds (x := (K : ℝ))).mul (hlog_div.mul hratio)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine (hcomb.congr' ?_).trans (by simp)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htK : (t : ℝ) + K ≠ 0 := by positivity
  field_simp [ht0, htK]

private lemma exists_rateLower_gt {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {c : ℝ} (hc : c < gStar hK d.prob) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) (min ((d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) / 4)
      (d.prob ⟨1, by omega⟩ / 2)), c < nimeRateLower hK d ξ := by
  obtain ⟨_, hp1, hlt10⟩ := ordered_top_two_probs hK hd
  have hm0 : 0 < min ((d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) / 4)
      (d.prob ⟨1, by omega⟩ / 2) := lt_min (by linarith) (by linarith)
  have h1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ∈ Set.Ioo 0 (min
      ((d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) / 4) (d.prob ⟨1, by omega⟩ / 2)) :=
    Ioo_mem_nhdsGT hm0
  have h2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), c < nimeRateLower hK d ξ :=
    ((tendsto_nimeRateLower hK hd).mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hc)
  exact (h1.and h2).exists

private lemma eventually_mul_le_nimeZ_of_tendsto {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) {ω : ℕ → Fin K}
    (hω : ∀ a : Fin K, Tendsto (fun t ↦ empFreq a t ω) atTop (𝓝 (d.prob a)))
    {c : ℝ} (hc : c < gStar hK d.prob) :
    ∀ᶠ t : ℕ in atTop, c * (t : ℝ) ≤ nimeZ hK t ω := by
  obtain ⟨ξ, hξ_mem, hc_lt⟩ := exists_rateLower_gt hK hd hc
  have hfreq : ∀ᶠ t : ℕ in atTop,
      ∀ a : Fin K, empFreq a t ω ∈ Set.Icc (d.prob a - ξ) (d.prob a + ξ) :=
    eventually_all.mpr fun a ↦
      (hω a) (Icc_mem_nhds (by linarith [hξ_mem.1]) (by linarith [hξ_mem.1]))
  have hlog : ∀ᶠ t : ℕ in atTop,
      ((K : ℝ) * Real.log ((t : ℝ) + K) + 1) / (t : ℝ) ≤ nimeRateLower hK d ξ - c :=
    (tendsto_log_add_div_nat K) (Iic_mem_nhds (sub_pos.mpr hc_lt))
  filter_upwards [eventually_ge_atTop 1, hfreq, hlog] with t ht1 hft hlt
  have hZ := nimeZ_ge_of_empFreq_mem hK hd ξ hξ_mem.2 ht1 hft
  have hmul := (div_le_iff₀ (Nat.cast_pos.mpr ht1)).mp hlt
  rw [sub_mul] at hmul; linarith

end StirlingLowerBound

/-! ### Almost-sure and expected sample-complexity optimality -/

section Optimality

/-- Almost surely under `identitylessMeasure d`, every community's empirical frequency converges to
its true probability `d.prob a`. -/
theorem ae_tendsto_empFreq {K : ℕ} [NeZero K] (d : CommunityPartition K) :
    ∀ᵐ ω ∂identitylessMeasure d,
      ∀ a : Fin K, Tendsto (fun t ↦ empFreq a t ω) atTop (𝓝 (d.prob a)) := by
  rw [ae_all_iff]; intro a
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi
    (TauCeti.Probability.categoricalMeasure d.popSimplex)
    (Integrable.of_finite (f := fun x : Fin K ↦ if x = a then (1 : ℝ) else 0))
  rw [← identitylessMeasure_def d, show ∫ y : Fin K, (if y = a then (1 : ℝ) else 0)
      ∂TauCeti.Probability.categoricalMeasure d.popSimplex = d.prob a by
    rw [TauCeti.Probability.integral_categoricalMeasure]; simp [smul_eq_mul]] at hsl
  filter_upwards [hsl] with ω hω
  rw [show (fun t : ℕ ↦ empFreq a t ω) =
      fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.range t, if ω s = a then (1 : ℝ) else 0 by
    ext t; simp only [smul_eq_mul, empFreq_def, countAt_eq_sum, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, inv_mul_eq_div]]
  exact hω

private lemma nimeStop_le_of_eventually_mul_le {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) {ω : ℕ → Fin K}
    (hω : ∀ a : Fin K, Tendsto (fun t ↦ empFreq a t ω) atTop (𝓝 (d.prob a)))
    {c : ℝ} (hc0 : 0 < c) (hc : c < gStar hK d.prob) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ δ : ℝ, nimeStop hK δ ω ≤
      ((max T₀ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) : ℕ) : ℕ∞) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (eventually_mul_le_nimeZ_of_tendsto hK hd hω hc)
  refine ⟨max 1 T₁, le_max_left 1 T₁, fun δ ↦ ?_⟩
  let t : ℕ := max (max 1 T₁) (Nat.floor (max 0 (nimeBeta K δ) / c) + 1)
  have hfloor : nimeBeta K δ / c < (t : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (le_max_right 0 (nimeBeta K δ)) hc0.le
    have h2 : max 0 (nimeBeta K δ) / c <
        ((Nat.floor (max 0 (nimeBeta K δ) / c) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.cast_le.mpr (le_max_right _ _)))
  have hmul : nimeBeta K δ < c * (t : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hc0).mp hfloor
  rw [nimeStop_def]
  exact MeasureTheory.hittingAfter_le_of_mem (le_trans (le_max_left 1 T₁) (le_max_left _ _))
    (lt_of_lt_of_le hmul (hT₁ t (le_trans (le_max_right 1 T₁) (le_max_left _ _))))

/-- Almost surely under `identitylessMeasure d`, the NI-ME stopping time `nimeStop hK δ` is
finite. -/
theorem nimeStop_ae_finite {K : ℕ} [NeZero K] (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) (δ : ℝ) :
    ∀ᵐ ω ∂identitylessMeasure d, nimeStop hK δ ω ≠ ⊤ := by
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  filter_upwards [ae_tendsto_empFreq d] with ω hω
  obtain ⟨_, _, hle⟩ :=
    nimeStop_le_of_eventually_mul_le hK hd hω (half_pos hg_pos) (half_lt_self hg_pos)
  exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (ENat.toENNReal_le_natCast.mpr (hle δ)))

private lemma nat_max_floor_le {K : ℕ} (hK : 2 ≤ K) (T₀ : ℕ) {c δ : ℝ} (hc0 : 0 < c)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ((max T₀ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) : ℕ) : ℝ) ≤
      ((T₀ : ℝ) + 1) + nimeBeta K δ / c := by
  have hbeta_pos : 0 < nimeBeta K δ := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [nimeBeta_def]; exact Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  have hfl : (Nat.floor (nimeBeta K δ / c) : ℝ) ≤ nimeBeta K δ / c :=
    Nat.floor_le (div_nonneg hbeta_pos.le hc0.le)
  have hle : max T₀ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) ≤
      T₀ + (Nat.floor (nimeBeta K δ / c) + 1) := by
    rw [max_eq_right hbeta_pos.le]; exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hcast : ((max T₀ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) : ℕ) : ℝ) ≤
      (T₀ : ℝ) + ((Nat.floor (nimeBeta K δ / c) : ℝ) + 1) := by exact_mod_cast hle
  linarith

private lemma limsup_le_inv_gStar_of_bound {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {u : ℝ → ℝ} (hu_nonneg : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ u δ)
    (hu_bd : ∀ c : ℝ, 0 < c → c < gStar hK d.prob →
      ∃ A : ℝ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, u δ ≤ (A + nimeBeta K δ / c) / Real.log (1 / δ)) :
    Filter.limsup u (𝓝[>] 0) ≤ (gStar hK d.prob)⁻¹ := by
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hcobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] 0) u :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] 0) (hIoo.mono hu_nonneg)
  have hlog_top : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (𝓝[>] 0) atTop := by
    simp only [one_div]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ := ((gStar hK d.prob)⁻¹ + ε / 2)⁻¹
  have hc0 : 0 < c := inv_pos.mpr (lt_trans (inv_pos.mpr hg_pos) (by linarith))
  have hc_lt : c < gStar hK d.prob := by
    simpa only [c, inv_inv] using inv_strictAnti₀ (inv_pos.mpr hg_pos)
      (by linarith : (gStar hK d.prob)⁻¹ < (gStar hK d.prob)⁻¹ + ε / 2)
  have hcinv : 1 / c = (gStar hK d.prob)⁻¹ + ε / 2 := by simp only [c, one_div, inv_inv]
  obtain ⟨A, hA⟩ := hu_bd c hc0 hc_lt
  let B : ℝ := A + Real.log ((K : ℝ) - 1) / c
  have htend : ∀ᶠ δ : ℝ in 𝓝[>] 0, B / Real.log (1 / δ) ≤ ε / 2 :=
    (tendsto_const_nhds.div_atTop hlog_top) (Iic_mem_nhds (half_pos hε))
  have hKm1 : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [hIoo, htend] with δ hδ hB
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hbeta_eq : nimeBeta K δ = Real.log ((K : ℝ) - 1) + Real.log (1 / δ) := by
    rw [nimeBeta_def, div_eq_mul_one_div, Real.log_mul hKm1.ne' (one_div_pos.mpr hδ.1).ne']
  have h2 : (A + nimeBeta K δ / c) / Real.log (1 / δ) = B / Real.log (1 / δ) + 1 / c := by
    rw [hbeta_eq]; dsimp only [B]; field_simp [hlog_pos.ne', hc0.ne']; ring
  linarith [hA δ hδ]

private lemma isBoundedUnder_of_bound {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {u : ℝ → ℝ}
    (hu_bd : ∀ c : ℝ, 0 < c → c < gStar hK d.prob →
      ∃ A : ℝ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, u δ ≤ (A + nimeBeta K δ / c) / Real.log (1 / δ)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) u := by
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  let c : ℝ := gStar hK d.prob / 2
  obtain ⟨A, hA⟩ := hu_bd c (half_pos hg_pos) (half_lt_self hg_pos)
  let B : ℝ := A + Real.log ((K : ℝ) - 1) / c
  refine ⟨max 0 B / Real.log 2 + 1 / c, Filter.eventually_map.mpr <|
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) ?_⟩
  intro δ hδ
  have hδ1 : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have hKm1 : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le hlog2 hlog_ge
  have hbeta_eq : nimeBeta K δ = Real.log ((K : ℝ) - 1) + Real.log (1 / δ) := by
    rw [nimeBeta_def, div_eq_mul_one_div, Real.log_mul hKm1.ne' (one_div_pos.mpr hδ.1).ne']
  have h1 : (A + nimeBeta K δ / c) / Real.log (1 / δ) = B / Real.log (1 / δ) + 1 / c := by
    rw [hbeta_eq]; dsimp only [B]; field_simp [hlog_pos.ne', (half_pos hg_pos).ne']; ring
  have h2 : B / Real.log (1 / δ) ≤ max 0 B / Real.log 2 :=
    (div_le_div_of_nonneg_right (le_max_right 0 B) hlog_pos.le).trans
      (div_le_div_of_nonneg_left (le_max_left 0 B) hlog2 hlog_ge)
  linarith [hA δ hδ1]

/-- Almost-sure sample-complexity optimality of NI-ME (`eq:asymp_op_1_iless`): with probability
one, `nimeStop hK δ ω < ⊤` for all `δ ∈ (0, 1)` and
`limsup_{δ → 0+} τ_δ / log (1 / δ) ≤ (gStar hK d.prob)⁻¹`. -/
theorem thm_optimality_identityless_ae {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    ∀ᵐ ω ∂identitylessMeasure d,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, nimeStop hK δ ω ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal (nimeStop hK δ ω)).toReal / Real.log (1 / δ)) (𝓝[>] 0) ≤
        (gStar hK d.prob)⁻¹ := by
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  filter_upwards [ae_tendsto_empFreq d] with ω hω
  refine ⟨fun δ _ ↦ ?_, ?_⟩
  · obtain ⟨_, _, hle⟩ :=
      nimeStop_le_of_eventually_mul_le hK hd hω (half_pos hg_pos) (half_lt_self hg_pos)
    exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (ENat.toENNReal_le_natCast.mpr (hle δ)))
  · refine limsup_le_inv_gStar_of_bound hK hd
      (fun δ hδ ↦ div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
      fun c hc0 hc_lt ↦ ?_
    obtain ⟨T₀, _, hle⟩ := nimeStop_le_of_eventually_mul_le hK hd hω hc0 hc_lt
    refine ⟨(T₀ : ℝ) + 1, fun δ hδ ↦ ?_⟩
    have hstop_le : (ENat.toENNReal (nimeStop hK δ ω)).toReal ≤
        ((max T₀ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) : ℕ) : ℝ) :=
      (ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
        (ENat.toENNReal_le_natCast.mpr (hle δ))).trans_eq (ENNReal.toReal_natCast _)
    exact div_le_div_of_nonneg_right (hstop_le.trans (nat_max_floor_le hK T₀ hc0 hδ))
      (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

private lemma summable_exp_neg_sqrt {B C : ℝ} (hC : 0 < C) :
    Summable (fun T : ℕ ↦ B * Real.exp (-C * ((T : ℝ) ^ (1 / 2 : ℝ) + 1))) := by
  have hpow : Summable (fun T : ℕ ↦ (24 / C ^ 4) * ((T : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_one_div_nat_pow.mpr Nat.one_lt_two).mul_left (24 / C ^ 4)).congr fun T ↦ by
      simp [one_div]
  refine (Summable.mul_left B <| (summable_nat_add_iff 1).mp ?_)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun T ↦ ?_)
    ((summable_nat_add_iff 1).mpr hpow)
  set n : ℕ := T + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  have hst : C ^ 4 * (n : ℝ) ^ 2 / 24 ≤ Real.exp (C * √(n : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (C * √(n : ℝ))
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) 4
    have hpow4 : (C * √(n : ℝ)) ^ 4 = C ^ 4 * (n : ℝ) ^ 2 := by
      calc (C * √(n : ℝ)) ^ 4 = C ^ 4 * (√(n : ℝ) ^ 2) ^ 2 := by ring
        _ = C ^ 4 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
    rwa [hpow4, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h
  calc Real.exp (-C * ((n : ℝ) ^ (1 / 2 : ℝ) + 1))
      = Real.exp (-(C * √(n : ℝ)) - C) := by rw [← Real.sqrt_eq_rpow]; ring_nf
    _ ≤ Real.exp (-(C * √(n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (C * √(n : ℝ)))⁻¹ := Real.exp_neg (C * √(n : ℝ))
    _ ≤ (C ^ 4 * (n : ℝ) ^ 2 / 24)⁻¹ := inv_anti₀ (by positivity) hst
    _ = (24 / C ^ 4) * ((n : ℝ) ^ 2)⁻¹ := by ring

private lemma propEvent_subset_nimeStop_le {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) {ξ c : ℝ}
    (hξ : ξ < min ((d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) / 4)
      (d.prob ⟨1, by omega⟩ / 2))
    (hc_lt : c < nimeRateLower hK d ξ) (hc0 : 0 < c) :
    ∃ T₁ : ℕ, 3 ≤ T₁ ∧ ∀ (δ : ℝ) (T : ℕ),
      T₁ ≤ T → (max 0 (nimeBeta K δ) / c < (T : ℝ)) →
      {ω : ℕ → Fin K | (T : WithTop ℕ) < nimeStop hK δ ω} ⊆ (propEvent d (1 / 2) ξ T)ᶜ := by
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_log_add_div_nat K) (Iic_mem_nhds (sub_pos.mpr hc_lt)))
  refine ⟨max 3 (max 1 T₂), le_max_left _ _, fun δ T hT₁ hTc ω hω_lt hprop ↦ ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left 3 _) hT₁
  have hT1 : 1 ≤ T := by omega
  have hceil_le : Nat.ceil ((T : ℝ) ^ (1 / 2 : ℝ)) + 1 ≤ T := by
    have hsq : √(T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg _)]; norm_cast
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT3
      rw [show k + 3 - 1 = k + 2 by omega]; nlinarith
    have hle : Nat.ceil ((T : ℝ) ^ (1 / 2 : ℝ)) ≤ T - 1 := by
      rw [Nat.ceil_le, ← Real.sqrt_eq_rpow]; exact hsq
    omega
  have hfreq : ∀ a : Fin K, empFreq a T ω ∈ Set.Icc (d.prob a - ξ) (d.prob a + ξ) := by
    rw [propEvent_def, Set.mem_iInter₂] at hprop
    exact hprop T (Finset.mem_Icc.mpr ⟨hceil_le, le_rfl⟩)
  have hZ_stirling := nimeZ_ge_of_empFreq_mem hK hd ξ hξ hT1 hfreq
  have hlog_mul : (K : ℝ) * Real.log ((T : ℝ) + K) + 1 ≤ (nimeRateLower hK d ξ - c) * (T : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hT1)).mp
      (hT₂ T (le_trans (le_max_right 1 T₂) (le_trans (le_max_right 3 _) hT₁)))
  rw [sub_mul] at hlog_mul
  have hbeta_c : nimeBeta K δ < c * (T : ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hc0).mp
      (lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right 0 _) hc0.le) hTc)
  have hlt_Z : nimeBeta K δ < nimeZ hK T ω := by linarith
  exact not_lt_of_ge (by rw [nimeStop_def]; exact MeasureTheory.hittingAfter_le_of_mem hT1 hlt_Z)
    (Set.mem_ofPred_eq.mp hω_lt)

private lemma lintegral_nimeStop_le_of_rate {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) {ξ c : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ < min ((d.prob ⟨0, by omega⟩ - d.prob ⟨1, by omega⟩) / 4)
      (d.prob ⟨1, by omega⟩ / 2))
    (hc_lt : c < nimeRateLower hK d ξ) (hc0 : 0 < c) :
    ∃ (T₁ : ℕ) (S : ℝ), 0 ≤ S ∧ ∀ δ : ℝ,
      ∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d ≤
        ((max T₁ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal S := by
  obtain ⟨T₁, _, hsub⟩ := propEvent_subset_nimeStop_le hK hd hξ1 hc_lt hc0
  let B : ℝ := 2 * (K : ℝ) / (1 - Real.exp (-2 * ξ ^ 2)); let C : ℝ := 2 * ξ ^ 2
  have hC : 0 < C := by positivity
  have hr_lt : Real.exp (-2 * ξ ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let f : ℕ → ℝ := fun T ↦ B * Real.exp (-C * ((T : ℝ) ^ (1 / 2 : ℝ) + 1))
  have hf_nn : ∀ T, 0 ≤ f T := fun T ↦
    mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hr_lt).le) (Real.exp_pos _).le
  refine ⟨T₁, ∑' T : ℕ, f T, tsum_nonneg hf_nn, fun δ ↦ ?_⟩
  let P := identitylessMeasure d
  let Tcut : ℕ := max T₁ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1)
  have hcake : ∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂P =
      ∑' T : ℕ, P {ω | (T : WithTop ℕ) < nimeStop hK δ ω} :=
    MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt P
      (isStoppingTime_nimeStop hK δ).measurable'
  have hsplit : ∑' T : ℕ, P {ω | (T : WithTop ℕ) < nimeStop hK δ ω} =
      (∑ T ∈ Finset.range Tcut, P {ω | (T : WithTop ℕ) < nimeStop hK δ ω}) +
        ∑' k : ℕ, P {ω | ((Tcut + k : ℕ) : WithTop ℕ) < nimeStop hK δ ω} := by
    simpa only [Nat.add_comm] using (CompleteLattice.summable.sum_add_tsum_nat_add' (k := Tcut)
      (f := fun T : ℕ ↦ P {ω | (T : WithTop ℕ) < nimeStop hK δ ω})).symm
  have hhead : ∑ T ∈ Finset.range Tcut, P {ω | (T : WithTop ℕ) < nimeStop hK δ ω} ≤
      (Tcut : ℝ≥0∞) := (Finset.sum_le_sum fun _ _ ↦ prob_le_one).trans_eq (by simp)
  have htail_le : ∀ k : ℕ, P {ω | ((Tcut + k : ℕ) : WithTop ℕ) < nimeStop hK δ ω} ≤
      ENNReal.ofReal (f (Tcut + k)) := fun k ↦ by
    have hfl : max 0 (nimeBeta K δ) / c <
        ((Nat.floor (max 0 (nimeBeta K δ) / c) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hTc : max 0 (nimeBeta K δ) / c < ((Tcut + k : ℕ) : ℝ) :=
      lt_of_lt_of_le hfl (Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    have hm_sub := measure_mono (μ := P)
      (hsub δ (Tcut + k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) hTc)
    have hm_eq : P (propEvent d (1 / 2) ξ (Tcut + k))ᶜ =
        ENNReal.ofReal (P.real (propEvent d (1 / 2) ξ (Tcut + k))ᶜ) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hbd : P.real (propEvent d (1 / 2) ξ (Tcut + k))ᶜ ≤ f (Tcut + k) := by
      refine (lemma_bound_on_prop_event d (1 / 2) hξ0 (Tcut + k)).trans_eq ?_
      dsimp only [f, B, C]; ring_nf
    exact hm_sub.trans (hm_eq ▸ ENNReal.ofReal_le_ofReal hbd)
  have htail : ∑' k : ℕ, P {ω | ((Tcut + k : ℕ) : WithTop ℕ) < nimeStop hK δ ω} ≤
      ENNReal.ofReal (∑' T : ℕ, f T) := by
    calc ∑' k : ℕ, P {ω | ((Tcut + k : ℕ) : WithTop ℕ) < nimeStop hK δ ω}
        ≤ ∑' k : ℕ, ENNReal.ofReal (f (Tcut + k)) := tsum_le_tsum htail_le
      _ ≤ ∑' T : ℕ, ENNReal.ofReal (f T) := by
          simpa only [Nat.add_comm] using le_add_self.trans_eq
            (CompleteLattice.summable.sum_add_tsum_nat_add' (k := Tcut)
              (f := fun T : ℕ ↦ ENNReal.ofReal (f T)))
      _ = ENNReal.ofReal (∑' T : ℕ, f T) :=
          (ENNReal.ofReal_tsum_of_nonneg hf_nn (summable_exp_neg_sqrt hC)).symm
  change ∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂P ≤ (Tcut : ℝ≥0∞) + ENNReal.ofReal (∑' T, f T)
  rw [hcake, hsplit]; exact add_le_add hhead htail

/-- Under `identitylessMeasure d`, the expected stopping time of NI-ME is finite. -/
theorem nimeStop_lintegral_ne_top {K : ℕ} [NeZero K] (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) (δ : ℝ) :
    ∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d ≠ ⊤ := by
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  obtain ⟨ξ, hξ_mem, hc_lt⟩ := exists_rateLower_gt hK hd (half_lt_self hg_pos)
  obtain ⟨_, _, _, hle⟩ :=
    lintegral_nimeStop_le_of_rate hK hd hξ_mem.1 hξ_mem.2 hc_lt (half_pos hg_pos)
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.ofReal_ne_top⟩) (hle δ)

/-- Expected sample-complexity optimality of NI-ME (`eq:asymp_op_2_iless`):
`limsup_{δ → 0+} E[τ_δ] / log (1 / δ) ≤ (gStar hK d.prob)⁻¹`. -/
theorem thm_optimality_identityless_exp {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤ (gStar hK d.prob)⁻¹ := by
  refine limsup_le_inv_gStar_of_bound hK hd
    (fun δ hδ ↦ div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    fun c hc0 hc_lt ↦ ?_
  obtain ⟨ξ, hξ_mem, hc_rate⟩ := exists_rateLower_gt hK hd hc_lt
  obtain ⟨T₁, S, hS, hle⟩ := lintegral_nimeStop_le_of_rate hK hd hξ_mem.1 hξ_mem.2 hc_rate hc0
  refine ⟨(T₁ : ℝ) + 1 + S, fun δ hδ ↦ ?_⟩
  let M : ℕ := max T₁ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1)
  have htoReal : (∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d).toReal ≤
      (M : ℝ) + S := by
    refine (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.ofReal_ne_top⟩)
      (hle δ)).trans_eq ?_
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top M) ENNReal.ofReal_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hS]
  exact div_le_div_of_nonneg_right (htoReal.trans (by linarith [nat_max_floor_le hK T₁ hc0 hδ]))
    (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

/-- Almost-sure upper boundedness of `τ_δ / log (1 / δ)` as `δ → 0+` for NI-ME. -/
theorem nimeStop_ae_div_log_isBoundedUnder {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    ∀ᵐ ω ∂identitylessMeasure d, Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
      (ENat.toENNReal (nimeStop hK δ ω)).toReal / Real.log (1 / δ) := by
  filter_upwards [ae_tendsto_empFreq d] with ω hω
  refine isBoundedUnder_of_bound hK hd fun c hc0 hc_lt ↦ ?_
  obtain ⟨T₀, _, hle⟩ := nimeStop_le_of_eventually_mul_le hK hd hω hc0 hc_lt
  refine ⟨(T₀ : ℝ) + 1, fun δ hδ ↦ ?_⟩
  have hstop_le : (ENat.toENNReal (nimeStop hK δ ω)).toReal ≤
      ((max T₀ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1) : ℕ) : ℝ) :=
    (ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (ENat.toENNReal_le_natCast.mpr (hle δ))).trans_eq (ENNReal.toReal_natCast _)
  exact div_le_div_of_nonneg_right (hstop_le.trans (nat_max_floor_le hK T₀ hc0 hδ))
    (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

/-- Upper boundedness of `E[τ_δ] / log (1 / δ)` as `δ → 0+` for NI-ME. -/
theorem nimeStop_exp_div_log_isBoundedUnder {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d).toReal /
        Real.log (1 / δ) := by
  refine isBoundedUnder_of_bound hK hd fun c hc0 hc_lt ↦ ?_
  obtain ⟨ξ, hξ_mem, hc_rate⟩ := exists_rateLower_gt hK hd hc_lt
  obtain ⟨T₁, S, hS, hle⟩ := lintegral_nimeStop_le_of_rate hK hd hξ_mem.1 hξ_mem.2 hc_rate hc0
  refine ⟨(T₁ : ℝ) + 1 + S, fun δ hδ ↦ ?_⟩
  let M : ℕ := max T₁ (Nat.floor (max 0 (nimeBeta K δ) / c) + 1)
  have htoReal : (∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d).toReal ≤
      (M : ℝ) + S := by
    refine (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.ofReal_ne_top⟩)
      (hle δ)).trans_eq ?_
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top M) ENNReal.ofReal_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hS]
  exact div_le_div_of_nonneg_right (htoReal.trans (by linarith [nat_max_floor_le hK T₁ hc0 hδ]))
    (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

/-- **Asymptotic optimality of NI-ME (`thm:optimality_identityless`)**:
1. For every `δ ∈ (0, 1)`, `nimeStop hK δ ω ≠ ⊤` almost surely.
2. Almost surely, `nimeStop hK δ ω ≠ ⊤` for all `δ ∈ (0, 1)` and
   `limsup_{δ → 0+} τ_δ / log (1 / δ) ≤ (gStar hK d.prob)⁻¹` (`eq:asymp_op_1_iless`).
3. In expectation, `limsup_{δ → 0+} E[τ_δ] / log (1 / δ) ≤ (gStar hK d.prob)⁻¹`
   (`eq:asymp_op_2_iless`). -/
theorem thm_optimality_identityless {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ ω ∂identitylessMeasure d, nimeStop hK δ ω ≠ ⊤) ∧
    (∀ᵐ ω ∂identitylessMeasure d,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, nimeStop hK δ ω ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal (nimeStop hK δ ω)).toReal / Real.log (1 / δ)) (𝓝[>] 0) ≤
        (gStar hK d.prob)⁻¹) ∧
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (nimeStop hK δ ω) ∂identitylessMeasure d).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤ (gStar hK d.prob)⁻¹ :=
  ⟨fun δ _ ↦ nimeStop_ae_finite hK hd δ,
   thm_optimality_identityless_ae hK hd,
   thm_optimality_identityless_exp hK hd⟩

end Optimality

end Papers.arxiv_2309_12687
