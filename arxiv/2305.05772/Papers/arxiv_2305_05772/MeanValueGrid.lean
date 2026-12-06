module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v1), https://arxiv.org/abs/2305.05772v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2305_05772.ContinuousLIF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Topology.Order.Basic

/-!
# Continuous-Time LIF Witnesses and Mean-Value Grid Discretization

Companion to `Papers/arxiv_2305_05772/ContinuousLIF.lean` providing:
1. the sharpness counterexample showing that the strict inequality `< ϑ` in Theorem 1
   (Eq. (13), `AlexSNN.tex:476-480`) fails in the continuum Alexiewicz discrepancy norm, plus an
   unbounded-spike witness showing why compact support (or a finite horizon `[0, T]`) is required
   for finitely many output spikes;
2. an unconditional multi-spike non-vacuity witness for `continuousLif`;
3. the strict finite-grid quantization bound `continuousLif_finiteGrid_lt` on arbitrary finite
   nonnegative evaluation grids `G : Finset ℝ`;
4. mean-value impulse discretization matching `dampedIntegral α f`
   exactly on arbitrary finite grids `G ⊆ [0, T]`.

## Main declarations

* `Papers.arxiv_2305_05772.continuousLif_strict_quantization_counterexample`: sharpness
  counterexample to strict `< ϑ` in the continuum Alexiewicz discrepancy norm (`f = 1_{[0, 1]}`).
* `Papers.arxiv_2305_05772.continuousLif_const_one_unbounded_spikes`: unbounded spike-count
  witness for the non-compactly supported continuous input `f ≡ 1` on `[0, N]`.
* `Papers.arxiv_2305_05772.continuousLif_nonvacuity_two_spikes`: unconditional two-spike witness
  (`f = 2 * 1_{[0, 1]}`, output `δ_{1/2} + δ_1`).
* `Papers.arxiv_2305_05772.continuousLif_finiteGrid_lt`: pointwise `< ϑ` and nonempty
  `Finset.sup'` `< ϑ` discrepancy bounds on any finite grid `G : Finset ℝ` with `∀ t ∈ G, 0 ≤ t`.
* `Papers.arxiv_2305_05772.exists_mean_value_impulse_on_Icc`,
  `Papers.arxiv_2305_05772.exists_mean_value_grid_discretization`: mean-value impulse
  discretization matching `dampedIntegral α f` on arbitrary finite grids `G ⊆ [0, T]`.
-/

public section

open Finset Function Set Filter Topology MeasureTheory PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05772

/-! ### Sharpness Counterexamples & Multi-Spike Non-Vacuity Witness -/

/-- Counterexample showing that strict `< ϑ` in Theorem 1, Eq. (13) (`AlexSNN.tex:476-480`) fails
in the continuum Alexiewicz discrepancy norm: for `ϑ = 1`, `α = 0`, and `f = 1_{[0, 1]}`,
`continuousLif 1 0 f 1 = δ_1` and `integralAlexiewiczDiscrepancy 0 (continuousLif 1 0 f 1) f = 1`.
-/
theorem continuousLif_strict_quantization_counterexample :
    let f : ℝ → ℝ := Set.indicator (Set.Icc 0 1) 1
    IsPiecewiseContDiffOn 0 f 0 1 ∧ (∀ s ∉ Set.Icc 0 1, f s = 0) ∧
      continuousLif 1 0 f 1 = Finsupp.single 1 1 ∧
      integralAlexiewiczDiscrepancy 0 (continuousLif 1 0 f 1) f = 1 := by
  intro f
  have hpw : IsPiecewiseContDiffOn 0 f 0 1 :=
    (isPiecewiseContDiffOn_const 0 1 0 1).congr_Ioo fun x hx ↦ by
      simp [f, Set.Ioo_subset_Icc_self hx]
  have hvan : ∀ s ∉ Set.Icc 0 1, f s = 0 := fun s hs ↦ Set.indicator_of_notMem hs 1
  have hdamped : ∀ {t₀ t : ℝ}, 0 ≤ t₀ → t₀ ≤ t → t ≤ 1 →
      dampedIntegralFrom 0 f t₀ t = t - t₀ := by
    intro t₀ t ht₀ ht₀t ht
    rw [dampedIntegralFrom_def]
    have hcongr : Set.EqOn (fun s ↦ dampedKernel 0 (t - s) * f s) (fun _ ↦ (1 : ℝ))
        (Set.uIcc t₀ t) := by
      intro s hs
      rw [Set.uIcc_of_le ht₀t] at hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀.trans hs.1, hs.2.trans ht⟩
      simp [f, hs01, dampedKernel_zero_param]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  have hnext0 : nextSpikeTime 1 0 f 1 0 = some 1 := by
    have hset : {t ∈ Set.Icc (0 : ℝ) 1 | 1 ≤ |dampedIntegralFrom 0 f 0 t|} = {1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨ht0, ht1⟩, hle⟩
        rw [hdamped le_rfl ht0 ht1, sub_zero, abs_of_nonneg ht0] at hle
        exact le_antisymm ht1 hle
      · rintro rfl
        refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [hdamped le_rfl zero_le_one le_rfl]
        norm_num
    rw [nextSpikeTime_def, hset, ite_eq_left (Set.singleton_nonempty 1), csInf_singleton]
  have hnext1 : nextSpikeTime 1 0 f 1 1 = none := by
    have hemp : ¬({t ∈ Set.Icc (1 : ℝ) 1 | 1 ≤ |dampedIntegralFrom 0 f 1 t|}).Nonempty := by
      rintro ⟨t, ⟨ht1, ht1'⟩, hle⟩
      rcases le_antisymm ht1' ht1 with rfl
      simp at hle
      linarith
    rw [nextSpikeTime_def, ite_eq_right hemp]
  have htime0 : continuousLifTime 1 0 f 1 0 = some 0 := rfl
  have htime1 : continuousLifTime 1 0 f 1 1 = some 1 := by
    rw [continuousLifTime_succ, htime0]; exact hnext0
  have htime2 : continuousLifTime 1 0 f 1 2 = none := by
    rw [continuousLifTime_succ, htime1]; exact hnext1
  have hfind : Nat.find (continuousLifTime_terminates zero_lt_one 0 zero_le_one hpw) = 2 := by
    refine (Nat.find_eq_iff _).mpr ⟨htime2, fun n hn ↦ ?_⟩
    match n, hn with
    | 0, _ => simp [htime0]
    | 1, _ => simp [htime1]
  have hcl : continuousLif 1 0 f 1 = Finsupp.single 1 1 := by
    rw [continuousLif_eq_sum_spikes zero_lt_one 0 zero_le_one hpw, hfind, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hsp0 : continuousLifSpike 1 0 f 1 0 = Finsupp.single 1 1 := by
      rw [continuousLifSpike_def, htime0, htime1]
      dsimp only
      rw [hdamped le_rfl zero_le_one le_rfl, sub_zero]
    have hsp1 : continuousLifSpike 1 0 f 1 1 = 0 := by
      rw [continuousLifSpike_def, htime1, htime2]
    rw [hsp0, hsp1, add_zero]
  refine ⟨hpw, hvan, hcl, ?_⟩
  rw [hcl]
  have hle1 : integralAlexiewiczDiscrepancy 0 (Finsupp.single 1 1) f ≤ 1 := by
    simpa [hcl] using continuousLif_quantization zero_lt_one 0 zero_le_one hpw hvan
  have hbdd := bddAbove_integralAlexiewiczDiscrepancy 0 (Finsupp.single 1 1) zero_le_one hpw hvan
  refine le_antisymm hle1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let t₀ : ℝ := max 0 (1 - ε / 2)
  have ht₀0 : 0 ≤ t₀ := le_max_left _ _
  have ht₀1 : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have hle :=
    abs_sub_dampedIntegral_le_integralAlexiewiczDiscrepancy 0 (Finsupp.single 1 1) hbdd ht₀0
  rw [dampedPartialSum_single, ite_eq_right (not_le.mpr ht₀1), zero_sub, abs_neg,
    ← dampedIntegralFrom_zero_left, hdamped le_rfl ht₀0 ht₀1.le, sub_zero,
    abs_of_nonneg ht₀0] at hle
  have ht₀_ge : 1 - ε / 2 ≤ t₀ := le_max_right 0 _
  linarith

/-- Unconditional multi-spike non-vacuity witness for `continuousLif`: for `ϑ = 1`, `α = 0`, and
`f = 2 * 1_{[0, 1]}`, `continuousLif 1 0 f 1 = δ_{1/2} + δ_1`. -/
theorem continuousLif_nonvacuity_two_spikes :
    let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then 2 else 0
    IsPiecewiseContDiffOn 0 f 0 1 ∧ (∀ s ∉ Set.Icc 0 1, f s = 0) ∧
      continuousLif 1 0 f 1 = Finsupp.single (1 / 2) 1 + Finsupp.single 1 1 := by
  intro f
  have hpw : IsPiecewiseContDiffOn 0 f 0 1 :=
    (isPiecewiseContDiffOn_const 0 2 0 1).congr_Ioo fun x hx ↦ by
      have hx' := Set.Ioo_subset_Icc_self hx
      simp [f, hx'.1, hx'.2]
  have hvan : ∀ s ∉ Set.Icc 0 1, f s = 0 := fun s hs ↦ ite_eq_right hs
  have hdamped : ∀ {t₀ t : ℝ}, 0 ≤ t₀ → t₀ ≤ t → t ≤ 1 →
      dampedIntegralFrom 0 f t₀ t = 2 * (t - t₀) := by
    intro t₀ t ht₀ ht₀t ht
    rw [dampedIntegralFrom_def]
    have hcongr : Set.EqOn (fun s ↦ dampedKernel 0 (t - s) * f s) (fun _ ↦ (2 : ℝ))
        (Set.uIcc t₀ t) := by
      intro s hs
      rw [Set.uIcc_of_le ht₀t] at hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀.trans hs.1, hs.2.trans ht⟩
      simp [f, hs01.1, hs01.2, dampedKernel_zero_param]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hnext0 : nextSpikeTime 1 0 f 1 0 = some (1 / 2) := by
    have hset : {t ∈ Set.Icc (0 : ℝ) 1 | 1 ≤ |dampedIntegralFrom 0 f 0 t|} =
        Set.Icc (1 / 2 : ℝ) 1 := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨ht0, ht1⟩, hle⟩
        rw [hdamped le_rfl ht0 ht1, sub_zero, abs_of_nonneg (by positivity)] at hle
        exact ⟨by linarith, ht1⟩
      · rintro ⟨ht12, ht1⟩
        have ht0 : 0 ≤ t := by linarith
        refine ⟨⟨ht0, ht1⟩, ?_⟩
        rw [hdamped le_rfl ht0 ht1, sub_zero, abs_of_nonneg (by positivity)]
        linarith
    have hne : (Set.Icc (1 / 2 : ℝ) 1).Nonempty := ⟨1 / 2, le_rfl, by norm_num⟩
    rw [nextSpikeTime_def, hset, ite_eq_left hne, csInf_Icc (by norm_num)]
  have hnext12 : nextSpikeTime 1 0 f 1 (1 / 2) = some 1 := by
    have hset : {t ∈ Set.Icc (1 / 2 : ℝ) 1 | 1 ≤ |dampedIntegralFrom 0 f (1 / 2) t|} = {1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨ht12, ht1⟩, hle⟩
        rw [hdamped (by norm_num) ht12 ht1, abs_of_nonneg (by linarith)] at hle
        linarith
      · rintro rfl
        refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
        rw [hdamped (by norm_num) (by norm_num) le_rfl]
        norm_num
    rw [nextSpikeTime_def, hset, ite_eq_left (Set.singleton_nonempty 1), csInf_singleton]
  have hnext1 : nextSpikeTime 1 0 f 1 1 = none := by
    have hemp : ¬({t ∈ Set.Icc (1 : ℝ) 1 | 1 ≤ |dampedIntegralFrom 0 f 1 t|}).Nonempty := by
      rintro ⟨t, ⟨ht1, ht1'⟩, hle⟩
      rcases le_antisymm ht1' ht1 with rfl
      simp at hle
      linarith
    rw [nextSpikeTime_def, ite_eq_right hemp]
  have htime0 : continuousLifTime 1 0 f 1 0 = some 0 := rfl
  have htime1 : continuousLifTime 1 0 f 1 1 = some (1 / 2) := by
    rw [continuousLifTime_succ, htime0]; exact hnext0
  have htime2 : continuousLifTime 1 0 f 1 2 = some 1 := by
    rw [continuousLifTime_succ, htime1]; exact hnext12
  have htime3 : continuousLifTime 1 0 f 1 3 = none := by
    rw [continuousLifTime_succ, htime2]; exact hnext1
  have hfind : Nat.find (continuousLifTime_terminates zero_lt_one 0 zero_le_one hpw) = 3 := by
    refine (Nat.find_eq_iff _).mpr ⟨htime3, fun n hn ↦ ?_⟩
    match n, hn with
    | 0, _ => simp [htime0]
    | 1, _ => simp [htime1]
    | 2, _ => simp [htime2]
  refine ⟨hpw, hvan, ?_⟩
  rw [continuousLif_eq_sum_spikes zero_lt_one 0 zero_le_one hpw, hfind, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hsp0 : continuousLifSpike 1 0 f 1 0 = Finsupp.single (1 / 2) 1 := by
    rw [continuousLifSpike_def, htime0, htime1]
    dsimp only
    rw [hdamped le_rfl (by norm_num) (by norm_num)]
    norm_num
  have hsp1 : continuousLifSpike 1 0 f 1 1 = Finsupp.single 1 1 := by
    rw [continuousLifSpike_def, htime1, htime2]
    dsimp only
    rw [hdamped (by norm_num) (by norm_num) le_rfl]
    norm_num
  have hsp2 : continuousLifSpike 1 0 f 1 2 = 0 := by
    rw [continuousLifSpike_def, htime2, htime3]
  rw [hsp0, hsp1, hsp2, add_zero]

/-- Unbounded spike-count witness without compact support: for the constant input `f ≡ 1`,
`ϑ = 1`, `α = 0`, and every horizon `N : ℕ`, `continuousLif 1 0 f N` fires at every integer
timestamp `1, 2, ..., N` and thus has `N` spikes on `[0, N]`. -/
theorem continuousLif_const_one_unbounded_spikes (N : ℕ) :
    let f : ℝ → ℝ := fun _ ↦ 1
    (∀ k : ℕ, k ≤ N → continuousLifTime 1 0 f (N : ℝ) k = some (k : ℝ)) ∧
      continuousLifTime 1 0 f (N : ℝ) (N + 1) = none ∧
      (continuousLif 1 0 f (N : ℝ)).support.card = N := by
  intro f
  have hpw : IsPiecewiseContDiffOn 0 f 0 (N : ℝ) := isPiecewiseContDiffOn_const 0 1 0 (N : ℝ)
  have hdamped : ∀ t₀ t : ℝ, dampedIntegralFrom 0 f t₀ t = t - t₀ := by
    intro t₀ t
    rw [dampedIntegralFrom_def]
    have hcongr : Set.EqOn (fun s ↦ dampedKernel 0 (t - s) * f s) (fun _ ↦ (1 : ℝ))
        (Set.uIcc t₀ t) := by
      intro s _
      simp [f, dampedKernel_zero_param]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  have hnext_lt : ∀ k : ℕ, k < N →
      nextSpikeTime 1 0 f (N : ℝ) (k : ℝ) = some ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hset : {t ∈ Set.Icc (k : ℝ) (N : ℝ) | 1 ≤ |dampedIntegralFrom 0 f (k : ℝ) t|} =
        Set.Icc ((k + 1 : ℕ) : ℝ) (N : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, hdamped]
      constructor
      · rintro ⟨⟨hkt, htN⟩, hle⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hkt)] at hle
        exact ⟨by push_cast; linarith, htN⟩
      · rintro ⟨hk1t, htN⟩
        have hkt : (k : ℝ) ≤ t := by push_cast at hk1t; linarith
        refine ⟨⟨hkt, htN⟩, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hkt)]
        push_cast at hk1t
        linarith
    have hleN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hne : (Set.Icc ((k + 1 : ℕ) : ℝ) (N : ℝ)).Nonempty :=
      ⟨((k + 1 : ℕ) : ℝ), le_rfl, hleN⟩
    rw [nextSpikeTime_def, hset, ite_eq_left hne, csInf_Icc hleN]
  have hnext_eq : nextSpikeTime 1 0 f (N : ℝ) (N : ℝ) = none := by
    have hemp :
        ¬({t ∈ Set.Icc (N : ℝ) (N : ℝ) | 1 ≤ |dampedIntegralFrom 0 f (N : ℝ) t|}).Nonempty := by
      rintro ⟨t, ⟨hNt, htN⟩, hle⟩
      rcases le_antisymm htN hNt with rfl
      rw [dampedIntegralFrom_self, abs_zero] at hle
      linarith
    rw [nextSpikeTime_def, ite_eq_right hemp]
  have htime : ∀ k : ℕ, k ≤ N → continuousLifTime 1 0 f (N : ℝ) k = some (k : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [continuousLifTime_zero]
    | succ k ih =>
      rw [continuousLifTime_succ, ih (by omega)]
      exact hnext_lt k (by omega)
  have hterm_N1 : continuousLifTime 1 0 f (N : ℝ) (N + 1) = none := by
    rw [continuousLifTime_succ, htime N le_rfl]
    exact hnext_eq
  have hfind : Nat.find (continuousLifTime_terminates zero_lt_one 0 (Nat.cast_nonneg N) hpw) =
      N + 1 := by
    refine (Nat.find_eq_iff _).mpr ⟨hterm_N1, fun k hk ↦ ?_⟩
    rw [htime k (by omega)]
    exact Option.some_ne_none _
  have hcl : continuousLif 1 0 f (N : ℝ) =
      ∑ k ∈ Finset.range N, Finsupp.single ((k + 1 : ℕ) : ℝ) (1 : ℝ) := by
    rw [continuousLif_eq_sum_spikes zero_lt_one 0 (Nat.cast_nonneg N) hpw, hfind,
      Finset.sum_range_succ]
    have hlast : continuousLifSpike 1 0 f (N : ℝ) N = 0 := by
      rw [continuousLifSpike_def, htime N le_rfl, hterm_N1]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [continuousLifSpike_def, htime k hkN.le, htime (k + 1) hkN]
    dsimp only
    rw [hdamped]
    push_cast
    ring_nf
  have hsupp : (continuousLif 1 0 f (N : ℝ)).support =
      (Finset.range N).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) := by
    rw [hcl]
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
    have hsum : (∑ k ∈ Finset.range N, Finsupp.single ((k + 1 : ℕ) : ℝ) (1 : ℝ)) x =
        ∑ k ∈ Finset.range N, (Finsupp.single ((k + 1 : ℕ) : ℝ) (1 : ℝ)) x := by
      clear htime hterm_N1 hfind hcl hnext_lt hnext_eq
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hsum]
    constructor
    · intro hne
      obtain ⟨k, hk, hkx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine ⟨k, Finset.mem_range.mp hk, ?_⟩
      by_contra hne_x
      exact hkx (Finsupp.single_eq_of_ne (Ne.symm hne_x))
    · rintro ⟨k, hk, rfl⟩
      have hsingle : (∑ j ∈ Finset.range N,
          (Finsupp.single ((j + 1 : ℕ) : ℝ) (1 : ℝ)) ((k + 1 : ℕ) : ℝ)) = 1 := by
        refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_range.mpr hk)))).trans Finsupp.single_eq_same
        refine Finsupp.single_eq_of_ne ?_
        exact_mod_cast (Nat.succ_ne_succ_iff.mpr hjk).symm
      rw [hsingle]
      exact one_ne_zero
  refine ⟨htime, hterm_N1, ?_⟩
  rw [hsupp, Finset.card_image_of_injective _ fun a b hab ↦ ?_, Finset.card_range]
  exact Nat.succ_injective (Nat.cast_injective hab)

/-! ### Finite-Grid Strict Quantization & Mean-Value Grid Discretization -/

/-- Strict finite-grid quantization bound:
for any finite nonnegative evaluation grid `G : Finset ℝ`, every `t ∈ G` satisfies
`|dampedPartialSum α (continuousLif ϑ α f T) t - dampedIntegral α f t| < ϑ`, and whenever
`G.Nonempty`, the grid supremum `G.sup'` is strictly less than `ϑ`. -/
theorem continuousLif_finiteGrid_lt {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IsPiecewiseContDiffOn 0 f 0 T)
    (hvan : ∀ s ∉ Set.Icc 0 T, f s = 0)
    (G : Finset ℝ) (hG : ∀ t ∈ G, 0 ≤ t) :
    (∀ t ∈ G, |dampedPartialSum α (continuousLif ϑ α f T) t - dampedIntegral α f t| < ϑ) ∧
      ∀ hGne : G.Nonempty,
        G.sup' hGne (fun t ↦
          |dampedPartialSum α (continuousLif ϑ α f T) t - dampedIntegral α f t|) < ϑ := by
  have hpt : ∀ t ∈ G,
      |dampedPartialSum α (continuousLif ϑ α f T) t - dampedIntegral α f t| < ϑ :=
    fun t ht ↦ continuousLif_pointwise_lt hϑ α hT hf hvan t (hG t ht)
  exact ⟨hpt, fun hGne ↦ (Finset.sup'_lt_iff hGne).mpr hpt⟩

private theorem exists_mean_value_impulse_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) {α : ℝ} (hα : 0 ≤ α) :
    ∃ s ∈ Set.Ioo a b, ∃ w : ℝ, ∀ t : ℝ, b ≤ t →
      dampedPartialSum (ENNReal.ofReal α) (Finsupp.single s w) t =
        ∫ u in a..b, Real.exp (-(α * (t - u))) * f u := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (α * u) * f u
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  let G : ℝ → ℝ := fun x ↦ ∫ u in a..x, g u
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      ((Set.uIcc_of_le hab.le ▸ hg_cont).intervalIntegrable (μ := volume))
      (Set.uIcc_of_le hab.le ▸ Set.left_mem_Icc.mpr hab.le)
    rw [Set.uIcc_of_le hab.le] at h
    exact h
  have hG_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x := by
    intro x hx
    have hxg : ContinuousAt g x := hg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hsm : StronglyMeasurableAtFilter g (𝓝 x) :=
      ⟨Set.Ioo a b, Ioo_mem_nhds hx.1 hx.2,
        (hg_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hii : IntervalIntegrable g volume a x :=
      (Set.uIcc_of_le hab.le ▸ hg_cont).intervalIntegrable.mono_set
        (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab.le ▸ ⟨hx.1.le, hx.2.le⟩))
    exact intervalIntegral.integral_hasDerivAt_right hii hsm hxg
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope G g hab hG_cont hG_deriv
  have hGa : G a = 0 := intervalIntegral.integral_same
  have hmv : (∫ u in a..b, g u) = g s * (b - a) := by
    change G b = g s * (b - a)
    rw [hslope, hGa, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  refine ⟨s, hs, (b - a) * f s, fun t hbt ↦ ?_⟩
  have hst : s ≤ t := hs.2.le.trans hbt
  rw [dampedPartialSum_single, ite_eq_left hst, dampedKernel_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hα]
  have hcongr : Set.EqOn (fun u ↦ Real.exp (-(α * (t - u))) * f u)
      (fun u ↦ Real.exp (-α * t) * g u) (Set.uIcc a b) := by
    intro u _
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hmv]
  calc
    (b - a) * f s * Real.exp (-(α * (t - s)))
      = ((b - a) * f s) * (Real.exp (-α * t) * Real.exp (α * s)) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = Real.exp (-α * t) * (g s * (b - a)) := by dsimp only [g]; ring

/-- Mean-value grid discretization: on any interval `[a, b]` (`a < b`)
where `f` is continuous, for any `α ≥ 0` there exists a point `s ∈ Set.Icc a b` and weight
`w = (b - a) * f s` such that the single impulse `w δ_s` matches the damped integral of `f` over
`[a, b]` at every endpoint `t ≥ b`. -/
theorem exists_mean_value_impulse_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) {α : ℝ} (hα : 0 ≤ α) :
    ∃ s ∈ Set.Icc a b, ∃ w : ℝ, ∀ t : ℝ, b ≤ t →
      dampedPartialSum (ENNReal.ofReal α) (Finsupp.single s w) t =
        ∫ u in a..b, Real.exp (-(α * (t - u))) * f u := by
  obtain ⟨s, hs, w, hw⟩ := exists_mean_value_impulse_on_Ioo hab hf hα
  exact ⟨s, Set.Ioo_subset_Icc_self hs, w, hw⟩

private lemma dampedPartialSum_finset_sum {ι : Type*} (α : ℝ≥0∞) (I : Finset ι)
    (η : ι → ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum α (∑ i ∈ I, η i) t = ∑ i ∈ I, dampedPartialSum α (η i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dampedPartialSum_add, ih]

/-- Grid discretization on `[0, T]`: for `0 ≤ T`, piecewise continuous
`f` on `[0, T]`, `α ≠ ⊤`, and any finite grid `G ⊆ [0, T]`, there exists a finite impulse train
`η_grid` whose damped partial sum agrees with `dampedIntegral α f` at every point of `G`. -/
theorem exists_mean_value_grid_discretization {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IsPiecewiseContDiffOn 0 f 0 T) {α : ℝ≥0∞} (hα : α ≠ ⊤)
    (G : Finset ℝ) (hG : ∀ t ∈ G, t ∈ Set.Icc 0 T) :
    ∃ η_grid : ℝ →₀ ℝ, ∀ t ∈ G, dampedPartialSum α η_grid t = dampedIntegral α f t := by
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨0, fun t ht ↦ ?_⟩
    obtain ⟨ht0, ht0'⟩ := hG t ht
    rcases le_antisymm ht0' ht0 with rfl
    simp [dampedIntegral_def]
  · have ⟨S, hS⟩ := hf
    let P : Finset ℝ := insert 0 (insert T ((G ∪ S).filter (· ∈ Set.Ioo 0 T)))
    have hP0 : (0 : ℝ) ∈ P := Finset.mem_insert_self 0 _
    have hPT : T ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self T _)
    have hP_sub : ∀ x ∈ P, x ∈ Set.Icc (0 : ℝ) T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, hTpos.le⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hTpos.le, le_rfl⟩
        · exact Set.Ioo_subset_Icc_self (Finset.mem_filter.mp hx).2
    have hG_sub : G ⊆ P := by
      intro t ht
      obtain ⟨ht0, htT⟩ := hG t ht
      rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
      · exact hP0
      · rcases eq_or_lt_of_le htT with rfl | htT_lt
        · exact hPT
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ht, ⟨ht0_lt, htT_lt⟩⟩))
    have hcard_ge : 2 ≤ P.card := by
      have hsub : ({0, T} : Finset ℝ) ⊆ P := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hP0
        · rw [Finset.mem_singleton.mp hx]; exact hPT
      calc
        2 = ({0, T} : Finset ℝ).card := (Finset.card_pair hTpos.ne).symm
        _ ≤ P.card := Finset.card_le_card hsub
    let n : ℕ := P.card - 1
    have hn : P.card = n + 1 := by omega
    let p := P.orderEmbOfFin hn
    have hp0 : p 0 = 0 := by
      have h0P : (0 : ℝ) ∈ (P : Set ℝ) := Finset.mem_coe.mpr hP0
      rw [← Finset.range_orderEmbOfFin P hn] at h0P
      obtain ⟨i₀, hi₀⟩ := h0P
      exact le_antisymm ((p.monotone (Nat.zero_le i₀.1)).trans hi₀.le)
        (hP_sub (p 0) (Finset.orderEmbOfFin_mem P hn 0)).1
    have hcell : ∀ j : Fin n, ∃ s ∈ Set.Ioo (p j.castSucc) (p j.succ), ∃ w : ℝ,
        ∀ t : ℝ, p j.succ ≤ t →
          dampedPartialSum α (Finsupp.single s w) t =
            ∫ u in p j.castSucc..p j.succ, dampedKernel α (t - u) * f u := by
      intro j
      let a := p j.castSucc
      let b := p j.succ
      have hab : a < b := p.strictMono j.castSucc_lt_succ
      have ha0 : 0 ≤ a := (hP_sub a (Finset.orderEmbOfFin_mem P hn j.castSucc)).1
      have hbT : b ≤ T := (hP_sub b (Finset.orderEmbOfFin_mem P hn j.succ)).2
      have hdisj : Disjoint (↑S : Set ℝ) (Set.Ioo a b) := by
        rw [Set.disjoint_left]
        intro y hyS hyab
        have hy0T : y ∈ Set.Ioo (0 : ℝ) T := ⟨ha0.trans_lt hyab.1, hyab.2.trans_le hbT⟩
        have hyP : y ∈ (P : Set ℝ) := Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hyS, hy0T⟩)))
        rw [← Finset.range_orderEmbOfFin P hn] at hyP
        obtain ⟨k, rfl⟩ := hyP
        have hk1 : j.1 < k.1 := p.strictMono.lt_iff_lt.mp hyab.1
        have hk2 : k.1 < j.1 + 1 := p.strictMono.lt_iff_lt.mp hyab.2
        omega
      obtain ⟨g, hg, hfg⟩ := hS ha0 hab hbT hdisj
      obtain ⟨s, hs, w, hw⟩ := exists_mean_value_impulse_on_Ioo hab hg.continuousOn
        (ENNReal.toReal_nonneg (a := α))
      refine ⟨s, hs, w, fun t hbt ↦ ?_⟩
      have hw' := hw t hbt
      rw [ENNReal.ofReal_toReal hα] at hw'
      rw [hw']
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hab.le]
      have hne : ∀ᵐ u ∂volume, u ≠ b := by rw [ae_iff]; simp
      filter_upwards [hne] with u hub huab
      have hu_Ioo : u ∈ Set.Ioo a b := ⟨huab.1, lt_of_le_of_ne huab.2 hub⟩
      rw [dampedKernel_of_ne_top hα, hfg hu_Ioo]
    choose s hs w hw using hcell
    refine ⟨∑ j : Fin n, Finsupp.single (s j) (w j), fun t ht ↦ ?_⟩
    have htP : t ∈ (P : Set ℝ) := Finset.mem_coe.mpr (hG_sub ht)
    rw [← Finset.range_orderEmbOfFin P hn] at htP
    obtain ⟨i, rfl⟩ := htP
    rw [dampedPartialSum_finset_sum]
    have hsplit_sum :
        (∑ j : Fin n, dampedPartialSum α (Finsupp.single (s j) (w j)) (p i)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
            ∫ u in p j.castSucc..p j.succ, dampedKernel α (p i - u) * f u := by
      have hzero : ∀ j : Fin n, ¬(j.1 < i.1) →
          dampedPartialSum α (Finsupp.single (s j) (w j)) (p i) = 0 := by
        intro j hij
        have hij' : i ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (not_lt.mp hij)
        have hlt : p i < s j := (p.monotone hij').trans_lt (hs j).1
        rw [dampedPartialSum_single, ite_eq_right (not_le.mpr hlt)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < i.1),
        Finset.sum_eq_zero (fun j hj ↦ hzero j (Finset.mem_filter.mp hj).2), add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : j.succ ≤ i := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
      exact hw j (p i) (p.monotone hij)
    rw [hsplit_sum, dampedIntegral_def]
    let q : Fin (i.1 + 1) → ℝ := fun k ↦ p ⟨k.1, by omega⟩
    have hq0 : q 0 = 0 := by simpa [q] using hp0
    have hqlast : q (Fin.last i.1) = p i := by
      dsimp only [q, Fin.last]
    have hint : ∀ k : Fin i.1,
        IntervalIntegrable (fun u ↦ dampedKernel α (p i - u) * f u) volume
          (q k.castSucc) (q k.succ) := by
      intro k
      have ha0 : 0 ≤ q k.castSucc :=
        (hP_sub _ (Finset.orderEmbOfFin_mem P hn ⟨k.1, by omega⟩)).1
      have hbT : q k.succ ≤ T :=
        (hP_sub _ (Finset.orderEmbOfFin_mem P hn ⟨k.1 + 1, by omega⟩)).2
      exact intervalIntegrable_dampedKernel_mul α (p i)
        (hf.intervalIntegrable ⟨ha0, (hP_sub _ (Finset.orderEmbOfFin_mem P hn _)).2⟩
          ⟨(hP_sub _ (Finset.orderEmbOfFin_mem P hn _)).1, hbT⟩)
    have hpart := intervalIntegral.integral_eq_sum_of_partition q hint
    rw [hq0, hqlast] at hpart
    rw [hpart]
    refine Finset.sum_bij (fun (j : Fin n) hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ j₂ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
        Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)

end Papers.arxiv_2305_05772
