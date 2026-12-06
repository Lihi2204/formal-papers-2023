/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj B V K, Pallav Kumar Baruah,
   "Oscillation criteria for higher order coupled systems", arXiv:2303.02914,
   https://arxiv.org/abs/2303.02914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02914.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sufficiency Criteria for Oscillation of Higher-Order Coupled Systems

Formalization of Theorem 3.1 (`\label{theorem1 for simp osc system}`) of Bharadwaj and Baruah
(`arXiv:2303.02914v1`), establishing sufficient integral divergence conditions under which every
bounded proper solution `(x₁, x₂)` of the higher-order coupled system
$$x_1^{(n_1)} = f_1(t, x_2), \qquad x_2^{(n_2)} = f_2(t, x_1)$$
is oscillatory on `[t₀, ∞)`.

## Main declarations

* `Papers.«arxiv-2303.02914».weaklyOscillating_isOscillating_k1`: every weakly oscillating
  solution on `[t₀, ∞)` under the sign-power lower bounds and moment divergence criteria is
  oscillatory.
* `Papers.«arxiv-2303.02914».not_isNonOscillatingOn_of_bounded_k1`: no bounded proper solution can
  be non-oscillating on `[t₀, ∞)` when `Even (n₁ + n₂)` (covering both even-even and odd-odd
  orders) and `0 < lam₁`, `0 < lam₂` (strictly generalizing `1 < lam₁ * lam₂`).
* `Papers.«arxiv-2303.02914».theorem1_k1`: Theorem 3.1 in the index case `k = 1`.
* `Papers.«arxiv-2303.02914».theorem1`: Theorem 3.1 for `k ∈ {1, 2}` via the component-swapping
  involution `swapSolution`.

## Source correspondence

* B. V. K. Bharadwaj and P. K. Baruah, *Oscillation Criteria for Higher Order Coupled Systems*,
  `arXiv:2303.02914v1` (`main.tex`):
  - Theorem 3.1 (`main.tex:123-154`, `\label{theorem1 for simp osc system}`): `theorem1_k1`,
    `theorem1`.
  - Non-existence of non-oscillating bounded proper solutions (`main.tex:160-392`):
    `not_isNonOscillatingOn_of_bounded_k1`.
  - Dichotomy ruling out weakly oscillating non-oscillating solutions (`main.tex:394-415`):
    `weaklyOscillating_isOscillating_k1`.

See `README.md#formalization-notes` for standing parity (`Even (n₁ + n₂)`) and boundedness
hypotheses required in the proof of Theorem 3.1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_02914

/-! ### 1. Moment Integral Tail Non-Vanishing and Tail Operators -/

private lemma integrableOn_moment_Ioc {m : ℕ} {a : ℝ → ℝ} {B : ℝ}
    (ha_loc : LocallyIntegrableOn a (Set.Ici 0)) :
    IntegrableOn (fun t ↦ (t ^ m / (m.factorial : ℝ)) * a t) (Set.Ioc 0 B) := by
  have hsub : Set.Icc 0 B ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
  have ha_icc : IntegrableOn a (Set.Icc 0 B) :=
    (ha_loc.mono_set hsub).integrableOn_isCompact isCompact_Icc
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ m / (m.factorial : ℝ)) (Set.Icc 0 B) :=
    Continuous.continuousOn (by fun_prop)
  exact (ha_icc.continuousOn_mul hcont isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma not_ae_zero_Ioi_of_divergesMomentIntegral {n : ℕ} {a : ℝ → ℝ}
    (ha_loc : LocallyIntegrableOn a (Set.Ici 0))
    (hdiv : DivergesMomentIntegral n a) {T : ℝ} (hT : 0 ≤ T) :
    ¬ (a =ᵐ[volume.restrict (Set.Ioi T)] 0) := by
  intro ha_zero
  rw [divergesMomentIntegral_iff, convergesMomentIntegral_def] at hdiv
  apply hdiv
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT]
  refine (integrableOn_moment_Ioc ha_loc).union ?_
  refine integrableOn_zero.congr_fun_ae ?_
  filter_upwards [ha_zero] with t ht
  simp [ht]

private lemma tailPolyIntegral_integrableOn_of_convergesMomentIntegral {n : ℕ} {a : ℝ → ℝ}
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t) (ha_loc : LocallyIntegrableOn a (Set.Ici 0))
    (hconv : ConvergesMomentIntegral n a) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ((s - t) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a s) (Set.Ioi t) := by
  rw [convergesMomentIntegral_def] at hconv
  have ha_meas : AEStronglyMeasurable
      (fun s ↦ ((s - t) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a s) (volume.restrict (Set.Ioi t)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (ha_loc.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht)) le_rfl))
  refine (hconv.mono_set (Set.Ioi_subset_Ioi ht)).mono' ha_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
  have hs0 : 0 ≤ s := le_trans ht (le_of_lt hs)
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hts _) (Nat.cast_nonneg _))
    (ha_nn s hs0))]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hts (by linarith) _) (Nat.cast_nonneg _))
    (ha_nn s hs0)

private lemma tailPolyIntegral_nonneg {n : ℕ} {a : ℝ → ℝ}
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ODE.tailPolyIntegral (n - 1) a t := by
  rw [ODE.tailPolyIntegral_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
  have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
  exact mul_nonneg (div_nonneg (pow_nonneg hts _) (Nat.cast_nonneg _))
    (ha_nn s (le_trans ht (le_of_lt hs)))

private lemma tailPolyIntegral_antitoneOn {n : ℕ} {a : ℝ → ℝ}
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t) (ha_loc : LocallyIntegrableOn a (Set.Ici 0))
    (hconv : ConvergesMomentIntegral n a) :
    AntitoneOn (ODE.tailPolyIntegral (n - 1) a) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [ODE.tailPolyIntegral_apply, ODE.tailPolyIntegral_apply]
  have hint₁ := tailPolyIntegral_integrableOn_of_convergesMomentIntegral ha_nn ha_loc hconv ht₁
  have hint₂ := tailPolyIntegral_integrableOn_of_convergesMomentIntegral ha_nn ha_loc hconv ht₂
  calc ∫ s in Set.Ioi t₂, ((s - t₂) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a s
      ≤ ∫ s in Set.Ioi t₂, ((s - t₁) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a s := by
        refine setIntegral_mono_on hint₂ (hint₁.mono_set (Set.Ioi_subset_Ioi ht₁₂))
          measurableSet_Ioi fun s hs ↦ ?_
        have hts₂ : 0 ≤ s - t₂ := sub_nonneg.mpr (le_of_lt hs)
        have hs0 : 0 ≤ s := le_trans ht₂ (le_of_lt hs)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hts₂ (by linarith) _) (Nat.cast_nonneg _))
          (ha_nn s hs0)
    _ ≤ ∫ s in Set.Ioi t₁, ((s - t₁) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a s := by
        refine setIntegral_mono_set hint₁ ?_ (Set.Ioi_subset_Ioi ht₁₂).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hts₁ : 0 ≤ s - t₁ := sub_nonneg.mpr (le_of_lt hs)
        exact mul_nonneg (div_nonneg (pow_nonneg hts₁ _) (Nat.cast_nonneg _))
          (ha_nn s (le_trans ht₁ (le_of_lt hs)))

private lemma aestronglyMeasurable_tailPolyIntegral_rpow {n : ℕ} {a : ℝ → ℝ} {lam : ℝ}
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t) (ha_loc : LocallyIntegrableOn a (Set.Ici 0))
    (hconv : ConvergesMomentIntegral n a) {S : Set ℝ}
    (hS_nonneg : ∀ᵐ t ∂volume.restrict S, 0 ≤ t) :
    AEStronglyMeasurable (fun t ↦ (ODE.tailPolyIntegral (n - 1) a t) ^ lam)
      (volume.restrict S) := by
  have hanti : Antitone (fun t ↦ ODE.tailPolyIntegral (n - 1) a (max t 0)) :=
    fun s t hst ↦ tailPolyIntegral_antitoneOn ha_nn ha_loc hconv
      (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  refine ((hanti.measurable.pow_const lam).aestronglyMeasurable).congr ?_
  filter_upwards [hS_nonneg] with t ht
  rw [max_eq_left ht]

private lemma not_ae_zero_Ioi_of_hcase {n₁ n₂ : ℕ} {a₁ a₂ : ℝ → ℝ} {lam₁ : ℝ}
    (hlam₁ : 0 < lam₁) (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0)) (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hcase : DivergesMomentIntegral n₂ a₂ ∨
      (ConvergesMomentIntegral n₂ a₂ ∧ DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁))
    {T : ℝ} (hT : 0 ≤ T) :
    ¬ (a₂ =ᵐ[volume.restrict (Set.Ioi T)] 0) := by
  rcases hcase with hdiv₂ | ⟨hconv₂, hdiv_nest⟩
  · exact not_ae_zero_Ioi_of_divergesMomentIntegral ha₂_loc hdiv₂ hT
  · intro ha₂_zero
    rw [divergesNestedMomentIntegral_iff, convergesNestedMomentIntegral_def] at hdiv_nest
    apply hdiv_nest
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT]
    refine IntegrableOn.union ?_ ?_
    · set C : ℝ := ODE.tailPolyIntegral (n₂ - 1) a₂ 0
      have hmeas_tail : AEStronglyMeasurable
          (fun t ↦ (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
          (volume.restrict (Set.Ioc 0 T)) :=
        aestronglyMeasurable_tailPolyIntegral_rpow ha₂_nn ha₂_loc hconv₂
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact le_of_lt ht.1)
      have hdom := (integrableOn_moment_Ioc (m := n₁ - 1) (B := T) ha₁_loc).mul_const (C ^ lam₁)
      have hmom_meas :=
        (integrableOn_moment_Ioc (m := n₁ - 1) (B := T) ha₁_loc).aestronglyMeasurable
      refine hdom.mono' (hmom_meas.mul hmeas_tail) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have htail_nn : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ t :=
        tailPolyIntegral_nonneg ha₂_nn ht0
      have htail_le : ODE.tailPolyIntegral (n₂ - 1) a₂ t ≤ C :=
        tailPolyIntegral_antitoneOn ha₂_nn ha₂_loc hconv₂ le_rfl ht0 ht0
      have hmom_nn : 0 ≤ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t :=
        mul_nonneg (div_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _)) (ha₁_nn t ht0)
      rw [Real.norm_of_nonneg (mul_nonneg hmom_nn (Real.rpow_nonneg htail_nn _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow htail_nn htail_le (le_of_lt hlam₁)) hmom_nn
    · refine integrableOn_zero.congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htT : T ≤ t := le_of_lt ht
      have ha₂_t : a₂ =ᵐ[volume.restrict (Set.Ioi t)] 0 :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi htT) ha₂_zero
      have htail0 : ODE.tailPolyIntegral (n₂ - 1) a₂ t = 0 := by
        rw [ODE.tailPolyIntegral_apply]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ha₂_t] with s hs
        simp [hs]
      rw [htail0, Real.zero_rpow (ne_of_gt hlam₁), mul_zero]

/-! ### 2. Sign Constancy and Weakly Oscillating Solutions -/

private lemma exists_sign_mul_pos_of_ne_zero {u : ℝ → ℝ} {t₀ T : ℝ}
    (hu : ContinuousOn u (Set.Ici t₀)) (hT : t₀ ≤ T) (hne : ∀ t ≥ T, u t ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t ≥ T, 0 < s * u t ∧ s * u t = |u t| ∧ Real.sign (u t) = s := by
  have huT : ContinuousOn u (Set.Ici T) := hu.mono (Set.Ici_subset_Ici.mpr hT)
  rcases lt_or_gt_of_ne (hne T le_rfl) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
    have hut_neg : u t < 0 := by
      by_contra hge
      push Not at hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (u T) (u t) := ⟨le_of_lt hneg, hge⟩
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc (show T ≤ t from ht)
        (huT.mono fun _ hx ↦ hx.1) h0_mem
      exact hne z hz_mem.1 hz0
    exact ⟨by linarith, by rw [abs_of_neg hut_neg]; ring, Real.sign_of_neg hut_neg⟩
  · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
    have hut_pos : 0 < u t := by
      by_contra hle
      push Not at hle
      have h0_mem : (0 : ℝ) ∈ Set.Icc (u t) (u T) := ⟨hle, le_of_lt hpos⟩
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (show T ≤ t from ht)
        (huT.mono fun _ hx ↦ hx.1) h0_mem
      exact hne z hz_mem.1 hz0
    exact ⟨by linarith, by rw [abs_of_pos hut_pos]; ring, Real.sign_of_pos hut_pos⟩

private lemma not_frequently_eq_zero_of_coupled_bound
    {n : ℕ} {u g v a : ℝ → ℝ} {t₀ T lam c : ℝ}
    (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) (hlam : 0 < lam)
    (hc : c = 1 ∨ c = -1)
    (hu : ODE.HasCaratheodoryDerivOn n u g t₀)
    (hv_cont : ContinuousOn v (Set.Ici t₀))
    (hv_ne : ∀ t ≥ T, v t ≠ 0)
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t)
    (ha_not_ae : ∀ T₁ ≥ 0, ¬ (a =ᵐ[volume.restrict (Set.Ioi T₁)] 0))
    (hbound : ∀ t ≥ T, a t * |v t| ^ lam ≤ c * g t * Real.sign (v t)) :
    ¬ ∃ᶠ t in atTop, u t = 0 := by
  obtain ⟨s_v, hs_v, hv_sign⟩ := exists_sign_mul_pos_of_ne_zero hv_cont hT hv_ne
  let σ : ℝ := c * s_v
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hc with rfl | rfl <;> rcases hs_v with rfl | rfl <;> simp [σ]
  have hlow_g : ∀ t ≥ T, a t * |v t| ^ lam ≤ σ * g t := fun t ht ↦ by
    have h1 := hbound t ht
    rw [(hv_sign t ht).2.2] at h1
    calc a t * |v t| ^ lam ≤ c * g t * s_v := h1
      _ = σ * g t := by dsimp only [σ]; ring
  have hsign_ae : ∀ᵐ t ∂volume.restrict (Set.Ici T), 0 ≤ σ * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := le_trans ht₀ (le_trans hT ht)
    exact le_trans (mul_nonneg (ha_nn t ht0) (Real.rpow_nonneg (abs_nonneg _) _)) (hlow_g t ht)
  have hnontriv : ∀ T₁ ≥ T, ∃ b > T₁, 0 < ∫ s in T₁..b, |g s| := by
    intro T₁ hT₁
    by_contra hall
    push Not at hall
    have hT₁_0 : 0 ≤ T₁ := le_trans ht₀ (le_trans hT (show T ≤ T₁ from hT₁))
    apply ha_not_ae T₁ hT₁_0
    have h_ioc_zero : ∀ k : ℕ, a =ᵐ[volume.restrict (Set.Ioc T₁ (T₁ + (k + 1 : ℕ)))] 0 := by
      intro k
      set b : ℝ := T₁ + (k + 1 : ℕ)
      have hb_gt : T₁ < b := by
        dsimp only [b]
        linarith [show (0 : ℝ) < (k + 1 : ℕ) by positivity]
      have hb_ge : T₁ ≤ b := le_of_lt hb_gt
      have hsub : Set.Icc T₁ b ⊆ Set.Ici t₀ :=
        fun _ hx ↦ le_trans hT (le_trans (show T ≤ T₁ from hT₁) hx.1)
      obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hb_ge) (hv_cont.mono hsub).abs
      have hv_min_pos : 0 < |v t_min| :=
        abs_pos.mpr (hv_ne t_min (le_trans (show T ≤ T₁ from hT₁) ht_min_mem.1))
      set δ : ℝ := |v t_min| ^ lam
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hv_min_pos lam
      have hint_g : IntegrableOn (fun s ↦ |g s|) (Set.Ioc T₁ b) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_ge).mp
          ((hu.mono_t₀ hT).2.2 T₁ b (show T ≤ T₁ from hT₁) hb_ge).1.norm
      have hint_zero : ∫ s in Set.Ioc T₁ b, |g s| = 0 := by
        rw [← intervalIntegral.integral_of_le hb_ge]
        exact le_antisymm (hall b hb_gt)
          (intervalIntegral.integral_nonneg hb_ge fun _ _ ↦ abs_nonneg _)
      have hg_ae_zero : (fun s ↦ |g s|) =ᵐ[volume.restrict (Set.Ioc T₁ b)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_g).mp hint_zero
      filter_upwards [hg_ae_zero, ae_restrict_mem measurableSet_Ioc] with s hgs hs
      have hs_icc : s ∈ Set.Icc T₁ b := ⟨le_of_lt hs.1, hs.2⟩
      have hs0 : 0 ≤ s := le_trans hT₁_0 (le_of_lt hs.1)
      have hδ_le : δ ≤ |v s| ^ lam :=
        Real.rpow_le_rpow (abs_nonneg _) (ht_min hs_icc) (le_of_lt hlam)
      have h_abs_g : σ * g s ≤ |g s| := by
        rcases hσ with hσ1 | hσ1 <;> rw [hσ1] <;> simp [le_abs_self, neg_le_abs]
      have h_le0 : δ * a s ≤ 0 := by
        calc δ * a s = a s * δ := mul_comm _ _
          _ ≤ a s * |v s| ^ lam := mul_le_mul_of_nonneg_left hδ_le (ha_nn s hs0)
          _ ≤ σ * g s := hlow_g s (le_trans (show T ≤ T₁ from hT₁) (le_of_lt hs.1))
          _ ≤ |g s| := h_abs_g
          _ = 0 := hgs
      have ha_nonpos : a s ≤ 0 := nonpos_of_mul_nonpos_right h_le0 hδ_pos
      exact le_antisymm ha_nonpos (ha_nn s hs0)
    have hunion : Set.Ioi T₁ = ⋃ k : ℕ, Set.Ioc T₁ (T₁ + (k + 1 : ℕ)) := by
      ext s
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun hs ↦ ?_, fun ⟨k, hs1, _⟩ ↦ hs1⟩
      refine ⟨⌊s - T₁⌋₊, hs, ?_⟩
      have hlt : s - T₁ < (⌊s - T₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s - T₁)
      push_cast
      linarith
    rw [hunion]
    exact (ae_restrict_iUnion_iff _ _).mpr h_ioc_zero
  exact ODE.not_frequently_eq_zero_of_hasCaratheodoryDerivOn (hu.mono_t₀ hT) hσ hsign_ae hnontriv

/-- Any weakly oscillating solution `(x₁, x₂)` on `[t₀, ∞)` under the sign-power lower bounds and
moment divergence hypotheses is oscillatory on `[t₀, ∞)`. -/
theorem weaklyOscillating_isOscillating_k1
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ t₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hbound : SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂)
    (hdiv₁ : DivergesMomentIntegral n₁ a₁)
    (hcase : DivergesMomentIntegral n₂ a₂ ∨
      (ConvergesMomentIntegral n₂ a₂ ∧ DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁))
    (hsol : IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂)
    (hweak : IsWeaklyOscillatingOn t₀ x₁ x₂) :
    IsOscillatingOn t₀ x₁ x₂ := by
  rw [isWeaklyOscillatingOn_iff] at hweak
  rw [isOscillatingOn_iff]
  have hfreq_of_all : ∀ {u : ℝ → ℝ}, (∀ T ≥ t₀, ∃ t ≥ T, u t = 0) → ∃ᶠ t in atTop, u t = 0 := by
    intro u hu
    rw [Filter.frequently_atTop]
    intro T
    obtain ⟨t, ht, h0⟩ := hu (max T t₀) (le_max_right T t₀)
    exact ⟨t, le_trans (le_max_left T t₀) ht, h0⟩
  have ha₁_not_ae : ∀ T₁ ≥ 0, ¬ (a₁ =ᵐ[volume.restrict (Set.Ioi T₁)] 0) :=
    fun _ hT₁ ↦ not_ae_zero_Ioi_of_divergesMomentIntegral ha₁_loc hdiv₁ hT₁
  have ha₂_not_ae : ∀ T₁ ≥ 0, ¬ (a₂ =ᵐ[volume.restrict (Set.Ioi T₁)] 0) :=
    fun _ hT₁ ↦ not_ae_zero_Ioi_of_hcase hlam₁ ha₁_nn ha₂_nn ha₁_loc ha₂_loc hcase hT₁
  refine ⟨?_, ?_⟩
  · by_contra hnot1
    push Not at hnot1
    obtain ⟨T, hT, hne1⟩ := hnot1
    have hall2 : ∀ T₂ ≥ t₀, ∃ t ≥ T₂, x₂ t = 0 := hweak.resolve_left (by
      push Not
      exact ⟨T, hT, hne1⟩)
    exact not_frequently_eq_zero_of_coupled_bound ht₀ hT hlam₂ (Or.inr rfl)
      hsol.1.2 hsol.1.continuousOn_fst hne1 ha₂_nn ha₂_not_ae
      (fun t ht ↦ by
        have h2 := (hbound t (le_trans (le_trans ht₀ hT) (show T ≤ t from ht)) (x₁ t)).2
        linarith [show (-1 : ℝ) * f₂ t (x₁ t) * Real.sign (x₁ t) =
          -f₂ t (x₁ t) * Real.sign (x₁ t) by ring])
      (hfreq_of_all hall2)
  · by_contra hnot2
    push Not at hnot2
    obtain ⟨T, hT, hne2⟩ := hnot2
    have hall1 : ∀ T₁ ≥ t₀, ∃ t ≥ T₁, x₁ t = 0 := hweak.resolve_right (by
      push Not
      exact ⟨T, hT, hne2⟩)
    exact not_frequently_eq_zero_of_coupled_bound ht₀ hT hlam₁ (Or.inl rfl)
      hsol.1.1 hsol.1.continuousOn_snd hne2 ha₁_nn ha₁_not_ae
      (fun t ht ↦ by
        have h1 := (hbound t (le_trans (le_trans ht₀ hT) (show T ≤ t from ht)) (x₂ t)).1
        simpa using h1)
      (hfreq_of_all hall1)

/-! ### 3. Non-Existence of Bounded Non-Oscillating Solutions -/

private lemma iteratedDerivWithin_const_mul {k : ℕ} {u : ℝ → ℝ} {T t c : ℝ}
    (ht : T ≤ t) :
    iteratedDerivWithin k (fun s ↦ c * u s) (Set.Ici T) t =
      c * iteratedDerivWithin k u (Set.Ici T) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun r (hr : r ∈ Set.Ici T) ↦ ih hr) (ih ht)]
    by_cases hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k u (Set.Ici T)) (Set.Ici T) t
    · exact (hdiff.hasDerivWithinAt.const_mul c).derivWithin (uniqueDiffOn_Ici T t ht)
    · by_cases hc0 : c = 0
      · subst hc0
        simp
      · have hndiff :
            ¬ DifferentiableWithinAt ℝ (fun r ↦ c * iteratedDerivWithin k u (Set.Ici T) r)
              (Set.Ici T) t := by
          intro hmul
          have hdiv := hmul.const_mul c⁻¹
          have h_eq : (fun r ↦ c⁻¹ * (c * iteratedDerivWithin k u (Set.Ici T) r)) =
              iteratedDerivWithin k u (Set.Ici T) := by
            ext r
            field_simp [hc0]
          rw [h_eq] at hdiv
          exact hdiff hdiv
        rw [derivWithin_zero_of_not_differentiableWithinAt hdiff,
          derivWithin_zero_of_not_differentiableWithinAt hndiff, mul_zero]

private lemma hasCaratheodoryDerivOn_const_mul {n : ℕ} {u g : ℝ → ℝ} {T c : ℝ}
    (hu : ODE.HasCaratheodoryDerivOn n u g T) :
    ODE.HasCaratheodoryDerivOn n (fun t ↦ c * u t) (fun t ↦ c * g t) T := by
  rcases hu with ⟨hn, hc, hint⟩
  refine ⟨hn, hc.const_smul c, fun a b ha hab ↦ ?_⟩
  rcases hint a b ha hab with ⟨hi, heq⟩
  refine ⟨hi.const_mul c, ?_⟩
  rw [iteratedDerivWithin_const_mul (le_trans ha hab), iteratedDerivWithin_const_mul ha,
    intervalIntegral.integral_const_mul, ← mul_sub, heq]

private lemma integrableOn_moment_Ioi_of_shift {m : ℕ} {a : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (ha_nn : ∀ t ≥ 0, 0 ≤ a t)
    (ha_loc : LocallyIntegrableOn a (Set.Ici 0))
    (hshift : IntegrableOn (fun t ↦ ((t - T) ^ m / (m.factorial : ℝ)) * a t) (Set.Ioi T)) :
    IntegrableOn (fun t ↦ (t ^ m / (m.factorial : ℝ)) * a t) (Set.Ioi 0) := by
  set B : ℝ := 2 * T + 1
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hTB : T ≤ B := by dsimp only [B]; linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi hB]
  refine (integrableOn_moment_Ioc ha_loc).union ?_
  have hmeas : AEStronglyMeasurable (fun t ↦ (t ^ m / (m.factorial : ℝ)) * a t)
      (volume.restrict (Set.Ioi B)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (ha_loc.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hB)) le_rfl))
  refine ((hshift.mono_set (Set.Ioi_subset_Ioi hTB)).const_mul ((2 : ℝ) ^ m)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htB : B < t := ht
  have ht0 : 0 ≤ t := by dsimp only [B] at htB; linarith
  have hts : 0 ≤ t - T := by dsimp only [B] at htB; linarith
  have ht_le : t ≤ 2 * (t - T) := by dsimp only [B] at htB; linarith
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _))
    (ha_nn t ht0))]
  calc (t ^ m / (m.factorial : ℝ)) * a t
      ≤ ((2 * (t - T)) ^ m / (m.factorial : ℝ)) * a t :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 ht_le m) (Nat.cast_nonneg _))
          (ha_nn t ht0)
    _ = (2 : ℝ) ^ m * (((t - T) ^ m / (m.factorial : ℝ)) * a t) := by
        rw [mul_pow]
        ring

private lemma convergesMomentIntegral_of_shift_abs_bound {n : ℕ} {a g : ℝ → ℝ} {T c : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c)
    (ha_nn : ∀ t ≥ 0, 0 ≤ a t) (ha_loc : LocallyIntegrableOn a (Set.Ici 0))
    (hint_g : IntegrableOn (fun t ↦ ((t - T) ^ (n - 1) / ((n - 1).factorial : ℝ)) * |g t|)
      (Set.Ioi T))
    (hbound : ∀ t ≥ T, c * a t ≤ |g t|) :
    ConvergesMomentIntegral n a := by
  rw [convergesMomentIntegral_def]
  have ha_meas : AEStronglyMeasurable
      (fun t ↦ ((t - T) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t) (volume.restrict (Set.Ioi T)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (ha_loc.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hT)) le_rfl))
  have hshift : IntegrableOn
      (fun t ↦ ((t - T) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t) (Set.Ioi T) := by
    refine (hint_g.const_mul c⁻¹).mono' ha_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T ≤ t := le_of_lt ht
    have ht0 : 0 ≤ t := le_trans hT htT
    have hts : 0 ≤ t - T := sub_nonneg.mpr htT
    have hcoeff_nn : 0 ≤ (t - T) ^ (n - 1) / ((n - 1).factorial : ℝ) :=
      div_nonneg (pow_nonneg hts _) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg hcoeff_nn (ha_nn t ht0))]
    calc ((t - T) ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t
        = c⁻¹ * (((t - T) ^ (n - 1) / ((n - 1).factorial : ℝ)) * (c * a t)) := by
          field_simp [ne_of_gt hc]
      _ ≤ c⁻¹ * (((t - T) ^ (n - 1) / ((n - 1).factorial : ℝ)) * |g t|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound t htT) hcoeff_nn)
            (inv_nonneg.mpr (le_of_lt hc))
  exact integrableOn_moment_Ioi_of_shift hT ha_nn ha_loc hshift

private lemma convergesNestedMomentIntegral_of_shift_bounds
    {n₁ n₂ : ℕ} {a₁ a₂ g₁ g₂ u₂ : ℝ → ℝ} {lam₁ lam₂ T c₁ : ℝ}
    (hT : 0 ≤ T) (hlam₁ : 0 < lam₁) (hc₁ : 0 < c₁)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0)) (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hconv₂ : ConvergesMomentIntegral n₂ a₂)
    (hint_g₁ : IntegrableOn (fun t ↦ ((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * |g₁ t|)
      (Set.Ioi T))
    (hint_g₂ : IntegrableOn (fun s ↦ ((s - T) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * |g₂ s|)
      (Set.Ioi T))
    (hlow_g₁ : ∀ t ≥ T, a₁ t * u₂ t ^ lam₁ ≤ |g₁ t|)
    (hlow_g₂ : ∀ t ≥ T, c₁ ^ lam₂ * a₂ t ≤ |g₂ t|)
    (htail_u₂ : ∀ t ≥ T, ODE.tailPolyIntegral (n₂ - 1) (fun s ↦ |g₂ s|) t ≤ u₂ t) :
    ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁ := by
  rw [convergesNestedMomentIntegral_def]
  have hc₁_lam₂_nn : 0 ≤ c₁ ^ lam₂ := Real.rpow_nonneg (le_of_lt hc₁) _
  have hc₀_pos : 0 < (c₁ ^ lam₂) ^ lam₁ := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hc₁ _) _
  have htail_low : ∀ t ≥ T, c₁ ^ lam₂ * ODE.tailPolyIntegral (n₂ - 1) a₂ t ≤ u₂ t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT ht
    have hint_a₂ :=
      tailPolyIntegral_integrableOn_of_convergesMomentIntegral ha₂_nn ha₂_loc hconv₂ ht0
    have hint_g₂_t : IntegrableOn
        (fun s ↦ ((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * |g₂ s|) (Set.Ioi t) := by
      have hmeas_g₂_t : AEStronglyMeasurable
          (fun s ↦ ((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * |g₂ s|)
          (volume.restrict (Set.Ioi t)) := by
        have hratio_meas : AEStronglyMeasurable
            (fun s : ℝ ↦ ((s - t) / (s - T)) ^ (n₂ - 1)) (volume.restrict (Set.Ioi t)) :=
          Measurable.aestronglyMeasurable (by fun_prop)
        refine (hratio_meas.mul (hint_g₂.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Set.Ioi_subset_Ioi ht) le_rfl))).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hsT_ne : s - T ≠ 0 := by
          have : t < s := hs
          linarith [show T ≤ t from ht]
        simp only [Pi.mul_apply]
        rw [div_pow]
        field_simp [hsT_ne]
      refine (hint_g₂.mono_set (Set.Ioi_subset_Ioi ht)).mono' hmeas_g₂_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hst : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hst _) (Nat.cast_nonneg _))
        (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hst (by linarith) _) (Nat.cast_nonneg _))
        (abs_nonneg _)
    calc c₁ ^ lam₂ * ODE.tailPolyIntegral (n₂ - 1) a₂ t
        = ∫ s in Set.Ioi t,
            c₁ ^ lam₂ * (((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ s) := by
          rw [ODE.tailPolyIntegral_apply, ← integral_const_mul]
      _ ≤ ∫ s in Set.Ioi t,
            ((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * |g₂ s| := by
          refine setIntegral_mono_on (hint_a₂.const_mul _) hint_g₂_t measurableSet_Ioi fun s hs ↦ ?_
          have hst : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
          have hcoeff_nn : 0 ≤ (s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ) :=
            div_nonneg (pow_nonneg hst _) (Nat.cast_nonneg _)
          calc c₁ ^ lam₂ * (((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ s)
              = ((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (c₁ ^ lam₂ * a₂ s) := by ring
            _ ≤ ((s - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * |g₂ s| :=
                mul_le_mul_of_nonneg_left (hlow_g₂ s (le_trans ht (le_of_lt hs))) hcoeff_nn
      _ = ODE.tailPolyIntegral (n₂ - 1) (fun s ↦ |g₂ s|) t := by
          rw [ODE.tailPolyIntegral_apply]
      _ ≤ u₂ t := htail_u₂ t ht
  set C : ℝ := ODE.tailPolyIntegral (n₂ - 1) a₂ 0
  have hmeas_tail_Ioi : AEStronglyMeasurable
      (fun t ↦ (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁) (volume.restrict (Set.Ioi T)) :=
    aestronglyMeasurable_tailPolyIntegral_rpow ha₂_nn ha₂_loc hconv₂
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact le_trans hT (le_of_lt ht))
  have hshift_nest : IntegrableOn
      (fun t ↦ ((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
        (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
      (Set.Ioi T) := by
    have hmeas_lhs : AEStronglyMeasurable
        (fun t ↦ ((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
        (volume.restrict (Set.Ioi T)) :=
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (ha₁_loc.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono
            (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hT)) le_rfl))).mul
        hmeas_tail_Ioi
    refine (hint_g₁.const_mul (((c₁ ^ lam₂) ^ lam₁)⁻¹)).mono' hmeas_lhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T ≤ t := le_of_lt ht
    have ht0 : 0 ≤ t := le_trans hT htT
    have hts : 0 ≤ t - T := sub_nonneg.mpr htT
    have htail_nn : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ t := tailPolyIntegral_nonneg ha₂_nn ht0
    have hcoeff_nn : 0 ≤ ((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t :=
      mul_nonneg (div_nonneg (pow_nonneg hts _) (Nat.cast_nonneg _)) (ha₁_nn t ht0)
    rw [Real.norm_of_nonneg (mul_nonneg hcoeff_nn (Real.rpow_nonneg htail_nn _))]
    have hrpow : (c₁ ^ lam₂) ^ lam₁ * (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁ ≤
        u₂ t ^ lam₁ := by
      rw [← Real.mul_rpow hc₁_lam₂_nn htail_nn]
      exact Real.rpow_le_rpow (mul_nonneg hc₁_lam₂_nn htail_nn) (htail_low t htT) (le_of_lt hlam₁)
    calc ((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁
        = ((c₁ ^ lam₂) ^ lam₁)⁻¹ *
            (((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) *
              (a₁ t * ((c₁ ^ lam₂) ^ lam₁ * (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁))) := by
          field_simp [ne_of_gt hc₀_pos]
      _ ≤ ((c₁ ^ lam₂) ^ lam₁)⁻¹ *
            (((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * |g₁ t|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (le_trans (mul_le_mul_of_nonneg_left hrpow (ha₁_nn t ht0)) (hlow_g₁ t htT))
              (div_nonneg (pow_nonneg hts _) (Nat.cast_nonneg _)))
            (inv_nonneg.mpr (le_of_lt hc₀_pos))
  set B : ℝ := 2 * T + 1
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hTB : T ≤ B := by dsimp only [B]; linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi hB]
  refine IntegrableOn.union ?_ ?_
  · have hmeas_ioc : AEStronglyMeasurable
        (fun t ↦ (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
        (volume.restrict (Set.Ioc 0 B)) :=
      aestronglyMeasurable_tailPolyIntegral_rpow ha₂_nn ha₂_loc hconv₂
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact le_of_lt ht.1)
    refine ((integrableOn_moment_Ioc (m := n₁ - 1) ha₁_loc).mul_const (C ^ lam₁)).mono'
      ((integrableOn_moment_Ioc (m := n₁ - 1) ha₁_loc).aestronglyMeasurable.mul hmeas_ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have htail_nn : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ t := tailPolyIntegral_nonneg ha₂_nn ht0
    have htail_le : ODE.tailPolyIntegral (n₂ - 1) a₂ t ≤ C :=
      tailPolyIntegral_antitoneOn ha₂_nn ha₂_loc hconv₂ le_rfl ht0 ht0
    have hmom_nn : 0 ≤ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t :=
      mul_nonneg (div_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _)) (ha₁_nn t ht0)
    rw [Real.norm_of_nonneg (mul_nonneg hmom_nn (Real.rpow_nonneg htail_nn _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow htail_nn htail_le (le_of_lt hlam₁)) hmom_nn
  · have hmeas_ioiB : AEStronglyMeasurable
        (fun t ↦ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
        (volume.restrict (Set.Ioi B)) :=
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (ha₁_loc.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono
            (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hB)) le_rfl))).mul
        (hmeas_tail_Ioi.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hTB) le_rfl))
    refine ((hshift_nest.mono_set (Set.Ioi_subset_Ioi hTB)).const_mul ((2 : ℝ) ^ (n₁ - 1))).mono'
      hmeas_ioiB ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htB : B < t := ht
    have ht0 : 0 ≤ t := by dsimp only [B] at htB; linarith
    have hts : 0 ≤ t - T := by dsimp only [B] at htB; linarith
    have ht_le : t ≤ 2 * (t - T) := by dsimp only [B] at htB; linarith
    have htail_nn : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ t := tailPolyIntegral_nonneg ha₂_nn ht0
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (div_nonneg (pow_nonneg ht0 _) (Nat.cast_nonneg _)) (ha₁_nn t ht0))
      (Real.rpow_nonneg htail_nn _))]
    calc (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁
        ≤ ((2 * (t - T)) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
            (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 ht_le _) (Nat.cast_nonneg _))
              (ha₁_nn t ht0))
            (Real.rpow_nonneg htail_nn _)
      _ = (2 : ℝ) ^ (n₁ - 1) *
            (((t - T) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
              (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁) := by
          rw [mul_pow]
          ring

/-- No bounded proper solution `(x₁, x₂)` of system (1.4) can be non-oscillating on `[t₀, ∞)` when
`Even (n₁ + n₂)` (covering both even-even and odd-odd orders), `0 < lam₁`, `0 < lam₂` (strictly
generalizing `1 < lam₁ * lam₂` for bounded proper solutions), and the moment divergence criteria
hold. -/
theorem not_isNonOscillatingOn_of_bounded_k1
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ t₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hpar : Even (n₁ + n₂))
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hbound : SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂)
    (hdiv₁ : DivergesMomentIntegral n₁ a₁)
    (hcase : DivergesMomentIntegral n₂ a₂ ∨
      (ConvergesMomentIntegral n₂ a₂ ∧ DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁))
    (hsol : IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂)
    (hbdd : ∃ B : ℝ, ∀ t ≥ t₀, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) :
    ¬ IsNonOscillatingOn t₀ x₁ x₂ := by
  intro hnonosc
  rw [isNonOscillatingOn_iff] at hnonosc
  obtain ⟨T, hT, hne⟩ := hnonosc
  have hT0 : 0 ≤ T := le_trans ht₀ hT
  obtain ⟨s₁, hs₁, hx₁_sign⟩ :=
    exists_sign_mul_pos_of_ne_zero hsol.1.continuousOn_fst hT (fun t ht ↦ (hne t ht).1)
  obtain ⟨s₂, hs₂, hx₂_sign⟩ :=
    exists_sign_mul_pos_of_ne_zero hsol.1.continuousOn_snd hT (fun t ht ↦ (hne t ht).2)
  obtain ⟨B, hB⟩ := hbdd
  let u₁ : ℝ → ℝ := fun t ↦ s₁ * x₁ t
  let u₂ : ℝ → ℝ := fun t ↦ s₂ * x₂ t
  let g₁ : ℝ → ℝ := fun t ↦ s₁ * f₁ t (x₂ t)
  let g₂ : ℝ → ℝ := fun t ↦ s₂ * f₂ t (x₁ t)
  let σ₁ : ℝ := s₁ * s₂
  let σ₂ : ℝ := -σ₁
  have hσ₁ : σ₁ = 1 ∨ σ₁ = -1 := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp [σ₁]
  have hσ₂ : σ₂ = 1 ∨ σ₂ = -1 := by
    rcases hσ₁ with h | h <;> simp [σ₂, h]
  have hu₁ : ODE.HasCaratheodoryDerivOn n₁ u₁ g₁ T :=
    hasCaratheodoryDerivOn_const_mul (hsol.1.1.mono_t₀ hT)
  have hu₂ : ODE.HasCaratheodoryDerivOn n₂ u₂ g₂ T :=
    hasCaratheodoryDerivOn_const_mul (hsol.1.2.mono_t₀ hT)
  have hpos₁ : ∀ t ≥ T, 0 < u₁ t := fun t ht ↦ (hx₁_sign t ht).1
  have hpos₂ : ∀ t ≥ T, 0 < u₂ t := fun t ht ↦ (hx₂_sign t ht).1
  have hbdd₁ : ∀ t ≥ T, u₁ t ≤ B := fun t ht ↦ by
    dsimp only [u₁]
    rw [(hx₁_sign t ht).2.1]
    exact (hB t (le_trans hT (show T ≤ t from ht))).1
  have hbdd₂ : ∀ t ≥ T, u₂ t ≤ B := fun t ht ↦ by
    dsimp only [u₂]
    rw [(hx₂_sign t ht).2.1]
    exact (hB t (le_trans hT (show T ≤ t from ht))).2
  have hlow₁ : ∀ t ≥ T, a₁ t * u₂ t ^ lam₁ ≤ σ₁ * g₁ t := fun t ht ↦ by
    have h1 := (hbound t (le_trans (le_trans ht₀ hT) (show T ≤ t from ht)) (x₂ t)).1
    dsimp only [u₂, g₁, σ₁]
    rw [← (hx₂_sign t ht).2.1, (hx₂_sign t ht).2.2] at h1
    have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> ring
    calc a₁ t * (s₂ * x₂ t) ^ lam₁ ≤ f₁ t (x₂ t) * s₂ := h1
      _ = (s₁ * s₁) * (f₁ t (x₂ t) * s₂) := by rw [hs₁_sq, one_mul]
      _ = s₁ * s₂ * (s₁ * f₁ t (x₂ t)) := by ring
  have hlow₂ : ∀ t ≥ T, a₂ t * u₁ t ^ lam₂ ≤ σ₂ * g₂ t := fun t ht ↦ by
    have h2 := (hbound t (le_trans (le_trans ht₀ hT) (show T ≤ t from ht)) (x₁ t)).2
    dsimp only [u₁, g₂, σ₂, σ₁]
    rw [← (hx₁_sign t ht).2.1, (hx₁_sign t ht).2.2] at h2
    have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> ring
    calc a₂ t * (s₁ * x₁ t) ^ lam₂ ≤ -f₂ t (x₁ t) * s₁ := h2
      _ = (s₂ * s₂) * (-f₂ t (x₁ t) * s₁) := by rw [hs₂_sq, one_mul]
      _ = -(s₁ * s₂) * (s₂ * f₂ t (x₁ t)) := by ring
  have habs_g₁ : ∀ t ≥ T, a₁ t * u₂ t ^ lam₁ ≤ |g₁ t| := fun t ht ↦
    le_trans (hlow₁ t ht) (by rcases hσ₁ with h | h <;> rw [h] <;> simp [le_abs_self, neg_le_abs])
  have habs_g₂ : ∀ t ≥ T, a₂ t * u₁ t ^ lam₂ ≤ |g₂ t| := fun t ht ↦
    le_trans (hlow₂ t ht) (by rcases hσ₂ with h | h <;> rw [h] <;> simp [le_abs_self, neg_le_abs])
  have hsign₁ : ∀ᵐ t ∂volume.restrict (Set.Ici T), 0 ≤ σ₁ * g₁ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact le_trans
      (mul_nonneg (ha₁_nn t (le_trans hT0 ht)) (Real.rpow_nonneg (le_of_lt (hpos₂ t ht)) _))
      (hlow₁ t ht)
  have hsign₂ : ∀ᵐ t ∂volume.restrict (Set.Ici T), 0 ≤ σ₂ * g₂ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact le_trans
      (mul_nonneg (ha₂_nn t (le_trans hT0 ht)) (Real.rpow_nonneg (le_of_lt (hpos₁ t ht)) _))
      (hlow₂ t ht)
  obtain ⟨_, ⟨_, _, hmono₁⟩, hint₁, _, _⟩ :=
    ODE.kiguradze_bounded_sign hu₁ hpos₁ hbdd₁ hσ₁ hsign₁
  obtain ⟨_, ⟨_, _, hmono₂⟩, hint₂, _, htail₂⟩ :=
    ODE.kiguradze_bounded_sign hu₂ hpos₂ hbdd₂ hσ₂ hsign₂
  have hpow_eq : (-1 : ℝ) ^ n₂ = (-1 : ℝ) ^ n₁ := by
    have hmul : (-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ n₂ = 1 := by
      rw [← pow_add]
      exact hpar.neg_one_pow
    rcases neg_one_pow_eq_or ℝ n₁ with h1 | h1 <;> rw [h1] at hmul ⊢ <;> linarith
  let τ : ℝ := (-1 : ℝ) ^ n₁ * σ₁
  have hτ : τ = 1 ∨ τ = -1 := by
    rcases neg_one_pow_eq_or ℝ n₁ with h1 | h1 <;>
      rcases hσ₁ with h2 | h2 <;> simp [τ, h1, h2]
  have hσ₂_eq : (-1 : ℝ) ^ n₂ * σ₂ = -τ := by
    dsimp only [τ, σ₂]
    rw [hpow_eq]
    ring
  rcases hτ with hτ_pos | hτ_neg
  · have hσ₂_neg : (-1 : ℝ) ^ n₂ * σ₂ = -1 := by
      rw [hσ₂_eq, hτ_pos]
    have hm₂ : MonotoneOn u₂ (Set.Ici T) := hmono₂ hσ₂_neg
    have hconv₁ : ConvergesMomentIntegral n₁ a₁ :=
      convergesMomentIntegral_of_shift_abs_bound hT0 (Real.rpow_pos_of_pos (hpos₂ T le_rfl) _)
        ha₁_nn ha₁_loc hint₁ fun t ht ↦ by
          have hu₂_ge : u₂ T ≤ u₂ t := hm₂ le_rfl ht ht
          calc u₂ T ^ lam₁ * a₁ t = a₁ t * u₂ T ^ lam₁ := mul_comm _ _
            _ ≤ a₁ t * u₂ t ^ lam₁ :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_of_lt (hpos₂ T le_rfl)) hu₂_ge (le_of_lt hlam₁))
                  (ha₁_nn t (le_trans hT0 (show T ≤ t from ht)))
            _ ≤ |g₁ t| := habs_g₁ t ht
    exact hdiv₁ hconv₁
  · have hσ₁_even : (-1 : ℝ) ^ n₁ * σ₁ = -1 := hτ_neg
    have hσ₂_even : (-1 : ℝ) ^ n₂ * σ₂ = 1 := by
      rw [hσ₂_eq, hτ_neg]
      ring
    have hm₁ : MonotoneOn u₁ (Set.Ici T) := hmono₁ hσ₁_even
    have hlow_g₂_T : ∀ t ≥ T, u₁ T ^ lam₂ * a₂ t ≤ |g₂ t| := fun t ht ↦ by
      have hu₁_ge : u₁ T ≤ u₁ t := hm₁ le_rfl ht ht
      calc u₁ T ^ lam₂ * a₂ t = a₂ t * u₁ T ^ lam₂ := mul_comm _ _
        _ ≤ a₂ t * u₁ t ^ lam₂ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (le_of_lt (hpos₁ T le_rfl)) hu₁_ge (le_of_lt hlam₂))
              (ha₂_nn t (le_trans hT0 (show T ≤ t from ht)))
        _ ≤ |g₂ t| := habs_g₂ t ht
    rcases hcase with hdiv₂ | ⟨hconv₂, hdiv_nest⟩
    · exact hdiv₂ (convergesMomentIntegral_of_shift_abs_bound hT0
        (Real.rpow_pos_of_pos (hpos₁ T le_rfl) _) ha₂_nn ha₂_loc hint₂ hlow_g₂_T)
    · exact hdiv_nest (convergesNestedMomentIntegral_of_shift_bounds hT0 hlam₁
        (hpos₁ T le_rfl) ha₁_nn ha₂_nn ha₁_loc ha₂_loc hconv₂ hint₁ hint₂
        habs_g₁ hlow_g₂_T (htail₂ hσ₂_even))

/-! ### 4. Main Oscillation Sufficiency Theorems (`k = 1` and `k ∈ {1, 2}`) -/

/-- **Theorem 3.1 (`k = 1` case)** of Bharadwaj–Baruah (`arXiv:2303.02914v1`,
`\label{theorem1 for simp osc system}`): under the one-sided sign-power lower bounds (3.1),
total parity `Even (n₁ + n₂)` (covering both even-even and odd-odd orders), positive exponents
`0 < lam₁` and `0 < lam₂` (strictly generalizing `1 < lam₁ * lam₂` for bounded proper solutions),
divergence of the `n₁`-moment integral of `a₁`, and either divergence of the `n₂`-moment integral
of `a₂` or convergence of the `n₂`-moment integral of `a₂` together with divergence of the nested
moment integral (3.5), every bounded proper solution `(x₁, x₂)` on `[t₀, ∞)` oscillates. -/
theorem theorem1_k1
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ t₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hpar : Even (n₁ + n₂))
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hbound : SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂)
    (hdiv₁ : DivergesMomentIntegral n₁ a₁)
    (hcase : DivergesMomentIntegral n₂ a₂ ∨
      (ConvergesMomentIntegral n₂ a₂ ∧ DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁))
    (hsol : IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂)
    (hbdd : ∃ B : ℝ, ∀ t ≥ t₀, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) :
    IsOscillatingOn t₀ x₁ x₂ := by
  have hnot_nonosc : ¬ IsNonOscillatingOn t₀ x₁ x₂ :=
    not_isNonOscillatingOn_of_bounded_k1 ht₀ hpar hlam₁ hlam₂
      ha₁_nn ha₂_nn ha₁_loc ha₂_loc hbound hdiv₁ hcase hsol hbdd
  exact weaklyOscillating_isOscillating_k1 ht₀ hlam₁ hlam₂
    ha₁_nn ha₂_nn ha₁_loc ha₂_loc hbound hdiv₁ hcase hsol
    (not_isNonOscillatingOn_iff.mp hnot_nonosc)

/-- **Theorem 3.1** of Bharadwaj–Baruah (`arXiv:2303.02914v1`,
`\label{theorem1 for simp osc system}`): for either index choice `k ∈ {1, 2}`, under total parity
`Even (n₁ + n₂)` (covering both even-even and odd-odd orders) and positive exponents `0 < lam₁`
and `0 < lam₂` (strictly generalizing `1 < lam₁ * lam₂` for bounded proper solutions), if the
`n_k`-moment integral of `a_k` diverges and either the `n_{3-k}`-moment integral of `a_{3-k}`
diverges or converges together with divergence of the nested moment integral (3.5), then every
bounded proper solution `(x₁, x₂)` of system (1.4) on `[t₀, ∞)` oscillates. -/
theorem theorem1
    {k n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ t₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ}
    (hk : k = 1 ∨ k = 2)
    (ht₀ : 0 ≤ t₀) (hpar : Even (n₁ + n₂))
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (ha₁_loc : LocallyIntegrableOn a₁ (Set.Ici 0))
    (ha₂_loc : LocallyIntegrableOn a₂ (Set.Ici 0))
    (hbound : SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂)
    (hdiv_k : if k = 1 then DivergesMomentIntegral n₁ a₁ else DivergesMomentIntegral n₂ a₂)
    (hcase_k : if k = 1 then
        (DivergesMomentIntegral n₂ a₂ ∨
          (ConvergesMomentIntegral n₂ a₂ ∧ DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁))
      else
        (DivergesMomentIntegral n₁ a₁ ∨
          (ConvergesMomentIntegral n₁ a₁ ∧ DivergesNestedMomentIntegral n₂ n₁ a₂ a₁ lam₂)))
    (hsol : IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂)
    (hbdd : ∃ B : ℝ, ∀ t ≥ t₀, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) :
    IsOscillatingOn t₀ x₁ x₂ := by
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hdiv_k hcase_k
    exact theorem1_k1 ht₀ hpar hlam₁ hlam₂
      ha₁_nn ha₂_nn ha₁_loc ha₂_loc hbound hdiv_k hcase_k hsol hbdd
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hdiv_k hcase_k
    obtain ⟨B, hB⟩ := hbdd
    have hbdd_swap : ∃ B : ℝ, ∀ t ≥ t₀, |x₂ t| ≤ B ∧ |-x₁ t| ≤ B :=
      ⟨B, fun t ht ↦ ⟨(hB t ht).2, by simpa [abs_neg] using (hB t ht).1⟩⟩
    exact isOscillatingOn_swap_iff.mp
      (theorem1_k1 ht₀ (add_comm n₂ n₁ ▸ hpar) hlam₂ hlam₁
        ha₂_nn ha₁_nn ha₂_loc ha₁_loc hbound.swap hdiv_k hcase_k hsol.swap hbdd_swap)

end Papers.arxiv_2303_02914
