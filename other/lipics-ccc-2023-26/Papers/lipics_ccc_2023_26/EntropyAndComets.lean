/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.Defs

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Entropy Conditioning, Comets, and Chain-Rule Lemmas

This module proves the probabilistic and combinatorial building blocks from Sections 3 and 4 of
Emanuele Viola's CCC 2023 paper "New Sampling Lower Bounds via the Separator":

- Event characterization of statistical distance (`abs_sum_sub_sum_le_dist`,
  `dist_le_of_forall_event`, `statDist_eq_sSup_event`);
- Conditioning on a positive-mass finset (`condFinsetPMF`, `lemma_15`);
- The comet-finding lemma (`exists_comet_of_card`, `lemma_21`);
- The entropy chain-rule / Pinsker lemma (`lemma_22`);
- The transcript partition lemma (`lemma_24`).
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Statistical Distance Event Characterization -/

private theorem sum_sub_sum_le_dist {α : Type*} [Fintype α] (P Q : PMF α) (T : Finset α) :
    (∑ x ∈ T, (P x).toReal) - (∑ x ∈ T, (Q x).toReal) ≤ dist P Q := by
  classical
  rw [dist_eq_sum_filter_lt, ← Finset.sum_sub_distrib, Finset.sum_filter]
  calc
    ∑ x ∈ T, ((P x).toReal - (Q x).toReal)
      ≤ ∑ x ∈ T, (if (Q x).toReal < (P x).toReal then (P x).toReal - (Q x).toReal else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hx
        · exact le_rfl
        · linarith
    _ ≤ ∑ x : α, (if (Q x).toReal < (P x).toReal then (P x).toReal - (Q x).toReal else 0) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun x => ?_
        split_ifs with hx
        · linarith
        · exact le_rfl

theorem abs_sum_sub_sum_le_dist {α : Type*} [Fintype α] (P Q : PMF α) (T : Finset α) :
    |(∑ x ∈ T, (P x).toReal) - (∑ x ∈ T, (Q x).toReal)| ≤ dist P Q := by
  refine abs_le.mpr ⟨?_, sum_sub_sum_le_dist P Q T⟩
  have h := sum_sub_sum_le_dist Q P T
  rw [dist_comm] at h
  linarith

theorem dist_le_of_forall_event {α : Type*} [Fintype α] (P Q : PMF α) {δ : ℝ}
    (h : ∀ T : Finset α, |(∑ x ∈ T, (P x).toReal) - (∑ x ∈ T, (Q x).toReal)| ≤ δ) :
    dist P Q ≤ δ := by
  classical
  let T := Finset.univ.filter fun a : α => (Q a).toReal < (P a).toReal
  rw [dist_eq_sum_filter_lt, Finset.sum_sub_distrib]
  exact (le_abs_self _).trans (h T)

theorem statDist_eq_sSup_event {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q = sSup { r : ℝ | ∃ T : Finset α,
      r = |(∑ x ∈ T, (P x).toReal) - (∑ x ∈ T, (Q x).toReal)| } := by
  classical
  let S : Set ℝ := { r : ℝ | ∃ T : Finset α,
    r = |(∑ x ∈ T, (P x).toReal) - (∑ x ∈ T, (Q x).toReal)| }
  have hne : S.Nonempty := ⟨0, ∅, by simp⟩
  have hbdd : BddAbove S := ⟨dist P Q, by rintro r ⟨T, rfl⟩; exact abs_sum_sub_sum_le_dist P Q T⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine le_csSup hbdd ?_
    refine ⟨Finset.univ.filter fun a : α => (Q a).toReal < (P a).toReal, ?_⟩
    rw [dist_eq_sum_filter_lt, Finset.sum_sub_distrib, abs_of_nonneg]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      linarith
  · rintro r ⟨T, rfl⟩
    exact abs_sum_sub_sum_le_dist P Q T

/-! ### 2. Conditioning on a Positive-Mass Finset and Lemma 15 -/

/-- Conditional distribution of `P` on a positive-mass finset `S₀`. -/
noncomputable def condFinsetPMF {α : Type*} [Fintype α] (P : PMF α) (S₀ : Finset α)
    (hpos : 0 < ∑ x ∈ S₀, (P x).toReal) : PMF α := by
  classical
  refine PMF.ofFintype
    (fun x => if x ∈ S₀ then ENNReal.ofReal ((P x).toReal / ∑ y ∈ S₀, (P y).toReal) else 0) ?_
  have hsum_ne : ∑ y ∈ S₀, (P y).toReal ≠ 0 := hpos.ne'
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcast : ∑ x ∈ S₀, ENNReal.ofReal ((P x).toReal / ∑ y ∈ S₀, (P y).toReal) =
      ENNReal.ofReal (∑ x ∈ S₀, (P x).toReal / ∑ y ∈ S₀, (P y).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro x _
    exact div_nonneg ENNReal.toReal_nonneg hpos.le
  rw [hcast, ← Finset.sum_div, div_self hsum_ne, ENNReal.ofReal_one]

theorem condFinsetPMF_apply_mem {α : Type*} [Fintype α] (P : PMF α) (S₀ : Finset α)
    (hpos : 0 < ∑ x ∈ S₀, (P x).toReal) {x : α} (hx : x ∈ S₀) :
    (condFinsetPMF P S₀ hpos x).toReal = (P x).toReal / ∑ y ∈ S₀, (P y).toReal := by
  classical
  simp only [condFinsetPMF, PMF.ofFintype_apply, hx, ↓reduceIte]
  exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)

@[simp]
theorem condFinsetPMF_apply {α : Type*} [Fintype α] [DecidableEq α] (P : PMF α) (S₀ : Finset α)
    (hpos : 0 < ∑ x ∈ S₀, (P x).toReal) (x : α) :
    (condFinsetPMF P S₀ hpos x).toReal =
      if x ∈ S₀ then (P x).toReal / ∑ y ∈ S₀, (P y).toReal else 0 := by
  by_cases hx : x ∈ S₀
  · simp [hx, condFinsetPMF_apply_mem P S₀ hpos hx]
  · simp only [hx, ↓reduceIte]
    classical
    simp [condFinsetPMF, PMF.ofFintype_apply, hx]

theorem condFinsetPMF_support {α : Type*} [Fintype α] (P : PMF α) (S₀ : Finset α)
    (hpos : 0 < ∑ x ∈ S₀, (P x).toReal) {x : α} (hx : x ∉ S₀) :
    condFinsetPMF P S₀ hpos x = 0 := by
  classical
  simp [condFinsetPMF, PMF.ofFintype_apply, hx]

theorem preimage_filter_nonempty {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] (f : α → β) (S₀ : Finset β)
    (hpos : 0 < ∑ y ∈ S₀, (((uniformOfFintype α).map f) y).toReal) :
    (Finset.univ.filter fun x : α => f x ∈ S₀).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ y ∈ S₀, (((uniformOfFintype α).map f) y).toReal = 0 := by
    intro y hy
    rw [map_apply_toReal]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hxy
    · exfalso
      have hmem : x ∈ Finset.univ.filter (fun z : α => f z ∈ S₀) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ x, hxy ▸ hy⟩
      rw [hempty] at hmem
      simp at hmem
    · rfl
  rw [Finset.sum_eq_zero hzero] at hpos
  exact lt_irrefl 0 hpos

theorem preimage_filter_card_div {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] (f : α → β) (S₀ : Finset β) :
    ((Finset.univ.filter fun x : α => f x ∈ S₀).card : ℝ) / (Fintype.card α : ℝ) =
      ∑ y ∈ S₀, (((uniformOfFintype α).map f) y).toReal := by
  classical
  simp_rw [map_apply_toReal]
  rw [Finset.sum_comm]
  have hinner : ∀ x : α,
      (∑ y ∈ S₀, if y = f x then ((uniformOfFintype α) x).toReal else 0) =
        if f x ∈ S₀ then (Fintype.card α : ℝ)⁻¹ else 0 := by
    intro x
    by_cases hx : f x ∈ S₀
    · rw [Finset.sum_ite_eq']
      simp [hx, uniformOfFintype_apply]
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy => ?_
      split_ifs with hxy
      · exfalso; exact hx (hxy ▸ hy)
      · rfl
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem map_uniformOfFinset_preimage_eq_condFinsetPMF {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [DecidableEq β] (f : α → β) (S₀ : Finset β)
    (hpos : 0 < ∑ y ∈ S₀, (((uniformOfFintype α).map f) y).toReal)
    (hD : (Finset.univ.filter fun x : α => f x ∈ S₀).Nonempty :=
      preimage_filter_nonempty f S₀ hpos) :
    (uniformOfFinset (Finset.univ.filter fun x : α => f x ∈ S₀) hD).map f =
      condFinsetPMF ((uniformOfFintype α).map f) S₀ hpos := by
  classical
  let D := Finset.univ.filter fun x : α => f x ∈ S₀
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (_root_.PMF.apply_ne_top _ y)
    (_root_.PMF.apply_ne_top _ y)).mp ?_
  rw [map_apply_toReal, condFinsetPMF_apply]
  have hD_card : (D.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD.card_pos).ne'
  have hsum_eq : (D.card : ℝ) / (Fintype.card α : ℝ) =
      ∑ z ∈ S₀, (((uniformOfFintype α).map f) z).toReal :=
    preimage_filter_card_div f S₀
  by_cases hy : y ∈ S₀
  · simp only [hy, ↓reduceIte]
    rw [← hsum_eq, map_apply_toReal]
    have hlhs : (∑ x : α, if y = f x then
        ((uniformOfFinset D hD) x).toReal else 0) =
        ((D.filter fun x => y = f x).card : ℝ) / (D.card : ℝ) := by
      have hterm : ∀ x : α,
          (if y = f x then ((uniformOfFinset D hD) x).toReal else 0) =
            if x ∈ D.filter (fun z => y = f z) then (D.card : ℝ)⁻¹ else 0 := by
        intro x
        by_cases hxD : x ∈ D <;> by_cases hxy : y = f x
        · simp [hxD, hxy, uniformOfFinset_apply]
        · simp [hxy]
        · exfalso; exact hxD (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy ▸ hy⟩)
        · simp [hxy]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hrhs : (∑ x : α, if y = f x then ((uniformOfFintype α) x).toReal else 0) /
        ((D.card : ℝ) / (Fintype.card α : ℝ)) =
        ((D.filter fun x => y = f x).card : ℝ) / (D.card : ℝ) := by
      have hnum : (∑ x : α, if y = f x then ((uniformOfFintype α) x).toReal else 0) =
          ((D.filter fun x => y = f x).card : ℝ) / (Fintype.card α : ℝ) := by
        have hterm : ∀ x : α,
            (if y = f x then ((uniformOfFintype α) x).toReal else 0) =
              if x ∈ D.filter (fun z => y = f z) then (Fintype.card α : ℝ)⁻¹ else 0 := by
          intro x
          by_cases hxD : x ∈ D <;> by_cases hxy : y = f x
          · simp [hxD, hxy, uniformOfFintype_apply]
          · simp [hxy]
          · exfalso; exact hxD (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy ▸ hy⟩)
          · simp [hxy]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          div_eq_mul_inv]
      rw [hnum]
      have hα_ne : (Fintype.card α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      field_simp
    rw [hlhs, hrhs]
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hxy
    · have hfx : f x ∉ S₀ := hxy ▸ hy
      simp [uniformOfFinset_apply, hfx]
    · rfl

theorem lemma_15 {α : Type*} [Fintype α] (P : PMF α) (S : Finset α) (hS : S.Nonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (_hε_lb : Real.sqrt (8 / (S.card : ℝ)) ≤ ε)
    (hdist : dist P (uniformOfFinset S hS) ≤ 1 - ε) :
    ∃ (S₀ : Finset α) (hpos : 0 < ∑ x ∈ S₀, (P x).toReal),
      S₀ ⊆ S ∧ S₀.Nonempty ∧ ε / 4 ≤ ∑ x ∈ S₀, (P x).toReal ∧
        Real.logb 2 (S.card : ℝ) - Real.logb 2 (8 / ε ^ 2) ≤
          minEntropy (condFinsetPMF P S₀ hpos) := by
  classical
  let k : ℝ := S.card
  have hk_pos : 0 < k := Nat.cast_pos.mpr hS.card_pos
  let t : ℝ := 2 / (ε * k)
  have ht_pos : 0 < t := by positivity
  let S₀ : Finset α := S.filter fun x => (P x).toReal ≤ t
  let H : Finset α := S.filter fun x => t < (P x).toReal
  have hS_split : Disjoint S₀ H ∧ S₀ ∪ H = S := by
    refine ⟨Finset.disjoint_filter.mpr fun x _ h1 h2 => not_le.mpr h2 h1, ?_⟩
    ext x
    simp only [S₀, H, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hle : (P x).toReal ≤ t
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, lt_of_not_ge hle⟩
  have hH_card : (H.card : ℝ) ≤ ε * k / 2 := by
    have h1 : (H.card : ℝ) * t ≤ ∑ x ∈ H, (P x).toReal := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx => ?_
      exact (Finset.mem_filter.mp hx).2.le
    have h2 : ∑ x ∈ H, (P x).toReal ≤ 1 := by
      calc ∑ x ∈ H, (P x).toReal
        _ ≤ ∑ x : α, (P x).toReal := Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := sum_toReal P
    have h3 : (H.card : ℝ) * t ≤ 1 := h1.trans h2
    calc (H.card : ℝ) ≤ 1 / t := (le_div_iff₀ ht_pos).mpr h3
      _ = ε * k / 2 := by simp [t]
  have hoverlap : ε ≤ ∑ x ∈ S, min (P x).toReal (1 / k) := by
    have hmin := sum_min_toReal P (uniformOfFinset S hS)
    have hε_le : ε ≤ ∑ x : α, min (P x).toReal ((uniformOfFinset S hS) x).toReal := by
      linarith
    have hS_eq : (∑ x : α, min (P x).toReal ((uniformOfFinset S hS) x).toReal) =
        ∑ x ∈ S, min (P x).toReal (1 / k) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [uniformOfFinset_apply, hx, k]
      · intro x _ hxS
        simp [uniformOfFinset_apply, hxS]
    exact hS_eq ▸ hε_le
  have hS₀_sum : ε / 2 ≤ ∑ x ∈ S₀, (P x).toReal := by
    have hsum_split : (∑ x ∈ S, min (P x).toReal (1 / k)) =
        (∑ x ∈ S₀, min (P x).toReal (1 / k)) + (∑ x ∈ H, min (P x).toReal (1 / k)) := by
      rw [← hS_split.2, Finset.sum_union hS_split.1]
    have h1 : ∑ x ∈ S₀, min (P x).toReal (1 / k) ≤ ∑ x ∈ S₀, (P x).toReal :=
      Finset.sum_le_sum fun _ _ => min_le_left _ _
    have h2 : ∑ x ∈ H, min (P x).toReal (1 / k) ≤ (H.card : ℝ) * (1 / k) := by
      calc ∑ x ∈ H, min (P x).toReal (1 / k)
        _ ≤ ∑ _x ∈ H, (1 / k) := Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = (H.card : ℝ) * (1 / k) := by simp
    have h3 : (H.card : ℝ) * (1 / k) ≤ ε / 2 := by
      calc (H.card : ℝ) * (1 / k) ≤ (ε * k / 2) * (1 / k) := by
            exact mul_le_mul_of_nonneg_right hH_card (by positivity)
        _ = ε / 2 := by field_simp
    linarith
  have hpos : 0 < ∑ x ∈ S₀, (P x).toReal := by linarith
  have hS₀_ne : S₀.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hpos
  refine ⟨S₀, hpos, Finset.filter_subset _ S, hS₀_ne, by linarith, ?_⟩
  rw [le_minEntropy_iff]
  have hpow : (2 : ℝ) ^ (-(Real.logb 2 k - Real.logb 2 (8 / ε ^ 2))) = 8 / (ε ^ 2 * k) := by
    have hsub : -(Real.logb 2 k - Real.logb 2 (8 / ε ^ 2)) = Real.logb 2 (8 / (ε ^ 2 * k)) := by
      rw [neg_sub, ← Real.logb_div (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [hsub, Real.rpow_logb two_pos (by norm_num) (by positivity)]
  rw [hpow]
  intro x
  rw [condFinsetPMF_apply]
  split_ifs with hx
  · have hx_le : (P x).toReal ≤ 2 / (ε * k) := (Finset.mem_filter.mp hx).2
    have hdiv : (P x).toReal / ∑ y ∈ S₀, (P y).toReal ≤ (2 / (ε * k)) / (ε / 2) :=
      div_le_div₀ (by positivity) hx_le (by positivity) hS₀_sum
    have heq : (2 / (ε * k)) / (ε / 2) = 4 / (ε ^ 2 * k) := by field_simp; ring
    have h48 : 4 / (ε ^ 2 * k) ≤ 8 / (ε ^ 2 * k) := by
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact hdiv.trans (heq ▸ h48)
  · exact div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hk_pos.le)

/-! ### 3. Comet-Finding Lemma (Lemma 21) -/

private theorem bernoulli_add_one_div_pow (d : ℕ) (hd : 1 ≤ d) :
    (2 : ℝ) ≤ (1 + 1 / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (-2 : ℝ) ≤ 1 / (d : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    linarith
  have h := one_add_mul_le_pow h1 d
  have hmul : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
  linarith

private theorem sort_strict {A : Finset ℕ} {p q : ℕ}
    (hp : p < (A.sort (· ≤ ·)).length) (hq : q < (A.sort (· ≤ ·)).length) (hpq : p < q) :
    (A.sort (· ≤ ·))[p] < (A.sort (· ≤ ·))[q] := by
  have hle : (A.sort (· ≤ ·))[p] ≤ (A.sort (· ≤ ·))[q] :=
    List.pairwise_iff_getElem.mp (A.pairwise_sort (· ≤ ·)) p q hp hq hpq
  have hne : (A.sort (· ≤ ·))[p] ≠ (A.sort (· ≤ ·))[q] :=
    (List.nodup_iff_injective_getElem.mp (A.sort_nodup (· ≤ ·))).ne
      (Fin.ne_of_lt (show (⟨p, hp⟩ : Fin _) < ⟨q, hq⟩ from hpq))
  exact lt_of_le_of_ne hle hne

theorem exists_comet_of_card {m d : ℕ} (hd : 1 ≤ d) {A : Finset ℕ}
    (hAm : ∀ x ∈ A, x < m) (hcard : d * Nat.clog 2 m + 2 ≤ A.card) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, IsComet d i j k := by
  by_contra hnone
  push Not at hnone
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hA_le : A.card ≤ 1 := by
      have hsub : A ⊆ {0} := fun x hx => by
        have hxm := hAm x hx
        simp only [Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hclog_pos : 1 ≤ Nat.clog 2 m := by
    have : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm2
    omega
  let s : List ℕ := A.sort (· ≤ ·)
  have hs_len : s.length = A.card := A.length_sort (· ≤ ·)
  have hs_mem : ∀ {p : ℕ} (hp : p < s.length), s[p] ∈ A := fun hp =>
    (A.mem_sort (· ≤ ·)).mp (List.getElem_mem hp)
  have hn_ge : d * Nat.clog 2 m + 2 ≤ s.length := hs_len ▸ hcard
  have hn3 : 3 ≤ s.length := by
    have : 0 < d * Nat.clog 2 m := Nat.mul_pos hd hclog_pos
    omega
  let x : ℕ → ℝ := fun p => if hp : p < s.length then
    (s[p] : ℝ) - (s[0]'(by omega) : ℝ) else 0
  have hx_step : ∀ {p : ℕ} (hp : p + 1 < s.length) (h1 : 1 ≤ p),
      (1 + 1 / (d : ℝ)) * x p < x (p + 1) := by
    intro p hp h1
    have h0 : 0 < s.length := by omega
    have hpp : p < s.length := by omega
    have hs0_mem : s[0] ∈ A := hs_mem h0
    have hsp_mem : s[p] ∈ A := hs_mem hpp
    have hsp1_mem : s[p + 1] ∈ A := hs_mem hp
    have hno : ¬ IsComet d s[0] s[p] s[p + 1] := hnone s[0] hs0_mem s[p] hsp_mem s[p + 1] hsp1_mem
    have hlt1 : s[0] < s[p] := sort_strict h0 hpp h1
    have hlt2 : s[p] < s[p + 1] := sort_strict hpp hp (Nat.lt_succ_self p)
    have hnat : s[p] - s[0] < d * (s[p + 1] - s[p]) := by
      by_contra hle
      exact hno ⟨hlt1, hlt2, not_lt.mp hle⟩
    have hreal : (s[p] : ℝ) - (s[0] : ℝ) < (d : ℝ) * ((s[p + 1] : ℝ) - (s[p] : ℝ)) := by
      have hcast : ((s[p] - s[0] : ℕ) : ℝ) < ((d * (s[p + 1] - s[p]) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hnat
      rw [Nat.cast_sub hlt1.le, Nat.cast_mul, Nat.cast_sub hlt2.le] at hcast
      exact hcast
    have hx_p : x p = (s[p] : ℝ) - (s[0] : ℝ) := by simp [x, hpp]
    have hx_p1 : x (p + 1) = (s[p + 1] : ℝ) - (s[0] : ℝ) := by simp [x, hp]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [hx_p, hx_p1]
    have hdiv : ((s[p] : ℝ) - (s[0] : ℝ)) / (d : ℝ) < (s[p + 1] : ℝ) - (s[p] : ℝ) :=
      (div_lt_iff₀' hd_pos).mpr hreal
    linarith [show (1 + 1 / (d : ℝ)) * ((s[p] : ℝ) - (s[0] : ℝ)) =
      ((s[p] : ℝ) - (s[0] : ℝ)) + ((s[p] : ℝ) - (s[0] : ℝ)) / (d : ℝ) by ring]
  have hx1 : 1 ≤ x 1 := by
    have h0 : 0 < s.length := by omega
    have h1 : 1 < s.length := by omega
    have hlt : s[0] < s[1] := sort_strict h0 h1 (by omega)
    have hx_1 : x 1 = (s[1] : ℝ) - (s[0] : ℝ) := by simp [x, h1]
    rw [hx_1]
    have hcast : (s[0] : ℝ) + 1 ≤ (s[1] : ℝ) := by exact_mod_cast hlt
    simp only [Nat.cast_one] at hcast
    linarith
  have hx_pow : ∀ {t : ℕ}, 2 ≤ t → t < s.length → (1 + 1 / (d : ℝ)) ^ (t - 1) < x t := by
    intro t ht2 hts
    induction t, ht2 using Nat.le_induction with
    | base =>
      have hstep := hx_step hts le_rfl
      have hpos_r : (0 : ℝ) < 1 + 1 / (d : ℝ) := by positivity
      calc (1 + 1 / (d : ℝ)) ^ (2 - 1)
        _ = (1 + 1 / (d : ℝ)) * 1 := by norm_num
        _ ≤ (1 + 1 / (d : ℝ)) * x 1 := mul_le_mul_of_nonneg_left hx1 hpos_r.le
        _ < x 2 := hstep
    | succ k hk ih =>
      have hks : k < s.length := by omega
      have hstep := hx_step hts (by omega)
      have hpos_r : (0 : ℝ) < 1 + 1 / (d : ℝ) := by positivity
      have ih' := ih hks
      calc (1 + 1 / (d : ℝ)) ^ (k + 1 - 1)
        _ = (1 + 1 / (d : ℝ)) * (1 + 1 / (d : ℝ)) ^ (k - 1) := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
        _ < (1 + 1 / (d : ℝ)) * x k := mul_lt_mul_of_pos_left ih' hpos_r
        _ < x (k + 1) := hstep
  have hlast_lt : s.length - 1 < s.length := by omega
  have hx_last := hx_pow (by omega : 2 ≤ s.length - 1) hlast_lt
  have hpow_ge_m : (m : ℝ) ≤ (1 + 1 / (d : ℝ)) ^ (s.length - 2) := by
    have h1r : (1 : ℝ) ≤ 1 + 1 / (d : ℝ) := le_add_of_nonneg_right (by positivity)
    have hexp : d * Nat.clog 2 m ≤ s.length - 2 := by omega
    calc (m : ℝ) ≤ ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) m
      _ = (2 : ℝ) ^ Nat.clog 2 m := by norm_num
      _ ≤ ((1 + 1 / (d : ℝ)) ^ d) ^ Nat.clog 2 m :=
          pow_le_pow_left₀ (by norm_num) (bernoulli_add_one_div_pow d hd) _
      _ = (1 + 1 / (d : ℝ)) ^ (d * Nat.clog 2 m) := (pow_mul _ _ _).symm
      _ ≤ (1 + 1 / (d : ℝ)) ^ (s.length - 2) := pow_le_pow_right₀ h1r hexp
  have hx_lt_m : x (s.length - 1) < (m : ℝ) := by
    have h0 : 0 < s.length := by omega
    have hs_last_mem : s[s.length - 1] ∈ A := hs_mem hlast_lt
    have hm_bound : s[s.length - 1] < m := hAm _ hs_last_mem
    have hx_eq : x (s.length - 1) = (s[s.length - 1] : ℝ) - (s[0] : ℝ) := by simp [x, hlast_lt]
    rw [hx_eq]
    have hcast : (s[s.length - 1] : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm_bound
    have h0_nn : (0 : ℝ) ≤ (s[0] : ℝ) := Nat.cast_nonneg _
    linarith
  rw [show s.length - 1 - 1 = s.length - 2 by omega] at hx_last
  linarith

private theorem two_mul_add_five_le_pow_four (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    2 * ℓ + 5 ≤ ℓ ^ 4 := by
  rcases eq_or_lt_of_le hℓ with rfl | h3
  · norm_num
  · have h3' : 3 ≤ ℓ := h3
    calc 2 * ℓ + 5 ≤ 2 * ℓ + 2 * ℓ := by omega
      _ = 4 * ℓ := by ring
      _ ≤ (ℓ * ℓ * ℓ) * ℓ := by
          refine Nat.mul_le_mul_right ℓ ?_
          nlinarith
      _ = ℓ ^ 4 := by ring

theorem lemma_21 {m ℓ b c : ℕ} (hℓ : 2 ≤ ℓ) (hm_log : Nat.clog 2 m ≤ ℓ)
    (hb : b ≤ ℓ) (hc : c ≤ ℓ) (hm_lb : ℓ ^ (b + c + 8) ≤ m) {A : Finset ℕ}
    (hAm : ∀ x ∈ A, x < m) (hA : (m : ℝ) / (ℓ : ℝ) ^ b ≤ (A.card : ℝ)) :
    ∃ (n h : ℕ) (cs : Fin n → ℕ × ℕ × ℕ),
      h ≤ b + c + 4 ∧
      (m : ℝ) / (ℓ : ℝ) ^ (b + c + 8) ≤ (n : ℝ) ∧
      CometsDisjoint cs ∧
      ∀ u : Fin n,
        IsComet (ℓ ^ c) (cs u).1 (cs u).2.1 (cs u).2.2 ∧
        (cs u).2.2 < m ∧
        (cs u).1 ∈ A ∧ (cs u).2.1 ∈ A ∧ (cs u).2.2 ∈ A ∧
        ℓ ^ h ≤ (cs u).2.2 - (cs u).2.1 ∧
        (cs u).2.2 - (cs u).2.1 ≤ ℓ ^ (h + 1) := by
  classical
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  let d : ℕ := ℓ ^ c
  have hd_pos : 1 ≤ d := Nat.one_le_pow _ _ (by omega)
  let L : ℕ := d * Nat.clog 2 m + 2
  have hL_pos : 0 < L := by omega
  have hL_le : L ≤ ℓ ^ (c + 2) := by
    have h1 : d * Nat.clog 2 m ≤ ℓ ^ c * ℓ := Nat.mul_le_mul_left d hm_log
    have h2 : ℓ ^ c * ℓ = ℓ ^ (c + 1) := (pow_succ ℓ c).symm
    have h3 : 2 ≤ ℓ ^ (c + 1) := le_trans hℓ (Nat.le_self_pow (by omega) ℓ)
    have h4 : L ≤ 2 * ℓ ^ (c + 1) := by omega
    have h5 : 2 * ℓ ^ (c + 1) ≤ ℓ * ℓ ^ (c + 1) := Nat.mul_le_mul_right _ hℓ
    have h6 : ℓ * ℓ ^ (c + 1) = ℓ ^ (c + 2) := by ring
    exact h4.trans (h5.trans_eq h6)
  let s : List ℕ := A.sort (· ≤ ·)
  have hs_len : s.length = A.card := A.length_sort (· ≤ ·)
  let q₀ : ℕ := A.card / L
  have hdiv_ge : (64 : ℝ) ≤ (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) := by
    have hm_r : (ℓ : ℝ) ^ (b + c + 8) ≤ (m : ℝ) := by exact_mod_cast hm_lb
    have hpow6 : (64 : ℝ) ≤ (ℓ : ℝ) ^ 6 := by
      have : (2 : ℝ) ^ 6 ≤ (ℓ : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num)
        (by exact_mod_cast hℓ) 6
      linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
    calc (64 : ℝ) ≤ (ℓ : ℝ) ^ 6 := hpow6
      _ = (ℓ : ℝ) ^ (b + c + 8) / (ℓ : ℝ) ^ (b + c + 2) := by
          rw [show b + c + 8 = (b + c + 2) + 6 by omega, pow_add, mul_div_cancel_left₀ _
            (pow_ne_zero _ hℓ_pos.ne')]
      _ ≤ (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) :=
          div_le_div_of_nonneg_right hm_r (by positivity)
  have hq₀_lb : (63 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) ≤ (q₀ : ℝ) := by
    have hA_div : (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) ≤ (A.card : ℝ) / (L : ℝ) := by
      have hLr : (L : ℝ) ≤ (ℓ : ℝ) ^ (c + 2) := by exact_mod_cast hL_le
      calc (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)
        _ = ((m : ℝ) / (ℓ : ℝ) ^ b) / (ℓ : ℝ) ^ (c + 2) := by
            rw [div_div, ← pow_add, add_assoc]
        _ ≤ (A.card : ℝ) / (ℓ : ℝ) ^ (c + 2) :=
            div_le_div_of_nonneg_right hA (by positivity)
        _ ≤ (A.card : ℝ) / (L : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hL_pos) hLr
    have hmod : A.card < L * q₀ + L := by
      have h1 := Nat.div_add_mod A.card L
      have h2 := Nat.mod_lt A.card hL_pos
      change L * q₀ + A.card % L = A.card at h1
      omega
    have hq_real : (A.card : ℝ) / (L : ℝ) - 1 < (q₀ : ℝ) := by
      have hcast : (A.card : ℝ) < (L : ℝ) * (q₀ : ℝ) + (L : ℝ) := by exact_mod_cast hmod
      have hLr_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hLr_pos]
      linarith
    linarith
  have hblock : ∀ t : Fin q₀, ∃ i j k idx_i idx_k,
      IsComet d i j k ∧
      i ∈ A ∧ j ∈ A ∧ k ∈ A ∧
      t.1 * L ≤ idx_i ∧ idx_i < idx_k ∧ idx_k < (t.1 + 1) * L ∧
      idx_k < s.length ∧
      (∀ (hi : idx_i < s.length), s[idx_i] = i) ∧
      (∀ (hk : idx_k < s.length), s[idx_k] = k) := by
    intro t
    have hbound : (t.1 + 1) * L ≤ s.length := by
      rw [hs_len]
      have ht1 : t.1 + 1 ≤ q₀ := t.2
      exact (Nat.mul_le_mul_right L ht1).trans (Nat.div_mul_le_self A.card L)
    have hf_lt : ∀ r : Fin L, t.1 * L + r.1 < s.length := fun r => by
      have hr : r.1 < L := r.2
      have hlt : t.1 * L + r.1 < (t.1 + 1) * L := by nlinarith
      exact lt_of_lt_of_le hlt hbound
    let fIdx : Fin L → ℕ := fun r => s[t.1 * L + r.1]'(hf_lt r)
    have hfIdx_inj : Function.Injective fIdx := by
      intro r₁ r₂ heq
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq' | hgt
      · have := sort_strict (hf_lt r₁) (hf_lt r₂) (by omega)
        exact absurd heq (ne_of_lt this)
      · exact Fin.ext heq'
      · have := sort_strict (hf_lt r₂) (hf_lt r₁) (by omega)
        exact absurd heq.symm (ne_of_lt this)
    let B : Finset ℕ := Finset.univ.image fIdx
    have hB_sub : B ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hB_card : d * Nat.clog 2 m + 2 ≤ B.card := by
      rw [Finset.card_image_of_injective _ hfIdx_inj, Finset.card_fin]
    obtain ⟨i, hiB, j, hjB, k, hkB, hcomet⟩ :=
      exists_comet_of_card hd_pos (fun x hx => hAm x (hB_sub hx)) hB_card
    rcases Finset.mem_image.mp hiB with ⟨ri, _, rfl⟩
    rcases Finset.mem_image.mp hkB with ⟨rk, _, rfl⟩
    have hri_lt_rk : ri.1 < rk.1 := by
      have hlt : fIdx ri < fIdx rk := hcomet.1.trans hcomet.2.1
      by_contra hge
      rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hgt
      · have : ri = rk := Fin.ext heq.symm
        subst this
        exact lt_irrefl _ hlt
      · have := sort_strict (hf_lt rk) (hf_lt ri) (by omega)
        exact lt_asymm hlt this
    have hrk_lt : t.1 * L + rk.1 < (t.1 + 1) * L := by
      have : rk.1 < L := rk.2
      nlinarith
    refine ⟨fIdx ri, j, fIdx rk, t.1 * L + ri.1, t.1 * L + rk.1,
      hcomet, hB_sub hiB, hB_sub hjB, hB_sub hkB,
      Nat.le_add_right _ _, by omega, hrk_lt, hf_lt rk,
      fun _ => rfl, fun _ => rfl⟩
  choose fi fj fk hidx_i hidx_k hcomet_t hfiA hfjA hfkA hle_i hik hlt_k hk_len hsi hsk using hblock
  have hi_len : ∀ t : Fin q₀, hidx_i t < s.length := fun t => (hik t).trans (hk_len t)
  have hmono_comets : ∀ {t₁ t₂ : Fin q₀}, t₁ < t₂ → fk t₁ < fi t₂ := by
    intro t₁ t₂ ht
    have hlt_idx : hidx_k t₁ < hidx_i t₂ := by
      have h1 : hidx_k t₁ < (t₁.1 + 1) * L := hlt_k t₁
      have h2 : (t₁.1 + 1) * L ≤ t₂.1 * L := Nat.mul_le_mul_right L ht
      have h3 : t₂.1 * L ≤ hidx_i t₂ := hle_i t₂
      omega
    rw [← hsk t₁ (hk_len t₁), ← hsi t₂ (hi_len t₂)]
    exact sort_strict (hk_len t₁) (hi_len t₂) hlt_idx
  have hdisj_all : ∀ a b : Fin q₀, a ≠ b →
      Disjoint (Finset.Icc (fi a) (fk a)) (Finset.Icc (fi b) (fk b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_Icc] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := hmono_comets hlt
      omega
    · have := hmono_comets hgt
      omega
  have hsum_k_sub_j : ∑ t : Fin q₀, 2 * (fk t - fj t) ≤ m := by
    have hsum_Icc : ∑ t : Fin q₀, (fk t - fi t) ≤ m := by
      have hlen_le : ∑ t : Fin q₀, (Finset.Icc (fi t) (fk t)).card ≤ (Finset.range m).card := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
          simp only [Finset.mem_Icc] at hxt
          simp only [Finset.mem_range]
          exact lt_of_le_of_lt hxt.2 (hAm _ (hfkA t))
        · intro a _ b _ hab
          exact hdisj_all a b hab
      rw [Finset.card_range] at hlen_le
      have hle1 : ∑ t : Fin q₀, (fk t - fi t) ≤
          ∑ t : Fin q₀, (Finset.Icc (fi t) (fk t)).card := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Nat.card_Icc]
        omega
      exact hle1.trans hlen_le
    refine (Finset.sum_le_sum fun t _ => ?_).trans hsum_Icc
    have hc := hcomet_t t
    have h1 : d * (fk t - fj t) ≤ fj t - fi t := hc.2.2
    have h2 : fk t - fj t ≤ fj t - fi t :=
      (Nat.le_mul_of_pos_left (fk t - fj t) hd_pos).trans h1
    have h3 : fk t - fi t = (fk t - fj t) + (fj t - fi t) := by
      have := hc.1; have := hc.2.1; omega
    omega
  let G : Finset (Fin q₀) := Finset.univ.filter fun t => fk t - fj t ≤ ℓ ^ (b + c + 4)
  have hG_card : (55 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) ≤ (G.card : ℝ) := by
    let B : Finset (Fin q₀) := Finset.univ \ G
    have hB_sum : (B.card : ℝ) * (2 * (ℓ : ℝ) ^ (b + c + 4)) ≤ (m : ℝ) := by
      have hB_nat : B.card * (2 * ℓ ^ (b + c + 4)) ≤ m := by
        calc B.card * (2 * ℓ ^ (b + c + 4))
          _ = ∑ _t ∈ B, (2 * ℓ ^ (b + c + 4)) := by simp
          _ ≤ ∑ t ∈ B, 2 * (fk t - fj t) := by
              refine Finset.sum_le_sum fun t ht => ?_
              simp only [B, G, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
                true_and, not_le] at ht
              omega
          _ ≤ ∑ t : Fin q₀, 2 * (fk t - fj t) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ B)
          _ ≤ m := hsum_k_sub_j
      exact_mod_cast hB_nat
    have hB_le : (B.card : ℝ) ≤ (1 / 8 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) := by
      have hpow2 : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have : (2 : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast hℓ) 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hdenom : (8 : ℝ) * (ℓ : ℝ) ^ (b + c + 2) ≤ 2 * (ℓ : ℝ) ^ (b + c + 4) := by
        have hpow_eq : (ℓ : ℝ) ^ (b + c + 4) = (ℓ : ℝ) ^ (b + c + 2) * (ℓ : ℝ) ^ 2 := by
          rw [show b + c + 4 = (b + c + 2) + 2 by omega, pow_add]
        rw [hpow_eq]
        nlinarith [pow_nonneg hℓ_pos.le (b + c + 2)]
      calc (B.card : ℝ) ≤ (m : ℝ) / (2 * (ℓ : ℝ) ^ (b + c + 4)) :=
            (le_div_iff₀ (by positivity)).mpr hB_sum
        _ ≤ (m : ℝ) / (8 * (ℓ : ℝ) ^ (b + c + 2)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hdenom
        _ = (1 / 8 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) := by ring
    have hsplit : G.card + B.card = q₀ := by
      have := Finset.card_sdiff_add_card_inter Finset.univ G
      simpa [B, Finset.inter_univ, add_comm] using this
    have hsplit_r : (G.card : ℝ) + (B.card : ℝ) = (q₀ : ℝ) := by exact_mod_cast hsplit
    linarith
  have hG_part : G = (Finset.range (b + c + 5)).biUnion
      (fun h => G.filter fun t => Nat.log ℓ (fk t - fj t) = h) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro ht
      have hle : fk t - fj t ≤ ℓ ^ (b + c + 4) := (Finset.mem_filter.mp ht).2
      have hlt : fk t - fj t < ℓ ^ (b + c + 5) := by
        have hpos_pow : 0 < ℓ ^ (b + c + 4) := pow_pos (by omega) _
        have hlt_mul : ℓ ^ (b + c + 4) < ℓ ^ (b + c + 4) * ℓ :=
          lt_mul_of_one_lt_right hpos_pow (by omega)
        rw [← pow_succ] at hlt_mul
        exact lt_of_le_of_lt hle hlt_mul
      have hlog_lt : Nat.log ℓ (fk t - fj t) < b + c + 5 :=
        (Nat.log_lt_iff_lt_pow (by omega) (by have := (hcomet_t t).2.1; omega)).mpr hlt
      exact ⟨Nat.log ℓ (fk t - fj t), hlog_lt, ht, rfl⟩
    · rintro ⟨_, _, ht, _⟩
      exact ht
  have hex_h : ∃ h ∈ Finset.range (b + c + 5),
      G.card ≤ (b + c + 5) * (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card := by
    by_contra hnone_h
    push Not at hnone_h
    have hsum_lt : ∑ h ∈ Finset.range (b + c + 5),
        (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card < G.card := by
      have h1 : (b + c + 5) * (∑ h ∈ Finset.range (b + c + 5),
          (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card) < (b + c + 5) * G.card := by
        calc (b + c + 5) * (∑ h ∈ Finset.range (b + c + 5),
              (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card)
          _ = ∑ h ∈ Finset.range (b + c + 5),
              (b + c + 5) * (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card := by
              rw [Finset.mul_sum]
          _ < ∑ _h ∈ Finset.range (b + c + 5), G.card := by
              refine Finset.sum_lt_sum_of_nonempty (by simp) fun h hh => hnone_h h hh
          _ = (b + c + 5) * G.card := by simp
      exact Nat.lt_of_mul_lt_mul_left h1
    have hcard_le : G.card ≤ ∑ h ∈ Finset.range (b + c + 5),
        (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card := by
      conv_lhs => rw [hG_part]
      exact Finset.card_biUnion_le
    omega
  obtain ⟨h, hh_range, hh_card⟩ := hex_h
  let Gh := G.filter fun t => Nat.log ℓ (fk t - fj t) = h
  have hh_le : h ≤ b + c + 4 := by
    have := Finset.mem_range.mp hh_range
    omega
  have hn_lb : (m : ℝ) / (ℓ : ℝ) ^ (b + c + 8) ≤ (Gh.card : ℝ) := by
    have hbc_le : ((b + c + 5 : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ 4 := by
      have h1 : b + c + 5 ≤ 2 * ℓ + 5 := by omega
      exact_mod_cast h1.trans (two_mul_add_five_le_pow_four ℓ hℓ)
    have hbc_le' : ((b : ℝ) + (c : ℝ) + 5) ≤ (ℓ : ℝ) ^ 4 := by
      exact_mod_cast hbc_le
    have h55 : (1 : ℝ) ≤ (55 / 64 : ℝ) * (ℓ : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have : (2 : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast hℓ) 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      linarith
    have hGh_r : (G.card : ℝ) ≤ ((b : ℝ) + (c : ℝ) + 5) * (Gh.card : ℝ) := by
      exact_mod_cast hh_card
    have hG_le : (55 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) ≤
        (ℓ : ℝ) ^ 4 * (Gh.card : ℝ) :=
      hG_card.trans (hGh_r.trans (mul_le_mul_of_nonneg_right hbc_le' (Nat.cast_nonneg _)))
    have hmul : (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) ≤ (ℓ : ℝ) ^ 6 * (Gh.card : ℝ) := by
      calc (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)
        _ ≤ (55 / 64 : ℝ) * (ℓ : ℝ) ^ 2 * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) :=
            le_mul_of_one_le_left (by positivity) h55
        _ = (ℓ : ℝ) ^ 2 * ((55 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2))) := by ring
        _ ≤ (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) ^ 4 * (Gh.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hG_le (by positivity)
        _ = (ℓ : ℝ) ^ 6 * (Gh.card : ℝ) := by ring
    rw [show b + c + 8 = (b + c + 2) + 6 by omega, pow_add, ← div_div]
    exact (div_le_iff₀' (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 6)).mpr hmul
  let e : Fin Gh.card ≃ Gh := (Gh.equivFin).symm
  let cs : Fin Gh.card → ℕ × ℕ × ℕ := fun u => (fi (e u).1, fj (e u).1, fk (e u).1)
  refine ⟨Gh.card, h, cs, hh_le, hn_lb, ?_, ?_⟩
  · change ∀ a b : Fin Gh.card, a ≠ b →
        Disjoint (Finset.Icc (cs a).1 (cs a).2.2) (Finset.Icc (cs b).1 (cs b).2.2)
    intro a b hab
    exact hdisj_all (e a).1 (e b).1 (fun heq => hab (e.injective (Subtype.ext heq)))
  · intro u
    have hu_mem : (e u).1 ∈ Gh := (e u).2
    have hu_log : Nat.log ℓ (fk (e u).1 - fj (e u).1) = h := (Finset.mem_filter.mp hu_mem).2
    have hc := hcomet_t (e u).1
    have hpos_kj : fk (e u).1 - fj (e u).1 ≠ 0 := by have := hc.2.1; omega
    refine ⟨hc, hAm _ (hfkA (e u).1), hfiA (e u).1, hfjA (e u).1, hfkA (e u).1, ?_, ?_⟩
    · rw [← hu_log]
      exact Nat.pow_log_le_self ℓ hpos_kj
    · rw [← hu_log]
      exact (Nat.lt_pow_succ_log_self (by omega : 1 < ℓ) _).le

/-! ### 4. Entropy Chain-Rule / Markov / Pinsker Lemma (Lemma 22) -/

private noncomputable def prefixProj {k : ℕ} (S : Fin k → Type*) (m : ℕ) (hm : m ≤ k)
    (z : ∀ i : Fin k, S i) : ∀ j : Fin m, S ⟨j.1, by omega⟩ :=
  fun j => z ⟨j.1, by omega⟩

private theorem entropy_prefixProj_zero {k : ℕ} (S : Fin k → Type*) [∀ i, Finite (S i)]
    (Z : PMF (∀ i : Fin k, S i)) :
    entropy (Z.map (prefixProj S 0 (Nat.zero_le k))) = 0 := by
  refine entropy_eq_zero_of_subsingleton_support _ fun x _ y _ => ?_
  funext j
  exact Fin.elim0 j

private theorem entropy_prefixProj_full {k : ℕ} (S : Fin k → Type*) [∀ i, Finite (S i)]
    (Z : PMF (∀ i : Fin k, S i)) :
    entropy (Z.map (prefixProj S k le_rfl)) = entropy Z := by
  refine entropy_map_of_injective Z fun x y hxy => ?_
  funext i
  exact congr_fun hxy i

private theorem conditionalEntropy_prefix_step {k : ℕ} (S : Fin k → Type*) [∀ i, Finite (S i)]
    (Z : PMF (∀ i : Fin k, S i)) (i : Fin k) :
    conditionalEntropy (Z.map fun z => ((fun j : Fin i => z ⟨j.1, by omega⟩), z i)) =
      entropy (Z.map (prefixProj S (i.1 + 1) i.2)) -
        entropy (Z.map (prefixProj S i.1 (Nat.le_of_lt i.2))) := by
  let split : (∀ j : Fin (i.1 + 1), S ⟨j.1, by omega⟩) →
      (∀ j : Fin i.1, S ⟨j.1, by omega⟩) × S i :=
    fun w => (fun j => w ⟨j.1, by omega⟩, w ⟨i.1, Nat.lt_succ_self i.1⟩)
  have hsplit_inj : Function.Injective split := by
    intro w₁ w₂ heq
    funext j
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj
    · exact congr_fun (congrArg Prod.fst heq) ⟨j.1, hj⟩
    · have hj_fin : j = ⟨i.1, Nat.lt_succ_self i.1⟩ := Fin.ext hj
      subst hj_fin
      exact congrArg Prod.snd heq
  have hcomp_joint : (Z.map (prefixProj S (i.1 + 1) i.2)).map split =
      Z.map fun z => ((fun j : Fin i => z ⟨j.1, by omega⟩), z i) := by
    rw [PMF.map_comp]
    rfl
  have hcomp_fst : (Z.map fun z => ((fun j : Fin i => z ⟨j.1, by omega⟩), z i)).map Prod.fst =
      Z.map (prefixProj S i.1 (Nat.le_of_lt i.2)) := by
    rw [PMF.map_comp]
    rfl
  rw [conditionalEntropy, hcomp_fst, ← hcomp_joint, entropy_map_of_injective _ hsplit_inj]

theorem lemma_22 {k : ℕ} {S : Fin k → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (Z : PMF (∀ i : Fin k, S i)) {a ε : ℝ} (_ha : 0 ≤ a) (hε : 0 < ε)
    (hH : (∑ i : Fin k, Real.logb 2 (Fintype.card (S i) : ℝ)) - a ≤ entropy Z) :
    let G := Finset.univ.filter fun i : Fin k =>
      Real.logb 2 (Fintype.card (S i) : ℝ) - ε ≤
        conditionalEntropy (Z.map fun z => ((fun j : Fin i => z ⟨j.1, by omega⟩), z i))
    (k : ℝ) - a / ε ≤ (G.card : ℝ) ∧
      ∀ i ∈ G, dist (Z.map fun z => z i) (uniformOfFintype (S i)) ≤ 4 * Real.sqrt ε := by
  classical
  intro G
  let J (i : Fin k) : PMF ((∀ j : Fin i, S ⟨j.1, by omega⟩) × S i) :=
    Z.map fun z => ((fun j : Fin i => z ⟨j.1, by omega⟩), z i)
  have hsum_cond : ∑ i : Fin k, conditionalEntropy (J i) = entropy Z := by
    have hstep : ∀ i : Fin k, conditionalEntropy (J i) =
        entropy (Z.map (prefixProj S (i.1 + 1) i.2)) -
          entropy (Z.map (prefixProj S i.1 (Nat.le_of_lt i.2))) :=
      conditionalEntropy_prefix_step S Z
    simp_rw [hstep]
    let f : ℕ → ℝ := fun m =>
      if hm : m ≤ k then entropy (Z.map (prefixProj S m hm)) else 0
    have hfin : (∑ i : Fin k, (entropy (Z.map (prefixProj S (i.1 + 1) i.2)) -
        entropy (Z.map (prefixProj S i.1 (Nat.le_of_lt i.2))))) =
        ∑ m ∈ Finset.range k, (f (m + 1) - f m) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : i.1 + 1 ≤ k := i.2
      have hi0 : i.1 ≤ k := Nat.le_of_lt i.2
      simp [f, hi1, hi0]
    rw [hfin, Finset.sum_range_sub f k]
    simp [f, entropy_prefixProj_full, entropy_prefixProj_zero]
  have hle_log : ∀ i : Fin k,
      conditionalEntropy (J i) ≤ Real.logb 2 (Fintype.card (S i) : ℝ) := by
    intro i
    have h1 := conditionalEntropy_le_entropy_map_snd (J i)
    have hmap : (J i).map Prod.snd = Z.map fun z => z i := by
      rw [PMF.map_comp]
      rfl
    rw [hmap] at h1
    exact h1.trans (entropy_le_log_card _)
  constructor
  · let B : Finset (Fin k) := Finset.univ \ G
    have hB_sum : (B.card : ℝ) * ε ≤ a := by
      calc (B.card : ℝ) * ε
        _ = ∑ _i ∈ B, ε := by simp
        _ ≤ ∑ i ∈ B, (Real.logb 2 (Fintype.card (S i) : ℝ) - conditionalEntropy (J i)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [B, G, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
              true_and, not_le] at hi
            linarith
        _ ≤ ∑ i : Fin k, (Real.logb 2 (Fintype.card (S i) : ℝ) - conditionalEntropy (J i)) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => sub_nonneg.mpr (hle_log i)
        _ = (∑ i : Fin k, Real.logb 2 (Fintype.card (S i) : ℝ)) - entropy Z := by
            rw [Finset.sum_sub_distrib, hsum_cond]
        _ ≤ a := by linarith
    have hB_le : (B.card : ℝ) ≤ a / ε := (le_div_iff₀ hε).mpr hB_sum
    have hsplit : G.card + B.card = k := by
      have := Finset.card_sdiff_add_card_inter Finset.univ G
      simpa [B, Finset.inter_univ, add_comm] using this
    have hsplit_r : (G.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hsplit
    linarith
  · intro i hi
    have hiG : Real.logb 2 (Fintype.card (S i) : ℝ) - ε ≤ conditionalEntropy (J i) :=
      (Finset.mem_filter.mp hi).2
    let p_i := Z.map fun z => z i
    have h1 := conditionalEntropy_le_entropy_map_snd (J i)
    have hmap : (J i).map Prod.snd = p_i := by
      rw [PMF.map_comp]
      rfl
    rw [hmap] at h1
    have hent_lb : Real.logb 2 (Fintype.card (S i) : ℝ) - ε ≤ entropy p_i := hiG.trans h1
    let : _root_.MeasurableSpace (S i) := ⊤
    have : MeasurableSingletonClass (S i) := ⟨fun _ => trivial⟩
    have hent_kl := entropy_eq_logb_card_sub_klDiv p_i
    have hkl_div : (InformationTheory.klDiv p_i.toMeasure
        (uniformOfFintype (S i)).toMeasure).toReal / Real.log 2 ≤ ε := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hkl_le : (InformationTheory.klDiv p_i.toMeasure
        (uniformOfFintype (S i)).toMeasure).toReal ≤ ε := by
      have hmul := (div_le_iff₀ hlog2_pos).mp hkl_div
      exact hmul.trans (mul_le_of_le_one_right hε.le hlog2_le)
    have hsupp : p_i.support ⊆ (uniformOfFintype (S i)).support := fun x _ => by
      simp [PMF.mem_support_iff]
    have hpinsker := dist_le_sqrt_toReal_klDiv_div_two hsupp
    have hsqrt_le : Real.sqrt ((InformationTheory.klDiv p_i.toMeasure
        (uniformOfFintype (S i)).toMeasure).toReal / 2) ≤ Real.sqrt ε := by
      refine Real.sqrt_le_sqrt ?_
      linarith
    have h4 : Real.sqrt ε ≤ 4 * Real.sqrt ε := by
      linarith [Real.sqrt_nonneg ε]
    exact hpinsker.trans (hsqrt_le.trans h4)

/-! ### 5. Transcript Partition Lemma (Lemma 24) -/

theorem lemma_24 {α : Type*} [Fintype α] (P : PMF α) (S : Finset α) (hS : S.Nonempty)
    {C : ℕ} (hC : 0 < C) (Q : Fin C → α → ℝ) (P_i : Fin C → PMF α)
    (hQ_nonneg : ∀ i x, 0 ≤ Q i x)
    (hQ_sum : ∀ x, (P x).toReal = ∑ i : Fin C, Q i x)
    (hQ_le : ∀ i x, Q i x ≤ (P_i i x).toReal)
    {δ : ℝ} (hδ_lt : δ < 1) (hdist : dist P (uniformOfFinset S hS) ≤ δ) :
    ∃ i : Fin C, dist (P_i i) (uniformOfFinset S hS) ≤ 1 - (1 - δ) / (10 * (C : ℝ)) := by
  classical
  let k : ℝ := S.card
  have hk_pos : 0 < k := Nat.cast_pos.mpr hS.card_pos
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hmin_eq : ∀ (R : PMF α), 1 - dist R (uniformOfFinset S hS) =
      ∑ x ∈ S, min (R x).toReal (1 / k) := by
    intro R
    rw [← sum_min_toReal R (uniformOfFinset S hS), ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [uniformOfFinset_apply, hx, k]
    · intro x _ hxS
      simp [uniformOfFinset_apply, hxS]
  have hP_lb : 1 - δ ≤ ∑ x ∈ S, min (P x).toReal (1 / k) := by
    rw [← hmin_eq P]
    linarith
  have hmin_split : ∀ x ∈ S,
      min (P x).toReal (1 / k) ≤ ∑ i : Fin C, min (Q i x) (1 / k) := by
    intro x _
    by_cases hbig : ∃ i₀ : Fin C, 1 / k ≤ Q i₀ x
    · obtain ⟨i₀, hi₀⟩ := hbig
      have hle_i₀ : 1 / k ≤ min (Q i₀ x) (1 / k) := le_min hi₀ le_rfl
      have hterm_nn : ∀ i : Fin C, 0 ≤ min (Q i x) (1 / k) := fun i =>
        le_min (hQ_nonneg i x) (by positivity)
      have hle_sum : min (Q i₀ x) (1 / k) ≤ ∑ i : Fin C, min (Q i x) (1 / k) :=
        Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀)
      exact (min_le_right _ _).trans (hle_i₀.trans hle_sum)
    · push Not at hbig
      have hmin_Q : ∀ i : Fin C, min (Q i x) (1 / k) = Q i x := fun i =>
        min_eq_left (hbig i).le
      simp_rw [hmin_Q, ← hQ_sum x]
      exact min_le_left _ _
  have hsum_le : 1 - δ ≤ ∑ i : Fin C, (1 - dist (P_i i) (uniformOfFinset S hS)) := by
    calc 1 - δ
      _ ≤ ∑ x ∈ S, min (P x).toReal (1 / k) := hP_lb
      _ ≤ ∑ x ∈ S, ∑ i : Fin C, min (Q i x) (1 / k) := Finset.sum_le_sum hmin_split
      _ = ∑ i : Fin C, ∑ x ∈ S, min (Q i x) (1 / k) := Finset.sum_comm
      _ ≤ ∑ i : Fin C, ∑ x ∈ S, min (P_i i x).toReal (1 / k) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
          exact min_le_min_right _ (hQ_le i x)
      _ = ∑ i : Fin C, (1 - dist (P_i i) (uniformOfFinset S hS)) := by
          refine Finset.sum_congr rfl fun i _ => (hmin_eq (P_i i)).symm
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ i : Fin C,
      1 - dist (P_i i) (uniformOfFinset S hS) < (1 - δ) / (C : ℝ) := by
    intro i
    have hdiv_le : (1 - δ) / (10 * (C : ℝ)) ≤ (1 - δ) / (C : ℝ) :=
      div_le_div_of_nonneg_left h1δ_pos.le hC_pos (by linarith)
    linarith [hnone i]
  have : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
  have hsum_lt : ∑ i : Fin C, (1 - dist (P_i i) (uniformOfFinset S hS)) < 1 - δ := by
    calc ∑ i : Fin C, (1 - dist (P_i i) (uniformOfFinset S hS))
      _ < ∑ _i : Fin C, (1 - δ) / (C : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt_all i
      _ = (C : ℝ) * ((1 - δ) / (C : ℝ)) := by simp
      _ = 1 - δ := mul_div_cancel₀ _ hC_pos.ne'
  linarith

/-- Counterexample showing that without a lower bound `ℓ ^ (b + c + C) ≤ m`, the literal
comet-finding inequality of Lemma 21 (`paper.md:390`) fails for every constant `C : ℕ`
(with `m = 100`, `ℓ = 7`, `b = 2`, `c = 1`, and `A = {0, 1, 99}`). -/
theorem lemma_21_counterexample_small_m :
    ∀ C : ℕ, ∃ (m ℓ b c : ℕ) (A : Finset ℕ),
      2 ≤ ℓ ∧ Nat.clog 2 m ≤ ℓ ∧ b ≤ ℓ ∧ c ≤ ℓ ∧
      (∀ x ∈ A, x < m) ∧ (m : ℝ) / (ℓ : ℝ) ^ b ≤ (A.card : ℝ) ∧
      ¬ ∃ (n : ℕ) (cs : Fin n → ℕ × ℕ × ℕ),
        (m : ℝ) / (ℓ : ℝ) ^ (b + c + C) ≤ (n : ℝ) ∧
        CometsDisjoint cs ∧
        ∀ u : Fin n,
          IsComet (ℓ ^ c) (cs u).1 (cs u).2.1 (cs u).2.2 ∧
          (cs u).1 ∈ A ∧ (cs u).2.1 ∈ A ∧ (cs u).2.2 ∈ A := by
  intro C
  refine ⟨100, 7, 2, 1, {0, 1, 99}, by norm_num, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · norm_num
  · rintro ⟨n, cs, hn_lb, _, hcs⟩
    have hpos_rhs : (0 : ℝ) < (100 : ℝ) / (7 : ℝ) ^ (2 + 1 + C) := by positivity
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hpos_rhs hn_lb
      exact Nat.cast_pos.mp this
    obtain ⟨hcomet, hp, hi, hj⟩ := hcs ⟨0, hn_pos⟩
    rcases hcomet with ⟨hlt1, hlt2, hineq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hi hj
    rw [pow_one] at hineq
    omega

end Papers.lipics_ccc_2023_26
