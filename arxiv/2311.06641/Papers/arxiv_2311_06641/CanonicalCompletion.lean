module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "Best Complete
   Approximations of Preference Relations", arXiv:2311.06641 (v1),
   https://arxiv.org/abs/2311.06641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06641.Duality
public import Papers.arxiv_2311_06641.CanonicalLayers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Completion Optimality (Theorem 5 and Weak Condition (*))

This module formalizes Theorem 5 and its weak Condition $(*)$ refinement from Nishimura and Ok,
"Best Complete Approximations of Preference Relations" (`arXiv:2311.06641v1`, Section 5.1 and
Appendix), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_06641.canonicalCompletion_mem_bcaSet_of_weakConditionStar`
- `Papers.arxiv_2311_06641.bcaSet_eq_singleton_canonicalCompletion_of_conditionStar` (Theorem 5)
- `Papers.arxiv_2311_06641.isBestCompleteApprox_iff_eq_canonicalCompletion_of_conditionStar`

## Source correspondence

- `main.tex` (Section 5.1, Theorem 5 and footnote, lines
  1691–1700; Appendix, lines 2782–2985).
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

private lemma layerIdx_ge_of_mem_layerRemaining {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) {i : ℕ} {x : X} (hx : x ∈ layerRemaining R i) : i ≤ layerIdx R x := by
  by_contra hlt
  exact Finset.disjoint_left.mp ((layerSet_disjoint_layerRemaining_succ R (layerIdx R x)).mono_right
    (layerRemaining_antitone (Nat.lt_of_not_le hlt))) (mem_layerSet_layerIdx hR x) hx

private lemma mem_layerSet_of_rel {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) {i : ℕ} {x y : X} (hx : x ∈ layerRemaining R i) (hy : y ∈ layerSet R i)
    (hxy : R x y) : x ∈ layerSet R i := by
  rw [mem_layerSet_iff] at hy ⊢
  refine ⟨hx, fun z hz hzx ↦ hy.2 z hz ⟨@IsTrans.trans X R hR.toIsTrans _ _ _ hzx.1 hxy,
    fun hyz ↦ hzx.2 (@IsTrans.trans X R hR.toIsTrans _ _ _ hxy hyz)⟩⟩

private lemma eq_canonicalCompletion_of_forall_layerSet_eq {X : Type*} [Fintype X]
    {R R' : X → X → Prop} (hR : IsPreorder X R) (hR' : Order.IsPreferenceRel R')
    (heq : ∀ i, layerSet R' i = layerSet R i) : R' = canonicalCompletion R := by
  funext x y; apply propext
  have hidx : ∀ z : X, layerIdx R' z = layerIdx R z :=
    fun z ↦ layerIdx_eq_of_mem (heq (layerIdx R z) ▸ mem_layerSet_layerIdx hR z)
  rw [rel_iff_layerIdx_le hR', canonicalCompletion_iff, hidx x, hidx y]

private noncomputable def agreedCount {X : Type*} [Fintype X] (R R' : X → X → Prop) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, layerSet R' i ≠ layerSet R i then
    (∑ i ∈ Finset.range (Nat.find h), (layerSet R i).card) + (layerSet R' (Nat.find h)).card
  else Fintype.card X

private lemma agreedCount_eq_of_exists {X : Type*} [Fintype X] {R R' : X → X → Prop}
    (t : ℕ) (ht : layerSet R' t ≠ layerSet R t) (hmin : ∀ i < t, layerSet R' i = layerSet R i) :
    agreedCount R R' = (∑ i ∈ Finset.range t, (layerSet R i).card) + (layerSet R' t).card := by
  classical
  dsimp only [agreedCount]; split_ifs with h
  · rw [(Nat.find_eq_iff h).mpr ⟨ht, fun i hi ↦ not_not.mpr (hmin i hi)⟩]
  · exact False.elim (h ⟨t, ht⟩)

private lemma agreedCount_eq_of_not_exists {X : Type*} [Fintype X] {R R' : X → X → Prop}
    (h : ¬ ∃ i : ℕ, layerSet R' i ≠ layerSet R i) : agreedCount R R' = Fintype.card X := by
  classical
  dsimp only [agreedCount]; exact dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

private lemma sum_map_range (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma layerWeightSum_map_range (m : ℕ) (g : ℕ → ℕ) :
    layerWeightSum ((List.range m).map g) =
      ∑ i ∈ Finset.range m, (g i : ℝ) * (2 : ℝ) ^ (-(∑ j ∈ Finset.range i, g j : ℤ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, layerWeightSum_append, ih,
      Finset.sum_range_succ, layerWeightSum_singleton, sum_map_range, mul_comm (g k : ℝ)]
    push_cast; rfl

private lemma two_zpow_neg_mul_layerWeightSum_cons_map_range_append
    (pref m c d_max : ℕ) (g : ℕ → ℕ) :
    (2 : ℝ) ^ (-(pref : ℤ)) * layerWeightSum (m :: (List.range d_max).map g ++ [c]) =
      (m : ℝ) * (2 : ℝ) ^ (-(pref : ℤ)) +
        (∑ d ∈ Finset.range d_max, (g d : ℝ) *
          (2 : ℝ) ^ (-((pref + m + ∑ j ∈ Finset.range d, g j : ℕ) : ℤ))) +
        (c : ℝ) * (2 : ℝ) ^ (-((pref + m + ∑ d ∈ Finset.range d_max, g d : ℕ) : ℤ)) := by
  have hadd (a b : ℕ) :
      (2 : ℝ) ^ (-(a : ℤ)) * (2 : ℝ) ^ (-(b : ℤ)) = (2 : ℝ) ^ (-((a + b : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  rw [List.cons_append, layerWeightSum_cons, layerWeightSum_append, layerWeightSum_map_range,
    layerWeightSum_singleton, sum_map_range, mul_add, mul_add, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ d ∈ Finset.range d_max, (2 : ℝ) ^ (-(pref : ℤ)) * ((2 : ℝ) ^ (-(m : ℤ)) *
      ((g d : ℝ) * (2 : ℝ) ^ (-(∑ j ∈ Finset.range d, g j : ℤ)))) =
      (g d : ℝ) * (2 : ℝ) ^ (-((pref + m + ∑ j ∈ Finset.range d, g j : ℕ) : ℤ)) := fun d _ ↦ by
    rw [← Nat.cast_sum, mul_left_comm ((2 : ℝ) ^ (-(m : ℤ))),
      mul_left_comm ((2 : ℝ) ^ (-(pref : ℤ))), hadd, hadd, add_assoc]
  have hlast : (2 : ℝ) ^ (-(pref : ℤ)) * ((2 : ℝ) ^ (-(m : ℤ)) *
      ((2 : ℝ) ^ (-((∑ j ∈ Finset.range d_max, g j : ℕ) : ℤ)) * (c : ℝ))) =
      (c : ℝ) * (2 : ℝ) ^ (-((pref + m + ∑ d ∈ Finset.range d_max, g d : ℕ) : ℤ)) := by
    rw [mul_comm _ (c : ℝ), mul_left_comm ((2 : ℝ) ^ (-(m : ℤ))),
      mul_left_comm ((2 : ℝ) ^ (-(pref : ℤ))), hadd, hadd, add_assoc]
  rw [Finset.sum_congr rfl hterm, hlast, mul_comm ((2 : ℝ) ^ (-(pref : ℤ))) (m : ℝ)]; ring

private lemma strictUpSet_of_isPreferenceRel {X : Type*} [Fintype X] [DecidableEq X]
    {R' : X → X → Prop} (hR' : Order.IsPreferenceRel R') (i : ℕ) {x : X}
    (hx : x ∈ layerSet R' i) : strictUpSet R' x = (Finset.range i).biUnion (layerSet R') := by
  ext y
  simp only [mem_strictUpSet_iff, strictPart_iff_layerIdx_lt hR', layerIdx_eq_of_mem hx,
    Finset.mem_biUnion, Finset.mem_range]
  exact ⟨fun hy ↦ ⟨layerIdx R' y, hy, mem_layerSet_layerIdx hR'.isPreorder y⟩,
    fun ⟨_, _, hy⟩ ↦ by rwa [layerIdx_eq_of_mem hy]⟩

private lemma psiRel_split_middle {X : Type*} [Fintype X] {R' : X → X → Prop}
    (hR' : Order.IsPreferenceRel R') {t s : ℕ} (hts : t < s) (hs_lt : s < numLayers R')
    (g : X → ℝ) :
    (∑ x : X, g x) = (∑ i ∈ Finset.range t, ∑ x ∈ layerSet R' i, g x) +
      (∑ x ∈ layerSet R' t, g x) +
      (∑ d ∈ Finset.range (s - (t + 1)), ∑ x ∈ layerSet R' (t + 1 + d), g x) +
      (∑ x ∈ layerSet R' s, g x) +
      (∑ d ∈ Finset.range (numLayers R' - (s + 1)), ∑ x ∈ layerSet R' (s + 1 + d), g x) := by
  classical
  let F : ℕ → ℝ := fun i ↦ ∑ x ∈ layerSet R' i, g x
  have hpart : (∑ x : X, g x) = ∑ i ∈ Finset.range (numLayers R'), F i := by
    rw [← biUnion_range_numLayers hR'.isPreorder]
    exact Finset.sum_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R' hab
  have h1 := Finset.sum_range_add F (s + 1) (numLayers R' - (s + 1))
  have h2 := Finset.sum_range_add F (t + 1) (s - (t + 1))
  rw [show s + 1 + (numLayers R' - (s + 1)) = numLayers R' by omega, Finset.sum_range_succ] at h1
  rw [show t + 1 + (s - (t + 1)) = s by omega, Finset.sum_range_succ] at h2
  dsimp only [F] at hpart h1 h2; linarith

private lemma mem_layerSet_rank_iff {X : Type*} [Fintype X] {R' : X → X → Prop}
    (rank : X → ℕ) {i : ℕ} (hrem : ∀ x, x ∈ layerRemaining (fun a b ↦ rank a ≤ rank b) i ↔
      x ∈ layerRemaining R' i) {z : X} (hz_rem : z ∈ layerRemaining R' i) (hz : rank z = i)
    (hge : ∀ y ∈ layerRemaining R' i, i ≤ rank y) (x : X) :
    x ∈ layerSet (fun a b ↦ rank a ≤ rank b) i ↔ x ∈ layerRemaining R' i ∧ rank x = i := by
  have hstrict : ∀ a b : X, Order.StrictPart (fun u v ↦ rank u ≤ rank v) a b ↔ rank a < rank b :=
    fun a b ↦ ⟨fun h ↦ lt_of_not_ge h.2, fun h ↦ ⟨h.le, not_le.mpr h⟩⟩
  simp only [mem_layerSet_iff, hrem, hstrict]
  exact ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, le_antisymm (not_lt.mp fun hlt ↦ hmax z hz_rem (hz ▸ hlt))
    (hge x hx)⟩, fun ⟨hx, hrx⟩ ↦ ⟨hx, fun y hy hlt ↦ not_lt_of_ge (hge y hy) (hrx ▸ hlt)⟩⟩

private lemma sum_const_zpow {X : Type*} (g : X → ℕ) (S : Finset X) (k : ℕ)
    (hk : ∀ x ∈ S, g x = k) :
    ∑ x ∈ S, (2 : ℝ) ^ (-((g x : ℕ) : ℤ)) = (S.card : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hk x hx], Finset.sum_const, nsmul_eq_mul]

private lemma improve_completion {X : Type*} [Fintype X] {R R' : X → X → Prop}
    (hR : IsPreorder X R) (hcomp : IsCompletion R R') (hne : R' ≠ canonicalCompletion R) :
    ∃ R'' : X → X → Prop, IsCompletion R R'' ∧ agreedCount R R' < Fintype.card X ∧
      agreedCount R R' < agreedCount R R'' ∧
      (SatisfiesWeakConditionStar R → completeIndex R' ≤ completeIndex R'') ∧
      (SatisfiesConditionStar R → completeIndex R' < completeIndex R'') := by
  classical
  have hR' : Order.IsPreferenceRel R' := hcomp.isPreferenceRel
  have hex_t : ∃ i : ℕ, layerSet R' i ≠ layerSet R i := by
    by_contra h; push Not at h; exact hne (eq_canonicalCompletion_of_forall_layerSet_eq hR hR' h)
  let t : ℕ := Nat.find hex_t
  have ht_ne : layerSet R' t ≠ layerSet R t := Nat.find_spec hex_t
  have ht_eq : ∀ i < t, layerSet R' i = layerSet R i :=
    fun i hi ↦ not_not.mp (Nat.find_min hex_t hi)
  have hrem_eq : layerRemaining R' t = layerRemaining R t := by
    rw [layerRemaining_eq_sdiff_biUnion, layerRemaining_eq_sdiff_biUnion]
    exact congrArg (Finset.univ \ ·)
      (Finset.biUnion_congr rfl fun i hi ↦ ht_eq i (Finset.mem_range.mp hi))
  have ht_sub : layerSet R' t ⊆ layerSet R t := fun x hx ↦ by
    rw [mem_layerSet_iff] at hx ⊢
    exact ⟨hrem_eq ▸ hx.1, fun y hy hs ↦ hx.2 y (hrem_eq.symm ▸ hy) (hcomp.strictPart_le y x hs)⟩
  have ht_ss : layerSet R' t ⊂ layerSet R t := Finset.ssubset_iff_subset_ne.mpr ⟨ht_sub, ht_ne⟩
  obtain ⟨x₀, hx₀_M, hx₀_N⟩ := Finset.exists_of_ssubset ht_ss
  have ht_lt_R : t < numLayers R := (layerSet_nonempty_iff hR).mp ⟨x₀, hx₀_M⟩
  have hNt_ne : (layerSet R' t).Nonempty := by
    rw [layerSet_nonempty_iff_layerRemaining_nonempty hR'.isPreorder, hrem_eq]
    exact (layerSet_nonempty_iff_layerRemaining_nonempty hR t).mp ⟨x₀, hx₀_M⟩
  have ht_lt_R' : t < numLayers R' := (layerSet_nonempty_iff hR'.isPreorder).mp hNt_ne
  have hgt_t : ∀ {x : X}, x ∈ layerSet R t → x ∉ layerSet R' t → t < layerIdx R' x :=
    fun {x} hxM hxN ↦ Nat.lt_of_le_of_ne (layerIdx_ge_of_mem_layerRemaining hR'.isPreorder
      (hrem_eq.symm ▸ layerSet_subset_layerRemaining R t hxM))
      fun heq ↦ hxN ((layerIdx_eq_iff hR'.isPreorder).mp heq.symm)
  have hex_s : ∃ i : ℕ, t < i ∧ (layerSet R t ∩ layerSet R' i).Nonempty := ⟨layerIdx R' x₀,
    hgt_t hx₀_M hx₀_N, ⟨x₀, Finset.mem_inter.mpr ⟨hx₀_M, mem_layerSet_layerIdx hR'.isPreorder x₀⟩⟩⟩
  let s : ℕ := Nat.find hex_s
  have hts : t < s := (Nat.find_spec hex_s).1
  have hs_min : ∀ i, t < i → (layerSet R t ∩ layerSet R' i).Nonempty → s ≤ i :=
    fun i hti hne ↦ Nat.find_min' hex_s ⟨hti, hne⟩
  have hs_disj : ∀ i, t < i → i < s → Disjoint (layerSet R t) (layerSet R' i) := fun i hti his ↦
    Finset.disjoint_left.mpr fun x hxM hxN ↦
      Nat.not_le_of_lt his (hs_min i hti ⟨x, Finset.mem_inter.mpr ⟨hxM, hxN⟩⟩)
  obtain ⟨b₀, hb₀⟩ := (Nat.find_spec hex_s).2
  have hs_lt_R' : s < numLayers R' :=
    (layerSet_nonempty_iff hR'.isPreorder).mp ⟨b₀, (Finset.mem_inter.mp hb₀).2⟩
  let A : Finset X := layerSet R' s \ layerSet R t
  let B : Finset X := layerSet R' s ∩ layerSet R t
  have hB_ne : B.Nonempty := ⟨b₀, Finset.mem_inter.mpr (Finset.mem_inter.mp hb₀).symm⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun _ hxA hxB ↦
    (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mp hxB).2
  have hAB_union : A ∪ B = layerSet R' s := Finset.sdiff_union_inter _ _
  have hB_sub_Mt : B ⊆ layerSet R t := Finset.inter_subset_right
  have hB_sub_Ns : B ⊆ layerSet R' s := Finset.inter_subset_left
  have hA_sub_Ns : A ⊆ layerSet R' s := Finset.sdiff_subset
  have hnotB_of_ne : ∀ {i : ℕ} {x : X}, i ≠ s → x ∈ layerSet R' i → x ∉ B :=
    fun {i x} hi hx hx' ↦
      Finset.disjoint_left.mp (pairwise_disjoint_layerSet R' hi) hx (hB_sub_Ns hx')
  let Y : Finset X := conditionStarTarget R t (layerSet R' t)
  let d_max : ℕ := s - (t + 1)
  let mid : List ℕ := (List.range d_max).map fun d ↦ (layerSet R' (t + 1 + d)).card
  have h_not_strict_sdiff : ∀ {y : X}, layerIdx R' y ≤ s →
      ∀ x ∈ layerSet R t, x ∉ layerSet R' t → ¬ Order.StrictPart R x y := fun {y} hy x hxM hxN hs ↦
    (hcomp.strictPart_le x y hs).2 ((rel_iff_layerIdx_le hR').mpr (hy.trans (hs_min (layerIdx R' x)
      (hgt_t hxM hxN) ⟨x, Finset.mem_inter.mpr ⟨hxM, mem_layerSet_layerIdx hR'.isPreorder x⟩⟩)))
  have h_sub_Y : ∀ {y : X}, y ∈ layerRemaining R t → y ∉ layerSet R t → layerIdx R' y ≤ s →
      y ∈ Y := fun {y} hy_rem hy_not_Mt hy_le ↦ by
    rw [mem_conditionStarTarget_iff]; refine ⟨?_, h_not_strict_sdiff hy_le⟩
    obtain ⟨m, hm_max, hmy⟩ := exists_mem_maximalElements_rel hR hy_rem
    have hm_layer : m ∈ layerSet R t := layerSet_def R t ▸ hm_max
    have hstrict : Order.StrictPart R m y :=
      ⟨hmy, fun hym ↦ hy_not_Mt (mem_layerSet_of_rel hR hy_rem hm_layer hym)⟩
    exact ⟨m, by_contra fun hm_not ↦ h_not_strict_sdiff hy_le m hm_layer hm_not hstrict, hstrict⟩
  have hmid_sub_Y : ∀ d < d_max, layerSet R' (t + 1 + d) ⊆ Y := fun d hd y hy ↦
    h_sub_Y (hrem_eq ▸ layerRemaining_antitone (by omega : t ≤ t + 1 + d)
      (layerSet_subset_layerRemaining R' _ hy))
      (Finset.disjoint_right.mp (hs_disj (t + 1 + d) (by omega) (by omega)) hy)
      ((layerIdx_eq_of_mem hy).le.trans (by omega))
  have hA_sub_Y : A ⊆ Y := fun y hyA ↦
    h_sub_Y (hrem_eq ▸ layerRemaining_antitone hts.le
      (layerSet_subset_layerRemaining R' s (hA_sub_Ns hyA)))
      (Finset.mem_sdiff.mp hyA).2 (layerIdx_eq_of_mem (hA_sub_Ns hyA)).le
  have ht_lt_of_mem_Y : ∀ {z : X}, z ∈ Y → t < layerIdx R' z := fun {z} hz ↦ by
    obtain ⟨⟨x, hxNt, hstrict⟩, _⟩ := mem_conditionStarTarget_iff.mp hz
    simpa [layerIdx_eq_of_mem hxNt] using
      (strictPart_iff_layerIdx_lt hR').mp (hcomp.strictPart_le x z hstrict)
  let R_Y : {y : X // y ∈ Y} → {y : X // y ∈ Y} → Prop := InvImage R Subtype.val
  let R'_Y : {y : X // y ∈ Y} → {y : X // y ∈ Y} → Prop := InvImage R' Subtype.val
  have hcomp_Y : IsCompletion R_Y R'_Y := isCompletion_iff.mpr
    ⟨⟨fun a b ↦ hR'.complete a.1 b.1, fun _ _ _ h1 h2 ↦ hR'.trans h1 h2⟩,
      fun a b hab ↦ hcomp.le a.1 b.1 hab, fun a b hab ↦ hcomp.strictPart_le a.1 b.1 hab⟩
  have hcard_up_Y : ∀ (k : ℕ), k ≤ d_max → ∀ (z : {y : X // y ∈ Y}), layerIdx R' z.1 = t + 1 + k →
      (strictUpSet R'_Y z).card = ∑ j ∈ Finset.range k, (layerSet R' (t + 1 + j)).card := by
    intro k hk z hz
    have hmap : (strictUpSet R'_Y z).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (Finset.range k).biUnion fun j ↦ layerSet R' (t + 1 + j) := by
      ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_strictUpSet_iff,
        Finset.mem_biUnion, Finset.mem_range]
      refine ⟨fun ⟨u, hu, huw⟩ ↦ ?_, fun ⟨j, hj, hw⟩ ↦ ?_⟩
      · have hlt : layerIdx R' u.1 < t + 1 + k := hz ▸ (strictPart_iff_layerIdx_lt hR').mp hu
        have hgt : t < layerIdx R' u.1 := ht_lt_of_mem_Y u.2
        refine ⟨layerIdx R' u.1 - (t + 1), by omega, ?_⟩
        rw [← huw, show t + 1 + (layerIdx R' u.1 - (t + 1)) = layerIdx R' u.1 by omega]
        exact mem_layerSet_layerIdx hR'.isPreorder u.1
      · refine ⟨⟨w, hmid_sub_Y j (lt_of_lt_of_le hj hk) hw⟩, ?_, rfl⟩
        rw [show Order.StrictPart R'_Y _ z ↔ Order.StrictPart R' w z.1 from Iff.rfl,
          strictPart_iff_layerIdx_lt hR', layerIdx_eq_of_mem hw, hz]; omega
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
      Finset.card_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R' (by omega)]
  have hmid_le_psi : layerWeightSum (mid ++ [A.card]) ≤ psiRel R'_Y := by
    let w : X → ℝ := fun y ↦
      if hy : y ∈ Y then (2 : ℝ) ^ (-((strictUpSet R'_Y ⟨y, hy⟩).card : ℤ)) else 0
    have hw_eq : ∀ k ≤ d_max, ∀ y (hy : y ∈ Y), layerIdx R' y = t + 1 + k → w y = (2 : ℝ) ^
        (-((∑ j ∈ Finset.range k, (layerSet R' (t + 1 + j)).card : ℕ) : ℤ)) :=
      fun k hk y hy hidx ↦ by simp only [w, hy, ↓reduceDIte, hcard_up_Y k hk ⟨y, hy⟩ hidx]
    have hpsi_eq : psiRel R'_Y = ∑ y ∈ Y, w y := by
      rw [psiRel_def, ← Finset.sum_coe_sort Y w]
      exact Finset.sum_congr rfl fun z _ ↦ by simp [w, z.2]
    have hmid_sum : layerWeightSum (mid ++ [A.card]) =
        (∑ d ∈ Finset.range d_max, ∑ y ∈ layerSet R' (t + 1 + d), w y) + ∑ y ∈ A, w y := by
      rw [layerWeightSum_append, layerWeightSum_map_range, layerWeightSum_singleton, sum_map_range]
      congr 1
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_lt : d < d_max := Finset.mem_range.mp hd
        rw [Finset.sum_congr rfl fun y hy ↦ hw_eq d hd_lt.le y (hmid_sub_Y d hd_lt hy)
          (layerIdx_eq_of_mem hy), Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
      · rw [Finset.sum_congr rfl fun y hy ↦ hw_eq d_max le_rfl y (hA_sub_Y hy)
          (by rw [layerIdx_eq_of_mem (hA_sub_Ns hy)]; omega), Finset.sum_const,
          nsmul_eq_mul, mul_comm]
    have hdisj_U_A : Disjoint ((Finset.range d_max).biUnion fun d ↦ layerSet R' (t + 1 + d)) A := by
      rw [Finset.disjoint_biUnion_left]
      exact fun d hd ↦ (layerSet_disjoint_of_lt
        (by rw [Finset.mem_range] at hd; omega : t + 1 + d < s)).mono_right hA_sub_Ns
    have hU_sub_Y : (Finset.range d_max).biUnion (fun d ↦ layerSet R' (t + 1 + d)) ∪ A ⊆ Y :=
      Finset.union_subset
        (Finset.biUnion_subset.mpr fun d hd ↦ hmid_sub_Y d (Finset.mem_range.mp hd)) hA_sub_Y
    rw [hmid_sum, ← Finset.sum_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R' (by omega),
      ← Finset.sum_union hdisj_U_A, hpsi_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hU_sub_Y fun y _ _ ↦ ?_
    dsimp only [w]; split_ifs; exact zpow_nonneg (by norm_num) _
  have hidx_le_pre : (2 : ℝ) ^ Y.card * layerWeightSum (mid ++ [A.card]) ≤
      (preorderIndex R_Y : ℝ) := by
    have hidx : (2 : ℝ) ^ Y.card * psiRel R'_Y ≤ (preorderIndex R_Y : ℝ) := by
      rw [← Fintype.card_coe Y, ← completeIndex_eq_two_pow_mul_psiRel hcomp_Y.isPreferenceRel]
      exact_mod_cast completeIndex_le_preorderIndex hcomp_Y
    exact (mul_le_mul_of_nonneg_left hmid_le_psi (pow_nonneg (by norm_num) _)).trans hidx
  have hpow_cast : ((2 ^ ((layerSet R' t).card + Y.card) : ℕ) : ℝ) =
      (2 : ℝ) ^ Y.card * (2 : ℝ) ^ (layerSet R' t).card := by push_cast; rw [pow_add, mul_comm]
  have hmid_weak : SatisfiesWeakConditionStar R →
      layerWeightSum (mid ++ [A.card]) ≤ (2 : ℝ) ^ (layerSet R' t).card := fun hweak ↦ by
    have hpre : (preorderIndex R_Y : ℝ) ≤ (2 : ℝ) ^ Y.card * (2 : ℝ) ^ (layerSet R' t).card := by
      rw [← hpow_cast]; exact_mod_cast (satisfiesWeakConditionStar_iff.mp hweak) t ht_lt_R
        (layerSet R' t) ht_ss hNt_ne
    exact le_of_mul_le_mul_left (hidx_le_pre.trans hpre) (pow_pos (by norm_num) _)
  have hmid_star : SatisfiesConditionStar R →
      layerWeightSum (mid ++ [A.card]) < (2 : ℝ) ^ (layerSet R' t).card := fun hstar ↦ by
    have hpre : (preorderIndex R_Y : ℝ) < (2 : ℝ) ^ Y.card * (2 : ℝ) ^ (layerSet R' t).card := by
      rw [← hpow_cast]; exact_mod_cast (satisfiesConditionStar_iff.mp hstar) t ht_lt_R
        (layerSet R' t) ht_ss hNt_ne
    exact lt_of_mul_lt_mul_left (hidx_le_pre.trans_lt hpre) (pow_nonneg (by norm_num) _)
  let newRank : X → ℕ := fun x ↦ if x ∈ B then t else layerIdx R' x
  let R'' : X → X → Prop := fun x y ↦ newRank x ≤ newRank y
  have hR''_pref : Order.IsPreferenceRel R'' := ⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩
  have hstrict_R'' : ∀ x y : X, Order.StrictPart R'' x y ↔ newRank x < newRank y := fun x y ↦
    by simp only [Order.strictPart_iff, R'', not_le]; exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩
  have hbi_iff : ∀ k (y : X), layerIdx R' y < k ↔ y ∈ (Finset.range k).biUnion (layerSet R') :=
    fun k y ↦ by
      rw [Finset.mem_biUnion]
      exact ⟨fun hy ↦ ⟨layerIdx R' y, Finset.mem_range.mpr hy,
          mem_layerSet_layerIdx hR'.isPreorder y⟩,
        fun ⟨_, hj, hyj⟩ ↦ by rw [layerIdx_eq_of_mem hyj]; exact Finset.mem_range.mp hj⟩
  have hx_le_t_of_rel_B : ∀ {x y : X}, x ∉ B → y ∈ B → R x y → layerIdx R' x ≤ t := by
    intro x y hxB hyB hxy
    have hxy_le : layerIdx R' x ≤ s := by
      rw [← layerIdx_eq_of_mem (hB_sub_Ns hyB)]
      exact (rel_iff_layerIdx_le hR').mp (hcomp.le x y hxy)
    by_contra hlt; have ht_x : t < layerIdx R' x := Nat.lt_of_not_le hlt
    have hx_rem : x ∈ layerRemaining R t := by
      rw [← hrem_eq, layerRemaining_eq_sdiff_biUnion, Finset.mem_sdiff, ← hbi_iff]
      exact ⟨Finset.mem_univ x, by omega⟩
    have hx_Mt : x ∈ layerSet R t := mem_layerSet_of_rel hR hx_rem (hB_sub_Mt hyB) hxy
    exact hxB (Finset.mem_inter.mpr ⟨(le_antisymm hxy_le (hs_min (layerIdx R' x) ht_x
      ⟨x, Finset.mem_inter.mpr ⟨hx_Mt, mem_layerSet_layerIdx hR'.isPreorder x⟩⟩)) ▸
      mem_layerSet_layerIdx hR'.isPreorder x, hx_Mt⟩)
  have hcomp'' : IsCompletion R R'' := by
    refine isCompletion_iff.mpr ⟨hR''_pref, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
      · simp [R'', newRank, hxB, hyB]
      · have hy_ge : s ≤ layerIdx R' y := by
          rw [← layerIdx_eq_of_mem (hB_sub_Ns hxB)]
          exact (rel_iff_layerIdx_le hR').mp (hcomp.le x y hxy)
        simp only [R'', newRank, hxB, hyB, ↓reduceIte]; omega
      · simp only [R'', newRank, hxB, hyB, ↓reduceIte]; exact hx_le_t_of_rel_B hxB hyB hxy
      · simpa [R'', newRank, hxB, hyB] using (rel_iff_layerIdx_le hR').mp (hcomp.le x y hxy)
    · rw [hstrict_R'']
      by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
      · exact False.elim ((mem_layerSet_iff.mp (hB_sub_Mt hyB)).2 x
          (layerSet_subset_layerRemaining R t (hB_sub_Mt hxB)) hxy)
      · have hy_ge : s ≤ layerIdx R' y := by
          rw [← layerIdx_eq_of_mem (hB_sub_Ns hxB)]
          exact ((strictPart_iff_layerIdx_lt hR').mp (hcomp.strictPart_le x y hxy)).le
        simp only [newRank, hxB, hyB, ↓reduceIte]; omega
      · simp only [newRank, hxB, hyB, ↓reduceIte]
        refine lt_of_le_of_ne (hx_le_t_of_rel_B hxB hyB hxy.1) fun heq ↦ ?_
        exact (mem_layerSet_iff.mp (hB_sub_Mt hyB)).2 x (layerSet_subset_layerRemaining R t
          (ht_sub ((layerIdx_eq_iff hR'.isPreorder).mp heq))) hxy
      · simpa [newRank, hxB, hyB] using
          (strictPart_iff_layerIdx_lt hR').mp (hcomp.strictPart_le x y hxy)
  let pref : ℕ := ∑ i ∈ Finset.range t, (layerSet R' i).card
  let n_t : ℕ := (layerSet R' t).card
  have hcard_range : ∀ k ≤ d_max, ((Finset.range (t + 1 + k)).biUnion (layerSet R')).card =
      pref + n_t + ∑ j ∈ Finset.range k, (layerSet R' (t + 1 + j)).card := fun k _ ↦ by
    rw [Finset.card_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R' hab,
      Finset.sum_range_add, Finset.sum_range_succ]
  have hup_eq_outside : ∀ {i : ℕ} {x : X}, (i < t ∨ s < i) → x ∈ layerSet R' i →
      strictUpSet R'' x = strictUpSet R' x := fun {i x} hi hx ↦ by
    ext y; simp only [mem_strictUpSet_iff, hstrict_R'', strictPart_iff_layerIdx_lt hR',
      newRank, hnotB_of_ne (by omega) hx, ↓reduceIte, layerIdx_eq_of_mem hx]
    split_ifs with hyB
    · simp only [layerIdx_eq_of_mem (hB_sub_Ns hyB)]; omega
    · rfl
  have hup_R''_t : ∀ {x : X}, newRank x = t →
      strictUpSet R'' x = (Finset.range t).biUnion (layerSet R') := fun {x} hx ↦ by
    ext y; simp only [mem_strictUpSet_iff, hstrict_R'', hx, ← hbi_iff, newRank]
    split_ifs with hyB
    · simp only [layerIdx_eq_of_mem (hB_sub_Ns hyB)]; omega
    · rfl
  have hup_R''_mid : ∀ {k : ℕ} {x : X}, k ≤ d_max → x ∉ B → layerIdx R' x = t + 1 + k →
      strictUpSet R'' x = (Finset.range (t + 1 + k)).biUnion (layerSet R') ∪ B := fun hk hxB hx ↦ by
    ext y; simp only [mem_strictUpSet_iff, hstrict_R'', Finset.mem_union, ← hbi_iff,
      newRank, hxB, ↓reduceIte, hx]
    split_ifs with hyB
    · simp only [hyB, or_true, iff_true]; omega
    · simp only [hyB, or_false]
  have hdisj_bi_B : ∀ k ≤ d_max, Disjoint ((Finset.range (t + 1 + k)).biUnion (layerSet R')) B := by
    intro k hk; rw [Finset.disjoint_biUnion_left]
    exact fun j hj ↦ (layerSet_disjoint_of_lt
      (by rw [Finset.mem_range] at hj; omega : j < s)).mono_right hB_sub_Ns
  have hpsi_diff : psiRel R'' - psiRel R' = (2 : ℝ) ^ (-(pref : ℤ)) *
      (layerWeightSum ((n_t + B.card) :: mid ++ [A.card]) -
        layerWeightSum (n_t :: mid ++ [A.card + B.card])) := by
    let f' : X → ℝ := fun x ↦ (2 : ℝ) ^ (-((strictUpSet R' x).card : ℤ))
    let f'' : X → ℝ := fun x ↦ (2 : ℝ) ^ (-((strictUpSet R'' x).card : ℤ))
    have hf_lt : (∑ i ∈ Finset.range t, ∑ x ∈ layerSet R' i, f'' x) =
        ∑ i ∈ Finset.range t, ∑ x ∈ layerSet R' i, f' x := Finset.sum_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun x hx ↦
        by simp only [f'', f', hup_eq_outside (Or.inl (Finset.mem_range.mp hi)) hx]
    have hf_gt : (∑ d ∈ Finset.range (numLayers R' - (s + 1)),
          ∑ x ∈ layerSet R' (s + 1 + d), f'' x) =
        ∑ d ∈ Finset.range (numLayers R' - (s + 1)), ∑ x ∈ layerSet R' (s + 1 + d), f' x :=
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x hx ↦
        by simp only [f'', f', hup_eq_outside (Or.inr (by omega : s < s + 1 + d)) hx]
    have hpref_card : ((Finset.range t).biUnion (layerSet R')).card = pref :=
      Finset.card_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R' hab
    have hsum_R' : (∑ x ∈ layerSet R' t, f' x) +
          (∑ d ∈ Finset.range d_max, ∑ x ∈ layerSet R' (t + 1 + d), f' x) +
          (∑ x ∈ layerSet R' s, f' x) =
        (2 : ℝ) ^ (-(pref : ℤ)) * layerWeightSum (n_t :: mid ++ [A.card + B.card]) := by
      rw [two_zpow_neg_mul_layerWeightSum_cons_map_range_append,
        sum_const_zpow _ (layerSet R' t) pref (fun x hx ↦
          by rw [strictUpSet_of_isPreferenceRel hR' t hx, hpref_card]),
        Finset.sum_congr rfl (fun d hd ↦ sum_const_zpow _ (layerSet R' (t + 1 + d)) _ fun x hx ↦
          by rw [strictUpSet_of_isPreferenceRel hR' (t + 1 + d) hx,
            hcard_range d (Finset.mem_range.mp hd).le]),
        show A.card + B.card = (layerSet R' s).card by
          rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj],
        sum_const_zpow _ (layerSet R' s) _ fun x hx ↦ by
          rw [strictUpSet_of_isPreferenceRel hR' s hx, show s = t + 1 + d_max by omega,
            hcard_range d_max le_rfl]]
    have hsum_R'' : (∑ x ∈ layerSet R' t, f'' x) +
          (∑ d ∈ Finset.range d_max, ∑ x ∈ layerSet R' (t + 1 + d), f'' x) +
          (∑ x ∈ layerSet R' s, f'' x) =
        (2 : ℝ) ^ (-(pref : ℤ)) * layerWeightSum ((n_t + B.card) :: mid ++ [A.card]) := by
      rw [two_zpow_neg_mul_layerWeightSum_cons_map_range_append, ← hAB_union,
        Finset.sum_union hAB_disj, sum_const_zpow _ (layerSet R' t) pref fun x hx ↦ by
          rw [hup_R''_t (by simp [newRank, hnotB_of_ne hts.ne hx, layerIdx_eq_of_mem hx]),
            hpref_card],
        sum_const_zpow _ B pref fun x hx ↦ by rw [hup_R''_t (by simp [newRank, hx]), hpref_card],
        Finset.sum_congr rfl fun d hd ↦ sum_const_zpow _ (layerSet R' (t + 1 + d))
          (pref + (n_t + B.card) + ∑ j ∈ Finset.range d, (layerSet R' (t + 1 + j)).card)
          fun x hx ↦ by
            have hd_lt : d < d_max := Finset.mem_range.mp hd
            rw [hup_R''_mid hd_lt.le (hnotB_of_ne (by omega) hx) (layerIdx_eq_of_mem hx),
              Finset.card_union_of_disjoint (hdisj_bi_B d hd_lt.le), hcard_range d hd_lt.le]; omega,
        sum_const_zpow _ A
          (pref + (n_t + B.card) + ∑ d ∈ Finset.range d_max, (layerSet R' (t + 1 + d)).card)
          fun x hx ↦ by
            rw [hup_R''_mid le_rfl (Finset.disjoint_left.mp hAB_disj hx)
              (by rw [layerIdx_eq_of_mem (hA_sub_Ns hx)]; omega),
              Finset.card_union_of_disjoint (hdisj_bi_B d_max le_rfl), hcard_range d_max le_rfl]
            omega]
      push_cast; ring
    rw [psiRel_def, psiRel_def, psiRel_split_middle hR' hts hs_lt_R' f'',
      psiRel_split_middle hR' hts hs_lt_R' f', hf_lt, hf_gt]; linarith [hsum_R', hsum_R'']
  have h1_nt : 1 ≤ n_t := Finset.card_pos.mpr hNt_ne
  have h1_B : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
  have hpos_pref : (0 : ℝ) < (2 : ℝ) ^ (-(pref : ℤ)) := zpow_pos (by norm_num) _
  have hidx_weak : SatisfiesWeakConditionStar R → completeIndex R' ≤ completeIndex R'' := by
    intro hweak
    have hswap := layerWeightSum_swap_ge (a := A.card) (b := B.card) (mid := mid) h1_nt
      (hmid_weak hweak)
    have hpsi : psiRel R' ≤ psiRel R'' := by
      linarith [hpsi_diff, mul_nonneg hpos_pref.le (sub_nonneg.mpr hswap)]
    rw [← @Nat.cast_le ℝ, completeIndex_eq_two_pow_mul_psiRel hR',
      completeIndex_eq_two_pow_mul_psiRel hR''_pref]
    exact mul_le_mul_of_nonneg_left hpsi (pow_nonneg (by norm_num) _)
  have hidx_star : SatisfiesConditionStar R → completeIndex R' < completeIndex R'' := by
    intro hstar
    have hswap := layerWeightSum_swap_gt (a := A.card) (b := B.card) (mid := mid) h1_nt h1_B
      (hmid_star hstar)
    have hpsi : psiRel R' < psiRel R'' := by
      linarith [hpsi_diff, mul_pos hpos_pref (sub_pos.mpr hswap)]
    rw [← @Nat.cast_lt ℝ, completeIndex_eq_two_pow_mul_psiRel hR',
      completeIndex_eq_two_pow_mul_psiRel hR''_pref]
    exact mul_lt_mul_of_pos_left hpsi (pow_pos (by norm_num) _)
  have hlayer_char : ∀ j ≤ t, layerRemaining R'' j = layerRemaining R' j →
      ∀ x, x ∈ layerSet R'' j ↔ x ∈ layerRemaining R' j ∧ newRank x = j := by
    intro j hj hrem_j x
    obtain ⟨z, hz⟩ := (layerSet_nonempty_iff hR'.isPreorder).mpr (lt_of_le_of_lt hj ht_lt_R')
    have hge_all : ∀ y ∈ layerRemaining R' j, j ≤ newRank y := fun y hy ↦ by
      by_cases hyB : y ∈ B
      · simp only [newRank, hyB, ↓reduceIte]; exact hj
      · simp only [newRank, hyB, ↓reduceIte]
        exact layerIdx_ge_of_mem_layerRemaining hR'.isPreorder hy
    exact mem_layerSet_rank_iff newRank (fun w ↦ by rw [hrem_j])
      (layerSet_subset_layerRemaining R' j hz)
      (by simp [newRank, hnotB_of_ne (by omega) hz, layerIdx_eq_of_mem hz]) hge_all x
  have hlayers_R'' : ∀ i ≤ t,
      layerRemaining R'' i = layerRemaining R' i ∧ (i < t → layerSet R'' i = layerSet R' i) := by
    have step : ∀ j < t, layerRemaining R'' j = layerRemaining R' j →
        layerSet R'' j = layerSet R' j := fun j hj hrem_j ↦ by
      ext x; rw [hlayer_char j hj.le hrem_j x]
      refine ⟨fun ⟨_, hnx⟩ ↦ ?_, fun hx ↦ ⟨layerSet_subset_layerRemaining R' j hx, ?_⟩⟩
      · have hxB : x ∉ B := fun hx' ↦ by simp [newRank, hx'] at hnx; omega
        simp only [newRank, hxB, ↓reduceIte] at hnx
        exact (layerIdx_eq_iff hR'.isPreorder).mp hnx
      · simp [newRank, hnotB_of_ne (by omega) hx, layerIdx_eq_of_mem hx]
    intro i; induction i with
    | zero =>
      intro _; have h0 := (layerRemaining_zero R'').trans (layerRemaining_zero R').symm
      exact ⟨h0, fun ht0 ↦ step 0 ht0 h0⟩
    | succ k ih =>
      intro hk; have ihk := ih (Nat.le_of_succ_le hk)
      have hrem : layerRemaining R'' (k + 1) = layerRemaining R' (k + 1) := by
        rw [layerRemaining_succ, layerRemaining_succ, ← layerSet_def, ← layerSet_def,
          ihk.1, ihk.2 (Nat.lt_of_succ_le hk)]
      exact ⟨hrem, fun hk_lt ↦ step (k + 1) hk_lt hrem⟩
  have hlayer_t'' : layerSet R'' t = layerSet R' t ∪ B := by
    ext x; rw [hlayer_char t le_rfl (hlayers_R'' t le_rfl).1 x, Finset.mem_union]
    refine ⟨fun ⟨_, hnx⟩ ↦ ?_, ?_⟩
    · by_cases hxB : x ∈ B; · exact Or.inr hxB
      simp only [newRank, hxB, ↓reduceIte] at hnx
      exact Or.inl ((layerIdx_eq_iff hR'.isPreorder).mp hnx)
    · rintro (hxNt | hxB)
      · exact ⟨layerSet_subset_layerRemaining R' t hxNt,
          by simp [newRank, hnotB_of_ne hts.ne hxNt, layerIdx_eq_of_mem hxNt]⟩
      · exact ⟨hrem_eq.symm ▸ layerSet_subset_layerRemaining R t (hB_sub_Mt hxB),
          by simp [newRank, hxB]⟩
  have hagreed_R' : agreedCount R R' =
      (∑ i ∈ Finset.range t, (layerSet R i).card) + (layerSet R' t).card :=
    agreedCount_eq_of_exists t ht_ne ht_eq
  have hagreed_lt_card : agreedCount R R' < Fintype.card X := by
    rw [hagreed_R']
    have hlt_t : (layerSet R' t).card < (layerSet R t).card := Finset.card_lt_card ht_ss
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦ (layerSet R i).card)
      (Finset.range_mono ht_lt_R)
    rw [Finset.sum_range_succ, sum_card_layerSet hR] at hsum_le; omega
  have hagreed_lt : agreedCount R R' < agreedCount R R'' := by
    by_cases hex'' : ∃ i : ℕ, layerSet R'' i ≠ layerSet R i
    · let t'' := Nat.find hex''
      rw [agreedCount_eq_of_exists t'' (Nat.find_spec hex'')
        (fun i hi ↦ not_not.mp (Nat.find_min hex'' hi))]
      have ht_le_t'' : t ≤ t'' := by
        by_contra hlt; have hlt' : t'' < t := Nat.lt_of_not_le hlt
        exact Nat.find_spec hex'' ((hlayers_R'' t'' hlt'.le).2 hlt' |>.trans (ht_eq t'' hlt'))
      rcases eq_or_lt_of_le ht_le_t'' with heq | hlt
      · rw [← heq, hagreed_R', hlayer_t'',
          Finset.card_union_of_disjoint ((layerSet_disjoint_of_lt hts).mono_right hB_sub_Ns)]; omega
      · have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦ (layerSet R i).card)
          (Finset.range_mono hlt)
        rw [Finset.sum_range_succ] at hsum_le
        have := Finset.card_lt_card ht_ss; rw [hagreed_R']; omega
    · rw [agreedCount_eq_of_not_exists hex'']; exact hagreed_lt_card
  exact ⟨R'', hcomp'', hagreed_lt_card, hagreed_lt, hidx_weak, hidx_star⟩

private lemma completeIndex_le_canonical_aux {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) (hweak : SatisfiesWeakConditionStar R) :
    ∀ k : ℕ, ∀ R' : X → X → Prop, Fintype.card X - agreedCount R R' ≤ k →
      IsCompletion R R' → completeIndex R' ≤ completeIndex (canonicalCompletion R)
  | 0, R', _, hcomp => by
    by_cases hne : R' = canonicalCompletion R; · rw [hne]
    obtain ⟨_, _, hlt, _, _⟩ := improve_completion hR hcomp hne; omega
  | k + 1, R', hk, hcomp => by
    by_cases hne : R' = canonicalCompletion R; · rw [hne]
    obtain ⟨R'', hcomp'', hlt, hagreed, hweak_le, _⟩ := improve_completion hR hcomp hne
    exact (hweak_le hweak).trans
      (completeIndex_le_canonical_aux hR hweak k R'' (by omega) hcomp'')

/-- Under weak Condition $(*)$, the canonical completion belongs to $\mathrm{bca}(R)$. -/
theorem canonicalCompletion_mem_bcaSet_of_weakConditionStar
    {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) (hweak : SatisfiesWeakConditionStar R) :
    canonicalCompletion R ∈ bcaSet R := by
  rw [mem_bcaSet_iff, isBestCompleteApprox_iff_forall_isCompletion_completeIndex_le hR]
  exact ⟨canonicalCompletion_isCompletion hR, fun R' hcomp ↦
    completeIndex_le_canonical_aux hR hweak (Fintype.card X) R' (Nat.sub_le _ _) hcomp⟩

/-- Equivalence characterization of best complete approximations under Condition $(*)$:
$R' \in \mathrm{bca}(R)$ if and only if $R'$ equals the canonical completion of $R$. -/
theorem isBestCompleteApprox_iff_eq_canonicalCompletion_of_conditionStar
    {X : Type*} [Fintype X] {R R' : X → X → Prop}
    (hR : IsPreorder X R) (hstar : SatisfiesConditionStar R) :
    IsBestCompleteApprox R R' ↔ R' = canonicalCompletion R := by
  refine ⟨fun hbca ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸
    mem_bcaSet_iff.mp (canonicalCompletion_mem_bcaSet_of_weakConditionStar hR hstar.weak)⟩
  obtain ⟨hcomp, heq⟩ := (isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq hR).mp hbca
  obtain ⟨R'', hcomp'', _, _, _, hlt⟩ := improve_completion hR hcomp hne
  exact absurd (hlt hstar) (not_lt_of_ge (heq ▸ completeIndex_le_preorderIndex hcomp''))

/-- **Theorem 5**: If a finite preorder $R$ satisfies Condition $(*)$, then its unique best
complete approximation is its canonical completion. -/
theorem bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
    {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) (hstar : SatisfiesConditionStar R) :
    bcaSet R = {canonicalCompletion R} := by
  ext R'; rw [mem_bcaSet_iff, Set.mem_singleton_iff]
  exact isBestCompleteApprox_iff_eq_canonicalCompletion_of_conditionStar hR hstar

end Papers.arxiv_2311_06641
