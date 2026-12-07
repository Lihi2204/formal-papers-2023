module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v2),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.Constructions
public import Papers.arxiv_2307_12593.FourLetterSize

import Mathlib.Tactic.IntervalCases

/-!
# Blackburn-to-Wang Reduction and Structural Conjectures

This module formalizes Proposition 13 (`\label{proposition:blackburntowang}`, `lines 1097–1105`),
Conjecture 1 (`\label{conjecture1}`, `lines 1140–1142`), and Remark 3 (`lines 1144–1146`) of
Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v2`).

## Main declarations

- `Papers.arxiv_2307_12593.blackburn_to_wang_of_right_empty_of_isMaximal`,
  `Papers.arxiv_2307_12593.blackburn_to_wang_of_right_empty`: Proposition 13 showing that if a
  maximal (or maximum) Blackburn code `C = fimmelCode n L R = blackburnCode n k J S` (`1 ≤ k ≤
  n - 2`) has `R_{k+1} = ∅`, then `S = I^k = L_1^k` and `C` arises from Wang and Wang's
  modification (`Construction 3`).
- `Papers.arxiv_2307_12593.StanovnikMoskonMrazConjecture1`: Conjecture 1.
- `Papers.arxiv_2307_12593.blackburnConjecture_of_conjecture1`,
  `Papers.arxiv_2307_12593.blackburnNonOverlappingConjecture_of_conjecture1`: Remark 3 deducing
  `List.BlackburnNonOverlappingConjectureAt q n` (`k = n - 1`, `S = I^{n-1}`) for `3 ≤ n ≤ q` and
  `List.BlackburnNonOverlappingConjecture` from Conjecture 1.

## Source correspondence

- `main.tex`:
  - Proposition 13 (`lines 1097–1105`) —
    `blackburn_to_wang_of_right_empty_of_isMaximal`, `blackburn_to_wang_of_right_empty`.
  - Conjecture 1 (`lines 1140–1142`) & Remark 3 (`lines 1144–1146`) —
    `StanovnikMoskonMrazConjecture1`, `blackburnConjecture_of_conjecture1`,
    `blackburnNonOverlappingConjecture_of_conjecture1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode isMaximumNonOverlappingCode_def
  isMaximumNonOverlappingCode_iff_card_eq isMaximumNonOverlappingCode_iff_card_eq_of_fintype
  maxNonOverlappingSize BlackburnNonOverlappingConjectureAt BlackburnNonOverlappingConjecture
  wordConcat wordConcat_def mem_wordConcat_iff wordConcat_empty_left wordConcat_empty_right
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq
  blackburnCode mem_blackburnCode_iff isNonOverlappingCode_blackburnCode card_blackburnCode_top)

section BlackburnWangAndConjecture1

private lemma wordConcat_assoc {α : Type*} [DecidableEq α] (A B C : Finset (List α)) :
    wordConcat (wordConcat A B) C = wordConcat A (wordConcat B C) := by
  ext w
  simp only [mem_wordConcat_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b ++ c, ⟨b, hb, c, hc, rfl⟩, (List.append_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, c, hc, List.append_assoc a b c⟩

private lemma wordConcat_wordSetPow_self {α : Type*} [DecidableEq α]
    (A : Finset (List α)) (m : ℕ) :
    wordConcat (wordSetPow A m) A = wordSetPow A (m + 1) := by
  induction m with
  | zero =>
    ext w
    simp [wordSetPow_zero, wordSetPow_succ]
  | succ m ih =>
    rw [wordSetPow_succ, wordConcat_assoc, ih, ← wordSetPow_succ]

private lemma mem_wordSetPow_singleton_image_iff {α : Type*} [DecidableEq α] (I : Finset α) :
    ∀ (m : ℕ) (u : List α), u ∈ wordSetPow (I.image fun a ↦ [a]) m ↔
      u.length = m ∧ ∀ a ∈ u, a ∈ I
  | 0, u => by
    simp only [wordSetPow_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨hl, _⟩ ↦ List.length_eq_zero_iff.mp hl⟩
  | m + 1, u => by
    simp only [wordSetPow_succ, mem_wordConcat_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
      rcases (mem_wordSetPow_singleton_image_iff I m v).mp hv with ⟨hvlen, hvI⟩
      refine ⟨by simp [hvlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxv
      · exact ha
      · exact hvI x hxv
    · rintro ⟨hlen, huI⟩
      cases u with
      | nil => simp at hlen
      | cons a v =>
        simp only [List.length_cons] at hlen
        exact ⟨[a], ⟨a, huI a List.mem_cons_self, rfl⟩, v,
          (mem_wordSetPow_singleton_image_iff I m v).mpr
            ⟨by omega, fun x hx ↦ huI x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private lemma mem_wordSetPow_replicate_zero_iff :
    ∀ (m : ℕ) (w : List (Fin 2)), w ∈ wordSetPow ({[0]} : Finset (List (Fin 2))) m ↔
      w.length = m ∧ ∀ b ∈ w, b = 0
  | 0, w => by
    simp only [wordSetPow_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨hl, _⟩ ↦ List.length_eq_zero_iff.mp hl⟩
  | m + 1, w => by
    simp only [wordSetPow_succ, mem_wordConcat_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl, v, hv, rfl⟩
      rcases (mem_wordSetPow_replicate_zero_iff m v).mp hv with ⟨hvlen, hv0⟩
      refine ⟨by simp [hvlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxv
      · rfl
      · exact hv0 x hxv
    · rintro ⟨hlen, hw0⟩
      cases w with
      | nil => simp at hlen
      | cons b v =>
        simp only [List.length_cons] at hlen
        have hb : b = 0 := hw0 b List.mem_cons_self
        subst hb
        exact ⟨[0], rfl, v,
          (mem_wordSetPow_replicate_zero_iff m v).mpr
            ⟨by omega, fun x hx ↦ hw0 x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private lemma mem_wordSetPow_singleton_iff {α : Type*} [DecidableEq α]
    (A : Finset (List α)) (hA : ∀ x ∈ A, x.length = 1) :
    ∀ (m : ℕ) (w : List α), w ∈ wordSetPow A m ↔
      w.length = m ∧ ∀ (idx : ℕ) (hidx : idx < w.length), [w[idx]] ∈ A
  | 0, w => by
    simp only [wordSetPow_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨hl, _⟩ ↦ List.length_eq_zero_iff.mp hl⟩
  | m + 1, w => by
    simp only [wordSetPow_succ, mem_wordConcat_iff]
    constructor
    · rintro ⟨x, hx, u, hu, rfl⟩
      have hxlen := hA x hx
      rcases (mem_wordSetPow_singleton_iff A hA m u).mp hu with ⟨hulen, huA⟩
      refine ⟨by simp [hxlen, hulen, Nat.add_comm], fun idx hidx ↦ ?_⟩
      cases idx with
      | zero =>
        cases x with
        | nil => simp at hxlen
        | cons x0 xs0 =>
          simp only [List.length_cons] at hxlen
          have hnil : xs0 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          simpa using hx
      | succ j =>
        have hget : (x ++ u)[j + 1]'hidx = u[j]'(by simp [hxlen] at hidx; omega) := by
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hget]
        exact huA j (by simp [hxlen] at hidx; omega)
    · rintro ⟨hwlen, hwA⟩
      cases w with
      | nil => simp at hwlen
      | cons a u =>
        simp only [List.length_cons] at hwlen
        refine ⟨[a], by simpa only [List.getElem_cons_zero] using hwA 0 (Nat.zero_lt_succ _), u,
          (mem_wordSetPow_singleton_iff A hA m u).mpr ⟨by omega, fun idx hidx ↦
            by simpa only [List.getElem_cons_succ] using hwA (idx + 1) (Nat.succ_lt_succ hidx)⟩,
          rfl⟩

private lemma blackburnCode_eq_wangCode {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2)
    {I J : Finset α} (hunion : I ∪ J = Finset.univ) (hdisj : Disjoint I J) :
    blackburnCode n k J (wordSetPow (I.image fun a ↦ [a]) k) =
      wangCode
        (blackburnCode n k ({1} : Finset (Fin 2)) (wordSetPow ({[0]} : Finset (List (Fin 2))) k))
        I J := by
  ext c
  rw [mem_blackburnCode_iff, mem_wangCode_iff]
  constructor
  · rintro ⟨hlen, htake, hck, hclast, hnoinf⟩
    let w : List (Fin 2) := c.map fun a ↦ if a ∈ I then 0 else 1
    have hrel : List.Forall₂ (fun b a ↦ if b = 0 then a ∈ I else a ∈ J) w c := by
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_same.mpr fun a _ ↦ ?_
      by_cases haI : a ∈ I
      · simp [haI]
      · have haU : a ∈ I ∪ J := hunion ▸ Finset.mem_univ a
        simpa [haI] using (Finset.mem_union.mp haU).resolve_left haI
    refine ⟨w, ?_, hrel⟩
    rw [mem_blackburnCode_iff]
    have hwlen : w.length = n := by simp [w, hlen]
    refine ⟨hwlen, ?_, ?_, ?_, ?_⟩
    · rw [mem_wordSetPow_replicate_zero_iff]
      refine ⟨by simp [hwlen]; omega, fun b hb ↦ ?_⟩
      simp only [w, ← List.map_take, List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      have haI := ((mem_wordSetPow_singleton_image_iff I k (c.take k)).mp htake).2 a ha
      simp [haI]
    · simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
      rcases Finset.mem_image.mp hck with ⟨a, haJ, hca⟩
      simp only [w, List.getElem?_map, ← hca, Option.map_some]
      have ha_notI : a ∉ I := Finset.disjoint_right.mp hdisj haJ
      simp [ha_notI]
    · simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
      rcases Finset.mem_image.mp hclast with ⟨a, haJ, hca⟩
      simp only [w, List.getElem?_map, ← hca, Option.map_some]
      have ha_notI : a ∉ I := Finset.disjoint_right.mp hdisj haJ
      simp [ha_notI]
    · intro u hu hinf
      rcases (mem_wordSetPow_replicate_zero_iff k u).mp hu with ⟨hulen, hu0⟩
      rw [← List.map_drop, ← List.map_take] at hinf
      rcases hinf with ⟨p, s, hps⟩
      let u' := ((c.drop (k + 1)).take (n - k - 2)).drop p.length |>.take u.length
      have hu'_len : u'.length = k := by
        have htot : (p ++ u ++ s).length = ((c.drop (k + 1)).take (n - k - 2)).length := by
          rw [← List.length_map (f := fun a ↦ if a ∈ I then (0 : Fin 2) else 1), hps]
        simp only [List.length_append, hulen, List.length_take, List.length_drop, hlen] at htot
        simp only [u', List.length_take, List.length_drop, hulen, hlen]
        omega
      have hu'_inf : u' <:+: (c.drop (k + 1)).take (n - k - 2) :=
        (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      have hu'_I : ∀ a ∈ u', a ∈ I := by
        intro a ha
        have hmap_u' : u'.map (fun x ↦ if x ∈ I then (0 : Fin 2) else 1) = u := by
          have h1 := congrArg (List.drop p.length) hps
          rw [List.append_assoc, List.drop_left, ← List.map_drop] at h1
          have h2 := congrArg (List.take u.length) h1
          rw [List.take_left, ← List.map_take] at h2
          exact h2.symm
        have h0 : (if a ∈ I then (0 : Fin 2) else 1) = 0 := by
          apply hu0
          rw [← hmap_u']
          exact List.mem_map_of_mem ha
        by_contra haI
        simp [haI] at h0
      exact hnoinf u' ((mem_wordSetPow_singleton_image_iff I k u').mpr ⟨hu'_len, hu'_I⟩) hu'_inf
  · rintro ⟨w, hw, hrel⟩
    rcases mem_blackburnCode_iff.mp hw with ⟨hwlen, hwtake, hwck, hwclast, hwno_inf⟩
    obtain ⟨hrel_len, hrel_get⟩ := List.forall₂_iff_get.mp hrel
    have hlen : c.length = n := hrel_len.symm.trans hwlen
    have hrel_idx : ∀ (idx : ℕ) (hidx : idx < n),
        if w[idx]'(by omega) = 0 then c[idx]'(by omega) ∈ I else c[idx]'(by omega) ∈ J :=
      fun idx hidx ↦ hrel_get idx (by omega) (by omega)
    refine ⟨hlen, ?_, ?_, ?_, ?_⟩
    · rw [mem_wordSetPow_singleton_image_iff]
      refine ⟨by simp [hlen]; omega, fun a ha ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [List.length_take, hlen] at hj
      rw [List.getElem_take]
      have hwj_mem : w[j]'(by omega) ∈ w.take k := by
        rw [← List.getElem_take (i := j) (j := k) (h := by simp [hwlen]; omega)]
        exact List.getElem_mem _
      have hwj0 : w[j]'(by omega) = 0 :=
        ((mem_wordSetPow_replicate_zero_iff k (w.take k)).mp hwtake).2 _ hwj_mem
      have hrj := hrel_idx j (by omega)
      simpa [hwj0] using hrj
    · simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left] at hwck
      have hwk1 : w[k]'(by omega) = 1 := Option.some.inj (by
        rw [← List.getElem?_eq_getElem (by omega), hwck])
      have hck_mem := hrel_idx k (by omega)
      rw [hwk1, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hck_mem
      rw [List.getElem?_eq_getElem (by omega)]
      exact Finset.mem_image_of_mem some hck_mem
    · simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left] at hwclast
      have hwn1 : w[n - 1]'(by omega) = 1 := Option.some.inj (by
        rw [← List.getElem?_eq_getElem (by omega), hwclast])
      have hcn_mem := hrel_idx (n - 1) (by omega)
      rw [hwn1, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hcn_mem
      rw [List.getElem?_eq_getElem (by omega)]
      exact Finset.mem_image_of_mem some hcn_mem
    · intro u' hu' hinf
      rcases (mem_wordSetPow_singleton_image_iff I k u').mp hu' with ⟨hu'len, hu'I⟩
      rcases hinf with ⟨p, s, hps⟩
      let box_c := (c.drop (k + 1)).take (n - k - 2)
      let box_w := (w.drop (k + 1)).take (n - k - 2)
      have hbox_c_len : box_c.length = n - k - 2 := by
        simp [box_c, hlen]; omega
      have hbox_w_len : box_w.length = n - k - 2 := by
        simp [box_w, hwlen]; omega
      have hps_len : p.length + k + s.length = n - k - 2 := by
        have h := congrArg List.length hps
        simp only [List.length_append, hu'len, List.length_take, List.length_drop, hlen] at h
        omega
      let u0 : List (Fin 2) := List.replicate k 0
      have hu0_mem : u0 ∈ wordSetPow ({[0]} : Finset (List (Fin 2))) k :=
        (mem_wordSetPow_replicate_zero_iff k u0).mpr
          ⟨List.length_replicate, fun _ hb ↦ List.eq_of_mem_replicate hb⟩
      let w_p := box_w.take p.length
      let w_s := box_w.drop (p.length + k)
      have hwp_len : w_p.length = p.length := by simp [w_p, hbox_w_len]; omega
      have hws_len : w_s.length = s.length := by simp [w_s, hbox_w_len]; omega
      have hbox_w_eq : w_p ++ u0 ++ w_s = box_w := by
        refine List.ext_getElem (by simp [hwp_len, u0, hws_len, hbox_w_len]; omega)
          fun j hj1 hj2 ↦ ?_
        by_cases hj_p : j < p.length
        · rw [List.getElem_append_left (by simp [hwp_len]; omega),
            List.getElem_append_left (by simp [hwp_len]; omega)]
          simp [w_p]
        · by_cases hj_pk : j < p.length + k
          · have hj_u0 : j - w_p.length < u0.length := by simp [u0, hwp_len]; omega
            rw [List.getElem_append_left (by simp [hwp_len, u0]; omega),
              List.getElem_append_right (by simp [hwp_len]; omega)]
            simp only [u0, List.getElem_replicate]
            have hidx_n : k + 1 + j < n := by omega
            have hw_eq0 : w[k + 1 + j]'(by omega) = 0 := by
              by_contra hne0
              have hw_mem := hrel_idx (k + 1 + j) hidx_n
              simp only [hne0, ↓reduceIte] at hw_mem
              have hc_get : c[k + 1 + j]'(by omega) = u'[j - p.length]'(by omega) := by
                have hc1 : box_c[j]'(by omega) = c[k + 1 + j]'(by omega) := by
                  simp [box_c, List.getElem_take, List.getElem_drop]
                have hc2 : (p ++ u' ++ s)[j]'(by simp [hu'len]; omega) =
                    u'[j - p.length]'(by omega) := by
                  rw [List.getElem_append_left (by simp [hu'len]; omega),
                    List.getElem_append_right (by omega)]
                have hc_eq : (p ++ u' ++ s)[j]'(by simp [hu'len]; omega) =
                    box_c[j]'(by omega) := by
                  simp only [hps, box_c]
                exact hc1.symm.trans (hc_eq.symm.trans hc2)
              have hcI : c[k + 1 + j]'(by omega) ∈ I :=
                hc_get ▸ hu'I _ (List.getElem_mem _)
              exact Finset.disjoint_left.mp hdisj hcI hw_mem
            have hbw_get : box_w[j]'hj2 = w[k + 1 + j]'(by omega) := by
              simp [box_w, List.getElem_take, List.getElem_drop]
            exact (hbw_get.trans hw_eq0).symm
          · rw [List.getElem_append_right (by simp [hwp_len, u0]; omega)]
            simp only [w_s, List.getElem_drop, List.length_append, hwp_len, u0,
              List.length_replicate]
            congr 1; omega
      exact hwno_inf u0 hu0_mem ⟨w_p, w_s, hbox_w_eq⟩

private lemma card_ge_two_of_isFimmelPartitionSeq {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R) :
    2 ≤ Fintype.card α := by
  have hn3 := hLR.1
  obtain ⟨x, hx⟩ := hLR.2.1.2.2.1
  obtain ⟨y, hy⟩ := hLR.2.1.2.2.2
  have hxlen : x.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) hx
  have hylen : y.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hy
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hLR.2.1.2.1 hx (h ▸ hy)
  have hne : x[0]'(by omega) ≠ y[0]'(by omega) := by
    intro heq
    apply hxy
    exact List.ext_getElem (hxlen.trans hylen.symm) fun j hj _ ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; exact heq
  exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩)

private lemma fimmelCode_nonempty_of_isMaximal {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R)) :
    (fimmelCode n L R).Nonempty := by
  have hn3 := hLR.1
  have hq2 := card_ge_two_of_isFimmelPartitionSeq hLR
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_lt_of_le Nat.one_lt_two hq2)
  let w : List α := a :: List.replicate (n - 1) b
  have hwlen : w.length = n := by simp [w]; omega
  have hww : NonOverlappingWords w w := by
    intro k hk
    rw [Finset.mem_Ico, hwlen] at hk
    have hdrop : w.drop (n - k) = List.replicate k b := by
      cases hk0 : n - k with
      | zero => omega
      | succ m =>
        simp only [w, List.drop_succ_cons, List.drop_replicate]
        congr 1; omega
    have htake0 : (w.take k)[0]? = some a := by
      rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      rfl
    have hdrop0 : (w.drop (w.length - k))[0]? = some b := by
      rw [hwlen, hdrop, List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    refine ⟨fun heq ↦ hab (Option.some.inj (hdrop0.symm.trans (heq ▸ htake0))).symm,
      fun heq ↦ hab (Option.some.inj (hdrop0.symm.trans (heq ▸ htake0))).symm⟩
  have hno := (isMaximalNonOverlappingCode_iff_forall_insert.mp hmax).2 w hwlen
    (by rw [hempty]; simp)
  exact hno ⟨hww, fun c hc ↦ by rw [hempty] at hc; simp at hc⟩

private lemma isPrefixInCode_of_mem_left {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) {u : List α} (hu : u ∈ L i)
    (hguard : Fintype.card α = 2 → 2 * i ≠ n) :
    IsPrefixInCode (fimmelCode n L R) u := by
  rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hi1 hin hu]
  rcases Finset.eq_empty_or_nonempty (R (n - i)) with hRempty | hRne
  · right
    have hcond := (isMaximalNonOverlappingCode_fimmelCode_iff hLR).mp hmax
    rcases hcond.1 i (Finset.mem_Icc.mpr ⟨hi1, hin⟩) ⟨u, hu⟩ hRempty u hu with
      ⟨j, hj, hRnj, y, hy, huy⟩ | ⟨hq2, hmid, _⟩
    · exact ⟨j, hj, hRnj, y, hy, huy⟩
    · exact absurd hmid (hguard hq2)
  · exact Or.inl hRne

private lemma exists_mem_J_of_mem_level {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    {J : Finset α} (hR1 : R 1 = J.image fun b ↦ [b]) :
    ∀ m : ℕ, 2 ≤ m → m ≤ n - 1 → ∀ u ∈ L m ∪ R m,
      ∃ (idx : ℕ) (hlt : idx < u.length), u[idx]'hlt ∈ J := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm2 hmn u hu
    rw [(hLR.2.2 m (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)).1, Finset.mem_biUnion] at hu
    rcases hu with ⟨j, hj, hwj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    rcases mem_wordConcat_iff.mp hwj with ⟨l, hl, r, hr, rfl⟩
    have hllen : l.length = j := length_eq_of_mem_left hLR hj1 (by omega) hl
    have hrlen : r.length = m - j := length_eq_of_mem_right hLR (by omega) (by omega) hr
    rcases eq_or_lt_of_le (show 1 ≤ m - j by omega) with hmj1 | hmj2
    · have hr' : r ∈ R 1 := hmj1 ▸ hr
      rw [hR1, Finset.mem_image] at hr'
      rcases hr' with ⟨b, hbJ, rfl⟩
      refine ⟨l.length, by simp, ?_⟩
      simpa using hbJ
    · obtain ⟨idx, hidx, hbJ⟩ := ih (m - j) (by omega) hmj2 (by omega) r
        (Finset.mem_union_right _ hr)
      refine ⟨l.length + idx, by simp [hidx], ?_⟩
      simpa [List.getElem_append_right (by omega : l.length ≤ l.length + idx)] using hbJ

/-- Proposition 13 (`\label{proposition:blackburntowang}`, `lines 1097–1105`), sharpened to assume
only maximality of `C = fimmelCode n L R = blackburnCode n k J S`: if `1 ≤ k ≤ n - 2` and
`R_{k+1} = ∅`, then `S = I^k = L_1^k` and `blackburnCode n k J S` equals Wang and Wang's
alphabet-partition code `wangCode (blackburnCode n k {[1]} (wordSetPow {[0]} k)) I J`. -/
theorem blackburn_to_wang_of_right_empty_of_isMaximal {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2)
    {I J : Finset α} (hunion : I ∪ J = Finset.univ) (hdisj : Disjoint I J)
    {S : Finset (List α)} (hS_sub : S ⊆ wordSetPow (I.image fun a ↦ [a]) k)
    {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    (hcode : fimmelCode n L R = blackburnCode n k J S)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hRk1_empty : R (k + 1) = ∅) :
    S = wordSetPow (I.image fun a ↦ [a]) k ∧
    S = wordSetPow (L 1) k ∧
    blackburnCode n k J S =
      wangCode
        (blackburnCode n k ({1} : Finset (Fin 2)) (wordSetPow ({[0]} : Finset (List (Fin 2))) k))
        I J := by
  have hn3 := hLR.1
  have hq2 := card_ge_two_of_isFimmelPartitionSeq hLR
  obtain ⟨c₀, hc₀⟩ := fimmelCode_nonempty_of_isMaximal hLR hmax
  rw [hcode, mem_blackburnCode_iff] at hc₀
  rcases hc₀ with ⟨_, hc₀_take, hc₀_k, _, _⟩
  have hSne : S.Nonempty := ⟨c₀.take k, hc₀_take⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨b₀, hb₀J, _⟩ := Finset.mem_image.mp hc₀_k
  have hJne : J.Nonempty := ⟨b₀, hb₀J⟩
  have hIne : I.Nonempty := by
    have hc₀I := (mem_wordSetPow_singleton_image_iff I k (c₀.take k)).mp (hS_sub hc₀_take)
    exact ⟨(c₀.take k)[0]'(by omega), hc₀I.2 _ (List.getElem_mem _)⟩
  have hS_spec : ∀ s ∈ S, s.length = k ∧ ∀ a ∈ s, a ∈ I :=
    fun s hs ↦ (mem_wordSetPow_singleton_image_iff I k s).mp (hS_sub hs)
  have hJ_sub_R1 : J.image (fun b ↦ [b]) ⊆ R 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hbJ, rfl⟩
    have hs₀_spec := hS_spec s₀ hs₀
    let w : List α := s₀ ++ List.replicate (n - k) b
    have hw_in_black : w ∈ blackburnCode n k J S := by
      rw [mem_blackburnCode_iff]
      have htake : w.take k = s₀ := by rw [← hs₀_spec.1, List.take_left]
      have hdrop : (w.drop (k + 1)).take (n - k - 2) = List.replicate (n - k - 2) b := by
        dsimp only [w]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hs₀_spec.1,
          List.drop_replicate, List.take_replicate]
        congr 1; omega
      refine ⟨by simp [w, hs₀_spec.1]; omega, by rwa [htake], ?_, ?_, ?_⟩
      · dsimp only [w]
        rw [List.getElem?_append_right (by omega), hs₀_spec.1, Nat.sub_self,
          List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
        exact Finset.mem_image_of_mem some hbJ
      · dsimp only [w]
        rw [List.getElem?_append_right (by omega), hs₀_spec.1, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
        exact Finset.mem_image_of_mem some hbJ
      · intro u hu hinf
        rw [hdrop] at hinf
        have hu_spec := hS_spec u hu
        have hu0 : u[0]'(by omega) ∈ List.replicate (n - k - 2) b :=
          hinf.subset (List.getElem_mem _)
        exact Finset.disjoint_left.mp hdisj
          (hu_spec.2 _ (List.getElem_mem _))
          ((List.eq_of_mem_replicate hu0).symm ▸ hbJ)
    have hw_in_fimmel : w ∈ fimmelCode n L R := hcode ▸ hw_in_black
    rw [mem_fimmelCode_iff] at hw_in_fimmel
    rcases hw_in_fimmel with ⟨i, hi, hwi⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    rcases mem_wordConcat_iff.mp hwi with ⟨l, hl, r, hr, hlr⟩
    have hllen : l.length = i := length_eq_of_mem_left hLR hi1 hin hl
    have hrlen : r.length = n - i := length_eq_of_mem_right hLR (by omega) (by omega) hr
    have hr_last : r[n - i - 1]'(by omega) = b := by
      have h1 : (l ++ r)[n - 1]'(by simp [hllen, hrlen]; omega) =
          r[n - i - 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      have h2 : w[n - 1]'(by simp [w, hs₀_spec.1]; omega) = b := by
        dsimp only [w]
        rw [List.getElem_append_right (by omega)]
        exact List.getElem_replicate _
      have hlr_get : (l ++ r)[n - 1]'(by simp [hllen, hrlen]; omega) =
          w[n - 1]'(by simp [w, hs₀_spec.1]; omega) := by
        simp only [hlr]
      exact (h1.symm.trans (hlr_get.trans h2))
    rcases eq_or_lt_of_le (show 1 ≤ n - i by omega) with hni1 | hni2
    · have hr' : r ∈ R 1 := hni1 ▸ hr
      have hr_eq : r = [b] := by
        cases r with
        | nil => simp at hrlen; omega
        | cons r0 rs =>
          simp only [List.length_cons] at hrlen
          have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hrs
          simp only [← hni1, Nat.sub_self, List.getElem_cons_zero] at hr_last
          rw [hr_last]
      exact hr_eq ▸ hr'
    · have hlast_mem := (first_mem_left_one_and_last_mem_right_one hLR hni2 (by omega)
        (Finset.mem_union_right _ hr)).2
      rwa [hr_last] at hlast_mem
  have hL1_sub_I : L 1 ⊆ I.image (fun a ↦ [a]) := by
    intro x hx
    have hx_len : x ∈ List.wordsOfLength α 1 := by
      rw [← hLR.2.1.1]
      exact Finset.mem_union_left _ hx
    rw [List.mem_wordsOfLength] at hx_len
    cases x with
    | nil => simp at hx_len
    | cons a xs =>
      simp only [List.length_cons] at hx_len
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs
      have haU : a ∈ I ∪ J := hunion ▸ Finset.mem_univ a
      rcases Finset.mem_union.mp haU with haI | haJ
      · exact Finset.mem_image_of_mem _ haI
      · exact absurd (hJ_sub_R1 (Finset.mem_image_of_mem _ haJ))
          (Finset.disjoint_left.mp hLR.2.1.2.1 hx)
  have hL1_eq : L 1 = I.image (fun a ↦ [a]) := by
    refine Finset.Subset.antisymm hL1_sub_I fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨a₁, ha₁I, rfl⟩
    by_contra ha₁_not_L1
    have ha₁_R1 : ([a₁] : List α) ∈ R 1 := by
      have ha₁_len : ([a₁] : List α) ∈ List.wordsOfLength α 1 :=
        List.mem_wordsOfLength.mpr rfl
      rw [← hLR.2.1.1, Finset.mem_union] at ha₁_len
      exact ha₁_len.resolve_left ha₁_not_L1
    rcases eq_or_lt_of_le hq2 with hq_eq2 | hq_ge3
    · have hne : ([a₁] : List α) ≠ [b₀] := fun h ↦
        Finset.disjoint_left.mp hdisj ha₁I ((List.cons.inj h).1 ▸ hb₀J)
      have hR1_ge2 : 2 ≤ (R 1).card := Finset.one_lt_card.mpr
        ⟨[a₁], ha₁_R1, [b₀], hJ_sub_R1 (Finset.mem_image_of_mem _ hb₀J), hne⟩
      have hL1_ge1 : 1 ≤ (L 1).card := Finset.card_pos.mpr hLR.2.1.2.2.1
      have hsum : (L 1).card + (R 1).card = 2 := by
        rw [← Finset.card_union_of_disjoint hLR.2.1.2.1, hLR.2.1.1,
          List.card_wordsOfLength, pow_one, hq_eq2]
      omega
    · obtain ⟨x₀, hx₀⟩ := hLR.2.1.2.2.1
      have hx₀_I : ∀ a ∈ x₀, a ∈ I := by
        rcases Finset.mem_image.mp (hL1_sub_I hx₀) with ⟨a₀, ha₀I, rfl⟩
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact ha ▸ ha₀I
      have hbuild : ∀ m, 1 ≤ m → m ≤ k + 1 →
          ∃ u ∈ L m ∪ R m, ∀ a ∈ u, a ∈ I := by
        intro m hm1
        induction m, hm1 using Nat.le_induction with
        | base =>
          intro _
          refine ⟨[a₁], Finset.mem_union_right _ ha₁_R1, fun a ha ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          exact ha ▸ ha₁I
        | succ m hm1 ih =>
          intro hmk1
          obtain ⟨u, hu, huI⟩ := ih (by omega)
          rcases Finset.mem_union.mp hu with huL | huR
          · refine ⟨u ++ [a₁],
              mem_left_union_right_of_mem_concat hLR hm1 le_rfl (by omega) huL ha₁_R1,
              fun a ha ↦ ?_⟩
            rcases List.mem_append.mp ha with hau | ha1
            · exact huI a hau
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1
              exact ha1 ▸ ha₁I
          · refine ⟨x₀ ++ u,
              Nat.add_comm 1 m ▸
                mem_left_union_right_of_mem_concat hLR le_rfl hm1 (by omega) hx₀ huR,
              fun a ha ↦ ?_⟩
            rcases List.mem_append.mp ha with ha0 | hau
            · exact hx₀_I a ha0
            · exact huI a hau
      obtain ⟨u, hu, huI⟩ := hbuild (k + 1) (by omega) le_rfl
      have huL : u ∈ L (k + 1) := by
        rcases Finset.mem_union.mp hu with huL | huR
        · exact huL
        · rw [hRk1_empty] at huR
          simp at huR
      have hulen : u.length = k + 1 := length_eq_of_mem_left hLR (by omega) (by omega) huL
      obtain ⟨w, hw, hpref⟩ := isPrefixInCode_of_mem_left hLR hmax (by omega) (by omega) huL
        (fun hq ↦ absurd hq (by omega))
      rw [hcode, mem_blackburnCode_iff] at hw
      rcases hw with ⟨_, _, hwk, _, _⟩
      rcases Finset.mem_image.mp hwk with ⟨b, hbJ, hwb⟩
      rcases hpref with ⟨t, ht⟩
      have hwk_u : w[k]? = u[k]? := by
        rw [← ht, List.getElem?_append_left (by omega)]
      rw [← hwb, List.getElem?_eq_getElem (by omega)] at hwk_u
      have huk_eq : u[k]'(by omega) = b := Option.some.inj hwk_u.symm
      exact Finset.disjoint_left.mp hdisj (huI _ (List.getElem_mem _)) (huk_eq ▸ hbJ)
  have hR1_eq : R 1 = J.image (fun b ↦ [b]) := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) hJ_sub_R1
    have hx_len : x ∈ List.wordsOfLength α 1 := by
      rw [← hLR.2.1.1]
      exact Finset.mem_union_right _ hx
    rw [List.mem_wordsOfLength] at hx_len
    cases x with
    | nil => simp at hx_len
    | cons b xs =>
      simp only [List.length_cons] at hx_len
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs
      have hbU : b ∈ I ∪ J := hunion ▸ Finset.mem_univ b
      rcases Finset.mem_union.mp hbU with hbI | hbJ
      · have hL1 : ([b] : List α) ∈ L 1 := hL1_eq ▸ Finset.mem_image_of_mem _ hbI
        exact absurd hx (Finset.disjoint_left.mp hLR.2.1.2.1 hL1)
      · exact Finset.mem_image_of_mem _ hbJ
  have hL_empty : ∀ i, 2 ≤ i → i ≤ k → L i = ∅ := by
    intro i hi2 hik
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨idx₀, hidx₀_lt, hidx₀_J⟩ :=
      exists_mem_J_of_mem_level hLR hR1_eq i hi2 (by omega) u (Finset.mem_union_left _ hu)
    have hulen : u.length = i := length_eq_of_mem_left hLR (by omega) (by omega) hu
    by_cases hi_half : 2 * i = n
    · obtain ⟨x₀, hx₀⟩ := hLR.2.1.2.2.1
      obtain ⟨y₀, hy₀⟩ := hLR.2.1.2.2.2
      have hx₀_len : x₀.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) hx₀
      have hbuild : ∀ m, i + 1 ≤ m → m ≤ k + 1 →
          ∃ v ∈ L m ∪ R m, ∃ (idx : ℕ), idx < m - 1 ∧ ∃ hlt : idx < v.length, v[idx]'hlt ∈ J := by
        intro m hm1
        induction m, hm1 using Nat.le_induction with
        | base =>
          intro _
          refine ⟨u ++ y₀,
            mem_left_union_right_of_mem_concat hLR (by omega) le_rfl (by omega) hu hy₀,
            idx₀, by omega, by simp; omega, ?_⟩
          simpa [List.getElem_append_left hidx₀_lt] using hidx₀_J
        | succ m hm1 ih =>
          intro hmk1
          obtain ⟨v, hv, idx, hidx_lt, hv_lt, hvJ⟩ := ih (by omega)
          rcases Finset.mem_union.mp hv with hvL | hvR
          · refine ⟨v ++ y₀,
              mem_left_union_right_of_mem_concat hLR (by omega) le_rfl (by omega) hvL hy₀,
              idx, by omega, by simp; omega, ?_⟩
            simpa [List.getElem_append_left hv_lt] using hvJ
          · refine ⟨x₀ ++ v,
              Nat.add_comm 1 m ▸
                mem_left_union_right_of_mem_concat hLR le_rfl (by omega) (by omega) hx₀ hvR,
              x₀.length + idx, by rw [hx₀_len]; omega, by simp; omega, ?_⟩
            simpa [List.getElem_append_right (by omega : x₀.length ≤ x₀.length + idx)] using hvJ
      obtain ⟨v, hv, idx, hidx_lt, hv_lt, hvJ⟩ := hbuild (k + 1) (by omega) le_rfl
      have hvL : v ∈ L (k + 1) := by
        rcases Finset.mem_union.mp hv with hvL | hvR
        · exact hvL
        · rw [hRk1_empty] at hvR
          simp at hvR
      have hvlen : v.length = k + 1 := length_eq_of_mem_left hLR (by omega) (by omega) hvL
      obtain ⟨w, hw, hpref⟩ := isPrefixInCode_of_mem_left hLR hmax (by omega) (by omega) hvL
        (fun _ ↦ by omega)
      rw [hcode, mem_blackburnCode_iff] at hw
      rcases hw with ⟨hwlen, hwtake, _, _, _⟩
      rcases hpref with ⟨t, ht⟩
      have hw_idx : w[idx]'(by omega) = v[idx]'hv_lt := by
        have := congrArg (fun l ↦ l[idx]?) ht
        rw [List.getElem?_append_left hv_lt, List.getElem?_eq_getElem hv_lt,
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this.symm
      have htake_idx : w[idx]'(by omega) ∈ w.take k := by
        rw [← List.getElem_take (i := idx) (j := k) (h := by simp [hwlen]; omega)]
        exact List.getElem_mem _
      have hw_I :=
        ((mem_wordSetPow_singleton_image_iff I k (w.take k)).mp (hS_sub hwtake)).2 _ htake_idx
      exact Finset.disjoint_left.mp hdisj hw_I (hw_idx ▸ hvJ)
    · obtain ⟨w, hw, hpref⟩ := isPrefixInCode_of_mem_left hLR hmax (by omega) (by omega) hu
        (fun _ ↦ hi_half)
      rw [hcode, mem_blackburnCode_iff] at hw
      rcases hw with ⟨hwlen, hwtake, _, _, _⟩
      rcases hpref with ⟨t, ht⟩
      have hw_idx : w[idx₀]'(by omega) = u[idx₀]'hidx₀_lt := by
        have := congrArg (fun l ↦ l[idx₀]?) ht
        rw [List.getElem?_append_left hidx₀_lt, List.getElem?_eq_getElem hidx₀_lt,
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this.symm
      have htake_idx : w[idx₀]'(by omega) ∈ w.take k := by
        rw [← List.getElem_take (i := idx₀) (j := k) (h := by simp [hwlen]; omega)]
        exact List.getElem_mem _
      have hw_I :=
        ((mem_wordSetPow_singleton_image_iff I k (w.take k)).mp (hS_sub hwtake)).2 _ htake_idx
      exact Finset.disjoint_left.mp hdisj hw_I (hw_idx ▸ hidx₀_J)
  have hR_form : ∀ m, 1 ≤ m → m ≤ k →
      R m = wordConcat (wordSetPow (L 1) (m - 1)) (R 1) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      ext x
      simp [wordSetPow_zero]
    | succ m hm1 ih =>
      intro hmk
      have hm_eq := ih (by omega)
      have hm_part := hLR.2.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hL_empty (m + 1) (by omega) hmk, Finset.empty_union] at hm_part
      have hstep : (Finset.Icc 1 (m + 1 - 1)).biUnion
          (fun j ↦ wordConcat (L j) (R (m + 1 - j))) = wordConcat (L 1) (R m) := by
        have hI : Finset.Icc 1 (m + 1 - 1) = insert 1 (Finset.Icc 2 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.biUnion_insert, Nat.add_sub_cancel]
        have hemp : (Finset.Icc 2 m).biUnion
            (fun j ↦ wordConcat (L j) (R (m + 1 - j))) = ∅ := by
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.notMem_empty, iff_false,
            not_exists, not_and]
          rintro j ⟨hj2, hjm⟩ hw
          rw [hL_empty j hj2 (by omega), wordConcat_empty_left] at hw
          simp at hw
        rw [hemp, Finset.union_empty]
      rw [hm_part.1, hstep, hm_eq, ← wordConcat_assoc, ← wordSetPow_succ,
        show m - 1 + 1 = m + 1 - 1 by omega]
  have hLk1_form : L (k + 1) = wordConcat (wordSetPow (L 1) k) (R 1) := by
    have hk_part := hLR.2.2 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hRk1_empty, Finset.union_empty] at hk_part
    have hstep : (Finset.Icc 1 (k + 1 - 1)).biUnion
        (fun j ↦ wordConcat (L j) (R (k + 1 - j))) = wordConcat (L 1) (R k) := by
      have hI : Finset.Icc 1 (k + 1 - 1) = insert 1 (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.biUnion_insert, Nat.add_sub_cancel]
      have hemp : (Finset.Icc 2 k).biUnion
          (fun j ↦ wordConcat (L j) (R (k + 1 - j))) = ∅ := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.notMem_empty, iff_false,
          not_exists, not_and]
        rintro j ⟨hj2, hjk⟩ hw
        rw [hL_empty j hj2 hjk, wordConcat_empty_left] at hw
        simp at hw
      rw [hemp, Finset.union_empty]
    rw [hk_part.1, hstep, hR_form k hk1 le_rfl, ← wordConcat_assoc, ← wordSetPow_succ,
      show k - 1 + 1 = k by omega]
  have hS_eq : S = wordSetPow (I.image fun a ↦ [a]) k := by
    rcases eq_or_lt_of_le hq2 with hq_eq2 | hq_ge3
    · have hIcard1 : I.card = 1 := by
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, ← hq_eq2] at hsum
        have := Finset.card_pos.mpr hIne
        have := Finset.card_pos.mpr hJne
        omega
      have hpow_card : (wordSetPow (I.image fun a ↦ [a]) k).card = 1 := by
        rw [card_wordSetPow_of_length_eq (a := 1) (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; rfl),
          Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1), hIcard1, one_pow]
      have hSne_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨s₀, hs₀⟩
      exact Finset.eq_of_subset_of_card_le hS_sub (by omega)
    · refine Finset.Subset.antisymm hS_sub fun s hs ↦ ?_
      have hsL : s ∈ wordSetPow (L 1) k := hL1_eq.symm ▸ hs
      have hsb : s ++ [b₀] ∈ L (k + 1) := by
        rw [hLk1_form, mem_wordConcat_iff]
        exact ⟨s, hsL, [b₀], hR1_eq ▸ Finset.mem_image_of_mem _ hb₀J, rfl⟩
      obtain ⟨w, hw, hpref⟩ := isPrefixInCode_of_mem_left hLR hmax (by omega) (by omega) hsb
        (fun hq ↦ absurd hq (by omega))
      rw [hcode, mem_blackburnCode_iff] at hw
      rcases hw with ⟨_, hwtake, _, _, _⟩
      have hslen : s.length = k := ((mem_wordSetPow_singleton_image_iff I k s).mp hs).1
      rcases hpref with ⟨t, ht⟩
      have hs_eq : w.take k = s := by
        rw [← ht, List.append_assoc, ← hslen, List.take_left]
      exact hs_eq ▸ hwtake
  refine ⟨hS_eq, hL1_eq ▸ hS_eq, ?_⟩
  rw [hS_eq]
  exact blackburnCode_eq_wangCode hk1 hkn hunion hdisj

/-- Proposition 13 (`\label{proposition:blackburntowang}`, `lines 1097–1105`): for a maximum
non-overlapping code `C = fimmelCode n L R = blackburnCode n k J S` (`1 ≤ k ≤ n - 2`) with
`R_{k+1} = ∅`, `S = I^k = L_1^k` and `blackburnCode n k J S` equals Wang and Wang's
alphabet-partition code `wangCode (blackburnCode n k {[1]} (wordSetPow {[0]} k)) I J`. -/
theorem blackburn_to_wang_of_right_empty {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2)
    {I J : Finset α} (hunion : I ∪ J = Finset.univ) (hdisj : Disjoint I J)
    {S : Finset (List α)} (hS_sub : S ⊆ wordSetPow (I.image fun a ↦ [a]) k)
    {L R : ℕ → Finset (List α)} (hLR : IsFimmelPartitionSeq n L R)
    (hcode : fimmelCode n L R = blackburnCode n k J S)
    (hmax : IsMaximumNonOverlappingCode n (fimmelCode n L R))
    (hRk1_empty : R (k + 1) = ∅) :
    S = wordSetPow (I.image fun a ↦ [a]) k ∧
    S = wordSetPow (L 1) k ∧
    blackburnCode n k J S =
      wangCode
        (blackburnCode n k ({1} : Finset (Fin 2)) (wordSetPow ({[0]} : Finset (List (Fin 2))) k))
        I J :=
  blackburn_to_wang_of_right_empty_of_isMaximal hk1 hkn hunion hdisj hS_sub hLR hcode
    hmax.isMaximal hRk1_empty

/-- Joint satisfiability witness for `blackburn_to_wang_of_right_empty` (`q = 3, n = 4, k = 1`,
`I = {0}`, `J = {1, 2}`, `S = {[0]}`, `R_2 = ∅`). -/
theorem blackburn_to_wang_of_right_empty_witness :
    ∃ (I J : Finset (Fin 3)) (S : Finset (List (Fin 3))) (L R : ℕ → Finset (List (Fin 3))),
      I ∪ J = Finset.univ ∧ Disjoint I J ∧ S ⊆ wordSetPow (I.image fun a ↦ [a]) 1 ∧
      IsFimmelPartitionSeq 4 L R ∧ fimmelCode 4 L R = blackburnCode 4 1 J S ∧
      IsMaximumNonOverlappingCode 4 (fimmelCode 4 L R) ∧ R (1 + 1) = ∅ := by
  let I : Finset (Fin 3) := {0}
  let J : Finset (Fin 3) := {1, 2}
  let S : Finset (List (Fin 3)) := {[0]}
  let L : ℕ → Finset (List (Fin 3))
    | 1 => {[0]}
    | 2 => {[0, 1], [0, 2]}
    | 3 => {[0, 1, 1], [0, 1, 2], [0, 2, 1], [0, 2, 2]}
    | _ => ∅
  let R : ℕ → Finset (List (Fin 3))
    | 1 => {[1], [2]}
    | 2 => ∅
    | 3 => ∅
    | _ => ∅
  have hLR : IsFimmelPartitionSeq 4 L R := by
    refine ⟨by decide, ⟨by decide, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩
    rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
    interval_cases i <;> decide
  have hmax : IsMaximumNonOverlappingCode 4 (fimmelCode 4 L R) := by
    rw [isMaximumNonOverlappingCode_iff_card_eq (isNonOverlappingCode_fimmelCode hLR),
      maxNonOverlappingSize_four 3, card_fimmelCode hLR]
    decide
  have hfimmel_eq : fimmelCode 4 L R = blackburnCode 4 1 J S := by
    ext w
    rw [mem_fimmelCode_iff, mem_blackburnCode_iff]
    constructor
    · rintro ⟨i, hi, hwi⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
      interval_cases i <;> rcases mem_wordConcat_iff.mp hwi with ⟨l, hl, r, hr, rfl⟩
      · simp [R] at hr
      · simp [R] at hr
      · simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hl with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;>
          (dsimp only [S, J]; decide)
    · rintro ⟨hwlen, htake, hwk, hwlast, hnoinf⟩
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩ <;> simp at hwlen
      have ha : a = 0 := by
        simp only [S, List.take_succ_cons, List.take_zero, Finset.mem_singleton,
          List.cons.injEq, and_true] at htake
        exact htake
      subst ha
      have hb : b = 1 ∨ b = 2 := by
        rcases Finset.mem_image.mp hwk with ⟨x, hx, hbx⟩
        have hmem : b ∈ J := Option.some.inj hbx ▸ hx
        simpa [J] using hmem
      have hd : d = 1 ∨ d = 2 := by
        rcases Finset.mem_image.mp hwlast with ⟨x, hx, hdx⟩
        have hmem : d ∈ J := Option.some.inj hdx ▸ hx
        simpa [J] using hmem
      have hc : c = 1 ∨ c = 2 := by
        match c with
        | ⟨0, _⟩ => exact absurd ⟨[], [], rfl⟩ (hnoinf [0] (Finset.mem_singleton_self _))
        | ⟨1, _⟩ => exact Or.inl rfl
        | ⟨2, _⟩ => exact Or.inr rfl
      have hl_mem : [0, b, c] ∈ L 3 := by
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [L]
      have hr_mem : [d] ∈ R 1 := by
        rcases hd with rfl | rfl <;> simp [R]
      exact ⟨3, by decide, mem_wordConcat_iff.mpr ⟨[0, b, c], hl_mem, [d], hr_mem, rfl⟩⟩
  exact ⟨I, J, S, L, R, by decide, by decide, by decide, hLR, hfimmel_eq, hmax, by decide⟩

/-- Conjecture 1 (`\label{conjecture1}`, `lines 1140–1142`): for every `q ≥ 2` and `n ≥ 3`,
there exists a maximum `q`-ary non-overlapping code `C ∈ \mathcal{M}_{q,n}` whose generating
partition sequence `(L, R)` satisfies `R_i = ∅` for every `i > n / (q + 1) + 1`. -/
def StanovnikMoskonMrazConjecture1 : Prop :=
  ∀ q n : ℕ, 2 ≤ q → 3 ≤ n →
    ∃ L R : ℕ → Finset (List (Fin q)),
      IsFimmelPartitionSeq n L R ∧
      IsMaximumNonOverlappingCode n (fimmelCode n L R) ∧
      ∀ i : ℕ, n / (q + 1) + 1 < i → R i = ∅

lemma stanovnikMoskonMrazConjecture1_def :
    StanovnikMoskonMrazConjecture1 =
      (∀ q n : ℕ, 2 ≤ q → 3 ≤ n →
        ∃ L R : ℕ → Finset (List (Fin q)),
          IsFimmelPartitionSeq n L R ∧
          IsMaximumNonOverlappingCode n (fimmelCode n L R) ∧
          ∀ i : ℕ, n / (q + 1) + 1 < i → R i = ∅) := by rfl

/-- Remark 3 (`lines 1144–1146`): if Conjecture 1 holds, then Blackburn's conjecture
(`List.BlackburnNonOverlappingConjectureAt q n`, with `k = n - 1` and `S = I^{n-1}`) holds for
all `q ≥ n` (`n ≥ 3`). -/
theorem blackburnConjecture_of_conjecture1 (hconj : StanovnikMoskonMrazConjecture1)
    {q n : ℕ} (hn : 3 ≤ n) (hqn : n ≤ q) :
    BlackburnNonOverlappingConjectureAt q n := by
  obtain ⟨L, R, hLR, hmax, hR_empty⟩ := hconj q n (by omega) hn
  have hdiv0 : n / (q + 1) = 0 := Nat.div_eq_of_lt (by omega)
  have hR_all : ∀ i, 1 < i → R i = ∅ := fun i hi ↦ hR_empty i (by omega)
  let I : Finset (Fin q) := Finset.univ.filter fun a ↦ [a] ∈ R 1
  let J : Finset (Fin q) := Finset.univ.filter fun a ↦ [a] ∈ L 1
  have hI_mem : ∀ a : Fin q, a ∈ I ↔ [a] ∈ R 1 := by simp [I]
  have hJ_mem : ∀ a : Fin q, a ∈ J ↔ [a] ∈ L 1 := by simp [J]
  have hunion : I ∪ J = Finset.univ := by
    ext a
    simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hmem : [a] ∈ L 1 ∪ R 1 := by
      rw [hLR.2.1.1, List.mem_wordsOfLength]; rfl
    exact (Finset.mem_union.mp hmem).symm
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro a haI haJ
    exact Finset.disjoint_left.mp hLR.2.1.2.1 ((hJ_mem a).mp haJ) ((hI_mem a).mp haI)
  have hL1_len : ∀ x ∈ L 1, x.length = 1 :=
    fun x hx ↦ length_eq_of_mem_left hLR le_rfl (by omega) hx
  have hR1_len : ∀ x ∈ R 1, x.length = 1 :=
    fun x hx ↦ length_eq_of_mem_right hLR le_rfl (by omega) hx
  have hI_image : I.image (fun a ↦ [a]) = R 1 := by
    ext w
    simp only [Finset.mem_image, hI_mem]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hw
      have hwlen := hR1_len w hw
      cases w with
      | nil => simp at hwlen
      | cons a xs =>
        simp only [List.length_cons] at hwlen
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxs
        exact ⟨a, hw, rfl⟩
  have hJ_image : J.image (fun a ↦ [a]) = L 1 := by
    ext w
    simp only [Finset.mem_image, hJ_mem]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hw
      have hwlen := hL1_len w hw
      cases w with
      | nil => simp at hwlen
      | cons a xs =>
        simp only [List.length_cons] at hwlen
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxs
        exact ⟨a, hw, rfl⟩
  have hI_ne : I.Nonempty := by
    obtain ⟨w, hw⟩ := hLR.2.1.2.2.2
    rw [← hI_image, Finset.mem_image] at hw
    rcases hw with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  have hJ_ne : J.Nonempty := by
    obtain ⟨w, hw⟩ := hLR.2.1.2.2.1
    rw [← hJ_image, Finset.mem_image] at hw
    rcases hw with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  have hL_form : ∀ i, 2 ≤ i → i ≤ n - 1 →
      L i = wordConcat (L 1) (wordSetPow (R 1) (i - 1)) := by
    intro i hi2 hin
    induction i, hi2 using Nat.le_induction with
    | base =>
      have h2 := hLR.2.2 2 (Finset.mem_Icc.mpr ⟨le_rfl, hin⟩)
      have hI2 : Finset.Icc 1 (2 - 1) = {1} := by decide
      simp only [hI2, Finset.singleton_biUnion, hR_all 2 (by decide), Finset.union_empty,
        Nat.reduceSubDiff] at h2
      rw [h2.1, show 2 - 1 = 1 by decide]
      ext w
      simp only [wordSetPow_succ, wordSetPow_zero, mem_wordConcat_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, b ++ [], ⟨b, hb, [], rfl, rfl⟩, by simp⟩
      · rintro ⟨a, ha, _, ⟨b, hb, _, rfl, rfl⟩, rfl⟩
        exact ⟨a, ha, b, hb, by simp⟩
    | succ m hm2 ih =>
      have hm_eq := ih (by omega)
      have hm1 := hLR.2.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
      rw [hR_all (m + 1) (by omega), Finset.union_empty] at hm1
      rw [hm1.1]
      have hstep : (Finset.Icc 1 (m + 1 - 1)).biUnion
          (fun j ↦ wordConcat (L j) (R (m + 1 - j))) = wordConcat (L m) (R 1) := by
        have hI : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hI, Finset.biUnion_insert, Nat.add_sub_cancel_left]
        have hemp : (Finset.Icc 1 (m - 1)).biUnion
            (fun j ↦ wordConcat (L j) (R (m + 1 - j))) = ∅ := by
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.notMem_empty, iff_false,
            not_exists, not_and]
          rintro j ⟨hj1, hjm⟩ hw
          rw [hR_all (m + 1 - j) (by omega), wordConcat_empty_right] at hw
          simp at hw
        rw [hemp, Finset.union_empty]
      rw [hstep, hm_eq, show m + 1 - 1 = (m - 1) + 1 by omega, wordConcat_assoc,
        wordConcat_wordSetPow_self]
  have hfimmel_eq : fimmelCode n L R = wordConcat (L 1) (wordSetPow (R 1) (n - 1)) := by
    have hI_idx : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [fimmelCode_def, hI_idx, Finset.biUnion_insert, show n - (n - 1) = 1 by omega]
    have hemp : (Finset.Icc 1 (n - 2)).biUnion (fun i ↦ wordConcat (L i) (R (n - i))) = ∅ := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      rintro i ⟨hi1, hin2⟩ hw
      rw [hR_all (n - i) (by omega), wordConcat_empty_right] at hw
      simp at hw
    rw [hemp, Finset.union_empty, hL_form (n - 1) (by omega) le_rfl, wordConcat_assoc,
      wordConcat_wordSetPow_self, show n - 1 - 1 + 1 = n - 1 by omega]
  set C_bb := blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1))
  have hbb_no : IsNonOverlappingCode n C_bb := by
    refine isNonOverlappingCode_blackburnCode (by omega : 1 ≤ n - 1) hdisj fun s hs ↦ ?_
    exact (mem_wordSetPow_singleton_image_iff I (n - 1) s).mp hs
  have hcard_fimmel : (fimmelCode n L R).card = J.card * I.card ^ (n - 1) := by
    rw [hfimmel_eq, card_wordConcat_of_length_eq hL1_len, card_wordSetPow_of_length_eq hR1_len,
      ← hJ_image, ← hI_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1)]
  have hcard_eq : C_bb.card = maxNonOverlappingSize q n := by
    rw [card_blackburnCode_top (by omega : 2 ≤ n) I J, ← hcard_fimmel,
      ← (isMaximumNonOverlappingCode_iff_card_eq hmax.1).mp hmax]
  refine ⟨I, J, hunion, hdisj, hI_ne, hJ_ne, ?_⟩
  exact (isMaximumNonOverlappingCode_iff_card_eq hbb_no).mpr hcard_eq

/-- Full Remark 3 implication (`lines 1144–1146`): Conjecture 1 implies
`List.BlackburnNonOverlappingConjecture` (taking threshold `q₀ = n`). -/
theorem blackburnNonOverlappingConjecture_of_conjecture1
    (hconj : StanovnikMoskonMrazConjecture1) :
    BlackburnNonOverlappingConjecture :=
  fun n hn ↦ ⟨n, fun _ hqn ↦ blackburnConjecture_of_conjecture1 hconj hn hqn⟩

end BlackburnWangAndConjecture1

end Papers.arxiv_2307_12593
