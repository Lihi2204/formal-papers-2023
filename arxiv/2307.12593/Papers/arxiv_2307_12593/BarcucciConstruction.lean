module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.MotzkinWords

import Mathlib.Tactic.IntervalCases

/-!
# Maximality and Literal-Formula Counterexamples for Barcucci et al.'s Code

This module formalizes the maximality of Barcucci et al.'s `CBFS` non-overlapping code
(`Construction 5`, `lines 216–222`) for alphabet size `q ≥ 3`
(`c ≥ 1`) and codeword length `n ≥ 2`, together with the `q`-ary transport `cbfsCode` and formal
counterexamples to the literal printed formula and `q = 2` boundary (`README.md`).

## Main declarations

- `isMaximalNonOverlappingCode_barcucciCode`: maximality of `barcucciCode c n` for `1 ≤ c`,
  `2 ≤ n`.
- `not_isMaximalNonOverlappingCode_barcucciCode_zero_seven`: sharpness counterexample at `q = 2`,
  `n = 7`.
- `cbfsCode`, `card_cbfsCode`, `isNonOverlappingCode_cbfsCode`,
  `isMaximalNonOverlappingCode_cbfsCode`, `not_isMaximalNonOverlappingCode_cbfsCode_two_seven`:
  `Fin q`-indexed wrapper and properties.
- `barcucciCodeLiteralA`, `barcucciCodeLiteralB`, `barcucciCodeLiteralC`, `barcucciCodeLiteral`,
  `not_isNonOverlappingCode_barcucciCodeLiteral_zero_six`,
  `not_isNonOverlappingCode_barcucciCodeLiteral_one_five`: counterexamples to the literal printed
  formula in `main.tex` (`lines 218–221`).

## Source correspondence

- `main.tex`:
  - Construction 5 (`lines 216–222`) —
    `isMaximalNonOverlappingCode_barcucciCode`, `cbfsCode`, `isNonOverlappingCode_cbfsCode`,
    `isMaximalNonOverlappingCode_cbfsCode`.

## Formalization notes

- Construction 5 (`\label{construction:barcucci}`, `lines 218–221`) omits the `0 ≤ i ≤ n / 2` /
  `0 ≤ i < n / 2` / `(n + 1) / 2 ≤ j` bounds from Barcucci et al. (2016), prints a variable typo
  `β ∈ \mathcal{M}_{q-2}(i)` in `B_q(n)`, and omits `q ≥ 3` (`not_isMaximalNonOverlappingCode_*`,
  `not_isNonOverlappingCode_barcucciCodeLiteral_*`).
-/

public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode wordConcat wordConcat_def mem_wordConcat_iff
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq
  mapCodeEquiv mapCodeEquiv_def card_mapCodeEquiv isNonOverlappingCode_mapCodeEquiv_iff)

section BarcucciMaximalityAndCounterexamples

/-- Construction 5 (`\label{construction:barcucci}`, Barcucci et al. 2016): for every positive
horizontal color count `1 ≤ c` (alphabet size `q = c + 2 ≥ 3`) and codeword length `2 ≤ n`,
`barcucciCode c n` is a maximal non-overlapping code of length `n`. -/
theorem isMaximalNonOverlappingCode_barcucciCode {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    IsMaximalNonOverlappingCode n (barcucciCode c n) := by
  rw [isMaximalNonOverlappingCode_iff_forall_insert]
  refine ⟨isNonOverlappingCode_barcucciCode hn, fun w hw_len hw_not ⟨hww, hwc⟩ ↦ ?_⟩
  let two : Fin (c + 2) := ⟨2, by omega⟩
  have h20 : two ≠ 0 := by intro h; have := congrArg Fin.val h; simp [two] at this
  have h21 : two ≠ 1 := by intro h; have := congrArg Fin.val h; simp [two] at this
  have h10 := one_ne_zero_fin c
  have hoverlap_A_suf : ∀ {r₁ j₀ : ℕ} {p₀ δ₀ : List (Fin (c + 2))},
      (n + 1) / 2 ≤ j₀ → r₁ + j₀ < n → p₀ ∈ motzkinWords c r₁ →
      δ₀ ∈ elevatedMotzkinWords c j₀ → w.take (r₁ + j₀) = p₀ ++ δ₀ → False := by
    intro r₁ j₀ p₀ δ₀ hj₀ hm_lt hp₀ hδ₀ htake_eq
    have hj₀2 := (mem_elevatedMotzkinWords_iff.mp hδ₀).1
    set m := r₁ + j₀
    let α_u := List.replicate (n - m) two ++ p₀
    have hα_u : α_u ∈ motzkinWords c (n - j₀) := by
      have := motzkinWords_append (replicate_mem_motzkinWords h20 h21 (n - m)) hp₀
      rwa [show n - m + r₁ = n - j₀ by omega] at this
    have hno_sub : α_u ++ δ₀ ∉
        wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2)) := by
      intro hmem
      rcases mem_wordConcat_iff.mp hmem with ⟨d₁, hd₁, _, _, heq⟩
      rcases mem_elevatedMotzkinWords_iff.mp hd₁ with ⟨_, _, _, rfl⟩
      have hget := congrArg (fun l ↦ l[0]?) heq
      dsimp only [α_u] at hget
      conv_rhs at hget =>
        rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_replicate]; omega),
          List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      conv_lhs at hget => simp only [List.cons_append, List.getElem?_cons_zero]
      exact h21 (Option.some.inj hget.symm)
    have hu : α_u ++ δ₀ ∈ barcucciCode c n := by
      rw [barcucciCode_def, barcucciCodeA_def]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨n - j₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          mem_wordConcat_iff.mpr ⟨α_u, hα_u, δ₀, by rwa [show n - (n - j₀) = j₀ by omega],
            rfl⟩⟩, hno_sub⟩))
    have hdrop_u : (α_u ++ δ₀).drop ((α_u ++ δ₀).length - m) = p₀ ++ δ₀ := by
      dsimp only [α_u]
      rw [barcucciCode_length_eq hn hu, List.append_assoc,
        List.drop_left' (List.length_replicate (n := n - m) (a := two))]
    exact (hwc _ hu m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2 (hdrop_u.trans htake_eq.symm)
  have hoverlap_A_pref : ∀ {m : ℕ} {β : List (Fin (c + 2))},
      m < (n + 1) / 2 → β ∈ elevatedMotzkinWords c m → w.drop (n - m) = β → False := by
    intro m β hm_lt hβ hdrop_eq
    have hm2 := (mem_elevatedMotzkinWords_iff.mp hβ).1
    let δ_u : List (Fin (c + 2)) := 1 :: List.replicate (n - m - 2) two ++ [0]
    have hδ_u : δ_u ∈ elevatedMotzkinWords c (n - m) :=
      mem_elevatedMotzkinWords_iff.mpr ⟨by omega, _,
        replicate_mem_motzkinWords h20 h21 (n - m - 2), rfl⟩
    have hno_sub : β ++ δ_u ∉
        wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2)) := by
      intro hmem
      rcases mem_wordConcat_iff.mp hmem with ⟨d₁, hd₁, d₂, hd₂, heq⟩
      have hd₁_len := length_of_mem_elevatedMotzkinWords hd₁
      have hd₂_len := length_of_mem_elevatedMotzkinWords hd₂
      have hβ_len := length_of_mem_elevatedMotzkinWords hβ
      have hδ_len := length_of_mem_elevatedMotzkinWords hδ_u
      have heven : 2 * (n / 2) = n := by
        have := congrArg List.length heq
        rw [List.length_append, List.length_append, hd₁_len, hd₂_len, hβ_len, hδ_len] at this
        omega
      have htake_eq := congrArg (fun l ↦ motzkinHeight (l.take (n / 2))) heq
      rw [← hd₁_len, List.take_left, motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hd₁,
        hd₁_len, List.take_append, List.take_of_length_le (by omega), hβ_len,
        motzkinHeight_append, motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hβ, zero_add]
        at htake_eq
      have hpos := motzkinHeight_take_pos_of_mem_elevatedMotzkinWords hδ_u
        (by omega : 1 ≤ n / 2 - m) (by omega : n / 2 - m < n - m)
      omega
    have hu : β ++ δ_u ∈ barcucciCode c n := by
      rw [barcucciCode_def, barcucciCodeA_def]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          mem_wordConcat_iff.mpr ⟨β, mem_motzkinWords_of_mem_elevated hβ, δ_u, hδ_u, rfl⟩⟩,
          hno_sub⟩))
    have htake_u : (β ++ δ_u).take m = β := by
      rw [← length_of_mem_elevatedMotzkinWords hβ, List.take_left]
    rw [← hw_len] at hdrop_eq
    exact (hwc _ hu m (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1 (hdrop_eq.trans htake_u.symm)
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  set γ := w.dropLast
  set last := w.getLast hwne
  have hw_split : w = γ ++ [last] := (List.dropLast_append_getLast hwne).symm
  have hγ_len : γ.length = n - 1 := by simp [γ, List.length_dropLast, hw_len]
  have hlast_drop : w.drop (w.length - 1) = [last] := by
    rw [hw_len, hw_split, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hlast0 : last = 0 := by
    by_contra hne0
    by_cases hlast1 : last = 1
    · let u₁ : List (Fin (c + 2)) := 1 :: List.replicate (n - 2) two ++ [0]
      have hu₁_el : u₁ ∈ elevatedMotzkinWords c n :=
        mem_elevatedMotzkinWords_iff.mpr ⟨hn, _, replicate_mem_motzkinWords h20 h21 (n - 2), rfl⟩
      have hno_sub : u₁ ∉
          wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2)) := by
        intro hmem
        rcases mem_wordConcat_iff.mp hmem with ⟨d₁, hd₁, d₂, hd₂, heq⟩
        rcases mem_elevatedMotzkinWords_iff.mp hd₁ with ⟨_, μ₁, _, rfl⟩
        rcases mem_elevatedMotzkinWords_iff.mp hd₂ with ⟨_, μ₂, _, rfl⟩
        have hc_ge : 2 ≤ ((1 :: μ₁ ++ [0]) ++ (1 :: μ₂ ++ [0])).count (1 : Fin (c + 2)) := by
          rw [List.count_append, List.cons_append, List.count_cons_self,
            List.cons_append, List.count_cons_self]
          omega
        have hc_eq : u₁.count (1 : Fin (c + 2)) = 1 := by
          dsimp only [u₁]
          rw [List.cons_append, List.count_cons_self, List.count_append, List.count_replicate,
            List.count_singleton]
          simp [beq_iff_eq, h21, h10.symm]
        rw [heq, hc_eq] at hc_ge
        omega
      have hu₁ : u₁ ∈ barcucciCode c n := by
        rw [barcucciCode_def, barcucciCodeA_def]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            mem_wordConcat_iff.mpr ⟨[], mem_motzkinWords_iff.mpr ⟨rfl, rfl, fun _ ↦ by simp⟩,
              u₁, by simpa using hu₁_el, rfl⟩⟩, hno_sub⟩))
      have hlast_eq : w.drop (w.length - 1) = [1] := by rw [hlast_drop, hlast1]
      exact (hwc u₁ hu₁ 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1 (hlast_eq.trans rfl)
    · let u_a := List.replicate (n - 1) last ++ [0]
      have hno_elev : ∀ δ ∈ (Finset.Ico ((n + 1) / 2) n).biUnion (elevatedMotzkinWords c),
          ¬ (δ <:+: List.replicate (n - 1) last) := by
        intro δ hδ hinf
        rcases Finset.mem_biUnion.mp hδ with ⟨j, _, hδj⟩
        rcases mem_elevatedMotzkinWords_iff.mp hδj with ⟨_, _, _, rfl⟩
        have hmem1 : (1 : Fin (c + 2)) ∈ List.replicate (n - 1) last :=
          hinf.subset List.mem_cons_self
        exact hlast1 (List.eq_of_mem_replicate hmem1).symm
      have hu_a : u_a ∈ barcucciCode c n := by
        rw [barcucciCode_def]
        refine Finset.mem_union_right _ ?_
        rw [barcucciCodeC_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ n) h)]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨replicate_mem_motzkinWords hne0 hlast1 (n - 1), hno_elev⟩, rfl⟩
      have htake_ua : u_a.take 1 = [last] := by
        dsimp only [u_a]
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
          Nat.min_eq_left (by omega)]; rfl
      exact (hwc u_a hu_a 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
        (hlast_drop.trans htake_ua.symm)
  have hlast_drop0 : w.drop (w.length - 1) = [0] := by rw [hlast_drop, hlast0]
  have hw_split0 : w = γ ++ [0] := by rwa [hlast0] at hw_split
  have hpref_nonneg : ∀ k < n, 0 ≤ motzkinHeight (w.take k) := by
    intro k hk_lt
    by_contra hneg; push Not at hneg
    let Sneg := (Finset.Ico 1 n).filter fun t ↦ motzkinHeight (w.take t) < 0
    have hkS : k ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by
      by_contra hk0; have hk0' : k = 0 := by omega
      subst hk0'; rw [motzkinHeight_def] at hneg; simp at hneg, hk_lt⟩, hneg⟩
    set k₀ := Sneg.min' ⟨k, hkS⟩
    rcases Finset.mem_filter.mp (Finset.min'_mem Sneg ⟨k, hkS⟩) with ⟨hk₀_Ico, hk₀_neg⟩
    change motzkinHeight (w.take k₀) < 0 at hk₀_neg
    rcases Finset.mem_Ico.mp hk₀_Ico with ⟨hk₀_ge1, hk₀_lt⟩
    have hprev_nonneg : ∀ t < k₀, 0 ≤ motzkinHeight (w.take t) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; rw [motzkinHeight_def]; simp
      · by_contra hlt; push Not at hlt
        have := Finset.min'_le Sneg t
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt⟩)
        omega
    have hstep : w.take k₀ = w.take (k₀ - 1) ++ [w[k₀ - 1]'(by omega)] := by
      conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hstep_h := congrArg motzkinHeight hstep
    rw [motzkinHeight_append] at hstep_h
    have hk₀1_nonneg := hprev_nonneg (k₀ - 1) (by omega)
    have hwk₀_zero : w[k₀ - 1]'(by omega) = 0 ∧ motzkinHeight (w.take (k₀ - 1)) = 0 := by
      have hsing := motzkinHeight_singleton (w[k₀ - 1]'(by omega))
      split_ifs at hsing with h1 h0 <;> first | exact ⟨h0, by omega⟩ | omega
    by_cases hk₀_eq1 : k₀ = 1
    · have hw0 : w[0]'(by omega) = 0 := by
        have hget : w[0]'(by omega) = w[k₀ - 1]'(by omega) := by congr 1; omega
        exact hget.trans hwk₀_zero.1
      have htake1 : w.take 1 = [0] := by
        cases w with
        | nil => rw [List.length_nil] at hw_len; omega
        | cons a t =>
          simp only [List.getElem_cons_zero] at hw0
          simp [hw0]
      exact (hww 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).1 (hlast_drop0.trans htake1.symm)
    · set μ := w.take (k₀ - 1)
      have hμ_mem : μ ∈ motzkinWords c (k₀ - 1) :=
        mem_motzkinWords_iff_height.mpr ⟨List.length_take_of_le (by omega), hwk₀_zero.2,
          fun t ↦ by
            by_cases ht : t ≤ k₀ - 1
            · rw [List.take_take, Nat.min_eq_left ht]; exact hprev_nonneg t (by omega)
            · rw [List.take_of_length_le (by simp [μ]; omega)]
              exact le_of_eq hwk₀_zero.2.symm⟩
      let elev := (Finset.Ico ((n + 1) / 2) n).biUnion (elevatedMotzkinWords c)
      by_cases hex : ∃ δ ∈ elev, δ <:+: μ
      · rcases hex with ⟨δ, hδ_el, hinf⟩
        rcases Finset.mem_biUnion.mp hδ_el with ⟨j, hj_Ico, hδj⟩
        rcases motzkin_excursion_of_infix hμ_mem hδj hinf with
          ⟨r₁, j₀, hj_le, hrj_le, hp₀, hδ₀, htake_μ⟩
        have htake_w : w.take (r₁ + j₀) = μ.take r₁ ++ (μ.drop r₁).take j₀ := by
          rw [← htake_μ, List.take_take, Nat.min_eq_left hrj_le]
        exact hoverlap_A_suf (by have := (Finset.mem_Ico.mp hj_Ico).1; omega) (by omega)
          hp₀ hδ₀ htake_w
      · push Not at hex
        let γ_u := List.replicate (n - k₀) two ++ μ
        have hγ_u : γ_u ∈ motzkinWords c (n - 1) := by
          have := motzkinWords_append (replicate_mem_motzkinWords h20 h21 (n - k₀)) hμ_mem
          rwa [show n - k₀ + (k₀ - 1) = n - 1 by omega] at this
        have hγ_no : ∀ δ ∈ elev, ¬ (δ <:+: γ_u) := by
          intro δ hδ hinf
          rcases Finset.mem_biUnion.mp hδ with ⟨j, _, hδj⟩
          rcases mem_elevatedMotzkinWords_iff.mp hδj with ⟨_, d, _, hd_eq⟩
          rcases hinf with ⟨l₁, l₂, hl⟩
          by_cases hl₁ : l₁.length < n - k₀
          · have hget := congrArg (fun l ↦ l[l₁.length]?) hl
            dsimp only [γ_u] at hget
            conv_lhs at hget =>
              rw [← hd_eq, List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self]
              simp only [List.cons_append, List.getElem?_cons_zero]
            conv_rhs at hget =>
              rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
                List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd hl₁ h)]
            exact h21 (Option.some.inj hget.symm)
          · have hdrop := congrArg (List.drop (n - k₀)) hl
            dsimp only [γ_u] at hdrop
            rw [List.append_assoc, List.drop_append_of_le_length (by omega),
              List.drop_left' (List.length_replicate (n := n - k₀) (a := two)),
              ← List.append_assoc] at hdrop
            exact hex δ hδ ⟨l₁.drop (n - k₀), l₂, hdrop⟩
        have hu : γ_u ++ [0] ∈ barcucciCode c n := by
          rw [barcucciCode_def]
          refine Finset.mem_union_right _ ?_
          rw [barcucciCodeC_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ n) h)]
          exact Finset.mem_image.mpr ⟨γ_u, Finset.mem_filter.mpr ⟨hγ_u, hγ_no⟩, rfl⟩
        have hdrop_u : (γ_u ++ [0]).drop ((γ_u ++ [0]).length - k₀) = w.take k₀ := by
          dsimp only [γ_u]
          rw [barcucciCode_length_eq hn hu, List.append_assoc,
            List.drop_left' (List.length_replicate (n := n - k₀) (a := two)), hstep, hwk₀_zero.1]
        exact (hwc _ hu k₀ (Finset.mem_Ico.mpr ⟨by omega, by rw [hw_len]; exact hk₀_lt⟩)).2
          hdrop_u
  have hH_nonneg : 0 ≤ motzkinHeight γ := by
    have h := hpref_nonneg (n - 1) (by omega)
    rwa [hw_split0, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)] at h
  have h0_val : motzkinHeight ([0] : List (Fin (c + 2))) = -1 := by
    rw [motzkinHeight_singleton]; simp [h10.symm]
  have hw_height : motzkinHeight w = motzkinHeight γ - 1 := by
    rw [hw_split0, motzkinHeight_append, h0_val]; omega
  by_cases hH0 : motzkinHeight γ = 0
  · have hγ_mem : γ ∈ motzkinWords c (n - 1) :=
      mem_motzkinWords_iff_height.mpr ⟨hγ_len, hH0, fun t ↦ by
        by_cases ht : t ≤ n - 1
        · have h := hpref_nonneg t (by omega)
          rwa [hw_split0, List.take_append_of_le_length (by omega)] at h
        · rw [List.take_of_length_le (by omega), hH0]⟩
    let elev := (Finset.Ico ((n + 1) / 2) n).biUnion (elevatedMotzkinWords c)
    by_cases hex : ∃ δ ∈ elev, δ <:+: γ
    · rcases hex with ⟨δ, hδ_el, hinf⟩
      rcases Finset.mem_biUnion.mp hδ_el with ⟨j, hj_Ico, hδj⟩
      rcases motzkin_excursion_of_infix hγ_mem hδj hinf with
        ⟨r₁, j₀, hj_le, hrj_le, hp₀, hδ₀, htake_γ⟩
      have htake_w : w.take (r₁ + j₀) = γ.take r₁ ++ (γ.drop r₁).take j₀ := by
        rw [hw_split0, List.take_append_of_le_length (by omega), htake_γ]
      exact hoverlap_A_suf (by have := (Finset.mem_Ico.mp hj_Ico).1; omega) (by omega)
        hp₀ hδ₀ htake_w
    · push Not at hex
      apply hw_not; rw [hw_split0, barcucciCode_def]; refine Finset.mem_union_right _ ?_
      rw [barcucciCodeC_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ n) h)]
      exact Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ_mem, hex⟩, rfl⟩
  · have hwp_all : ∀ k, 0 ≤ motzkinHeight (w.take k) := fun k ↦ by
      by_cases hk : k < n
      · exact hpref_nonneg k hk
      · rw [List.take_of_length_le (by omega)]; omega
    by_cases hH1 : motzkinHeight γ = 1
    · have hw_motz : w ∈ motzkinWords c n :=
        mem_motzkinWords_iff_height.mpr ⟨hw_len, by omega, hwp_all⟩
      rcases motzkin_split_last hn hw_motz hw_split0 with ⟨i, hm2, hα, hβ⟩
      by_cases hi_le : i ≤ n / 2
      · by_cases hsub : w ∈
            wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2))
        · rcases mem_wordConcat_iff.mp hsub with ⟨d₁, hd₁, d₂, hd₂, heq⟩
          have hd₁_len := length_of_mem_elevatedMotzkinWords hd₁
          have hd₂_len := length_of_mem_elevatedMotzkinWords hd₂
          have heven : 2 * (n / 2) = n := by
            have := congrArg List.length heq
            rw [hw_len, List.length_append, hd₁_len, hd₂_len] at this; omega
          have htake_d₁ : w.take (0 + n / 2) = ([] : List (Fin (c + 2))) ++ d₁ := by
            rw [Nat.zero_add, List.nil_append, ← heq, ← hd₁_len, List.take_left]
          exact hoverlap_A_suf (r₁ := 0) (j₀ := n / 2) (by omega) (by omega)
            (mem_motzkinWords_iff.mpr ⟨rfl, rfl, fun _ ↦ by simp⟩) hd₁ htake_d₁
        · apply hw_not
          have hw_eq : w.take i ++ w.drop i = w := List.take_append_drop i w
          rw [← hw_eq, barcucciCode_def, barcucciCodeA_def]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              mem_wordConcat_iff.mpr ⟨w.take i, hα, w.drop i, hβ, rfl⟩⟩,
              by rwa [hw_eq]⟩))
      · exact hoverlap_A_pref (m := n - i) (by omega) hβ
          (by rw [show n - (n - i) = i by omega])
    · rcases pos_height_drop_motzkin hn hw_len hw_split0 (by omega) with
        ⟨p, hp2, hdrop_p, hv_mem, hv_end⟩
      have hnp2 : 2 ≤ n - p - 1 := by
        by_contra hlt; push Not at hlt
        have hlen1 : n - p - 1 = 1 := by omega
        have hγ_drop : (γ.drop (p + 1)).length = 0 := by simp [hγ_len]; omega
        rw [List.length_eq_zero_iff.mp hγ_drop, List.nil_append] at hv_end
        have hh := (mem_motzkinWords_iff_height.mp hv_mem).2.1
        rw [hv_end, h0_val] at hh
        omega
      rcases motzkin_split_last hnp2 hv_mem hv_end with ⟨i, hm2, hα, hβ⟩
      set m := n - p - 1 - i
      have hv_split : w.drop (p + 1) = (w.drop (p + 1)).take i ++ (w.drop (p + 1)).drop i :=
        (List.take_append_drop i _).symm
      by_cases hm_lt : m < (n + 1) / 2
      · have hdrop_m : w.drop (n - m) = (w.drop (p + 1)).drop i := by
          rw [List.drop_drop, show p + 1 + i = n - m by omega]
        exact hoverlap_A_pref hm_lt hβ hdrop_m
      · by_cases hp0 : p = 0
        · subst hp0
          apply hw_not
          have hw0 : w = w.drop 0 := rfl
          rw [hw0, hdrop_p, hv_split, barcucciCode_def, barcucciCodeB_def]
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              Finset.mem_image.mpr ⟨_, mem_wordConcat_iff.mpr ⟨_, hα, _, ?_, rfl⟩, rfl⟩⟩))
          convert hβ using 2
          omega
        · set α₀ := (w.drop (p + 1)).take i
          set β₀ := (w.drop (p + 1)).drop i
          let μ_u := (α₀ ++ β₀) ++ List.replicate (p - 1) two
          have hμ_u : μ_u ∈ motzkinWords c (n - 2) := by
            have := motzkinWords_append
              (motzkinWords_append hα (mem_motzkinWords_of_mem_elevated hβ))
              (replicate_mem_motzkinWords h20 h21 (p - 1))
            rwa [show i + m + (p - 1) = n - 2 by omega] at this
          let u₆ : List (Fin (c + 2)) := 1 :: μ_u ++ [0]
          have hu₆_el : u₆ ∈ elevatedMotzkinWords c n :=
            mem_elevatedMotzkinWords_iff.mpr ⟨hn, μ_u, hμ_u, rfl⟩
          have hno_sub : u₆ ∉
              wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2)) := by
            intro hmem
            rcases mem_wordConcat_iff.mp hmem with ⟨d₁, hd₁, d₂, hd₂, heq⟩
            have hd₁_len := length_of_mem_elevatedMotzkinWords hd₁
            have hd₂_len := length_of_mem_elevatedMotzkinWords hd₂
            have heven : 2 * (n / 2) = n := by
              have := congrArg List.length heq
              rw [length_of_mem_elevatedMotzkinWords hu₆_el, List.length_append, hd₁_len,
                hd₂_len] at this; omega
            have hα_len : α₀.length = i := (mem_motzkinWords_iff.mp hα).1
            have hβ_len : β₀.length = m := length_of_mem_elevatedMotzkinWords hβ
            have htake_eq := congrArg (fun l ↦ motzkinHeight (l.take (n / 2))) heq
            rw [← hd₁_len, List.take_left,
              motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hd₁, hd₁_len] at htake_eq
            have h1_val : motzkinHeight ([1] : List (Fin (c + 2))) = 1 := by
              rw [motzkinHeight_singleton]; simp
            have hu₆_take : u₆.take (n / 2) = [1] ++ α₀ ++ β₀.take (n / 2 - 1 - i) := by
              rw [show n / 2 = (n / 2 - 1) + 1 by omega]
              change 1 :: (μ_u ++ [0]).take (n / 2 - 1) = _
              dsimp only [μ_u]
              rw [List.take_append_of_le_length (by simp [hα_len, hβ_len]; omega),
                List.take_append_of_le_length (by simp [hα_len, hβ_len]; omega),
                List.take_append, List.take_of_length_le (by omega), hα_len]
              rfl
            rw [hu₆_take, motzkinHeight_append, motzkinHeight_append, h1_val,
              (mem_motzkinWords_iff_height.mp hα).2.1, add_zero] at htake_eq
            have hpos := motzkinHeight_take_pos_of_mem_elevatedMotzkinWords hβ
              (by omega : 1 ≤ n / 2 - 1 - i) (by omega : n / 2 - 1 - i < m)
            omega
          have hu₆ : u₆ ∈ barcucciCode c n := by
            rw [barcucciCode_def, barcucciCodeA_def]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                mem_wordConcat_iff.mpr ⟨[], mem_motzkinWords_iff.mpr ⟨rfl, rfl, fun _ ↦ by simp⟩,
                  u₆, by simpa using hu₆_el, rfl⟩⟩, hno_sub⟩))
          have htake_u₆ : u₆.take (n - p) = 1 :: (α₀ ++ β₀) := by
            rw [show n - p = (n - p - 1) + 1 by omega]
            change 1 :: (μ_u ++ [0]).take (n - p - 1) = _
            have hαβ_len : (α₀ ++ β₀).length = n - p - 1 := by
              rw [List.length_append, (mem_motzkinWords_iff.mp hα).1,
                length_of_mem_elevatedMotzkinWords hβ]; omega
            dsimp only [μ_u]
            rw [List.append_assoc, ← hαβ_len, List.take_left]
          have hdrop_w : w.drop (w.length - (n - p)) = 1 :: (α₀ ++ β₀) := by
            rw [hw_len, show n - (n - p) = p by omega, hdrop_p, hv_split]
          exact (hwc u₆ hu₆ (n - p) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            (hdrop_w.trans htake_u₆.symm)

private lemma not_isMaximal_barcucciCode_seven {c : ℕ} (hc : c = 0) :
    ¬ IsMaximalNonOverlappingCode 7 (barcucciCode c 7) := by
  rw [isMaximalNonOverlappingCode_iff_forall_insert]
  push Not
  intro _
  subst hc
  have h10 := one_ne_zero_fin 0
  have htwo_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    rcases x with ⟨_ | _ | _, hx⟩
    · left; rfl
    · right; rfl
    · omega
  have hcount_sum : ∀ l : List (Fin 2), l.count 0 + l.count 1 = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rcases htwo_cases x with rfl | rfl <;> simp <;> omega
  have hmotz_even : ∀ {m : ℕ} {v : List (Fin 2)}, v ∈ motzkinWords 0 m →
      m % 2 = 0 ∧ v.count 1 = m / 2 ∧ v.count 0 = m / 2 := by
    intro m v hv
    rcases mem_motzkinWords_iff.mp hv with ⟨hvl, hvc, _⟩
    have hsum := hcount_sum v; omega
  have hA_empty : ∀ u, u ∉ barcucciCodeA 0 7 := by
    intro u hu
    rw [barcucciCodeA_def] at hu
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Ico,
      mem_wordConcat_iff] at hu
    rcases hu.1 with ⟨i, _, α, hα, β, hβ, _⟩
    rcases mem_elevatedMotzkinWords_iff.mp hβ with ⟨_, μ, hμ, _⟩
    have := (hmotz_even hα).1; have := (hmotz_even hμ).1; omega
  let w : List (Fin 2) := [1, 0, 1, 1, 1, 0, 0]
  have hw_len : w.length = 7 := rfl
  have h10_motz : ([1, 0] : List (Fin 2)) ∈ motzkinWords 0 2 := by
    refine mem_motzkinWords_iff.mpr ⟨rfl, by decide, fun i ↦ ?_⟩
    by_cases hi : i < 3
    · interval_cases i <;> decide
    · rw [List.take_of_length_le (by simp; omega)]; decide
  have h1100_el : ([1, 1, 0, 0] : List (Fin 2)) ∈ elevatedMotzkinWords 0 4 :=
    mem_elevatedMotzkinWords_iff.mpr ⟨by omega, [1, 0], h10_motz, rfl⟩
  have hw_not : w ∉ barcucciCode 0 7 := by
    intro hw
    rw [barcucciCode_def] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with (hwA | hwB) | hwC
    · exact hA_empty w hwA
    · rw [barcucciCodeB_def] at hwB
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
        mem_wordConcat_iff] at hwB
      rcases hwB with ⟨i, ⟨_, hi⟩, _, ⟨α, hα, β, hβ, rfl⟩, heq⟩
      have h1_val : motzkinHeight ([1] : List (Fin 2)) = 1 := by
        rw [motzkinHeight_singleton]; simp
      have hαβ := motzkinWords_append hα (mem_motzkinWords_of_mem_elevated hβ)
      have hge := (mem_motzkinWords_iff_height.mp hαβ).2.2 1
      have hpos : 0 < motzkinHeight (w.take 2) := by
        rw [← heq]; change 0 < motzkinHeight ([1] ++ (α ++ β).take 1)
        rw [motzkinHeight_append, h1_val]; omega
      rw [motzkinHeight_def] at hpos
      simp [w] at hpos
    · rw [barcucciCodeC_def, ite_eq_left_iff.mpr (by decide)] at hwC
      simp only [Finset.mem_image, Finset.mem_filter] at hwC
      rcases hwC with ⟨γ, ⟨hγ, _⟩, heq⟩
      have hh := congrArg motzkinHeight heq
      have h0_val : motzkinHeight ([0] : List (Fin 2)) = -1 := by
        rw [motzkinHeight_singleton]; simp
      rw [motzkinHeight_append, (mem_motzkinWords_iff_height.mp hγ).2.1, h0_val,
        motzkinHeight_def] at hh
      simp [w] at hh
  have hww : NonOverlappingWords w w := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    rw [hw_len] at hk2 ⊢
    interval_cases k <;> decide
  refine ⟨w, hw_len, hw_not, hww, fun u hu k hk ↦ ?_⟩
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
  rw [hw_len] at hk2 ⊢
  rw [barcucciCode_length_eq (by omega) hu]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rcases barcucciCode_prefix_prop (by omega) hu hk1 hk2 with ⟨hge, hno_suf⟩
    rw [← heq] at hge hno_suf
    interval_cases k
    · rw [motzkinHeight_def] at hge; simp [w] at hge
    · rw [motzkinHeight_def] at hge; simp [w] at hge
    · rw [motzkinHeight_def] at hge; simp [w] at hge
    · exact hno_suf (by rw [motzkinHeight_def]; simp [w]) 4 le_rfl
        [1, 1, 0, 0] h1100_el (List.suffix_refl _)
    · rw [barcucciCode_def] at hu
      simp only [Finset.mem_union] at hu
      rcases hu with (huA | huB) | huC
      · exact hA_empty u huA
      · rw [barcucciCodeB_def] at huB
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
          mem_wordConcat_iff] at huB
        rcases huB with ⟨i, ⟨_, hi⟩, _, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
        have hi_even := (hmotz_even hα).1
        have hi02 : i = 0 ∨ i = 2 := by omega
        rcases hi02 with rfl | rfl
        · rcases mem_motzkinWords_iff.mp hα with ⟨hαl, _, _⟩
          rw [List.length_eq_zero_iff.mp hαl, List.nil_append] at heq
          rcases mem_elevatedMotzkinWords_iff.mp hβ with ⟨_, μ, hμ, rfl⟩
          have hμl := (mem_motzkinWords_iff.mp hμ).1
          have hμp := (mem_motzkinWords_iff.mp hμ).2.2 3
          change [1, 1, 1, 0, 0] = 1 :: 1 :: (μ ++ [0]).take 3 at heq
          rw [List.take_append_of_le_length (by omega)] at heq
          have hμ3 : μ.take 3 = [1, 0, 0] := (List.cons.inj (List.cons.inj heq).2).2.symm
          rw [hμ3] at hμp; simp at hμp
        · have hα_len := (mem_motzkinWords_iff.mp hα).1
          have hα_c0 := (hmotz_even hα).2.2
          have ht3 := congrArg (List.take 3) heq
          rw [List.take_take, Nat.min_eq_left (by omega)] at ht3
          change [1, 1, 1] = 1 :: (α ++ β).take 2 at ht3
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht3
          have hα_eq : α = [1, 1] := (List.cons.inj ht3).2.symm
          rw [hα_eq] at hα_c0; simp at hα_c0
      · rw [barcucciCodeC_def, ite_eq_left_iff.mpr (by decide)] at huC
        simp only [Finset.mem_image, Finset.mem_filter] at huC
        rcases huC with ⟨γ, ⟨hγ, hγ_no⟩, rfl⟩
        have hγ_len := (mem_motzkinWords_iff.mp hγ).1
        rw [List.take_append_of_le_length (by omega)] at heq
        have hγ_split := (List.take_append_drop 5 γ).symm
        rw [← heq] at hγ_split
        have hd_len : (γ.drop 5).length = 1 := by simp [hγ_len]
        rcases hd : γ.drop 5 with _ | ⟨x, _ | _⟩
        · simp [hd] at hd_len
        · rw [hd] at hγ_split
          have hc1 := (hmotz_even hγ).2.1
          rw [hγ_split] at hc1
          rcases htwo_cases x with rfl | rfl
          · have h1100_motz := mem_motzkinWords_of_mem_elevated h1100_el
            have hγ_el : γ ∈ elevatedMotzkinWords 0 6 :=
              mem_elevatedMotzkinWords_iff.mpr ⟨by omega, [1, 1, 0, 0], h1100_motz,
                hγ_split.symm⟩
            exact hγ_no γ (Finset.mem_biUnion.mpr ⟨6, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              hγ_el⟩) (List.infix_refl γ)
          · simp [w] at hc1
        · simp [hd] at hd_len
    · have ht1 := congrArg (List.take 1) heq
      rw [List.take_take, Nat.min_eq_left (by omega)] at ht1
      have hge1 := (barcucciCode_prefix_prop (by omega) hu (k := 1) le_rfl (by omega)).1
      rw [← ht1, motzkinHeight_def] at hge1; simp [w] at hge1
  · rcases barcucciCode_suffix_prop (by omega) hu hk1 hk2 with ⟨hle, hsuf⟩
    rw [heq] at hle hsuf
    interval_cases k
    · rw [motzkinHeight_def] at hle; simp [w] at hle
    · rcases hsuf (by rw [motzkinHeight_def]; simp [w]) with
        ⟨j, hj4, δ, hδ, hδ_suf⟩
      have := hδ_suf.length_le
      rw [length_of_mem_elevatedMotzkinWords hδ] at this
      simp [w] at this; omega
    · rw [motzkinHeight_def] at hle; simp [w] at hle
    · rw [motzkinHeight_def] at hle; simp [w] at hle
    · rw [motzkinHeight_def] at hle; simp [w] at hle
    · rw [motzkinHeight_def] at hle; simp [w] at hle

/-- Sharpness of `1 ≤ c` (`3 ≤ q`) in Construction 5 (`main.tex` line 218): at `q = 2, n = 7`
(`c = 0`), `barcucciCode 0 7` is non-overlapping (of cardinality `4`) but not maximal, as
`[1, 0, 1, 1, 1, 0, 0]` can be adjoined. -/
theorem not_isMaximalNonOverlappingCode_barcucciCode_zero_seven :
    ¬ IsMaximalNonOverlappingCode 7 (barcucciCode 0 7) :=
  not_isMaximal_barcucciCode_seven rfl

private lemma mapCodeEquiv_symm_cancel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (X : Finset (List α)) :
    mapCodeEquiv e.symm (mapCodeEquiv e X) = X := by
  ext w
  simp only [mapCodeEquiv_def, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simpa [List.map_map] using hu
  · intro hw
    exact ⟨w.map e, ⟨w, hw, rfl⟩, by simp [List.map_map]⟩

private lemma isMaximalNonOverlappingCode_mapCodeEquiv {α β : Type*}
    [DecidableEq β] (e : α ≃ β) {n : ℕ} {X : Finset (List α)}
    (hX : IsMaximalNonOverlappingCode n X) :
    IsMaximalNonOverlappingCode n (mapCodeEquiv e X) := by
  classical
  refine ⟨(isNonOverlappingCode_mapCodeEquiv_iff e).mpr hX.1, fun Y hY hsub ↦ ?_⟩
  have hsub' : X ⊆ mapCodeEquiv e.symm Y := by
    rw [← mapCodeEquiv_symm_cancel e X]
    exact Finset.image_subset_image hsub
  have heq := hX.2 _ ((isNonOverlappingCode_mapCodeEquiv_iff e.symm).mpr hY) hsub'
  have hinv' : mapCodeEquiv e (mapCodeEquiv e.symm Y) = Y := mapCodeEquiv_symm_cancel e.symm Y
  exact hinv' ▸ congrArg (mapCodeEquiv e) heq

private lemma isMaximalNonOverlappingCode_mapCodeEquiv_iff {α β : Type*}
    [DecidableEq β] (e : α ≃ β) {n : ℕ} {X : Finset (List α)} :
    IsMaximalNonOverlappingCode n (mapCodeEquiv e X) ↔ IsMaximalNonOverlappingCode n X := by
  classical
  exact ⟨fun h ↦ mapCodeEquiv_symm_cancel e X ▸ isMaximalNonOverlappingCode_mapCodeEquiv e.symm h,
    isMaximalNonOverlappingCode_mapCodeEquiv e⟩

/-- `q`-ary Barcucci et al. code `CBFS_q(n)` over `Fin q` (`Construction 5`), obtained for `2 ≤ q`
by transporting `barcucciCode (q - 2) n` along `Fin ((q - 2) + 2) ≃ Fin q`. -/
def cbfsCode (q n : ℕ) : Finset (List (Fin q)) :=
  if hq : 2 ≤ q then
    mapCodeEquiv (finCongr (by omega : (q - 2) + 2 = q)) (barcucciCode (q - 2) n)
  else ∅

lemma cbfsCode_def (q n : ℕ) :
    cbfsCode q n =
      if hq : 2 ≤ q then
        mapCodeEquiv (finCongr (by omega : (q - 2) + 2 = q)) (barcucciCode (q - 2) n)
      else ∅ := by rfl

@[simp] theorem card_cbfsCode {q n : ℕ} (hq : 2 ≤ q) :
    (cbfsCode q n).card = (barcucciCode (q - 2) n).card := by simp [cbfsCode, hq]

/-- Construction 5 over `Fin q`: for `2 ≤ q` and `2 ≤ n`, `cbfsCode q n` is a non-overlapping code
of length `n`. -/
theorem isNonOverlappingCode_cbfsCode {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    IsNonOverlappingCode n (cbfsCode q n) := by
  simp only [cbfsCode, hq, ↓reduceDIte, isNonOverlappingCode_mapCodeEquiv_iff]
  exact isNonOverlappingCode_barcucciCode hn

/-- Construction 5 maximality over `Fin q`: for `3 ≤ q` and `2 ≤ n`, `cbfsCode q n` is a maximal
non-overlapping code of length `n`. -/
theorem isMaximalNonOverlappingCode_cbfsCode {q n : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n) :
    IsMaximalNonOverlappingCode n (cbfsCode q n) := by
  have hq2 : 2 ≤ q := by omega
  simp only [cbfsCode, hq2, ↓reduceDIte, isMaximalNonOverlappingCode_mapCodeEquiv_iff]
  exact isMaximalNonOverlappingCode_barcucciCode (by omega) hn

/-- Sharpness of `3 ≤ q` for `cbfsCode`: `cbfsCode 2 7` is not maximal. -/
theorem not_isMaximalNonOverlappingCode_cbfsCode_two_seven :
    ¬ IsMaximalNonOverlappingCode 7 (cbfsCode 2 7) := by
  simp only [cbfsCode, show (2 : ℕ) ≤ 2 from le_rfl, ↓reduceDIte,
    isMaximalNonOverlappingCode_mapCodeEquiv_iff]
  exact not_isMaximalNonOverlappingCode_barcucciCode_zero_seven

/-- Literal printed first component `A_{c+2}^{\mathrm{lit}}(n)` from `main.tex` line 219, which
omits the Barcucci et al. (2016) index bound `i ≤ n / 2`. -/
def barcucciCodeLiteralA (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  ((Finset.Ico 0 (n + 1)).biUnion fun i ↦
    wordConcat (motzkinWords c i) (elevatedMotzkinWords c (n - i))) \
  wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2))

/-- Literal printed second component `B_{c+2}^{\mathrm{lit}}(n)` from `main.tex` line 220 (after
correcting the variable typo `β ∈ \mathcal{M}(i)` to `α ∈ \mathcal{M}(i)`), omitting `i < n / 2`.
-/
def barcucciCodeLiteralB (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  (Finset.Ico 0 n).biUnion fun i ↦
    (wordConcat (motzkinWords c i) (elevatedMotzkinWords c (n - i - 1))).image
      fun w ↦ (1 : Fin (c + 2)) :: w

/-- Literal printed third component `C_{c+2}^{\mathrm{lit}}(n)` from `main.tex` line 221, omitting
`(n + 1) / 2 ≤ j`. -/
def barcucciCodeLiteralC (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  if 1 ≤ n then
    let elev := (Finset.Ico 0 n).biUnion (elevatedMotzkinWords c)
    ((motzkinWords c (n - 1)).filter fun γ ↦ ∀ δ ∈ elev, ¬ (δ <:+: γ)).image fun γ ↦ γ ++ [0]
  else ∅

/-- Literal printed Construction 5 code (`main.tex` lines 218–221) without the `n / 2` index
bounds of Barcucci et al. (2016). -/
def barcucciCodeLiteral (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  barcucciCodeLiteralA c n ∪ barcucciCodeLiteralB c n ∪ barcucciCodeLiteralC c n

/-- For every color count `c`, `[1, 0, 1, 0, 1, 0] ∈ barcucciCodeLiteral c 6` overlaps itself at
`k = 2`, so the literal printed formula of Construction 5 (`main.tex` line 219) is not
non-overlapping at `n = 6`. -/
theorem not_isNonOverlappingCode_barcucciCodeLiteral_six (c : ℕ) :
    ¬ IsNonOverlappingCode 6 (barcucciCodeLiteral c 6) := by
  intro hcode
  have h10 := one_ne_zero_fin c
  have hα : ([1, 0, 1, 0] : List (Fin (c + 2))) ∈ motzkinWords c 4 := by
    refine mem_motzkinWords_iff.mpr ⟨rfl, by simp [h10, h10.symm], fun i ↦ ?_⟩
    by_cases hi : i < 5
    · interval_cases i <;> simp [h10, h10.symm]
    · rw [List.take_of_length_le (by simp; omega)]; simp [h10, h10.symm]
  have hβ : ([1, 0] : List (Fin (c + 2))) ∈ elevatedMotzkinWords c 2 :=
    mem_elevatedMotzkinWords_iff.mpr ⟨le_rfl, [],
      mem_motzkinWords_iff.mpr ⟨rfl, rfl, fun _ ↦ by simp⟩, rfl⟩
  have hno : ([1, 0, 1, 0] ++ [1, 0] : List (Fin (c + 2))) ∉
      wordConcat (elevatedMotzkinWords c 3) (elevatedMotzkinWords c 3) := by
    intro hmem
    rcases mem_wordConcat_iff.mp hmem with ⟨d₁, hd₁, _, _, heq⟩
    rcases mem_elevatedMotzkinWords_iff.mp hd₁ with ⟨_, u, hu, rfl⟩
    have hul := (mem_motzkinWords_iff.mp hu).1
    rcases u with _ | ⟨_, _ | _⟩
    · simp at hul
    · have hget := congrArg (fun l ↦ l[2]?) heq; simp [h10.symm] at hget
    · simp at hul
  have hw : ([1, 0, 1, 0, 1, 0] : List (Fin (c + 2))) ∈ barcucciCodeLiteral c 6 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        mem_wordConcat_iff.mpr ⟨[1, 0, 1, 0], hα, [1, 0], hβ, rfl⟩⟩, hno⟩))
  exact ((hcode.2 _ hw _ hw 2 (by simp)).1) (by simp)

/-- Counterexample to the literal printed formula of Construction 5 (`main.tex` line 219) at
`q = 2, n = 6` (`c = 0`). -/
theorem not_isNonOverlappingCode_barcucciCodeLiteral_zero_six :
    ¬ IsNonOverlappingCode 6 (barcucciCodeLiteral 0 6) :=
  not_isNonOverlappingCode_barcucciCodeLiteral_six 0

/-- For every `c ≥ 1`, `[1, 0, 2, 1, 0] ∈ barcucciCodeLiteral c 5` overlaps itself at `k = 2`. -/
theorem not_isNonOverlappingCode_barcucciCodeLiteral_five {c : ℕ} (hc : 1 ≤ c) :
    ¬ IsNonOverlappingCode 5 (barcucciCodeLiteral c 5) := by
  intro hcode
  have h10 := one_ne_zero_fin c
  let two : Fin (c + 2) := ⟨2, by omega⟩
  have h20 : two ≠ 0 := by intro h; have := congrArg Fin.val h; simp [two] at this
  have h21 : two ≠ 1 := by intro h; have := congrArg Fin.val h; simp [two] at this
  have hα : ([1, 0, two] : List (Fin (c + 2))) ∈ motzkinWords c 3 := by
    refine mem_motzkinWords_iff.mpr ⟨rfl, by simp [h10, h10.symm, h20, h21], fun i ↦ ?_⟩
    by_cases hi : i < 4
    · interval_cases i <;> simp [h10, h10.symm, h20, h21]
    · rw [List.take_of_length_le (by simp; omega)]; simp [h10, h10.symm, h20, h21]
  have hβ : ([1, 0] : List (Fin (c + 2))) ∈ elevatedMotzkinWords c 2 :=
    mem_elevatedMotzkinWords_iff.mpr ⟨le_rfl, [],
      mem_motzkinWords_iff.mpr ⟨rfl, rfl, fun _ ↦ by simp⟩, rfl⟩
  have hno : ([1, 0, two] ++ [1, 0] : List (Fin (c + 2))) ∉
      wordConcat (elevatedMotzkinWords c 2) (elevatedMotzkinWords c 2) := by
    intro hmem
    rcases mem_wordConcat_iff.mp hmem with ⟨d₁, hd₁, d₂, hd₂, heq⟩
    have := congrArg List.length heq
    rw [List.length_append, length_of_mem_elevatedMotzkinWords hd₁,
      length_of_mem_elevatedMotzkinWords hd₂] at this
    simp at this
  have hw : ([1, 0, two, 1, 0] : List (Fin (c + 2))) ∈ barcucciCodeLiteral c 5 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨3, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        mem_wordConcat_iff.mpr ⟨[1, 0, two], hα, [1, 0], hβ, rfl⟩⟩, hno⟩))
  exact ((hcode.2 _ hw _ hw 2 (by simp)).1) (by simp)

/-- Counterexample to the literal printed formula of Construction 5 (`main.tex` line 219) in the
colored regime `q = 3, n = 5` (`c = 1`). -/
theorem not_isNonOverlappingCode_barcucciCodeLiteral_one_five :
    ¬ IsNonOverlappingCode 5 (barcucciCodeLiteral 1 5) :=
  not_isNonOverlappingCode_barcucciCodeLiteral_five le_rfl

end BarcucciMaximalityAndCounterexamples

end Papers.arxiv_2307_12593
