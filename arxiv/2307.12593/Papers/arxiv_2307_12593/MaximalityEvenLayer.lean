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

public import Papers.arxiv_2307_12593.Maximality

/-!
# Auxiliary Case-Analysis Lemmas for Binary Even-Length Maximal Codes

This module provides the case-analysis lemmas for Theorem 3 (`\label{theorem:characterization}`,
lines 433–493) of Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v1`) in the binary even-length
regime ($q = 2$, $n = 2m$), handling the empty middle layer $L_{m-2} = \emptyset$ and single-prefix
extensions $x u$.

## Main declarations

- `Papers.arxiv_2307_12593.not_isMaximal_of_empty_left_m2`: Contradiction from $L_{m-1} =
  L_{m-2} = \emptyset$ when $u \in L_m$ is uniquely determined.
- `Papers.arxiv_2307_12593.fimmelCond3_contra_append_u`: Extension-contradiction schema for
  $a u$ when $a$ has length $m$.
- `Papers.arxiv_2307_12593.fimmelCond3_pair_left_contra`: Necessity of $x u$ occurring as a
  codeword prefix for $x \in L_{r_2}$ with $L_{r_1} \neq \emptyset$ ($r_1 + r_2 = m$).

## Source correspondence

- `main.tex`:
  - Theorem 3 (`lines 433–493`) —
    `not_isMaximal_of_empty_left_m2`, `fimmelCond3_contra_append_u`,
    `fimmelCond3_pair_left_contra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_iff_no_proper_prefix_suffix
  nonOverlappingWords_self_iff_isBifixFree IsNonOverlappingCode isNonOverlappingCode_def
  IsMaximalNonOverlappingCode isMaximalNonOverlappingCode_def
  isMaximalNonOverlappingCode_iff_forall_insert IsMaximumNonOverlappingCode
  wordConcat wordConcat_def mem_wordConcat_iff card_wordConcat_of_length_eq
  wordSetPow wordSetPow_zero wordSetPow_succ card_wordSetPow_of_length_eq)

section MaximalityEvenLayer

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma not_isMaximal_of_empty_left_m2 {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hm_eq : n = m + m) (hm4 : 4 ≤ m)
    {u x : List α} (hLm : L m = {u}) (hRm0 : R m = ∅)
    (hulen : u.length = m) (hu_ext : u ∈ fimmelExtendedSet n L R)
    (hm_union1 : (L m ∪ R m).card = 1)
    (hu_not_suff : ¬ IsSuffixInCode (fimmelCode n L R) u)
    (hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) u)
    (hLm1_0 : L (m - 1) = ∅) (hLm2_0 : L (m - 2) = ∅)
    (hx : x ∈ L 1)
    (hnot_xu : ¬ IsPrefixInCode (fimmelCode n L R) (x ++ u))
    (hnot_xxu_C : ¬ IsPrefixInCode (fimmelCode n L R) (x ++ x ++ u)) :
    False := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  have hm_m1_union1 : (L (m - 1) ∪ R (m - 1)).card = 1 :=
    card_left_union_right_eq_one_of_le hLR (by omega) (by omega) hm_union1
      (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm_m2_union1 : (L (m - 2) ∪ R (m - 2)).card = 1 :=
    card_left_union_right_eq_one_of_le hLR (by omega) (by omega) hm_union1
      (m - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hRm2_card1 : (R (m - 2)).card = 1 := by
    simpa [hLm2_0] using hm_m2_union1
  obtain ⟨z, hRm2_eq⟩ := Finset.card_eq_one.mp hRm2_card1
  have hz : z ∈ R (m - 2) := by rw [hRm2_eq]; exact Finset.mem_singleton_self z
  have hzlen : z.length = m - 2 := length_eq_of_mem_right hLR (by omega) (by omega) hz
  have hz_ext : z ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hz
  have hxlen : x.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) hx
  have hx_ext : x ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR le_rfl (by omega) hx
  have hRm1_card1 : (R (m - 1)).card = 1 := by
    simpa [hLm1_0] using hm_m1_union1
  have hxz_mem_Rm1 : x ++ z ∈ R (m - 1) := by
    have h1 := mem_left_union_right_of_mem_concat hLR (i := 1) (j := m - 2)
      le_rfl (by omega) (by omega) hx hz
    rw [show 1 + (m - 2) = m - 1 by omega, hLm1_0, Finset.empty_union] at h1
    exact h1
  have hxxz_mem_Lm : x ++ (x ++ z) ∈ L m := by
    have h1 := mem_left_union_right_of_mem_concat hLR (i := 1) (j := m - 1)
      le_rfl (by omega) (by omega) hx hxz_mem_Rm1
    rw [show 1 + (m - 1) = m by omega, hRm0, Finset.union_empty] at h1
    exact h1
  have hu_eq : u = x ++ (x ++ z) := by
    rw [hLm, Finset.mem_singleton] at hxxz_mem_Lm
    exact hxxz_mem_Lm.symm
  obtain ⟨x₀, hx₀_eq⟩ : ∃ x₀, x = [x₀] := by
    cases x with
    | nil => simp at hxlen
    | cons x₀ xs₀ =>
      simp only [List.length_cons] at hxlen
      have hnil : xs₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨x₀, rfl⟩
  subst hx₀_eq
  have := hzlen; have := hulen
  have h_z_no_pref_rep : ∀ (k : ℕ), 1 ≤ k → k ≤ 4 →
      ¬ (z <+: List.replicate k x₀ ++ z) := by
    intro k hk1 hk4 hz_pref
    by_cases hzk : m - 2 ≤ k
    · have hz_pref_rep : z <+: List.replicate k x₀ :=
        prefix_of_prefix_append_le hz_pref (by simp [hzlen]; omega)
      have hx_pref_z : [x₀] <+: z := by
        rcases hz_pref_rep with ⟨t, ht⟩
        have hidx := congrArg (fun l : List α ↦ l[0]?) ht
        rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_replicate] at hidx
        simp only [show (0 : ℕ) < k by omega, ↓reduceIte] at hidx
        have he0 : z[0]'(by omega) = x₀ := Option.some.inj hidx
        refine ⟨z.drop 1, ?_⟩
        cases z with
        | nil => simp at hzlen; omega
        | cons a as =>
          simp only [List.getElem_cons_zero] at he0
          subst he0
          rfl
      have hx_suff_z : [x₀] <:+ z := by
        rcases hz_pref_rep with ⟨t, ht⟩
        have hidx := congrArg (fun l : List α ↦ l[z.length - 1]?) ht
        rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_replicate] at hidx
        simp only [show z.length - 1 < k by omega, ↓reduceIte] at hidx
        have helast : z[z.length - 1]'(by omega) = x₀ := Option.some.inj hidx
        refine ⟨z.take (z.length - 1), ?_⟩
        have htd := List.take_append_drop (z.length - 1) z
        have hdrop1 : z.drop (z.length - 1) = [x₀] := by
          have h1 : (z.drop (z.length - 1)).length = 1 := by simp [hzlen]; omega
          cases hd_eq : z.drop (z.length - 1) with
          | nil => simp [hd_eq] at h1
          | cons b bs =>
            rw [hd_eq] at h1
            simp only [List.length_cons] at h1
            have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hbs
            have hget : z[z.length - 1]'(by omega) = b := by
              have h2 := congrArg (fun l : List α ↦ l[0]?) hd_eq
              rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)] at h2
              exact Option.some.inj h2
            simp [hget.symm.trans helast]
        rwa [hdrop1] at htd
      have hx_pref_u : [x₀] <+: u := by
        rw [hu_eq]
        exact List.prefix_append [x₀] ([x₀] ++ z)
      have hx_suff_u : [x₀] <:+ u := by
        rw [hu_eq]
        exact hx_suff_z.trans (List.suffix_append ([x₀] ++ [x₀]) z)
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR 1 le_rfl
        u hu_ext u hu_ext (by omega) (by omega) [x₀] rfl hx_pref_u hx_suff_u
    · let z₀ := z.drop k
      have hz₀len : z₀.length = m - 2 - k := by simp [z₀, hzlen]
      have hz_split : z = List.replicate k x₀ ++ z₀ := by
        rcases hz_pref with ⟨t, ht⟩
        have htake := congrArg (List.take k) ht
        rw [List.take_append_of_le_length (by simp [hzlen]; omega),
          List.take_append_of_le_length (by simp)] at htake
        have htd := List.take_append_drop k z
        rw [htake, List.take_replicate, Nat.min_self] at htd
        exact htd.symm
      have hz₀_pref_z : z₀ <+: z := by
        rcases hz_pref with ⟨t, ht⟩
        have hdrop := congrArg (List.drop k) ht
        rw [hz_split, List.append_assoc,
          List.drop_append_of_le_length (by simp),
          List.drop_append_of_le_length (by simp)] at hdrop
        exact ⟨t, (List.append_cancel_left hdrop).trans hz_split.symm⟩
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR z₀.length (by omega)
        z hz_ext z hz_ext (by omega) (by omega) z₀ rfl hz₀_pref_z (List.drop_suffix k z)
  refine not_isMaximal_of_can_insert_append hLR (a := [x₀] ++ ([x₀] ++ u)) (b := z)
    (by simp [hulen, hzlen, hm_eq]; omega)
    (fun hmem ↦ hnot_xxu_C ⟨[x₀] ++ ([x₀] ++ u) ++ z, hmem, by
      simp⟩)
    ?_ ?_ ?_ hmax
  · intro v hv hvlt ⟨hv_pref, hv_suff⟩
    have hvpos := List.length_pos_of_ne_nil hv
    have hw_eq : [x₀] ++ ([x₀] ++ u) ++ z = (List.replicate 4 x₀ ++ z) ++ z := by
      simp [hu_eq, List.replicate_succ]
    rw [hw_eq] at hv_pref hv_suff
    by_cases hv_lt_z : v.length < m - 2
    · have hv_pref_p4z : v <+: List.replicate 4 x₀ ++ z :=
        prefix_of_prefix_append_le hv_pref (by simp [hzlen]; omega)
      have hv_suff_z : v <:+ z :=
        suffix_of_suffix_append_le hv_suff (by omega)
      by_cases hv1 : v.length = 1
      · have hv_x0 : v = [x₀] := by
          have h1 : v <+: [x₀] ++ (List.replicate 3 x₀ ++ z) := by
            simpa [List.replicate_succ, List.append_assoc] using hv_pref_p4z
          exact eq_of_prefix_of_length_eq (prefix_of_prefix_append_le h1 (by simp; omega))
            (by simp [hv1])
        have hx_pref_u : [x₀] <+: u := by
          rw [hu_eq]
          exact List.prefix_append [x₀] ([x₀] ++ z)
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR 1 le_rfl
          u hu_ext z hz_ext (by omega) (by omega) [x₀] rfl hx_pref_u (hv_x0 ▸ hv_suff_z)
      · let v' := v.drop 1
        have hv'len : v'.length = v.length - 1 := by simp [v']
        have hv'_pref_xu : v' <+: [x₀] ++ u := by
          have h1 : v <+: [x₀] ++ ([x₀] ++ u) := by
            have h2 : List.replicate 4 x₀ ++ z = [x₀] ++ ([x₀] ++ u) := by
              simp [hu_eq, List.replicate_succ]
            rwa [h2] at hv_pref_p4z
          rcases h1 with ⟨t, ht⟩
          have hdrop := congrArg (List.drop 1) ht
          rw [List.drop_append_of_le_length (l₁ := v) (l₂ := t) (by omega),
            show List.drop 1 ([x₀] ++ ([x₀] ++ u)) = [x₀] ++ u from rfl] at hdrop
          exact ⟨t, hdrop⟩
        have hv'_suff_z : v' <:+ z := (List.drop_suffix 1 v).trans hv_suff_z
        by_cases hv'1 : v'.length = 1
        · have hv'_x0 : v' = [x₀] :=
            eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv'_pref_xu (by simp; omega))
              (by simp [hv'1])
          have hx_pref_u : [x₀] <+: u := by
            rw [hu_eq]
            exact List.prefix_append [x₀] ([x₀] ++ z)
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR 1 le_rfl
            u hu_ext z hz_ext (by omega) (by omega) [x₀] rfl hx_pref_u (hv'_x0 ▸ hv'_suff_z)
        · let v'' := v'.drop 1
          have hv''len : v''.length = v'.length - 1 := by simp [v'']
          have hv''_pref_u : v'' <+: u := by
            rcases hv'_pref_xu with ⟨t, ht⟩
            have hdrop := congrArg (List.drop 1) ht
            rw [List.drop_append_of_le_length (l₁ := v') (l₂ := t) (by omega),
              show List.drop 1 ([x₀] ++ u) = u from rfl] at hdrop
            exact ⟨t, hdrop⟩
          have hv''_suff_z : v'' <:+ z := (List.drop_suffix 1 v').trans hv'_suff_z
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v''.length
            (by simp only [hv''len, hv'len]; omega)
            u hu_ext z hz_ext
            (by simp only [hv''len, hv'len, hulen]; omega)
            (by simp only [hv''len, hv'len, hzlen]; omega)
            v'' rfl hv''_pref_u hv''_suff_z
    · by_cases hv_eq_z : v.length = m - 2
      · have hvz : v = z :=
          eq_of_suffix_of_length_eq
            (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
        have hz_pref_p4z : z <+: List.replicate 4 x₀ ++ z :=
          hvz ▸ prefix_of_prefix_append_le (x := List.replicate 4 x₀ ++ z) (y := z)
            hv_pref (by simp [hzlen]; omega)
        exact h_z_no_pref_rep 4 (by omega) le_rfl hz_pref_p4z
      · by_cases hv_le_p4z : v.length ≤ m + 2
        · have hv_pref_p4z : v <+: List.replicate 4 x₀ ++ z :=
            prefix_of_prefix_append_le hv_pref (by simp [hzlen]; omega)
          obtain ⟨s', hs'len, hs'_pref_v, hs'_suff_p4⟩ :=
            exists_prefix_and_suffix_of_suffix_append hv_suff
              (by simp [hzlen]; omega) (by simp [hzlen]; omega)
          have hv_eq_s'z : v = s' ++ z := by
            rcases hv_suff with ⟨p, hp⟩
            have hplen : p.length = 4 + (m - 2) + (m - 2) - v.length := by
              have := congrArg List.length hp
              simp only [List.length_append, List.length_replicate, hzlen] at this
              omega
            have hv_eq' : v = (List.replicate 4 x₀ ++ z).drop p.length ++ z := by
              have h2 := congrArg (List.drop p.length) hp
              rw [List.drop_left,
                List.drop_append_of_le_length (by simp [hzlen]; omega)] at h2
              exact h2
            have hs'_eq : s' = (List.replicate 4 x₀ ++ z).drop p.length := by
              rw [hv_eq'] at hs'_pref_v
              exact eq_of_prefix_of_length_eq
                (prefix_of_prefix_append_le hs'_pref_v (by simp [hzlen]; omega))
                (by simp [hzlen]; omega)
            rw [hs'_eq, ← hv_eq']
          have hs'_rep : s' = List.replicate s'.length x₀ := by
            have hs'_pref_p4 : s' <+: List.replicate 4 x₀ := by
              rw [hv_eq_s'z] at hv_pref_p4z
              exact prefix_of_prefix_append_le (x := List.replicate 4 x₀) (y := z)
                ((List.prefix_append s' z).trans hv_pref_p4z)
                (by simp only [List.length_replicate, hs'len, hzlen]; omega)
            rcases hs'_pref_p4 with ⟨t, ht⟩
            have h1 := congrArg (List.take s'.length) ht
            rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl,
              List.take_replicate,
              Nat.min_eq_left (by simp only [hs'len, hzlen]; omega)] at h1
            exact h1
          by_cases hs'4 : s'.length = 4
          · have hs'_p4 : s' = List.replicate 4 x₀ := by rw [hs'_rep, hs'4]
            have hp4z_suff : List.replicate 4 x₀ ++ z <:+ (List.replicate 4 x₀ ++ z) ++ z := by
              rwa [hv_eq_s'z, hs'_p4] at hv_suff
            rcases hp4z_suff with ⟨t, ht⟩
            have htlen : t.length = m - 2 := by
              have := congrArg List.length ht
              simp only [List.length_append, List.length_replicate, hzlen] at this
              omega
            by_cases hmz4 : m - 2 ≤ 4
            · have ht_pref_p4 : t <+: List.replicate 4 x₀ :=
                prefix_of_prefix_append_le (x := List.replicate 4 x₀) (y := z ++ z)
                  ⟨List.replicate 4 x₀ ++ z, by simpa [List.append_assoc] using ht⟩
                  (by simp only [List.length_replicate, htlen]; omega)
              have ht_rep : t = List.replicate (m - 2) x₀ := by
                rcases ht_pref_p4 with ⟨s, hs⟩
                have h1 := congrArg (List.take (m - 2)) hs
                rw [List.take_append_of_le_length (by omega),
                  List.take_of_length_le (by omega),
                  List.take_replicate, Nat.min_eq_left hmz4] at h1
                exact h1
              have hzz_eq : List.replicate (m - 2) x₀ ++ z = z ++ z := by
                have h1 : List.replicate 4 x₀ ++ (List.replicate (m - 2) x₀ ++ z) =
                    List.replicate 4 x₀ ++ (z ++ z) := by
                  have h2 : (List.replicate (m - 2) x₀ ++ List.replicate 4 x₀) ++ z =
                      List.replicate 4 x₀ ++ (z ++ z) := by
                    rw [← ht_rep, List.append_assoc, ht, List.append_assoc]
                  rwa [← List.replicate_add, Nat.add_comm (m - 2) 4,
                    List.replicate_add, List.append_assoc] at h2
                exact List.append_cancel_left h1
              have hz_rep : z = List.replicate (m - 2) x₀ :=
                (List.append_cancel_right (bs := z) hzz_eq).symm
              exact h_z_no_pref_rep 4 (by omega) le_rfl
                ⟨List.replicate (4 - (m - 2)) x₀ ++ z, by
                  rw [hz_rep, ← List.append_assoc, ← List.replicate_add,
                    Nat.add_sub_of_le hmz4]⟩
            · have ht_pref_p4 : List.replicate 4 x₀ <+: t :=
                prefix_of_prefix_append_le (x := t) (y := List.replicate 4 x₀ ++ z)
                  ⟨z ++ z, by simpa [List.append_assoc] using ht.symm⟩
                  (by simp only [List.length_replicate, htlen]; omega)
              rcases ht_pref_p4 with ⟨t', ht'⟩
              have ht'len : t'.length = m - 6 := by
                have := congrArg List.length ht'
                simp only [List.length_append, List.length_replicate, htlen] at this
                omega
              have ht'p4z_eq : t' ++ (List.replicate 4 x₀ ++ z) = z ++ z := by
                have h1 : List.replicate 4 x₀ ++ (t' ++ (List.replicate 4 x₀ ++ z)) =
                    List.replicate 4 x₀ ++ (z ++ z) := by
                  rw [← List.append_assoc, ht', ht, List.append_assoc]
                exact List.append_cancel_left h1
              have hz_eq1 : t' ++ List.replicate 4 x₀ = z := by
                have h1 := congrArg (List.take (m - 2)) ht'p4z_eq
                rw [← List.append_assoc,
                  List.take_append_of_le_length
                    (by simp only [List.length_append, List.length_replicate, ht'len]; omega),
                  List.take_of_length_le
                    (by simp only [List.length_append, List.length_replicate, ht'len]; omega),
                  List.take_append_of_le_length (by omega),
                  List.take_of_length_le (by omega)] at h1
                exact h1
              have hx0_suff_z : [x₀] <:+ z := by
                refine ⟨t' ++ List.replicate 3 x₀, ?_⟩
                rw [← hz_eq1, List.append_assoc]
                congr 1
              have hx0_suff_u : [x₀] <:+ u := by
                rw [hu_eq]
                exact hx0_suff_z.trans (List.suffix_append ([x₀] ++ [x₀]) z)
              exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR [x₀].length
                (by simp) u hu_ext u hu_ext (by simp; omega) (by simp; omega) [x₀] rfl
                ⟨[x₀] ++ z, hu_eq.symm⟩ hx0_suff_u
          · let k := 4 - s'.length
            have hk1 : 1 ≤ k := by omega
            have hk4 : k ≤ 4 := by omega
            have hp4_split : List.replicate 4 x₀ = s' ++ List.replicate k x₀ := by
              rw [hs'_rep, ← List.replicate_add]
              congr 1
              omega
            have hz_pref_kz : z <+: List.replicate k x₀ ++ z := by
              rw [hv_eq_s'z, hp4_split, List.append_assoc] at hv_pref_p4z
              rcases hv_pref_p4z with ⟨t, ht⟩
              exact ⟨t, List.append_cancel_left
                (by simpa [List.append_assoc] using ht :
                  s' ++ (z ++ t) = s' ++ (List.replicate k x₀ ++ z))⟩
            exact h_z_no_pref_rep k hk1 hk4 hz_pref_kz
        · obtain ⟨v₁, hv₁len, hv₁_pref_v, hv₁_suff_p4z⟩ :=
            exists_prefix_and_suffix_of_suffix_append hv_suff
              (by simp [hzlen]; omega) (by simp [hzlen]; omega)
          have hv_eq_v1z : v = v₁ ++ z := by
            rcases hv_suff with ⟨p, hp⟩
            have hplen : p.length = 4 + (m - 2) + (m - 2) - v.length := by
              have := congrArg List.length hp
              simp only [List.length_append, List.length_replicate, hzlen] at this
              omega
            have hv_eq' : v = (List.replicate 4 x₀ ++ z).drop p.length ++ z := by
              have h2 := congrArg (List.drop p.length) hp
              rw [List.drop_left,
                List.drop_append_of_le_length (by simp [hzlen]; omega)] at h2
              exact h2
            have hv1_eq' : v₁ = (List.replicate 4 x₀ ++ z).drop p.length := by
              rw [hv_eq'] at hv₁_pref_v
              exact eq_of_prefix_of_length_eq
                (prefix_of_prefix_append_le hv₁_pref_v (by simp [hzlen]; omega))
                (by simp [hzlen]; omega)
            rw [hv1_eq', ← hv_eq']
          have hp4_pref_v1 : List.replicate 4 x₀ <+: v₁ := by
            rcases hv_pref with ⟨t, ht⟩
            have h2 : List.replicate 4 x₀ <+: v₁ ++ z := by
              rw [← hv_eq_v1z]
              exact prefix_of_prefix_append_le
                ⟨z ++ z, by simpa [List.append_assoc] using ht.symm⟩
                (by simp; omega)
            exact prefix_of_prefix_append_le h2 (by simp; omega)
          let z' := v₁.drop 4
          have hz'len : z'.length = v₁.length - 4 := by simp [z']
          have hv1_split : v₁ = List.replicate 4 x₀ ++ z' := by
            rcases hp4_pref_v1 with ⟨t, ht⟩
            have hdrop := congrArg (List.drop 4) ht
            rw [show List.drop 4 (List.replicate 4 x₀ ++ t) = t from rfl] at hdrop
            rw [← ht, hdrop]
          have hz'_suff_z : z' <:+ z :=
            suffix_of_suffix_append_le
              ((List.drop_suffix 4 v₁).trans hv₁_suff_p4z) (by simp [hzlen]; omega)
          have hz'_pref_z : z' <+: z := by
            rw [hv_eq_v1z, hv1_split, List.append_assoc, List.append_assoc] at hv_pref
            rcases hv_pref with ⟨t, ht⟩
            have h1 : z' ++ (z ++ t) = z ++ z :=
              List.append_cancel_left
                (by simpa [List.append_assoc] using ht :
                  List.replicate 4 x₀ ++ (z' ++ (z ++ t)) = List.replicate 4 x₀ ++ (z ++ z))
            exact prefix_of_prefix_append_le ⟨z ++ t, h1⟩ (by omega)
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR z'.length
            (by omega) z hz_ext z hz_ext (by omega) (by omega) z' rfl hz'_pref_z hz'_suff_z
  · intro v hv hvlt hv_pref ⟨c, hc, hv_suff⟩
    have hvpos := List.length_pos_of_ne_nil hv
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    by_cases hv1 : v.length = 1
    · have hv_x0 : v = [x₀] :=
        eq_of_prefix_of_length_eq
          (prefix_of_prefix_append_le hv_pref (by simp only [List.length_singleton]; omega))
          (by simp only [List.length_singleton, hv1])
      exact not_isSuffixInCode_of_mem_left hLR le_rfl (by omega) hx ⟨c, hc, hv_x0 ▸ hv_suff⟩
    · by_cases hv_le_mu : v.length ≤ m + 1
      · have hv_pref_xxu : v <+: [x₀] ++ ([x₀] ++ u) :=
          prefix_of_prefix_append_le hv_pref
            (by simp only [List.length_append, List.length_singleton, hulen]; omega)
        let v' := v.drop 1
        have hv'len : v'.length = v.length - 1 := by simp only [v', List.length_drop]
        have hv'_pref_xu : v' <+: [x₀] ++ u := by
          rcases hv_pref_xxu with ⟨t, ht⟩
          have hdrop := congrArg (List.drop 1) ht
          rw [List.drop_append_of_le_length (l₁ := v) (l₂ := t) (by omega),
            show List.drop 1 ([x₀] ++ ([x₀] ++ u)) = [x₀] ++ u from rfl] at hdrop
          exact ⟨t, hdrop⟩
        have hv'_suff_c : v' <:+ c := (List.drop_suffix 1 v).trans hv_suff
        by_cases hv'1 : v'.length = 1
        · have hv'_x0 : v' = [x₀] :=
            eq_of_prefix_of_length_eq
              (prefix_of_prefix_append_le hv'_pref_xu (by simp only [List.length_singleton]; omega))
              (by simp only [List.length_singleton, hv'1])
          exact not_isSuffixInCode_of_mem_left hLR le_rfl (by omega) hx
            ⟨c, hc, hv'_x0 ▸ hv'_suff_c⟩
        · let v'' := v'.drop 1
          have hv''len : v''.length = v'.length - 1 := by simp only [v'', List.length_drop]
          have hv''_pref_u : v'' <+: u := by
            rcases hv'_pref_xu with ⟨t, ht⟩
            have hdrop := congrArg (List.drop 1) ht
            rw [List.drop_append_of_le_length (l₁ := v') (l₂ := t) (by omega),
              show List.drop 1 ([x₀] ++ u) = u from rfl] at hdrop
            exact ⟨t, hdrop⟩
          have hv''_suff_c : v'' <:+ c := (List.drop_suffix 1 v').trans hv'_suff_c
          have hv''_lt_u : v''.length < u.length := by
            simp only [v'', v', List.length_drop, hulen]; omega
          have hv''_lt_c : v''.length < c.length := by
            simp only [v'', v', List.length_drop, hclen]; omega
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v''.length
            (by simp only [hv''len, hv'len]; omega)
            u hu_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
            hv''_lt_u hv''_lt_c v'' rfl hv''_pref_u hv''_suff_c
      · by_cases hv_eq_xxu : v.length = m + 2
        · have hv_xxu : v = [x₀] ++ ([x₀] ++ u) :=
            eq_of_prefix_of_length_eq
              (prefix_of_prefix_append_le hv_pref
                (by simp only [List.length_append, List.length_singleton, hulen]; omega))
              (by simp only [List.length_append, List.length_singleton, hulen, hv_eq_xxu]; omega)
          have hu_suff_c : u <:+ c := by
            rw [hv_xxu] at hv_suff
            exact (List.suffix_append ([x₀] ++ [x₀]) u).trans
              (by simpa [List.append_assoc] using hv_suff)
          exact hu_not_suff ⟨c, hc, hu_suff_c⟩
        · obtain ⟨z', hz'len, hz'_suff_v, hz'_pref_z⟩ :=
            exists_suffix_and_prefix_of_prefix_append hv_pref
              (by simp only [List.length_append, List.length_singleton, hulen]; omega)
              (by simp only [List.length_append, List.length_singleton, hulen, hzlen]; omega)
          have hz'_lt_z : z'.length < z.length := by
            simp only [List.length_append, List.length_singleton, hulen, hzlen] at hz'len ⊢
            omega
          have hz'_lt_c : z'.length < c.length := by
            simp only [List.length_append, List.length_singleton, hulen, hclen] at hz'len ⊢
            omega
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR z'.length
            (by simp only [List.length_append, List.length_singleton, hulen] at hz'len; omega)
            z hz_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
            hz'_lt_z hz'_lt_c z' rfl hz'_pref_z (hz'_suff_v.trans hv_suff)
  · intro v hv hvlt hv_suff ⟨c, hc, hv_pref⟩
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    by_cases hv_lt_z : v.length < m - 2
    · have hv_suff_z : v <:+ z := suffix_of_suffix_append_le hv_suff (by omega)
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
        (List.length_pos_of_ne_nil hv)
        c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) z hz_ext
        (by omega) (by omega) v rfl hv_pref hv_suff_z
    · by_cases hv_eq_z : v.length = m - 2
      · have hvz : v = z :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
        have hz_pref_c : z <+: c := hvz ▸ hv_pref
        have hc_mem : c ∈ fimmelCode (m + m) L R := hm_eq ▸ hc
        rw [mem_fimmelCode_iff] at hc_mem
        rcases hc_mem with ⟨r, hr, hcr⟩
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr_hi⟩
        rcases mem_wordConcat_iff.mp hcr with ⟨p, hp, q, hq, rfl⟩
        have hplen : p.length = r := length_eq_of_mem_left hLR hr1 (by omega) hp
        have hqlen : q.length = m + m - r :=
          length_eq_of_mem_right hLR (by omega) (by omega) hq
        have hr_ne_m2 : r ≠ m - 2 := by
          rintro rfl
          rw [hLm2_0] at hp
          simp at hp
        have hr_ne_m1 : r ≠ m - 1 := by
          rintro rfl
          rw [hLm1_0] at hp
          simp at hp
        by_cases hr_lt : r < m - 2
        · rcases hz_pref_c with ⟨t, ht⟩
          have hp_pref_z : p <+: z :=
            prefix_of_prefix_append_le ⟨q, ht.symm⟩ (by omega)
          rcases hp_pref_z with ⟨s, hs⟩
          have hslen : s.length = m - 2 - r := by
            have := congrArg List.length hs
            simp only [List.length_append, hplen, hzlen] at this
            omega
          have hs_pref_q : s <+: q := by
            have h1 : p ++ (s ++ t) = p ++ q := by
              rw [← List.append_assoc, hs, ht]
            exact ⟨t, List.append_cancel_left h1⟩
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length (by omega)
            q (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hq)
            z hz_ext (by omega) (by omega) s rfl hs_pref_q ⟨p, hs⟩
        · have hz_pref_p : z <+: p := prefix_of_prefix_append_le hz_pref_c (by omega)
          have hz_suff_u : z <:+ u := by
            rw [hu_eq]
            exact List.suffix_append ([x₀] ++ [x₀]) z
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR z.length (by omega)
            p (mem_fimmelExtendedSet_of_mem_left hLR hr1 (by omega) hp)
            u hu_ext (by omega) (by omega) z rfl hz_pref_p hz_suff_u
      · obtain ⟨s', hs'len, hs'_pref_v, hs'_suff_xxu⟩ :=
          exists_prefix_and_suffix_of_suffix_append hv_suff
            (by omega) (by simp [hulen, hzlen]; omega)
        have hs'_pref_c : s' <+: c := hs'_pref_v.trans hv_pref
        by_cases hs'_eq_xxu : s'.length = m + 2
        · have hs'_xxu : s' = [x₀] ++ ([x₀] ++ u) :=
            eq_of_suffix_of_length_eq hs'_suff_xxu
              (by simp only [List.length_append, List.length_singleton, hulen]; omega)
          have hs'_pref_c' : [x₀] ++ ([x₀] ++ u) <+: c := by rwa [hs'_xxu] at hs'_pref_c
          exact hnot_xxu_C ⟨c, hc, by simpa only [List.append_assoc] using hs'_pref_c'⟩
        · by_cases hs'_eq_xu : s'.length = m + 1
          · have hs'_xu : s' = [x₀] ++ u :=
              eq_of_suffix_of_length_eq
                (suffix_of_suffix_append_le hs'_suff_xxu
                  (by simp only [List.length_append, List.length_singleton, hulen]; omega))
                (by simp only [List.length_append, List.length_singleton, hulen]; omega)
            have hs'_pref_c' : [x₀] ++ u <+: c := by rwa [hs'_xu] at hs'_pref_c
            exact hnot_xu ⟨c, hc, hs'_pref_c'⟩
          · by_cases hs'_eq_u : s'.length = m
            · have hs'_u : s' = u :=
                eq_of_suffix_of_length_eq
                  (suffix_of_suffix_append_le
                    (suffix_of_suffix_append_le hs'_suff_xxu
                      (by simp only [List.length_append, List.length_singleton, hulen]; omega))
                    (by omega))
                  (by omega)
              exact hnot_pref ⟨c, hc, hs'_u ▸ hs'_pref_c⟩
            · have hs'_suff_u : s' <:+ u :=
                suffix_of_suffix_append_le
                  (suffix_of_suffix_append_le hs'_suff_xxu
                    (by simp only [List.length_append, List.length_singleton, hulen]; omega))
                  (by omega)
              exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s'.length
                (by omega)
                c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) u hu_ext
                (by omega) (by omega) s' rfl hs'_pref_c hs'_suff_u


lemma fimmelCond3_contra_append_u {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hm_eq : n = m + m) {u : List α}
    (hulen : u.length = m) (hu_ext : u ∈ fimmelExtendedSet n L R)
    (hu_not_suff : ¬ IsSuffixInCode (fimmelCode n L R) u)
    (hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) u)
    (a s : List α) (halen : a.length = m) (hs_suff : s <:+ a)
    (hs1 : 1 ≤ s.length) (hslt : s.length < m)
    (hnot_su : ¬ IsPrefixInCode (fimmelCode n L R) (s ++ u))
    (hno_a_C : ¬ IsSuffixInCode (fimmelCode n L R) a)
    (hno_a_pref : ∀ v : List α, v ≠ [] → v.length < m → v <+: a →
      ¬ IsSuffixInCode (fimmelCode n L R) v)
    (hno_s_suff : ∀ v : List α, 2 ≤ v.length → v.length < s.length → v <:+ s →
      ¬ IsPrefixInCode (fimmelCode n L R) v)
    (hno_1_u : ∀ v : List α, v.length = 1 → v <:+ a →
      ¬ IsPrefixInCode (fimmelCode n L R) (v ++ u))
    (hno_vu : ∀ v : List α, s.length < v.length → v.length < m → v <:+ a →
      ¬ IsPrefixInCode (fimmelCode n L R) (v ++ u))
    (hno_self : ∀ v : List α, v ≠ [] → v.length < m + m →
      ¬ (v <+: a ++ u ∧ v <:+ a ++ u)) : False := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  refine not_isMaximal_of_can_insert_append hLR (a := a) (b := u)
    (by simp [halen, hulen]; omega)
    (fun hmem ↦ hu_not_suff ⟨a ++ u, hmem, List.suffix_append a u⟩)
    (fun v hv hvlt ↦ hno_self v hv (by omega))
    ?_ ?_ hmax
  · intro v hv hvlt hv_pref
    by_cases hvle : v.length ≤ m
    · by_cases hvm : v.length = m
      · have hva : v = a :=
          eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
        exact hva ▸ hno_a_C
      · exact hno_a_pref v hv (by omega) (prefix_of_prefix_append_le hv_pref (by omega))
    · rintro ⟨c, hc, hv_suff⟩
      have hclen : c.length = n := length_eq_of_mem_fimmelCode hLR hc
      obtain ⟨w, hwlen, hw_suff_v, hw_pref_u⟩ :=
        exists_suffix_and_prefix_of_prefix_append hv_pref (by omega) (by omega)
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
        u hu_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
        (by omega) (by omega) w rfl hw_pref_u (hw_suff_v.trans hv_suff)
  · intro v hv hvlt hv_suff
    by_cases hvle : v.length ≤ m
    · by_cases hvm : v.length = m
      · have hvu : v = u :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
        exact hvu ▸ hnot_pref
      · rintro ⟨c, hc, hv_pref⟩
        have hclen : c.length = n := length_eq_of_mem_fimmelCode hLR hc
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
          (List.length_pos_of_ne_nil hv)
          c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) u hu_ext
          (by omega) (by omega) v rfl hv_pref (suffix_of_suffix_append_le hv_suff (by omega))
    · rcases hv_suff with ⟨p, hp⟩
      have hplen : p.length = a.length + u.length - v.length := by
        have := congrArg List.length hp; simp only [List.length_append] at this; omega
      have hv_eq : v = a.drop p.length ++ u := by
        have h1 := congrArg (List.drop p.length) hp
        rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h1
        exact h1
      have hv'_suff_a : a.drop p.length <:+ a := List.drop_suffix p.length a
      by_cases hv1 : (a.drop p.length).length = 1
      · rw [hv_eq]
        exact hno_1_u (a.drop p.length) hv1 hv'_suff_a
      · have hv'_ge2 : 2 ≤ (a.drop p.length).length := by simp at hv1 ⊢; omega
        rcases hs_suff with ⟨q, hq⟩
        have hv'_suff_qs : a.drop p.length <:+ q ++ s := by rwa [hq]
        rcases lt_trichotomy (a.drop p.length).length s.length with hlt_s | heq_s | hgt_s
        · have hv'_suff_s : a.drop p.length <:+ s :=
            suffix_of_suffix_append_le hv'_suff_qs (by omega)
          intro hv_pref
          apply hno_s_suff (a.drop p.length) hv'_ge2 (by omega) hv'_suff_s
          rcases hv_pref with ⟨c, hc, hpref⟩
          have hpref_v : a.drop p.length <+: v := by
            rw [hv_eq]
            exact List.prefix_append _ _
          exact ⟨c, hc, hpref_v.trans hpref⟩
        · have hv'_eq_s : a.drop p.length = s :=
            eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv'_suff_qs (by omega)) heq_s
          rw [hv_eq, hv'_eq_s]
          exact hnot_su
        · rw [hv_eq]
          exact hno_vu (a.drop p.length) hgt_s (by simp; omega) hv'_suff_a

lemma fimmelCond3_not_eq_u_of_mem_left_split {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hm_eq : n = m + m) {u : List α} (hu : u ∈ L m)
    {r1 r2 : ℕ} {z1 z2 : List α}
    (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hsum : r1 + r2 = m)
    (hz1 : z1 ∈ L r1) (hz2 : z2 ∈ L r2) : z1 ++ z2 ≠ u := by
  intro heq
  have hz1len : z1.length = r1 := length_eq_of_mem_left hLR hr1 (by omega) hz1
  have hz2len : z2.length = r2 := length_eq_of_mem_left hLR hr2 (by omega) hz2
  have hu_decomp : u ∈ L m ∪ R m := Finset.mem_union_left _ hu
  rw [(hLR.2.2 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1] at hu_decomp
  rcases Finset.mem_biUnion.mp hu_decomp with ⟨r, hr, hpr⟩
  rcases Finset.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
  rcases mem_wordConcat_iff.mp hpr with ⟨p, hp, q, hq, hpq⟩
  have hplen : p.length = r := length_eq_of_mem_left hLR hr_lo (by omega) hp
  have hqlen : q.length = m - r := length_eq_of_mem_right hLR (by omega) (by omega) hq
  rcases lt_trichotomy r r1 with hlt | rfl | hgt
  · have hp_pref_z1 : p <+: z1 :=
      prefix_of_prefix_append_le ⟨q, by rw [hpq, heq]⟩ (by omega)
    rcases hp_pref_z1 with ⟨t, ht⟩
    have htlen : t.length = r1 - r := by
      have := congrArg List.length ht; simp only [List.length_append, hplen, hz1len] at this; omega
    have ht_pref_q : t <+: q := by
      have h1 : p ++ (t ++ z2) = p ++ q := by rw [← List.append_assoc, ht, heq, hpq]
      exact ⟨z2, List.append_cancel_left h1⟩
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR t.length (by omega)
      q (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hq)
      z1 (mem_fimmelExtendedSet_of_mem_left hLR hr1 (by omega) hz1)
      (by omega) (by omega) t rfl ht_pref_q ⟨p, ht⟩
  · have hp_eq : p = z1 :=
      eq_of_prefix_of_length_eq
        (prefix_of_prefix_append_le ⟨q, by rw [hpq, heq]⟩ (by omega)) (by omega)
    have hq_eq_z2 : q = z2 :=
      List.append_cancel_left (by rw [hp_eq] at hpq; exact hpq.trans heq.symm)
    have hdisj := disjoint_left_right hLR hr2 (by omega)
    exact Finset.disjoint_left.mp hdisj hz2 (by convert (hq_eq_z2 ▸ hq) using 2; omega)
  · have hz1_pref_p : z1 <+: p :=
      prefix_of_prefix_append_le ⟨z2, by rw [heq, hpq]⟩ (by omega)
    rcases hz1_pref_p with ⟨t, ht⟩
    have htlen : t.length = r - r1 := by
      have := congrArg List.length ht; simp only [List.length_append, hz1len, hplen] at this; omega
    have ht_pref_z2 : t <+: z2 := by
      have h1 : z1 ++ (t ++ q) = z1 ++ z2 := by rw [← List.append_assoc, ht, hpq, ← heq]
      exact ⟨q, List.append_cancel_left h1⟩
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR t.length (by omega)
      z2 (mem_fimmelExtendedSet_of_mem_left hLR hr2 (by omega) hz2)
      p (mem_fimmelExtendedSet_of_mem_left hLR hr_lo (by omega) hp)
      (by rw [hz2len]; omega) (by rw [hplen]; omega) t rfl ht_pref_z2 ⟨z1, ht⟩

lemma fimmelCond3_pair_left_contra {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hm_eq : n = m + m) {u : List α} (hu : u ∈ L m)
    (hulen : u.length = m) (hu_ext : u ∈ fimmelExtendedSet n L R)
    (hu_not_suff : ¬ IsSuffixInCode (fimmelCode n L R) u)
    (hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) u)
    {r1 r2 : ℕ} {z : List α} {x : List α}
    (hr1 : 1 ≤ r1) (hr2 : 2 ≤ r2) (hsum : r1 + r2 = m)
    (hz : z ∈ L r1) (hx : x ∈ L r2)
    (hnot_xu : ¬ IsPrefixInCode (fimmelCode n L R) (x ++ u)) : False := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  have hzlen : z.length = r1 := length_eq_of_mem_left hLR hr1 (by omega) hz
  have hxlen : x.length = r2 := length_eq_of_mem_left hLR (by omega) (by omega) hx
  have hzx_len : (z ++ x).length = m := by simp [hzlen, hxlen, hsum]
  have hz_ext : z ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR hr1 (by omega) hz
  have hx_ext : x ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hx
  refine fimmelCond3_contra_append_u hLR hmax hm_eq hulen hu_ext hu_not_suff hnot_pref
    (z ++ x) x hzx_len
    (List.suffix_append z x) (by omega) (by omega) hnot_xu
    (fun ⟨c, hc, hsuff⟩ ↦
      not_isSuffixInCode_of_mem_left hLR (by omega) (by omega) hx
        ⟨c, hc, (List.suffix_append z x).trans hsuff⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv hvlt hv_pref ⟨c, hc, hv_suff⟩
    have := hzx_len
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    by_cases hvle : v.length ≤ r1
    · by_cases hvr1 : v.length = r1
      · have hvz : v = z :=
          eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
        exact not_isSuffixInCode_of_mem_left (hm_eq ▸ hLR) hr1 (by omega) hz
          ⟨c, by simpa [C, hm_eq] using hc, hvz ▸ hv_suff⟩
      · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
          (List.length_pos_of_ne_nil hv) z hz_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
          (by omega) (by omega) v rfl
          (prefix_of_prefix_append_le hv_pref (by omega)) hv_suff
    · obtain ⟨w, hwlen, hw_suff_v, hw_pref_x⟩ :=
        exists_suffix_and_prefix_of_prefix_append hv_pref
          (by omega) (by simp only [hzlen, hxlen]; omega)
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
        x hx_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
        (by omega) (by omega) w rfl hw_pref_x (hw_suff_v.trans hv_suff)
  · intro v hv hvlt hv_suff ⟨c, hc, hv_pref⟩
    have := hzx_len
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
      (by omega) c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) x hx_ext
      (by omega) (by omega) v rfl hv_pref hv_suff
  · intro v hv1 hv_suff ⟨c, hc, hv_pref⟩
    have hv_suff_x : v <:+ x :=
      suffix_of_suffix_append_le (x := z) (y := x) hv_suff (by simp only [hv1, hxlen]; omega)
    have hv_R1 : v ∈ R 1 := by
      have hlast := (first_mem_left_one_and_last_mem_right_one hLR hr2 (by omega)
        (Finset.mem_union_left _ hx)).2
      rcases hv_suff_x with ⟨p, hp⟩
      have hplen : p.length = r2 - 1 := by
        have := congrArg List.length hp; simp only [List.length_append, hv1, hxlen] at this; omega
      have hveq : v = [x[r2 - 1]'(by omega)] := by
        cases v with
        | nil => simp at hv1
        | cons a as =>
          simp only [List.length_cons] at hv1
          have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst has
          have hidx := congrArg (fun l : List α ↦ l[r2 - 1]?) hp
          have hget : x[r2 - 1]? = some (x[r2 - 1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [List.getElem?_append_right (by omega),
            show r2 - 1 - p.length = 0 by omega, hget] at hidx
          exact congrArg (fun b ↦ [b]) (Option.some.inj hidx)
      rwa [hveq]
    have hc_mem : c ∈ fimmelCode n L R := hc
    rw [mem_fimmelCode_iff] at hc_mem
    rcases hc_mem with ⟨r', hr', hcr'⟩
    rcases Finset.mem_Icc.mp hr' with ⟨hr'1, hr'n⟩
    rcases mem_wordConcat_iff.mp hcr' with ⟨p', hp', q', hq', rfl⟩
    have hp'len : p'.length = r' := length_eq_of_mem_left hLR hr'1 (by omega) hp'
    have hv_pref_p' : v <+: p' :=
      prefix_of_prefix_append_le (x := p') (y := q')
        ((List.prefix_append v u).trans hv_pref) (by omega)
    have hv_L1 : v ∈ L 1 := by
      by_cases hr'1_eq1 : r' = 1
      · subst hr'1_eq1
        have hvp' : v = p' := eq_of_prefix_of_length_eq hv_pref_p' (by omega)
        rwa [hvp']
      · have hfirst := (first_mem_left_one_and_last_mem_right_one hLR (by omega) (by omega)
          (Finset.mem_union_left _ hp')).1
        rcases hv_pref_p' with ⟨t', ht'⟩
        have hveq : v = [p'[0]'(by omega)] := by
          cases v with
          | nil => simp at hv1
          | cons a as =>
            simp only [List.length_cons] at hv1
            have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst has
            have hidx := congrArg (fun l : List α ↦ l[0]?) ht'
            have hget : p'[0]? = some (p'[0]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            rw [List.getElem?_append_left (by simp), hget] at hidx
            exact congrArg (fun b ↦ [b]) (Option.some.inj hidx)
        rwa [hveq]
    exact Finset.disjoint_left.mp hLR.2.1.2.1 hv_L1 hv_R1
  · intro v hvgt hvlt hv_suff ⟨c, hc, hv_pref⟩
    have := hzx_len
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    obtain ⟨w, hwlen, hw_pref_v, hw_suff_z⟩ :=
      exists_prefix_and_suffix_of_suffix_append hv_suff (by omega) (by omega)
    have hw_pref_c : w <+: c :=
      (hw_pref_v.trans (List.prefix_append v u)).trans hv_pref
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
      c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) z hz_ext
      (by omega) (by omega) w rfl hw_pref_c hw_suff_z
  · intro v hv hvlt ⟨hv_pref, hv_suff⟩
    have := hzx_len
    by_cases hv_lt_m : v.length < m
    · have hv_suff_u : v <:+ u := suffix_of_suffix_append_le hv_suff (by omega)
      have hv_pref_zx : v <+: z ++ x :=
        prefix_of_prefix_append_le hv_pref (by omega)
      by_cases hvle : v.length ≤ r1
      · by_cases hvr1 : v.length = r1
        · have hvz : v = z :=
            eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref_zx (by omega)) (by omega)
          obtain ⟨b, hb⟩ := hLR.2.1.2.2.2
          have hblen : b.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hb
          have hzb_mem : z ++ b ∈ L (r1 + 1) ∪ R (r1 + 1) :=
            mem_left_union_right_of_mem_concat hLR hr1 le_rfl (by omega)
              (by simpa [hzlen] using hz) (by simpa [hblen] using hb)
          have hzb_ext : z ++ b ∈ fimmelExtendedSet n L R := by
            rcases Finset.mem_union.mp hzb_mem with hL | hR
            · exact mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hL
            · exact mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hR
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR z.length
            (by omega) (z ++ b) hzb_ext u hu_ext
            (by simp [hzlen, hblen]) (by omega) z rfl
            (List.prefix_append z b) (hvz ▸ hv_suff_u)
        · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
            (List.length_pos_of_ne_nil hv) z hz_ext u hu_ext
            (by omega) (by omega) v rfl
            (prefix_of_prefix_append_le hv_pref_zx (by omega)) hv_suff_u
      · obtain ⟨w, hwlen, hw_suff_v, hw_pref_x⟩ :=
          exists_suffix_and_prefix_of_prefix_append hv_pref_zx (by omega) (by omega)
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
          x hx_ext u hu_ext (by omega) (by omega) w rfl
          hw_pref_x (hw_suff_v.trans hv_suff_u)
    · by_cases hv_eq_m : v.length = m
      · have hvu : v = u :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
        have hvzx : v = z ++ x :=
          eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
        exact fimmelCond3_not_eq_u_of_mem_left_split hLR hm_eq hu hr1 (by omega) hsum hz hx
          (hvzx.symm.trans hvu)
      · obtain ⟨v₁, hv₁len, hv₁_pref_v, hv₁_suff_zx⟩ :=
          exists_prefix_and_suffix_of_suffix_append hv_suff (by omega) (by omega)
        have hv₁u_pref : v₁ ++ u <+: z ++ (x ++ u) := by
          have h1 : v = v₁ ++ u := by
            rcases hv_suff with ⟨p, hp⟩
            have hplen : p.length = r1 + r2 + m - v.length := by
              have := congrArg List.length hp
              simp only [List.length_append, hzlen, hxlen, hulen] at this
              omega
            have hv_eq : v = (z ++ x).drop p.length ++ u := by
              have h2 := congrArg (List.drop p.length) hp
              rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h2
              exact h2
            have hv₁_eq : v₁ = (z ++ x).drop p.length := by
              rw [hv_eq] at hv₁_pref_v
              exact eq_of_prefix_of_length_eq
                (prefix_of_prefix_append_le hv₁_pref_v (by simp [hzlen, hxlen]; omega))
                (by simp [hzlen, hxlen]; omega)
            rw [hv₁_eq, ← hv_eq]
          rw [← h1, ← List.append_assoc]
          exact hv_pref
        rcases lt_trichotomy v₁.length r1 with hv₁_lt | hv₁_eq | hv₁_gt
        · have hv₁_pref_z : v₁ <+: z := by
            have h1 : v₁ <+: z ++ (x ++ u) := (List.prefix_append v₁ u).trans hv₁u_pref
            exact prefix_of_prefix_append_le h1 (by omega)
          by_cases hv₁_le_r2 : v₁.length ≤ r2
          · by_cases hv₁_r2 : v₁.length = r2
            · have hv₁x : v₁ = x :=
                eq_of_suffix_of_length_eq
                  (suffix_of_suffix_append_le hv₁_suff_zx (by omega)) (by omega)
              have hx_pref_z : x <+: z := hv₁x ▸ hv₁_pref_z
              rcases hx_pref_z with ⟨t, ht⟩
              have htlen : t.length = r1 - r2 := by
                have := congrArg List.length ht
                simp only [List.length_append, hxlen, hzlen] at this
                omega
              have hu_pref : u <+: (t ++ x) ++ u := by
                rw [hv₁x, ← ht] at hv₁u_pref
                rcases hv₁u_pref with ⟨s, hs⟩
                refine ⟨s, List.append_cancel_left (as := x) ?_⟩
                simpa [List.append_assoc] using hs
              exact not_prefix_append_self_of_fimmelExtendedSet hLR hu_ext
                (by simp only [List.length_append]; omega)
                (by simp only [List.length_append]; omega) hu_pref
            · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v₁.length (by omega)
                z hz_ext x hx_ext (by omega) (by omega) v₁ rfl hv₁_pref_z
                (suffix_of_suffix_append_le hv₁_suff_zx (by omega))
          · obtain ⟨v'', hv''len, hv''_pref_v₁, hv''_suff_z⟩ :=
              exists_prefix_and_suffix_of_suffix_append hv₁_suff_zx (by omega) (by omega)
            exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v''.length (by omega)
              z hz_ext z hz_ext (by omega) (by omega) v'' rfl
              (hv''_pref_v₁.trans hv₁_pref_z) hv''_suff_z
        · have hv₁_eq_z : v₁ = z := by
            have h1 : v₁ <+: z ++ (x ++ u) := (List.prefix_append v₁ u).trans hv₁u_pref
            exact eq_of_prefix_of_length_eq (prefix_of_prefix_append_le h1 (by omega)) (by omega)
          have hu_pref_xyu : u <+: x ++ u := by
            rw [hv₁_eq_z] at hv₁u_pref
            rcases hv₁u_pref with ⟨t, ht⟩
            have h1 : u ++ t = x ++ u :=
              List.append_cancel_left
                (by simpa [List.append_assoc] using ht : z ++ (u ++ t) = z ++ (x ++ u))
            exact ⟨t, h1⟩
          exact not_prefix_append_self_of_fimmelExtendedSet hLR hu_ext
            (by omega) (by omega) hu_pref_xyu
        · let v'' := (x ++ u).take (v₁.length - z.length)
          have hv₁_take : v₁ = z ++ v'' := by
            have h1 : (z ++ (x ++ u)).take v₁.length = v₁ := by
              rcases ((List.prefix_append v₁ u).trans hv₁u_pref) with ⟨t, ht⟩
              have h2 := congrArg (List.take v₁.length) ht
              rw [List.take_left] at h2
              exact h2.symm
            rw [← h1, List.take_append, List.take_of_length_le (by omega)]
          have hv''len : v''.length = v₁.length - z.length := by
            simp only [v'', List.length_take, List.length_append, hxlen, hulen]; omega
          have hv''_pref_x : v'' <+: x := by
            have h1 : v'' <+: x ++ u := List.take_prefix _ _
            exact prefix_of_prefix_append_le h1 (by omega)
          have hv''_suff_x : v'' <:+ x := by
            rw [hv₁_take] at hv₁_suff_zx
            rcases hv₁_suff_zx with ⟨p, hp⟩
            have hplen : p.length = x.length - v''.length := by
              have := congrArg List.length hp; simp only [List.length_append] at this; omega
            have hpz_eq : p ++ z = z ++ x.take p.length := by
              have h1 := congrArg (List.take (p.length + z.length)) hp
              rw [← List.append_assoc, ← show (p ++ z).length = p.length + z.length by simp,
                List.take_left, List.take_append,
                List.take_of_length_le (by simp [hplen, hxlen])] at h1
              simpa using h1
            have hdrop := congrArg (List.drop (p.length + z.length)) hp
            rw [← List.append_assoc, ← show (p ++ z).length = p.length + z.length by simp,
              List.drop_left, hpz_eq, List.drop_append] at hdrop
            have hsub_len : (z ++ x.take p.length).length - z.length = p.length := by
              simp [List.length_take, hplen]
            rw [hsub_len, List.drop_eq_nil_of_le (by simp), List.nil_append] at hdrop
            exact ⟨x.take p.length, by rw [hdrop, List.take_append_drop]⟩
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v''.length (by omega)
            x hx_ext x hx_ext (by omega) (by omega) v'' rfl
            hv''_pref_x hv''_suff_x

end MaximalityEvenLayer

end Papers.arxiv_2307_12593
