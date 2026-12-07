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

public import Papers.arxiv_2307_12593.MaximalityEvenLayer

/-!
# Binary Even-Length Necessity Conditions for Maximal Codes in $\mathcal{M}_{q,n}$

This module completes the necessity direction of Theorem 3 (`\label{theorem:characterization}`,
lines 433–493) of Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v2`) by establishing the
binary even-length middle-layer conditions (iii)–(iv) (`fimmelCond3_of_isMaximal`) and assembling
`fimmelCondition_of_isMaximal`.

## Main declarations

- `Papers.arxiv_2307_12593.fimmelCondition_of_isMaximal`: Necessity direction (Step 1) of
  Theorem 3 characterizing maximality of codes in $\mathcal{M}_{q,n}$.

## Source correspondence

- `main.tex`:
  - Theorem 3 (`lines 433–493`) —
    `fimmelCondition_of_isMaximal`.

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

section MaximalityEvenNecessity

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma fimmelCond3_triple_left_contra {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hm_eq : n = m + m) (hm2 : 2 ≤ m) {u : List α} (hu : u ∈ L m)
    (hulen : u.length = m) (hu_ext : u ∈ fimmelExtendedSet n L R)
    (hu_not_suff : ¬ IsSuffixInCode (fimmelCode n L R) u)
    (hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) u)
    (hLm1_0 : L (m - 1) = ∅)
    (hnot_yu_all : ∀ y ∈ L 1, ¬ IsPrefixInCode (fimmelCode n L R) (y ++ u))
    (j : ℕ) (hj : j ∈ Finset.Icc 1 (m - 2))
    (x y z : List α) (hx : x ∈ L j) (hy : y ∈ L 1) (hz : z ∈ L (m - 1 - j))
    (hnot_xyu : ¬ IsPrefixInCode (fimmelCode (m + m) L R) (x ++ y ++ u)) : False := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm2⟩
  have hnot_yu : ¬ IsPrefixInCode C (y ++ u) := hnot_yu_all y hy
  have hzlen : z.length = m - 1 - j := length_eq_of_mem_left hLR (by omega) (by omega) hz
  have hz_ext : z ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hz
  have hxlen : x.length = j := length_eq_of_mem_left hLR hj1 (by omega) hx
  have hylen : y.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) hy
  have hxy_len : (x ++ y).length = j + 1 := by
    simp only [List.length_append, hxlen, hylen]
  have hzxy_len : (z ++ (x ++ y)).length = m := by
    simp only [List.length_append, hzlen, hxlen, hylen]; omega
  have hxy_len' : x.length + y.length = j + 1 := by omega
  have hzxy_len' : z.length + (x.length + y.length) = m := by omega
  have hx_ext : x ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR hj1 (by omega) hx
  have hy_ext : y ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR le_rfl (by omega) hy
  have hnot_xyu_C : ¬ IsPrefixInCode C (x ++ y ++ u) := by
    simpa [C, hm_eq] using hnot_xyu
  have := hzlen; have := hxlen; have := hylen; have := hulen
  have hzx_y_ne_u : z ++ (x ++ y) ≠ u := by
    intro heq
    have hu_decomp : u ∈ L m ∪ R m := Finset.mem_union_left _ hu
    rw [(hLR.2.2 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1] at hu_decomp
    rcases Finset.mem_biUnion.mp hu_decomp with ⟨r, hr, hpr⟩
    rcases Finset.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
    rcases mem_wordConcat_iff.mp hpr with ⟨p, hp, q, hq, hpq⟩
    have hplen : p.length = r := length_eq_of_mem_left hLR hr_lo (by omega) hp
    have hqlen : q.length = m - r := length_eq_of_mem_right hLR (by omega) (by omega) hq
    have := hxy_len
    by_cases hrm1 : r = m - 1
    · subst hrm1
      have hp_eq : p = z ++ x := by
        have h1 : p ++ q = (z ++ x) ++ y := by
          simpa [List.append_assoc] using hpq.trans heq.symm
        exact eq_of_prefix_of_length_eq
          (prefix_of_prefix_append_le (x := z ++ x) (y := y) ⟨q, h1⟩
            (by simp only [List.length_append]; omega))
          (by simp only [List.length_append]; omega)
      rw [hp_eq] at hp
      rw [hLm1_0] at hp
      simp at hp
    · have hp_pref_zx : p <+: z ++ x :=
        prefix_of_prefix_append_le (x := z ++ x) (y := y)
          ⟨q, by simpa [List.append_assoc] using hpq.trans heq.symm⟩
          (by simp only [List.length_append]; omega)
      rcases hp_pref_zx with ⟨t, ht⟩
      have htlen : t.length = m - 1 - r := by
        have := congrArg List.length ht
        simp only [List.length_append, hplen, hzlen, hxlen] at this
        omega
      have ht_pref_q : t <+: q := by
        have h1 : p ++ (t ++ y) = p ++ q := by
          have h2 : (p ++ t) ++ y = p ++ q := by rw [ht, List.append_assoc, heq, ← hpq]
          simpa [List.append_assoc] using h2
        exact ⟨y, List.append_cancel_left h1⟩
      by_cases htle : t.length ≤ j
      · by_cases htj : t.length = j
        · have htx : t = x :=
            eq_of_suffix_of_length_eq
              (suffix_of_suffix_append_le (x := z) (y := x) ⟨p, ht⟩ (by omega)) (by omega)
          have hpz : p = z :=
            List.append_cancel_right (by simpa [htx] using ht : p ++ x = z ++ x)
          have hqxy : q = x ++ y :=
            List.append_cancel_left
              (by simpa [hpz, List.append_assoc] using hpq.trans heq.symm :
                z ++ q = z ++ (x ++ y))
          have hq_decomp := (hLR.2.2 (m - r)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
          have hq_mem : q ∈ L (m - r) ∪ R (m - r) := Finset.mem_union_right _ hq
          rw [hq_decomp, Finset.mem_biUnion] at hq_mem
          rcases hq_mem with ⟨k, hk, hkq⟩
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
          rcases mem_wordConcat_iff.mp hkq with ⟨a, ha, b, hb, hab_eq⟩
          have halen : a.length = k := length_eq_of_mem_left hLR hk1 (by omega) ha
          have hblen : b.length = m - r - k :=
            length_eq_of_mem_right hLR (by omega) (by omega) hb
          rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | hkj_lt
          · have hax : a = x :=
              eq_of_prefix_of_length_eq
                (prefix_of_prefix_append_le ⟨b, hab_eq.trans hqxy⟩ (by omega)) (by omega)
            have hby : b = y :=
              List.append_cancel_left
                (by simpa [hax] using hab_eq.trans hqxy : x ++ b = x ++ y)
            exact Finset.disjoint_left.mp hLR.2.1.2.1 hy
              (hby ▸ (by convert hb using 2; omega))
          · have hlast := (first_mem_left_one_and_last_mem_right_one hLR
              (k := m - r - k) (by omega) (by omega)
              (Finset.mem_union_right _ hb)).2
            have hidx := congrArg (fun l : List α ↦ l[m - r - 1]?) (hab_eq.trans hqxy)
            rw [List.getElem?_append_right (by omega),
              List.getElem?_append_right (by omega),
              List.getElem?_eq_getElem (by omega),
              List.getElem?_eq_getElem (by omega)] at hidx
            have helem : b[m - r - k - 1]'(by omega) = y[0]'(by omega) := by
              have h1 := Option.some.inj hidx
              convert h1 using 2 <;> omega
            have hby_eq : [b[m - r - k - 1]'(by omega)] = y := by
              cases y with
              | nil => simp at hylen
              | cons y0 ys0 =>
                simp only [List.length_cons] at hylen
                have hnil : ys0 = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hnil
                simpa using helem
            exact Finset.disjoint_left.mp hLR.2.1.2.1 hy (hby_eq ▸ hlast)
        · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR t.length (by omega)
            q (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hq)
            x hx_ext (by omega) (by omega) t rfl ht_pref_q
            (suffix_of_suffix_append_le (x := z) (y := x) ⟨p, ht⟩ (by omega))
      · obtain ⟨s, hslen, hs_pref_t, hs_suff_z⟩ :=
          exists_prefix_and_suffix_of_suffix_append (x := z) (y := x) ⟨p, ht⟩
            (by omega) (by omega)
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length (by omega)
          q (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hq)
          z hz_ext (by omega) (by omega) s rfl (hs_pref_t.trans ht_pref_q) hs_suff_z
  refine fimmelCond3_contra_append_u hLR hmax hm_eq hulen hu_ext hu_not_suff hnot_pref
    (z ++ (x ++ y)) (x ++ y)
    hzxy_len
    (List.suffix_append z (x ++ y)) (by omega)
    (by omega) hnot_xyu_C
    (fun ⟨c, hc, hsuff⟩ ↦
      not_isSuffixInCode_of_mem_left hLR le_rfl (by omega) hy
        ⟨c, hc, (List.suffix_append (z ++ x) y).trans (by simpa [List.append_assoc] using hsuff)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv hvlt hv_pref ⟨c, hc, hv_suff⟩
    have := hzxy_len; have := hxy_len
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    by_cases hvle1 : v.length ≤ m - 1 - j
    · by_cases hv_eq_z : v.length = m - 1 - j
      · have hvz : v = z :=
          eq_of_prefix_of_length_eq
            (prefix_of_prefix_append_le (x := z) (y := x ++ y) hv_pref
              (by simp only [hzlen]; omega))
            (by simp only [hzlen, hv_eq_z])
        exact not_isSuffixInCode_of_mem_left (hm_eq ▸ hLR) (by omega) (by omega) hz
          ⟨c, by simpa [C, hm_eq] using hc, hvz ▸ hv_suff⟩
      · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
          (List.length_pos_of_ne_nil hv) z hz_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
          (by simp only [hzlen]; omega) (by simp only [hclen]; omega) v rfl
          (prefix_of_prefix_append_le (x := z) (y := x ++ y) hv_pref
            (by simp only [hzlen]; omega)) hv_suff
    · by_cases hv_eq_m1 : v.length = m - 1
      · have hv_eq_zx : v = z ++ x := by
          have h1 : v <+: (z ++ x) ++ y := by simpa [List.append_assoc] using hv_pref
          exact eq_of_prefix_of_length_eq
            (prefix_of_prefix_append_le (x := z ++ x) (y := y) h1
              (by simp only [List.length_append, hzlen, hxlen]; omega))
            (by simp only [List.length_append, hzlen, hxlen]; omega)
        exact not_isSuffixInCode_of_mem_left (hm_eq ▸ hLR) hj1 (by omega) hx
          ⟨c, by simpa [C, hm_eq] using hc,
            (List.suffix_append z x).trans (hv_eq_zx ▸ hv_suff)⟩
      · obtain ⟨w, hwlen, hw_suff_v, hw_pref_xy⟩ :=
          exists_suffix_and_prefix_of_prefix_append (x := z) (y := x ++ y) hv_pref
            (by omega) (by simp only [List.length_append]; omega)
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length
          (by simp only [hwlen, hzlen]; omega)
          x hx_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
          (by simp only [hwlen, hzlen, hxlen]; omega)
          (by simp only [hwlen, hzlen, hclen]; omega) w rfl
          (prefix_of_prefix_append_le (x := x) (y := y) hw_pref_xy
            (by simp only [hxlen]; omega))
          (hw_suff_v.trans hv_suff)
  · intro v hv2 hvlt_xy hv_suff ⟨c, hc, hv_pref⟩
    have := hzxy_len; have := hxy_len
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    obtain ⟨w, hwlen, hw_pref_v, hw_suff_x⟩ :=
      exists_prefix_and_suffix_of_suffix_append (x := x) (y := y) hv_suff
        (by simp only [List.length_append, hxlen, hylen] at hvlt_xy ⊢; omega)
        (by simp only [hxlen]; omega)
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length
      (by simp only [hwlen, hylen]; omega)
      c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) x hx_ext
      (by simp only [hwlen, hylen, hclen]; omega)
      (by simp only [hwlen, hylen, hxlen]; omega)
      w rfl (hw_pref_v.trans hv_pref) hw_suff_x
  · intro v hv1 hv_suff
    have := hzxy_len; have := hxy_len
    have hvy : v = y :=
      eq_of_suffix_of_length_eq
        (suffix_of_suffix_append_le
          (suffix_of_suffix_append_le hv_suff (by omega))
          (by omega))
        (by omega)
    exact hvy ▸ hnot_yu
  · intro v hvgt hvlt hv_suff ⟨c, hc, hv_pref⟩
    have := hzxy_len; have := hxy_len
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    obtain ⟨w, hwlen, hw_pref_v, hw_suff_z⟩ :=
      exists_prefix_and_suffix_of_suffix_append (x := z) (y := x ++ y) hv_suff
        (by omega) (by simp only [List.length_append]; omega)
    have hw_pref_c : w <+: c :=
      (hw_pref_v.trans (List.prefix_append v u)).trans hv_pref
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
      c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) z hz_ext
      (by omega) (by omega) w rfl hw_pref_c hw_suff_z
  · intro v hv hvlt ⟨hv_pref, hv_suff⟩
    have := hzxy_len; have := hxy_len
    by_cases hv_lt_m : v.length < m
    · have hv_suff_u : v <:+ u := suffix_of_suffix_append_le hv_suff (by omega)
      have hv_pref_zxy : v <+: z ++ (x ++ y) :=
        prefix_of_prefix_append_le hv_pref (by omega)
      by_cases hvle1 : v.length ≤ m - 1 - j
      · by_cases hv_eq1 : v.length = m - 1 - j
        · have hvz : v = z :=
            eq_of_prefix_of_length_eq
              (prefix_of_prefix_append_le hv_pref_zxy (by omega)) (by omega)
          obtain ⟨b, hb⟩ := hLR.2.1.2.2.2
          have hblen : b.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hb
          have hzb_mem : z ++ b ∈ L (m - j) ∪ R (m - j) := by
            have h1 := mem_left_union_right_of_mem_concat hLR (i := m - 1 - j) (j := 1)
              (by omega) le_rfl (by omega) hz hb
            convert h1 using 3 <;> omega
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
            (prefix_of_prefix_append_le hv_pref_zxy (by omega)) hv_suff_u
      · by_cases hv_eq_m1 : v.length = m - 1
        · have hv_eq_zx : v = z ++ x := by
            have h1 : v <+: (z ++ x) ++ y := by simpa [List.append_assoc] using hv_pref_zxy
            exact eq_of_prefix_of_length_eq
              (prefix_of_prefix_append_le (x := z ++ x) (y := y) h1
                (by simp only [List.length_append, hzlen, hxlen]; omega))
              (by simp only [List.length_append, hzlen, hxlen]; omega)
          have hzx_suff_u : z ++ x <:+ u := hv_eq_zx ▸ hv_suff_u
          have hu_decomp : u ∈ L m ∪ R m := Finset.mem_union_left _ hu
          rw [(hLR.2.2 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1] at hu_decomp
          rcases Finset.mem_biUnion.mp hu_decomp with ⟨r, hr, hpr⟩
          rcases Finset.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
          rcases mem_wordConcat_iff.mp hpr with ⟨p, hp, q, hq, hpq⟩
          have hplen : p.length = r := length_eq_of_mem_left hLR hr_lo (by omega) hp
          have hqlen : q.length = m - r :=
            length_eq_of_mem_right hLR (by omega) (by omega) hq
          have hp_ext : p ∈ fimmelExtendedSet n L R :=
            mem_fimmelExtendedSet_of_mem_left hLR hr_lo (by omega) hp
          have hq_ext : q ∈ fimmelExtendedSet n L R :=
            mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hq
          rcases lt_trichotomy r (m - j) with hr_lt | hr_eq | hr_gt
          · by_cases hr1 : r = 1
            · subst hr1
              have hzx_eq_q : z ++ x = q :=
                eq_of_suffix_of_length_eq
                  (suffix_of_suffix_append_le (x := p) (y := q) (hpq ▸ hzx_suff_u)
                    (by simp only [List.length_append, hzlen, hxlen, hqlen]; omega))
                  (by simp only [List.length_append, hzlen, hxlen, hqlen]; omega)
              have hq_mem : q ∈ L (m - 1) ∪ R (m - 1) := Finset.mem_union_right _ hq
              rw [(hLR.2.2 (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1,
                Finset.mem_biUnion] at hq_mem
              rcases hq_mem with ⟨r', hr', hpr'⟩
              rcases Finset.mem_Icc.mp hr' with ⟨hr'_lo, hr'_hi⟩
              rcases mem_wordConcat_iff.mp hpr' with ⟨p', hp', q', hq', hpq'⟩
              have hp'len : p'.length = r' :=
                length_eq_of_mem_left hLR hr'_lo (by omega) hp'
              have hq'len : q'.length = m - 1 - r' :=
                length_eq_of_mem_right hLR (by omega) (by omega) hq'
              have hp'q'_eq : p' ++ q' = z ++ x := hpq'.trans hzx_eq_q.symm
              rcases lt_trichotomy r' (m - 1 - j) with hr'_lt | hr'_eq | hr'_gt
              · obtain ⟨s, hslen, hs_pref_q', hs_suff_z⟩ :=
                  exists_prefix_and_suffix_of_suffix_append (x := z) (y := x)
                    ⟨p', hp'q'_eq⟩
                    (by simp only [hq'len, hxlen]; omega)
                    (by simp only [hq'len, hzlen, hxlen]; omega)
                exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length
                  (by omega)
                  q' (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hq')
                  z hz_ext (by omega) (by omega) s rfl hs_pref_q' hs_suff_z
              · subst hr'_eq
                have hq'x : q' = x :=
                  eq_of_suffix_of_length_eq
                    (suffix_of_suffix_append_le (x := z) (y := x) ⟨p', hp'q'_eq⟩
                      (by omega))
                    (by omega)
                exact Finset.disjoint_left.mp
                  (disjoint_left_right hLR hj1 (by omega)) hx
                  (hq'x ▸ (by convert hq' using 2; omega))
              · obtain ⟨s, hslen, hs_suff_p', hs_pref_x⟩ :=
                  exists_suffix_and_prefix_of_prefix_append (x := z) (y := x)
                    ⟨q', hp'q'_eq⟩
                    (by simp only [hp'len, hzlen]; omega)
                    (by simp only [hp'len, hzlen, hxlen]; omega)
                exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length
                  (by omega)
                  x hx_ext
                  p' (mem_fimmelExtendedSet_of_mem_left hLR hr'_lo (by omega) hp')
                  (by omega) (by omega) s rfl hs_pref_x hs_suff_p'
            · rcases hzx_suff_u with ⟨a, ha⟩
              have hq_suff_zx : q <:+ z ++ x :=
                suffix_of_suffix_append_le (x := a) (y := z ++ x)
                  ⟨p, hpq.trans ha.symm⟩ (by simp only [List.length_append]; omega)
              obtain ⟨s, hslen, hs_pref_q, hs_suff_z⟩ :=
                exists_prefix_and_suffix_of_suffix_append (x := z) (y := x)
                  hq_suff_zx
                  (by simp only [hqlen, hxlen]; omega)
                  (by simp only [hqlen, hzlen, hxlen]; omega)
              exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length
                (by omega) q hq_ext z hz_ext (by omega) (by omega) s rfl hs_pref_q hs_suff_z
          · subst hr_eq
            have hx_suff_u : x <:+ u := (List.suffix_append z x).trans hzx_suff_u
            have hqx : q = x :=
              (eq_of_suffix_of_length_eq
                (suffix_of_suffix_append_le (x := p) (y := q) (hpq ▸ hx_suff_u)
                  (by simp only [hxlen, hqlen]; omega))
                (by omega)).symm
            exact Finset.disjoint_left.mp
              (disjoint_left_right hLR hj1 (by omega)) hx
              (hqx ▸ (by convert hq using 2; omega))
          · have hx_suff_u : x <:+ u := (List.suffix_append z x).trans hzx_suff_u
            rcases hx_suff_u with ⟨a, ha⟩
            have halen : a.length = m - j := by
              have := congrArg List.length ha
              simp only [List.length_append, hxlen, hulen] at this
              omega
            obtain ⟨s, hslen, hs_suff_p, hs_pref_x⟩ :=
              exists_suffix_and_prefix_of_prefix_append (x := a) (y := x)
                ⟨q, hpq.trans ha.symm⟩
                (by simp only [hplen, halen]; omega)
                (by simp only [hplen, halen, hxlen]; omega)
            exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length
              (by omega) x hx_ext p hp_ext (by omega) (by omega) s rfl hs_pref_x hs_suff_p
        · obtain ⟨w, hwlen, hw_suff_v, hw_pref_xy⟩ :=
            exists_suffix_and_prefix_of_prefix_append (x := z) (y := x ++ y) hv_pref_zxy
              (by omega) (by simp only [List.length_append]; omega)
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length
            (by simp only [hwlen, hzlen]; omega)
            x hx_ext u hu_ext
            (by simp only [hwlen, hzlen, hxlen]; omega)
            (by simp only [hwlen, hzlen, hulen]; omega) w rfl
            (prefix_of_prefix_append_le (x := x) (y := y) hw_pref_xy
              (by simp only [hxlen]; omega))
            (hw_suff_v.trans hv_suff_u)
    · by_cases hv_eq_m : v.length = m
      · have hvu : v = u :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
        have hvzxy : v = z ++ (x ++ y) :=
          eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
        exact hzx_y_ne_u (hvzxy.symm.trans hvu)
      · obtain ⟨v₁, hv₁len, hv₁_pref_v, hv₁_suff_zxy⟩ :=
          exists_prefix_and_suffix_of_suffix_append (x := z ++ (x ++ y)) (y := u) hv_suff
            (by omega) (by omega)
        have hv₁u_pref : v₁ ++ u <+: z ++ ((x ++ y) ++ u) := by
          have h1 : v = v₁ ++ u := by
            rcases hv_suff with ⟨p, hp⟩
            have hplen : p.length = (m - 1 - j) + (j + 1) + m - v.length := by
              have := congrArg List.length hp
              simp only [List.length_append, hzlen, hxlen, hylen, hulen] at this
              omega
            have hv_eq : v = (z ++ (x ++ y)).drop p.length ++ u := by
              have h2 := congrArg (List.drop p.length) hp
              rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h2
              exact h2
            have hv₁_eq : v₁ = (z ++ (x ++ y)).drop p.length := by
              rw [hv_eq] at hv₁_pref_v
              exact eq_of_prefix_of_length_eq
                (prefix_of_prefix_append_le hv₁_pref_v (by simp; omega))
                (by simp; omega)
            rw [hv₁_eq, ← hv_eq]
          rw [← h1, ← List.append_assoc]
          exact hv_pref
        rcases lt_trichotomy v₁.length (m - 1 - j) with hv₁_lt | hv₁_eq | hv₁_gt
        · have hv₁_pref_z : v₁ <+: z := by
            have h1 : v₁ <+: z ++ ((x ++ y) ++ u) := (List.prefix_append v₁ u).trans hv₁u_pref
            exact prefix_of_prefix_append_le h1 (by omega)
          rcases hv₁_pref_z with ⟨z', hz'⟩
          have hz'len : z'.length = m - 1 - j - v₁.length := by
            have := congrArg List.length hz'
            simp only [List.length_append, hzlen] at this
            omega
          have hu_pref_z'xyu : u <+: (z' ++ (x ++ y)) ++ u := by
            rw [← hz'] at hv₁u_pref
            rcases hv₁u_pref with ⟨t, ht⟩
            refine ⟨t, List.append_cancel_left (as := v₁) ?_⟩
            simpa [List.append_assoc] using (ht : (v₁ ++ u) ++ t = (v₁ ++ z') ++ ((x ++ y) ++ u))
          exact not_prefix_append_self_of_fimmelExtendedSet hLR hu_ext
            (by simp only [List.length_append, hz'len, hxlen, hylen]; omega)
            (by simp only [List.length_append, hz'len, hxlen, hylen, hulen]; omega)
            hu_pref_z'xyu
        · have hv₁_eq_z : v₁ = z := by
            have h1 : v₁ <+: z ++ ((x ++ y) ++ u) := (List.prefix_append v₁ u).trans hv₁u_pref
            exact eq_of_prefix_of_length_eq (prefix_of_prefix_append_le h1 (by omega)) (by omega)
          have hu_pref_xyu : u <+: (x ++ y) ++ u := by
            rw [hv₁_eq_z] at hv₁u_pref
            rcases hv₁u_pref with ⟨t, ht⟩
            have h1 : u ++ t = (x ++ y) ++ u :=
              List.append_cancel_left
                (by simpa [List.append_assoc] using ht : z ++ (u ++ t) = z ++ ((x ++ y) ++ u))
            exact ⟨t, h1⟩
          exact not_prefix_append_self_of_fimmelExtendedSet hLR hu_ext
            (by omega) (by omega) hu_pref_xyu
        · let v'' := ((x ++ y) ++ u).take (v₁.length - z.length)
          have hv₁_take : v₁ = z ++ v'' := by
            have h1 : (z ++ ((x ++ y) ++ u)).take v₁.length = v₁ := by
              rcases ((List.prefix_append v₁ u).trans hv₁u_pref) with ⟨t, ht⟩
              have h2 := congrArg (List.take v₁.length) ht
              rw [List.take_left] at h2
              exact h2.symm
            rw [← h1, List.take_append, List.take_of_length_le (by omega)]
          have hv''len : v''.length = v₁.length - z.length := by
            simp only [v'', List.length_take, List.length_append, hxlen, hylen, hulen]; omega
          have hv''_pref_xy : v'' <+: x ++ y := by
            have h1 : v'' <+: (x ++ y) ++ u := List.take_prefix _ _
            exact prefix_of_prefix_append_le h1 (by omega)
          have hv''_suff_xy : v'' <:+ x ++ y := by
            rw [hv₁_take] at hv₁_suff_zxy
            rcases hv₁_suff_zxy with ⟨p, hp⟩
            have hplen : p.length = (x ++ y).length - v''.length := by
              have := congrArg List.length hp
              simp only [List.length_append, hxlen, hylen] at this ⊢
              omega
            have hpz_eq : p ++ z = z ++ (x ++ y).take p.length := by
              have h1 := congrArg (List.take (p.length + z.length)) hp
              rw [← List.append_assoc, ← show (p ++ z).length = p.length + z.length by simp,
                List.take_left, List.take_append,
                List.take_of_length_le (by simp [hplen, hxlen, hylen])] at h1
              simpa using h1
            have hdrop := congrArg (List.drop (p.length + z.length)) hp
            rw [← List.append_assoc, ← show (p ++ z).length = p.length + z.length by simp,
              List.drop_left, hpz_eq, List.drop_append] at hdrop
            have hsub_len : (z ++ (x ++ y).take p.length).length - z.length = p.length := by
              simp [List.length_take, hplen, hxlen, hylen]
            rw [hsub_len, List.drop_eq_nil_of_le (by simp), List.nil_append] at hdrop
            exact ⟨(x ++ y).take p.length, by rw [hdrop, List.take_append_drop]⟩
          by_cases hv''1 : v''.length = 1
          · have hv''_y : v'' = y :=
              eq_of_suffix_of_length_eq
                (suffix_of_suffix_append_le (x := x) (y := y) hv''_suff_xy (by omega))
                (by omega)
            have hyu_pref_xyu : y ++ u <+: x ++ (y ++ u) := by
              have h1 : z ++ (y ++ u) <+: z ++ (x ++ (y ++ u)) := by
                have hv_eq_zyu : v = z ++ (y ++ u) := by
                  have hlen_eq : v.length = (z ++ (y ++ u)).length := by
                    simp only [List.length_append, hzlen, hylen, hulen]; omega
                  have hv_pref_zyu : v <+: z ++ (y ++ u) := by
                    have hv_eq_v1u : v = (z ++ y) ++ u := by
                      rcases hv_suff with ⟨p, hp⟩
                      have hplen : p.length = (m - 1 - j) + (j + 1) + m - v.length := by
                        have := congrArg List.length hp
                        simp only [List.length_append, hzlen, hxlen, hylen, hulen] at this
                        omega
                      have hv_eq' : v = (z ++ (x ++ y)).drop p.length ++ u := by
                        have h2 := congrArg (List.drop p.length) hp
                        rw [List.drop_left,
                          List.drop_append_of_le_length
                            (by simp only [List.length_append, hzlen, hxlen, hylen]; omega)] at h2
                        exact h2
                      have hv1_eq' : v₁ = (z ++ (x ++ y)).drop p.length := by
                        rw [hv_eq'] at hv₁_pref_v
                        exact eq_of_prefix_of_length_eq
                          (prefix_of_prefix_append_le
                            (x := (z ++ (x ++ y)).drop p.length) (y := u) hv₁_pref_v
                            (by simp only [List.length_drop, List.length_append,
                              hzlen, hxlen, hylen]; omega))
                          (by simp only [List.length_drop, List.length_append,
                            hzlen, hxlen, hylen]; omega)
                      rw [hv_eq', ← hv1_eq', hv₁_take, hv''_y]
                    simp [hv_eq_v1u, List.append_assoc]
                  exact eq_of_prefix_of_length_eq hv_pref_zyu hlen_eq
                simpa [hv_eq_zyu, List.append_assoc] using hv_pref
              rcases h1 with ⟨t, ht⟩
              exact ⟨t, List.append_cancel_left
                (by simpa [List.append_assoc] using ht :
                  z ++ (y ++ u ++ t) = z ++ (x ++ (y ++ u)))⟩
            have hx_pref_yu : x <+: y ++ u := by
              rcases hyu_pref_xyu with ⟨t, ht⟩
              have h1 := congrArg (List.take x.length) ht
              rw [List.take_append_of_le_length (by simp [hxlen, hylen, hulen]; omega),
                List.take_left] at h1
              refine ⟨(y ++ u).drop x.length, ?_⟩
              have h2 := List.take_append_drop x.length (y ++ u)
              rwa [h1] at h2
            have hy_pref_x : y <+: x := by
              rcases hx_pref_yu with ⟨t, ht⟩
              have h1 := congrArg (List.take y.length) ht
              rw [List.take_append_of_le_length (by omega), List.take_left] at h1
              refine ⟨x.drop y.length, ?_⟩
              have h2 := List.take_append_drop y.length x
              rwa [h1] at h2
            by_cases hj1_eq : j = 1
            · have hy_eq_x : y = x := eq_of_prefix_of_length_eq hy_pref_x (by omega)
              rw [hy_eq_x] at hyu_pref_xyu
              rcases hyu_pref_xyu with ⟨t, ht⟩
              have hu_pref_xu : u <+: x ++ u :=
                ⟨t, List.append_cancel_left
                  (by simpa [List.append_assoc] using ht : x ++ (u ++ t) = x ++ (x ++ u))⟩
              exact not_prefix_append_self_of_fimmelExtendedSet hLR hu_ext
                (by omega) (by omega) hu_pref_xu
            · have hdrop_pref_u : x.drop 1 <+: u := by
                have hx_split : y ++ x.drop 1 = x := by
                  rcases hy_pref_x with ⟨s, hs⟩
                  have hs_eq : x.drop 1 = s := by
                    have h2 := congrArg (List.drop 1) hs
                    rw [show (1 : ℕ) = y.length from hylen.symm] at h2
                    rw [List.drop_left] at h2
                    rw [hylen] at h2
                    exact h2.symm
                  rwa [hs_eq]
                rw [← hx_split] at hx_pref_yu
                rcases hx_pref_yu with ⟨t, ht⟩
                exact ⟨t, List.append_cancel_left
                  (by simpa [List.append_assoc] using ht : y ++ (x.drop 1 ++ t) = y ++ u)⟩
              exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR (x.drop 1).length
                (by simp only [List.length_drop, hxlen]; omega) u hu_ext x hx_ext
                (by simp only [List.length_drop, hxlen, hulen]; omega)
                (by simp only [List.length_drop, hxlen]; omega)
                (x.drop 1) rfl hdrop_pref_u (List.drop_suffix 1 x)
          · obtain ⟨w, hwlen, hw_pref_v'', hw_suff_x⟩ :=
              exists_prefix_and_suffix_of_suffix_append (x := x) (y := y)
                hv''_suff_xy (by omega) (by omega)
            exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
              x hx_ext x hx_ext (by omega) (by omega) w rfl
              (hw_pref_v''.trans
                (prefix_of_prefix_append_le (x := x) (y := y) hv''_pref_xy (by omega)))
              hw_suff_x

private lemma fimmelCond3_left_m1_empty {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hm_eq : n = m + m) (hm2 : 2 ≤ m) {u : List α}
    (hLm : L m = {u}) (hRm0 : R m = ∅)
    (hulen : u.length = m) (hu_ext : u ∈ fimmelExtendedSet n L R)
    (hu_not_suff : ¬ IsSuffixInCode (fimmelCode n L R) u)
    (hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) u)
    {z y : List α} (hz : z ∈ L (m - 1)) (hy : y ∈ L 1)
    (hnot_yu : ¬ IsPrefixInCode (fimmelCode n L R) (y ++ u)) : False := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  have hzlen : z.length = m - 1 := length_eq_of_mem_left hLR (by omega) (by omega) hz
  have hz_ext : z ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hz
  have hylen : y.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) hy
  have hzylen : (z ++ y).length = m := by simp [hzlen, hylen]; omega
  obtain ⟨b, hb⟩ := hLR.2.1.2.2.2
  have hblen : b.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hb
  have hzb_eq_u : z ++ b = u := by
    have h1 := mem_left_union_right_of_mem_concat hLR (i := m - 1) (j := 1)
      (by omega) le_rfl (by omega) hz hb
    rw [show m - 1 + 1 = m by omega, hLm, hRm0, Finset.union_empty, Finset.mem_singleton] at h1
    exact h1
  refine fimmelCond3_contra_append_u hLR hmax hm_eq hulen hu_ext hu_not_suff hnot_pref
    (z ++ y) y hzylen (List.suffix_append z y) (by omega) (by omega) hnot_yu
    ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, hc, hzy_suff⟩
    have hy_suff_c : y <:+ c := (List.suffix_append z y).trans hzy_suff
    have hc_mem : c ∈ fimmelCode n L R := hc
    rw [mem_fimmelCode_iff] at hc_mem
    rcases hc_mem with ⟨r', hr', hcr'⟩
    rcases Finset.mem_Icc.mp hr' with ⟨hr'1, hr'n⟩
    rcases mem_wordConcat_iff.mp hcr' with ⟨p', hp', q', hq', rfl⟩
    have hq'len : q'.length = n - r' := length_eq_of_mem_right hLR (by omega) (by omega) hq'
    have hy_suff_q' : y <:+ q' :=
      suffix_of_suffix_append_le (x := p') (y := q') hy_suff_c (by simp [hylen, hq'len]; omega)
    have hy_R1 : y ∈ R 1 := by
      by_cases hq'1 : n - r' = 1
      · have hyq' : y = q' := eq_of_suffix_of_length_eq hy_suff_q' (by omega)
        rwa [hyq', ← hq'1]
      · have hlast := (first_mem_left_one_and_last_mem_right_one hLR (by omega) (by omega)
          (Finset.mem_union_right _ hq')).2
        rcases hy_suff_q' with ⟨p, hp⟩
        have hplen : p.length = n - r' - 1 := by
          have := congrArg List.length hp
          simp only [List.length_append, hylen, hq'len] at this
          omega
        have hyeq : y = [q'[n - r' - 1]'(by omega)] := by
          cases y with
          | nil => simp at hylen
          | cons a as =>
            simp only [List.length_cons] at hylen
            have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst has
            have hidx := congrArg (fun l : List α ↦ l[n - r' - 1]?) hp
            have hget : q'[n - r' - 1]? = some (q'[n - r' - 1]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            rw [List.getElem?_append_right (by omega),
              show n - r' - 1 - p.length = 0 by omega, hget] at hidx
            exact congrArg (fun d ↦ [d]) (Option.some.inj hidx)
        rwa [hyeq]
    exact Finset.disjoint_left.mp hLR.2.1.2.1 hy hy_R1
  · intro v hv hvlt hv_pref ⟨c, hc, hv_suff⟩
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    by_cases hvz_eq : v.length = m - 1
    · have hvz : v = z :=
        eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
      exact not_isSuffixInCode_of_mem_left (hm_eq ▸ hLR) (by omega) (by omega) hz
        ⟨c, by simpa [C, hm_eq] using hc, hvz ▸ hv_suff⟩
    · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
        (List.length_pos_of_ne_nil hv) z hz_ext c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
        (by omega) (by omega) v rfl (prefix_of_prefix_append_le hv_pref (by omega)) hv_suff
  · intro v hv2 hvlt
    simp only [hylen] at hvlt
    omega
  · intro v hv1 hv_suff
    have hvy : v = y :=
      eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
    exact hvy ▸ hnot_yu
  · intro v hvgt hvlt hv_suff ⟨c, hc, hv_pref⟩
    have hclen : c.length = m + m := hm_eq ▸ length_eq_of_mem_fimmelCode hLR hc
    obtain ⟨w, hwlen, hw_pref_v, hw_suff_z⟩ :=
      exists_prefix_and_suffix_of_suffix_append hv_suff (by omega) (by omega)
    have hw_pref_c : w <+: c :=
      (hw_pref_v.trans (List.prefix_append v u)).trans hv_pref
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
      c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc) z hz_ext
      (by omega) (by omega) w rfl hw_pref_c hw_suff_z
  · intro v hv hvlt ⟨hv_pref, hv_suff⟩
    by_cases hv_lt_m : v.length < m
    · have hv_pref_z : v <+: z :=
        prefix_of_prefix_append_le (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
      have hv_pref_u : v <+: u := hv_pref_z.trans ⟨b, hzb_eq_u⟩
      have hv_suff_u : v <:+ u := suffix_of_suffix_append_le hv_suff (by omega)
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR v.length
        (List.length_pos_of_ne_nil hv) u hu_ext u hu_ext (by omega) (by omega) v rfl
        hv_pref_u hv_suff_u
    · by_cases hv_eq_m : v.length = m
      · have hvu : v = u :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv_suff (by omega)) (by omega)
        have hvzy : v = z ++ y :=
          eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hv_pref (by omega)) (by omega)
        have hyb : y = b :=
          List.append_cancel_left (as := z) ((hvzy.symm.trans hvu).trans hzb_eq_u.symm)
        exact Finset.disjoint_left.mp hLR.2.1.2.1 hy (hyb ▸ hb)
      · obtain ⟨v₁, hv₁len, hv₁_pref_v, hv₁_suff_zy⟩ :=
          exists_prefix_and_suffix_of_suffix_append (x := z ++ y) (y := u) hv_suff
            (by omega) (by omega)
        have hv₁u_pref : v₁ ++ u <+: z ++ (y ++ u) := by
          have h1 : v = v₁ ++ u := by
            rcases hv_suff with ⟨p, hp⟩
            have hplen : p.length = m + m - v.length := by
              have := congrArg List.length hp
              simp only [List.length_append, hzylen, hulen] at this
              omega
            have hv_eq : v = (z ++ y).drop p.length ++ u := by
              have h2 := congrArg (List.drop p.length) hp
              rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h2
              exact h2
            have hv₁_eq : v₁ = (z ++ y).drop p.length := by
              rw [hv_eq] at hv₁_pref_v
              exact eq_of_prefix_of_length_eq
                (prefix_of_prefix_append_le hv₁_pref_v (by simp; omega)) (by simp; omega)
            rw [hv₁_eq, ← hv_eq]
          rw [← h1, ← List.append_assoc]
          exact hv_pref
        by_cases hv₁_1 : v₁.length = 1
        · have hv₁y : v₁ = y :=
            eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hv₁_suff_zy (by omega)) (by omega)
          rw [hv₁y] at hv₁u_pref
          rcases hv₁u_pref with ⟨t, ht⟩
          have hy_pref_z : y <+: z :=
            prefix_of_prefix_append_le (x := z) (y := y ++ u)
              ⟨u ++ t, by simpa [List.append_assoc] using ht⟩ (by simp only [hylen, hzlen]; omega)
          have hz_split : y ++ z.drop 1 = z := by
            rcases hy_pref_z with ⟨s, hs⟩
            have hs_eq : z.drop 1 = s := by
              have h2 := congrArg (List.drop 1) hs
              rw [show (1 : ℕ) = y.length from hylen.symm, List.drop_left, hylen] at h2
              exact h2.symm
            rwa [hs_eq]
          have hu_pref_zdyu : u <+: (z.drop 1 ++ y) ++ u := by
            refine ⟨t, List.append_cancel_left (as := y) ?_⟩
            have h1 : y ++ (u ++ t) = (y ++ z.drop 1) ++ (y ++ u) := by
              rw [hz_split]
              simpa [List.append_assoc] using ht
            simpa [List.append_assoc] using h1
          exact not_prefix_append_self_of_fimmelExtendedSet hLR hu_ext
            (by simp only [List.length_append, List.length_drop, hzlen, hylen]; omega)
            (by simp only [List.length_append, List.length_drop, hzlen, hylen, hulen]; omega)
            hu_pref_zdyu
        · obtain ⟨z', hz'len, hz'_pref_v₁, hz'_suff_z⟩ :=
            exists_prefix_and_suffix_of_suffix_append (x := z) (y := y) hv₁_suff_zy
              (by omega) (by omega)
          have hz'_pref_z : z' <+: z :=
            prefix_of_prefix_append_le
              ((hz'_pref_v₁.trans (List.prefix_append v₁ u)).trans hv₁u_pref)
              (by omega)
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR z'.length (by omega)
            z hz_ext z hz_ext (by omega) (by omega) z' rfl hz'_pref_z hz'_suff_z

private lemma fimmelCond3_of_isMaximal {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R)) :
    Fintype.card α = 2 → Even n → ∀ u, L (n / 2) = {u} → ¬ IsPrefixInCode (fimmelCode n L R) u →
      (∀ j ∈ Finset.Icc 2 (n / 2 - 2), ∀ x ∈ L j, IsPrefixInCode (fimmelCode n L R) (x ++ u)) ∧
      ((∀ x ∈ L 1, IsPrefixInCode (fimmelCode n L R) (x ++ u)) ∨
        (L (n / 2 - 1) = ∅ ∧ ∀ j ∈ Finset.Icc 1 (n / 2 - 2), ∀ x ∈ L j, ∀ y ∈ L 1,
          IsPrefixInCode (fimmelCode n L R) (x ++ y ++ u))) := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  intro hq2 ⟨m, hm_eq⟩ u hLm hnot_pref
  have hm2 : 2 ≤ m := by omega
  have hmid : (m + m) / 2 = m := by omega
  rw [hm_eq, hmid] at hLm
  have hu : u ∈ L m := by rw [hLm]; exact Finset.mem_singleton_self u
  have hulen : u.length = m := length_eq_of_mem_left hLR (by omega) (by omega) hu
  have hu_ext : u ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hu
  have hRm0 : R m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    apply hnot_pref
    rw [hm_eq, isPrefixInCode_fimmelCode_iff_of_mem_left (hm_eq ▸ hLR) (by omega) (by omega) hu]
    exact Or.inl ⟨y, by convert hy using 2; omega⟩
  have hm_union1 : (L m ∪ R m).card = 1 := by
    rw [hLm, hRm0, Finset.union_empty, Finset.card_singleton]
  have hu_not_suff : ¬ IsSuffixInCode C u := by
    simpa [C, hm_eq] using not_isSuffixInCode_of_mem_left (hm_eq ▸ hLR) (by omega) (by omega) hu
  refine ⟨?_, ?_⟩
  · intro j hj x hx
    rw [hm_eq, hmid] at hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjm2⟩
    by_contra hnot_xu
    obtain ⟨z, hz⟩ := compl_left_nonempty_of_card_union_eq_one hLR (by omega) (by omega)
      hm_union1 hj2 hjm2 ⟨x, hx⟩
    exact fimmelCond3_pair_left_contra hLR hmax hm_eq hu hulen hu_ext hu_not_suff hnot_pref
      (by omega) (by omega) (by omega) hz hx hnot_xu
  · by_cases hall1 : ∀ x ∈ L 1, IsPrefixInCode C (x ++ u)
    · exact Or.inl hall1
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hm_eq, hmid]
        by_contra hLm1_ne
        have hLm1_ne' : (L (m - 1)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hLm1_ne
        obtain ⟨z, hz⟩ := hLm1_ne'
        push Not at hall1
        obtain ⟨y, hy, hnot_yu⟩ := hall1
        exact fimmelCond3_left_m1_empty hLR hmax hm_eq hm2 hLm hRm0 hulen hu_ext
          hu_not_suff hnot_pref hz hy hnot_yu
      · rw [hm_eq, hmid]
        have hL1_card : (L 1).card = 1 := by
          have htot : (L 1 ∪ R 1).card = 2 := by
            rw [hLR.2.1.1, List.card_wordsOfLength, hq2, pow_one]
          rw [Finset.card_union_of_disjoint hLR.2.1.2.1] at htot
          have hL1_pos := Finset.card_pos.mpr hLR.2.1.2.2.1
          have hR1_pos := Finset.card_pos.mpr hLR.2.1.2.2.2
          omega
        have hnot_yu_all : ∀ y ∈ L 1, ¬ IsPrefixInCode C (y ++ u) := by
          push Not at hall1
          obtain ⟨y₀, hy₀, hnot_y₀u⟩ := hall1
          intro y hy
          have hy_eq : y = y₀ := Finset.card_le_one.mp (le_of_eq hL1_card) y hy y₀ hy₀
          rwa [hy_eq]
        have hLm1_0 : L (m - 1) = ∅ := by
          by_contra hLm1_ne
          have hLm1_ne' : (L (m - 1)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hLm1_ne
          obtain ⟨z0, hz0⟩ := hLm1_ne'
          obtain ⟨y0, hy0⟩ := hLR.2.1.2.2.1
          exact fimmelCond3_left_m1_empty hLR hmax hm_eq hm2 hLm hRm0 hulen hu_ext
            hu_not_suff hnot_pref hz0 hy0 (hnot_yu_all y0 hy0)
        intro j hj x hx y hy
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm2⟩
        have hm2_ge : 2 ≤ m := by omega
        have hm_m1_union1 : (L (m - 1) ∪ R (m - 1)).card = 1 :=
          card_left_union_right_eq_one_of_le hLR hm2_ge (by omega) hm_union1
            (m - 1) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m 1⟩)
        by_contra hnot_xyu
        by_cases hLz_ne : (L (m - 1 - j)).Nonempty
        · obtain ⟨z, hz⟩ := hLz_ne
          exact fimmelCond3_triple_left_contra hLR hmax hm_eq hm2 hu hulen hu_ext
            hu_not_suff hnot_pref hLm1_0 hnot_yu_all j hj x y z hx hy hz hnot_xyu
        · rw [Finset.not_nonempty_iff_eq_empty] at hLz_ne
          have hj_eq1 : j = 1 := by
            by_contra hj_ne1
            have hj2 : 2 ≤ j := by omega
            by_cases hjm3 : j ≤ m - 3
            · obtain ⟨z, hz⟩ := compl_left_nonempty_of_card_union_eq_one hLR (by omega) (by omega)
                hm_m1_union1 hj2 hjm3 ⟨x, hx⟩
              rw [hLz_ne] at hz
              simp at hz
            · have hj_eq : j = m - 2 := by omega
              rw [hj_eq, show m - 1 - (m - 2) = 1 by omega] at hLz_ne
              obtain ⟨z, hz⟩ := hLR.2.1.2.2.1
              rw [hLz_ne] at hz
              simp at hz
          subst hj_eq1
          have hm4 : 4 ≤ m := by
            by_contra hm_lt4
            have hm_eq3 : m = 3 := by omega
            rw [hm_eq3, show 3 - 1 - 1 = 1 by omega] at hLz_ne
            obtain ⟨z, hz⟩ := hLR.2.1.2.2.1
            rw [hLz_ne] at hz
            simp at hz
          have hxy_eq : x = y := Finset.card_le_one.mp (le_of_eq hL1_card) x hx y hy
          subst hxy_eq
          have hLm2_0 : L (m - 2) = ∅ := by simpa [show m - 1 - 1 = m - 2 by omega] using hLz_ne
          exact not_isMaximal_of_empty_left_m2 hLR hmax hm_eq hm4 hLm hRm0 hulen hu_ext
            hm_union1 hu_not_suff hnot_pref hLm1_0 hLm2_0 hx (hnot_yu_all x hx)
            (by simpa [hm_eq] using hnot_xyu)
/-- Necessity direction of Theorem 3 (`\label{theorem:characterization}`, Step 1): every maximal

code `fimmelCode n L R ∈ \mathcal{M}_{q,n}` satisfies conditions (i)–(iv). -/
lemma fimmelCondition_of_isMaximal {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R)) :
    IsFimmelMaximalityCondition n L R := by
  have hLR_rev := isFimmelPartitionSeq_rev hLR
  have hmax_rev : IsMaximalNonOverlappingCode n (fimmelCode n (revLeft R) (revRight L)) := by
    rw [fimmelCode_rev]
    exact isMaximalNonOverlappingCode_image_reverse_iff.mpr hmax
  refine ⟨fimmelCond1_of_isMaximal hLR hmax, ?_, fimmelCond3_of_isMaximal hLR hmax, ?_⟩
  · intro i hi hRi hLni x hx
    have hLni_rev : revRight L (n - i) = ∅ := by simp [revRight_def, hLni]
    rcases fimmelCond1_of_isMaximal hLR_rev hmax_rev i hi (hRi.image List.reverse) hLni_rev
      x.reverse (Finset.mem_image_of_mem _ hx) with
      ⟨j, hj, hRnj_rev, y_rev, hy_rev, hxy_rev⟩ | ⟨hq2, hmid, hcard1⟩
    · rcases Finset.mem_image.mp hy_rev with ⟨y, hy, rfl⟩
      refine Or.inl ⟨j, hj, ?_, y, hy, List.reverse_prefix.mp hxy_rev⟩
      rcases hRnj_rev with ⟨w_rev, hw_rev⟩
      rcases Finset.mem_image.mp hw_rev with ⟨z, hz, rfl⟩
      exact ⟨z, hz⟩
    · refine Or.inr ⟨hq2, hmid, ?_⟩
      rwa [revLeft_def, Finset.card_image_of_injective _ List.reverse_injective] at hcard1
  · intro hq2 heven u hRm hnot_suff
    have hRm_rev : revLeft R (n / 2) = {u.reverse} := by simp [revLeft_def, hRm]
    have hnot_pref_rev : ¬ IsPrefixInCode (fimmelCode n (revLeft R) (revRight L)) u.reverse := by
      rw [fimmelCode_rev, isPrefixInCode_image_reverse_iff]
      exact hnot_suff
    obtain ⟨hpart1, hpart2⟩ := fimmelCond3_of_isMaximal hLR_rev hmax_rev hq2 heven
      u.reverse hRm_rev hnot_pref_rev
    refine ⟨?_, ?_⟩
    · intro j hj x hx
      have h1 := hpart1 j hj x.reverse (Finset.mem_image_of_mem _ hx)
      rw [fimmelCode_rev, ← List.reverse_append, isPrefixInCode_image_reverse_iff] at h1
      exact h1
    · rcases hpart2 with hall1 | ⟨hRm1_rev, hall_triple⟩
      · refine Or.inl fun x hx ↦ ?_
        have h1 := hall1 x.reverse (Finset.mem_image_of_mem _ hx)
        rw [fimmelCode_rev, ← List.reverse_append, isPrefixInCode_image_reverse_iff] at h1
        exact h1
      · refine Or.inr ⟨?_, ?_⟩
        · ext w
          simp only [Finset.notMem_empty, iff_false]
          intro hw
          have hw' : w.reverse ∈ revLeft R (n / 2 - 1) := Finset.mem_image_of_mem _ hw
          rw [hRm1_rev] at hw'
          simp at hw'
        · intro j hj x hx y hy
          have h1 := hall_triple j hj x.reverse (Finset.mem_image_of_mem _ hx)
            y.reverse (Finset.mem_image_of_mem _ hy)
          rw [fimmelCode_rev] at h1
          have hrev_eq : x.reverse ++ y.reverse ++ u.reverse = (u ++ y ++ x).reverse := by
            simp [List.append_assoc]
          rw [hrev_eq, isPrefixInCode_image_reverse_iff] at h1
          exact h1

end MaximalityEvenNecessity

end Papers.arxiv_2307_12593
