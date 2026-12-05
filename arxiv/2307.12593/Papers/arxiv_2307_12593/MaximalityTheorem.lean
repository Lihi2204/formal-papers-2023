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

public import Papers.arxiv_2307_12593.MaximalityEven

/-!
# Sufficiency and Characterization Theorem for Maximal Codes in $\mathcal{M}_{q,n}$

This module completes the proof of Theorem 3 (`\label{theorem:characterization}`, lines 433–493)
of Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v1`) by proving Step 2 (sufficiency of
the prefix/suffix extension conditions (i)–(iv) via termination of the `lr`-reduction sequence
`decompIter`) and assembling the full equivalence `isMaximalNonOverlappingCode_fimmelCode_iff`.

## Main declarations

- `Papers.arxiv_2307_12593.isMaximalNonOverlappingCode_fimmelCode_iff`: Theorem 3 characterizing
  maximality of codes in $\mathcal{M}_{q,n}$.

## Source correspondence

- `main.tex`:
  - Theorem 3 (`lines 433–493`) —
    `isMaximalNonOverlappingCode_fimmelCode_iff`.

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

section MaximalitySufficiency

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma isFimmelMaximalityCondition_rev {n : ℕ} {L R : ℕ → Finset (List α)}
    (hcond : IsFimmelMaximalityCondition n L R) :
    IsFimmelMaximalityCondition n (revLeft R) (revRight L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi hRi hLni x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    have hLni' : L (n - i) = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      have hw' : w.reverse ∈ revRight L (n - i) := Finset.mem_image_of_mem _ hw
      rw [hLni] at hw'
      simp at hw'
    have hRi' : (R i).Nonempty := by
      rcases hRi with ⟨w', hw'⟩
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      exact ⟨w, hw⟩
    rcases hcond.2.1 i hi hRi' hLni' x hx with
      ⟨j, hj, hLnj, y, hy, hxy⟩ | ⟨hq2, hmid, hcard1⟩
    · refine Or.inl ⟨j, hj, hLnj.image List.reverse, y.reverse, Finset.mem_image_of_mem _ hy,
        List.reverse_prefix.mpr hxy⟩
    · refine Or.inr ⟨hq2, hmid, ?_⟩
      rwa [revLeft_def, Finset.card_image_of_injective _ List.reverse_injective]
  · intro i hi hLi hRni x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    have hRni' : R (n - i) = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      have hw' : w.reverse ∈ revLeft R (n - i) := Finset.mem_image_of_mem _ hw
      rw [hRni] at hw'
      simp at hw'
    have hLi' : (L i).Nonempty := by
      rcases hLi with ⟨w', hw'⟩
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      exact ⟨w, hw⟩
    rcases hcond.1 i hi hLi' hRni' x hx with
      ⟨j, hj, hRnj, y, hy, hxy⟩ | ⟨hq2, hmid, hcard1⟩
    · refine Or.inl ⟨j, hj, hRnj.image List.reverse, y.reverse, Finset.mem_image_of_mem _ hy,
        List.reverse_suffix.mpr hxy⟩
    · refine Or.inr ⟨hq2, hmid, ?_⟩
      rwa [revRight_def, Finset.card_image_of_injective _ List.reverse_injective]
  · intro hq2 heven u' hRm_rev hnot_pref_rev
    have hu_ex : ∃ u, R (n / 2) = {u} ∧ u' = u.reverse := by
      have hmem : u' ∈ revLeft R (n / 2) := by rw [hRm_rev]; exact Finset.mem_singleton_self u'
      rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
      refine ⟨u, ?_, rfl⟩
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        have hz' : z.reverse ∈ revLeft R (n / 2) := Finset.mem_image_of_mem _ hz
        rw [hRm_rev, Finset.mem_singleton] at hz'
        exact List.reverse_injective hz'
      · rintro rfl; exact hu
    rcases hu_ex with ⟨u, hRm, rfl⟩
    have hnot_suff : ¬ IsSuffixInCode (fimmelCode n L R) u := by
      rwa [fimmelCode_rev, isPrefixInCode_image_reverse_iff] at hnot_pref_rev
    obtain ⟨hpart1, hpart2⟩ := hcond.2.2.2 hq2 heven u hRm hnot_suff
    refine ⟨?_, ?_⟩
    · intro j hj x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rw [fimmelCode_rev, ← List.reverse_append, isPrefixInCode_image_reverse_iff]
      exact hpart1 j hj x hx
    · rcases hpart2 with hall1 | ⟨hRm1, hall_triple⟩
      · refine Or.inl fun x' hx' ↦ ?_
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rw [fimmelCode_rev, ← List.reverse_append, isPrefixInCode_image_reverse_iff]
        exact hall1 x hx
      · refine Or.inr ⟨by simp [revLeft_def, hRm1], ?_⟩
        intro j hj x' hx' y' hy'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        rw [fimmelCode_rev]
        have hrev_eq : x.reverse ++ y.reverse ++ u.reverse = (u ++ y ++ x).reverse := by
          simp [List.append_assoc]
        rw [hrev_eq, isPrefixInCode_image_reverse_iff]
        exact hall_triple j hj x hx y hy
  · intro hq2 heven u' hLm_rev hnot_suff_rev
    have hu_ex : ∃ u, L (n / 2) = {u} ∧ u' = u.reverse := by
      have hmem : u' ∈ revRight L (n / 2) := by rw [hLm_rev]; exact Finset.mem_singleton_self u'
      rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
      refine ⟨u, ?_, rfl⟩
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        have hz' : z.reverse ∈ revRight L (n / 2) := Finset.mem_image_of_mem _ hz
        rw [hLm_rev, Finset.mem_singleton] at hz'
        exact List.reverse_injective hz'
      · rintro rfl; exact hu
    rcases hu_ex with ⟨u, hLm, rfl⟩
    have hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) u := by
      rwa [fimmelCode_rev, isSuffixInCode_image_reverse_iff] at hnot_suff_rev
    obtain ⟨hpart1, hpart2⟩ := hcond.2.2.1 hq2 heven u hLm hnot_pref
    refine ⟨?_, ?_⟩
    · intro j hj x' hx'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rw [fimmelCode_rev, ← List.reverse_append, isSuffixInCode_image_reverse_iff]
      exact hpart1 j hj x hx
    · rcases hpart2 with hall1 | ⟨hLm1, hall_triple⟩
      · refine Or.inl fun x' hx' ↦ ?_
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rw [fimmelCode_rev, ← List.reverse_append, isSuffixInCode_image_reverse_iff]
        exact hall1 x hx
      · refine Or.inr ⟨by simp [revRight_def, hLm1], ?_⟩
        intro j hj x' hx' y' hy'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        rw [fimmelCode_rev]
        have hrev_eq : u.reverse ++ y.reverse ++ x.reverse = (x ++ y ++ u).reverse := by
          simp [List.append_assoc]
        rw [hrev_eq, isSuffixInCode_image_reverse_iff]
        exact hall_triple j hj x hx y hy

omit [Fintype α] in
private lemma decompStep_length_le_max (L : ℕ → Finset (List α)) :
    ∀ (r : List (Bool × List α)), (decompStep L r).length ≤ r.length
  | [] => by simp
  | [_] => by simp
  | (true, _) :: (false, _) :: rest => by
      simp only [decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_max L rest
      omega
  | (true, _) :: (true, v) :: rest => by
      simp only [decompStep_cons_true_true, List.length_cons]
      have := decompStep_length_le_max L ((true, v) :: rest)
      simp only [List.length_cons] at this
      omega
  | (false, _) :: q :: rest => by
      simp only [decompStep_cons_false_cons, List.length_cons]
      have := decompStep_length_le_max L (q :: rest)
      simp only [List.length_cons] at this
      omega

omit [Fintype α] in
private lemma decompStep_length_lt_of_adj (L : ℕ → Finset (List α)) :
    ∀ (a b : List (Bool × List α)) (u v : List α),
      (decompStep L (a ++ (true, u) :: (false, v) :: b)).length <
        (a ++ (true, u) :: (false, v) :: b).length
  | [], b, u, v => by
      simp only [List.nil_append, decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_max L b
      omega
  | (false, w) :: [], b, u, v => by
      simp only [List.cons_append, List.nil_append, decompStep_cons_false_cons,
        decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_max L b
      omega
  | (false, w) :: q :: ps, b, u, v => by
      simp only [List.cons_append, decompStep_cons_false_cons, List.length_cons]
      have := decompStep_length_lt_of_adj L (q :: ps) b u v
      simp only [List.cons_append, List.length_cons] at this
      omega
  | (true, w) :: [], b, u, v => by
      simp only [List.nil_append, List.cons_append, decompStep_cons_true_true,
        decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_max L b
      omega
  | (true, w) :: (false, q) :: ps, b, u, v => by
      simp only [List.cons_append, decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_max L (ps ++ (true, u) :: (false, v) :: b)
      simp only [List.length_cons, List.length_append] at this ⊢
      omega
  | (true, w) :: (true, q) :: ps, b, u, v => by
      simp only [List.cons_append, decompStep_cons_true_true, List.length_cons]
      have := decompStep_length_lt_of_adj L ((true, q) :: ps) b u v
      simp only [List.cons_append, List.length_cons] at this ⊢
      omega

omit [Fintype α] [DecidableEq α] in
private lemma split_rl_of_no_adj :
    ∀ (d : List (Bool × List α)),
      (¬ ∃ a u v b, d = a ++ (true, u) :: (false, v) :: b) →
      ∃ dR dL : List (Bool × List α), d = dR ++ dL ∧
        (∀ p ∈ dR, p.1 = false) ∧ (∀ p ∈ dL, p.1 = true)
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | (false, w) :: ps, hno => by
      obtain ⟨dR, dL, rfl, hR, hL⟩ := split_rl_of_no_adj ps fun ⟨a, u, v, b, h⟩ ↦
        hno ⟨(false, w) :: a, u, v, b, by simp [h]⟩
      refine ⟨(false, w) :: dR, dL, rfl, ?_, hL⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hR p hp'
  | (true, w) :: ps, hno => by
      obtain ⟨dR, dL, heq, hR, hL⟩ := split_rl_of_no_adj ps fun ⟨a, u, v, b, h⟩ ↦
        hno ⟨(true, w) :: a, u, v, b, by simp [h]⟩
      cases dR with
      | nil =>
        simp only [List.nil_append] at heq
        refine ⟨[], (true, w) :: dL, by simp [heq], by simp, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hL p hp'
      | cons q qs =>
        exfalso
        have hq0 : q.1 = false := hR q (by simp)
        rcases q with ⟨bq, wq⟩
        simp only at hq0
        subst hq0
        exact hno ⟨[], w, wq, qs ++ dL, by simp [heq]⟩

private lemma not_all_left_insertable {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hcond : IsFimmelMaximalityCondition n L R)
    {w : List α} (hwlen : w.length = n) (hno_ww : NonOverlappingWords w w)
    (hno_wc : ∀ c ∈ fimmelCode n L R, NonOverlappingWords w c)
    {dL : List (Bool × List α)} (hval : ValidDecomp n L R dL)
    (hflat : dL.flatMap Prod.snd = w) (hd_ne : dL ≠ [])
    (hL_all : ∀ p ∈ dL, p.1 = true) : False := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  have h_not_pref_of_suff : ∀ x : List α, 1 ≤ x.length → x.length < n → x <:+ w →
      ¬ IsPrefixInCode C x := by
    rintro x hx1 hxlt hsuff ⟨c, hc, hpref⟩
    have hclen : c.length = n := length_eq_of_mem_fimmelCode hLR hc
    have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hwlen hclen).mp
      (hno_wc c hc) x (List.ne_nil_of_length_pos hx1) hxlt
    exact hno.1 ⟨hpref, hsuff⟩
  obtain ⟨last, hlast_eq⟩ : ∃ x, dL.getLast hd_ne = x := ⟨_, rfl⟩
  have hlast_mem : last ∈ dL := hlast_eq ▸ List.getLast_mem hd_ne
  have hlast_true : last.1 = true := hL_all _ hlast_mem
  have hlast_val := hval _ hlast_mem
  simp only [hlast_true, ite_true] at hlast_val
  have hdrop_eq : dL.dropLast ++ [last] = dL := hlast_eq ▸ List.dropLast_append_getLast hd_ne
  have hdrop_ne : dL.dropLast ≠ [] := by
    intro hnil
    have hd1 : dL = [last] := by simpa [hnil] using hdrop_eq.symm
    have hlen1 : w.length = last.2.length := by
      rw [← hflat, hd1]; simp
    omega
  have hw_split : (dL.dropLast).flatMap Prod.snd ++ last.2 = w := by
    have h1 := congrArg (List.flatMap Prod.snd) hdrop_eq
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
    exact h1.trans hflat
  have hdrop_pos : 1 ≤ ((dL.dropLast).flatMap Prod.snd).length := by
    cases hdl : dL.dropLast with
    | nil => exact absurd hdl hdrop_ne
    | cons p0 ps0 =>
      have hp0_mem : p0 ∈ dL := by rw [← hdrop_eq, hdl]; simp
      have hp0_true : p0.1 = true := hL_all p0 hp0_mem
      have hp0_val := hval p0 hp0_mem
      simp only [hp0_true, ite_true] at hp0_val
      simp only [List.flatMap_cons, List.length_append]
      omega
  have hlast_lt : last.2.length < n := by
    have := congrArg List.length hw_split
    rw [List.length_append, hwlen] at this
    omega
  have hlast_suff : last.2 <:+ w :=
    ⟨(dL.dropLast).flatMap Prod.snd, hw_split⟩
  have hnot_pref_u : ¬ IsPrefixInCode C last.2 :=
    h_not_pref_of_suff _ hlast_val.1 hlast_lt hlast_suff
  have hR_last0 : R (n - last.2.length) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    apply hnot_pref_u
    rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hlast_val.1 hlast_val.2.1 hlast_val.2.2]
    exact Or.inl ⟨b, hb⟩
  have hmid_all : Fintype.card α = 2 ∧ 2 * last.2.length = n ∧
      (L last.2.length).card = 1 := by
    rcases hcond.1 _ (Finset.mem_Icc.mpr ⟨hlast_val.1, hlast_val.2.1⟩)
      ⟨_, hlast_val.2.2⟩ hR_last0 _ hlast_val.2.2 with hex | hmid
    · exfalso
      apply hnot_pref_u
      rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hlast_val.1 hlast_val.2.1 hlast_val.2.2]
      exact Or.inr hex
    · exact hmid
  obtain ⟨hq2, hmid, hcard1⟩ := hmid_all
  set u := last.2
  set m := u.length
  have hn_eq : n = m + m := by omega
  have heven : Even n := ⟨m, hn_eq⟩
  have hn_div2 : n / 2 = m := by omega
  have hLm_sing : L (n / 2) = {u} := by
    rw [hn_div2]
    exact Finset.card_eq_one.mp hcard1 |>.elim fun z hz ↦ by
      have huz : u = z := Finset.mem_singleton.mp (hz ▸ hlast_val.2.2)
      rw [hz, huz]
  obtain ⟨prev, hprev_eq⟩ : ∃ y, dL.dropLast.getLast hdrop_ne = y := ⟨_, rfl⟩
  have hprev_mem : prev ∈ dL := by
    rw [← hdrop_eq]
    exact List.mem_append_left _ (hprev_eq ▸ List.getLast_mem hdrop_ne)
  have hprev_true : prev.1 = true := hL_all _ hprev_mem
  have hprev_val := hval _ hprev_mem
  simp only [hprev_true, ite_true] at hprev_val
  set x := prev.2
  set k := x.length
  have hdrop2_eq : dL.dropLast.dropLast ++ [prev] = dL.dropLast :=
    hprev_eq ▸ List.dropLast_append_getLast hdrop_ne
  have hw_split2 : (dL.dropLast.dropLast).flatMap Prod.snd ++ (x ++ u) = w := by
    have h1 := congrArg (fun l : List (Bool × List α) ↦ l.flatMap Prod.snd ++ u) hdrop2_eq
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] at h1
    exact h1.trans hw_split
  have hlen_split2 : ((dL.dropLast.dropLast).flatMap Prod.snd).length + (k + m) = n := by
    have := congrArg List.length hw_split2
    simp only [List.length_append, hwlen] at this
    exact this
  by_cases hkm : k = m
  · have hinit_nil : (dL.dropLast.dropLast).flatMap Prod.snd = [] :=
      List.length_eq_zero_iff.mp (by omega)
    have hxu_w : x ++ u = w := by simpa [hinit_nil] using hw_split2
    have hx_mem_Lm : x ∈ L (n / 2) := by
      have hk_div : k = n / 2 := by omega
      exact hk_div ▸ hprev_val.2.2
    rw [hLm_sing, Finset.mem_singleton] at hx_mem_Lm
    have huu_w : u ++ u = w := hx_mem_Lm ▸ hxu_w
    have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hwlen hwlen).mp
      hno_ww u (List.ne_nil_of_length_pos hlast_val.1) hlast_lt
    exact hno.1 ⟨⟨u, huu_w⟩, ⟨u, huu_w⟩⟩
  · have hk_lt_m : k ≤ m - 1 := by omega
    have hxu_lt : (x ++ u).length < n := by simp; omega
    have hxu_suff : x ++ u <:+ w := ⟨(dL.dropLast.dropLast).flatMap Prod.snd, hw_split2⟩
    have hnot_pref_xu : ¬ IsPrefixInCode C (x ++ u) :=
      h_not_pref_of_suff (x ++ u) (by simp; omega) hxu_lt hxu_suff
    obtain ⟨hpart_ge2, hpart_1⟩ := hcond.2.2.1 hq2 heven u hLm_sing hnot_pref_u
    by_cases hk2 : 2 ≤ k
    · by_cases hkm2 : k ≤ m - 2
      · exact hnot_pref_xu (hpart_ge2 k (by rw [hn_div2]; exact Finset.mem_Icc.mpr ⟨hk2, hkm2⟩)
          x hprev_val.2.2)
      · have hkm1 : k = m - 1 := by omega
        obtain ⟨b, hb⟩ := hLR.2.1.2.2.2
        have hblen : b.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hb
        have hub_mem : u ++ b ∈ L (m + 1) ∪ R (m + 1) :=
          mem_left_union_right_of_mem_concat hLR hlast_val.1 le_rfl (by omega)
            hlast_val.2.2 (by simpa [hblen] using hb)
        have hub_notL : u ++ b ∉ L (m + 1) := by
          intro hubL
          have hub_pref := isPrefixInCode_of_fimmelCond1 hLR hcond.1 (by omega) (by omega) hubL
            (by omega)
          rcases hub_pref with ⟨c, hc, hpref⟩
          exact hnot_pref_u ⟨c, hc, (List.prefix_append u b).trans hpref⟩
        have hubR : u ++ b ∈ R (n - k) := by
          have hubR' : u ++ b ∈ R (m + 1) :=
            (Finset.mem_union.mp hub_mem).resolve_left hub_notL
          convert hubR' using 2
          omega
        apply hnot_pref_xu
        refine ⟨x ++ (u ++ b), ?_, by simp⟩
        rw [mem_fimmelCode_iff]
        exact ⟨k, Finset.mem_Icc.mpr ⟨hprev_val.1, hprev_val.2.1⟩,
          mem_wordConcat_iff.mpr ⟨x, hprev_val.2.2, u ++ b, hubR, rfl⟩⟩
    · have hk1 : k = 1 := by omega
      have hx_L1 : x ∈ L 1 := hk1 ▸ hprev_val.2.2
      rcases hpart_1 with hall1 | ⟨hLm1_0, hall_triple⟩
      · exact hnot_pref_xu (hall1 x hx_L1)
      · have hinit_ne : dL.dropLast.dropLast ≠ [] := by
          intro hnil
          rw [hnil, List.flatMap_nil, List.length_nil] at hlen_split2
          omega
        obtain ⟨first, hfirst_eq⟩ : ∃ w₀, dL.dropLast.dropLast.getLast hinit_ne = w₀ := ⟨_, rfl⟩
        have hfirst_mem : first ∈ dL := by
          rw [← hdrop_eq, ← hdrop2_eq]
          exact List.mem_append_left _
            (List.mem_append_left _ (hfirst_eq ▸ List.getLast_mem hinit_ne))
        have hfirst_true : first.1 = true := hL_all _ hfirst_mem
        have hfirst_val := hval _ hfirst_mem
        simp only [hfirst_true, ite_true] at hfirst_val
        set z := first.2
        set j := z.length
        have hdrop3_eq : dL.dropLast.dropLast.dropLast ++ [first] = dL.dropLast.dropLast :=
          hfirst_eq ▸ List.dropLast_append_getLast hinit_ne
        have hw_split3 : (dL.dropLast.dropLast.dropLast).flatMap Prod.snd ++ (z ++ x ++ u) = w := by
          have h1 := congrArg
            (fun l : List (Bool × List α) ↦ l.flatMap Prod.snd ++ (x ++ u)) hdrop3_eq
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.append_assoc] at h1
          simpa only [List.append_assoc] using h1.trans hw_split2
        have hlen_split3 : ((dL.dropLast.dropLast.dropLast).flatMap Prod.snd).length +
            (j + 1 + m) = n := by
          have := congrArg List.length hw_split3
          simp only [List.length_append, hwlen] at this
          omega
        have hj_ne_m1 : j ≠ m - 1 := by
          intro hjm1
          have hz_Lm1 : z ∈ L (n / 2 - 1) := by
            have : j = n / 2 - 1 := by omega
            exact this ▸ hfirst_val.2.2
          rw [hLm1_0] at hz_Lm1
          simp at hz_Lm1
        have hj_Icc : j ∈ Finset.Icc 1 (n / 2 - 2) := by
          rw [hn_div2]
          exact Finset.mem_Icc.mpr ⟨hfirst_val.1, by omega⟩
        have hzxy_suff : z ++ x ++ u <:+ w :=
          ⟨(dL.dropLast.dropLast.dropLast).flatMap Prod.snd, hw_split3⟩
        have hzxy_lt : (z ++ x ++ u).length < n := by simp; omega
        exact h_not_pref_of_suff (z ++ x ++ u) (by simp; omega) hzxy_lt hzxy_suff
          (hall_triple j hj_Icc z hfirst_val.2.2 x hx_L1)

private lemma isMaximal_of_fimmelCondition {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hcond : IsFimmelMaximalityCondition n L R) :
    IsMaximalNonOverlappingCode n (fimmelCode n L R) := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  rw [isMaximalNonOverlappingCode_iff_forall_insert]
  refine ⟨isNonOverlappingCode_fimmelCode hLR, ?_⟩
  intro w hwlen hwnotC ⟨hno_ww, hno_wc⟩
  let Inv (d : List (Bool × List α)) : Prop :=
    ValidDecomp n L R d ∧ d.flatMap Prod.snd = w ∧ d ≠ []
  have hd0 : Inv (decompIter L w 0) := by
    refine ⟨validDecomp_initDecomp hLR, flatMap_initDecomp L w, ?_⟩
    cases w with
    | nil => simp at hwlen; omega
    | cons a ws => simp
  have hstep_inv : ∀ d : List (Bool × List α), Inv d →
      (∃ a u v b, d = a ++ (true, u) :: (false, v) :: b) →
      Inv (decompStep L d) ∧ (decompStep L d).length < d.length := by
    rintro d ⟨hval, hflat, _⟩ ⟨a, u, v, b, heqd⟩
    have hu := hval (true, u) (by simp [heqd])
    have hv := hval (false, v) (by simp [heqd])
    simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
    have huv_ne_n : (u ++ v).length ≠ n := by
      intro huv_n
      have hab_len : (a.flatMap Prod.snd).length + (u ++ v).length +
          (b.flatMap Prod.snd).length = n := by
        have := congrArg List.length hflat
        rw [heqd, List.flatMap_append] at this
        simp only [List.flatMap_cons, List.length_append] at this ⊢
        omega
      have ha_nil : a.flatMap Prod.snd = [] := List.length_eq_zero_iff.mp (by omega)
      have hb_nil : b.flatMap Prod.snd = [] := List.length_eq_zero_iff.mp (by omega)
      have hw_eq : w = u ++ v := by
        rw [← hflat, heqd, List.flatMap_append, ha_nil]
        simp [hb_nil]
      apply hwnotC
      rw [hw_eq, mem_fimmelCode_iff]
      refine ⟨u.length, Finset.mem_Icc.mpr ⟨hu.1, hu.2.1⟩, ?_⟩
      rw [mem_wordConcat_iff]
      exact ⟨u, hu.2.2, v, by convert hv.2.2 using 2; simp at huv_n; omega, rfl⟩
    have hlen_w : (d.flatMap Prod.snd).length ≤ n := by rw [hflat, hwlen]
    have hlen3 : 3 ≤ d.length := by
      by_contra hlt3
      push Not at hlt3
      have ha0 : a = [] := by
        have := congrArg List.length heqd
        simp only [List.length_append, List.length_cons] at this
        exact List.length_eq_zero_iff.mp (by omega)
      have hb0 : b = [] := by
        have := congrArg List.length heqd
        simp only [List.length_append, List.length_cons] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst ha0; subst hb0
      have hw_eq : w = u ++ v := by rw [← hflat, heqd]; simp
      exact huv_ne_n (by rw [← hw_eq, hwlen])
    have hstep_ne : decompStep L d ≠ [] := by
      intro hnil
      have := congrArg List.length (flatMap_decompStep L d)
      rw [hnil, List.flatMap_nil, List.length_nil, hflat, hwlen] at this
      omega
    exact ⟨⟨validDecomp_decompStep hLR hval hlen_w hlen3,
      by rw [flatMap_decompStep, hflat], hstep_ne⟩,
      heqd ▸ decompStep_length_lt_of_adj L a b u v⟩
  have hreach : ∀ m : ℕ, ∀ k : ℕ, (decompIter L w k).length = m → Inv (decompIter L w k) →
      ∃ d : List (Bool × List α), Inv d ∧
        ¬ (∃ a u v b, d = a ++ (true, u) :: (false, v) :: b) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hinv
      by_cases hadj : ∃ a u v b, decompIter L w k = a ++ (true, u) :: (false, v) :: b
      · obtain ⟨hinv', hlt⟩ := hstep_inv (decompIter L w k) hinv hadj
        rw [hk] at hlt
        exact ih (decompStep L (decompIter L w k)).length hlt (k + 1) rfl hinv'
      · exact ⟨decompIter L w k, hinv, hadj⟩
  obtain ⟨d, ⟨hval, hflat, hd_ne⟩, hno_adj⟩ :=
    hreach (decompIter L w 0).length 0 rfl hd0
  obtain ⟨dR, dL, heq_d, hR_all, hL_all⟩ := split_rl_of_no_adj d hno_adj
  cases hR_eq : dR with
  | nil =>
    rw [hR_eq, List.nil_append] at heq_d
    subst heq_d
    exact not_all_left_insertable hLR hcond hwlen hno_ww hno_wc hval hflat hd_ne hL_all
  | cons pR psR =>
    cases hL_eq : dL with
    | nil =>
      rw [hR_eq, hL_eq, List.append_nil] at heq_d
      subst heq_d
      let dL_rev : List (Bool × List α) := (pR :: psR).reverse.map fun p ↦ (true, p.2.reverse)
      have hdL_rev_ne : dL_rev ≠ [] := by simp [dL_rev]
      have hval_rev : ValidDecomp n (revLeft R) (revRight L) dL_rev := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hp_mem : p ∈ pR :: psR := List.mem_reverse.mp hp
        have hp_false : p.1 = false := hR_all p (by rw [hR_eq]; exact hp_mem)
        have hp_val := hval p hp_mem
        simp only [hp_false, Bool.false_eq_true, ite_false] at hp_val
        simp only [ite_true, List.length_reverse]
        exact ⟨hp_val.1, hp_val.2.1, Finset.mem_image_of_mem _ hp_val.2.2⟩
      have hflat_rev : dL_rev.flatMap Prod.snd = w.reverse := by
        have h1 : ∀ l : List (Bool × List α),
            (l.reverse.map fun p ↦ (true, p.2.reverse)).flatMap Prod.snd =
              (l.flatMap Prod.snd).reverse := by
          intro l
          induction l with
          | nil => simp
          | cons a as tail_ih =>
            simp only [List.reverse_cons, List.map_append, List.flatMap_append,
              List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              tail_ih]
            rw [← List.reverse_append]
        rw [h1, hflat]
      refine not_all_left_insertable (isFimmelPartitionSeq_rev hLR)
        (isFimmelMaximalityCondition_rev hcond)
        (by simpa using hwlen)
        ((nonOverlappingWords_reverse_iff w w).mpr hno_ww)
        ?_ hval_rev hflat_rev hdL_rev_ne ?_
      · intro c' hc'
        rw [fimmelCode_rev] at hc'
        rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
        exact (nonOverlappingWords_reverse_iff w c).mpr (hno_wc c hc)
      · intro q hq
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
        rfl
    | cons pL psL =>
      have hpR_mem : pR ∈ dR := by rw [hR_eq]; simp
      have hpR_false : pR.1 = false := hR_all pR hpR_mem
      have hpR_val := hval pR (by rw [heq_d, hR_eq]; simp)
      simp only [hpR_false, Bool.false_eq_true, ite_false] at hpR_val
      have hdL_ne : dL ≠ [] := by rw [hL_eq]; simp
      have hlast_mem : dL.getLast hdL_ne ∈ dL := List.getLast_mem hdL_ne
      have hlast_true : (dL.getLast hdL_ne).1 = true := hL_all _ hlast_mem
      have hlast_val := hval _ (by rw [heq_d]; exact List.mem_append_right _ hlast_mem)
      simp only [hlast_true, ite_true] at hlast_val
      have hdrop_eq : dL.dropLast ++ [dL.getLast hdL_ne] = dL := List.dropLast_append_getLast hdL_ne
      have hw_split : pR.2 ++ ((psR ++ dL.dropLast).flatMap Prod.snd) ++
          (dL.getLast hdL_ne).2 = w := by
        have h1 : d.flatMap Prod.snd =
            pR.2 ++ ((psR ++ dL.dropLast).flatMap Prod.snd) ++ (dL.getLast hdL_ne).2 := by
          have hd_split : d = pR :: (psR ++ dL.dropLast) ++ [dL.getLast hdL_ne] := by
            have h1 : (pR :: psR) ++ (dL.dropLast ++ [dL.getLast hdL_ne]) =
                pR :: (psR ++ dL.dropLast) ++ [dL.getLast hdL_ne] := by
              simp [List.append_assoc]
            rw [heq_d, hR_eq, ← h1, hdrop_eq]
          conv_lhs => rw [hd_split]
          simp [List.flatMap_append, List.append_assoc]
        exact h1.symm.trans hflat
      have hlen_sum : pR.2.length + ((psR ++ dL.dropLast).flatMap Prod.snd).length +
          (dL.getLast hdL_ne).2.length = n := by
        have := congrArg List.length hw_split
        simp only [List.length_append, hwlen] at this
        exact this
      have hpR_pref : pR.2 <+: w :=
        ⟨((psR ++ dL.dropLast).flatMap Prod.snd) ++ (dL.getLast hdL_ne).2,
          by simpa [List.append_assoc] using hw_split⟩
      have hlast_suff : (dL.getLast hdL_ne).2 <:+ w :=
        ⟨pR.2 ++ ((psR ++ dL.dropLast).flatMap Prod.snd), hw_split⟩
      have h_not_pref_of_suff : ∀ x : List α, 1 ≤ x.length → x.length < n → x <:+ w →
          ¬ IsPrefixInCode C x := by
        rintro x hx1 hxlt hsuff ⟨c, hc, hpref⟩
        have hclen : c.length = n := length_eq_of_mem_fimmelCode hLR hc
        have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hwlen hclen).mp
          (hno_wc c hc) x (List.ne_nil_of_length_pos hx1) hxlt
        exact hno.1 ⟨hpref, hsuff⟩
      have h_not_suff_of_pref : ∀ y : List α, 1 ≤ y.length → y.length < n → y <+: w →
          ¬ IsSuffixInCode C y := by
        rintro y hy1 hylt hpref ⟨c, hc, hsuff⟩
        have hclen : c.length = n := length_eq_of_mem_fimmelCode hLR hc
        have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hwlen hclen).mp
          (hno_wc c hc) y (List.ne_nil_of_length_pos hy1) hylt
        exact hno.2 ⟨hpref, hsuff⟩
      have hnot_suff_pR := h_not_suff_of_pref _ hpR_val.1 (by omega) hpR_pref
      have hnot_pref_last := h_not_pref_of_suff _ hlast_val.1 (by omega) hlast_suff
      have hL0_pR : L (n - pR.2.length) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        apply hnot_suff_pR
        rw [isSuffixInCode_fimmelCode_iff_of_mem_right hLR hpR_val.1 hpR_val.2.1 hpR_val.2.2]
        exact Or.inl ⟨a, ha⟩
      have hR0_last : R (n - (dL.getLast hdL_ne).2.length) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        apply hnot_pref_last
        rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hlast_val.1 hlast_val.2.1 hlast_val.2.2]
        exact Or.inl ⟨b, hb⟩
      have hmidR : 2 * pR.2.length = n := by
        rcases hcond.2.1 _ (Finset.mem_Icc.mpr ⟨hpR_val.1, hpR_val.2.1⟩)
          ⟨_, hpR_val.2.2⟩ hL0_pR _ hpR_val.2.2 with hex | ⟨_, hmid, _⟩
        · exfalso
          apply hnot_suff_pR
          rw [isSuffixInCode_fimmelCode_iff_of_mem_right hLR hpR_val.1 hpR_val.2.1 hpR_val.2.2]
          exact Or.inr hex
        · exact hmid
      have hmidL : 2 * (dL.getLast hdL_ne).2.length = n := by
        rcases hcond.1 _ (Finset.mem_Icc.mpr ⟨hlast_val.1, hlast_val.2.1⟩)
          ⟨_, hlast_val.2.2⟩ hR0_last _ hlast_val.2.2 with hex | ⟨_, hmid, _⟩
        · exfalso
          apply hnot_pref_last
          rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hlast_val.1 hlast_val.2.1 hlast_val.2.2]
          exact Or.inr hex
        · exact hmid
      have hlen_eq : (dL.getLast hdL_ne).2.length = pR.2.length := by omega
      have hL_empty : L pR.2.length = ∅ := by convert hL0_pR using 2; omega
      have hmemL : (dL.getLast hdL_ne).2 ∈ L pR.2.length := hlen_eq ▸ hlast_val.2.2
      rw [hL_empty] at hmemL
      simp at hmemL

/-- Theorem 3 (`\label{theorem:characterization}`, lines 433–439): a code
`C = fimmelCode n L R ∈ \mathcal{M}_{q,n}` is maximal if and only if conditions (i)–(iv) of
`IsFimmelMaximalityCondition n L R` hold. -/
theorem isMaximalNonOverlappingCode_fimmelCode_iff {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) :
    IsMaximalNonOverlappingCode n (fimmelCode n L R) ↔ IsFimmelMaximalityCondition n L R :=
  ⟨fimmelCondition_of_isMaximal hLR, isMaximal_of_fimmelCondition hLR⟩

end MaximalitySufficiency

end Papers.arxiv_2307_12593
