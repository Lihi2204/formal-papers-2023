module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplaneLocalSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2–3.3: Constant Additive Error and PTAS for Halfplanes (Theorem 1.3)

This module formalizes Sections 3.2–3.3 (`main.tex:758-849`) and proves **Lemma 3.8** and
**Theorem 1.3** (`thm_half`):

* `lem_adderr_pointwise` and `lem_adderr` (**Lemma 3.8**, `main.tex:760-819`): when
  `hpUnion H ≠ Set.univ`, every `1`-stable minimum-size set cover `Z` of `S` satisfies
  `memb S' Z ≤ mmgscOpt S S' H + 2`.
* `lem_adderr_card_counterexample`: refutation of the literal printed inequality
  `|Z| ≤ opt(S, S', H) + 2` at `main.tex:761` (see `README.md`, `## Formalization Notes`).
* `halfplaneAddErrAlg`, `halfplaneAddErrAlg_spec`, `mmgscHalfplanesPTAS`, and `thm_half`
  (**Theorem 1.3**, `main.tex:153-155, 832-848`): PTAS running in `n^{O(1/ε)}` time achieving a
  `(1 + ε)`-approximation for generalized MMGSC with halfplanes.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Additive Error `≤ 2` of `1`-Stable Minimum-Size Set Covers (Lemma 3.8) -/

/-- Helper for Lemma 3.8: if `K₁ ∈ Z` is redundant in `{K₁, K₂, H'}` with `K₂ ∈ Z \ {K₁}` and
`H' ∈ H \ {K₁}`, then `Z` cannot be irreducible, `1`-stable in `H`, and avoid covering `ℝ²`. -/
private theorem not_redundant_triple_of_stable {H Z : Finset Halfplane} {K₁ K₂ H' : Halfplane}
    (hZH : Z ⊆ H) (hnotU : hpUnion Z ≠ Set.univ) (hirr : IsIrreducible Z)
    (hstab : IsKStable H 1 Z)
    (hK1 : K₁ ∈ Z) (hK2 : K₂ ∈ Z) (hK2ne : K₂ ≠ K₁) (hH'H : H' ∈ H) (hH'ne : H' ≠ K₁)
    (hred : IsRedundant K₁ (toFset [K₁, K₂, H'])) : False := by
  classical
  have hsub1 : (K₁ : Set (Point 2)) ⊆ (K₂ : Set (Point 2)) ∪ (H' : Set (Point 2)) := by
    have hmem : K₁ ∈ toFset [K₁, K₂, H'] := mem_toFset.mpr (by simp)
    have hs := (isRedundant_iff_subset hmem).mp hred
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := mem_hpUnion_iff.mp (hs hx)
    rw [fsetErase_eq_erase, Finset.mem_erase, mem_toFset] at hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ.2 with rfl | rfl | rfl
    · exact (hJ.1 rfl).elim
    · exact Or.inl hxJ
    · exact Or.inr hxJ
  by_cases hH'Z : H' ∈ Z
  · refine hirr K₁ hK1 ((isRedundant_iff_subset hK1).mpr fun x hx ↦ ?_)
    rw [fsetErase_eq_erase]
    rcases hsub1 hx with hx2 | hx'
    · exact mem_hpUnion_iff.mpr ⟨K₂, Finset.mem_erase.mpr ⟨hK2ne, hK2⟩, hx2⟩
    · exact mem_hpUnion_iff.mpr ⟨H', Finset.mem_erase.mpr ⟨hH'ne, hH'Z⟩, hx'⟩
  · let Z1 : Finset Halfplane := insert H' (Z.erase K₁)
    have hZ1H : Z1 ⊆ H := by
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hrest
      · exact hH'H
      · exact hZH (Finset.mem_of_mem_erase hrest)
    have hsubU : hpUnion Z ⊆ hpUnion Z1 := by
      intro x hx
      obtain ⟨J, hJZ, hxJ⟩ := mem_hpUnion_iff.mp hx
      by_cases hJ1 : J = K₁
      · subst hJ1
        rcases hsub1 hxJ with hx2 | hx'
        · exact mem_hpUnion_iff.mpr
            ⟨K₂, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hK2ne, hK2⟩), hx2⟩
        · exact mem_hpUnion_iff.mpr ⟨H', Finset.mem_insert_self _ _, hx'⟩
      · exact mem_hpUnion_iff.mpr
          ⟨J, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hJ1, hJZ⟩), hxJ⟩
    have hprec : Prec Z Z1 := by
      refine ⟨hsubU, fun hrev ↦ ?_⟩
      have heqU : hpUnion Z1 = hpUnion Z := Set.Subset.antisymm hrev hsubU
      have hprop := fact_2propR_i hirr hnotU hK1 hH'ne
      have hZ1eq : Z1 = fsetInsert H' (fsetErase Z K₁) := by
        rw [fsetInsert_eq_insert, fsetErase_eq_erase]
      rw [hZ1eq] at heqU
      exact hprop heqU.symm
    have hs1 : Z \ Z1 = {K₁} := by
      ext J
      simp only [Finset.mem_sdiff, Z1, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
        not_or, not_and]
      constructor
      · rintro ⟨hJZ, _, h2⟩; by_contra hne; exact h2 hne hJZ
      · rintro rfl; exact ⟨hK1, hH'ne.symm, fun h _ ↦ h rfl⟩
    have hs2 : Z1 \ Z = {H'} := by
      ext J
      simp only [Finset.mem_sdiff, Z1, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hJZ⟩, hnot⟩
        · rfl
        · exact (hnot hJZ).elim
      · rintro rfl; exact ⟨Or.inl rfl, hH'Z⟩
    exact hstab ⟨Z1, hZ1H,
      ⟨by rw [hs1, hs2, Finset.card_singleton, Finset.card_singleton], by rw [hs1]; simp⟩, hprec⟩

/-- Helper for Lemma 3.8: angle order on 4 halfplanes in clockwise order. -/
private theorem hpAngle_sub_order {A B C D : Halfplane}
    (hAB : 0 < hpAngle A B) (hBC : hpAngle A B < hpAngle A C)
    (hCD : hpAngle A C < hpAngle A D) :
    (0 < hpAngle B C ∧ hpAngle B C < hpAngle B D) ∧
    (0 < hpAngle D A ∧ hpAngle D A < hpAngle D B) := by
  have h1 := cwAngle_add_of_lt A.normal_ne_zero B.normal_ne_zero C.normal_ne_zero hBC
  have h2 := cwAngle_add_of_lt A.normal_ne_zero B.normal_ne_zero D.normal_ne_zero (hBC.trans hCD)
  have hDA_sym := cwAngle_symm_add A.normal_ne_zero D.normal_ne_zero (hAB.trans (hBC.trans hCD)).ne'
  have hAD_lt : hpAngle A D < 2 * Real.pi := cwAngle_lt_two_pi A.normal D.normal
  have hDA_pos : 0 < hpAngle D A := by
    simp only [hpAngle_eq_cwAngle] at hDA_sym hAD_lt ⊢; linarith
  have hDB_sym := cwAngle_symm_add B.normal_ne_zero D.normal_ne_zero h2.2.ne'
  have hDB_eq : hpAngle D B = hpAngle D A + hpAngle A B := by
    simp only [hpAngle_eq_cwAngle] at h2 hDA_sym hDB_sym ⊢; linarith
  exact ⟨⟨h1.2, by simp only [hpAngle_eq_cwAngle] at h1 h2 hCD ⊢; linarith⟩, ⟨hDA_pos, by linarith⟩⟩

/-- Shared contradiction helper for Subcases 4a and 4b of Lemma 3.8: given three halfplanes
`A, B, C` in clockwise order with `0 < ang(A, B) < ang(A, C) ≤ π`, `q ∈ A ∩ C \ B`, `B ∈ Z`,
`A ∈ H`, `C ∈ H`, and `⋃ H ≠ ℝ²`, if one of `{A, C}` lies in `Z \ {B}` and the other differs
from `B`, then `B` is redundant in `{B, A, C}`, contradicting irreducibility / `1`-stability. -/
private theorem lem_adderr_triple_contradiction {H Z : Finset Halfplane}
    {A B C : Halfplane} {q : Point 2}
    (hZH : Z ⊆ H) (hnotU : hpUnion H ≠ Set.univ) (hirr : IsIrreducible Z)
    (hstab : IsKStable H 1 Z)
    (hAH : A ∈ H) (hCH : C ∈ H) (hBZ : B ∈ Z)
    (hAB_pos : 0 < hpAngle A B) (hAB_lt : hpAngle A B < hpAngle A C)
    (hAC_le : hpAngle A C ≤ Real.pi)
    (hqA : q ∈ A) (hqC : q ∈ C) (hqnotB : q ∉ B)
    (hother : (A ∈ Z ∧ A ≠ B ∧ C ≠ B) ∨ (C ∈ Z ∧ C ≠ B ∧ A ≠ B)) : False := by
  classical
  have hnotUZ : hpUnion Z ≠ Set.univ := fun hu ↦
    hnotU (Set.eq_univ_of_subset (hpUnion_mono hZH) hu)
  let E : Fin 3 → Halfplane := ![A, B, C]
  have hEinc : ∀ i j : Fin 3, 0 < i.1 → i.1 < j.1 →
      0 < hpAngle (E ⟨0, by omega⟩) (E i) ∧
      hpAngle (E ⟨0, by omega⟩) (E i) < hpAngle (E ⟨0, by omega⟩) (E j) := by
    intro i j hi hij
    fin_cases i <;> fin_cases j <;> simp_all [E]
  have hElast_pos : 0 < hpAngle (E ⟨0, by omega⟩) (E ⟨2, by omega⟩) :=
    by simpa [E] using hAB_pos.trans hAB_lt
  have hElast_le : hpAngle (E ⟨0, by omega⟩) (E ⟨2, by omega⟩) ≤ Real.pi :=
    by simpa [E] using hAC_le
  have hnot_u2 : ((E ⟨0, by omega⟩ : Set (Point 2)) ∪
      (E ⟨2, by omega⟩ : Set (Point 2))) ≠ Set.univ := fun hu ↦ by
    refine hnotU (Set.eq_univ_of_subset (fun x hx ↦ ?_) hu)
    rcases hx with h | h
    · exact mem_hpUnion_iff.mpr ⟨A, hAH, h⟩
    · exact mem_hpUnion_iff.mpr ⟨C, hCH, h⟩
  have hfact := fact_2propH (by omega : 2 ≤ 3) E hEinc hElast_pos hElast_le
  have hnot_irr : ¬ IsIrreducible (fsetImage E Finset.univ) := fun hirrE ↦ by
    have hinter := hfact.2 hirrE
    have hqE : q ∈ hpInter (fsetImage E Finset.univ) := by
      rw [hinter]; exact ⟨hqA, hqC⟩
    exact hqnotB (mem_hpInter_iff.mp hqE B (mem_fsetImage.mpr ⟨1, Finset.mem_univ _, rfl⟩))
  have hnr := hfact.1 hnot_u2
  have hred_B : IsRedundant B (fsetImage E Finset.univ) := by
    by_contra hnot
    refine hnot_irr fun K hK hred ↦ ?_
    obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hK
    fin_cases i
    · exact hnr.1 hred
    · exact hnot hred
    · exact hnr.2 hred
  rcases hother with ⟨hAZ, hAneB, hCneB⟩ | ⟨hCZ, hCneB, hAneB⟩
  · have hEset : fsetImage E Finset.univ = toFset [B, A, C] := by
      ext J
      simp only [mem_fsetImage, Finset.mem_univ, true_and, mem_toFset, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [E]
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    exact not_redundant_triple_of_stable hZH hnotUZ hirr hstab hBZ hAZ hAneB hCH hCneB
      (hEset ▸ hred_B)
  · have hEset : fsetImage E Finset.univ = toFset [B, C, A] := by
      ext J
      simp only [mem_fsetImage, Finset.mem_univ, true_and, mem_toFset, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [E]
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
    exact not_redundant_triple_of_stable hZH hnotUZ hirr hstab hBZ hCZ hCneB hAH hAneB
      (hEset ▸ hred_B)

/-- Pointwise form of **Lemma 3.8 (`\label{lem-adderr}`, `main.tex:760-819`)**: when
`⋃ H ≠ ℝ²`, for any `1`-stable minimum-size set cover `Z` of `S` inside `H`, every point `p` and
every set cover `Z' ⊆ H` of `S` satisfy `pointMemb p Z ≤ pointMemb p Z' + 2`. -/
theorem lem_adderr_pointwise {S : Finset (Point 2)} {H Z Z' : Finset Halfplane}
    (hnotU : hpUnion H ≠ Set.univ) (hmin : IsMinSetCover S H Z) (hstab : IsKStable H 1 Z)
    (hZ'H : Z' ⊆ H) (hZ'cov : IsSetCover S Z') (p : Point 2) :
    pointMemb p Z ≤ pointMemb p Z' + 2 := by
  classical
  let Zp : Finset Halfplane := Z.filter fun K ↦ p ∈ K
  have hcardZp : Zp.card = pointMemb p Z := (pointMemb_eq_card_filter p Z).symm
  by_cases hr3 : Zp.card ≤ 2
  · omega
  push Not at hr3
  have hZirr : IsIrreducible Z := isMinSetCover_irreducible hmin
  have hnotUZ : hpUnion Z ≠ Set.univ := fun hu ↦
    hnotU (Set.eq_univ_of_subset (hpUnion_mono hmin.1) hu)
  have hZp_sub : Zp ⊆ Z := Finset.filter_subset _ _
  have hZp_irr : IsIrreducible Zp := isIrreducible_subset hZp_sub hZirr
  have hZp_notU : hpUnion Zp ≠ Set.univ := fun hu ↦
    hnotU (Set.eq_univ_of_subset (hpUnion_mono (hZp_sub.trans hmin.1)) hu)
  have hp_inter : p ∈ hpInter Zp := by
    rw [mem_hpInter_iff]; intro K hK; exact (Finset.mem_filter.mp hK).2
  obtain ⟨L, hLnd, hLfin, hLbnd, hLinc⟩ := fact_2propR_ii hZp_irr hZp_notU ⟨p, hp_inter⟩
  have hLlen : L.length = Zp.card := by rw [← card_toFset_of_nodup hLnd, hLfin]
  have hLinj : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), L[a] = L[b] → a = b :=
    fun {a b} ha hb h ↦ congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLnd)
      (show (fun i : Fin L.length ↦ L[i]) ⟨a, ha⟩ = (fun i : Fin L.length ↦ L[i]) ⟨b, hb⟩ from h))
  let H₁ : Halfplane := L[0]'(by omega)
  let Hr : Halfplane := L[L.length - 1]'(by omega)
  have hH1_Zp : H₁ ∈ Zp := hLfin ▸ mem_toFset.mpr (List.getElem_mem (l := L) (n := 0) (by omega))
  have hHr_Zp : Hr ∈ Zp :=
    hLfin ▸ mem_toFset.mpr (List.getElem_mem (l := L) (n := L.length - 1) (by omega))
  have hH1_Z : H₁ ∈ Z := hZp_sub hH1_Zp
  have hHr_Z : Hr ∈ Z := hZp_sub hHr_Zp
  have hH1_p : p ∈ H₁ := (Finset.mem_filter.mp hH1_Zp).2
  have hHr_p : p ∈ Hr := (Finset.mem_filter.mp hHr_Zp).2
  have hH1_ne_Hr : H₁ ≠ Hr := fun h ↦ by have := hLinj (by omega) (by omega) h; omega
  let Mid : Finset Halfplane := (Zp.erase H₁).erase Hr
  have hMid_sub : Mid ⊆ Z :=
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hZp_sub
  have hMid_card : Mid.card = Zp.card - 2 := by
    have hHr_in : Hr ∈ Zp.erase H₁ := Finset.mem_erase.mpr ⟨hH1_ne_Hr.symm, hHr_Zp⟩
    rw [Finset.card_erase_of_mem hHr_in, Finset.card_erase_of_mem hH1_Zp]
    omega
  let S₀ : Finset (Point 2) :=
    S.filter fun q ↦ (∃ K ∈ Mid, q ∈ K) ∧ ∀ K ∈ Z \ Mid, q ∉ K
  let Z₀' : Finset Halfplane := Z'.filter fun K ↦ ∃ q ∈ S₀, q ∈ K
  have hZ0'_card : Zp.card - 2 ≤ Z₀'.card := by
    by_contra hlt
    push Not at hlt
    let Znew : Finset Halfplane := (Z \ Mid) ∪ Z₀'
    have hZnew_H : Znew ⊆ H :=
      Finset.union_subset (Finset.sdiff_subset.trans hmin.1)
        ((Finset.filter_subset _ _).trans hZ'H)
    have hZnew_cov : IsSetCover S Znew := by
      intro q hq
      by_cases hex : ∃ K ∈ Z \ Mid, q ∈ K
      · obtain ⟨K, hK, hqK⟩ := hex
        exact ⟨K, Finset.mem_union_left _ hK, hqK⟩
      · push Not at hex
        obtain ⟨K, hKZ, hqK⟩ := hmin.2.1 q hq
        have hKMid : K ∈ Mid := by
          by_contra hnot; exact hex K (Finset.mem_sdiff.mpr ⟨hKZ, hnot⟩) hqK
        have hqS0 : q ∈ S₀ := Finset.mem_filter.mpr ⟨hq, ⟨K, hKMid, hqK⟩, hex⟩
        obtain ⟨K', hK'Z', hqK'⟩ := hZ'cov q hq
        exact ⟨K', Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hK'Z', q, hqS0, hqK'⟩), hqK'⟩
    have hcard_lt : Znew.card < Z.card := by
      have h1 : Znew.card ≤ (Z \ Mid).card + Z₀'.card := Finset.card_union_le _ _
      have h2 : (Z \ Mid).card = Z.card - Mid.card := Finset.card_sdiff_of_subset hMid_sub
      have h3 : Mid.card ≤ Z.card := Finset.card_le_card hMid_sub
      omega
    have hge := hmin.2.2 Znew hZnew_H hZnew_cov
    omega
  have hall_p : ∀ H' ∈ Z₀', p ∈ H' := by
    intro H' hH'
    obtain ⟨hH'Z', q, hqS0, hqH'⟩ := Finset.mem_filter.mp hH'
    obtain ⟨_, ⟨Hm, hHm_Mid, hqHm⟩, hq_out⟩ := Finset.mem_filter.mp hqS0
    have hH'H : H' ∈ H := hZ'H hH'Z'
    have hH1_notMid : H₁ ∉ Mid := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hHr_notMid : Hr ∉ Mid := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hq_notH1 : q ∉ H₁ := hq_out H₁ (Finset.mem_sdiff.mpr ⟨hH1_Z, hH1_notMid⟩)
    have hq_notHr : q ∉ Hr := hq_out Hr (Finset.mem_sdiff.mpr ⟨hHr_Z, hHr_notMid⟩)
    have hH'ne1 : H' ≠ H₁ := fun h ↦ hq_notH1 (h ▸ hqH')
    have hH'ner : H' ≠ Hr := fun h ↦ hq_notHr (h ▸ hqH')
    have hT_irr : IsIrreducible (toFset [H₁, Hr, H']) := by
      intro K hK hred
      simp only [mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with hEq | hEq | hEq
      · rw [hEq] at hred
        exact not_redundant_triple_of_stable hmin.1 hnotUZ hZirr hstab hH1_Z hHr_Z
          hH1_ne_Hr.symm hH'H hH'ne1 hred
      · rw [hEq] at hred
        have hswap : toFset [H₁, Hr, H'] = toFset [Hr, H₁, H'] := by
          ext J; simp only [mem_toFset, List.mem_cons, List.not_mem_nil, or_false]; tauto
        exact not_redundant_triple_of_stable hmin.1 hnotUZ hZirr hstab hHr_Z hH1_Z hH1_ne_Hr
          hH'H hH'ner (hswap ▸ hred)
      · rw [hEq] at hred
        have hs := (isRedundant_iff_subset (mem_toFset.mpr (by simp : H' ∈ [H₁, Hr, H']))).mp hred
        obtain ⟨J, hJ, hqJ⟩ := mem_hpUnion_iff.mp (hs hqH')
        rw [fsetErase_eq_erase, Finset.mem_erase, mem_toFset] at hJ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ.2 with rfl | rfl | rfl
        · exact hq_notH1 hqJ
        · exact hq_notHr hqJ
        · exact hJ.1 rfl
    have hHr_bnd := hLbnd ⟨L.length - 1, by omega⟩ (by change 0 < L.length - 1; omega)
    have hH1Hr_lt : hpAngle H₁ Hr < Real.pi := hHr_bnd.2
    by_cases h0 : hpAngle H₁ H' = 0
    · rcases hp_subset_or_subset_of_hpAngle_zero h0 with hsub | hsub
      · exact hsub hH1_p
      · exact (hq_notH1 (hsub hqH')).elim
    have hpos' : 0 < hpAngle H₁ H' := lt_of_le_of_ne (cwAngle_nonneg _ _) (Ne.symm h0)
    rcases lt_trichotomy (hpAngle H₁ H') (hpAngle H₁ Hr) with hlt | heq | hgt
    · let E : Fin 3 → Halfplane := ![H₁, H', Hr]
      have hEset : fsetImage E Finset.univ = toFset [H₁, Hr, H'] := by
        ext J
        simp only [mem_fsetImage, Finset.mem_univ, true_and, mem_toFset, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [E]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
      have hEinc : ∀ i j : Fin 3, 0 < i.1 → i.1 < j.1 →
          0 < hpAngle (E ⟨0, by omega⟩) (E i) ∧
          hpAngle (E ⟨0, by omega⟩) (E i) < hpAngle (E ⟨0, by omega⟩) (E j) := by
        intro i j hi hij
        fin_cases i <;> fin_cases j <;> simp_all [E]
      have hinter := fact_2propH_ii (by omega : 2 ≤ 3) E hEinc
        (by simpa [E] using hH1Hr_lt.le) (hEset.symm ▸ hT_irr)
      have hpE : p ∈ hpInter (fsetImage E Finset.univ) := by
        rw [hinter]; exact ⟨hH1_p, hHr_p⟩
      exact mem_hpInter_iff.mp hpE H' (mem_fsetImage.mpr ⟨1, Finset.mem_univ _, rfl⟩)
    · have h0r := cwAngle_eq_zero_of_cwAngle_eq H₁.normal_ne_zero Hr.normal_ne_zero
        H'.normal_ne_zero heq.symm
      rcases hp_subset_or_subset_of_hpAngle_zero h0r with hsub | hsub
      · exact hsub hHr_p
      · exact (hq_notHr (hsub hqH')).elim
    · exfalso
      have hHm_L : Hm ∈ L := mem_toFset.mp (hLfin.symm ▸
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hHm_Mid)
      obtain ⟨mIdx, hmLt, hL_m⟩ := List.getElem_of_mem hHm_L
      have hm_ne0 : mIdx ≠ 0 := fun h ↦ by
        have hEq : Hm = H₁ := by rw [← hL_m]; simp [H₁, h]
        exact hH1_notMid (hEq ▸ hHm_Mid)
      have hm_nel : mIdx ≠ L.length - 1 := fun h ↦ by
        have hEq : Hm = Hr := by rw [← hL_m]; simp [Hr, h]
        exact hHr_notMid (hEq ▸ hHm_Mid)
      have hHm_pos : 0 < hpAngle H₁ Hm := by
        rw [← hL_m]; exact (hLbnd ⟨mIdx, hmLt⟩ (by change 0 < mIdx; omega)).1
      have hHm_lt : hpAngle H₁ Hm < hpAngle H₁ Hr := by
        rw [← hL_m]
        exact hLinc ⟨mIdx, hmLt⟩ ⟨L.length - 1, by omega⟩
          (by change 0 < mIdx; omega) (by change mIdx < L.length - 1; omega)
      have hord := hpAngle_sub_order hHm_pos hHm_lt hgt
      have hHm_Z : Hm ∈ Z := hMid_sub hHm_Mid
      have hHm_ne_Hr : Hm ≠ Hr := fun h ↦ hHr_notMid (h ▸ hHm_Mid)
      have hHm_ne_H1 : Hm ≠ H₁ := fun h ↦ hH1_notMid (h ▸ hHm_Mid)
      by_cases hlepi : hpAngle Hm H' ≤ Real.pi
      · exact lem_adderr_triple_contradiction hmin.1 hnotU hZirr hstab
          (hmin.1 hHm_Z) hH'H hHr_Z hord.1.1 hord.1.2 hlepi hqHm hqH' hq_notHr
          (Or.inl ⟨hHm_Z, hHm_ne_Hr, hH'ner⟩)
      · push Not at hlepi
        have hH'Hm_lt : hpAngle H' Hm < Real.pi := by
          have hsym := cwAngle_symm_add Hm.normal_ne_zero H'.normal_ne_zero
            (hord.1.1.trans hord.1.2).ne'
          simp only [hpAngle_eq_cwAngle] at hsym hlepi ⊢; linarith
        exact lem_adderr_triple_contradiction hmin.1 hnotU hZirr hstab
          hH'H (hmin.1 hHm_Z) hH1_Z hord.2.1 hord.2.2 hH'Hm_lt.le hqH' hqHm hq_notH1
          (Or.inr ⟨hHm_Z, hHm_ne_H1, hH'ne1⟩)
  have hsub_p : Z₀' ⊆ Z'.filter fun K ↦ p ∈ K := fun K hK ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hK).1, hall_p K hK⟩
  have hle_p : Z₀'.card ≤ pointMemb p Z' := by
    rw [pointMemb_eq_card_filter]; exact Finset.card_le_card hsub_p
  omega

/-- **Lemma 3.8 (`\label{lem-adderr}`, `main.tex:760-819`)** (repaired statement): under the
standing assumption `⋃ H ≠ ℝ²` (`main.tex:708`), any `1`-stable minimum-size set cover `Z` of `S`
inside `H` satisfies `memb S' Z ≤ mmgscOpt S S' H + 2`. -/
theorem lem_adderr {S S' : Finset (Point 2)} {H Z : Finset Halfplane}
    (hnotU : hpUnion H ≠ Set.univ) (hmin : IsMinSetCover S H Z) (hstab : IsKStable H 1 Z) :
    memb S' Z ≤ mmgscOpt S S' H + 2 := by
  have hcovH : IsSetCover S H := hmin.2.1.mono_right hmin.1
  obtain ⟨Zopt, hZoptH, hZoptCov, hZoptMemb⟩ := exists_mmgscOpt (S' := S') hcovH
  rw [memb_le_iff]
  intro p hp
  have h1 := lem_adderr_pointwise hnotU hmin hstab hZoptH hZoptCov p
  have h2 : pointMemb p Zopt ≤ mmgscOpt S S' H := hZoptMemb ▸ pointMemb_le_memb hp
  omega

/-- Counterexample refuting the literal printed conclusion `|Z| ≤ opt(S, S', H) + 2` in Lemma 3.8
(`main.tex:761`, typo for `memb(S', Z) ≤ opt(S, S', H) + 2`): four points `(±2, 0), (0, ±2)`
covered by four pairwise-disjoint halfplanes `x ≥ 1, x ≤ -1, y ≥ 1, y ≤ -1` form a `1`-stable
minimum-size set cover `Z = H` with `⋃ H ≠ ℝ²`, `opt(S, S, H) = 1`, and `|Z| = 4 > 1 + 2`. -/
theorem lem_adderr_card_counterexample :
    ∃ (S : Finset (Point 2)) (H Z : Finset Halfplane),
      hpUnion H ≠ Set.univ ∧
      IsMinSetCover S H Z ∧
      IsKStable H 1 Z ∧
      mmgscOpt S S H + 2 < Z.card := by
  classical
  let hR : Halfplane := ⟨1, 0, -1, by norm_num⟩
  let hL : Halfplane := ⟨-1, 0, -1, by norm_num⟩
  let hU : Halfplane := ⟨0, 1, -1, by norm_num⟩
  let hD : Halfplane := ⟨0, -1, -1, by norm_num⟩
  let pR : Point 2 := mkPt2 2 0
  let pL : Point 2 := mkPt2 (-2) 0
  let pU : Point 2 := mkPt2 0 2
  let pD : Point 2 := mkPt2 0 (-2)
  let S : Finset (Point 2) := toFset [pR, pL, pU, pD]
  let H : Finset Halfplane := toFset [hR, hL, hU, hD]
  have hnotU : hpUnion H ≠ Set.univ := fun hu ↦ by
    have h0 : (0 : Point 2) ∈ hpUnion H := by rw [hu]; trivial
    obtain ⟨K, hKH, h0K⟩ := mem_hpUnion_iff.mp h0
    simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
    rcases hKH with rfl | rfl | rfl | rfl <;>
      · rw [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear] at h0K
        simp [hR, hL, hU, hD] at h0K; linarith
  have hmem_tab :
      (pR ∈ hR ∧ pR ∉ hL ∧ pR ∉ hU ∧ pR ∉ hD) ∧
      (pL ∉ hR ∧ pL ∈ hL ∧ pL ∉ hU ∧ pL ∉ hD) ∧
      (pU ∉ hR ∧ pU ∉ hL ∧ pU ∈ hU ∧ pU ∉ hD) ∧
      (pD ∉ hR ∧ pD ∉ hL ∧ pD ∉ hU ∧ pD ∈ hD) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      · simp only [Halfplane.mem_iff_eval, Halfplane.eval_eq_linear, hR, hL, hU, hD, pR, pL, pU, pD,
          mkPt2_zero, mkPt2_one]
        norm_num
  have hcov : IsSetCover S H := by
    intro p hp
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hR, mem_toFset.mpr (by simp), hmem_tab.1.1⟩
    · exact ⟨hL, mem_toFset.mpr (by simp), hmem_tab.2.1.2.1⟩
    · exact ⟨hU, mem_toFset.mpr (by simp), hmem_tab.2.2.1.2.2.1⟩
    · exact ⟨hD, mem_toFset.mpr (by simp), hmem_tab.2.2.2.2.2.2⟩
  have hmin : IsMinSetCover S H H := by
    refine ⟨Finset.Subset.rfl, hcov, fun Z' hZ'H hZ'cov ↦ Finset.card_le_card fun K hKH ↦ ?_⟩
    simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
    rcases hKH with rfl | rfl | rfl | rfl
    · obtain ⟨J, hJZ', hpJ⟩ := hZ'cov pR (mem_toFset.mpr (by simp))
      have hJH := hZ'H hJZ'
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hJH
      rcases hJH with rfl | rfl | rfl | rfl
      · exact hJZ'
      · exact (hmem_tab.1.2.1 hpJ).elim
      · exact (hmem_tab.1.2.2.1 hpJ).elim
      · exact (hmem_tab.1.2.2.2 hpJ).elim
    · obtain ⟨J, hJZ', hpJ⟩ := hZ'cov pL (mem_toFset.mpr (by simp))
      have hJH := hZ'H hJZ'
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hJH
      rcases hJH with rfl | rfl | rfl | rfl
      · exact (hmem_tab.2.1.1 hpJ).elim
      · exact hJZ'
      · exact (hmem_tab.2.1.2.2.1 hpJ).elim
      · exact (hmem_tab.2.1.2.2.2 hpJ).elim
    · obtain ⟨J, hJZ', hpJ⟩ := hZ'cov pU (mem_toFset.mpr (by simp))
      have hJH := hZ'H hJZ'
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hJH
      rcases hJH with rfl | rfl | rfl | rfl
      · exact (hmem_tab.2.2.1.1 hpJ).elim
      · exact (hmem_tab.2.2.1.2.1 hpJ).elim
      · exact hJZ'
      · exact (hmem_tab.2.2.1.2.2.2 hpJ).elim
    · obtain ⟨J, hJZ', hpJ⟩ := hZ'cov pD (mem_toFset.mpr (by simp))
      have hJH := hZ'H hJZ'
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hJH
      rcases hJH with rfl | rfl | rfl | rfl
      · exact (hmem_tab.2.2.2.1 hpJ).elim
      · exact (hmem_tab.2.2.2.2.1 hpJ).elim
      · exact (hmem_tab.2.2.2.2.2.1 hpJ).elim
      · exact hJZ'
  have hstab : IsKStable H 1 H := fun ⟨Z', hZ'H, _, hprec⟩ ↦ hprec.2 (hpUnion_mono hZ'H)
  have hmemb1 : memb S H ≤ 1 := by
    rw [memb_le_iff]
    intro p hp
    rw [pointMemb_eq_card_filter]
    simp only [S, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine (Finset.card_le_card (t := {hR}) fun K hK ↦ ?_).trans (by simp)
      obtain ⟨hKH, hpK⟩ := Finset.mem_filter.mp hK
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
      rcases hKH with rfl | rfl | rfl | rfl
      · simp
      · exact (hmem_tab.1.2.1 hpK).elim
      · exact (hmem_tab.1.2.2.1 hpK).elim
      · exact (hmem_tab.1.2.2.2 hpK).elim
    · refine (Finset.card_le_card (t := {hL}) fun K hK ↦ ?_).trans (by simp)
      obtain ⟨hKH, hpK⟩ := Finset.mem_filter.mp hK
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
      rcases hKH with rfl | rfl | rfl | rfl
      · exact (hmem_tab.2.1.1 hpK).elim
      · simp
      · exact (hmem_tab.2.1.2.2.1 hpK).elim
      · exact (hmem_tab.2.1.2.2.2 hpK).elim
    · refine (Finset.card_le_card (t := {hU}) fun K hK ↦ ?_).trans (by simp)
      obtain ⟨hKH, hpK⟩ := Finset.mem_filter.mp hK
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
      rcases hKH with rfl | rfl | rfl | rfl
      · exact (hmem_tab.2.2.1.1 hpK).elim
      · exact (hmem_tab.2.2.1.2.1 hpK).elim
      · simp
      · exact (hmem_tab.2.2.1.2.2.2 hpK).elim
    · refine (Finset.card_le_card (t := {hD}) fun K hK ↦ ?_).trans (by simp)
      obtain ⟨hKH, hpK⟩ := Finset.mem_filter.mp hK
      simp only [H, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hKH
      rcases hKH with rfl | rfl | rfl | rfl
      · exact (hmem_tab.2.2.2.1 hpK).elim
      · exact (hmem_tab.2.2.2.2.1 hpK).elim
      · exact (hmem_tab.2.2.2.2.2.1 hpK).elim
      · simp
  have hopt1 : mmgscOpt S S H ≤ 1 := (mmgscOpt_le Finset.Subset.rfl hcov).trans hmemb1
  have hcard4 : H.card = 4 := by
    have hnd : [hR, hL, hU, hD].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        · intro h; have ha := congrArg Halfplane.a h; have hb := congrArg Halfplane.b h
          simp only [hR, hL, hU, hD] at ha hb; linarith
    rw [card_toFset_of_nodup hnd]; rfl
  exact ⟨S, H, H, hnotU, hmin, hstab, by omega⟩

/-! ### Constant Additive-Error Algorithm and PTAS (`main.tex:828-848`) -/

/-- Polynomial-time additive-error-`3` approximation algorithm for generalized MMGSC with halfplanes
(`main.tex:706-708, 828-830`): dispatches on whether `⋃ H = ℝ²` (using Helly's theorem for a
size-`≤ 3` cover) or runs `1`-swap local search (`lem_localsearch` + `lem_adderr`). -/
noncomputable def halfplaneAddErrAlg (S : List (Point 2)) (H : List Halfplane) :
    TimeM ℕ (Option (List Halfplane)) := do
  let univCov ← timeCheckUnivCover H
  match univCov with
  | some Z3 => tickRet (some Z3)
  | none => halfplaneLocalSearch S H 1

/-- Correctness and polynomial time bound for `halfplaneAddErrAlg` (`main.tex:828-830`). -/
theorem halfplaneAddErrAlg_spec (S S' : List (Point 2)) (H : List Halfplane)
    (hcov : IsSetCover (toFset S) (toFset H)) :
    ∃ Z, (halfplaneAddErrAlg S H).ret = some Z ∧
      toFset Z ⊆ toFset H ∧
      IsSetCover (toFset S) (toFset Z) ∧
      memb (toFset S') (toFset Z) ≤ mmgscOpt (toFset S) (toFset S') (toFset H) + 3 ∧
      (halfplaneAddErrAlg S H).time ≤ 80 * (H.length + 5) ^ 26 := by
  have hchk := timeCheckUnivCover_spec H
  have htchk := timeCheckUnivCover_time_le H
  have h4 : 4 * (H.length + 1) ^ 3 + 1 ≤ 5 * (H.length + 5) ^ 26 := by
    have h1 : (H.length + 1) ^ 3 ≤ (H.length + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (H.length + 5) ^ 3 ≤ (H.length + 5) ^ 26 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ (H.length + 5) ^ 26 := Nat.one_le_pow 26 (H.length + 5) (by omega)
    omega
  cases hu : (timeCheckUnivCover H).ret with
  | some Z3 =>
    obtain ⟨hZ3H, hZ3len, hZ3u⟩ := hchk.1 Z3 hu
    have hZ3cov : IsSetCover (toFset S) (toFset Z3) := fun p _ ↦
      mem_hpUnion_iff.mp (hZ3u.symm ▸ Set.mem_univ p)
    have hZ3memb : memb (toFset S') (toFset Z3) ≤ 3 :=
      (memb_le_card _ _).trans ((card_toFset_le Z3).trans hZ3len)
    refine ⟨Z3, ?_, hZ3H, hZ3cov, by omega, ?_⟩
    · simp [halfplaneAddErrAlg, hu]
    · simp only [halfplaneAddErrAlg, TimeM.time_bind, hu, time_tickRet]
      omega
  | none =>
    have hnotU : hpUnion (toFset H) ≠ Set.univ := fun h ↦ by
      have := hchk.2 h; rw [hu] at this; simp at this
    obtain ⟨Z, hZret, hZmin, hZstab, hZtime⟩ := lem_localsearch S H 1 hcov
    have hadd : memb (toFset S') (toFset Z) ≤ mmgscOpt (toFset S) (toFset S') (toFset H) + 2 :=
      lem_adderr hnotU hZmin hZstab
    refine ⟨Z, ?_, hZmin.1, hZmin.2.1, by omega, ?_⟩
    · simp [halfplaneAddErrAlg, hu, hZret]
    · simp only [halfplaneAddErrAlg, TimeM.time_bind, hu]
      have hZtime' : (halfplaneLocalSearch S H 1).time ≤ 75 * (H.length + 5) ^ 26 := by
        simpa using hZtime
      omega

/-- Exact-search loop checking `k, k + 1, ..., k + rem - 1` via `halfplaneExactDecisionAlg`. -/
private noncomputable def ptasExactLoop (S S' : List (Point 2)) (H : List Halfplane) :
    ℕ → ℕ → TimeM ℕ (Option (List Halfplane))
  | _, 0 => tickRet none
  | k, rem + 1 => do
    let res ← halfplaneExactDecisionAlg S S' H k
    match res with
    | some Z => tickRet (some Z)
    | none => ptasExactLoop S S' H (k + 1) rem

/-- Parameterized PTAS driver with cutoff `K : ℕ`. -/
private noncomputable def mmgscHalfplanesPTASWithK (K : ℕ) (S S' : List (Point 2))
    (H : List Halfplane) : TimeM ℕ (Option (List Halfplane)) := do
  let rAdd ← halfplaneAddErrAlg S H
  match rAdd with
  | none => tickRet none
  | some Z =>
    if K ≤ memb (toFset S') (toFset Z) then
      tickRet (some Z)
    else
      ptasExactLoop S S' H 0 K

/-- PTAS algorithm for generalized MMGSC with halfplanes (`main.tex:834-848`): computes a
constant-additive-error cover `Z_add`; if its membership is at least `⌈3(1+ε)/ε⌉` it is already a
`(1+ε)`-approximation, otherwise `opt < ⌈3(1+ε)/ε⌉` and exact search finds an optimal solution in
`n^{O(1/ε)}` time. -/
noncomputable def mmgscHalfplanesPTAS (ε : ℝ) (S S' : List (Point 2)) (H : List Halfplane) :
    TimeM ℕ (Option (List Halfplane)) :=
  mmgscHalfplanesPTASWithK (Nat.ceil ((1 + ε) / ε * 3)) S S' H

/-- Exact-loop helper used in the small-optimum branch of `thm_half`. -/
private theorem ptasExactLoop_of_opt_lt {S S' : List (Point 2)} {H : List Halfplane}
    (hcov : IsSetCover (toFset S) (toFset H)) {K : ℕ}
    (hopt_lt : mmgscOpt (toFset S) (toFset S') (toFset H) < K) :
    let opt := mmgscOpt (toFset S) (toFset S') (toFset H)
    ∃ Z, (ptasExactLoop S S' H 0 K).ret = some Z ∧
      toFset Z ⊆ toFset H ∧
      IsSetCover (toFset S) (toFset Z) ∧
      memb (toFset S') (toFset Z) = opt ∧
      (ptasExactLoop S S' H 0 K).time ≤
        41 * (opt + 1) * (H.length + 5) ^ (12 * opt + 23) := by
  let opt := mmgscOpt (toFset S) (toFset S') (toFset H)
  obtain ⟨Zopt, hZoptH, hZoptCov, hZoptMemb⟩ := exists_mmgscOpt (S' := toFset S') hcov
  have hloop : ∀ (rem k : ℕ), k ≤ opt → opt < k + rem →
      ∃ Z, (ptasExactLoop S S' H k rem).ret = some Z ∧
        toFset Z ⊆ toFset H ∧
        IsSetCover (toFset S) (toFset Z) ∧
        memb (toFset S') (toFset Z) = opt ∧
        (ptasExactLoop S S' H k rem).time ≤
          41 * (opt - k + 1) * (H.length + 5) ^ (12 * opt + 23) := by
    intro rem
    induction rem with
    | zero => intro k _ hlt; omega
    | succ rem ih =>
      intro k hk hlt
      have hdec := halfplaneExactDecisionAlg_spec S S' H k
      by_cases hkeq : k = opt
      · subst hkeq
        obtain ⟨Z, hZ, _⟩ := hdec.2.1 Zopt hZoptH hZoptCov (by omega)
        have hvalid := hdec.1 Z hZ
        have hge : opt ≤ memb (toFset S') (toFset Z) := mmgscOpt_le hvalid.1 hvalid.2.1
        refine ⟨Z, by simp [ptasExactLoop, hZ], hvalid.1, hvalid.2.1, by omega, ?_⟩
        simp only [ptasExactLoop, TimeM.time_bind, hZ, time_tickRet]
        have ht := hdec.2.2
        have h1 : 1 ≤ (H.length + 5) ^ (12 * opt + 23) :=
          Nat.one_le_pow (12 * opt + 23) (H.length + 5) (by omega)
        have hsub : opt - opt + 1 = 1 := by omega
        rw [hsub]; omega
      · have hnone : (halfplaneExactDecisionAlg S S' H k).ret = none := by
          cases hr : (halfplaneExactDecisionAlg S S' H k).ret with
          | none => rfl
          | some Z =>
            have hv := hdec.1 Z hr
            have hge : opt ≤ memb (toFset S') (toFset Z) := mmgscOpt_le hv.1 hv.2.1
            omega
        obtain ⟨Z, hZ, hZH, hZcov, hZmemb, htime⟩ := ih (k + 1) (by omega) (by omega)
        refine ⟨Z, by simp [ptasExactLoop, hnone, hZ], hZH, hZcov, hZmemb, ?_⟩
        simp only [ptasExactLoop, TimeM.time_bind, hnone]
        have ht := hdec.2.2
        have hpow : (H.length + 5) ^ (12 * k + 23) ≤ (H.length + 5) ^ (12 * opt + 23) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hstep : 41 * (opt - k + 1) = 41 + 41 * (opt - (k + 1) + 1) := by omega
        have hmul : 41 * (opt - k + 1) * (H.length + 5) ^ (12 * opt + 23) =
            41 * (H.length + 5) ^ (12 * opt + 23) +
            41 * (opt - (k + 1) + 1) * (H.length + 5) ^ (12 * opt + 23) := by
          rw [hstep, Nat.add_mul]
        omega
  simpa using hloop K 0 (Nat.zero_le opt) (by omega)

/-- Core PTAS analysis parameterized by an abstract cutoff `K : ℕ` satisfying
`(1 + ε) / ε * 3 ≤ K`, avoiding kernel reduction of `Nat.ceil`. -/
private theorem thm_half_with_K (ε : ℝ) (hε : 0 < ε) (K : ℕ) (hK_ge : (1 + ε) / ε * 3 ≤ (K : ℝ)) :
    ∀ (S S' : List (Point 2)) (H : List Halfplane),
      IsSetCover (toFset S) (toFset H) →
      ∃ Z, (mmgscHalfplanesPTASWithK K S S' H).ret = some Z ∧
        toFset Z ⊆ toFset H ∧
        IsSetCover (toFset S) (toFset Z) ∧
        (memb (toFset S') (toFset Z) : ℝ) ≤
          (1 + ε) * (mmgscOpt (toFset S) (toFset S') (toFset H) : ℝ) ∧
        (mmgscHalfplanesPTASWithK K S S' H).time ≤
          (81 + 41 * (K + 1)) * (H.length + 5) ^ (12 * K + 26) := by
  intro S S' H hcov
  let D : ℕ := 12 * K + 26
  let C : ℕ := 81 + 41 * (K + 1)
  let opt := mmgscOpt (toFset S) (toFset S') (toFset H)
  obtain ⟨Zadd, hAddRet, hAddH, hAddCov, hAddMemb, hAddTime⟩ :=
    halfplaneAddErrAlg_spec S S' H hcov
  have hD26 : (H.length + 5) ^ 26 ≤ (H.length + 5) ^ D :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h1D : 1 ≤ (H.length + 5) ^ D := Nat.one_le_pow D (H.length + 5) (by omega)
  by_cases hbig : K ≤ memb (toFset S') (toFset Zadd)
  · refine ⟨Zadd, ?_, hAddH, hAddCov, ?_, ?_⟩
    · simp [mmgscHalfplanesPTASWithK, hAddRet, hbig]
    · have hm_ge : (1 + ε) / ε * 3 ≤ (memb (toFset S') (toFset Zadd) : ℝ) :=
        hK_ge.trans (by exact_mod_cast hbig)
      have hmul : (1 + ε) * 3 ≤ ε * (memb (toFset S') (toFset Zadd) : ℝ) := by
        have h1 : ((1 + ε) / ε * 3) * ε = (1 + ε) * 3 := by field_simp [hε.ne']
        have h2 := mul_le_mul_of_nonneg_right hm_ge hε.le
        linarith
      have hopt_r : (memb (toFset S') (toFset Zadd) : ℝ) ≤ (opt : ℝ) + 3 := by
        exact_mod_cast hAddMemb
      have h3 := mul_le_mul_of_nonneg_left hopt_r (by linarith : (0 : ℝ) ≤ 1 + ε)
      linarith [hmul, h3]
    · simp only [mmgscHalfplanesPTASWithK, TimeM.time_bind, hAddRet, hbig, ↓reduceIte,
        time_tickRet]
      have hC_ge : 81 ≤ C := by omega
      have h1 : 80 * (H.length + 5) ^ 26 + 1 ≤ 81 * (H.length + 5) ^ D := by omega
      exact (Nat.add_le_add_right hAddTime 1).trans (h1.trans (Nat.mul_le_mul_right _ hC_ge))
  · push Not at hbig
    have hopt_le : opt ≤ memb (toFset S') (toFset Zadd) := mmgscOpt_le hAddH hAddCov
    have hopt_lt : opt < K := lt_of_le_of_lt hopt_le hbig
    obtain ⟨Z, hZret, hZH, hZcov, hZmemb, hZtime⟩ := ptasExactLoop_of_opt_lt hcov hopt_lt
    have hnotbig : ¬ K ≤ memb (toFset S') (toFset Zadd) := by omega
    refine ⟨Z, ?_, hZH, hZcov, ?_, ?_⟩
    · simp [mmgscHalfplanesPTASWithK, hAddRet, hnotbig, hZret]
    · rw [hZmemb]
      have hmul : (0 : ℝ) ≤ ε * (opt : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg opt)
      linarith
    · simp only [mmgscHalfplanesPTASWithK, TimeM.time_bind, hAddRet, hnotbig, ↓reduceIte]
      have hpowOpt : (H.length + 5) ^ (12 * opt + 23) ≤ (H.length + 5) ^ D :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hZtime' : (ptasExactLoop S S' H 0 K).time ≤ 41 * (K + 1) * (H.length + 5) ^ D :=
        hZtime.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 41 (by omega)) hpowOpt)
      have hmul : C * (H.length + 5) ^ D =
          81 * (H.length + 5) ^ D + 41 * (K + 1) * (H.length + 5) ^ D := by
        dsimp only [C]; rw [Nat.add_mul]
      change (halfplaneAddErrAlg S H).time + (ptasExactLoop S S' H 0 K).time ≤
        C * (H.length + 5) ^ D
      omega

/-- **Theorem 1.3 (`\label{thm-half}`, `main.tex:153-155, 848`)**: The generalized MMGSC problem
with halfplanes admits a polynomial-time approximation scheme (PTAS): for every `ε > 0`, there exist
constants `C, D : ℕ` (depending only on `ε`) such that for every feasible instance `(S, S', H)`,
`mmgscHalfplanesPTAS ε S S' H` returns a set cover `Z ⊆ H` of `S` with
`memb(S', Z) ≤ (1 + ε) * opt(S, S', H)` in at most `C * (|H| + 5)^D` steps (`n^{O(1/ε)}`). -/
theorem thm_half (ε : ℝ) (hε : 0 < ε) :
    ∃ (C D : ℕ), ∀ (S S' : List (Point 2)) (H : List Halfplane),
      IsSetCover (toFset S) (toFset H) →
      ∃ Z, (mmgscHalfplanesPTAS ε S S' H).ret = some Z ∧
        toFset Z ⊆ toFset H ∧
        IsSetCover (toFset S) (toFset Z) ∧
        (memb (toFset S') (toFset Z) : ℝ) ≤
          (1 + ε) * (mmgscOpt (toFset S) (toFset S') (toFset H) : ℝ) ∧
        (mmgscHalfplanesPTAS ε S S' H).time ≤ C * (H.length + 5) ^ D :=
  let K : ℕ := Nat.ceil ((1 + ε) / ε * 3)
  ⟨81 + 41 * (K + 1), 12 * K + 26, thm_half_with_K ε hε K (Nat.le_ceil _)⟩

end Papers.arxiv_2305_03985
