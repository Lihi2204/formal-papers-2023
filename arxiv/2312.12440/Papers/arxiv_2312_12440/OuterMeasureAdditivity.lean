module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Ure Anderson, "Intervals and Outer
   Measure on $\mathbb{R}$", arXiv:2312.12440 (v1), https://arxiv.org/abs/2312.12440. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12440.OuterMeasure

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Additivity of Outer Measure on $\mathbb{R}$ and Applications

Formalization of Section 3 (`Outer Measure`, Theorems 3.7–3.11), agreement with Lebesgue measure
`MeasureTheory.volume` on $\mathbb{R}$, and Section 2.9 (`The Need For Outer Measure`,
Examples 1 & 2) of Ross Ure Anderson, *Intervals and Outer Measure on $\mathbb{R}$*
(`arXiv:2312.12440v1`).

## Main declarations

* `Papers.«arxiv-2312.12440».realOuterMeasure_biUnion_finset_eq_of_bdd`: finite additivity of
  `realOuterMeasure` on pairwise disjoint bounded intervals (Theorem 3.7).
* `Papers.«arxiv-2312.12440».realOuterMeasure_iUnion_eq_of_bdd`: countable additivity of
  `realOuterMeasure` on pairwise disjoint bounded intervals (Theorem 3.8).
* `Papers.«arxiv-2312.12440».realOuterMeasure_eq_top_of_not_bdd` and
  `Papers.«arxiv-2312.12440».realOuterMeasure_eq_intervalLength`: agreement of `realOuterMeasure`
  with `intervalLength` on all (bounded and unbounded) intervals (Theorem 3.9).
* `Papers.«arxiv-2312.12440».realOuterMeasure_iUnion_eq_of_ordConnected`: countable additivity of
  `realOuterMeasure` on all pairwise disjoint intervals (Theorem 3.10).
* `Papers.«arxiv-2312.12440».realOuterMeasure_iUnion_eq_of_mem_systemOfIntervals`: countable
  additivity of `realOuterMeasure` on the system of intervals $\mathcal{I}$ (Theorem 3.11).
* `Papers.«arxiv-2312.12440».realOuterMeasure_apply_eq_volume`: agreement of `realOuterMeasure`
  with Mathlib's Lebesgue measure `volume` on all subsets of $\mathbb{R}$.
* `Papers.«arxiv-2312.12440».intervalLength_tsum_eq_of_iUnion_eq` and
  `Papers.«arxiv-2312.12440».iUnion_ssubset_Icc_zero_one_of_tsum_lt_one`: Section 2.9 Examples 1
  and 2 proved via outer measure.

## Source correspondence

* Section 2.9, Example 1 (`\label{sec:need-for-outer-measure}`):
  `intervalLength_tsum_eq_of_iUnion_eq`.
* Section 2.9, Example 2 (`\label{sec:need-for-outer-measure}`):
  `iUnion_ssubset_Icc_zero_one_of_tsum_lt_one`.
* Theorem 3.7 (`\label{thm:om-finite-add-bnd-int}`):
  `realOuterMeasure_biUnion_finset_eq_of_bdd`.
* Theorem 3.8 (`\label{thm:om-count-add-bnd-int}`): `realOuterMeasure_iUnion_eq_of_bdd`.
* Theorem 3.9 (`\label{thm:om-len-unbnd-interval}`): `realOuterMeasure_eq_top_of_not_bdd`,
  `realOuterMeasure_eq_intervalLength`.
* Theorem 3.10 (`\label{thm:om-count-add-all-int}`):
  `realOuterMeasure_iUnion_eq_of_ordConnected`.
* Theorem 3.11 (`\label{thm:om-count-add-sys-int}`):
  `realOuterMeasure_iUnion_eq_of_mem_systemOfIntervals`.
-/

public section

open Set MeasureTheory Function
open scoped ENNReal

namespace Papers.arxiv_2312_12440

/-! ### Finite Additivity wrt Bounded Intervals (Theorem 3.7) -/

private lemma exists_rightmost_of_pairwiseDisjoint {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {K : ι → Set ℝ} (hK : ∀ k ∈ s, (K k).OrdConnected)
    (hne : ∀ k ∈ s, (K k).Nonempty) (hbdd : ∀ k ∈ s, BddAbove (K k))
    (hdisj : (s : Set ι).PairwiseDisjoint K) :
    ∃ i₀ ∈ s, ∀ j ∈ s, j ≠ i₀ → ∀ x ∈ K j, ∀ y ∈ K i₀, x < y := by
  classical
  obtain ⟨i₁, hi₁s, hi₁max⟩ := Finset.exists_max_image s (fun k ↦ sSup (K k)) hs
  by_cases htie : ∃ i₂ ∈ s, sSup (K i₂) = sSup (K i₁) ∧ sSup (K i₂) ∈ K i₂
  · obtain ⟨i₀, hi₀s, hi₀eq, hi₀mem⟩ := htie
    refine ⟨i₀, hi₀s, fun j hjs hjne x hx y hy ↦ ?_⟩
    have hle : sSup (K j) ≤ sSup (K i₀) := hi₀eq ▸ hi₁max j hjs
    have hdisj' : Disjoint (K j) (K i₀) := hdisj hjs hi₀s hjne
    by_contra hxy
    push Not at hxy
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hxlt : x < sSup (K i₀) := lt_of_le_of_lt (le_csSup (hbdd j hjs) hx) hlt
      obtain ⟨z, hzi₀, hxz⟩ := exists_lt_of_lt_csSup (hne i₀ hi₀s) hxlt
      exact Set.disjoint_left.mp hdisj' hx ((hK i₀ hi₀s).out hy hzi₀ ⟨hxy, hxz.le⟩)
    · have hxle : x ≤ sSup (K i₀) := heq ▸ le_csSup (hbdd j hjs) hx
      exact Set.disjoint_left.mp hdisj' hx ((hK i₀ hi₀s).out hy hi₀mem ⟨hxy, hxle⟩)
  · refine ⟨i₁, hi₁s, fun j hjs hjne x hx y hy ↦ ?_⟩
    have hle : sSup (K j) ≤ sSup (K i₁) := hi₁max j hjs
    have hdisj' : Disjoint (K j) (K i₁) := hdisj hjs hi₁s hjne
    by_contra hxy
    push Not at hxy
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hxlt : x < sSup (K i₁) := lt_of_le_of_lt (le_csSup (hbdd j hjs) hx) hlt
      obtain ⟨z, hzi₁, hxz⟩ := exists_lt_of_lt_csSup (hne i₁ hi₁s) hxlt
      exact Set.disjoint_left.mp hdisj' hx ((hK i₁ hi₁s).out hy hzi₁ ⟨hxy, hxz.le⟩)
    · have hi₁not : sSup (K i₁) ∉ K i₁ := fun hmem ↦ htie ⟨i₁, hi₁s, rfl, hmem⟩
      have hjnot : sSup (K j) ∉ K j := fun hmem ↦ htie ⟨j, hjs, heq, hmem⟩
      have hylt : y < sSup (K j) := by
        rw [heq]
        exact lt_of_le_of_ne (le_csSup (hbdd i₁ hi₁s) hy) (fun h ↦ hi₁not (h ▸ hy))
      obtain ⟨z, hzj, hyz⟩ := exists_lt_of_lt_csSup (hne j hjs) hylt
      have hzlt : z < sSup (K i₁) := by
        rw [← heq]
        exact lt_of_le_of_ne (le_csSup (hbdd j hjs) hzj) (fun h ↦ hjnot (h ▸ hzj))
      obtain ⟨w, hwi₁, hzw⟩ := exists_lt_of_lt_csSup (hne i₁ hi₁s) hzlt
      exact Set.disjoint_left.mp hdisj' hzj ((hK i₁ hi₁s).out hy hwi₁ ⟨hyz.le, hzw.le⟩)

private lemma ordConnected_insert_union_of_sSup_eq_sInf {A B : Set ℝ}
    (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd1 : BddBelow A) (hAbdd2 : BddAbove A)
    (hBbdd1 : BddBelow B) (hBbdd2 : BddAbove B)
    (hsep : sSup A = sInf B) :
    let J := insert (sInf B) (A ∪ B)
    J.OrdConnected ∧ (BddBelow J ∧ BddAbove J) ∧
      realOuterMeasure J = realOuterMeasure A + realOuterMeasure B := by
  intro J
  set a : ℝ := sInf B
  have ha_le : sInf A ≤ a := by
    rw [← hsep]
    exact csInf_le_csSup hAne hAbdd1 hAbdd2
  have ha_le_B : a ≤ sSup B := csInf_le_csSup hBne hBbdd1 hBbdd2
  have hA_le : ∀ x ∈ A, x ≤ a := fun x hx ↦ hsep ▸ le_csSup hAbdd2 hx
  have hB_ge : ∀ y ∈ B, a ≤ y := fun y hy ↦ csInf_le hBbdd1 hy
  have hJ_ord : J.OrdConnected := ⟨by
    intro u hu v hv w hw
    have hu_le : ∀ z ∈ J, z ≤ a → w ∈ Icc u z → w ∈ J := by
      intro z hz hza hw'
      rcases eq_or_lt_of_le hw'.2 with rfl | hwlt
      · exact hz
      · have hwlt_a : w < a := lt_of_lt_of_le hwlt hza
        rcases hu with rfl | huA | huB
        · exact absurd (lt_of_le_of_lt hw'.1 hwlt_a) (lt_irrefl a)
        · obtain ⟨x', hx'A, hwx'⟩ := exists_lt_of_lt_csSup hAne (hsep.symm ▸ hwlt_a)
          exact Or.inr (Or.inl (hA.out huA hx'A ⟨hw'.1, hwx'.le⟩))
        · exact absurd (lt_of_le_of_lt hw'.1 (lt_of_lt_of_le hwlt_a (hB_ge u huB))) (lt_irrefl u)
    have hv_ge : ∀ z ∈ J, a ≤ z → w ∈ Icc z v → w ∈ J := by
      intro z hz haz hw'
      rcases eq_or_lt_of_le hw'.1 with rfl | hzw
      · exact hz
      · have halt_w : a < w := lt_of_le_of_lt haz hzw
        rcases hv with rfl | hvA | hvB
        · exact absurd (lt_of_lt_of_le halt_w hw'.2) (lt_irrefl a)
        · exact absurd (lt_of_lt_of_le (lt_of_le_of_lt (hA_le v hvA) halt_w) hw'.2) (lt_irrefl v)
        · obtain ⟨y', hy'B, hy'w⟩ := exists_lt_of_csInf_lt hBne halt_w
          exact Or.inr (Or.inr (hB.out hy'B hvB ⟨hy'w.le, hw'.2⟩))
    by_cases hwa : w ≤ a
    · exact hu_le a (mem_insert a _) le_rfl ⟨hw.1, hwa⟩
    · push Not at hwa
      exact hv_ge a (mem_insert a _) le_rfl ⟨hwa.le, hw.2⟩⟩
  have hJ_bdd1 : BddBelow J := ⟨sInf A, by
    rintro x (rfl | hxA | hxB)
    · exact ha_le
    · exact csInf_le hAbdd1 hxA
    · exact le_trans ha_le (hB_ge x hxB)⟩
  have hJ_bdd2 : BddAbove J := ⟨sSup B, by
    rintro x (rfl | hxA | hxB)
    · exact ha_le_B
    · exact le_trans (hA_le x hxA) ha_le_B
    · exact le_csSup hBbdd2 hxB⟩
  have hInfJ : sInf J = sInf A := by
    refine le_antisymm
      (csInf_le_csInf hJ_bdd1 hAne (subset_union_left.trans (subset_insert a _))) ?_
    refine le_csInf ⟨a, mem_insert a _⟩ ?_
    rintro x (rfl | hxA | hxB)
    · exact ha_le
    · exact csInf_le hAbdd1 hxA
    · exact le_trans ha_le (hB_ge x hxB)
  have hSupJ : sSup J = sSup B := by
    refine le_antisymm ?_
      (csSup_le_csSup hJ_bdd2 hBne (subset_union_right.trans (subset_insert a _)))
    refine csSup_le ⟨a, mem_insert a _⟩ ?_
    rintro x (rfl | hxA | hxB)
    · exact ha_le_B
    · exact le_trans (hA_le x hxA) ha_le_B
    · exact le_csSup hBbdd2 hxB
  have hlen : intervalLength J = intervalLength A + intervalLength B := by
    rw [intervalLength_eq_ofReal_sSup_sub_sInf hJ_ord ⟨a, mem_insert a _⟩ hJ_bdd1 hJ_bdd2,
      intervalLength_eq_ofReal_sSup_sub_sInf hA hAne hAbdd1 hAbdd2,
      intervalLength_eq_ofReal_sSup_sub_sInf hB hBne hBbdd1 hBbdd2,
      hInfJ, hSupJ,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (csInf_le_csSup hAne hAbdd1 hAbdd2))
        (sub_nonneg.mpr (csInf_le_csSup hBne hBbdd1 hBbdd2))]
    congr 1
    linarith [hsep]
  refine ⟨hJ_ord, ⟨hJ_bdd1, hJ_bdd2⟩, ?_⟩
  rw [realOuterMeasure_eq_intervalLength_of_bdd hJ_ord hJ_bdd1 hJ_bdd2,
    realOuterMeasure_eq_intervalLength_of_bdd hA hAbdd1 hAbdd2,
    realOuterMeasure_eq_intervalLength_of_bdd hB hBbdd1 hBbdd2, hlen]

private lemma realOuterMeasure_biUnion_finset_eq_of_nonempty {ι : Type*} :
    ∀ (n : ℕ) (s : Finset ι) (_ : s.card = n) {K : ι → Set ℝ}
      (_ : ∀ k ∈ s, (K k).OrdConnected) (_ : ∀ k ∈ s, (K k).Nonempty)
      (_ : ∀ k ∈ s, BddBelow (K k) ∧ BddAbove (K k))
      (_ : (s : Set ι).PairwiseDisjoint K),
      realOuterMeasure (⋃ k ∈ s, K k) = ∑ k ∈ s, realOuterMeasure (K k) := by
  intro n
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard K hK hne hbdd hdisj
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    obtain ⟨i₀, hi₀s, hi₀right⟩ :=
      exists_rightmost_of_pairwiseDisjoint s hs_ne hK hne (fun k hk ↦ (hbdd k hk).2) hdisj
    let s' : Finset ι := s.erase i₀
    have hs'_card : s'.card < n := by
      rw [← hcard]
      exact Finset.card_erase_lt_of_mem hi₀s
    have hins : insert i₀ s' = s := Finset.insert_erase hi₀s
    have hi₀_not_s' : i₀ ∉ s' := Finset.notMem_erase i₀ s
    have hsub_s' : ∀ j ∈ s', j ∈ s := fun j hj ↦ Finset.mem_of_mem_erase hj
    rcases s'.eq_empty_or_nonempty with hs'_empty | hs'_ne
    · have hs_sing : s = {i₀} := by rw [← hins, hs'_empty]; rfl
      subst hs_sing
      simp
    let U' : Set ℝ := ⋃ j ∈ s', K j
    have hU'_ne : U'.Nonempty := by
      obtain ⟨j, hjs'⟩ := hs'_ne
      obtain ⟨x, hx⟩ := hne j (hsub_s' j hjs')
      exact ⟨x, mem_iUnion₂.mpr ⟨j, hjs', hx⟩⟩
    have hU'_bdd1 : BddBelow U' := by
      obtain ⟨a, ha⟩ := (s'.image (fun j ↦ sInf (K j))).bddBelow
      refine ⟨a, fun x hx ↦ ?_⟩
      obtain ⟨j, hjs', hxj⟩ := mem_iUnion₂.mp hx
      exact le_trans (ha (Finset.mem_image_of_mem _ hjs'))
        (csInf_le (hbdd j (hsub_s' j hjs')).1 hxj)
    have hU'_bdd2 : BddAbove U' := by
      obtain ⟨b, hb⟩ := (s'.image (fun j ↦ sSup (K j))).bddAbove
      refine ⟨b, fun x hx ↦ ?_⟩
      obtain ⟨j, hjs', hxj⟩ := mem_iUnion₂.mp hx
      exact le_trans (le_csSup (hbdd j (hsub_s' j hjs')).2 hxj)
        (hb (Finset.mem_image_of_mem _ hjs'))
    have hle_sep : sSup U' ≤ sInf (K i₀) := by
      refine csSup_le hU'_ne fun x hx ↦ ?_
      obtain ⟨j, hjs', hxj⟩ := mem_iUnion₂.mp hx
      refine le_csInf (hne i₀ hi₀s) fun y hy ↦ ?_
      exact (hi₀right j (hsub_s' j hjs') (Finset.ne_of_mem_erase hjs') x hxj y hy).le
    have hunion_split : (⋃ k ∈ s, K k) = U' ∪ K i₀ := by
      rw [← hins]
      ext x
      simp only [U', mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
      exact ⟨fun ⟨k, hk, hxk⟩ ↦ hk.elim (fun h ↦ Or.inr (h ▸ hxk)) (fun h ↦ Or.inl ⟨k, h, hxk⟩),
        fun h ↦ h.elim (fun ⟨k, hk, hxk⟩ ↦ ⟨k, Or.inr hk, hxk⟩) (fun hx ↦ ⟨i₀, Or.inl rfl, hx⟩)⟩
    have hsum_split : ∑ k ∈ s, realOuterMeasure (K k) =
        (∑ j ∈ s', realOuterMeasure (K j)) + realOuterMeasure (K i₀) := by
      rw [← hins, Finset.sum_insert hi₀_not_s', add_comm]
    have hih_s' : realOuterMeasure U' = ∑ j ∈ s', realOuterMeasure (K j) :=
      ih s'.card hs'_card s' rfl (fun j hj ↦ hK j (hsub_s' j hj))
        (fun j hj ↦ hne j (hsub_s' j hj)) (fun j hj ↦ hbdd j (hsub_s' j hj))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset i₀ s)))
    rcases lt_or_eq_of_le hle_sep with hgap | heq_sep
    · rw [hunion_split, realOuterMeasure_union_of_sSup_lt_sInf hU'_bdd2 (hbdd i₀ hi₀s).1 hgap,
        hih_s', hsum_split]
    · obtain ⟨j₁, hj₁s', hj₁right⟩ := exists_rightmost_of_pairwiseDisjoint s' hs'_ne
        (fun j hj ↦ hK j (hsub_s' j hj)) (fun j hj ↦ hne j (hsub_s' j hj))
        (fun j hj ↦ (hbdd j (hsub_s' j hj)).2)
        (hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset i₀ s)))
      have hj₁s : j₁ ∈ s := hsub_s' j₁ hj₁s'
      have hsSup_j₁ : sSup (K j₁) = sSup U' := by
        refine le_antisymm
          (csSup_le_csSup hU'_bdd2 (hne j₁ hj₁s) (subset_iUnion₂_of_subset j₁ hj₁s' Subset.rfl)) ?_
        refine csSup_le hU'_ne fun x hx ↦ ?_
        obtain ⟨j, hjs', hxj⟩ := mem_iUnion₂.mp hx
        by_cases hj : j = j₁
        · subst hj; exact le_csSup (hbdd j hj₁s).2 hxj
        · obtain ⟨y, hy⟩ := hne j₁ hj₁s
          exact le_trans (hj₁right j hjs' hj x hxj y hy).le (le_csSup (hbdd j₁ hj₁s).2 hy)
      have hsep_j₁ : sSup (K j₁) = sInf (K i₀) := hsSup_j₁.trans heq_sep
      set a : ℝ := sInf (K i₀)
      let J : Set ℝ := insert a (K j₁ ∪ K i₀)
      obtain ⟨hJ_ord, hJ_bdd, hJ_om⟩ := ordConnected_insert_union_of_sSup_eq_sInf
        (hK j₁ hj₁s) (hK i₀ hi₀s) (hne j₁ hj₁s) (hne i₀ hi₀s)
        (hbdd j₁ hj₁s).1 (hbdd j₁ hj₁s).2 (hbdd i₀ hi₀s).1 (hbdd i₀ hi₀s).2 hsep_j₁
      let s'' : Finset ι := s'.erase j₁
      have hins' : insert j₁ s'' = s' := Finset.insert_erase hj₁s'
      have hj₁_not_s'' : j₁ ∉ s'' := Finset.notMem_erase j₁ s'
      have hsub_s'' : ∀ j ∈ s'', j ∈ s' := fun j hj ↦ Finset.mem_of_mem_erase hj
      let K' : ι → Set ℝ := fun j ↦ if j = j₁ then J else K j
      have hK'_ord : ∀ j ∈ s', (K' j).OrdConnected := fun j hj ↦ by
        dsimp only [K']; split_ifs with h
        · exact hJ_ord
        · exact hK j (hsub_s' j hj)
      have hK'_ne : ∀ j ∈ s', (K' j).Nonempty := fun j hj ↦ by
        dsimp only [K']; split_ifs with h
        · exact ⟨a, mem_insert a _⟩
        · exact hne j (hsub_s' j hj)
      have hK'_bdd : ∀ j ∈ s', BddBelow (K' j) ∧ BddAbove (K' j) := fun j hj ↦ by
        dsimp only [K']; split_ifs with h
        · exact hJ_bdd
        · exact hbdd j (hsub_s' j hj)
      have hK'_disj : (s' : Set ι).PairwiseDisjoint K' := by
        intro u hu v hv huv
        dsimp only [Function.onFun, K']
        by_cases hu1 : u = j₁ <;> by_cases hv1 : v = j₁
        · exact absurd (hu1.trans hv1.symm) huv
        · subst hu1
          rw [ite_eq_left rfl, ite_eq_right hv1, Set.disjoint_left]
          rintro x (rfl | hxj₁ | hxi₀) hxv
          · obtain ⟨y, hy⟩ := hne u hj₁s
            have hlt : a < y := hj₁right v hv (Ne.symm huv) a hxv y hy
            exact not_lt_of_ge (le_csSup (hbdd u hj₁s).2 hy) (hsep_j₁ ▸ hlt)
          · exact (hdisj hj₁s (hsub_s' v hv) huv).le_bot ⟨hxj₁, hxv⟩
          · exact (hdisj hi₀s (hsub_s' v hv)
              (Finset.ne_of_mem_erase hv).symm).le_bot ⟨hxi₀, hxv⟩
        · subst hv1
          rw [ite_eq_right hu1, ite_eq_left rfl, Set.disjoint_left]
          rintro x hxu (rfl | hxj₁ | hxi₀)
          · obtain ⟨y, hy⟩ := hne v hj₁s
            have hlt : a < y := hj₁right u hu huv a hxu y hy
            exact not_lt_of_ge (le_csSup (hbdd v hj₁s).2 hy) (hsep_j₁ ▸ hlt)
          · exact (hdisj (hsub_s' u hu) hj₁s huv).le_bot ⟨hxu, hxj₁⟩
          · exact (hdisj (hsub_s' u hu) hi₀s
              (Finset.ne_of_mem_erase hu)).le_bot ⟨hxu, hxi₀⟩
        · rw [ite_eq_right hu1, ite_eq_right hv1]
          exact hdisj (hsub_s' u hu) (hsub_s' v hv) huv
      have hunion_eq : (⋃ j ∈ s', K' j) = insert a (⋃ k ∈ s, K k) := by
        rw [hunion_split]
        dsimp only [U']
        rw [← hins']
        ext x
        simp only [K', J, mem_iUnion, Finset.mem_insert, mem_union, mem_insert_iff, exists_prop]
        constructor
        · rintro ⟨j, rfl | hjs'', hxj⟩
          · rw [ite_eq_left rfl] at hxj
            rcases hxj with rfl | h1 | h2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨j, Or.inl rfl, h1⟩)
            · exact Or.inr (Or.inr h2)
          · have hjne : j ≠ j₁ := Finset.ne_of_mem_erase hjs''
            rw [ite_eq_right hjne] at hxj
            exact Or.inr (Or.inl ⟨j, Or.inr hjs'', hxj⟩)
        · rintro (rfl | ⟨j, rfl | hjs'', hxj⟩ | h2)
          · exact ⟨j₁, Or.inl rfl, by simp⟩
          · exact ⟨j, Or.inl rfl, by simp [hxj]⟩
          · have hjne : j ≠ j₁ := Finset.ne_of_mem_erase hjs''
            exact ⟨j, Or.inr hjs'', by rwa [ite_eq_right hjne]⟩
          · exact ⟨j₁, Or.inl rfl, by simp [h2]⟩
      have hih_K' : realOuterMeasure (⋃ j ∈ s', K' j) = ∑ j ∈ s', realOuterMeasure (K' j) :=
        ih s'.card hs'_card s' rfl hK'_ord hK'_ne hK'_bdd hK'_disj
      calc
        realOuterMeasure (⋃ k ∈ s, K k)
            = realOuterMeasure (insert a (⋃ k ∈ s, K k)) :=
              (realOuterMeasure_insert a _).symm
        _ = realOuterMeasure (⋃ j ∈ s', K' j) := by rw [← hunion_eq]
        _ = ∑ j ∈ s', realOuterMeasure (K' j) := hih_K'
        _ = realOuterMeasure J + ∑ j ∈ s'', realOuterMeasure (K j) := by
              rw [← hins', Finset.sum_insert hj₁_not_s'']
              congr 1
              · simp [K']
              · refine Finset.sum_congr rfl fun j hjs'' ↦ ?_
                simp [K', Finset.ne_of_mem_erase hjs'']
        _ = realOuterMeasure (K j₁) + realOuterMeasure (K i₀) +
              ∑ j ∈ s'', realOuterMeasure (K j) := by rw [hJ_om]
        _ = (∑ j ∈ s', realOuterMeasure (K j)) + realOuterMeasure (K i₀) := by
              rw [← hins', Finset.sum_insert hj₁_not_s'']
              ring
        _ = ∑ k ∈ s, realOuterMeasure (K k) := hsum_split.symm

/-- **Theorem 3.7 (`thm:om-finite-add-bnd-int`, Finite Additivity wrt Bounded Intervals)**:
If `K k` (`k ∈ s`) are pairwise disjoint bounded intervals in `ℝ`, then
`realOuterMeasure (⋃ k ∈ s, K k) = ∑ k ∈ s, realOuterMeasure (K k)`. -/
theorem realOuterMeasure_biUnion_finset_eq_of_bdd {ι : Type*} (s : Finset ι) {K : ι → Set ℝ}
    (hK : ∀ k ∈ s, (K k).OrdConnected)
    (hbdd : ∀ k ∈ s, BddBelow (K k) ∧ BddAbove (K k))
    (hdisj : (s : Set ι).PairwiseDisjoint K) :
    realOuterMeasure (⋃ k ∈ s, K k) = ∑ k ∈ s, realOuterMeasure (K k) := by
  classical
  let s' : Finset ι := s.filter (fun k ↦ (K k).Nonempty)
  have hsub : ∀ k ∈ s', k ∈ s := fun k hk ↦ (Finset.mem_filter.mp hk).1
  have hne : ∀ k ∈ s', (K k).Nonempty := fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hunion : (⋃ k ∈ s, K k) = ⋃ k ∈ s', K k := by
    ext x
    simp only [s', mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun ⟨k, hks, hxk⟩ ↦ ⟨k, ⟨hks, ⟨x, hxk⟩⟩, hxk⟩,
      fun ⟨k, ⟨hks, _⟩, hxk⟩ ↦ ⟨k, hks, hxk⟩⟩
  have hsum : ∑ k ∈ s, realOuterMeasure (K k) = ∑ k ∈ s', realOuterMeasure (K k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ s) fun k hks hk_not ↦ ?_
    have hemp : K k = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦
      hk_not (Finset.mem_filter.mpr ⟨hks, h⟩)
    simp [hemp]
  rw [hunion, hsum]
  exact realOuterMeasure_biUnion_finset_eq_of_nonempty s'.card s' rfl
    (fun k hk ↦ hK k (hsub k hk)) hne (fun k hk ↦ hbdd k (hsub k hk))
    (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ s)))

/-! ### Countable Additivity on Bounded Intervals & Length of Unbounded Intervals
(Theorems 3.8–3.11) -/

/-- **Theorem 3.8 (`thm:om-count-add-bnd-int`, Countable Additivity wrt Bounded Intervals)**:
If `(I n)` is a sequence of pairwise disjoint bounded intervals in `ℝ`, then
`realOuterMeasure (⋃ n, I n) = ∑' n, realOuterMeasure (I n)`. -/
theorem realOuterMeasure_iUnion_eq_of_bdd {I : ℕ → Set ℝ}
    (hI : ∀ n, (I n).OrdConnected)
    (hbdd : ∀ n, BddBelow (I n) ∧ BddAbove (I n))
    (hdisj : Pairwise (Disjoint on I)) :
    realOuterMeasure (⋃ n, I n) = ∑' n, realOuterMeasure (I n) := by
  refine le_antisymm (realOuterMeasure_iUnion_le I) ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  calc
    ∑ n ∈ Finset.range N, realOuterMeasure (I n)
        = realOuterMeasure (⋃ n ∈ Finset.range N, I n) :=
          (realOuterMeasure_biUnion_finset_eq_of_bdd (Finset.range N)
            (fun n _ ↦ hI n) (fun n _ ↦ hbdd n) (fun i _ j _ hij ↦ hdisj hij)).symm
    _ ≤ realOuterMeasure (⋃ n, I n) :=
          realOuterMeasure_mono (iUnion₂_subset fun n _ ↦ subset_iUnion I n)

private lemma realOuterMeasure_Ioi (a : ℝ) : realOuterMeasure (Ioi a) = ⊤ := by
  let K : ℕ → Set ℝ := fun n ↦ Ioc (a + (n : ℝ)) (a + (n : ℝ) + 1)
  have hK_ord : ∀ n, (K n).OrdConnected := fun _ ↦ ordConnected_Ioc
  have hK_bdd : ∀ n, BddBelow (K n) ∧ BddAbove (K n) := fun _ ↦ ⟨bddBelow_Ioc, bddAbove_Ioc⟩
  have hK_disj : Pairwise (Disjoint on K) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxm.2, hxn.1]
  have hK_union : (⋃ n, K n) = Ioi a := by
    ext x
    simp only [K, mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨n, h1, _⟩ ↦ lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg n)) h1,
      fun hx ↦ ?_⟩
    have hpos : 0 < x - a := sub_pos.mpr hx
    have hceil : 1 ≤ ⌈x - a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    refine ⟨⌈x - a⌉₊ - 1, ?_, ?_⟩
    · have hlt : (⌈x - a⌉₊ - 1 : ℕ) < ⌈x - a⌉₊ := Nat.sub_lt hceil zero_lt_one
      have hnot : ¬ x - a ≤ ((⌈x - a⌉₊ - 1 : ℕ) : ℝ) := fun h ↦
        not_le_of_gt hlt (Nat.ceil_le.mpr h)
      linarith
    · have hle : x - a ≤ (⌈x - a⌉₊ : ℝ) := Nat.le_ceil (x - a)
      have hcast : ((⌈x - a⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈x - a⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hceil
      linarith
  have hK_om : ∀ n, realOuterMeasure (K n) = 1 := fun n ↦ by
    simp only [K, realOuterMeasure_Ioc]
    have hsub : a + (n : ℝ) + 1 - (a + (n : ℝ)) = 1 := by ring
    rw [hsub, ENNReal.ofReal_one]
  rw [← hK_union, realOuterMeasure_iUnion_eq_of_bdd hK_ord hK_bdd hK_disj]
  simp_rw [hK_om]
  rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt c.toReal
  have hlt : c < (N : ℝ≥0∞) := by
    calc
      c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
      _ < ENNReal.ofReal (N : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hN
      _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  exact lt_of_lt_of_le hlt (le_iSup_of_le N (by simp))

private lemma realOuterMeasure_Iio (b : ℝ) : realOuterMeasure (Iio b) = ⊤ := by
  let K : ℕ → Set ℝ := fun n ↦ Ico (b - ((n : ℝ) + 1)) (b - (n : ℝ))
  have hK_ord : ∀ n, (K n).OrdConnected := fun _ ↦ ordConnected_Ico
  have hK_bdd : ∀ n, BddBelow (K n) ∧ BddAbove (K n) := fun _ ↦ ⟨bddBelow_Ico, bddAbove_Ico⟩
  have hK_disj : Pairwise (Disjoint on K) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxm.1, hxn.2]
  have hK_union : (⋃ n, K n) = Iio b := by
    ext x
    simp only [K, mem_iUnion, mem_Ico, mem_Iio]
    refine ⟨fun ⟨n, _, h2⟩ ↦ lt_of_lt_of_le h2 (sub_le_self b (Nat.cast_nonneg n)),
      fun hx ↦ ?_⟩
    have hpos : 0 < b - x := sub_pos.mpr hx
    have hceil : 1 ≤ ⌈b - x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    refine ⟨⌈b - x⌉₊ - 1, ?_, ?_⟩
    · have hle : b - x ≤ (⌈b - x⌉₊ : ℝ) := Nat.le_ceil (b - x)
      have hcast : ((⌈b - x⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈b - x⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hceil
      linarith
    · have hlt : (⌈b - x⌉₊ - 1 : ℕ) < ⌈b - x⌉₊ := Nat.sub_lt hceil zero_lt_one
      have hnot : ¬ b - x ≤ ((⌈b - x⌉₊ - 1 : ℕ) : ℝ) := fun h ↦
        not_le_of_gt hlt (Nat.ceil_le.mpr h)
      linarith
  have hK_om : ∀ n, realOuterMeasure (K n) = 1 := fun n ↦ by
    simp only [K, realOuterMeasure_Ico]
    have hsub : b - (n : ℝ) - (b - ((n : ℝ) + 1)) = 1 := by ring
    rw [hsub, ENNReal.ofReal_one]
  rw [← hK_union, realOuterMeasure_iUnion_eq_of_bdd hK_ord hK_bdd hK_disj]
  simp_rw [hK_om]
  rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt c.toReal
  have hlt : c < (N : ℝ≥0∞) := by
    calc
      c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
      _ < ENNReal.ofReal (N : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hN
      _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  exact lt_of_lt_of_le hlt (le_iSup_of_le N (by simp))

/-- **Theorem 3.9(a) (`thm:om-len-unbnd-interval`)**: Every unbounded interval `I ⊆ ℝ` has
outer measure `⊤`. -/
theorem realOuterMeasure_eq_top_of_not_bdd {I : Set ℝ} (hI : I.OrdConnected)
    (hunbdd : ¬ (BddBelow I ∧ BddAbove I)) :
    realOuterMeasure I = ⊤ := by
  rcases ordConnected_eq_interval_cases hI with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · exact absurd ⟨bddBelow_empty, bddAbove_empty⟩ hunbdd
  · exact top_unique ((realOuterMeasure_Ioi 0) ▸ realOuterMeasure_mono (subset_univ _))
  · exact top_unique ((realOuterMeasure_Iio b) ▸ realOuterMeasure_mono Iio_subset_Iic_self)
  · exact realOuterMeasure_Iio b
  · exact top_unique ((realOuterMeasure_Ioi a) ▸ realOuterMeasure_mono Ioi_subset_Ici_self)
  · exact realOuterMeasure_Ioi a
  · exact absurd ⟨bddBelow_Icc, bddAbove_Icc⟩ hunbdd
  · exact absurd ⟨bddBelow_Ico, bddAbove_Ico⟩ hunbdd
  · exact absurd ⟨bddBelow_Ioc, bddAbove_Ioc⟩ hunbdd
  · exact absurd ⟨bddBelow_Ioo, bddAbove_Ioo⟩ hunbdd

/-- **Theorem 3.9(b) (`thm:om-len-unbnd-interval`)**: For every interval `I ⊆ ℝ` (bounded or
unbounded), `realOuterMeasure I = intervalLength I`. -/
theorem realOuterMeasure_eq_intervalLength {I : Set ℝ} (hI : I.OrdConnected) :
    realOuterMeasure I = intervalLength I := by
  by_cases hbdd : BddBelow I ∧ BddAbove I
  · exact realOuterMeasure_eq_intervalLength_of_bdd hI hbdd.1 hbdd.2
  · rw [realOuterMeasure_eq_top_of_not_bdd hI hbdd,
      (intervalLength_eq_top_iff_not_bdd hI).mpr hbdd]

/-- **Theorem 3.10 (`thm:om-count-add-all-int`, Countable Additivity wrt All Intervals)**:
If `(I n)` is any sequence of pairwise disjoint intervals in `ℝ`, then
`realOuterMeasure (⋃ n, I n) = ∑' n, realOuterMeasure (I n)`. -/
theorem realOuterMeasure_iUnion_eq_of_ordConnected {I : ℕ → Set ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hdisj : Pairwise (Disjoint on I)) :
    realOuterMeasure (⋃ n, I n) = ∑' n, realOuterMeasure (I n) := by
  by_cases hall : ∀ n, BddBelow (I n) ∧ BddAbove (I n)
  · exact realOuterMeasure_iUnion_eq_of_bdd hI hall hdisj
  · obtain ⟨n₀, hn₀⟩ := not_forall.mp hall
    have htop : realOuterMeasure (I n₀) = ⊤ := realOuterMeasure_eq_top_of_not_bdd (hI n₀) hn₀
    have hlhs : realOuterMeasure (⋃ n, I n) = ⊤ :=
      top_unique (htop ▸ realOuterMeasure_mono (subset_iUnion I n₀))
    have hrhs : ∑' n, realOuterMeasure (I n) = ⊤ :=
      top_unique (htop ▸ le_tsum (fun n ↦ realOuterMeasure (I n)) n₀)
    rw [hlhs, hrhs]

/-- **Theorem 3.11 (`thm:om-count-add-sys-int`, Countable Additivity on System of Intervals)**:
If `(A n)` is a sequence of pairwise disjoint sets in `systemOfIntervals`, then
`realOuterMeasure (⋃ n, A n) = ∑' n, realOuterMeasure (A n)`. -/
theorem realOuterMeasure_iUnion_eq_of_mem_systemOfIntervals {A : ℕ → Set ℝ}
    (hA : ∀ n, A n ∈ systemOfIntervals) (hdisj : Pairwise (Disjoint on A)) :
    realOuterMeasure (⋃ n, A n) = ∑' n, realOuterMeasure (A n) := by
  choose K hK_ord hK_disj hK_eq using fun n ↦ mem_systemOfIntervals_iff_disjoint.mp (hA n)
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let J : ℕ → Set ℝ := fun m ↦ K (e.symm m).1 (e.symm m).2
  have hJ_ord : ∀ m, (J m).OrdConnected := fun m ↦ hK_ord (e.symm m).1 (e.symm m).2
  have hJ_disj : Pairwise (Disjoint on J) := by
    intro m₁ m₂ hm
    have hne : e.symm m₁ ≠ e.symm m₂ := e.symm.injective.ne hm
    dsimp only [Function.onFun, J]
    by_cases h1 : (e.symm m₁).1 = (e.symm m₂).1
    · have h2 : (e.symm m₁).2 ≠ (e.symm m₂).2 := fun h ↦ hne (Prod.ext h1 h)
      rw [h1]
      exact hK_disj (e.symm m₂).1 h2
    · refine (hdisj h1).mono ?_ ?_
      · rw [hK_eq]; exact subset_iUnion _ _
      · rw [hK_eq]; exact subset_iUnion _ _
  have hJ_union : (⋃ m, J m) = (⋃ n, A n) := by
    ext x
    simp only [J, mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨(e.symm m).1, ?_⟩
      rw [hK_eq]
      exact mem_iUnion.mpr ⟨(e.symm m).2, hm⟩
    · rintro ⟨n, hn⟩
      rw [hK_eq n, mem_iUnion] at hn
      obtain ⟨k, hk⟩ := hn
      refine ⟨e (n, k), ?_⟩
      rw [e.symm_apply_apply]
      exact hk
  have hAn_sum : ∀ n, realOuterMeasure (A n) = ∑' k, realOuterMeasure (K n k) := fun n ↦ by
    rw [hK_eq n]
    exact realOuterMeasure_iUnion_eq_of_ordConnected (hK_ord n) (hK_disj n)
  calc
    realOuterMeasure (⋃ n, A n)
        = realOuterMeasure (⋃ m, J m) := by rw [hJ_union]
    _ = ∑' m, realOuterMeasure (J m) :=
          realOuterMeasure_iUnion_eq_of_ordConnected hJ_ord hJ_disj
    _ = ∑' p : ℕ × ℕ, realOuterMeasure (K p.1 p.2) :=
          e.symm.tsum_eq fun p : ℕ × ℕ ↦ realOuterMeasure (K p.1 p.2)
    _ = ∑' n, ∑' k, realOuterMeasure (K n k) := tsum_prod'
    _ = ∑' n, realOuterMeasure (A n) := tsum_congr fun n ↦ (hAn_sum n).symm

/-! ### Agreement with Lebesgue Measure on $\mathbb{R}$ -/

private lemma isOpen_mem_systemOfIntervals {U : Set ℝ} (hU : IsOpen U) :
    U ∈ systemOfIntervals := by
  rw [mem_systemOfIntervals_iff]
  let P : Type := {p : ℚ × ℚ // Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ p : P, Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨p, hxp⟩ ↦ p.2 hxp⟩
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hr0)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hr0)
    have hsub : Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ U := by
      intro y hy
      refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact ⟨⟨(q₁, q₂), hsub⟩, ⟨hq₁b, hq₂a⟩⟩
  rcases isEmpty_or_nonempty P with hemp | hne
  · have hU0 : U = ∅ := by
      rw [hU_eq]
      exact iUnion_of_empty _
    exact ⟨fun _ ↦ ∅, fun _ ↦ ordConnected_empty, by simp [hU0]⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat P
    refine ⟨fun n ↦ Ioo ((f n).1.1 : ℝ) ((f n).1.2 : ℝ), fun _ ↦ ordConnected_Ioo, ?_⟩
    conv_lhs => rw [hU_eq]
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨p, hxp⟩ ↦ ?_, fun ⟨n, hxn⟩ ↦ ⟨f n, hxn⟩⟩
    obtain ⟨n, rfl⟩ := hf p
    exact ⟨n, hxp⟩

private lemma realOuterMeasure_eq_volume_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    realOuterMeasure U = volume U := by
  obtain ⟨K, hK_ord, hK_disj, hK_eq⟩ :=
    mem_systemOfIntervals_iff_disjoint.mp (isOpen_mem_systemOfIntervals hU)
  calc
    realOuterMeasure U = realOuterMeasure (⋃ n, K n) := by rw [hK_eq]
    _ = ∑' n, realOuterMeasure (K n) :=
          realOuterMeasure_iUnion_eq_of_ordConnected hK_ord hK_disj
    _ = ∑' n, intervalLength (K n) :=
          tsum_congr fun n ↦ realOuterMeasure_eq_intervalLength (hK_ord n)
    _ = ∑' n, volume (K n) :=
          tsum_congr fun n ↦ intervalLength_eq_volume (hK_ord n)
    _ = volume (⋃ n, K n) :=
          (measure_iUnion hK_disj fun n ↦ ordConnected_measurableSet (hK_ord n)).symm
    _ = volume U := by rw [← hK_eq]

/-- For every subset `A ⊆ ℝ`, `realOuterMeasure A` coincides with Lebesgue outer measure
`MeasureTheory.volume A`. -/
theorem realOuterMeasure_apply_eq_volume (A : Set ℝ) :
    realOuterMeasure A = volume A := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨U, hAU, hUopen, hUle⟩ :=
      A.exists_isOpen_le_add volume (ENNReal.coe_ne_zero.mpr hε.ne')
    calc
      realOuterMeasure A ≤ realOuterMeasure U := realOuterMeasure_mono hAU
      _ = volume U := realOuterMeasure_eq_volume_of_isOpen hUopen
      _ ≤ volume A + (ε : ℝ≥0∞) := hUle
  · rw [realOuterMeasure_apply]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
    calc
      volume A ≤ volume (⋃ k, I k) := measure_mono hcov
      _ ≤ ∑' k, volume (I k) := measure_iUnion_le I
      _ = ∑' k, intervalLength (I k) :=
            tsum_congr fun k ↦ (intervalLength_eq_volume (hI k).2).symm

/-! ### Section 2.9: Applications of Outer Measure (Examples 1 & 2) -/

/-- **Section 2.9, Example 1 (`sec:need-for-outer-measure`)**: If `(I n)` is a sequence of
pairwise disjoint intervals whose union is an interval `J`, then
`∑' n, intervalLength (I n) = intervalLength J`. -/
theorem intervalLength_tsum_eq_of_iUnion_eq {I : ℕ → Set ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hI : ∀ n, (I n).OrdConnected)
    (hdisj : Pairwise (Disjoint on I)) (hunion : (⋃ n, I n) = J) :
    ∑' n, intervalLength (I n) = intervalLength J := by
  calc
    ∑' n, intervalLength (I n)
        = ∑' n, realOuterMeasure (I n) :=
          tsum_congr fun n ↦ (realOuterMeasure_eq_intervalLength (hI n)).symm
    _ = realOuterMeasure (⋃ n, I n) :=
          (realOuterMeasure_iUnion_eq_of_ordConnected hI hdisj).symm
    _ = realOuterMeasure J := by rw [hunion]
    _ = intervalLength J := realOuterMeasure_eq_intervalLength hJ

/-- **Section 2.9, Example 2 (`sec:need-for-outer-measure`)**: If `(I n)` is a sequence of
(not necessarily disjoint) intervals contained in `[0, 1]` with `∑' n, intervalLength (I n) < 1`,
then `(⋃ n, I n) ⊂ Icc 0 1`. -/
theorem iUnion_ssubset_Icc_zero_one_of_tsum_lt_one {I : ℕ → Set ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hsub : ∀ n, I n ⊆ Icc (0 : ℝ) 1)
    (hlt : ∑' n, intervalLength (I n) < 1) :
    (⋃ n, I n) ⊂ Icc (0 : ℝ) 1 := by
  refine ssubset_of_subset_of_ne (iUnion_subset hsub) fun heq ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ ∑' n, intervalLength (I n) := by
    calc
      (1 : ℝ≥0∞) = intervalLength (Icc (0 : ℝ) 1) := by simp
      _ = realOuterMeasure (Icc (0 : ℝ) 1) :=
            (realOuterMeasure_eq_intervalLength ordConnected_Icc).symm
      _ = realOuterMeasure (⋃ n, I n) := by rw [heq]
      _ ≤ ∑' n, realOuterMeasure (I n) := realOuterMeasure_iUnion_le I
      _ = ∑' n, intervalLength (I n) :=
            tsum_congr fun n ↦ realOuterMeasure_eq_intervalLength (hI n)
  exact not_lt_of_ge h1 hlt

end Papers.arxiv_2312_12440
