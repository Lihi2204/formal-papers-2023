module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import Papers.arxiv_2301_01696.MatchingSplitPoly
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Parameterized
import Papers.arxiv_2301_01696.MatchingSplitAlg
import Papers.arxiv_2301_01696.MatchingSplitCore
import Papers.arxiv_2301_01696.MatchingSplitDet
import Papers.arxiv_2301_01696.MatchingSplitSemantics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time and FPT Algorithms for `⊕Sub(ℋ)` on Matching-Splittable Classes

This file completes the semantic correctness of `decideMatchingSplitSub B` against `subgraphCount`,
proving `isMatchingSplittable_mem_P` (`⊕Sub(ℋ) ∈ P`) and `isMatchingSplittable_mem_FPT`
(`⊕Sub(ℋ) ∈ FPT`) for every matching-splittable graph class `ℋ`.

## Main results

* `Papers.arxiv_2301_01696.decideMatchingSplitSub_eq_true_iff`: for any pattern `H` with
  matching-split number `≤ B` and any host `G`, `decideMatchingSplitSub B ⟨H, G⟩ = true` iff
  `Odd (subgraphCount H.induced G.induced)`.
* `Papers.arxiv_2301_01696.isMatchingSplittable_mem_P`: every matching-splittable class `ℋ`
  satisfies `ParitySub ℋ ∈ P (encSubInstanceOn ℋ)`.
* `Papers.arxiv_2301_01696.isMatchingSplittable_mem_FPT`: every matching-splittable class `ℋ`
  satisfies `ParitySub ℋ ∈ FPT (encSubInstanceOn ℋ) (paramSub ℋ)`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM Polynomial

/-! ### 1. Extension Parity via Kronecker Matrix and Berkowitz Determinant -/

section ExtParitySemantics

private theorem list_sum_eq_fin_sum (l : List ℕ) : l.sum = ∑ i : Fin l.length, l[i.1] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih]
    simp [Fin.sum_univ_succ]

private theorem polySum_rep {L n : ℕ} (ps : List (List Bool)) (Ps : Fin n → Polynomial (ZMod 2))
    (hlen : ps.length = n) (hrep : ∀ i : Fin n, PolyRep L (ps.getD i.1 []) (Ps i)) :
    PolyRep L (polySum L ps) (∑ i : Fin n, Ps i) := by
  intro d hd
  simp only [polySum_def]
  rw [getD_eq_getElem _ (by simp [hd]), List.getElem_map, List.getElem_range]
  have hsum_coeff : (∑ i : Fin n, Ps i).coeff d = ∑ i : Fin n, (Ps i).coeff d := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp [Polynomial.lcoeff_apply]
  rw [hsum_coeff]
  have hxor := boolListXor_map_eq_sum_zmod ps (fun p => p.getD d false)
  have hmap_sum :
      (ps.map fun p => if p.getD d false = true then (1 : ZMod 2) else 0).sum =
      ∑ i : Fin n, (Ps i).coeff d := by
    have hfin : ∀ (l : List (ZMod 2)), l.sum = ∑ i : Fin l.length, l[i.1] := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => rw [List.sum_cons, ih]; simp [Fin.sum_univ_succ]
    rw [hfin]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa [hlen] using i.2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by simp [hlen]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ => by
        have hi : i.1 < n := by simpa [hlen] using i.2
        simp only [List.getElem_map]
        rw [← getD_eq_getElem ps (by omega : i.1 < ps.length), hrep ⟨i.1, hi⟩ d hd]
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz ((Ps ⟨i.1, hi⟩).coeff d) with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
  rw [hmap_sum] at hxor
  cases hb : boolListXor (ps.map fun p => p.getD d false)
  · rw [hb] at hxor; simp only [Bool.false_eq_true, ↓reduceIte] at hxor
    rw [← hxor]; decide
  · rw [hb] at hxor; simp only [↓reduceIte] at hxor
    rw [← hxor]; decide

private theorem activeVTypes_spec (B : ℕ) (H : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B) :
    let uList := canonicalSplitList B H
    let eU := canonicalSplitEquiv B H
    let vTypes := activeVTypes B H uList
    vTypes.Nodup ∧
    vTypes.length ≤ 2 ^ splitBound B ∧
    (∀ m ∈ vTypes, m.length = uList.length) ∧
    (∀ A : Finset (canonicalSplit B H.induced),
      0 < isolatedTypeCount H.induced (canonicalSplit B H.induced) A →
      ∃ i : Fin vTypes.length, maskFinset eU (vTypes.getD i.1 []) = A) := by
  let uList := canonicalSplitList B H
  let eU := canonicalSplitEquiv B H
  let vTypes := activeVTypes B H uList
  have hnod : vTypes.Nodup := (nodup_allMasks hk).filter _
  have hlen : vTypes.length ≤ 2 ^ splitBound B := by
    calc vTypes.length ≤ (allMasks B uList.length).length := List.length_filter_le _ _
      _ = 2 ^ uList.length := length_allMasks hk
      _ ≤ 2 ^ splitBound B := Nat.pow_le_pow_right (by omega) hk
  refine ⟨hnod, hlen, ?_, ?_⟩
  · intro m hm
    exact (mem_allMasks hk).mp (List.mem_filter.mp hm).1
  · intro A hpos
    obtain ⟨m, hm, rfl⟩ := exists_maskFinset eU A
    have hmem : m ∈ vTypes := by
      refine List.mem_filter.mpr ⟨(mem_allMasks hk).mpr hm, ?_⟩
      simp only [decide_eq_true_eq]
      rw [isoCountList_eq B H hm]
      exact hpos
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, by rw [getD_eq_getElem vTypes hi, heq]⟩

private theorem activeETypes_spec (B : ℕ) (H : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B) :
    let uList := canonicalSplitList B H
    let eU := canonicalSplitEquiv B H
    let eTypes := activeETypes B H uList
    eTypes.Nodup ∧
    eTypes.length ≤ (2 ^ splitBound B) ^ 2 ∧
    (∀ e ∈ eTypes, e.1.length = uList.length ∧ e.2.length = uList.length ∧
      listBoolLexLe e.1 e.2 = true) ∧
    (∀ p : Sym2 (Finset (canonicalSplit B H.induced)),
      0 < matchingTypeCount H.induced (canonicalSplit B H.induced) p →
      ∃ i : Fin eTypes.length,
        s(maskFinset eU (eTypes.getD i.1 ([], [])).1,
          maskFinset eU (eTypes.getD i.1 ([], [])).2) = p) := by
  let uList := canonicalSplitList B H
  let eU := canonicalSplitEquiv B H
  let masks := allMasks B uList.length
  let eTypes := activeETypes B H uList
  have hnod_m : masks.Nodup := nodup_allMasks hk
  have hnod : eTypes.Nodup := by
    change (masks.flatMap fun m₁ =>
      (masks.filter fun m₂ =>
        listBoolLexLe m₁ m₂ && decide (0 < matchCountList H uList m₁ m₂)).map
        fun m₂ => (m₁, m₂)).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun m₁ _ => (hnod_m.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine hnod_m.imp_of_mem fun {a b} _ _ hne e he1 he2 => ?_
    rw [List.mem_map] at he1 he2
    rcases he1 with ⟨_, _, rfl⟩
    rcases he2 with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hlen : eTypes.length ≤ (2 ^ splitBound B) ^ 2 := by
    have hsum : eTypes.length ≤ masks.length * masks.length := by
      have hgen : ∀ l : List (List Bool),
          (l.flatMap fun m₁ =>
            (masks.filter fun m₂ =>
              listBoolLexLe m₁ m₂ && decide (0 < matchCountList H uList m₁ m₂)).map
              fun m₂ => (m₁, m₂)).length ≤ l.length * masks.length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            Nat.succ_mul]
          have h1 : (masks.filter fun m₂ =>
              listBoolLexLe x m₂ && decide (0 < matchCountList H uList x m₂)).length ≤
              masks.length := List.length_filter_le _ _
          omega
      exact hgen masks
    have hm_le : masks.length ≤ 2 ^ splitBound B := by
      rw [length_allMasks hk]; exact Nat.pow_le_pow_right (by omega) hk
    calc eTypes.length ≤ masks.length * masks.length := hsum
      _ ≤ 2 ^ splitBound B * 2 ^ splitBound B := Nat.mul_le_mul hm_le hm_le
      _ = (2 ^ splitBound B) ^ 2 := by ring
  refine ⟨hnod, hlen, ?_, ?_⟩
  · intro ⟨m₁, m₂⟩ he
    simp only [activeETypes_def, List.mem_flatMap, List.mem_map, List.mem_filter,
      Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨a, ha, b, ⟨hb, hle, _⟩, rfl, rfl⟩
    exact ⟨(mem_allMasks hk).mp ha, (mem_allMasks hk).mp hb, hle⟩
  · intro p hpos
    induction p using Sym2.ind with
    | _ A₁ A₂ =>
      obtain ⟨m₁, hm₁, rfl⟩ := exists_maskFinset eU A₁
      obtain ⟨m₂, hm₂, rfl⟩ := exists_maskFinset eU A₂
      have hmem_pair : ∀ a b : List Bool, a.length = uList.length → b.length = uList.length →
          listBoolLexLe a b = true →
          0 < matchingTypeCount H.induced (canonicalSplit B H.induced)
            s(maskFinset eU a, maskFinset eU b) →
          (a, b) ∈ eTypes := fun a b ha hb hle hp => by
        simp only [eTypes, activeETypes_def, List.mem_flatMap, List.mem_map, List.mem_filter,
          Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨a, (mem_allMasks hk).mpr ha, b, ⟨(mem_allMasks hk).mpr hb, hle, ?_⟩, rfl, rfl⟩
        rwa [matchCountList_eq B H ha hb]
      rcases listBoolLexLe_total (hm₁.trans hm₂.symm) with hle | hle
      · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hmem_pair m₁ m₂ hm₁ hm₂ hle hpos)
        exact ⟨⟨i, hi⟩, by rw [getD_eq_getElem eTypes hi, heq]⟩
      · have hpos' : 0 < matchingTypeCount H.induced (canonicalSplit B H.induced)
            s(maskFinset eU m₂, maskFinset eU m₁) := by rwa [Sym2.eq_swap]
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hmem_pair m₂ m₁ hm₂ hm₁ hle hpos')
        exact ⟨⟨i, hi⟩, by rw [getD_eq_getElem eTypes hi, heq, Sym2.eq_swap]⟩

private theorem extDemand_le_rest_card (B : ℕ) (H : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B)
    (Vtypes : Fin (activeVTypes B H (canonicalSplitList B H)).length ↪
      Finset (canonicalSplit B H.induced))
    (Etypes : Fin (activeETypes B H (canonicalSplitList B H)).length ↪
      Sym2 (Finset (canonicalSplit B H.induced)))
    (hV : ∀ a, Vtypes a = maskFinset (canonicalSplitEquiv B H)
      ((activeVTypes B H (canonicalSplitList B H)).getD a.1 []))
    (hE : ∀ p, Etypes p = s(maskFinset (canonicalSplitEquiv B H)
        ((activeETypes B H (canonicalSplitList B H)).getD p.1 ([], [])).1,
      maskFinset (canonicalSplitEquiv B H)
        ((activeETypes B H (canonicalSplitList B H)).getD p.1 ([], [])).2)) :
    let U := canonicalSplit B H.induced
    extDemand B H (canonicalSplitList B H) =
      (∑ a, isolatedTypeCount H.induced U (Vtypes a)) +
      (∑ p, 2 * matchingTypeCount H.induced U (Etypes p)) ∧
    extDemand B H (canonicalSplitList B H) ≤
      (Finset.univ.filter fun v : {x // x ∈ H.vertices} => v ∉ U).card := by
  let uList := canonicalSplitList B H
  let U := canonicalSplit B H.induced
  let eU := canonicalSplitEquiv B H
  let vTypes := activeVTypes B H uList
  let eTypes := activeETypes B H uList
  obtain ⟨_, _, hv_len, _⟩ := activeVTypes_spec B H hk
  obtain ⟨_, _, he_len, _⟩ := activeETypes_spec B H hk
  have hsumV : listSumUnary (vTypes.map fun m => isoCountList H uList m) =
      ∑ a : Fin vTypes.length, isolatedTypeCount H.induced U (Vtypes a) := by
    rw [listSumUnary_eq_sum, list_sum_eq_fin_sum]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by simp [j.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ => by
        have hi : i.1 < vTypes.length := by simpa using i.2
        rw [List.getElem_map, isoCountList_eq B H (hv_len _ (List.getElem_mem hi)), hV ⟨i.1, hi⟩,
          getD_eq_getElem vTypes hi]
  have hsumE : 2 * listSumUnary (eTypes.map fun e => matchCountList H uList e.1 e.2) =
      ∑ p : Fin eTypes.length, 2 * matchingTypeCount H.induced U (Etypes p) := by
    rw [listSumUnary_eq_sum, list_sum_eq_fin_sum, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by simp [j.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ => by
        have hi : i.1 < eTypes.length := by simpa using i.2
        have hlen_e := he_len _ (List.getElem_mem hi)
        rw [List.getElem_map, matchCountList_eq B H hlen_e.1 hlen_e.2.1, hE ⟨i.1, hi⟩,
          getD_eq_getElem eTypes hi]
  have hdem : extDemand B H uList =
      (∑ a, isolatedTypeCount H.induced U (Vtypes a)) +
      (∑ p, 2 * matchingTypeCount H.induced U (Etypes p)) := by
    change listSumUnary (vTypes.map fun m => isoCountList H uList m) +
        2 * listSumUnary (eTypes.map fun e => matchCountList H uList e.1 e.2) = _
    rw [hsumV, hsumE]
  refine ⟨hdem, ?_⟩
  rw [hdem]
  let restV := Finset.univ.filter fun v : {x // x ∈ H.vertices} => v ∉ U
  let isoSet := restV.filter fun v => ∀ w ∉ U, ¬H.induced.Adj v w
  let matchSet := restV.filter fun v => ∃ w ∉ U, H.induced.Adj v w
  have hdisj : Disjoint isoSet matchSet := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [isoSet, matchSet, Finset.mem_filter] at hv1 hv2
    rcases hv2.2 with ⟨w, hw, hadj⟩
    exact hv1.2 w hw hadj
  have hsub : isoSet ∪ matchSet ⊆ restV :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hiso_le :
      ∑ a : Fin vTypes.length, isolatedTypeCount H.induced U (Vtypes a) ≤ isoSet.card := by
    have hdisj_a : Pairwise (fun a₁ a₂ : Fin vTypes.length =>
        Disjoint (isoSet.filter fun v => nbrInU H.induced U v = Vtypes a₁)
          (isoSet.filter fun v => nbrInU H.induced U v = Vtypes a₂)) := by
      intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hne (Vtypes.injective (hv1.2.symm.trans hv2.2))
    have hcard_a : ∀ a : Fin vTypes.length,
        isolatedTypeCount H.induced U (Vtypes a) =
          (isoSet.filter fun v => nbrInU H.induced U v = Vtypes a).card := fun a => by
      simp only [isolatedTypeCount_def]
      congr 1; ext v
      simp only [isoSet, restV, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    simp_rw [hcard_a]
    rw [← Finset.card_biUnion fun a₁ _ a₂ _ hne => hdisj_a hne]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hmatch_le :
      ∑ p : Fin eTypes.length, 2 * matchingTypeCount H.induced U (Etypes p) ≤ matchSet.card := by
    have hsplit : IsSplittingSet H.induced (U : Set _) := canonicalSplit_isSplittingSet B H.induced
    let edgeSet := Finset.univ.filter fun e : Sym2 {x // x ∈ H.vertices} =>
      (∀ v ∈ e, v ∉ U) ∧ e ∈ H.induced.edgeSet
    have hdisj_p : Pairwise (fun p₁ p₂ : Fin eTypes.length =>
        Disjoint (edgeSet.filter fun e => Sym2.map (nbrInU H.induced U) e = Etypes p₁)
          (edgeSet.filter fun e => Sym2.map (nbrInU H.induced U) e = Etypes p₂)) := by
      intro p₁ p₂ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact hne (Etypes.injective (he1.2.symm.trans he2.2))
    have hcard_p : ∀ p : Fin eTypes.length,
        matchingTypeCount H.induced U (Etypes p) =
          (edgeSet.filter fun e => Sym2.map (nbrInU H.induced U) e = Etypes p).card := fun p => by
      simp only [matchingTypeCount_def]
      congr 1; ext e
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hedge_sum : ∑ p : Fin eTypes.length, matchingTypeCount H.induced U (Etypes p) ≤
        edgeSet.card := by
      simp_rw [hcard_p]
      rw [← Finset.card_biUnion fun p₁ _ p₂ _ hne => hdisj_p hne]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    have h2e : 2 * edgeSet.card ≤ matchSet.card := by
      have hcard_e : (edgeSet.biUnion fun e => e.toFinset).card = 2 * edgeSet.card := by
        rw [Finset.card_biUnion]
        · have h2 : ∀ e ∈ edgeSet, e.toFinset.card = 2 := fun e he => by
            induction e using Sym2.ind with
            | _ a b =>
              have hab : a ≠ b := H.induced.ne_of_adj (Finset.mem_filter.mp he).2.2
              have htf : s(a, b).toFinset = {a, b} := by
                ext x; simp [Sym2.mem_toFinset]
              rw [htf, Finset.card_pair hab]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro e₁ he₁ e₂ he₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro v hv1 hv2
          rw [Sym2.mem_toFinset] at hv1 hv2
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with
            | _ a₂ b₂ =>
              have h1 := (Finset.mem_filter.mp he₁).2
              have h2 := (Finset.mem_filter.mp he₂).2
              have huniq : ∀ x y z : {w // w ∈ H.vertices},
                  x ∉ U → y ∉ U → z ∉ U → H.induced.Adj x y → H.induced.Adj x z → y = z :=
                fun x y z hx hy hz hxy hxz =>
                  congrArg Subtype.val (hsplit ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hxz)
              rw [Sym2.mem_iff] at hv1 hv2
              rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
              · have := huniq _ _ _ (h1.1 _ (Sym2.mem_mk_left _ _))
                  (h1.1 _ (Sym2.mem_mk_right _ _)) (h2.1 _ (Sym2.mem_mk_right _ _)) h1.2 h2.2
                exact hne (by rw [this])
              · have := huniq _ _ _ (h1.1 _ (Sym2.mem_mk_left _ _))
                  (h1.1 _ (Sym2.mem_mk_right _ _)) (h2.1 _ (Sym2.mem_mk_left _ _)) h1.2 h2.2.symm
                exact hne (by rw [this, Sym2.eq_swap])
              · have := huniq _ _ _ (h1.1 _ (Sym2.mem_mk_right _ _))
                  (h1.1 _ (Sym2.mem_mk_left _ _)) (h2.1 _ (Sym2.mem_mk_right _ _)) h1.2.symm h2.2
                exact hne (by rw [this, Sym2.eq_swap])
              · have := huniq _ _ _ (h1.1 _ (Sym2.mem_mk_right _ _))
                  (h1.1 _ (Sym2.mem_mk_left _ _)) (h2.1 _ (Sym2.mem_mk_left _ _))
                  h1.2.symm h2.2.symm
                exact hne (by rw [this])
      rw [← hcard_e]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr fun e he v hv => ?_)
      rw [Sym2.mem_toFinset] at hv
      induction e using Sym2.ind with
      | _ a b =>
        have h := (Finset.mem_filter.mp he).2
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h.1 v (Sym2.mem_mk_left _ _)⟩,
            b, h.1 b (Sym2.mem_mk_right _ _), h.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h.1 v (Sym2.mem_mk_right _ _)⟩,
            a, h.1 a (Sym2.mem_mk_left _ _), h.2.symm⟩
    rw [← Finset.mul_sum]
    exact (Nat.mul_le_mul_left 2 hedge_sum).trans h2e
  calc (∑ a, isolatedTypeCount H.induced U (Vtypes a)) +
        (∑ p, 2 * matchingTypeCount H.induced U (Etypes p))
      ≤ isoSet.card + matchSet.card := Nat.add_le_add hiso_le hmatch_le
    _ = (isoSet ∪ matchSet).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ restV.card := Finset.card_le_card hsub

private theorem kroneckerOrientCard_eq_if {V W : Type*} [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V} {G : SimpleGraph W}
    [DecidableRel G.Adj] {fEmb : CoreEmb H U G} {m : ℕ}
    (eRest : Fin m ≃ {w : W // w ∉ Set.range fEmb.1}) (i j : Fin m) (A₁ A₂ : Finset U) :
    kroneckerOrientCard U G fEmb eRest i j s(A₁, A₂) =
      if G.Adj (eRest i).1 (eRest j).1 then
        if A₁ = A₂ then
          if (∀ u ∈ A₁, G.Adj (eRest i).1 (fEmb.1 u)) ∧
             (∀ u ∈ A₂, G.Adj (eRest j).1 (fEmb.1 u)) then 1 else 0
        else
          (if (∀ u ∈ A₁, G.Adj (eRest i).1 (fEmb.1 u)) ∧
              (∀ u ∈ A₂, G.Adj (eRest j).1 (fEmb.1 u)) then 1 else 0) +
          (if (∀ u ∈ A₂, G.Adj (eRest i).1 (fEmb.1 u)) ∧
              (∀ u ∈ A₁, G.Adj (eRest j).1 (fEmb.1 u)) then 1 else 0)
      else 0 := by
  simp only [kroneckerOrientCard_def]
  by_cases hadj : G.Adj (eRest i).1 (eRest j).1
  · simp only [hadj, true_and, ↓reduceIte]
    by_cases hA : A₁ = A₂
    · rw [hA]
      simp only [↓reduceIte]
      by_cases hcond : (∀ u ∈ A₂, G.Adj (eRest i).1 (fEmb.1 u)) ∧
          (∀ u ∈ A₂, G.Adj (eRest j).1 (fEmb.1 u))
      · rw [ite_eq_left hcond]
        have hset : (Finset.univ.filter fun ab : Finset U × Finset U =>
            s(ab.1, ab.2) = s(A₂, A₂) ∧
            (∀ u ∈ ab.1, G.Adj (eRest i).1 (fEmb.1 u)) ∧
            (∀ u ∈ ab.2, G.Adj (eRest j).1 (fEmb.1 u))) = {(A₂, A₂)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _, _⟩ <;> exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, rfl⟩, hcond⟩
        rw [hset, Finset.card_singleton]
      · rw [ite_eq_right hcond]
        have hset : (Finset.univ.filter fun ab : Finset U × Finset U =>
            s(ab.1, ab.2) = s(A₂, A₂) ∧
            (∀ u ∈ ab.1, G.Adj (eRest i).1 (fEmb.1 u)) ∧
            (∀ u ∈ ab.2, G.Adj (eRest j).1 (fEmb.1 u))) = ∅ := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hc⟩ <;> exact hcond hc
        rw [hset, Finset.card_empty]
    · simp only [hA, ↓reduceIte]
      let P1 := (∀ u ∈ A₁, G.Adj (eRest i).1 (fEmb.1 u)) ∧
        (∀ u ∈ A₂, G.Adj (eRest j).1 (fEmb.1 u))
      let P2 := (∀ u ∈ A₂, G.Adj (eRest i).1 (fEmb.1 u)) ∧
        (∀ u ∈ A₁, G.Adj (eRest j).1 (fEmb.1 u))
      have hset : (Finset.univ.filter fun ab : Finset U × Finset U =>
          s(ab.1, ab.2) = s(A₁, A₂) ∧
          (∀ u ∈ ab.1, G.Adj (eRest i).1 (fEmb.1 u)) ∧
          (∀ u ∈ ab.2, G.Adj (eRest j).1 (fEmb.1 u))) =
          (if P1 then {(A₁, A₂)} else ∅) ∪ (if P2 then {(A₂, A₁)} else ∅) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_union]
        by_cases h1 : P1 <;> by_cases h2 : P2 <;>
          simp only [h1, h2, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty,
            Prod.mk.injEq, or_false, false_or]
        · exact ⟨fun h => h.1, fun h => by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨rfl, rfl⟩, h1⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, h2⟩⟩
        · exact ⟨fun ⟨h, hc⟩ => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
              · exact absurd hc h2,
            fun ⟨ha, hb⟩ => ⟨Or.inl ⟨ha, hb⟩, ha ▸ hb ▸ h1⟩⟩
        · exact ⟨fun ⟨h, hc⟩ => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd hc h1
              · exact ⟨rfl, rfl⟩,
            fun ⟨ha, hb⟩ => ⟨Or.inr ⟨ha, hb⟩, ha ▸ hb ▸ h2⟩⟩
        · exact ⟨fun ⟨h, hc⟩ => by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1 hc
              · exact h2 hc,
            False.elim⟩
      have hdisj : Disjoint (if P1 then ({(A₁, A₂)} : Finset _) else ∅)
          (if P2 then ({(A₂, A₁)} : Finset _) else ∅) := by
        split_ifs <;> simp [hA]
      have hcard := congrArg Finset.card hset
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      have hc1 : (if P1 then ({(A₁, A₂)} : Finset _) else ∅).card = if P1 then 1 else 0 := by
        split_ifs <;> simp
      have hc2 : (if P2 then ({(A₂, A₁)} : Finset _) else ∅).card = if P2 then 1 else 0 := by
        split_ifs <;> simp
      rw [hc1, hc2] at hcard
      exact hcard
  · simp only [hadj, false_and, and_false, Finset.filter_false, Finset.card_empty, ↓reduceIte]

private theorem extMat_entry_diag_rep (T m M_max n : ℕ) (pBool : ℕ → Bool)
    (pProp : Fin n → Prop) [DecidablePred pProp]
    (hiff : ∀ a : Fin n, pBool a.1 = true ↔ pProp a)
    (hle : n ≤ M_max) :
    PolyRep (T + 1)
      (polySum (T + 1) (polyOne (T + 1) ::
        ((List.range n).filter pBool).map fun a =>
          polyMonomial (T + 1) (boundedPow M_max (m + 1) a)))
      (1 + ∑ a ∈ Finset.univ.filter pProp,
        (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ a.1)) := by
  let filtA := (List.range n).filter pBool
  let fs := Finset.univ.filter pProp
  have hnod_f : filtA.Nodup := List.nodup_range.filter _
  have hfilt_mem : ∀ a : ℕ, a ∈ filtA ↔ ∃ ha : a < n, (⟨a, ha⟩ : Fin n) ∈ fs := fun a => by
    simp only [filtA, fs, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨ha, hv⟩ => ⟨ha, (hiff ⟨a, ha⟩).mp hv⟩,
      fun ⟨ha, hv⟩ => ⟨ha, (hiff ⟨a, ha⟩).mpr hv⟩⟩
  let Ps : Fin (filtA.length + 1) → Polynomial (ZMod 2) := fun idx =>
    if h0 : idx.1 = 0 then 1
    else (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (filtA.getD (idx.1 - 1) 0))
  have hsum_eq :
      1 + ∑ a ∈ fs, (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ a.1) =
        ∑ idx : Fin (filtA.length + 1), Ps idx := by
    rw [Fin.sum_univ_succ]
    simp only [Ps, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_bij (fun a ha =>
        let hm : a.1 ∈ filtA := (hfilt_mem a.1).mpr ⟨a.2, ha⟩
        ⟨filtA.idxOf a.1, List.idxOf_lt_length_iff.mpr hm⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ hEq
      have hm₁ := (hfilt_mem a₁.1).mpr ⟨a₁.2, ha₁⟩
      have hm₂ := (hfilt_mem a₂.1).mpr ⟨a₂.2, ha₂⟩
      have h1 : filtA[filtA.idxOf a₁.1]'(List.idxOf_lt_length_iff.mpr hm₁) = a₁.1 :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm₁)
      have h2 : filtA[filtA.idxOf a₂.1]'(List.idxOf_lt_length_iff.mpr hm₂) = a₂.1 :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm₂)
      have hidx : filtA.idxOf a₁.1 = filtA.idxOf a₂.1 := congrArg Fin.val hEq
      exact Fin.ext (by rw [← h1, ← h2]; simp [hidx])
    · intro j _
      have hj_mem : filtA[j.1]'j.2 ∈ filtA := List.getElem_mem j.2
      obtain ⟨ha, hfs⟩ := (hfilt_mem _).mp hj_mem
      refine ⟨⟨filtA[j.1]'j.2, ha⟩, hfs, Fin.ext ?_⟩
      exact hnod_f.idxOf_getElem j.1 j.2
    · intro a ha
      have hm := (hfilt_mem a.1).mpr ⟨a.2, ha⟩
      rw [getD_eq_getElem filtA (List.idxOf_lt_length_iff.mpr hm), List.getElem_idxOf]
  rw [hsum_eq]
  refine polySum_rep _ Ps (by simp [filtA]) fun idx => ?_
  cases hi : idx.1 with
  | zero =>
    simp only [Ps, hi, ↓reduceDIte, List.getD_cons_zero]
    exact polyOne_rep (T + 1)
  | succ q =>
    have hq : q < filtA.length := by omega
    simp only [Ps, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getD_cons_succ]
    rw [getD_eq_getElem _ (by rw [List.length_map]; exact hq), List.getElem_map]
    have hqa : filtA[q]'hq < n := (List.mem_range.mp
      (List.mem_filter.mp (List.getElem_mem hq)).1)
    rw [getD_eq_getElem filtA hq, boundedPow_eq (show filtA[q]'hq ≤ M_max by omega)]
    exact polyMonomial_rep (T + 1) ((m + 1) ^ (filtA[q]'hq))

private theorem extMat_entry_offdiag_rep (T m M_max vLen n : ℕ) (pBool : ℕ → Bool)
    (pProp : Fin n → Prop) [DecidablePred pProp]
    (hiff : ∀ p : Fin n, pBool p.1 = true ↔ pProp p)
    (hle : vLen + n ≤ M_max) :
    PolyRep (T + 1)
      (polySum (T + 1) (((List.range n).filter pBool).map fun p =>
        polyMonomial (T + 1) (boundedPow M_max (m + 1) (vLen + p))))
      (∑ p ∈ Finset.univ.filter pProp,
        (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (vLen + p.1))) := by
  let filtP := (List.range n).filter pBool
  let fs := Finset.univ.filter pProp
  have hnod_f : filtP.Nodup := List.nodup_range.filter _
  have hfilt_mem : ∀ p : ℕ, p ∈ filtP ↔ ∃ hp : p < n, (⟨p, hp⟩ : Fin n) ∈ fs := fun p => by
    simp only [filtP, fs, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, ho⟩ => ⟨hp, (hiff ⟨p, hp⟩).mp ho⟩,
      fun ⟨hp, ho⟩ => ⟨hp, (hiff ⟨p, hp⟩).mpr ho⟩⟩
  let Ps : Fin filtP.length → Polynomial (ZMod 2) := fun idx =>
    (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (vLen + filtP.getD idx.1 0))
  have hsum_eq :
      ∑ p ∈ fs, (X : Polynomial (ZMod 2)) ^ ((m + 1) ^ (vLen + p.1)) =
        ∑ idx : Fin filtP.length, Ps idx := by
    refine Finset.sum_bij (fun p hp =>
        let hm : p.1 ∈ filtP := (hfilt_mem p.1).mpr ⟨p.2, hp⟩
        ⟨filtP.idxOf p.1, List.idxOf_lt_length_iff.mpr hm⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hm₁ := (hfilt_mem p₁.1).mpr ⟨p₁.2, hp₁⟩
      have hm₂ := (hfilt_mem p₂.1).mpr ⟨p₂.2, hp₂⟩
      have h1 : filtP[filtP.idxOf p₁.1]'(List.idxOf_lt_length_iff.mpr hm₁) = p₁.1 :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm₁)
      have h2 : filtP[filtP.idxOf p₂.1]'(List.idxOf_lt_length_iff.mpr hm₂) = p₂.1 :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm₂)
      have hidx : filtP.idxOf p₁.1 = filtP.idxOf p₂.1 := congrArg Fin.val hEq
      exact Fin.ext (by rw [← h1, ← h2]; simp [hidx])
    · intro q _
      have hq_mem : filtP[q.1]'q.2 ∈ filtP := List.getElem_mem q.2
      obtain ⟨hp, hfs⟩ := (hfilt_mem _).mp hq_mem
      refine ⟨⟨filtP[q.1]'q.2, hp⟩, hfs, Fin.ext ?_⟩
      exact hnod_f.idxOf_getElem q.1 q.2
    · intro p hp
      have hm := (hfilt_mem p.1).mpr ⟨p.2, hp⟩
      dsimp only [Ps]
      rw [getD_eq_getElem filtP (List.idxOf_lt_length_iff.mpr hm), List.getElem_idxOf]
  rw [hsum_eq]
  refine polySum_rep _ Ps (by simp [filtP]) fun idx => ?_
  rw [getD_eq_getElem _ (by rw [List.length_map]; exact idx.2), List.getElem_map]
  have hp_lt : filtP[idx.1]'idx.2 < n := (List.mem_range.mp
    (List.mem_filter.mp (List.getElem_mem idx.2)).1)
  dsimp only [Ps]
  rw [getD_eq_getElem filtP idx.2,
    boundedPow_eq (show vLen + filtP[idx.1]'idx.2 ≤ M_max by omega)]
  exact polyMonomial_rep (T + 1) ((m + 1) ^ (vLen + filtP[idx.1]'idx.2))

private theorem extParityList_eq_decide_odd (B : ℕ) (H G : Graph)
    (hk : (canonicalSplitList B H).length ≤ splitBound B)
    (fEmb : CoreEmb H.induced (canonicalSplit B H.induced) G.induced) :
    extParityList B H G (canonicalSplitList B H) (listOfCoreEmb B H G fEmb) =
      decide (Odd (Nat.card (ExtSub H.induced (canonicalSplit B H.induced) fEmb))) := by
  let uList := canonicalSplitList B H
  let U := canonicalSplit B H.induced
  let eU := canonicalSplitEquiv B H
  let f := listOfCoreEmb B H G fEmb
  let gRest := G.distinctVertices.filter fun w => !f.contains w
  let m := gRest.length
  let vTypes := activeVTypes B H uList
  let eTypes := activeETypes B H uList
  obtain ⟨hv_nod, hv_len_le, hv_len, hv_cov⟩ := activeVTypes_spec B H hk
  obtain ⟨he_nod, he_len_le, he_len, he_cov⟩ := activeETypes_spec B H hk
  let Vtypes : Fin vTypes.length ↪ Finset U :=
    ⟨fun a => maskFinset eU (vTypes.getD a.1 []), fun a₁ a₂ hEq => by
      have h1 := hv_len (vTypes.getD a₁.1 []) (by
        rw [getD_eq_getElem vTypes a₁.2]; exact List.getElem_mem a₁.2)
      have h2 := hv_len (vTypes.getD a₂.1 []) (by
        rw [getD_eq_getElem vTypes a₂.2]; exact List.getElem_mem a₂.2)
      have hm := maskFinset_injective eU h1 h2 hEq
      rw [getD_eq_getElem vTypes a₁.2, getD_eq_getElem vTypes a₂.2] at hm
      exact List.nodup_iff_injective_get.mp hv_nod hm⟩
  let Etypes : Fin eTypes.length ↪ Sym2 (Finset U) :=
    ⟨fun p => s(maskFinset eU (eTypes.getD p.1 ([], [])).1,
        maskFinset eU (eTypes.getD p.1 ([], [])).2), fun p₁ p₂ hEq => by
      have h1 := he_len (eTypes.getD p₁.1 ([], [])) (by
        rw [getD_eq_getElem eTypes p₁.2]; exact List.getElem_mem p₁.2)
      have h2 := he_len (eTypes.getD p₂.1 ([], [])) (by
        rw [getD_eq_getElem eTypes p₂.2]; exact List.getElem_mem p₂.2)
      dsimp only at hEq
      rw [Sym2.eq_iff] at hEq
      have hpair : eTypes.getD p₁.1 ([], []) = eTypes.getD p₂.1 ([], []) := by
        rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (maskFinset_injective eU h1.1 h2.1 ha)
            (maskFinset_injective eU h1.2.1 h2.2.1 hb)
        · have ha' := maskFinset_injective eU h1.1 h2.2.1 ha
          have hb' := maskFinset_injective eU h1.2.1 h2.1 hb
          have heq12 : (eTypes.getD p₁.1 ([], [])).1 = (eTypes.getD p₁.1 ([], [])).2 := by
            have hle1 := h1.2.2
            have hle2 := h2.2.2
            rw [← ha', ← hb'] at hle2
            exact listBoolLexLe_antisymm (h1.1.trans h1.2.1.symm) hle1 hle2
          exact Prod.ext (heq12.trans hb') (heq12.symm.trans ha')
      rw [getD_eq_getElem eTypes p₁.2, getD_eq_getElem eTypes p₂.2] at hpair
      exact List.nodup_iff_injective_get.mp he_nod hpair⟩
  have hgRest_nodup : gRest.Nodup := G.nodup_distinctVertices.filter _
  have hf_mem_iff : ∀ w : ℕ, w ∈ f ↔ ∃ u : U, (fEmb.1 u).1 = w := fun w => by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < uList.length := by rwa [← listOfCoreEmb_length B H G fEmb]
      refine ⟨eU ⟨i, hi'⟩, ?_⟩
      rw [← listOfCoreEmb_getD B H G fEmb ⟨i, hi'⟩, getD_eq_getElem f hi]
    · rintro ⟨u, rfl⟩
      have hi : (eU.symm u).1 < f.length := by
        rw [listOfCoreEmb_length B H G fEmb]; exact (eU.symm u).2
      refine ⟨(eU.symm u).1, hi, ?_⟩
      rw [← getD_eq_getElem f hi 0, listOfCoreEmb_getD B H G fEmb (eU.symm u),
        Equiv.apply_symm_apply]
  have hgRest_mem : ∀ w : ℕ, w ∈ gRest ↔
      ∃ hw : w ∈ G.vertices, ⟨w, hw⟩ ∉ Set.range fEmb.1 := fun w => by
    simp only [gRest, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, hf_mem_iff, Set.mem_range]
    constructor
    · rintro ⟨hw, hnot⟩
      exact ⟨hw, fun ⟨u, hu⟩ => hnot ⟨u, congrArg Subtype.val hu⟩⟩
    · rintro ⟨hw, hnot⟩
      exact ⟨hw, fun ⟨u, hu⟩ => hnot ⟨u, Subtype.ext hu⟩⟩
  let eRest : Fin m ≃ {w : {x // x ∈ G.vertices} // w ∉ Set.range fEmb.1} :=
    (hgRest_nodup.getEquiv _).trans
      { toFun := fun ⟨w, hw⟩ => ⟨⟨w, ((hgRest_mem w).mp hw).1⟩, ((hgRest_mem w).mp hw).2⟩
        invFun := fun ⟨⟨w, hw⟩, hnot⟩ => ⟨w, (hgRest_mem w).mpr ⟨hw, hnot⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext rfl) }
  have heRest_val : ∀ i : Fin m, (eRest i).1.1 = gRest.getD i.1 0 := fun i => by
    rw [getD_eq_getElem gRest i.2]
    rfl
  obtain ⟨hdem_eq, hdem_le_rest⟩ := extDemand_le_rest_card B H hk Vtypes Etypes
    (fun _ => rfl) (fun _ => rfl)
  change (if decide (m < extDemand B H uList) then false
    else (berkowitzDet (extTarget B H uList m + 1)
      (extMat B H G uList f (extTarget B H uList m + 1))).getD (extTarget B H uList m) false) = _
  by_cases hlt : m < extDemand B H uList
  · simp only [hlt, decide_true, ↓reduceIte]
    symm
    rw [decide_eq_false_iff_not]
    have hempty : IsEmpty (ExtSub H.induced U fEmb) := by
      refine ⟨fun ⟨S, ⟨φ, hφ⟩⟩ => ?_⟩
      let restH := Finset.univ.filter fun v : {x // x ∈ H.vertices} => v ∉ U
      have hinj : Function.Injective (fun v : restH =>
          (⟨(φ v.1).1, by
            rintro ⟨u, hu⟩
            have h1 : (φ u.1).1 = (φ v.1).1 := (hφ u).trans hu
            have h2 : u.1 = v.1 := φ.injective (Subtype.ext h1)
            exact (Finset.mem_filter.mp v.2).2 (h2 ▸ u.2)⟩ :
            {w : {x // x ∈ G.vertices} // w ∉ Set.range fEmb.1})) := by
        intro a b hab
        have hval : (φ a.1).1 = (φ b.1).1 := Subtype.mk.inj hab
        exact Subtype.ext (φ.injective (Subtype.ext hval))
      have hcard_le : restH.card ≤ m := by
        have h1 := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_coe, ← Fintype.card_congr eRest, Fintype.card_fin] at h1
        exact h1
      have hdem_le : extDemand B H uList ≤ restH.card := hdem_le_rest
      omega
    have hzero : Nat.card (ExtSub H.induced U fEmb) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hempty)
    rw [hzero]
    exact Nat.not_odd_zero
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdem_u : extDemand B H uList =
        (∑ a : Fin vTypes.length, isolatedTypeCount H.induced U (Vtypes a)) +
        (∑ p : Fin eTypes.length, 2 * matchingTypeCount H.induced U (Etypes p)) := hdem_eq
    have hfit : (∑ a : Fin vTypes.length, isolatedTypeCount H.induced U (Vtypes a)) +
        (∑ p : Fin eTypes.length, 2 * matchingTypeCount H.induced U (Etypes p)) ≤ m := by
      omega
    have hD_le : vTypes.length + eTypes.length ≤ maxTypes B :=
      Nat.add_le_add hv_len_le he_len_le
    have hT_eq : extTarget B H uList m = kroneckerTarget H.induced U m Vtypes Etypes := by
      simp only [extTarget_def, kroneckerTarget_def]
      rw [listSumUnary_eq_sum, listSumUnary_eq_sum]
      congr 1
      · rw [list_sum_eq_fin_sum]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.1, by simp [vTypes]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun i _ => by
            have hi : i.1 < vTypes.length := by simpa using i.2
            have hm_len := hv_len (vTypes.getD i.1 [])
              (by rw [getD_eq_getElem vTypes hi]; exact List.getElem_mem hi)
            simp only [List.getElem_map, List.getElem_range]
            rw [isoCountList_eq B H hm_len, boundedPow_eq (show i.1 ≤ maxTypes B by omega)]
            rfl
      · rw [list_sum_eq_fin_sum]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.1, by simp [eTypes]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun i _ => by
            have hi : i.1 < eTypes.length := by simpa using i.2
            have he := he_len (eTypes.getD i.1 ([], []))
              (by rw [getD_eq_getElem eTypes hi]; exact List.getElem_mem hi)
            simp only [List.getElem_map, List.getElem_range]
            rw [matchCountList_eq B H he.1 he.2.1,
              boundedPow_eq (show vTypes.length + i.1 ≤ maxTypes B by omega)]
            rfl
    let T := kroneckerTarget H.induced U m Vtypes Etypes
    let M := kroneckerMatrix U G.induced fEmb eRest Vtypes Etypes
    let mat := extMat B H G uList f (T + 1)
    have hvalid_gen : ∀ (i : Fin m) (mask : List Bool),
        validVBool G f (gRest.getD i.1 0) mask = true ↔
          ∀ u ∈ maskFinset eU mask, G.induced.Adj (eRest i).1 (fEmb.1 u) := by
      intro i mask
      simp only [validVBool_def]
      simp only [List.all_eq_true, List.mem_range, f, listOfCoreEmb_length, Bool.or_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff]
      constructor
      · intro h u hu
        have hu' : mask.getD (eU.symm u).1 false = true := (Finset.mem_filter.mp hu).2
        rcases h (eU.symm u).1 (eU.symm u).2 with hnot | hadj
        · exact absurd hu' hnot
        · rw [listOfCoreEmb_getD B H G fEmb (eU.symm u), Equiv.apply_symm_apply,
            ← heRest_val i, Graph.adjBool_eq_true_iff] at hadj
          exact hadj
      · intro h idx hidx
        by_cases hm : mask.getD idx false = true
        · right
          have hu : eU ⟨idx, hidx⟩ ∈ maskFinset eU mask := by
            simp only [maskFinset_def, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply]
            exact hm
          rw [listOfCoreEmb_getD B H G fEmb ⟨idx, hidx⟩, ← heRest_val i,
            Graph.adjBool_eq_true_iff]
          exact h _ hu
        · left; exact hm
    have hvalidV : ∀ (i : Fin m) (a : Fin vTypes.length),
        validVBool G f (gRest.getD i.1 0) (vTypes.getD a.1 []) = true ↔
          kroneckerValidV G.induced fEmb eRest i (Vtypes a) :=
      fun i a => hvalid_gen i (vTypes.getD a.1 [])
    have horient : ∀ (i j : Fin m) (p : Fin eTypes.length),
        orientOddBool G f (gRest.getD i.1 0) (gRest.getD j.1 0)
            (eTypes.getD p.1 ([], [])).1 (eTypes.getD p.1 ([], [])).2 = true ↔
          Odd (kroneckerOrientCard U G.induced fEmb eRest i j (Etypes p)) := by
      intro i j p
      let e := eTypes.getD p.1 ([], [])
      let A₁ := maskFinset eU e.1
      let A₂ := maskFinset eU e.2
      have he_l := he_len e
        (by dsimp only [e]; rw [getD_eq_getElem eTypes p.2]; exact List.getElem_mem p.2)
      have hv1i := hvalid_gen i e.1
      have hv2j := hvalid_gen j e.2
      have hv1j := hvalid_gen j e.1
      have hv2i := hvalid_gen i e.2
      have hadj_ij : G.adjBool (gRest.getD i.1 0) (gRest.getD j.1 0) = true ↔
          G.induced.Adj (eRest i).1 (eRest j).1 := by
        rw [← heRest_val i, ← heRest_val j, Graph.adjBool_eq_true_iff]
        rfl
      have hcard_eq : kroneckerOrientCard U G.induced fEmb eRest i j (Etypes p) =
          if G.induced.Adj (eRest i).1 (eRest j).1 then
            if A₁ = A₂ then
              if (∀ u ∈ A₁, G.induced.Adj (eRest i).1 (fEmb.1 u)) ∧
                 (∀ u ∈ A₂, G.induced.Adj (eRest j).1 (fEmb.1 u)) then 1 else 0
            else
              (if (∀ u ∈ A₁, G.induced.Adj (eRest i).1 (fEmb.1 u)) ∧
                  (∀ u ∈ A₂, G.induced.Adj (eRest j).1 (fEmb.1 u)) then 1 else 0) +
              (if (∀ u ∈ A₂, G.induced.Adj (eRest i).1 (fEmb.1 u)) ∧
                  (∀ u ∈ A₁, G.induced.Adj (eRest j).1 (fEmb.1 u)) then 1 else 0)
          else 0 :=
        kroneckerOrientCard_eq_if eRest i j A₁ A₂
      have hA_eq : (e.1 == e.2) = true ↔ A₁ = A₂ := by
        simp only [beq_iff_eq]
        exact ⟨fun h => by simp [A₁, A₂, h], fun h => maskFinset_injective eU he_l.1 he_l.2.1 h⟩
      change orientOddBool G f (gRest.getD i.1 0) (gRest.getD j.1 0) e.1 e.2 = true ↔
        Odd (kroneckerOrientCard U G.induced fEmb eRest i j (Etypes p))
      rw [hcard_eq]
      simp only [orientOddBool_def]
      have h1i : validVBool G f (gRest.getD i.1 0) e.1 = true ↔
          ∀ u ∈ A₁, G.induced.Adj (eRest i).1 (fEmb.1 u) := hv1i
      have h2j : validVBool G f (gRest.getD j.1 0) e.2 = true ↔
          ∀ u ∈ A₂, G.induced.Adj (eRest j).1 (fEmb.1 u) := hv2j
      have h1j : validVBool G f (gRest.getD j.1 0) e.1 = true ↔
          ∀ u ∈ A₁, G.induced.Adj (eRest j).1 (fEmb.1 u) := hv1j
      have h2i : validVBool G f (gRest.getD i.1 0) e.2 = true ↔
          ∀ u ∈ A₂, G.induced.Adj (eRest i).1 (fEmb.1 u) := hv2i
      by_cases hadj : G.induced.Adj (eRest i).1 (eRest j).1
      · rw [hadj_ij.mpr hadj, ite_eq_left hadj, Bool.true_and]
        by_cases hA : A₁ = A₂
        · rw [hA_eq.mpr hA, ite_eq_left rfl, ite_eq_left hA]
          by_cases hc : (∀ u ∈ A₁, G.induced.Adj (eRest i).1 (fEmb.1 u)) ∧
              (∀ u ∈ A₂, G.induced.Adj (eRest j).1 (fEmb.1 u))
          · rw [ite_eq_left hc, h1i.mpr hc.1, h2j.mpr hc.2]; exact ⟨fun _ => odd_one, fun _ => rfl⟩
          · rw [ite_eq_right hc]
            have hbf : (validVBool G f (gRest.getD i.1 0) e.1 &&
                validVBool G f (gRest.getD j.1 0) e.2) = false :=
              Bool.eq_false_iff.mpr fun h => by
                rw [Bool.and_eq_true] at h; exact hc ⟨h1i.mp h.1, h2j.mp h.2⟩
            rw [hbf]
            exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h Nat.not_odd_zero⟩
        · have hAB : (e.1 == e.2) = false := Bool.eq_false_iff.mpr fun h => hA (hA_eq.mp h)
          rw [hAB, ite_eq_right Bool.false_ne_true, ite_eq_right hA]
          by_cases h1 : (∀ u ∈ A₁, G.induced.Adj (eRest i).1 (fEmb.1 u)) ∧
              (∀ u ∈ A₂, G.induced.Adj (eRest j).1 (fEmb.1 u)) <;>
          by_cases h2 : (∀ u ∈ A₂, G.induced.Adj (eRest i).1 (fEmb.1 u)) ∧
              (∀ u ∈ A₁, G.induced.Adj (eRest j).1 (fEmb.1 u))
          · have hb1 : (validVBool G f (gRest.getD i.1 0) e.1 &&
                validVBool G f (gRest.getD j.1 0) e.2) = true := by
              rw [h1i.mpr h1.1, h2j.mpr h1.2]; rfl
            have hb2 : (validVBool G f (gRest.getD i.1 0) e.2 &&
                validVBool G f (gRest.getD j.1 0) e.1) = true := by
              rw [h2i.mpr h2.1, h1j.mpr h2.2]; rfl
            rw [ite_eq_left h1, ite_eq_left h2, hb1, hb2]
            exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · have hb1 : (validVBool G f (gRest.getD i.1 0) e.1 &&
                validVBool G f (gRest.getD j.1 0) e.2) = true := by
              rw [h1i.mpr h1.1, h2j.mpr h1.2]; rfl
            have hb2 : (validVBool G f (gRest.getD i.1 0) e.2 &&
                validVBool G f (gRest.getD j.1 0) e.1) = false :=
              Bool.eq_false_iff.mpr fun h => by
                rw [Bool.and_eq_true] at h; exact h2 ⟨h2i.mp h.1, h1j.mp h.2⟩
            rw [ite_eq_left h1, ite_eq_right h2, hb1, hb2]
            exact ⟨fun _ => by decide, fun _ => rfl⟩
          · have hb1 : (validVBool G f (gRest.getD i.1 0) e.1 &&
                validVBool G f (gRest.getD j.1 0) e.2) = false :=
              Bool.eq_false_iff.mpr fun h => by
                rw [Bool.and_eq_true] at h; exact h1 ⟨h1i.mp h.1, h2j.mp h.2⟩
            have hb2 : (validVBool G f (gRest.getD i.1 0) e.2 &&
                validVBool G f (gRest.getD j.1 0) e.1) = true := by
              rw [h2i.mpr h2.1, h1j.mpr h2.2]; rfl
            rw [ite_eq_right h1, ite_eq_left h2, hb1, hb2]
            exact ⟨fun _ => by decide, fun _ => rfl⟩
          · have hb1 : (validVBool G f (gRest.getD i.1 0) e.1 &&
                validVBool G f (gRest.getD j.1 0) e.2) = false :=
              Bool.eq_false_iff.mpr fun h => by
                rw [Bool.and_eq_true] at h; exact h1 ⟨h1i.mp h.1, h2j.mp h.2⟩
            have hb2 : (validVBool G f (gRest.getD i.1 0) e.2 &&
                validVBool G f (gRest.getD j.1 0) e.1) = false :=
              Bool.eq_false_iff.mpr fun h => by
                rw [Bool.and_eq_true] at h; exact h2 ⟨h2i.mp h.1, h1j.mp h.2⟩
            rw [ite_eq_right h1, ite_eq_right h2, hb1, hb2]
            exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have hadjB : G.adjBool (gRest.getD i.1 0) (gRest.getD j.1 0) = false :=
          Bool.eq_false_iff.mpr fun h => hadj (hadj_ij.mp h)
        rw [hadjB, ite_eq_right hadj, Bool.false_and]
        exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h Nat.not_odd_zero⟩
    have hmat_len : mat.length = m := by simp [mat, extMat_def, m, gRest]
    have hmat_row : ∀ i : Fin m, (mat.getD i.1 []).length = m := fun i => by
      simp only [mat, extMat_def]
      rw [getD_eq_getElem _ (by simpa [m, gRest] using i.2), List.getElem_map]
      simp [m, gRest]
    have hmat_rep : ∀ i j : Fin m,
        PolyRep (T + 1) ((mat.getD i.1 []).getD j.1 []) (M i j) := by
      intro i j
      simp only [mat, extMat_def]
      have houter : ((List.range gRest.length).map fun r =>
          (List.range gRest.length).map fun c =>
            if r == c then
              polySum (T + 1) (polyOne (T + 1) ::
                ((List.range (activeVTypes B H uList).length).filter fun a =>
                  validVBool G f (gRest.getD r 0) ((activeVTypes B H uList).getD a [])).map fun a =>
                  polyMonomial (T + 1) (boundedPow (maxTypes B) (gRest.length + 1) a))
            else
              polySum (T + 1)
                (((List.range (activeETypes B H uList).length).filter fun p =>
                  let e := (activeETypes B H uList).getD p ([], [])
                  orientOddBool G f (gRest.getD r 0) (gRest.getD c 0) e.1 e.2).map fun p =>
                  polyMonomial (T + 1)
                    (boundedPow (maxTypes B) (gRest.length + 1)
                      ((activeVTypes B H uList).length + p)))).getD i.1 [] =
          (List.range gRest.length).map fun c =>
            if i.1 == c then
              polySum (T + 1) (polyOne (T + 1) ::
                ((List.range (activeVTypes B H uList).length).filter fun a =>
                  validVBool G f (gRest.getD i.1 0) ((activeVTypes B H uList).getD a [])).map
                  fun a => polyMonomial (T + 1) (boundedPow (maxTypes B) (gRest.length + 1) a))
            else
              polySum (T + 1)
                (((List.range (activeETypes B H uList).length).filter fun p =>
                  let e := (activeETypes B H uList).getD p ([], [])
                  orientOddBool G f (gRest.getD i.1 0) (gRest.getD c 0) e.1 e.2).map fun p =>
                  polyMonomial (T + 1)
                    (boundedPow (maxTypes B) (gRest.length + 1)
                      ((activeVTypes B H uList).length + p))) := by
        rw [getD_eq_getElem _ (by simpa [m, gRest] using i.2), List.getElem_map, List.getElem_range]
      rw [houter, getD_eq_getElem _ (by simpa [m, gRest] using j.2),
        List.getElem_map, List.getElem_range]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte, M, kroneckerMatrix_def]
        exact extMat_entry_diag_rep T m (maxTypes B) vTypes.length
          (fun a => validVBool G f (gRest.getD i.1 0) (vTypes.getD a []))
          (fun a => kroneckerValidV G.induced fEmb eRest i (Vtypes a))
          (hvalidV i) (by omega)
      · have hij_val : (i.1 == j.1) = false :=
          Bool.eq_false_iff.mpr fun h => hij (Fin.ext (beq_iff_eq.mp h))
        simp only [hij, hij_val, Bool.false_eq_true, ↓reduceIte, M, kroneckerMatrix_def]
        exact extMat_entry_offdiag_rep T m (maxTypes B) vTypes.length eTypes.length
          (fun p =>
            let e := eTypes.getD p ([], [])
            orientOddBool G f (gRest.getD i.1 0) (gRest.getD j.1 0) e.1 e.2)
          (fun p => Odd (kroneckerOrientCard U G.induced fEmb eRest i j (Etypes p)))
          (horient i j) (by omega)
    have hdet_rep : PolyRep (T + 1) (berkowitzDet (T + 1) mat) M.det :=
      berkowitzDet_getD_eq_det_coeff hmat_len hmat_row hmat_rep
    have hcoeff := hdet_rep T (Nat.lt_succ_self T)
    have hdet_ext := det_coeff_target_eq_ext_parity H.induced U
      (canonicalSplit_isSplittingSet B H.induced) G.induced fEmb eRest Vtypes Etypes
      (fun A hA => by obtain ⟨i, hi⟩ := hv_cov A hA; exact ⟨i, hi⟩)
      (fun p hp => by obtain ⟨i, hi⟩ := he_cov p hp; exact ⟨i, hi⟩)
      hfit
    rw [hT_eq]
    change (berkowitzDet (T + 1) mat).getD T false = _
    rw [hcoeff, hdet_ext]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have htwo : (2 : ZMod 2) = 0 := rfl
    rcases Nat.even_or_odd (Nat.card (ExtSub H.induced U fEmb)) with ⟨k, hk2⟩ | ⟨k, hk2⟩
    · have hnot : ¬Odd (Nat.card (ExtSub H.induced U fEmb)) := by rintro ⟨n, hn⟩; omega
      have hz : ((Nat.card (ExtSub H.induced U fEmb) : ℕ) : ZMod 2) = 0 := by
        rw [hk2, ZMod.natCast_eq_zero_iff]; exact ⟨k, by omega⟩
      rw [hz]
      exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hnot⟩
    · have hodd : Odd (Nat.card (ExtSub H.induced U fEmb)) := ⟨k, hk2⟩
      have h1 : ((Nat.card (ExtSub H.induced U fEmb) : ℕ) : ZMod 2) = 1 := by
        rw [hk2]; push_cast; simp [htwo]
      rw [h1]
      exact ⟨fun _ => hodd, fun _ => rfl⟩

end ExtParitySemantics

/-! ### 2. Main Semantic Correctness and Complexity Membership (`P` and `FPT`) -/

section MainTheorems

private def autCoreSymm {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {U : Finset V} (τ : AutCore H U) : AutCore H U :=
  ⟨τ.1.symm,
    fun A => by
      have hcancel : (A.map τ.1.symm.toEquiv.toEmbedding).map τ.1.toEquiv.toEmbedding = A := by
        ext u
        simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          rwa [τ.1.apply_symm_apply]
        · intro hu
          exact ⟨τ.1.symm u, ⟨u, hu, rfl⟩, τ.1.apply_symm_apply u⟩
      have h := τ.2.1 (A.map τ.1.symm.toEquiv.toEmbedding)
      rw [hcancel] at h
      exact h.symm,
    fun p => by
      have hcancel : ∀ A : Finset U,
          (A.map τ.1.symm.toEquiv.toEmbedding).map τ.1.toEquiv.toEmbedding = A := by
        intro A; ext u
        simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          rwa [τ.1.apply_symm_apply]
        · intro hu
          exact ⟨τ.1.symm u, ⟨u, hu, rfl⟩, τ.1.apply_symm_apply u⟩
      have hsym : Sym2.map (fun A => A.map τ.1.toEquiv.toEmbedding)
          (Sym2.map (fun A => A.map τ.1.symm.toEquiv.toEmbedding) p) = p := by
        induction p using Sym2.ind with
        | _ A₁ A₂ => rw [Sym2.map_mk, Sym2.map_mk, hcancel, hcancel]; rfl
      have h := τ.2.2 (Sym2.map (fun A => A.map τ.1.symm.toEquiv.toEmbedding) p)
      change matchingTypeCount H U (Sym2.map (fun A => A.map τ.1.toEquiv.toEmbedding)
          (Sym2.map (fun A => A.map τ.1.symm.toEquiv.toEmbedding) p)) =
        matchingTypeCount H U (Sym2.map (fun A => A.map τ.1.symm.toEquiv.toEmbedding) p) at h
      rw [hsym] at h
      exact h.symm⟩

/-- **Correctness of `decideMatchingSplitSub`**: for every pattern graph `H` with matching-split
number at most `B` and every host graph `G`, `decideMatchingSplitSub B ⟨H, G⟩ = true` iff
`#Sub(H → G)` is odd. -/
theorem decideMatchingSplitSub_eq_true_iff (B : ℕ) (x : SubInstance)
    (hB : HasMatchingSplitLe x.pattern.induced B) :
    decideMatchingSplitSub B x = true ↔ Odd (subgraphCount x.pattern.induced x.host.induced) := by
  classical
  let H := x.pattern
  let G := x.host
  let uList := canonicalSplitList B H
  let U := canonicalSplit B H.induced
  have : Finite (CoreEmb H.induced U G.induced) :=
    Finite.of_injective (fun f : CoreEmb H.induced U G.induced => (f.1 : U → _))
      (fun a b h => Subtype.ext (DFunLike.ext _ _ fun u => congrFun h u))
  have : Fintype (CoreEmb H.induced U G.induced) := Fintype.ofFinite _
  have : Finite (AutCore H.induced U) :=
    Finite.of_injective (fun τ : AutCore H.induced U => (τ.1 : U → U))
      (fun a b h => Subtype.ext (RelIso.ext fun u => congrFun h u))
  have : Fintype (AutCore H.induced U) := Fintype.ofFinite _
  have hk : uList.length ≤ splitBound B := by
    rw [length_canonicalSplitList_eq_card]
    exact canonicalSplit_card_le B H.induced hB
  have hdef : decideMatchingSplitSub B x = true ↔
      uList.length ≤ splitBound B ∧
      boolListXor (coreEmbReps B H G uList |>.map fun f => extParityList B H G uList f) = true := by
    simp [decideMatchingSplitSub_def, H, G, uList]
  rw [hdef]
  let repLists := coreEmbReps B H G uList
  have hrep_nod : repLists.Nodup := coreEmbReps_nodup B H G hk
  have hmem_rep : ∀ f ∈ repLists,
      ∃ fEmb : CoreEmb H.induced U G.induced,
        f = listOfCoreEmb B H G fEmb ∧
        ∀ τ : AutCore H.induced U,
          listNatLexLe (listOfCoreEmb B H G fEmb)
            (listOfCoreEmb B H G (coreEmbAct fEmb τ)) = true :=
    fun f hf => (mem_coreEmbReps_iff B H G hk f).mp hf
  let reps : Finset (CoreEmb H.induced U G.induced) :=
    Finset.univ.filter fun fEmb => listOfCoreEmb B H G fEmb ∈ repLists
  have hcover : ∀ f' : CoreEmb H.induced U G.induced,
      ∃ f ∈ reps, ∃ τ : AutCore H.induced U, f' = coreEmbAct f τ := by
    intro f'
    let orbit : Finset (AutCore H.induced U) := Finset.univ
    have hne : orbit.Nonempty :=
      ⟨⟨RelIso.refl _, fun A => by simp, fun p => by
        induction p using Sym2.ind with
        | _ A₁ A₂ => simp⟩, Finset.mem_univ _⟩
    have hexists_min : ∀ S : Finset (AutCore H.induced U), S.Nonempty →
        ∃ τ₀ ∈ S, ∀ τ ∈ S,
          listNatLexLe (listOfCoreEmb B H G (coreEmbAct f' τ₀))
            (listOfCoreEmb B H G (coreEmbAct f' τ)) = true := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a s _ ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨τ₀, hτ₀, hmin⟩ := ih hs
          rcases listNatLexLe_total
              ((listOfCoreEmb_length B H G _).trans (listOfCoreEmb_length B H G _).symm) with
            hle | hle
          · refine ⟨a, Finset.mem_insert_self a s, fun τ hτ => ?_⟩
            rcases Finset.mem_insert.mp hτ with rfl | hτs
            · exact listNatLexLe_refl _
            · exact listNatLexLe_trans
                ((listOfCoreEmb_length B H G _).trans (listOfCoreEmb_length B H G _).symm)
                ((listOfCoreEmb_length B H G _).trans (listOfCoreEmb_length B H G _).symm)
                hle (hmin τ hτs)
          · refine ⟨τ₀, Finset.mem_insert_of_mem hτ₀, fun τ hτ => ?_⟩
            rcases Finset.mem_insert.mp hτ with rfl | hτs
            · exact hle
            · exact hmin τ hτs
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun τ hτ => by
            rw [Finset.mem_singleton.mp hτ]; exact listNatLexLe_refl _⟩
    obtain ⟨τ₀, _, hτ₀_min⟩ := hexists_min orbit hne
    let f₀ := coreEmbAct f' τ₀
    have hf₀_mem : f₀ ∈ reps := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_coreEmbReps_iff B H G hk _).mpr ?_⟩
      refine ⟨f₀, rfl, fun τ => ?_⟩
      let τcomp : AutCore H.induced U :=
        ⟨τ.1.trans τ₀.1,
          fun A => by
            have h1 : A.map (τ.1.trans τ₀.1).toEquiv.toEmbedding =
                (A.map τ.1.toEquiv.toEmbedding).map τ₀.1.toEquiv.toEmbedding := by
              ext u
              simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
                RelIso.trans_apply]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ⟨τ.1 a, ⟨a, ha, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            rw [h1]
            exact (τ₀.2.1 _).trans (τ.2.1 A),
          fun p => by
            have h1 : Sym2.map (fun A => A.map (τ.1.trans τ₀.1).toEquiv.toEmbedding) p =
                Sym2.map (fun A => A.map τ₀.1.toEquiv.toEmbedding)
                  (Sym2.map (fun A => A.map τ.1.toEquiv.toEmbedding) p) := by
              induction p using Sym2.ind with
              | _ A₁ A₂ =>
                have hA : ∀ A : Finset U, A.map (τ.1.trans τ₀.1).toEquiv.toEmbedding =
                    (A.map τ.1.toEquiv.toEmbedding).map τ₀.1.toEquiv.toEmbedding := fun A => by
                  ext u
                  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
                    RelIso.trans_apply]
                  exact ⟨fun ⟨a, ha, h⟩ => ⟨τ.1 a, ⟨a, ha, rfl⟩, h⟩,
                    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩⟩
                rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, hA, hA]
            rw [h1]
            exact (τ₀.2.2 _).trans (τ.2.2 p)⟩
      have hact : coreEmbAct f₀ τ = coreEmbAct f' τcomp := by
        apply Subtype.ext; ext u; rfl
      rw [hact]
      exact hτ₀_min τcomp (Finset.mem_univ _)
    refine ⟨f₀, hf₀_mem, autCoreSymm τ₀, ?_⟩
    apply Subtype.ext; ext u
    change (f'.1 u).1 = (f'.1 (τ₀.1 (τ₀.1.symm u))).1
    rw [τ₀.1.apply_symm_apply]
  have huniq : ∀ f₁ ∈ reps, ∀ f₂ ∈ reps,
      (∃ τ : AutCore H.induced U, f₂ = coreEmbAct f₁ τ) → f₁ = f₂ := by
    rintro f₁ hf₁ f₂ hf₂ ⟨τ, rfl⟩
    have h1 := (mem_coreEmbReps_iff B H G hk _).mp (Finset.mem_filter.mp hf₁).2
    have h2 := (mem_coreEmbReps_iff B H G hk _).mp (Finset.mem_filter.mp hf₂).2
    obtain ⟨f₁', heq1, hmin1⟩ := h1
    obtain ⟨f₂', heq2, hmin2⟩ := h2
    have hf₁' : f₁ = f₁' := listOfCoreEmb_injective B H G heq1
    have hf₂' : coreEmbAct f₁ τ = f₂' := listOfCoreEmb_injective B H G heq2
    subst hf₁'
    rw [← hf₂'] at hmin2
    have hback : coreEmbAct (coreEmbAct f₁ τ) (autCoreSymm τ) = f₁ := by
      apply Subtype.ext; ext u
      change (f₁.1 (τ.1 (τ.1.symm u))).1 = (f₁.1 u).1
      rw [τ.1.apply_symm_apply]
    have hle1 : listNatLexLe (listOfCoreEmb B H G f₁)
        (listOfCoreEmb B H G (coreEmbAct f₁ τ)) = true := hmin1 τ
    have hle2 : listNatLexLe (listOfCoreEmb B H G (coreEmbAct f₁ τ))
        (listOfCoreEmb B H G f₁) = true := by
      simpa [hback] using hmin2 (autCoreSymm τ)
    exact listOfCoreEmb_injective B H G (listNatLexLe_antisymm
      ((listOfCoreEmb_length B H G _).trans (listOfCoreEmb_length B H G _).symm) hle1 hle2)
  have hsub := subgraphCount_eq_sum_ext B H.induced G.induced reps hcover huniq
  have htwo : (2 : ZMod 2) = 0 := rfl
  have hbij_sum :
      (repLists.map fun f =>
        if extParityList B H G uList f = true then (1 : ZMod 2) else 0).sum =
      ∑ fEmb ∈ reps, (Nat.card (ExtSub H.induced U fEmb) : ZMod 2) := by
    rw [← List.sum_toFinset _ hrep_nod]
    refine Finset.sum_bij (fun f hf => (hmem_rep f (List.mem_toFinset.mp hf)).choose) ?_ ?_ ?_ ?_
    · intro f hf
      have hf' := List.mem_toFinset.mp hf
      have hspec := (hmem_rep f hf').choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1 ▸ hf'⟩
    · intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := (hmem_rep f₁ (List.mem_toFinset.mp hf₁)).choose_spec.1
      have h2 := (hmem_rep f₂ (List.mem_toFinset.mp hf₂)).choose_spec.1
      rw [h1, h2, hEq]
    · intro fEmb hfEmb
      have hm := (Finset.mem_filter.mp hfEmb).2
      refine ⟨listOfCoreEmb B H G fEmb, List.mem_toFinset.mpr hm, ?_⟩
      exact listOfCoreEmb_injective B H G (hmem_rep _ hm).choose_spec.1.symm
    · intro f hf
      have hf' := List.mem_toFinset.mp hf
      have hf_eq : f = listOfCoreEmb B H G (hmem_rep f hf').choose :=
        (hmem_rep f hf').choose_spec.1
      conv_lhs => rw [hf_eq, extParityList_eq_decide_odd B H G hk]
      rcases Nat.even_or_odd (Nat.card (ExtSub H.induced U (hmem_rep f hf').choose)) with
          ⟨k, hk2⟩ | ⟨k, hk2⟩
      · have hnot : ¬Odd (Nat.card (ExtSub H.induced U (hmem_rep f hf').choose)) := by
          rintro ⟨n, hn⟩; omega
        have hz : ((Nat.card (ExtSub H.induced U (hmem_rep f hf').choose) : ℕ) : ZMod 2) = 0 := by
          rw [hk2, ZMod.natCast_eq_zero_iff]; exact ⟨k, by omega⟩
        rw [decide_eq_false hnot, ite_eq_right Bool.false_ne_true, hz]
      · have hodd : Odd (Nat.card (ExtSub H.induced U (hmem_rep f hf').choose)) := ⟨k, hk2⟩
        have h1 : ((Nat.card (ExtSub H.induced U (hmem_rep f hf').choose) : ℕ) : ZMod 2) = 1 := by
          rw [hk2]; push_cast; simp [htwo]
        rw [decide_eq_true hodd, ite_eq_left rfl, h1]
  have hxor_zmod := boolListXor_map_eq_sum_zmod repLists (fun f => extParityList B H G uList f)
  rw [hbij_sum, ← Nat.cast_sum, ← hsub] at hxor_zmod
  rcases Nat.even_or_odd (subgraphCount H.induced G.induced) with ⟨k, hk2⟩ | ⟨k, hk2⟩
  · have hnot : ¬Odd (subgraphCount H.induced G.induced) := by rintro ⟨n, hn⟩; omega
    have hz : ((subgraphCount H.induced G.induced : ℕ) : ZMod 2) = 0 := by
      rw [hk2, ZMod.natCast_eq_zero_iff]; exact ⟨k, by omega⟩
    rw [hz] at hxor_zmod
    have hbf : boolListXor (repLists.map fun f => extParityList B H G uList f) = false := by
      cases hb : boolListXor (repLists.map fun f => extParityList B H G uList f)
      · rfl
      · simp [hb] at hxor_zmod
    exact ⟨fun h => absurd (h.2.symm.trans hbf) (by decide), fun h => absurd h hnot⟩
  · have hodd : Odd (subgraphCount H.induced G.induced) := ⟨k, hk2⟩
    have h1 : ((subgraphCount H.induced G.induced : ℕ) : ZMod 2) = 1 := by
      rw [hk2]; push_cast; simp [htwo]
    rw [h1] at hxor_zmod
    have hbt : boolListXor (repLists.map fun f => extParityList B H G uList f) = true := by
      cases hb : boolListXor (repLists.map fun f => extParityList B H G uList f)
      · simp [hb] at hxor_zmod
      · rfl
    exact ⟨fun _ => hodd, fun _ => ⟨hk, hbt⟩⟩

/-- **Polynomial-Time Algorithm for Matching-Splittable Classes** (Section 1 / Theorem 1 & 2,
tractability half): if `ℋ` is matching-splittable, then `⊕Sub(ℋ)` is in `P`. -/
theorem isMatchingSplittable_mem_P {ℋ : Set Graph} (hℋ : IsMatchingSplittable ℋ) :
    ParitySub ℋ ∈ P (encSubInstanceOn ℋ) := by
  obtain ⟨B, hB⟩ := hℋ
  rw [mem_P]
  refine ⟨fun x => decideMatchingSplitSub B x.1, ?_, fun x => ?_⟩
  · exact (computableInPolyTime_decideMatchingSplitSub B).comp
      (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl)
  · exact (decideMatchingSplitSub_eq_true_iff B x.1 (hB x.1.pattern x.2)).symm

/-- **Fixed-Parameter Tractability for Matching-Splittable Classes**: every matching-splittable
class `ℋ` satisfies `⊕Sub(ℋ) ∈ FPT`. -/
theorem isMatchingSplittable_mem_FPT {ℋ : Set Graph} (hℋ : IsMatchingSplittable ℋ) :
    ParitySub ℋ ∈ FPT (encSubInstanceOn ℋ) (paramSub ℋ) :=
  P_subset_FPT (isMatchingSplittable_mem_P hℋ)

end MainTheorems

end Papers.arxiv_2301_01696
