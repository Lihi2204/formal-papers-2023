module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.BDDTreedepthSwitch

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# Section 5 Foundation: Forward Correctness of `cliqueToBDD` (`BDDTreedepthForward`)

This module proves the forward direction of `cliqueToBDDGraphRaw`: an `m`-clique index map yields
a valid \textsc{BDD} deletion set of size `cliqueToBDDBudget m n dirEdges.length`.

## Main results

* `Papers.«arxiv-2308.00501».cliqueToBDDGraphRaw_forward`
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph

/-- Forward correctness in the nontrivial regime (`2 ≤ m ≤ n`, `1 ≤ dirEdges.length`). -/
theorem cliqueToBDDGraphRaw_forward {m n : ℕ} {dirEdges : List (ℕ × ℕ)}
    (hm : 2 ≤ m) (hmn : m ≤ n)
    (f : ℕ → ℕ) (hf_lt : ∀ a < m, f a < n)
    (hf_edge : ∀ a b, a < b → b < m → (f a, f b) ∈ dirEdges) :
    HasBDDSolution (cliqueToBDDGraphRaw m n dirEdges).induced
      (bddR m n dirEdges) (cliqueToBDDBudget m n dirEdges.length) := by
  classical
  rw [hasBDDSolution_induced_iff_nat]
  let H := cliqueToBDDGraphRaw m n dirEdges
  let r := bddR m n dirEdges
  let wV := vSwWidth m n
  let wE := eSwWidth n
  let E := dirEdges.length
  have hr3 : 3 ≤ r := by rw [show r = bddR m n dirEdges from rfl, bddR_eq]; omega
  let eSel : ℕ → ℕ → ℕ := fun a b =>
    if h : a < b ∧ b < m then (List.mem_iff_getElem.mp (hf_edge a b h.1 h.2)).choose else 0
  have heSel_spec : ∀ a b, a < b → b < m →
      ∃ hlt : eSel a b < E, dirEdges[eSel a b]'hlt = (f a, f b) := by
    intro a b hab hb
    simp only [eSel, hab, hb, and_self, ↓reduceDIte]
    exact (List.mem_iff_getElem.mp (hf_edge a b hab hb)).choose_spec
  let swLeft : ℕ → ℕ → Finset ℕ := fun sw W =>
    insert (swHubC' sw) ((Finset.range W).image (swPortP sw))
  let swRight : ℕ → ℕ → Finset ℕ := fun sw W =>
    insert (swHubC sw) ((Finset.range W).image (swPortQ sw))
  have hswLeft_card : ∀ sw W, (swLeft sw W).card = W + 1 := fun sw W => by
    have hnot : swHubC' sw ∉ (Finset.range W).image (swPortP sw) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists]
      rintro j ⟨_, h⟩
      rw [swPortP_eq, swHubC'_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_range]
    · intro j₁ j₂ h
      rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h
      exact h.2.2
  have hswRight_card : ∀ sw W, (swRight sw W).card = W + 1 := fun sw W => by
    have hnot : swHubC sw ∉ (Finset.range W).image (swPortQ sw) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists]
      rintro j ⟨_, h⟩
      rw [swPortQ_eq, swHubC_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · rw [Finset.card_range]
    · intro j₁ j₂ h
      rw [swPortQ_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h
      exact h.2.2
  have hswLeft_sub : ∀ sw W, swLeft sw W ⊆ (switchVerts sw W r).toFinset := fun sw W v hv => by
    simp only [swLeft, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hv
    simp only [List.mem_toFinset, switchVerts_eq, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range]
    rcases hv with rfl | ⟨j, hj, rfl⟩
    · left; left; left; right; left; rfl
    · right; exact ⟨j, hj, Or.inl (Or.inr (Or.inl rfl))⟩
  have hswRight_sub : ∀ sw W, swRight sw W ⊆ (switchVerts sw W r).toFinset := fun sw W v hv => by
    simp only [swRight, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hv
    simp only [List.mem_toFinset, switchVerts_eq, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range]
    rcases hv with rfl | ⟨j, hj, rfl⟩
    · left; left; left; left; rfl
    · right; exact ⟨j, hj, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
  let sV : ℕ × ℕ → Finset ℕ := fun av =>
    if av.2 = f av.1 then swLeft (vSwId av.1 av.2) wV else swRight (vSwId av.1 av.2) wV
  let sE : (ℕ × ℕ) × ℕ → Finset ℕ := fun pe =>
    if pe.2 = eSel pe.1.1 pe.1.2 then swLeft (eSwId pe.1.1 pe.1.2 pe.2) wE
    else swRight (eSwId pe.1.1 pe.1.2 pe.2) wE
  let domV : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range n
  let domE : Finset ((ℕ × ℕ) × ℕ) := (modPairsLt m).toFinset ×ˢ Finset.range E
  let SV : Finset ℕ := domV.biUnion sV
  let SE : Finset ℕ := domE.biUnion sE
  let S : Finset ℕ := SV ∪ SE
  have hsV_sub : ∀ av ∈ domV, sV av ⊆ (switchVerts (vSwId av.1 av.2) wV r).toFinset := by
    intro av _; dsimp only [sV]; split_ifs <;> [exact hswLeft_sub _ _; exact hswRight_sub _ _]
  have hsE_sub : ∀ pe ∈ domE, sE pe ⊆ (switchVerts (eSwId pe.1.1 pe.1.2 pe.2) wE r).toFinset := by
    intro pe _; dsimp only [sE]; split_ifs <;> [exact hswLeft_sub _ _; exact hswRight_sub _ _]
  have hSV_card : SV.card = m * n * (wV + 1) := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ av ∈ domV, (sV av).card = ∑ _av ∈ domV, (wV + 1) :=
        Finset.sum_congr rfl fun av _ => by
          dsimp only [sV]; split_ifs <;> [exact hswLeft_card _ _; exact hswRight_card _ _]
      rw [hsum, Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
        smul_eq_mul]
    · intro x hx y hy hne
      refine (disjoint_switchVerts_of_ne ?_).mono (hsV_sub x hx) (hsV_sub y hy)
      intro h; exact hne (Prod.ext (vSwId_inj h).1 (vSwId_inj h).2)
  have hSE_card : SE.card = (modPairsLt m).length * E * (wE + 1) := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ pe ∈ domE, (sE pe).card = ∑ _pe ∈ domE, (wE + 1) :=
        Finset.sum_congr rfl fun pe _ => by
          dsimp only [sE]; split_ifs <;> [exact hswLeft_card _ _; exact hswRight_card _ _]
      rw [hsum, Finset.sum_const, Finset.card_product,
        List.toFinset_card_of_nodup (nodup_modPairsLt m), Finset.card_range, smul_eq_mul]
    · intro x hx y hy hne
      refine (disjoint_switchVerts_of_ne ?_).mono (hsE_sub x hx) (hsE_sub y hy)
      intro h; have hi := eSwId_inj h; exact hne (Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2)
  have hdisj_VE : Disjoint SV SE := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨av, hav, h1⟩ := Finset.mem_biUnion.mp hu1
    obtain ⟨pe, hpe, h2⟩ := Finset.mem_biUnion.mp hu2
    exact Finset.disjoint_left.mp
      (disjoint_switchVerts_of_ne (vSwId_ne_eSwId av.1 av.2 pe.1.1 pe.1.2 pe.2))
      (hsV_sub av hav h1) (hsE_sub pe hpe h2)
  have hS_card : S.card ≤ cliqueToBDDBudget m n E := by
    rw [show S = SV ∪ SE from rfl, Finset.card_union_of_disjoint hdisj_VE, hSV_card, hSE_card,
      cliqueToBDDBudget_eq]
  have hS_sub : ∀ v ∈ S, v ∈ H.vertices := by
    intro v hv
    rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq]
    simp only [List.mem_append]
    rcases Finset.mem_union.mp hv with hvV | hvE
    · left; right
      obtain ⟨av, hav, h1⟩ := Finset.mem_biUnion.mp hvV
      have hav' := Finset.mem_product.mp hav
      simp only [List.mem_flatMap, List.mem_range]
      exact ⟨av.1, Finset.mem_range.mp hav'.1, av.2, Finset.mem_range.mp hav'.2,
        List.mem_toFinset.mp (hsV_sub av hav h1)⟩
    · right
      obtain ⟨pe, hpe, h1⟩ := Finset.mem_biUnion.mp hvE
      have hpe' := Finset.mem_product.mp hpe
      simp only [List.mem_flatMap, List.mem_range]
      exact ⟨pe.1, List.mem_toFinset.mp hpe'.1, pe.2, Finset.mem_range.mp hpe'.2,
        List.mem_toFinset.mp (hsE_sub pe hpe h1)⟩
  have hP_vS : ∀ a < m, ∀ j < wV, swPortP (vSwId a (f a)) j ∈ S := fun a ha j hj => by
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(a, f a), ?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr (hf_lt a ha)⟩
    · simp only [sV, ↓reduceIte, swLeft, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨j, hj, rfl⟩
  have hQ_vS : ∀ a < m, ∀ v < n, v ≠ f a → ∀ j < wV, swPortQ (vSwId a v) j ∈ S :=
    fun a ha v hv hne j hj => by
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(a, v), ?_, ?_⟩)
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hv⟩
      · simp only [sV, hne, ↓reduceIte, swRight, Finset.mem_insert, Finset.mem_image,
          Finset.mem_range]
        exact Or.inr ⟨j, hj, rfl⟩
  have hP_eS : ∀ a b, a < b → b < m → ∀ j < wE, swPortP (eSwId a b (eSel a b)) j ∈ S :=
    fun a b hab hb j hj => by
      obtain ⟨hlt, _⟩ := heSel_spec a b hab hb
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨((a, b), eSel a b), ?_, ?_⟩)
      · exact Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr (mem_modPairsLt_iff.mpr ⟨hab, hb⟩), Finset.mem_range.mpr hlt⟩
      · simp only [sE, ↓reduceIte, swLeft, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨j, hj, rfl⟩
  have hQ_eS : ∀ a b, a < b → b < m → ∀ eIdx < E, eIdx ≠ eSel a b → ∀ j < wE,
      swPortQ (eSwId a b eIdx) j ∈ S := fun a b hab hb eIdx heIdx hne j hj => by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨((a, b), eIdx), ?_, ?_⟩)
    · exact Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr (mem_modPairsLt_iff.mpr ⟨hab, hb⟩), Finset.mem_range.mpr heIdx⟩
    · simp only [sE, hne, ↓reduceIte, swRight, Finset.mem_insert, Finset.mem_image,
        Finset.mem_range]
      exact Or.inr ⟨j, hj, rfl⟩
  -- Degree check for any vertex inside a switch `sw` of width `W`.
  have hsw_deg : ∀ {sw W u : ℕ},
      ((∃ a v, sw = vSwId a v ∧ W = wV) ∨ (∃ a b e, sw = eSwId a b e ∧ W = wE)) →
      u ∈ switchVerts sw W r → u ∉ S → (swLeft sw W ⊆ S ∨ swRight sw W ⊆ S) →
      (nbrSet H u \ S).card ≤ r := by
    intro sw W u hW hu huS hLR
    have hu_sw := mem_switchVerts_sw hu
    rw [switchVerts_eq] at hu
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatMap, List.mem_range] at hu
    rcases hu with (((rfl | rfl) | ⟨ℓ, _, rfl⟩) | ⟨ℓ, _, rfl⟩) |
      ⟨j, hj, (rfl | rfl | rfl) | ⟨ℓ, _, rfl⟩⟩
    · -- `swHubC sw`: must be LEFT (`swLeft sw W ⊆ S`), so all `swPortP sw j ∈ S`.
      have hLeft : swLeft sw W ⊆ S := by
        rcases hLR with hL | hR
        · exact hL
        · exact (huS (hR (Finset.mem_insert_self _ _))).elim
      have hsub : nbrSet H (swHubC sw) \ S ⊆ (Finset.range r).image (swLeafC sw) := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · have hse := (switch_edge_classify hW hed).1 hu_sw.1 hu_sw.2
          rw [switchEdges_eq] at hse
          simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false, Prod.mk.injEq] at hse
          rcases hse with (⟨ℓ', hℓ', _, rfl⟩ | ⟨_, _, hx, _⟩) |
            ⟨j', hj', (⟨_, rfl⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) | ⟨_, _, hx, _⟩⟩
          · exact Finset.mem_image.mpr ⟨ℓ', Finset.mem_range.mpr hℓ', rfl⟩
          · rw [swHubC'_eq, swHubC_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · exact (hy.2 (hLeft (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr hj', rfl⟩)))).elim
          · rw [swHubC'_eq, swHubC_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swCenter_eq, swHubC_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swCenter_eq, swHubC_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swCenter_eq, swHubC_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
        · exfalso
          have h2 := (edge_mod_ten_cliqueToBDDGraphRaw hed).2
          rw [swHubC_eq, tdVid_mod_ten (by omega)] at h2; omega
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · -- `swHubC' sw`: must be RIGHT (`swRight sw W ⊆ S`), so all `swPortQ sw j ∈ S`.
      have hRight : swRight sw W ⊆ S := by
        rcases hLR with hL | hR
        · exact (huS (hL (Finset.mem_insert_self _ _))).elim
        · exact hR
      have hsub : nbrSet H (swHubC' sw) \ S ⊆ (Finset.range r).image (swLeafC' sw) := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · have hse := (switch_edge_classify hW hed).1 hu_sw.1 hu_sw.2
          rw [switchEdges_eq] at hse
          simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false, Prod.mk.injEq] at hse
          rcases hse with (⟨_, _, hx, _⟩ | ⟨ℓ', hℓ', _, rfl⟩) |
            ⟨j', hj', (⟨hx, _⟩ | ⟨_, rfl⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) | ⟨_, _, hx, _⟩⟩
          · rw [swHubC_eq, swHubC'_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · exact Finset.mem_image.mpr ⟨ℓ', Finset.mem_range.mpr hℓ', rfl⟩
          · rw [swHubC_eq, swHubC'_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · exact (hy.2 (hRight (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr hj', rfl⟩)))).elim
          · rw [swCenter_eq, swHubC'_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swCenter_eq, swHubC'_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swCenter_eq, swHubC'_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
        · exfalso
          have h2 := (edge_mod_ten_cliqueToBDDGraphRaw hed).2
          rw [swHubC'_eq, tdVid_mod_ten (by omega)] at h2; omega
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · -- `swLeafC sw ℓ`: degree ≤ 1 ≤ r.
      have hsub : nbrSet H (swLeafC sw ℓ) \ S ⊆ {swHubC sw} := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · exfalso
          have h1 := (edge_mod_ten_cliqueToBDDGraphRaw hed).1
          rw [swLeafC_eq, tdVid_mod_ten (by omega)] at h1; omega
        · rcases (switch_edge_classify hW hed).2 hu_sw.1 hu_sw.2 with hSM | hse
          · exfalso
            have h2 := (swModEdges_mod_ten hSM).2
            rw [swLeafC_eq, tdVid_mod_ten (by omega)] at h2; omega
          · rw [switchEdges_eq] at hse
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hse
            rcases hse with (⟨_, _, rfl, _⟩ | ⟨_, _, _, hy'⟩) |
              ⟨_, _, (⟨_, hy'⟩ | ⟨_, hy'⟩ | ⟨_, hy'⟩ | ⟨_, hy'⟩) | ⟨_, _, _, hy'⟩⟩
            · exact Finset.mem_singleton_self _
            all_goals
              simp only [swLeafC_eq, swLeafC'_eq, swPortP_eq, swPortQ_eq, swLeafU_eq] at hy';
              rw [tdVid_eq_iff (by omega) (by omega)] at hy'; omega
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    · -- `swLeafC' sw ℓ`: degree ≤ 1 ≤ r.
      have hsub : nbrSet H (swLeafC' sw ℓ) \ S ⊆ {swHubC' sw} := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · exfalso
          have h1 := (edge_mod_ten_cliqueToBDDGraphRaw hed).1
          rw [swLeafC'_eq, tdVid_mod_ten (by omega)] at h1; omega
        · rcases (switch_edge_classify hW hed).2 hu_sw.1 hu_sw.2 with hSM | hse
          · exfalso
            have h2 := (swModEdges_mod_ten hSM).2
            rw [swLeafC'_eq, tdVid_mod_ten (by omega)] at h2; omega
          · rw [switchEdges_eq] at hse
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hse
            rcases hse with (⟨_, _, _, hy'⟩ | ⟨_, _, rfl, _⟩) |
              ⟨_, _, (⟨_, hy'⟩ | ⟨_, hy'⟩ | ⟨_, hy'⟩ | ⟨_, hy'⟩) | ⟨_, _, _, hy'⟩⟩
            · rw [swLeafC_eq, swLeafC'_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · exact Finset.mem_singleton_self _
            all_goals
              simp only [swLeafC'_eq, swPortP_eq, swPortQ_eq, swLeafU_eq] at hy';
              rw [tdVid_eq_iff (by omega) (by omega)] at hy'; omega
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    · -- `swCenter sw j`: one of `swPortP`/`swPortQ` is in `S`, leaving `≤ 1 + (r - 1) = r`.
      let keptPort : ℕ := if swPortP sw j ∈ S then swPortQ sw j else swPortP sw j
      have hother : swPortP sw j ∈ S ∨ swPortQ sw j ∈ S := by
        rcases hLR with hL | hR
        · exact Or.inl (hL (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))
        · exact Or.inr (hR (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))
      have hsub : nbrSet H (swCenter sw j) \ S ⊆
          insert keptPort ((Finset.range (r - 1)).image (swLeafU sw j)) := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · have hse := (switch_edge_classify hW hed).1 hu_sw.1 hu_sw.2
          rw [switchEdges_eq] at hse
          simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false, Prod.mk.injEq] at hse
          rcases hse with (⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩) |
            ⟨j', _, (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩) | ⟨ℓ', hℓ', hx, rfl⟩⟩
          · rw [swHubC_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swHubC'_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swHubC_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swHubC'_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx; omega
          · rw [swCenter_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx
            have hj' : j' = j := hx.2.2.symm
            subst hj'
            simp only [keptPort, Finset.mem_insert]
            by_cases hP : swPortP sw j' ∈ S
            · exact (hy.2 hP).elim
            · left; simp [hP]
          · rw [swCenter_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx
            have hj' : j' = j := hx.2.2.symm
            subst hj'
            simp only [keptPort, Finset.mem_insert]
            by_cases hP : swPortP sw j' ∈ S
            · left; simp [hP]
            · rcases hother with hP' | hQ'
              · exact (hP hP').elim
              · exact (hy.2 hQ').elim
          · rw [swCenter_eq, swCenter_eq, tdVid_eq_iff (by omega) (by omega)] at hx
            have hj' : j' = j := hx.2.2
            subst hj'
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨ℓ', Finset.mem_range.mpr hℓ', rfl⟩)
        · exfalso
          have h2 := (edge_mod_ten_cliqueToBDDGraphRaw hed).2
          rw [swCenter_eq, tdVid_mod_ten (by omega)] at h2; omega
      have hcard : (insert keptPort ((Finset.range (r - 1)).image (swLeafU sw j))).card ≤ r := by
        have h1 := Finset.card_insert_le keptPort ((Finset.range (r - 1)).image (swLeafU sw j))
        have h2 : ((Finset.range (r - 1)).image (swLeafU sw j)).card ≤ r - 1 :=
          Finset.card_image_le.trans (by simp)
        omega
      exact (Finset.card_le_card hsub).trans hcard
    · -- `swPortP sw j`: at most 3 neighbors (`swHubC`, `swCenter`, and at most 1 modulator).
      let modNbr : Finset ℕ :=
        (((swModEdges m n dirEdges).filter (fun e => e.2 == swPortP sw j)).map Prod.fst).toFinset
      have hmod_le : modNbr.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        simp only [modNbr, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at ha hb
        obtain ⟨e₁, ⟨he₁, hs₁⟩, rfl⟩ := ha
        obtain ⟨e₂, ⟨he₂, hs₂⟩, rfl⟩ := hb
        have := eq_of_nodup_map_snd (nodup_swModEdges_snd m n dirEdges) he₁ he₂ (hs₁.trans hs₂.symm)
        exact congrArg Prod.fst this
      have hsub : nbrSet H (swPortP sw j) \ S ⊆
          insert (swHubC sw) (insert (swCenter sw j) modNbr) := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · exfalso
          have h1 := (edge_mod_ten_cliqueToBDDGraphRaw hed).1
          rw [swPortP_eq, tdVid_mod_ten (by omega)] at h1; omega
        · rcases (switch_edge_classify hW hed).2 hu_sw.1 hu_sw.2 with hSM | hse
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            simp only [modNbr, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
            exact ⟨(y, swPortP sw j), ⟨hSM, rfl⟩, rfl⟩
          · rw [switchEdges_eq] at hse
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hse
            rcases hse with (⟨_, _, _, hy'⟩ | ⟨_, _, _, hy'⟩) |
              ⟨j', _, (⟨rfl, hy'⟩ | ⟨_, hy'⟩ | ⟨rfl, hy'⟩ | ⟨_, hy'⟩) | ⟨_, _, _, hy'⟩⟩
            · rw [swLeafC_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swLeafC'_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · exact Finset.mem_insert_self _ _
            · rw [swPortQ_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy'
              have hj' : j' = j := hy'.2.2.symm
              subst hj'; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rw [swPortQ_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swLeafU_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
      have hcard := (Finset.card_insert_le (swHubC sw) (insert (swCenter sw j) modNbr)).trans
        (Nat.add_le_add_right (Finset.card_insert_le (swCenter sw j) modNbr) 1)
      have := Finset.card_le_card hsub
      omega
    · -- `swPortQ sw j`: symmetric, at most 3 neighbors ≤ r.
      let modNbr : Finset ℕ :=
        (((swModEdges m n dirEdges).filter (fun e => e.2 == swPortQ sw j)).map Prod.fst).toFinset
      have hmod_le : modNbr.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        simp only [modNbr, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at ha hb
        obtain ⟨e₁, ⟨he₁, hs₁⟩, rfl⟩ := ha
        obtain ⟨e₂, ⟨he₂, hs₂⟩, rfl⟩ := hb
        have := eq_of_nodup_map_snd (nodup_swModEdges_snd m n dirEdges) he₁ he₂ (hs₁.trans hs₂.symm)
        exact congrArg Prod.fst this
      have hsub : nbrSet H (swPortQ sw j) \ S ⊆
          insert (swHubC' sw) (insert (swCenter sw j) modNbr) := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · exfalso
          have h1 := (edge_mod_ten_cliqueToBDDGraphRaw hed).1
          rw [swPortQ_eq, tdVid_mod_ten (by omega)] at h1; omega
        · rcases (switch_edge_classify hW hed).2 hu_sw.1 hu_sw.2 with hSM | hse
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            simp only [modNbr, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
            exact ⟨(y, swPortQ sw j), ⟨hSM, rfl⟩, rfl⟩
          · rw [switchEdges_eq] at hse
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hse
            rcases hse with (⟨_, _, _, hy'⟩ | ⟨_, _, _, hy'⟩) |
              ⟨j', _, (⟨_, hy'⟩ | ⟨rfl, hy'⟩ | ⟨_, hy'⟩ | ⟨rfl, hy'⟩) | ⟨_, _, _, hy'⟩⟩
            · rw [swLeafC_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swLeafC'_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · exact Finset.mem_insert_self _ _
            · rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortQ_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy'
              have hj' : j' = j := hy'.2.2.symm
              subst hj'; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rw [swLeafU_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
      have hcard := (Finset.card_insert_le (swHubC' sw) (insert (swCenter sw j) modNbr)).trans
        (Nat.add_le_add_right (Finset.card_insert_le (swCenter sw j) modNbr) 1)
      have := Finset.card_le_card hsub
      omega
    · -- `swLeafU sw j ℓ`: degree ≤ 1 ≤ r.
      have hsub : nbrSet H (swLeafU sw j ℓ) \ S ⊆ {swCenter sw j} := by
        intro y hy
        rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
        rcases hy.1.2.2 with hed | hed
        · exfalso
          have h1 := (edge_mod_ten_cliqueToBDDGraphRaw hed).1
          rw [swLeafU_eq, tdVid_mod_ten (by omega)] at h1; omega
        · rcases (switch_edge_classify hW hed).2 hu_sw.1 hu_sw.2 with hSM | hse
          · exfalso
            have h2 := (swModEdges_mod_ten hSM).2
            rw [swLeafU_eq, tdVid_mod_ten (by omega)] at h2; omega
          · rw [switchEdges_eq] at hse
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hse
            rcases hse with (⟨_, _, _, hy'⟩ | ⟨_, _, _, hy'⟩) |
              ⟨j', _, (⟨_, hy'⟩ | ⟨_, hy'⟩ | ⟨_, hy'⟩ | ⟨_, hy'⟩) | ⟨ℓ', _, rfl, hy'⟩⟩
            · rw [swLeafC_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swLeafC'_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortP_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortQ_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortP_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swPortQ_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega)] at hy'; omega
            · rw [swLeafU_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega),
                Nat.pair_eq_pair] at hy'
              rw [hy'.2.2.1]; exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp; omega)
  -- Helper: check remaining degree of modulator vertex `mc = modVert tag a b` by exhibiting a
  -- Finset `K ⊆ nbrSet H mc ∩ S` of cardinality `modNeed n E tag`.
  have hmod_deg_of : ∀ {tag a b : ℕ} (hs : (tag, a, b) ∈ modVertSpecs m) (K : Finset ℕ),
      (∀ u ∈ K, (modVert tag a b, u) ∈ swModEdges m n dirEdges ∧ u ∈ S) →
      modNeed n E tag ≤ K.card →
      (nbrSet H (modVert tag a b) \ S).card ≤ r := by
    intro tag a b hs K hK hKcard
    have hinfo := nbrSet_modVert (m := m) (n := n) (dirEdges := dirEdges) hs
    have hKsub : K ⊆ nbrSet H (modVert tag a b) ∩ S := by
      intro u hu
      obtain ⟨he, huS⟩ := hK u hu
      refine Finset.mem_inter.mpr ⟨?_, huS⟩
      rw [hinfo.1, Finset.mem_union]
      left
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨(modVert tag a b, u), ⟨he, rfl⟩, rfl⟩
    have h1 := Finset.card_sdiff_add_card_inter (nbrSet H (modVert tag a b)) S
    have h2 := Finset.card_le_card hKsub
    have h3 := hinfo.2.2.2.2
    dsimp only [H, r, E] at h1 h2 h3 hKcard ⊢
    omega
  -- Verify `IsBDDSolNat H r (cliqueToBDDBudget m n E) S`.
  refine ⟨S, isBDDSolNat_iff.mpr ⟨hS_card, hS_sub, fun u hu huS => ?_⟩⟩
  rw [cliqueToBDDGraphRaw_eq] at hu
  simp only [List.mem_append] at hu
  rcases hu with ((hM | hML) | hVV) | hEV
  · -- Modulator vertex `u = modVert tag a b`.
    rw [modVerts_eq, List.mem_map] at hM
    obtain ⟨⟨tag, a', b'⟩, hs, rfl⟩ := hM
    have hs' := hs
    rw [modVertSpecs_eq, List.mem_append] at hs'
    rcases hs' with hVspec | hEspec
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hVspec
      obtain ⟨a0, ha', ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := hVspec
      · -- `tag = 0`: `swPortP (vSwId a' (f a')) 0` is in `S` and adjacent to `modVert 0 a' 0`.
        refine hmod_deg_of hs {swPortP (vSwId a' (f a')) 0} ?_ (by simp [modNeed_eq])
        intro w hw
        rw [Finset.mem_singleton.mp hw]
        refine ⟨?_, hP_vS a' ha' 0 (by rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]; omega)⟩
        rw [swModEdges_eq, List.mem_append]; left
        simp only [List.mem_flatMap, List.mem_range]
        exact ⟨a', ha', f a', hf_lt a' ha', by simp [vSwModEdges_eq]⟩
      · -- `tag = 1`: all `v ∈ (range n).erase (f a')` contribute `swPortQ (vSwId a' v) 0 ∈ S`.
        let K := ((Finset.range n).erase (f a')).image (fun v => swPortQ (vSwId a' v) 0)
        refine hmod_deg_of hs K ?_ ?_
        · intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          have hvne := (Finset.mem_erase.mp hv).1
          have hvlt := Finset.mem_range.mp (Finset.mem_erase.mp hv).2
          refine ⟨?_, hQ_vS a' ha' v hvlt hvne 0
            (by rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]; omega)⟩
          rw [swModEdges_eq, List.mem_append]; left
          simp only [List.mem_flatMap, List.mem_range]
          exact ⟨a', ha', v, hvlt, by simp [vSwModEdges_eq]⟩
        · rw [Finset.card_image_of_injective,
            Finset.card_erase_of_mem (Finset.mem_range.mpr (hf_lt a' ha')), Finset.card_range]
          · simp [modNeed_eq]
          · intro v₁ v₂ h
            dsimp only at h
            rw [swPortQ_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h
            exact (vSwId_inj h.2.1).2
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hEspec
      obtain ⟨⟨a0, b0⟩, hp, hcase⟩ := hEspec
      have ha0 : a0 = a' := by
        rcases hcase with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ |
          ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> exact h1.symm
      have hb0 : b0 = b' := by
        rcases hcase with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ |
          ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> exact h2.symm
      subst a0; subst b0
      obtain ⟨hab, hb⟩ := mem_modPairsLt_iff.mp hp
      have ha' : a' < m := by omega
      obtain ⟨helt, heget⟩ := heSel_spec a' b' hab hb
      have hzip : ((f a', f b'), eSel a' b') ∈ dirEdges.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨eSel a' b', by simpa using helt, by simp [heget]⟩
      rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
          ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · -- `tag = 2`: `swPortP (eSwId a' b' (eSel a' b')) 0`.
        refine hmod_deg_of hs {swPortP (eSwId a' b' (eSel a' b')) 0} ?_ (by simp [modNeed_eq])
        intro w hw
        rw [Finset.mem_singleton.mp hw]
        refine ⟨?_, hP_eS a' b' hab hb 0
          (by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega)⟩
        rw [swModEdges_eq, List.mem_append]; right
        simp only [List.mem_flatMap]
        exact ⟨(a', b'), hp, ((f a', f b'), eSel a' b'), hzip, by simp [eSwModEdges_eq]⟩
      · -- `tag = 3`: all `eIdx ∈ (range E).erase (eSel a' b')` contribute `swPortQ ... 0 ∈ S`.
        let K := ((Finset.range E).erase (eSel a' b')).image
          (fun eIdx => swPortQ (eSwId a' b' eIdx) 0)
        refine hmod_deg_of hs K ?_ ?_
        · intro w hw
          obtain ⟨eIdx, heIdx, rfl⟩ := Finset.mem_image.mp hw
          have hne := (Finset.mem_erase.mp heIdx).1
          have hlt := Finset.mem_range.mp (Finset.mem_erase.mp heIdx).2
          refine ⟨?_, hQ_eS a' b' hab hb eIdx hlt hne 0
            (by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega)⟩
          rw [swModEdges_eq, List.mem_append]; right
          simp only [List.mem_flatMap]
          have hzi : (dirEdges[eIdx], eIdx) ∈ dirEdges.zipIdx := by
            rw [List.mem_iff_getElem]; exact ⟨eIdx, by simpa using hlt, by simp⟩
          exact ⟨(a', b'), hp, (dirEdges[eIdx], eIdx), hzi, by simp [eSwModEdges_eq]⟩
        · rw [Finset.card_image_of_injective,
            Finset.card_erase_of_mem (Finset.mem_range.mpr helt), Finset.card_range]
          · simp [modNeed_eq]
          · intro e₁ e₂ h
            dsimp only at h
            rw [swPortQ_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h
            exact (eSwId_inj h.2.1).2.2
      · -- `tag = 4`: `n - 1 - f a'` ports from `vSw` + `f a'` ports from `eSw`.
        let rk := b' - 1
        let K₁ := (Finset.range (n - 1 - f a')).image
          (fun t => swPortP (vSwId a' (f a')) (1 + rk * (n - 1) + t))
        let K₂ := (Finset.range (f a')).image
          (fun t => swPortP (eSwId a' b' (eSel a' b')) (1 + t))
        have hdisj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
          rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h
          exact vSwId_ne_eSwId a' (f a') a' b' (eSel a' b') h.2.1.symm
        refine hmod_deg_of hs (K₁ ∪ K₂) ?_ ?_
        · intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            have ht' := Finset.mem_range.mp ht
            have htlt : t < n - 1 := by omega
            have hjlt : 1 + rk * (n - 1) + t < wV := by
              rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
              have hmul : (rk + 1) * (n - 1) ≤ (m - 1) * (n - 1) :=
                Nat.mul_le_mul_right (n - 1) (by omega)
              linarith
            refine ⟨?_, hP_vS a' ha' _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; left
            simp only [List.mem_flatMap, List.mem_range]
            refine ⟨a', ha', f a', hf_lt a' ha', ?_⟩
            rw [vSwModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
              List.mem_map]
            refine ⟨b', ⟨hb, by omega⟩, t, by omega, ?_⟩
            have hba : ¬ (b' < a') := by omega
            simp [hba, Nat.min_eq_left (Nat.le_of_lt hab), Nat.max_eq_right (Nat.le_of_lt hab),
              hab, ht', rk]
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
            have ht' := Finset.mem_range.mp ht
            have hfa : f a' < n := hf_lt a' ha'
            have hjlt : 1 + t < wE := by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            refine ⟨?_, hP_eS a' b' hab hb _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap]
            refine ⟨(a', b'), hp, ((f a', f b'), eSel a' b'), hzip, ?_⟩
            rw [eSwModEdges_eq, List.mem_append, List.mem_append]; left; right
            simp only [List.mem_map, List.mem_range]
            exact ⟨t, by omega, by simp [ht']⟩
        · have hc1 : K₁.card = n - 1 - f a' := by
            rw [Finset.card_image_of_injective, Finset.card_range]
            intro t₁ t₂ h
            dsimp only at h
            rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hc2 : K₂.card = f a' := by
            rw [Finset.card_image_of_injective, Finset.card_range]
            intro t₁ t₂ h
            dsimp only at h
            rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hfa := hf_lt a' ha'
          rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
          simp [modNeed_eq]; omega
      · -- `tag = 5`: `f a'` ports from `vSw a' (f a')` + `n - 1 - f a'` ports from `eSw`.
        let rk := b' - 1
        let K₁ := (Finset.Ico (n - 1 - f a') (n - 1)).image
          (fun t => swPortP (vSwId a' (f a')) (1 + rk * (n - 1) + t))
        let K₂ := (Finset.Ico (f a') (n - 1)).image
          (fun t => swPortP (eSwId a' b' (eSel a' b')) (1 + t))
        have hdisj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
          rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h
          exact vSwId_ne_eSwId a' (f a') a' b' (eSel a' b') h.2.1.symm
        refine hmod_deg_of hs (K₁ ∪ K₂) ?_ ?_
        · intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
            have hjlt : 1 + rk * (n - 1) + t < wV := by
              rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
              have hmul : (rk + 1) * (n - 1) ≤ (m - 1) * (n - 1) :=
                Nat.mul_le_mul_right (n - 1) (by omega)
              linarith
            refine ⟨?_, hP_vS a' ha' _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; left
            simp only [List.mem_flatMap, List.mem_range]
            refine ⟨a', ha', f a', hf_lt a' ha', ?_⟩
            rw [vSwModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
              List.mem_map]
            refine ⟨b', ⟨hb, by omega⟩, t, ht2, ?_⟩
            have hba : ¬ (b' < a') := by omega
            have hnotlt : ¬ (t < n - 1 - f a') := by omega
            simp [hba, Nat.min_eq_left (Nat.le_of_lt hab), Nat.max_eq_right (Nat.le_of_lt hab),
              hab, hnotlt, rk]
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
            have hjlt : 1 + t < wE := by rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            refine ⟨?_, hP_eS a' b' hab hb _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap]
            refine ⟨(a', b'), hp, ((f a', f b'), eSel a' b'), hzip, ?_⟩
            rw [eSwModEdges_eq, List.mem_append, List.mem_append]; left; right
            simp only [List.mem_map, List.mem_range]
            have hnotlt : ¬ (t < f a') := by omega
            exact ⟨t, ht2, by simp [hnotlt]⟩
        · have hc1 : K₁.card = f a' := by
            rw [Finset.card_image_of_injective, Nat.card_Ico]
            · have := hf_lt a' ha'; omega
            · intro t₁ t₂ h
              dsimp only at h
              rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hc2 : K₂.card = n - 1 - f a' := by
            rw [Finset.card_image_of_injective, Nat.card_Ico]
            intro t₁ t₂ h
            dsimp only at h
            rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hfa := hf_lt a' ha'
          rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
          simp [modNeed_eq]; omega
      · -- `tag = 6`: `n - 1 - f b'` ports from `vSw b' (f b')` + `f b'` ports from `eSw`.
        let rk := a'
        let K₁ := (Finset.range (n - 1 - f b')).image
          (fun t => swPortP (vSwId b' (f b')) (1 + rk * (n - 1) + t))
        let K₂ := (Finset.range (f b')).image
          (fun t => swPortP (eSwId a' b' (eSel a' b')) (1 + (n - 1) + t))
        have hdisj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
          rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h
          exact vSwId_ne_eSwId b' (f b') a' b' (eSel a' b') h.2.1.symm
        refine hmod_deg_of hs (K₁ ∪ K₂) ?_ ?_
        · intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            have ht' := Finset.mem_range.mp ht
            have htlt : t < n - 1 := by omega
            have hjlt : 1 + rk * (n - 1) + t < wV := by
              rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
              have hmul : (rk + 1) * (n - 1) ≤ (m - 1) * (n - 1) :=
                Nat.mul_le_mul_right (n - 1) (by omega)
              linarith
            refine ⟨?_, hP_vS b' hb _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; left
            simp only [List.mem_flatMap, List.mem_range]
            refine ⟨b', hb, f b', hf_lt b' hb, ?_⟩
            rw [vSwModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
              List.mem_map]
            refine ⟨a', ⟨ha', by omega⟩, t, by omega, ?_⟩
            have hnotba : ¬ (b' < a') := by omega
            simp [hab, hnotba, Nat.min_eq_right (Nat.le_of_lt hab),
              Nat.max_eq_left (Nat.le_of_lt hab), ht', rk]
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
            have ht' := Finset.mem_range.mp ht
            have hfb : f b' < n := hf_lt b' hb
            have hjlt : 1 + (n - 1) + t < wE := by
              rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            refine ⟨?_, hP_eS a' b' hab hb _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap]
            refine ⟨(a', b'), hp, ((f a', f b'), eSel a' b'), hzip, ?_⟩
            rw [eSwModEdges_eq, List.mem_append]; right
            simp only [List.mem_map, List.mem_range]
            exact ⟨t, by omega, by simp [ht']⟩
        · have hc1 : K₁.card = n - 1 - f b' := by
            rw [Finset.card_image_of_injective, Finset.card_range]
            intro t₁ t₂ h
            dsimp only at h
            rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hc2 : K₂.card = f b' := by
            rw [Finset.card_image_of_injective, Finset.card_range]
            intro t₁ t₂ h
            dsimp only at h
            rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hfb := hf_lt b' hb
          rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
          simp [modNeed_eq]; omega
      · -- `tag = 7`: `f b'` ports from `vSw b' (f b')` + `n - 1 - f b'` ports from `eSw`.
        let rk := a'
        let K₁ := (Finset.Ico (n - 1 - f b') (n - 1)).image
          (fun t => swPortP (vSwId b' (f b')) (1 + rk * (n - 1) + t))
        let K₂ := (Finset.Ico (f b') (n - 1)).image
          (fun t => swPortP (eSwId a' b' (eSel a' b')) (1 + (n - 1) + t))
        have hdisj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
          rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h
          exact vSwId_ne_eSwId b' (f b') a' b' (eSel a' b') h.2.1.symm
        refine hmod_deg_of hs (K₁ ∪ K₂) ?_ ?_
        · intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
            have hjlt : 1 + rk * (n - 1) + t < wV := by
              rw [show wV = vSwWidth m n from rfl, vSwWidth_eq]
              have hmul : (rk + 1) * (n - 1) ≤ (m - 1) * (n - 1) :=
                Nat.mul_le_mul_right (n - 1) (by omega)
              linarith
            refine ⟨?_, hP_vS b' hb _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; left
            simp only [List.mem_flatMap, List.mem_range]
            refine ⟨b', hb, f b', hf_lt b' hb, ?_⟩
            rw [vSwModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
              List.mem_map]
            refine ⟨a', ⟨ha', by omega⟩, t, ht2, ?_⟩
            have hnotba : ¬ (b' < a') := by omega
            have hnotlt : ¬ (t < n - 1 - f b') := by omega
            simp [hab, hnotba, Nat.min_eq_right (Nat.le_of_lt hab),
              Nat.max_eq_left (Nat.le_of_lt hab), hnotlt, rk]
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
            have hjlt : 1 + (n - 1) + t < wE := by
              rw [show wE = eSwWidth n from rfl, eSwWidth_eq]; omega
            refine ⟨?_, hP_eS a' b' hab hb _ hjlt⟩
            rw [swModEdges_eq, List.mem_append]; right
            simp only [List.mem_flatMap]
            refine ⟨(a', b'), hp, ((f a', f b'), eSel a' b'), hzip, ?_⟩
            rw [eSwModEdges_eq, List.mem_append]; right
            simp only [List.mem_map, List.mem_range]
            have hnotlt : ¬ (t < f b') := by omega
            exact ⟨t, ht2, by simp [hnotlt]⟩
        · have hc1 : K₁.card = f b' := by
            rw [Finset.card_image_of_injective, Nat.card_Ico]
            · have := hf_lt b' hb; omega
            · intro t₁ t₂ h
              dsimp only at h
              rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hc2 : K₂.card = n - 1 - f b' := by
            rw [Finset.card_image_of_injective, Nat.card_Ico]
            intro t₁ t₂ h
            dsimp only at h
            rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
          have hfb := hf_lt b' hb
          rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
          simp [modNeed_eq]; omega
  · -- Modulator leaf `u = tdVid 1 mc ℓ`: degree ≤ 1 ≤ r.
    rw [modLeafVerts_eq] at hML
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hML
    obtain ⟨s, _, ℓ, _, rfl⟩ := hML
    have hsub : nbrSet H (tdVid 1 (modVert s.1 s.2.1 s.2.2) ℓ) \ S ⊆
        {modVert s.1 s.2.1 s.2.2} := by
      intro y hy
      rw [Finset.mem_sdiff, mem_nbrSet_iff, Graph.toSimpleGraph_adj] at hy
      rcases hy.1.2.2 with hed | hed
      · exfalso
        have h1 := (edge_mod_ten_cliqueToBDDGraphRaw hed).1
        rw [tdVid_mod_ten (by omega)] at h1; omega
      · rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq] at hed
        simp only [List.mem_append] at hed
        rcases hed with ((hSM | hML') | hVE) | hEE
        · exfalso; have h2 := (swModEdges_mod_ten hSM).2; rw [tdVid_mod_ten (by omega)] at h2; omega
        · rw [modLeafEdges_eq] at hML'
          simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hML'
          obtain ⟨s', _, ℓ', _, rfl, heq⟩ := hML'
          have := (tdVid_eq_iff (by omega) (by omega)).mp heq
          rw [this.2.1]; exact Finset.mem_singleton_self _
        · exfalso
          simp only [List.mem_flatMap] at hVE
          obtain ⟨_, _, _, _, hse⟩ := hVE
          have h2 := (switchEdges_sw_coord hse).2.1
          rw [tdVid_mod_ten (by omega)] at h2; omega
        · exfalso
          simp only [List.mem_flatMap] at hEE
          obtain ⟨_, _, _, _, hse⟩ := hEE
          have h2 := (switchEdges_sw_coord hse).2.1
          rw [tdVid_mod_ten (by omega)] at h2; omega
    exact (Finset.card_le_card hsub).trans (by simp; omega)
  · -- Vertex-switch vertex.
    simp only [List.mem_flatMap, List.mem_range] at hVV
    obtain ⟨a, ha, v, hv, hsw⟩ := hVV
    have hLR : swLeft (vSwId a v) wV ⊆ S ∨ swRight (vSwId a v) wV ⊆ S := by
      have hav : (a, v) ∈ domV :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hv⟩
      have hsub : sV (a, v) ⊆ S :=
        (Finset.subset_biUnion_of_mem sV hav).trans Finset.subset_union_left
      dsimp only [sV] at hsub
      split_ifs at hsub
      · exact Or.inl hsub
      · exact Or.inr hsub
    exact hsw_deg (Or.inl ⟨a, v, rfl, rfl⟩) hsw huS hLR
  · -- Edge-switch vertex.
    simp only [List.mem_flatMap, List.mem_range] at hEV
    obtain ⟨p, hp, eIdx, heIdx, hsw⟩ := hEV
    have hLR : swLeft (eSwId p.1 p.2 eIdx) wE ⊆ S ∨ swRight (eSwId p.1 p.2 eIdx) wE ⊆ S := by
      have hpe : (p, eIdx) ∈ domE :=
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp, Finset.mem_range.mpr heIdx⟩
      have hsub : sE (p, eIdx) ⊆ S :=
        (Finset.subset_biUnion_of_mem sE hpe).trans Finset.subset_union_right
      dsimp only [sE] at hsub
      split_ifs at hsub
      · exact Or.inl hsub
      · exact Or.inr hsub
    exact hsw_deg (Or.inr ⟨p.1, p.2, eIdx, rfl, rfl⟩) hsw huS hLR


end Papers.arxiv_2308_00501
