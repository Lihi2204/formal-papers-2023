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

public import Papers.arxiv_2308_00501.BDDTreedepthCore

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# Section 5 Foundation: Atomic Switch Lemma and Neighborhood Decomposition (`BDDTreedepthSwitch`)

This module provides the `Nat`-level \textsc{BDD} characterization `IsBDDSolNat`, switch-port
uniqueness (`nodup_swModEdges_snd`), exact modulator neighborhood counting (`nbrSet_modVert`), and
the zero-slack atomic switch dichotomy (`atomic_switch_dichotomy`) for `cliqueToBDDGraphRaw`.

## Main results

* `Papers.«arxiv-2308.00501».hasBDDSolution_induced_iff_nat`
* `Papers.«arxiv-2308.00501».nbrSet_modVert`
* `Papers.«arxiv-2308.00501».atomic_switch_dichotomy`
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph

/-! ### `Nat`-level BDD solution characterization -/

/-- Neighbor set of `v` inside `G.vertices`. -/
noncomputable def nbrSet (G : Graph) (v : ℕ) : Finset ℕ := by
  classical
  exact G.vertices.toFinset.filter (fun u => G.toSimpleGraph.Adj v u)

theorem mem_nbrSet_iff {G : Graph} {v u : ℕ} :
    u ∈ nbrSet G v ↔ u ∈ G.vertices ∧ G.toSimpleGraph.Adj v u := by
  classical
  simp only [nbrSet, Finset.mem_filter, List.mem_toFinset]

theorem mem_nbrSet_of_edge {G : Graph} {v u : ℕ}
    (hu : u ∈ G.vertices) (hne : v ≠ u)
    (he : (v, u) ∈ G.edges ∨ (u, v) ∈ G.edges) : u ∈ nbrSet G v := by
  rw [mem_nbrSet_iff, Graph.toSimpleGraph_adj]
  exact ⟨hu, hne, he⟩

/-- Equivalent formulation of `HasBDDSolution G.induced r k` using `Finset ℕ`. -/
def IsBDDSolNat (G : Graph) (r k : ℕ) (S : Finset ℕ) : Prop :=
  S.card ≤ k ∧ (∀ v ∈ S, v ∈ G.vertices) ∧
    ∀ v ∈ G.vertices, v ∉ S → (nbrSet G v \ S).card ≤ r

theorem isBDDSolNat_iff {G : Graph} {r k : ℕ} {S : Finset ℕ} :
    IsBDDSolNat G r k S ↔ S.card ≤ k ∧ (∀ v ∈ S, v ∈ G.vertices) ∧
      ∀ v ∈ G.vertices, v ∉ S → (nbrSet G v \ S).card ≤ r := Iff.rfl

theorem hasBDDSolution_induced_iff_nat (G : Graph) (r k : ℕ) :
    HasBDDSolution G.induced r k ↔ ∃ S : Finset ℕ, IsBDDSolNat G r k S := by
  classical
  rw [hasBDDSolution_iff]
  constructor
  · rintro ⟨S', hS'⟩
    rw [isBDDSolution_iff] at hS'
    obtain ⟨hcard, hdeg⟩ := hS'
    refine ⟨S'.image Subtype.val, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard
    · intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact w.2
    · intro v hv hvS
      let vv : { u // u ∈ G.vertices } := ⟨v, hv⟩
      have hvv : vv ∉ S' := fun h => hvS (Finset.mem_image.mpr ⟨vv, h, rfl⟩)
      let F : Finset { u // u ∈ G.vertices } := G.induced.neighborFinset vv \ S'
      have hset : (G.induced.neighborSet vv \ (S' : Set { u // u ∈ G.vertices })) =
          (F : Set _) := by
        ext u; simp [F]
      have hFcard : F.card ≤ r := by
        have h := hdeg vv hvv
        rw [hset, Set.encard_coe_eq_coe_finsetCard] at h
        exact Nat.cast_le.mp h
      have hsub : F.image Subtype.val = nbrSet G v \ S'.image Subtype.val := by
        ext u
        simp only [F, Finset.mem_image, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          Graph.induced_adj, mem_nbrSet_iff, Subtype.exists]
        constructor
        · rintro ⟨w, hw, ⟨hadj, hwS⟩, rfl⟩
          refine ⟨⟨hw, hadj⟩, ?_⟩
          rintro ⟨x, hx, hxS, hxw⟩
          exact hwS (by
            have hsubeq : (⟨w, hw⟩ : { u // u ∈ G.vertices }) = ⟨x, hx⟩ := Subtype.ext hxw.symm
            rwa [hsubeq])
        · rintro ⟨⟨hu, hadj⟩, huS⟩
          refine ⟨u, hu, ⟨hadj, fun h => huS ⟨u, hu, h, rfl⟩⟩, rfl⟩
      rw [← hsub, Finset.card_image_of_injective _ Subtype.val_injective]
      exact hFcard
  · rintro ⟨S, hcard, hsub, hdeg⟩
    let S' : Finset { u // u ∈ G.vertices } := Finset.univ.filter (fun u => u.1 ∈ S)
    have himg : S'.image Subtype.val = S := by
      ext u
      simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub u h, h⟩⟩
    refine ⟨S', isBDDSolution_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← Finset.card_image_of_injective S' Subtype.val_injective, himg]; exact hcard
    · intro vv hvv
      have hvS : vv.1 ∉ S := fun h =>
        hvv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      let F : Finset { u // u ∈ G.vertices } := G.induced.neighborFinset vv \ S'
      have hset : (G.induced.neighborSet vv \ (S' : Set { u // u ∈ G.vertices })) =
          (F : Set _) := by
        ext u; simp [F]
      have hbi : F.image Subtype.val = nbrSet G vv.1 \ S := by
        ext u
        simp only [F, S', Finset.mem_image, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          Graph.induced_adj, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrSet_iff,
          Subtype.exists]
        constructor
        · rintro ⟨w, hw, ⟨hadj, hwS⟩, rfl⟩; exact ⟨⟨hw, hadj⟩, hwS⟩
        · rintro ⟨⟨hu, hadj⟩, huS⟩; exact ⟨u, hu, ⟨hadj, huS⟩, rfl⟩
      have hFcard : F.card ≤ r := by
        rw [← Finset.card_image_of_injective F Subtype.val_injective, hbi]
        exact hdeg vv.1 vv.2 hvS
      rw [hset, Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr hFcard

theorem card_le_r_add_inter {G : Graph} {r k : ℕ} {S A : Finset ℕ} {v : ℕ}
    (hS : IsBDDSolNat G r k S) (hv : v ∈ G.vertices) (hvS : v ∉ S)
    (hA : A ⊆ nbrSet G v) : A.card ≤ r + (A ∩ S).card := by
  have h1 : A \ S ⊆ nbrSet G v \ S := Finset.sdiff_subset_sdiff hA Finset.Subset.rfl
  have h2 : (A \ S).card ≤ r := (Finset.card_le_card h1).trans (hS.2.2 v hv hvS)
  have h3 : (A \ S).card + (A ∩ S).card = A.card := Finset.card_sdiff_add_card_inter A S
  omega

/-! ### Edge polarity, switch-port uniqueness, and `swModEdges` counting -/

theorem tdVid_div_ten {t a b : ℕ} (ht : t < 10) : tdVid t a b / 10 = Nat.pair a b := by
  rw [tdVid_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

theorem vSwId_inj {a₁ v₁ a₂ v₂ : ℕ} (h : vSwId a₁ v₁ = vSwId a₂ v₂) :
    a₁ = a₂ ∧ v₁ = v₂ := by
  rw [vSwId_eq, vSwId_eq, Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  exact h.2

theorem eSwId_inj {a₁ b₁ e₁ a₂ b₂ e₂ : ℕ} (h : eSwId a₁ b₁ e₁ = eSwId a₂ b₂ e₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ := by
  rw [eSwId_eq, eSwId_eq, Nat.pair_eq_pair, Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

theorem vSwId_ne_eSwId (a v a' b' e' : ℕ) : vSwId a v ≠ eSwId a' b' e' := by
  rw [vSwId_eq, eSwId_eq, ne_eq, Nat.pair_eq_pair]
  omega

theorem switchEdges_sw_coord {sw W r x y : ℕ} (hse : (x, y) ∈ switchEdges sw W r) :
    (x % 10 = 2 ∨ x % 10 = 3 ∨ x % 10 = 6) ∧
    (y % 10 = 4 ∨ y % 10 = 5 ∨ y % 10 = 7 ∨ y % 10 = 8 ∨ y % 10 = 9) ∧
    (Nat.unpair (x / 10)).1 = sw ∧ (Nat.unpair (y / 10)).1 = sw := by
  rw [switchEdges_eq] at hse
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hse
  rcases hse with (⟨ℓ, _, rfl, rfl⟩ | ⟨ℓ, _, rfl, rfl⟩) |
    ⟨j, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨ℓ, _, rfl, rfl⟩⟩
  · exact ⟨Or.inl (by rw [swHubC_eq, tdVid_mod_ten (by omega)]),
      Or.inl (by rw [swLeafC_eq, tdVid_mod_ten (by omega)]),
      by rw [swHubC_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swLeafC_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (Or.inl (by rw [swHubC'_eq, tdVid_mod_ten (by omega)])),
      Or.inr (Or.inl (by rw [swLeafC'_eq, tdVid_mod_ten (by omega)])),
      by rw [swHubC'_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swLeafC'_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inl (by rw [swHubC_eq, tdVid_mod_ten (by omega)]),
      Or.inr (Or.inr (Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]))),
      by rw [swHubC_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (Or.inl (by rw [swHubC'_eq, tdVid_mod_ten (by omega)])),
      Or.inr (Or.inr (Or.inr (Or.inl (by rw [swPortQ_eq, tdVid_mod_ten (by omega)])))),
      by rw [swHubC'_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swPortQ_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (Or.inr (by rw [swCenter_eq, tdVid_mod_ten (by omega)])),
      Or.inr (Or.inr (Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]))),
      by rw [swCenter_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (Or.inr (by rw [swCenter_eq, tdVid_mod_ten (by omega)])),
      Or.inr (Or.inr (Or.inr (Or.inl (by rw [swPortQ_eq, tdVid_mod_ten (by omega)])))),
      by rw [swCenter_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swPortQ_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (Or.inr (by rw [swCenter_eq, tdVid_mod_ten (by omega)])),
      Or.inr (Or.inr (Or.inr (Or.inr (by rw [swLeafU_eq, tdVid_mod_ten (by omega)])))),
      by rw [swCenter_eq, tdVid_div_ten (by omega), Nat.unpair_pair],
      by rw [swLeafU_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩

theorem swModEdges_mod_ten {m n : ℕ} {dirEdges : List (ℕ × ℕ)} {x y : ℕ}
    (he : (x, y) ∈ swModEdges m n dirEdges) :
    x % 10 = 0 ∧ (y % 10 = 7 ∨ y % 10 = 8) := by
  rw [swModEdges_eq, List.mem_append] at he
  rcases he with hV | hE
  · simp only [List.mem_flatMap, vSwModEdges_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hV
    obtain ⟨_, _, _, _, (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨_, _, _, _, hx, hy⟩⟩ := hV
    · rw [hx, hy, modVert_eq, swPortP_eq, tdVid_mod_ten (by omega), tdVid_mod_ten (by omega)]
      simp
    · rw [hx, hy, modVert_eq, swPortQ_eq, tdVid_mod_ten (by omega), tdVid_mod_ten (by omega)]
      simp
    · rw [← hx, ← hy, swPortP_eq, tdVid_mod_ten (by omega)]
      split_ifs <;> rw [modVert_eq, tdVid_mod_ten (by omega)] <;> simp
  · simp only [List.mem_flatMap, eSwModEdges_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, Prod.mk.injEq] at hE
    obtain ⟨_, _, _, _, ((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨_, _, hx, hy⟩) | ⟨_, _, hx, hy⟩⟩ := hE
    · rw [hx, hy, modVert_eq, swPortP_eq, tdVid_mod_ten (by omega), tdVid_mod_ten (by omega)]
      simp
    · rw [hx, hy, modVert_eq, swPortQ_eq, tdVid_mod_ten (by omega), tdVid_mod_ten (by omega)]
      simp
    · rw [← hx, ← hy, swPortP_eq, tdVid_mod_ten (by omega)]
      split_ifs <;> rw [modVert_eq, tdVid_mod_ten (by omega)] <;> simp
    · rw [← hx, ← hy, swPortP_eq, tdVid_mod_ten (by omega)]
      split_ifs <;> rw [modVert_eq, tdVid_mod_ten (by omega)] <;> simp

/-- Every edge `(x, y)` in `cliqueToBDDGraphRaw m n dirEdges` is oriented from tags `{0,2,3,6}` to
tags `{1,4,5,7,8,9}`. -/
theorem edge_mod_ten_cliqueToBDDGraphRaw {m n : ℕ} {dirEdges : List (ℕ × ℕ)} {x y : ℕ}
    (he : (x, y) ∈ (cliqueToBDDGraphRaw m n dirEdges).edges) :
    (x % 10 = 0 ∨ x % 10 = 2 ∨ x % 10 = 3 ∨ x % 10 = 6) ∧
    (y % 10 = 1 ∨ y % 10 = 4 ∨ y % 10 = 5 ∨ y % 10 = 7 ∨ y % 10 = 8 ∨ y % 10 = 9) := by
  rw [cliqueToBDDGraphRaw_eq] at he
  simp only [List.mem_append] at he
  rcases he with ((hSM | hML) | hVE) | hEE
  · have h := swModEdges_mod_ten hSM
    exact ⟨Or.inl h.1, by rcases h.2 with h7 | h8 <;> [simp [h7]; simp [h8]]⟩
  · rw [modLeafEdges_eq] at hML
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hML
    obtain ⟨_, _, _, _, hx, hy⟩ := hML
    rw [← hx, ← hy, modVert_eq, tdVid_mod_ten (by omega), tdVid_mod_ten (by omega)]
    simp
  · simp only [List.mem_flatMap] at hVE
    obtain ⟨_, _, _, _, hse⟩ := hVE
    have h := switchEdges_sw_coord hse
    exact ⟨Or.inr h.1, Or.inr h.2.1⟩
  · simp only [List.mem_flatMap] at hEE
    obtain ⟨_, _, _, _, hse⟩ := hEE
    have h := switchEdges_sw_coord hse
    exact ⟨Or.inr h.1, Or.inr h.2.1⟩

/-- Every switch port in `vSwModEdges m n a v` is distinct. -/
private lemma nodup_vSwModEdges_snd (m n a v : ℕ) :
    ((vSwModEdges m n a v).map Prod.snd).Nodup := by
  rw [vSwModEdges_eq, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, not_false_eq_true, and_true]
    intro h
    rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h
    omega
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _
      rw [List.map_map]
      refine List.nodup_range.map ?_
      intro t₁ t₂ h
      simp only [Function.comp_apply, swPortP_eq] at h
      rw [tdVid_eq_iff (by omega) (by omega)] at h
      omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx₁ hx₂
      let bs := (List.range m).filter (fun b => decide (b ≠ a))
      have hnd_bs : bs.Nodup := List.nodup_range.filter _
      have hne_b : bs[i] ≠ bs[j] := fun h =>
        Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd_bs).mp h)
      have hmem_i : bs[i] ≠ a := by
        have := (List.mem_filter.mp (List.getElem_mem hi)).2
        simpa [bs] using this
      have hmem_j : bs[j] ≠ a := by
        have := (List.mem_filter.mp (List.getElem_mem hj)).2
        simpa [bs] using this
      simp only [List.mem_map, List.mem_range] at hx₁ hx₂
      obtain ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩ := hx₁
      obtain ⟨_, ⟨t₂, ht₂, rfl⟩, heq⟩ := hx₂
      simp only [swPortP_eq] at heq
      rw [tdVid_eq_iff (by omega) (by omega)] at heq
      have hmul : (if bs[i] < a then bs[i] else bs[i] - 1) * (n - 1) + t₁ =
          (if bs[j] < a then bs[j] else bs[j] - 1) * (n - 1) + t₂ := by
        dsimp only [bs]; omega
      have hdiv : (if bs[i] < a then bs[i] else bs[i] - 1) =
          (if bs[j] < a then bs[j] else bs[j] - 1) := by
        have hpos : 0 < n - 1 := by omega
        have h1 := congrArg (· / (n - 1)) hmul
        rw [Nat.add_comm ((if bs[i] < a then bs[i] else bs[i] - 1) * (n - 1)),
          Nat.add_comm ((if bs[j] < a then bs[j] else bs[j] - 1) * (n - 1)),
          Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt ht₁, Nat.div_eq_of_lt ht₂] at h1
        omega
      split_ifs at hdiv <;> omega
  · intro x hx₁ y hy₂ heq
    subst heq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx₁
    simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hy₂
    obtain ⟨_, ⟨b, _, t, _, rfl⟩, hy⟩ := hy₂
    rcases hx₁ with rfl | rfl
    · rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy
      omega
    · rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy
      omega

/-- Every switch port in `eSwModEdges n a b eIdx u w` is distinct. -/
private lemma nodup_eSwModEdges_snd (n a b eIdx u w : ℕ) :
    ((eSwModEdges n a b eIdx u w).map Prod.snd).Nodup := by
  rw [eSwModEdges_eq, List.map_append, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_false_eq_true, and_true]
      intro h
      rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h
      omega
    · rw [List.map_map]
      refine List.nodup_range.map ?_
      intro t₁ t₂ h
      simp only [Function.comp_apply, swPortP_eq] at h
      rw [tdVid_eq_iff (by omega) (by omega)] at h
      omega
    · intro x hx₁ y hy₂ heq
      subst heq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx₁
      simp only [List.mem_map, List.mem_range] at hy₂
      obtain ⟨_, ⟨t, _, rfl⟩, hy⟩ := hy₂
      rcases hx₁ with rfl | rfl
      · rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy; omega
      · rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy; omega
  · rw [List.map_map]
    refine List.nodup_range.map ?_
    intro t₁ t₂ h
    simp only [Function.comp_apply, swPortP_eq] at h
    rw [tdVid_eq_iff (by omega) (by omega)] at h
    omega
  · intro x hx₁ y hy₂ heq
    subst heq
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_range] at hx₁ hy₂
    obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hy⟩ := hy₂
    rcases hx₁ with (rfl | rfl) | ⟨_, ⟨t₁, ht₁, rfl⟩, hx⟩
    · rw [swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy; omega
    · rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at hy; omega
    · rw [← hx, swPortP_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at hy; omega

private lemma vSwModEdges_snd_sw {m n a v pt : ℕ}
    (h : pt ∈ (vSwModEdges m n a v).map Prod.snd) :
    (pt % 10 = 7 ∨ pt % 10 = 8) ∧ (Nat.unpair (pt / 10)).1 = vSwId a v := by
  rw [vSwModEdges_eq] at h
  simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at h
  obtain ⟨_, (rfl | rfl) | ⟨b, _, t, _, rfl⟩, rfl⟩ := h
  · exact ⟨Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (by rw [swPortQ_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortQ_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩

private lemma eSwModEdges_snd_sw {n a b eIdx u w pt : ℕ}
    (h : pt ∈ (eSwModEdges n a b eIdx u w).map Prod.snd) :
    (pt % 10 = 7 ∨ pt % 10 = 8) ∧ (Nat.unpair (pt / 10)).1 = eSwId a b eIdx := by
  rw [eSwModEdges_eq] at h
  simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range] at h
  obtain ⟨_, ((rfl | rfl) | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩, rfl⟩ := h
  · exact ⟨Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inr (by rw [swPortQ_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortQ_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨Or.inl (by rw [swPortP_eq, tdVid_mod_ten (by omega)]),
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩

/-- Every switch port appears at most once as the `.2` endpoint in `swModEdges m n dirEdges`. -/
theorem nodup_swModEdges_snd (m n : ℕ) (dirEdges : List (ℕ × ℕ)) :
    ((swModEdges m n dirEdges).map Prod.snd).Nodup := by
  rw [swModEdges_eq, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun v _ => nodup_vSwModEdges_snd m n a v, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx₁ hx₂
      simp only [List.getElem_range] at hx₁ hx₂
      have := vSwId_inj ((vSwModEdges_snd_sw hx₁).2.symm.trans (vSwModEdges_snd_sw hx₂).2)
      omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx₁ hx₂
      simp only [List.getElem_range, List.map_flatMap, List.mem_flatMap] at hx₁ hx₂
      obtain ⟨v₁, _, hx₁'⟩ := hx₁
      obtain ⟨v₂, _, hx₂'⟩ := hx₂
      have := vSwId_inj ((vSwModEdges_snd_sw hx₁').2.symm.trans (vSwModEdges_snd_sw hx₂').2)
      omega
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun ei _ => nodup_eSwModEdges_snd n p.1 p.2 ei.2 ei.1.1 ei.1.2, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx₁ hx₂
      have h1 := (eSwModEdges_snd_sw hx₁).2
      have h2 := (eSwModEdges_snd_sw hx₂).2
      have hget1 : (dirEdges.zipIdx[i]).2 = i := by simp
      have hget2 : (dirEdges.zipIdx[j]).2 = j := by simp
      rw [hget1] at h1; rw [hget2] at h2
      have := eSwId_inj (h1.symm.trans h2)
      omega
    · have hnd := nodup_modPairsLt m
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx₁ hx₂
      simp only [List.map_flatMap, List.mem_flatMap] at hx₁ hx₂
      obtain ⟨ei₁, _, hx₁'⟩ := hx₁
      obtain ⟨ei₂, _, hx₂'⟩ := hx₂
      have heq := eSwId_inj ((eSwModEdges_snd_sw hx₁').2.symm.trans (eSwModEdges_snd_sw hx₂').2)
      have hp : (modPairsLt m)[i] = (modPairsLt m)[j] := Prod.ext heq.1 heq.2.1
      have := (List.Nodup.getElem_inj_iff hnd).mp hp
      omega
  · intro x hx₁ y hy₂ heq
    subst heq
    simp only [List.map_flatMap, List.mem_flatMap] at hx₁ hy₂
    obtain ⟨a, _, v, _, hx₁'⟩ := hx₁
    obtain ⟨p, _, ei, _, hy₂'⟩ := hy₂
    exact vSwId_ne_eSwId a v p.1 p.2 ei.2 ((vSwModEdges_snd_sw hx₁').2.symm.trans
      (eSwModEdges_snd_sw hy₂').2)

theorem eq_of_nodup_map_snd {α β : Type*} {l : List (α × β)} (hnd : (l.map Prod.snd).Nodup)
    {e₁ e₂ : α × β} (h₁ : e₁ ∈ l) (h₂ : e₂ ∈ l) (hsnd : e₁.2 = e₂.2) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  have h1 : (l.map Prod.snd)[i]'(by simpa using hi) = (l.map Prod.snd)[j]'(by simpa using hj) := by
    simpa using hsnd
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp h1
  subst hij; rfl

theorem swModEdges_snd_mem_vertices {m n : ℕ} {dirEdges : List (ℕ × ℕ)} {mc pt : ℕ}
    (he : (mc, pt) ∈ swModEdges m n dirEdges) :
    pt ∈ (cliqueToBDDGraphRaw m n dirEdges).vertices := by
  rw [swModEdges_eq, List.mem_append] at he
  rw [cliqueToBDDGraphRaw_eq]
  simp only [List.mem_append]
  rcases he with hV | hE
  · left; right
    simp only [List.mem_flatMap, List.mem_range] at hV ⊢
    obtain ⟨a, ha, v, hv, hme⟩ := hV
    refine ⟨a, ha, v, hv, ?_⟩
    rw [vSwModEdges_eq] at hme
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, Prod.mk.injEq] at hme
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    rcases hme with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨b, ⟨hb, hba⟩, t, ht, _, rfl⟩
    · right; exact ⟨0, by rw [vSwWidth_eq]; omega, Or.inl (Or.inr (Or.inl rfl))⟩
    · right; exact ⟨0, by rw [vSwWidth_eq]; omega, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
    · right
      refine ⟨1 + (if b < a then b else b - 1) * (n - 1) + t, ?_, Or.inl (Or.inr (Or.inl rfl))⟩
      rw [vSwWidth_eq]
      have hrk : (if b < a then b else b - 1) + 1 ≤ m - 1 := by split_ifs <;> omega
      have hmul : (if b < a then b else b - 1) * (n - 1) + (n - 1) ≤ (m - 1) * (n - 1) := by
        have := Nat.mul_le_mul_right (n - 1) hrk
        linarith
      omega
  · right
    simp only [List.mem_flatMap, List.mem_range] at hE ⊢
    obtain ⟨p, hp, ei, hei, hme⟩ := hE
    have heIdx : ei.2 < dirEdges.length := by
      have := List.mem_zipIdx hei
      omega
    refine ⟨p, hp, ei.2, heIdx, ?_⟩
    rw [eSwModEdges_eq] at hme
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range, Prod.mk.injEq] at hme
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    rcases hme with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨t, ht, _, rfl⟩) | ⟨t, ht, _, rfl⟩
    · right; exact ⟨0, by rw [eSwWidth_eq]; omega, Or.inl (Or.inr (Or.inl rfl))⟩
    · right; exact ⟨0, by rw [eSwWidth_eq]; omega, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
    · right; exact ⟨1 + t, by rw [eSwWidth_eq]; omega, Or.inl (Or.inr (Or.inl rfl))⟩
    · right; exact ⟨1 + (n - 1) + t, by rw [eSwWidth_eq]; omega, Or.inl (Or.inr (Or.inl rfl))⟩

/-- Exact neighborhood decomposition of a modulator vertex `mc = modVert tag a b` with
`(tag, a, b) ∈ modVertSpecs m`. -/
theorem nbrSet_modVert {m n : ℕ} {dirEdges : List (ℕ × ℕ)} {tag a b : ℕ}
    (hs : (tag, a, b) ∈ modVertSpecs m) :
    let H := cliqueToBDDGraphRaw m n dirEdges
    let mc := modVert tag a b
    let swNbrs : Finset ℕ :=
      (((swModEdges m n dirEdges).filter (fun e => e.1 == mc)).map Prod.snd).toFinset
    let leafNbrs : Finset ℕ :=
      (Finset.range (modLeafCount m n dirEdges tag a b)).image (fun ℓ => tdVid 1 mc ℓ)
    nbrSet H mc = swNbrs ∪ leafNbrs ∧
    Disjoint swNbrs leafNbrs ∧
    swNbrs.card = (swModEdges m n dirEdges).countP (fun e => e.1 == mc) ∧
    leafNbrs.card = modLeafCount m n dirEdges tag a b ∧
    (nbrSet H mc).card = bddR m n dirEdges + modNeed n dirEdges.length tag := by
  intro H mc swNbrs leafNbrs
  have hmc_mod : mc % 10 = 0 := by
    rw [show mc = modVert tag a b from rfl, modVert_eq]; exact tdVid_mod_ten (by omega)
  have hdisj : Disjoint swNbrs leafNbrs := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [swNbrs, List.mem_toFinset, List.mem_map, List.mem_filter] at hu1
    simp only [leafNbrs, Finset.mem_image] at hu2
    obtain ⟨e, ⟨he, _⟩, rfl⟩ := hu1
    obtain ⟨ℓ, _, hu⟩ := hu2
    have h78 := (swModEdges_mod_ten he).2
    have h1 : e.2 % 10 = 1 := by rw [← hu, tdVid_mod_ten (by omega)]
    omega
  have hsw_card : swNbrs.card = (swModEdges m n dirEdges).countP (fun e => e.1 == mc) := by
    have hnd : (((swModEdges m n dirEdges).filter (fun e => e.1 == mc)).map Prod.snd).Nodup :=
      (nodup_swModEdges_snd m n dirEdges).sublist (List.filter_sublist.map Prod.snd)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.countP_eq_length_filter]
  have hleaf_card : leafNbrs.card = modLeafCount m n dirEdges tag a b := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro ℓ₁ ℓ₂ h; exact (tdVid_eq_iff (by omega) (by omega)).mp h |>.2.2
  have hnbr_eq : nbrSet H mc = swNbrs ∪ leafNbrs := by
    ext u
    rw [mem_nbrSet_iff, Graph.toSimpleGraph_adj, Finset.mem_union]
    constructor
    · rintro ⟨_, _, hed | hed⟩
      · rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq] at hed
        simp only [List.mem_append] at hed
        rcases hed with ((hSM | hML) | hVE) | hEE
        · left
          simp only [swNbrs, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
          exact ⟨(mc, u), ⟨hSM, rfl⟩, rfl⟩
        · right
          rw [modLeafEdges_eq] at hML
          simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hML
          obtain ⟨⟨t', a', b'⟩, _, ℓ, hℓ, hmc', hu'⟩ := hML
          obtain ⟨rfl, rfl, rfl⟩ := modVert_eq_iff.mp hmc'
          simp only [leafNbrs, Finset.mem_image, Finset.mem_range]
          exact ⟨ℓ, hℓ, hu'⟩
        · exfalso
          simp only [List.mem_flatMap] at hVE
          obtain ⟨_, _, _, _, hse⟩ := hVE
          have h1 := (switchEdges_sw_coord hse).1; omega
        · exfalso
          simp only [List.mem_flatMap] at hEE
          obtain ⟨_, _, _, _, hse⟩ := hEE
          have h1 := (switchEdges_sw_coord hse).1; omega
      · exfalso
        have hpol := (edge_mod_ten_cliqueToBDDGraphRaw hed).2
        omega
    · rintro (hu | hu)
      · simp only [swNbrs, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hu
        obtain ⟨e, ⟨he, he1⟩, rfl⟩ := hu
        have he' : (mc, e.2) ∈ swModEdges m n dirEdges := by rw [← he1]; exact he
        have hv : e.2 ∈ H.vertices := swModEdges_snd_mem_vertices he'
        have hed : (mc, e.2) ∈ H.edges := by
          rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq]
          simp [he']
        have hne : mc ≠ e.2 := by
          intro h; have hpol := (edge_mod_ten_cliqueToBDDGraphRaw hed).2; omega
        exact ⟨hv, hne, Or.inl hed⟩
      · simp only [leafNbrs, Finset.mem_image, Finset.mem_range] at hu
        obtain ⟨ℓ, hℓ, rfl⟩ := hu
        have hv : tdVid 1 mc ℓ ∈ H.vertices := by
          rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq]
          simp only [List.mem_append, modLeafVerts_eq, List.mem_flatMap, List.mem_map,
            List.mem_range]
          left; left; right
          exact ⟨(tag, a, b), hs, ℓ, hℓ, rfl⟩
        have hed : (mc, tdVid 1 mc ℓ) ∈ H.edges := by
          rw [show H = cliqueToBDDGraphRaw m n dirEdges from rfl, cliqueToBDDGraphRaw_eq]
          simp only [List.mem_append, modLeafEdges_eq, List.mem_flatMap, List.mem_map,
            List.mem_range]
          left; left; right
          exact ⟨(tag, a, b), hs, ℓ, hℓ, rfl⟩
        have hne : mc ≠ tdVid 1 mc ℓ := by
          intro h
          have := congrArg (· % 10) h
          rw [hmc_mod, tdVid_mod_ten (by omega)] at this; omega
        exact ⟨hv, hne, Or.inl hed⟩
  have hcard : (nbrSet H mc).card = bddR m n dirEdges + modNeed n dirEdges.length tag := by
    rw [hnbr_eq, Finset.card_union_of_disjoint hdisj, hsw_card, hleaf_card, modLeafCount_eq]
    have hcnt : (swModEdges m n dirEdges).countP (fun e => e.1 == mc) ≤
        (swModEdges m n dirEdges).length := List.countP_le_length
    have hr : (swModEdges m n dirEdges).length + 3 = bddR m n dirEdges := (bddR_eq _ _ _).symm
    dsimp only [mc] at hcnt ⊢
    omega
  exact ⟨hnbr_eq, hdisj, hsw_card, hleaf_card, hcard⟩

/-! ### Atomic Switch Lemma (`W ≥ 2`, `r ≥ 3`) -/

private noncomputable def swHubCSet (sw r : ℕ) : Finset ℕ :=
  insert (swHubC sw) ((Finset.range r).image (swLeafC sw))

private noncomputable def swHubC'Set (sw r : ℕ) : Finset ℕ :=
  insert (swHubC' sw) ((Finset.range r).image (swLeafC' sw))

private noncomputable def swStarSet (sw r j : ℕ) : Finset ℕ :=
  ({swCenter sw j, swPortP sw j, swPortQ sw j} : Finset ℕ) ∪
    ((Finset.range (r - 1)).image (swLeafU sw j))

private lemma swHubCSet_subset {sw W r : ℕ} :
    swHubCSet sw r ⊆ (switchVerts sw W r).toFinset := by
  intro v hv
  simp only [swHubCSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hv
  simp only [List.mem_toFinset, switchVerts_eq, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_range]
  rcases hv with rfl | ⟨ℓ, hℓ, rfl⟩
  · left; left; left; left; rfl
  · left; left; right; exact ⟨ℓ, hℓ, rfl⟩

private lemma swHubC'Set_subset {sw W r : ℕ} :
    swHubC'Set sw r ⊆ (switchVerts sw W r).toFinset := by
  intro v hv
  simp only [swHubC'Set, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hv
  simp only [List.mem_toFinset, switchVerts_eq, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_range]
  rcases hv with rfl | ⟨ℓ, hℓ, rfl⟩
  · left; left; left; right; left; rfl
  · left; right; exact ⟨ℓ, hℓ, rfl⟩

private lemma swStarSet_subset {sw W r j : ℕ} (hj : j < W) :
    swStarSet sw r j ⊆ (switchVerts sw W r).toFinset := by
  intro v hv
  simp only [swStarSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hv
  simp only [List.mem_toFinset, switchVerts_eq, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_map]
  right
  refine ⟨j, hj, ?_⟩
  rcases hv with (rfl | rfl | rfl) | ⟨ℓ, hℓ, rfl⟩
  · left; left; rfl
  · left; right; left; rfl
  · left; right; right; left; rfl
  · right; exact ⟨ℓ, hℓ, rfl⟩

private lemma swStarSet_pairwiseDisjoint (sw W r : ℕ) :
    ((Finset.range W : Finset ℕ) : Set ℕ).PairwiseDisjoint (swStarSet sw r) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [swStarSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hv₁ hv₂
  rcases hv₁ with (rfl | rfl | rfl) | ⟨ℓ₁, _, rfl⟩ <;>
    rcases hv₂ with (h | h | h) | ⟨ℓ₂, _, h⟩
  all_goals
    simp only [swCenter_eq, swPortP_eq, swPortQ_eq, swLeafU_eq] at h
    rw [tdVid_eq_iff (by omega) (by omega)] at h
    first
    | (obtain ⟨_, _, hp⟩ := h; rw [Nat.pair_eq_pair] at hp; exact hne hp.1.symm)
    | omega

/-- Every atomic switch `Switch(W)` (`W ≥ 2`, `r ≥ 3`) embedded in `G` forces at least `W + 1`
deletions in any BDD solution `S`, and equality `(S ∩ V(Sw)).card = W + 1` forces either all
`p`-ports in `S` and no `q`-ports in `S` (LEFT), or all `q`-ports in `S` and no `p`-ports in `S`
(RIGHT). -/
theorem atomic_switch_dichotomy {G : Graph} {sw W r k : ℕ} {S : Finset ℕ}
    (hS : IsBDDSolNat G r k S) (hW : 2 ≤ W) (hr : 3 ≤ r)
    (hV : ∀ v ∈ switchVerts sw W r, v ∈ G.vertices)
    (hE : ∀ e ∈ switchEdges sw W r, e ∈ G.edges) :
    W + 1 ≤ ((switchVerts sw W r).toFinset ∩ S).card ∧
    (((switchVerts sw W r).toFinset ∩ S).card = W + 1 →
      (∀ j < W, swPortP sw j ∈ S ∧ swPortQ sw j ∉ S) ∨
      (∀ j < W, swPortQ sw j ∈ S ∧ swPortP sw j ∉ S)) := by
  have hmemV_C : swHubC sw ∈ G.vertices := hV _ (by simp [switchVerts_eq])
  have hmemV_C' : swHubC' sw ∈ G.vertices := hV _ (by simp [switchVerts_eq])
  have hmemV_LC : ∀ ℓ < r, swLeafC sw ℓ ∈ G.vertices := fun ℓ hℓ => hV _ (by
    rw [switchVerts_eq]; simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨ℓ, hℓ, rfl⟩)))
  have hmemV_LC' : ∀ ℓ < r, swLeafC' sw ℓ ∈ G.vertices := fun ℓ hℓ => hV _ (by
    rw [switchVerts_eq]; simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨ℓ, hℓ, rfl⟩))
  have hmemV_Cen : ∀ j < W, swCenter sw j ∈ G.vertices := fun j hj => hV _ (by
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    exact Or.inr ⟨j, hj, Or.inl (Or.inl rfl)⟩)
  have hmemV_P : ∀ j < W, swPortP sw j ∈ G.vertices := fun j hj => hV _ (by
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    exact Or.inr ⟨j, hj, Or.inl (Or.inr (Or.inl rfl))⟩)
  have hmemV_Q : ∀ j < W, swPortQ sw j ∈ G.vertices := fun j hj => hV _ (by
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    exact Or.inr ⟨j, hj, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩)
  have hmemV_LU : ∀ j < W, ∀ ℓ < r - 1, swLeafU sw j ℓ ∈ G.vertices := fun j hj ℓ hℓ => hV _ (by
    rw [switchVerts_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    exact Or.inr ⟨j, hj, Or.inr ⟨ℓ, hℓ, rfl⟩⟩)
  have hstar_ge1 : ∀ j < W, 1 ≤ (swStarSet sw r j ∩ S).card := by
    intro j hj
    by_cases hcen : swCenter sw j ∈ S
    · exact Finset.card_pos.mpr ⟨swCenter sw j, Finset.mem_inter.mpr
        ⟨by simp [swStarSet], hcen⟩⟩
    · let A : Finset ℕ :=
        insert (swPortP sw j) (insert (swPortQ sw j) ((Finset.range (r - 1)).image (swLeafU sw j)))
      have hA_sub : A ⊆ nbrSet G (swCenter sw j) := by
        intro u hu
        simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hu
        rcases hu with rfl | rfl | ⟨ℓ, hℓ, rfl⟩
        · refine mem_nbrSet_of_edge (hmemV_P j hj) ?_ (Or.inl (hE _ ?_))
          · rw [swCenter_eq, swPortP_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
          · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons]
            right; exact ⟨j, hj, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
        · refine mem_nbrSet_of_edge (hmemV_Q j hj) ?_ (Or.inl (hE _ ?_))
          · rw [swCenter_eq, swPortQ_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
          · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons]
            right; exact ⟨j, hj, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        · refine mem_nbrSet_of_edge (hmemV_LU j hj ℓ hℓ) ?_ (Or.inl (hE _ ?_))
          · rw [swCenter_eq, swLeafU_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
          · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons, List.mem_map]
            right; exact ⟨j, hj, Or.inr ⟨ℓ, hℓ, rfl⟩⟩
      have hA_card : A.card = r + 1 := by
        have hPnot : swPortP sw j ∉
            insert (swPortQ sw j) ((Finset.range (r - 1)).image (swLeafU sw j)) := by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists]
          refine ⟨?_, ?_⟩
          · rw [swPortP_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)]; omega
          · rintro ℓ ⟨_, h⟩
            rw [swLeafU_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
        have hQnot : swPortQ sw j ∉ (Finset.range (r - 1)).image (swLeafU sw j) := by
          simp only [Finset.mem_image, Finset.mem_range, not_exists]
          rintro ℓ ⟨_, h⟩
          rw [swLeafU_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
        have hLcard : ((Finset.range (r - 1)).image (swLeafU sw j)).card = r - 1 := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_range _
          · intro ℓ₁ ℓ₂ h
            rw [swLeafU_eq, swLeafU_eq, tdVid_eq_iff (by omega) (by omega),
              Nat.pair_eq_pair] at h
            exact h.2.2.2
        rw [Finset.card_insert_of_notMem hPnot, Finset.card_insert_of_notMem hQnot, hLcard]
        omega
      have hge := card_le_r_add_inter hS (hmemV_Cen j hj) hcen hA_sub
      have hAS : A ∩ S ⊆ swStarSet sw r j ∩ S := by
        refine Finset.inter_subset_inter_right ?_
        intro u hu
        simp only [A, Finset.mem_insert] at hu
        simp only [swStarSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hu with rfl | rfl | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr h
      have hle := Finset.card_le_card hAS
      omega
  have hC_force : (swHubCSet sw r ∩ S).card = 0 → ∀ j < W, swPortP sw j ∈ S := by
    intro h0 j hj
    have hempty : swHubCSet sw r ∩ S = ∅ := Finset.card_eq_zero.mp h0
    have hCnS : swHubC sw ∉ S := fun h => by
      have : swHubC sw ∈ swHubCSet sw r ∩ S :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    let A : Finset ℕ := insert (swPortP sw j) ((Finset.range r).image (swLeafC sw))
    have hA_sub : A ⊆ nbrSet G (swHubC sw) := by
      intro u hu
      simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hu
      rcases hu with rfl | ⟨ℓ, hℓ, rfl⟩
      · refine mem_nbrSet_of_edge (hmemV_P j hj) ?_ (Or.inl (hE _ ?_))
        · rw [swHubC_eq, swPortP_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
        · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons]
          right; exact ⟨j, hj, Or.inl (Or.inl rfl)⟩
      · refine mem_nbrSet_of_edge (hmemV_LC ℓ hℓ) ?_ (Or.inl (hE _ ?_))
        · rw [swHubC_eq, swLeafC_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
        · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; left; exact ⟨ℓ, hℓ, rfl⟩
    have hA_card : A.card = r + 1 := by
      have hPnot : swPortP sw j ∉ (Finset.range r).image (swLeafC sw) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists]
        rintro ℓ ⟨_, h⟩
        rw [swLeafC_eq, swPortP_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
      have hLcard : ((Finset.range r).image (swLeafC sw)).card = r := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro ℓ₁ ℓ₂ h
          rw [swLeafC_eq, swLeafC_eq, tdVid_eq_iff (by omega) (by omega)] at h
          exact h.2.2
      rw [Finset.card_insert_of_notMem hPnot, hLcard]
    have hge := card_le_r_add_inter hS hmemV_C hCnS hA_sub
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ S).card)
    rw [Finset.mem_inter] at hu
    rcases Finset.mem_insert.mp hu.1 with rfl | hL
    · exact hu.2
    · exfalso
      have : u ∈ swHubCSet sw r ∩ S :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hL, hu.2⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
  have hC'_force : (swHubC'Set sw r ∩ S).card = 0 → ∀ j < W, swPortQ sw j ∈ S := by
    intro h0 j hj
    have hempty : swHubC'Set sw r ∩ S = ∅ := Finset.card_eq_zero.mp h0
    have hC'nS : swHubC' sw ∉ S := fun h => by
      have : swHubC' sw ∈ swHubC'Set sw r ∩ S :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, h⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    let A : Finset ℕ := insert (swPortQ sw j) ((Finset.range r).image (swLeafC' sw))
    have hA_sub : A ⊆ nbrSet G (swHubC' sw) := by
      intro u hu
      simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hu
      rcases hu with rfl | ⟨ℓ, hℓ, rfl⟩
      · refine mem_nbrSet_of_edge (hmemV_Q j hj) ?_ (Or.inl (hE _ ?_))
        · rw [swHubC'_eq, swPortQ_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
        · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons]
          right; exact ⟨j, hj, Or.inl (Or.inr (Or.inl rfl))⟩
      · refine mem_nbrSet_of_edge (hmemV_LC' ℓ hℓ) ?_ (Or.inl (hE _ ?_))
        · rw [swHubC'_eq, swLeafC'_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
        · rw [switchEdges_eq]; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; right; exact ⟨ℓ, hℓ, rfl⟩
    have hA_card : A.card = r + 1 := by
      have hQnot : swPortQ sw j ∉ (Finset.range r).image (swLeafC' sw) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists]
        rintro ℓ ⟨_, h⟩
        rw [swLeafC'_eq, swPortQ_eq, tdVid_eq_iff (by omega) (by omega)] at h; omega
      have hLcard : ((Finset.range r).image (swLeafC' sw)).card = r := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro ℓ₁ ℓ₂ h
          rw [swLeafC'_eq, swLeafC'_eq, tdVid_eq_iff (by omega) (by omega)] at h
          exact h.2.2
      rw [Finset.card_insert_of_notMem hQnot, hLcard]
    have hge := card_le_r_add_inter hS hmemV_C' hC'nS hA_sub
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ S).card)
    rw [Finset.mem_inter] at hu
    rcases Finset.mem_insert.mp hu.1 with rfl | hL
    · exact hu.2
    · exfalso
      have : u ∈ swHubC'Set sw r ∩ S :=
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hL, hu.2⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
  let starsU : Finset ℕ := (Finset.range W).biUnion (swStarSet sw r)
  have hdisjCC' : Disjoint (swHubCSet sw r) (swHubC'Set sw r) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [swHubCSet, swHubC'Set, Finset.mem_insert, Finset.mem_image] at h1 h2
    rcases h1 with rfl | ⟨_, _, rfl⟩ <;> rcases h2 with h | ⟨_, _, h⟩ <;>
      (simp only [swHubC_eq, swHubC'_eq, swLeafC_eq, swLeafC'_eq] at h;
       rw [tdVid_eq_iff (by omega) (by omega)] at h; omega)
  have hdisjHSt : Disjoint (swHubCSet sw r ∪ swHubC'Set sw r) starsU := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [starsU, Finset.mem_biUnion, swStarSet, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at h2
    simp only [Finset.mem_union, swHubCSet, swHubC'Set, Finset.mem_insert, Finset.mem_image] at h1
    obtain ⟨j, _, (rfl | rfl | rfl) | ⟨_, _, rfl⟩⟩ := h2
    all_goals
      rcases h1 with (h | ⟨_, _, h⟩) | (h | ⟨_, _, h⟩) <;>
        (simp only [swHubC_eq, swHubC'_eq, swLeafC_eq, swLeafC'_eq, swCenter_eq, swPortP_eq,
          swPortQ_eq, swLeafU_eq] at h;
         rw [tdVid_eq_iff (by omega) (by omega)] at h; omega)
  have hsub_all : (swHubCSet sw r ∪ swHubC'Set sw r) ∪ starsU ⊆ (switchVerts sw W r).toFinset :=
    Finset.union_subset (Finset.union_subset swHubCSet_subset swHubC'Set_subset)
      (Finset.biUnion_subset.mpr fun j hj => swStarSet_subset (Finset.mem_range.mp hj))
  have hcard_ge : (swHubCSet sw r ∩ S).card + (swHubC'Set sw r ∩ S).card +
      ∑ j ∈ Finset.range W, (swStarSet sw r j ∩ S).card ≤
      ((switchVerts sw W r).toFinset ∩ S).card := by
    have hst_inter : starsU ∩ S = (Finset.range W).biUnion (fun j => swStarSet sw r j ∩ S) := by
      ext v
      simp only [starsU, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨⟨a, ha, hv⟩, hS⟩ => ⟨a, ha, hv, hS⟩, fun ⟨a, ha, hv, hS⟩ => ⟨⟨a, ha, hv⟩, hS⟩⟩
    have hpd : ((Finset.range W : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j => swStarSet sw r j ∩ S) := fun j₁ hj₁ j₂ hj₂ hne =>
      (swStarSet_pairwiseDisjoint sw W r hj₁ hj₂ hne).mono Finset.inter_subset_left
        Finset.inter_subset_left
    have h1 : (((swHubCSet sw r ∪ swHubC'Set sw r) ∪ starsU) ∩ S).card =
        (swHubCSet sw r ∩ S).card + (swHubC'Set sw r ∩ S).card +
        ∑ j ∈ Finset.range W, (swStarSet sw r j ∩ S).card := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint
          (hdisjHSt.mono
            (by rw [← Finset.union_inter_distrib_right]; exact Finset.inter_subset_left)
            Finset.inter_subset_left),
        Finset.card_union_of_disjoint
          (hdisjCC'.mono Finset.inter_subset_left Finset.inter_subset_left),
        hst_inter, Finset.card_biUnion hpd]
    rw [← h1]
    exact Finset.card_le_card (Finset.inter_subset_inter_right hsub_all)
  have hsum_ge_W : W ≤ ∑ j ∈ Finset.range W, (swStarSet sw r j ∩ S).card := by
    have h := Finset.sum_le_sum (s := Finset.range W) (f := fun _ => 1)
      (g := fun j => (swStarSet sw r j ∩ S).card) (fun j hj => hstar_ge1 j (Finset.mem_range.mp hj))
    simpa using h
  have hboth_zero_ge : (swHubCSet sw r ∩ S).card = 0 → (swHubC'Set sw r ∩ S).card = 0 →
      2 * W ≤ ∑ j ∈ Finset.range W, (swStarSet sw r j ∩ S).card := by
    intro h0 h0'
    have h2 : ∀ j ∈ Finset.range W, 2 ≤ (swStarSet sw r j ∩ S).card := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hP := hC_force h0 j hj'
      have hQ := hC'_force h0' j hj'
      have hnePQ : swPortP sw j ≠ swPortQ sw j := by
        rw [swPortP_eq, swPortQ_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
      have hsub2 : ({swPortP sw j, swPortQ sw j} : Finset ℕ) ⊆ swStarSet sw r j ∩ S := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp [swStarSet], hP⟩
        · exact Finset.mem_inter.mpr ⟨by simp [swStarSet], hQ⟩
      have hc2 : ({swPortP sw j, swPortQ sw j} : Finset ℕ).card = 2 := Finset.card_pair hnePQ
      linarith [Finset.card_le_card hsub2]
    have := Finset.sum_le_sum h2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  have hge_W1 : W + 1 ≤ ((switchVerts sw W r).toFinset ∩ S).card := by
    by_cases h0 : (swHubCSet sw r ∩ S).card = 0 ∧ (swHubC'Set sw r ∩ S).card = 0
    · have := hboth_zero_ge h0.1 h0.2; omega
    · omega
  refine ⟨hge_W1, fun heq => ?_⟩
  have hnot00 : ¬ ((swHubCSet sw r ∩ S).card = 0 ∧ (swHubC'Set sw r ∩ S).card = 0) := fun h0 => by
    have := hboth_zero_ge h0.1 h0.2; omega
  have hhub1 : (swHubCSet sw r ∩ S).card + (swHubC'Set sw r ∩ S).card = 1 := by omega
  have hsumW : ∑ j ∈ Finset.range W, (swStarSet sw r j ∩ S).card = W := by omega
  have hstar_eq1 : ∀ j < W, (swStarSet sw r j ∩ S).card = 1 := by
    intro j hj
    by_contra hne1
    have hge2 : 2 ≤ (swStarSet sw r j ∩ S).card := by have := hstar_ge1 j hj; omega
    have hsplit := Finset.add_sum_erase (Finset.range W)
      (fun i => (swStarSet sw r i ∩ S).card) (Finset.mem_range.mpr hj)
    have herase : W - 1 ≤ ∑ i ∈ (Finset.range W).erase j, (swStarSet sw r i ∩ S).card := by
      have h := Finset.sum_le_sum (s := (Finset.range W).erase j) (f := fun _ => 1)
        (g := fun i => (swStarSet sw r i ∩ S).card)
        (fun i hi => hstar_ge1 i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)))
      simpa [Finset.card_erase_of_mem (Finset.mem_range.mpr hj)] using h
    omega
  by_cases hC0 : (swHubCSet sw r ∩ S).card = 0
  · left
    intro j hj
    have hP := hC_force hC0 j hj
    refine ⟨hP, fun hQ => ?_⟩
    have hnePQ : swPortP sw j ≠ swPortQ sw j := by
      rw [swPortP_eq, swPortQ_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
    have hsub2 : ({swPortP sw j, swPortQ sw j} : Finset ℕ) ⊆ swStarSet sw r j ∩ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp [swStarSet], hP⟩
      · exact Finset.mem_inter.mpr ⟨by simp [swStarSet], hQ⟩
    have := Finset.card_le_card hsub2
    rw [Finset.card_pair hnePQ, hstar_eq1 j hj] at this
    omega
  · right
    have hC'0 : (swHubC'Set sw r ∩ S).card = 0 := by omega
    intro j hj
    have hQ := hC'_force hC'0 j hj
    refine ⟨hQ, fun hP => ?_⟩
    have hnePQ : swPortP sw j ≠ swPortQ sw j := by
      rw [swPortP_eq, swPortQ_eq, ne_eq, tdVid_eq_iff (by omega) (by omega)]; omega
    have hsub2 : ({swPortP sw j, swPortQ sw j} : Finset ℕ) ⊆ swStarSet sw r j ∩ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp [swStarSet], hP⟩
      · exact Finset.mem_inter.mpr ⟨by simp [swStarSet], hQ⟩
    have := Finset.card_le_card hsub2
    rw [Finset.card_pair hnePQ, hstar_eq1 j hj] at this
    omega

/-! ### Forward and backward correctness of `cliqueToBDDGraphRaw` -/

theorem mem_switchVerts_sw {sw W r v : ℕ} (hv : v ∈ switchVerts sw W r) :
    2 ≤ v % 10 ∧ (Nat.unpair (v / 10)).1 = sw := by
  rw [switchVerts_eq] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap, List.mem_range] at hv
  rcases hv with (((rfl | rfl) | ⟨ℓ, _, rfl⟩) | ⟨ℓ, _, rfl⟩) |
    ⟨j, _, (rfl | rfl | rfl) | ⟨ℓ, _, rfl⟩⟩
  · exact ⟨by rw [swHubC_eq, tdVid_mod_ten (by omega)],
      by rw [swHubC_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swHubC'_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swHubC'_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swLeafC_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swLeafC_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swLeafC'_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swLeafC'_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swCenter_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swCenter_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swPortP_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swPortP_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swPortQ_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swPortQ_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩
  · exact ⟨by rw [swLeafU_eq, tdVid_mod_ten (by omega)]; omega,
      by rw [swLeafU_eq, tdVid_div_ten (by omega), Nat.unpair_pair]⟩

theorem disjoint_switchVerts_of_ne {sw₁ sw₂ W₁ W₂ r : ℕ} (hne : sw₁ ≠ sw₂) :
    Disjoint (switchVerts sw₁ W₁ r).toFinset (switchVerts sw₂ W₂ r).toFinset := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [List.mem_toFinset] at h1 h2
  exact hne ((mem_switchVerts_sw h1).2.symm.trans (mem_switchVerts_sw h2).2)

/-- Edges of `cliqueToBDDGraphRaw m n dirEdges` incident to a switch vertex of width `W` (either a
vertex switch of width `vSwWidth m n` or an edge switch of width `eSwWidth n`) come exclusively
from `switchEdges sw W r` or `swModEdges m n dirEdges`. -/
theorem switch_edge_classify {m n : ℕ} {dirEdges : List (ℕ × ℕ)} {sw W x y : ℕ}
    (hW : (∃ a v, sw = vSwId a v ∧ W = vSwWidth m n) ∨
      (∃ a b eIdx, sw = eSwId a b eIdx ∧ W = eSwWidth n))
    (hed : (x, y) ∈ (cliqueToBDDGraphRaw m n dirEdges).edges) :
    (2 ≤ x % 10 → (Nat.unpair (x / 10)).1 = sw →
      (x, y) ∈ switchEdges sw W (bddR m n dirEdges)) ∧
    (2 ≤ y % 10 → (Nat.unpair (y / 10)).1 = sw →
      (x, y) ∈ swModEdges m n dirEdges ∨ (x, y) ∈ switchEdges sw W (bddR m n dirEdges)) := by
  rw [cliqueToBDDGraphRaw_eq] at hed
  simp only [List.mem_append] at hed
  constructor
  · intro hx2 hxsw
    rcases hed with ((hSM | hML) | hVE) | hEE
    · exfalso; have := (swModEdges_mod_ten hSM).1; omega
    · exfalso
      rw [modLeafEdges_eq] at hML
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hML
      obtain ⟨_, _, _, _, hx, _⟩ := hML
      rw [← hx, modVert_eq, tdVid_mod_ten (by omega)] at hx2; omega
    · simp only [List.mem_flatMap] at hVE
      obtain ⟨a', _, v', _, hse⟩ := hVE
      have heq := (switchEdges_sw_coord hse).2.2.1.symm.trans hxsw
      rcases hW with ⟨a, v, hsw, rfl⟩ | ⟨a, b, e, hsw, _⟩
      · rw [heq] at hse; exact hse
      · exact (vSwId_ne_eSwId a' v' a b e (heq.trans hsw)).elim
    · simp only [List.mem_flatMap] at hEE
      obtain ⟨p', _, e', _, hse⟩ := hEE
      have heq := (switchEdges_sw_coord hse).2.2.1.symm.trans hxsw
      rcases hW with ⟨a, v, hsw, _⟩ | ⟨a, b, e, hsw, rfl⟩
      · exact (vSwId_ne_eSwId a v p'.1 p'.2 e' (hsw.symm.trans heq.symm)).elim
      · rw [heq] at hse; exact hse
  · intro hy2 hysw
    rcases hed with ((hSM | hML) | hVE) | hEE
    · exact Or.inl hSM
    · exfalso
      rw [modLeafEdges_eq] at hML
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hML
      obtain ⟨_, _, _, _, _, hy⟩ := hML
      rw [← hy, tdVid_mod_ten (by omega)] at hy2; omega
    · right
      simp only [List.mem_flatMap] at hVE
      obtain ⟨a', _, v', _, hse⟩ := hVE
      have heq := (switchEdges_sw_coord hse).2.2.2.symm.trans hysw
      rcases hW with ⟨a, v, hsw, rfl⟩ | ⟨a, b, e, hsw, _⟩
      · rw [heq] at hse; exact hse
      · exact (vSwId_ne_eSwId a' v' a b e (heq.trans hsw)).elim
    · right
      simp only [List.mem_flatMap] at hEE
      obtain ⟨p', _, e', _, hse⟩ := hEE
      have heq := (switchEdges_sw_coord hse).2.2.2.symm.trans hysw
      rcases hW with ⟨a, v, hsw, _⟩ | ⟨a, b, e, hsw, rfl⟩
      · exact (vSwId_ne_eSwId a v p'.1 p'.2 e' (hsw.symm.trans heq.symm)).elim
      · rw [heq] at hse; exact hse


end Papers.arxiv_2308_00501
