module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18003.TwoK2Gem

import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Case 2 Setup and Core Reduction of Theorem 8
  (`arXiv:2303.18003`, Claims 13–16)

Formalization under standard Lean axioms of Claims 13–16 of Case 2 of Theorem 8
from Yiao Ju and Shenwei Huang, *Near Optimal Colourability on Hereditary Graph Families*
(`arXiv:2303.18003v2`, `main.tex` lines 499–540):

1. **Case 2 structural setup and `Z`-neighborhood clique bound (Claim 13)**:
   - When `ω(B₀) ≥ n + 1` and `ω(B₁), ω(B₄) ≤ n`, `B₂ = B₃ = D₂ = D₃ = ∅`,
     `ω(V \ B₀) ≤ 6n + 2`, every `u ∈ Z` has `ω(N_{B₀}(u)) ≤ n - 1`, and the induced subgraph on
     `H = V \ (S₁ ∪ S₄ ∪ Z)` satisfies `ω(H) = ω(G)`.
2. **Non-neighbor conflict, complete core in `B₀`, and `χ(H) = ω(H) → χ(G) = ω(G)`
   (Claims 14–16)**:
   - Distinct vertices in an `(n + 2)`-clique of `B₀` missing vertices of
     `S₂ ∪ S₃ ∪ D ∪ F` force adjacency between those external non-neighbors, leaving at least
     `m - (4n - 2)` vertices in any `m`-clique of `B₀` complete to `H \ B₀` and reducing
     `χ(G) = ω(G)` to `χ(H) = ω(H)` via the `(n - 1)` induction hypothesis.

## Main declarations

- `case2H`, `case2_empty_sets`, `case2H_sdiff_partB0_subset`, `case2_cliqueNum_compl_partB0_le`,
  `clm_case2_zneighbourhoodclique`, `case2_cliqueNum_case2H_eq`
- `clm_case2_diffnonneighbour`, `clm_case2_omegaofcomplete`,
  `not_isInducedSubgraphFree_p4JoinClique_of_nbr`, `clm_case2_htog`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- Claim 13 (lines 503–508): `clm_case2_zneighbourhoodclique`.
- Claim 14 (lines 512–517): `clm_case2_diffnonneighbour`.
- Claim 15 (lines 519–524): `clm_case2_omegaofcomplete`.
- Claim 16 (lines 526–540): `clm_case2_htog`.

## Formalization notes

- **Claim 14 (`clm_case2_diffnonneighbour`)**: The informal statement of Claim 14 in `main.tex`
  (lines 512–514) leaves the distinctness hypothesis `b₁ ≠ b₂` implicit, as the proof uses
  `b₁ ≠ b₂` to form the induced `P₄` and the `n`-clique `K \ {b₁, b₂}`, and Claim 15 applies
  Claim 14 only to distinct vertices of `K`. In Lean, `clm_case2_diffnonneighbour` makes
  `(hb : b₁ ≠ b₂)` explicit; without `b₁ ≠ b₂`, taking `a₁ = a₂` and `b₁ = b₂` with
  `¬ G.Adj a₁ b₁` violates the conclusion `G.Adj a₁ a₁` by looplessness. This clarification has no
  effect on Claim 15 or any downstream theorem.
-/

public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

/-! ### 1. Case 2 Structural Setup, `Z`-Neighborhood Bound, and `ω(H) = ω(G)` -/

section CaseTwoSetup

variable {V : Type*} {G : SimpleGraph V}

/-- The induced-subgraph vertex set `H = V \ (S₁ ∪ S₄ ∪ Z)` in Case 2 (`ZMod 5` indexing). -/
@[expose] def case2H (q : cycleGraph 5 ↪g G) : Set V :=
  (partS q 1 ∪ partS q 4 ∪ partZ q)ᶜ

lemma case2H_def (q : cycleGraph 5 ↪g G) :
    case2H q = (partS q 1 ∪ partS q 4 ∪ partZ q)ᶜ := rfl

@[simp, grind =] theorem mem_case2H_iff {q : cycleGraph 5 ↪g G} {u : V} :
    u ∈ case2H q ↔ u ∉ partS q 1 ∧ u ∉ partS q 4 ∧ u ∉ partZ q := by
  simp [case2H, and_assoc]

/-- In Case 2 (`ω(B₀) ≥ n + 1`), `B₂ = B₃ = D₂ = D₃ = ∅`. -/
theorem case2_empty_sets {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum) :
    partB q 2 = ∅ ∧ partB q 3 = ∅ ∧ partD q 2 = ∅ ∧ partD q 3 = ∅ := by
  have h0 := clm_2b2dempty h2k2 hp4k q 0 hb0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Set.eq_empty_of_subset_empty fun _ hx ↦ h0.subset (Or.inl (Or.inl (Or.inl hx)))
  · exact Set.eq_empty_of_subset_empty fun _ hx ↦ h0.subset (Or.inl (Or.inl (Or.inr hx)))
  · exact Set.eq_empty_of_subset_empty fun _ hx ↦ h0.subset (Or.inl (Or.inr hx))
  · exact Set.eq_empty_of_subset_empty (Set.subset_union_right.trans h0.subset)

private lemma cliqueNum_induce_le_one_of_isIndepSet {S : Set V}
    (hS : G.IsIndepSet S) : (G.induce S).cliqueNum ≤ 1 := by
  classical
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
    (le_rfl : (G.induce S).cliqueNum ≤ _)
  rw [← hK.card_eq]
  exact Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab; exact hS (hK_sub ha) (hK_sub hb) hab (hK.isClique ha hb hab)

private lemma unionS_eq_biUnion (q : cycleGraph 5 ↪g G) :
    unionS q = partS q 0 ∪ partS q 1 ∪ partS q 2 ∪ partS q 3 ∪ partS q 4 := by
  ext u
  rw [unionS_def]; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, ?_⟩
  · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;> tauto
  · rintro ((((h | h) | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]

private lemma unionA_subset_unionS (q : cycleGraph 5 ↪g G) : unionA q ⊆ unionS q := by
  intro u hu
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
  exact Set.mem_iUnion.mpr ⟨j, Or.inl hj⟩

private lemma qRange_subset_unionS (q : cycleGraph 5 ↪g G) : qRange q ⊆ unionS q := by
  rintro u ⟨j, rfl⟩
  exact Set.mem_iUnion.mpr ⟨j, Or.inr rfl⟩

/-- Every vertex of `case2H q \ partB q 0` lies in `(S₀ ∪ B₁ ∪ B₄) ∪ (S₂ ∪ S₃ ∪ D ∪ F)`
in Case 2. -/
theorem case2H_sdiff_partB0_subset {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum) :
    case2H q \ partB q 0 ⊆
      (partS q 0 ∪ partB q 1 ∪ partB q 4) ∪
        (partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q) := by
  obtain ⟨hb2, hb3, _, _⟩ := case2_empty_sets h2k2 hp4k q hb0
  intro u ⟨huH, huB0⟩
  rw [mem_case2H_iff] at huH
  obtain ⟨huS1, huS4, huZ⟩ := huH
  have hu_univ : u ∈ (Set.univ : Set V) := trivial
  rw [clm_whole h2k2 q] at hu_univ
  rcases hu_univ with ((((huQ | huA) | huB) | huD) | huF) | huZ'
  · obtain ⟨j, rfl⟩ := huQ
    rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact absurd (Or.inr rfl) huS1
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
    · exact absurd (Or.inr rfl) huS4
  · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp huA
    rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl hjA)))
    · exact absurd (Or.inl hjA) huS1
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hjA))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl hjA))))
    · exact absurd (Or.inl hjA) huS4
  · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp huB
    rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact absurd hjB huB0
    · exact Or.inl (Or.inl (Or.inr hjB))
    · rw [hb2] at hjB; exact hjB.elim
    · rw [hb3] at hjB; exact hjB.elim
    · exact Or.inl (Or.inr hjB)
  · exact Or.inr (Or.inl (Or.inr huD))
  · exact Or.inr (Or.inr huF)
  · exact absurd huZ' huZ

/-- In Case 2, `ω(V \ B₀) ≤ 6 * n + 2`. -/
theorem case2_cliqueNum_compl_partB0_le [Finite V] {n : ℕ} (hn : 1 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : (G.induce (partB q 1)).cliqueNum ≤ n)
    (hb4 : (G.induce (partB q 4)).cliqueNum ≤ n) :
    (G.induce (partB q 0)ᶜ).cliqueNum ≤ 6 * n + 2 := by
  obtain ⟨hb2, hb3, hd2, hd3⟩ := case2_empty_sets h2k2 hp4k q hb0
  have hsub : (partB q 0)ᶜ ⊆
      (partS q 0 ∪ partS q 1 ∪ partS q 2 ∪ partS q 3 ∪ partS q 4) ∪
        (partB q 1 ∪ partB q 4) ∪ (partD q 0 ∪ partD q 1 ∪ partD q 4) ∪
        partF q ∪ partZ q := by
    intro u huB0
    have hu_univ : u ∈ (Set.univ : Set V) := trivial
    rw [clm_whole h2k2 q] at hu_univ
    rcases hu_univ with ((((huQ | huA) | huB) | huD) | huF) | huZ
    · have huS := qRange_subset_unionS q huQ
      rw [unionS_eq_biUnion] at huS
      exact Or.inl (Or.inl (Or.inl (Or.inl huS)))
    · have huS := unionA_subset_unionS q huA
      rw [unionS_eq_biUnion] at huS
      exact Or.inl (Or.inl (Or.inl (Or.inl huS)))
    · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp huB
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
      · exact absurd hjB huB0
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hjB))))
      · rw [hb2] at hjB; exact hjB.elim
      · rw [hb3] at hjB; exact hjB.elim
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hjB))))
    · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp huD
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hjD))))
      · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hjD))))
      · rw [hd2] at hjD; exact hjD.elim
      · rw [hd3] at hjD; exact hjD.elim
      · exact Or.inl (Or.inl (Or.inr (Or.inr hjD)))
    · exact Or.inl (Or.inr huF)
    · exact Or.inr huZ
  have hS_le (i : ZMod 5) : (G.induce (partS q i)).cliqueNum ≤ 1 :=
    cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partS h2k2 q i)
  have hD_le (i : ZMod 5) : (G.induce (partD q i)).cliqueNum ≤ n - 1 :=
    (cliqueNum_induce_mono Set.subset_union_left).trans (clm_dfomega hn hp4k q i)
  have hF_le : (G.induce (partF q)).cliqueNum ≤ n - 1 :=
    (cliqueNum_induce_mono Set.subset_union_right).trans (clm_dfomega hn hp4k q 0)
  have hZ_le : (G.induce (partZ q)).cliqueNum ≤ 1 :=
    cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partZ h2k2 q)
  have h1 := cliqueNum_induce_mono (G := G) hsub
  have h2 := (cliqueNum_induce_union_le (G := G) _ (partZ q)).trans
    (add_le_add
      ((cliqueNum_induce_union_le (G := G) _ (partF q)).trans
        (add_le_add
          ((cliqueNum_induce_union_le (G := G) _ (partD q 0 ∪ partD q 1 ∪ partD q 4)).trans
            (add_le_add
              ((cliqueNum_induce_union_le (G := G) _ (partB q 1 ∪ partB q 4)).trans
                (add_le_add
                  ((cliqueNum_induce_union_le (G := G) _ (partS q 4)).trans
                    (add_le_add
                      ((cliqueNum_induce_union_le (G := G) _ (partS q 3)).trans
                        (add_le_add
                          ((cliqueNum_induce_union_le (G := G) _ (partS q 2)).trans
                            (add_le_add
                              ((cliqueNum_induce_union_le (G := G) (partS q 0) (partS q 1)).trans
                                (add_le_add (hS_le 0) (hS_le 1)))
                              (hS_le 2)))
                          (hS_le 3)))
                      (hS_le 4)))
                  ((cliqueNum_induce_union_le (G := G) (partB q 1) (partB q 4)).trans
                    (add_le_add hb1 hb4))))
              ((cliqueNum_induce_union_le (G := G) (partD q 0 ∪ partD q 1) (partD q 4)).trans
                (add_le_add
                  ((cliqueNum_induce_union_le (G := G) (partD q 0) (partD q 1)).trans
                    (add_le_add (hD_le 0) (hD_le 1)))
                  (hD_le 4)))))
          hF_le))
      hZ_le)
  omega

/-- **Claim 13**: In Case 2, for every `u ∈ Z`,
`ω(N_{B₀}(u)) ≤ n - 1`. -/
theorem clm_case2_zneighbourhoodclique {n : ℕ} (hn : 1 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y)
    (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    {u : V} (hu : u ∈ partZ q) :
    (G.induce {w ∈ partB q 0 | G.Adj u w}).cliqueNum ≤ n - 1 := by
  obtain ⟨hb2, hb3, hd2, hd3⟩ := case2_empty_sets h2k2 hp4k q hb0
  have hex_b : ∃ b ∈ partB q 1, G.Adj u b := by
    by_contra! hanti
    refine hno_comp u (qZMod q 2) (fun h ↦ hu.1 (h ▸ qZMod_mem_qRange q 2)) (Or.inl fun w hw ↦ ?_)
    have hw_univ : w ∈ (Set.univ : Set V) := trivial
    rw [clm_whole h2k2 q] at hw_univ
    rcases hw_univ with ((((hwQ | hwA) | hwB) | hwD) | hwF) | hwZ
    · obtain ⟨j, rfl⟩ := hwQ; exact absurd hw (hu.2 j)
    · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp hwA
      exact absurd hw (isAntiCompleteBetween_partZ_partS h2k2 q j hu (Or.inl hjA))
    · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp hwB
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
      · exact ((hjB.2 2).mpr (by decide)).symm
      · exact absurd hw (hanti w hjB)
      · rw [hb2] at hjB; exact hjB.elim
      · rw [hb3] at hjB; exact hjB.elim
      · exact ((hjB.2 2).mpr (by decide)).symm
    · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hwD
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
      · exact ((hjD.2 2).mpr (by decide)).symm
      · exact ((hjD.2 2).mpr (by decide)).symm
      · rw [hd2] at hjD; exact hjD.elim
      · rw [hd3] at hjD; exact hjD.elim
      · exact ((hjD.2 2).mpr (by decide)).symm
    · exact (hwF.2 2).symm
    · exact absurd hw (isIndepSet_partZ h2k2 q hu hwZ (G.ne_of_adj hw))
  obtain ⟨b, hb, hub⟩ := hex_b
  by_contra! hgt
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
    (S := {w ∈ partB q 0 | G.Adj u w})
    (by omega : n ≤ (G.induce {w ∈ partB q 0 | G.Adj u w}).cliqueNum)
  let p := inducedPathFourOfFour hub ((hb.2 3).mpr (by decide))
    ((qZMod_adj_iff q 3 2).mpr (by decide))
    (hu.2 3) (hu.2 2) (by rw [hb.2]; decide)
  refine not_isNClique_complete_pathGraph_four hp4k p hK fun k w hwK ↦ ?_
  obtain ⟨hwB, huw⟩ := hK_sub hwK
  fin_cases k
  · exact huw
  · exact (clm_bb_succ h2k2 q 0 hwB (Or.inl (Or.inr hb))).symm
  · exact ((hwB.2 3).mpr (by decide)).symm
  · exact ((hwB.2 2).mpr (by decide)).symm

/-- In Case 2, when `7 * n + 2 ≤ G.cliqueNum`, `ω(H) = ω(G)` where `H = V \ (S₁ ∪ S₄ ∪ Z)`. -/
theorem case2_cliqueNum_case2H_eq [Finite V] {n : ℕ} (hn : 1 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y)
    (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : (G.induce (partB q 1)).cliqueNum ≤ n)
    (hb4 : (G.induce (partB q 4)).cliqueNum ≤ n)
    (homega : 7 * n + 2 ≤ G.cliqueNum) :
    (G.induce (case2H q)).cliqueNum = G.cliqueNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
      (le_rfl : (G.induce (case2H q)).cliqueNum ≤ _)
    simpa [hK.card_eq] using hK.isClique.card_le_cliqueNum
  · obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    let KB0 := K.filter fun x ↦ x ∈ partB q 0
    have hcompl_le : (K.filter fun x ↦ x ∈ (partB q 0)ᶜ).card ≤ 6 * n + 2 :=
      (card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ (partB q 0)ᶜ)
        (fun _ _ h ↦ h)).trans (case2_cliqueNum_compl_partB0_le hn h2k2 hp4k q hb0 hb1 hb4)
    have hcov : K ⊆ KB0 ∪ (K.filter fun x ↦ x ∈ (partB q 0)ᶜ) := fun x hx ↦ by
      by_cases h : x ∈ partB q 0 <;> simp [KB0, hx, h]
    have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [hK.card_eq] at hsum
    obtain ⟨L, hL_sub, hL⟩ := Finset.exists_subset_card_eq (s := KB0) (by omega : n ≤ KB0.card)
    have hL_cl : G.IsNClique n L := ⟨fun x hx y hy hxy ↦
      hK.isClique (Finset.mem_filter.mp (hL_sub hx)).1
        (Finset.mem_filter.mp (hL_sub hy)).1 hxy, hL⟩
    have hK_sub_H : (K : Set V) ⊆ case2H q := by
      intro u huK
      rw [mem_case2H_iff]
      have hu_not_B0 : u ∉ partB q 0 → ∀ w ∈ L, u ≠ w := fun huB0 w hwL huw ↦
        huB0 (huw ▸ (Finset.mem_filter.mp (hL_sub hwL)).2)
      refine ⟨?_, ?_, ?_⟩
      · rintro (huA1 | rfl)
        · have hu_ne : u ∉ partB q 0 := fun hB ↦ by
            have h3 := (huA1.2 3).mp ((hB.2 3).mpr (by decide)); revert h3; decide
          have hle := card_filter_le_cliqueNum_induce hL_cl.isClique
            (fun w ↦ w ∈ {w ∈ partB q 0 | G.Adj u w}) (fun _ _ h ↦ h)
          rw [Finset.filter_true_of_mem fun w hwL ↦
            ⟨(Finset.mem_filter.mp (hL_sub hwL)).2,
              hK.isClique huK (Finset.mem_filter.mp (hL_sub hwL)).1 (hu_not_B0 hu_ne w hwL)⟩,
            hL] at hle
          have hclm := clm_neighbourhoodclique hp4k q 0 (u := u) (Or.inl huA1)
          omega
        · obtain ⟨w, hwL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
          have hwB := (Finset.mem_filter.mp (hL_sub hwL)).2
          have hne : qZMod q 1 ≠ w := fun h ↦ hwB.1 (h ▸ qZMod_mem_qRange q 1)
          have hadj := hK.isClique huK (Finset.mem_filter.mp (hL_sub hwL)).1 hne
          rw [G.adj_comm, hwB.2] at hadj; revert hadj; decide
      · rintro (huA4 | rfl)
        · have hu_ne : u ∉ partB q 0 := fun hB ↦ by
            have h2 := (huA4.2 2).mp ((hB.2 2).mpr (by decide)); revert h2; decide
          have hle := card_filter_le_cliqueNum_induce hL_cl.isClique
            (fun w ↦ w ∈ {w ∈ partB q 0 | G.Adj u w}) (fun _ _ h ↦ h)
          rw [Finset.filter_true_of_mem fun w hwL ↦
            ⟨(Finset.mem_filter.mp (hL_sub hwL)).2,
              hK.isClique huK (Finset.mem_filter.mp (hL_sub hwL)).1 (hu_not_B0 hu_ne w hwL)⟩,
            hL] at hle
          have hclm := clm_neighbourhoodclique hp4k q 0 (u := u) (Or.inr huA4)
          omega
        · obtain ⟨w, hwL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
          have hwB := (Finset.mem_filter.mp (hL_sub hwL)).2
          have hne : qZMod q 4 ≠ w := fun h ↦ hwB.1 (h ▸ qZMod_mem_qRange q 4)
          have hadj := hK.isClique huK (Finset.mem_filter.mp (hL_sub hwL)).1 hne
          rw [G.adj_comm, hwB.2] at hadj; revert hadj; decide
      · intro huZ
        have hu_ne : u ∉ partB q 0 := fun hB ↦ huZ.2 0 ((hB.2 0).mpr (by decide))
        have hle := card_filter_le_cliqueNum_induce hL_cl.isClique
          (fun w ↦ w ∈ {w ∈ partB q 0 | G.Adj u w}) (fun _ _ h ↦ h)
        rw [Finset.filter_true_of_mem fun w hwL ↦
          ⟨(Finset.mem_filter.mp (hL_sub hwL)).2,
            hK.isClique huK (Finset.mem_filter.mp (hL_sub hwL)).1 (hu_not_B0 hu_ne w hwL)⟩,
          hL] at hle
        have hclm := clm_case2_zneighbourhoodclique hn h2k2 hp4k hno_comp q hb0 huZ
        omega
    have hle := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ case2H q)
      (fun _ _ h ↦ h)
    rwa [Finset.filter_true_of_mem fun x hx ↦ hK_sub_H hx, hK.card_eq] at hle

end CaseTwoSetup

/-! ### 2. Non-Neighbor Conflict, Complete Core in `B₀`, and `χ(H) = ω(H) → χ(G) = ω(G)` -/

section CaseTwoCoreAndReduction

variable {V : Type*} {G : SimpleGraph V}

/-- **Claim 14**: If `K ⊆ B₀` is an `(n + 2)`-clique, `a₁, a₂ ∈ S₂ ∪ S₃ ∪ D ∪ F`, and
distinct vertices `b₁ ≠ b₂` in `K` satisfy `¬ G.Adj a₁ b₁` and `¬ G.Adj a₂ b₂`, then
`G.Adj a₁ a₂`. (The distinctness hypothesis `b₁ ≠ b₂` is implicit in `main.tex` lines 512–514
and required for the conclusion.) -/
theorem clm_case2_diffnonneighbour {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    {K : Finset V} (hK_sub : (K : Set V) ⊆ partB q 0) (hK : G.IsNClique (n + 2) K)
    {a₁ a₂ : V}
    (ha₁ : a₁ ∈ partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q)
    (ha₂ : a₂ ∈ partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ K) (hb₂ : b₂ ∈ K) (hb : b₁ ≠ b₂)
    (hna₁ : ¬ G.Adj a₁ b₁) (hna₂ : ¬ G.Adj a₂ b₂) :
    G.Adj a₁ a₂ := by
  classical
  have to_nonnbr {a : V} (ha : a ∈ partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q) :
      G.IsIndepSet {w ∈ partB q 0 | ¬ G.Adj a w} := by
    rcases ha with (((hS2 | hS3) | hD) | hF)
    · rcases hS2 with hA2 | rfl
      · exact clm_nonneighbourhoodstable h2k2 q 0
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA2)))))
      · exact fun w hw ↦ False.elim (hw.2 ((hw.1.2 2).mpr (by decide)).symm)
    · rcases hS3 with hA3 | rfl
      · exact clm_nonneighbourhoodstable h2k2 q 0
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA3)))))
      · exact fun w hw ↦ False.elim (hw.2 ((hw.1.2 3).mpr (by decide)).symm)
    · exact clm_nonneighbourhoodstable h2k2 q 0 (Or.inl (Or.inr hD))
    · exact clm_nonneighbourhoodstable h2k2 q 0 (Or.inr hF)
  have ha₁b₂ : G.Adj a₁ b₂ := by
    by_contra hna
    exact to_nonnbr ha₁ ⟨hK_sub hb₁, hna₁⟩ ⟨hK_sub hb₂, hna⟩ hb (hK.isClique hb₁ hb₂ hb)
  have ha₂b₁ : G.Adj a₂ b₁ := by
    by_contra hna
    exact to_nonnbr ha₂ ⟨hK_sub hb₂, hna₂⟩ ⟨hK_sub hb₁, hna⟩ hb.symm (hK.isClique hb₂ hb₁ hb.symm)
  by_contra hna₁₂
  let L : Finset V := (K.erase b₁).erase b₂
  have hb₂_mem : b₂ ∈ K.erase b₁ := Finset.mem_erase.mpr ⟨hb.symm, hb₂⟩
  have hL_card : L.card = n := by
    rw [Finset.card_erase_of_mem hb₂_mem, Finset.card_erase_of_mem hb₁, hK.card_eq]
    omega
  have hL_cl : G.IsNClique n L :=
    ⟨fun x hx y hy hxy ↦ hK.isClique (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hxy, hL_card⟩
  let p := inducedPathFourOfFour ha₁b₂ (hK.isClique hb₂ hb₁ hb.symm) ha₂b₁.symm
    hna₁ hna₁₂ (fun h ↦ hna₂ h.symm)
  refine not_isNClique_complete_pathGraph_four hp4k p hL_cl fun k w hwL ↦ ?_
  have hwK : w ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwL)
  have hwb₁ : w ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwL)).1
  have hwb₂ : w ≠ b₂ := (Finset.mem_erase.mp hwL).1
  have ha₁w : G.Adj a₁ w := by
    by_contra hna
    exact to_nonnbr ha₁ ⟨hK_sub hb₁, hna₁⟩ ⟨hK_sub hwK, hna⟩ hwb₁.symm
      (hK.isClique hb₁ hwK hwb₁.symm)
  have ha₂w : G.Adj a₂ w := by
    by_contra hna
    exact to_nonnbr ha₂ ⟨hK_sub hb₂, hna₂⟩ ⟨hK_sub hwK, hna⟩ hwb₂.symm
      (hK.isClique hb₂ hwK hwb₂.symm)
  fin_cases k
  exacts [ha₁w, hK.isClique hb₂ hwK hwb₂.symm, hK.isClique hb₁ hwK hwb₁.symm, ha₂w]

/-- **Claim 15**: If `K ⊆ B₀` is a clique on `m` vertices
with `4 * n - 1 ≤ m`, then at least `m - (4 * n - 2)` vertices in `K` are complete to `H \ B₀`. -/
theorem clm_case2_omegaofcomplete [Finite V] {n m : ℕ} (hn : 1 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    {K : Finset V} (hK_sub : (K : Set V) ⊆ partB q 0) (hK : G.IsNClique m K)
    (hm : 4 * n - 1 ≤ m) [DecidablePred fun b ↦ ∀ w ∈ case2H q \ partB q 0, G.Adj b w] :
    m - (4 * n - 2) ≤ (K.filter fun b ↦ ∀ w ∈ case2H q \ partB q 0, G.Adj b w).card := by
  classical
  let Kbad := K.filter fun b ↦ ¬ ∀ w ∈ case2H q \ partB q 0, G.Adj b w
  suffices hbad_le : Kbad.card ≤ 4 * n - 2 by
    have hcov : K ⊆ (K.filter fun b ↦ ∀ w ∈ case2H q \ partB q 0, G.Adj b w) ∪ Kbad :=
      fun b hb ↦ by
        simp only [Kbad, Finset.mem_union, Finset.mem_filter, hb, true_and]
        exact em _
    have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [hK.card_eq] at hsum; omega
  by_contra! hbad_gt
  obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq (s := Kbad)
    (by omega : 4 * n - 1 ≤ Kbad.card)
  have hex_a : ∀ b ∈ B', ∃ a ∈ partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q, ¬ G.Adj a b := by
    intro b hbB'
    have hbKbad := hB'_sub hbB'
    obtain ⟨hbK, hnotall⟩ := Finset.mem_filter.mp hbKbad
    push Not at hnotall
    obtain ⟨a, haH, hnab⟩ := hnotall
    rcases case2H_sdiff_partB0_subset h2k2 hp4k q hb0 haH with ha_comp | ha_rest
    · exfalso
      apply hnab
      rcases ha_comp with (haS0 | haB1) | haB4
      · exact clm_bb_succ h2k2 q 0 (hK_sub hbK) (Or.inr haS0)
      · exact clm_bb_succ h2k2 q 0 (hK_sub hbK) (Or.inl (Or.inr haB1))
      · exact clm_bb_succ h2k2 q 0 (hK_sub hbK)
          (Or.inl (Or.inl (by convert haB4 using 2; decide)))
    · exact ⟨a, ha_rest, fun hadj ↦ hnab hadj.symm⟩
  choose f hf_mem hf_nadj using fun x : B' ↦ hex_a x.1 x.2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hne_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
    have hxK : x.1 ∈ K := (Finset.mem_filter.mp (hB'_sub x.2)).1
    have hyK : y.1 ∈ K := (Finset.mem_filter.mp (hB'_sub y.2)).1
    -- Extend `{x.1, y.1}` inside `K` to an `(n + 2)`-clique `K₂`
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq (s := K \ {x.1, y.1})
      (by rw [Finset.card_sdiff_of_subset (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption),
        Finset.card_pair hne_val, hK.card_eq]; omega : n ≤ (K \ {x.1, y.1}).card)
    let K₂ := insert x.1 (insert y.1 R)
    have hx_not_R : x.1 ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hR_sub h)).2 (by simp)
    have hy_not_R : y.1 ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hR_sub h)).2 (by simp)
    have hK₂_sub : (K₂ : Set V) ⊆ partB q 0 := by
      intro z hz
      simp only [K₂, Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hzR
      exacts [hK_sub hxK, hK_sub hyK, hK_sub (Finset.mem_sdiff.mp (hR_sub hzR)).1]
    have hK₂_cl : G.IsNClique (n + 2) K₂ := by
      refine ⟨fun u hu v hv huv ↦ hK.isClique ?_ ?_ huv, ?_⟩
      · change u ∈ insert x.1 (insert y.1 R) at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | rfl | huR
        exacts [hxK, hyK, (Finset.mem_sdiff.mp (hR_sub huR)).1]
      · change v ∈ insert x.1 (insert y.1 R) at hv
        simp only [Finset.mem_insert] at hv
        rcases hv with rfl | rfl | hvR
        exacts [hxK, hyK, (Finset.mem_sdiff.mp (hR_sub hvR)).1]
      · dsimp [K₂]
        rw [Finset.card_insert_of_notMem (by simp [hne_val, hx_not_R]),
          Finset.card_insert_of_notMem hy_not_R, hR_card]
    have hadj := clm_case2_diffnonneighbour h2k2 hp4k q hK₂_sub hK₂_cl (hf_mem x) (hf_mem y)
      (by simp [K₂]) (by simp [K₂]) hne_val (hf_nadj x) (hf_nadj y)
    rw [hxy] at hadj
    exact G.loopless.irrefl _ hadj
  let Aset : Finset V := B'.attach.image f
  have hA_card : Aset.card = 4 * n - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hB'_card]
  have hA_cl : G.IsNClique (4 * n - 1) Aset := by
    refine ⟨fun u hu v hv huv ↦ ?_, hA_card⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
    have hne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr fun h ↦ huv (congrArg f h)
    have hxK : x.1 ∈ K := (Finset.mem_filter.mp (hB'_sub x.2)).1
    have hyK : y.1 ∈ K := (Finset.mem_filter.mp (hB'_sub y.2)).1
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq (s := K \ {x.1, y.1})
      (by rw [Finset.card_sdiff_of_subset (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption),
        Finset.card_pair hne, hK.card_eq]; omega : n ≤ (K \ {x.1, y.1}).card)
    let K₂ := insert x.1 (insert y.1 R)
    have hx_not_R : x.1 ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hR_sub h)).2 (by simp)
    have hy_not_R : y.1 ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hR_sub h)).2 (by simp)
    have hK₂_sub : (K₂ : Set V) ⊆ partB q 0 := by
      intro z hz
      simp only [K₂, Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | rfl | hzR
      exacts [hK_sub hxK, hK_sub hyK, hK_sub (Finset.mem_sdiff.mp (hR_sub hzR)).1]
    have hK₂_cl : G.IsNClique (n + 2) K₂ := by
      refine ⟨fun u hu v hv huv ↦ hK.isClique ?_ ?_ huv, ?_⟩
      · change u ∈ insert x.1 (insert y.1 R) at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | rfl | huR
        exacts [hxK, hyK, (Finset.mem_sdiff.mp (hR_sub huR)).1]
      · change v ∈ insert x.1 (insert y.1 R) at hv
        simp only [Finset.mem_insert] at hv
        rcases hv with rfl | rfl | hvR
        exacts [hxK, hyK, (Finset.mem_sdiff.mp (hR_sub hvR)).1]
      · dsimp [K₂]
        rw [Finset.card_insert_of_notMem (by simp [hne, hx_not_R]),
          Finset.card_insert_of_notMem hy_not_R, hR_card]
    exact clm_case2_diffnonneighbour h2k2 hp4k q hK₂_sub hK₂_cl (hf_mem x) (hf_mem y)
      (by simp [K₂]) (by simp [K₂]) hne (hf_nadj x) (hf_nadj y)
  have hA_sub : (Aset : Set V) ⊆ partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hf_mem x
  have hle_omega : (Aset.filter fun _ ↦ True).card ≤
      (G.induce (partS q 2 ∪ partS q 3 ∪ unionD q ∪ partF q)).cliqueNum :=
    card_filter_le_cliqueNum_induce hA_cl.isClique (fun _ ↦ True) (fun x hx _ ↦ hA_sub hx)
  rw [Finset.filter_true, hA_card] at hle_omega
  have hS2_le := cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partS h2k2 q 2)
  have hS3_le := cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partS h2k2 q 3)
  have hD_le (i : ZMod 5) : (G.induce (partD q i)).cliqueNum ≤ n - 1 :=
    (cliqueNum_induce_mono Set.subset_union_left).trans (clm_dfomega hn hp4k q i)
  have hF_le : (G.induce (partF q)).cliqueNum ≤ n - 1 :=
    (cliqueNum_induce_mono Set.subset_union_right).trans (clm_dfomega hn hp4k q 0)
  have hunionD_sub : unionD q ⊆ partD q 0 ∪ partD q 1 ∪ partD q 4 := by
    intro u hu
    obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hu
    rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl hjD)
    · exact Or.inl (Or.inr hjD)
    · rw [(case2_empty_sets h2k2 hp4k q hb0).2.2.1] at hjD; exact hjD.elim
    · rw [(case2_empty_sets h2k2 hp4k q hb0).2.2.2] at hjD; exact hjD.elim
    · exact Or.inr hjD
  have h_ub := (cliqueNum_induce_union_le (G := G) _ (partF q)).trans
    (add_le_add
      ((cliqueNum_induce_union_le (G := G) _ (unionD q)).trans
        (add_le_add
          ((cliqueNum_induce_union_le (G := G) (partS q 2) (partS q 3)).trans
            (add_le_add hS2_le hS3_le))
          ((cliqueNum_induce_mono hunionD_sub).trans
            ((cliqueNum_induce_union_le (G := G) _ (partD q 4)).trans
              (add_le_add
                ((cliqueNum_induce_union_le (G := G) (partD q 0) (partD q 1)).trans
                  (add_le_add (hD_le 0) (hD_le 1)))
                (hD_le 4))))))
      hF_le)
  omega

/-- Embedding `p4JoinClique (n - 1)` plus an extra universal vertex `v₀` yields `p4JoinClique n`. -/
theorem not_isInducedSubgraphFree_p4JoinClique_of_nbr {n : ℕ} (hn : 2 ≤ n) (v₀ : V)
    {S : Set V} (hS : ∀ w ∈ S, G.Adj v₀ w)
    (hnot : ¬ (G.induce S).IsInducedSubgraphFree (p4JoinClique (n - 1))) :
    ¬ G.IsInducedSubgraphFree (p4JoinClique n) := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnot
  obtain ⟨f⟩ := hnot
  have hv₀_not_S : v₀ ∉ S := fun hv₀S ↦ G.loopless.irrefl v₀ (hS v₀ hv₀S)
  let fn : Fin 4 ⊕ Fin n → V := fun
    | .inl i => (f (.inl i)).1
    | .inr j => if hj : j.val < n - 1 then (f (.inr ⟨j.val, hj⟩)).1 else v₀
  have hfn_inj : Function.Injective fn := by
    intro x y h
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [fn] at h
    · exact congrArg Sum.inl (Sum.inl_injective (f.injective (Subtype.ext h)))
    · by_cases hj₂ : j₂.val < n - 1 <;> simp only [hj₂, ↓reduceDIte] at h
      · nomatch f.injective (Subtype.ext h)
      · exact absurd (h ▸ (f (.inl i₁)).2) hv₀_not_S
    · by_cases hj₁ : j₁.val < n - 1 <;> simp only [hj₁, ↓reduceDIte] at h
      · nomatch f.injective (Subtype.ext h)
      · exact absurd (h.symm ▸ (f (.inl i₂)).2) hv₀_not_S
    · by_cases hj₁ : j₁.val < n - 1 <;> by_cases hj₂ : j₂.val < n - 1 <;>
        simp only [hj₁, hj₂, ↓reduceDIte] at h
      · have heq := Sum.inr_injective (f.injective (Subtype.ext h))
        exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) heq))
      · exact absurd (h ▸ (f (.inr ⟨j₁.val, hj₁⟩)).2) hv₀_not_S
      · exact absurd (h.symm ▸ (f (.inr ⟨j₂.val, hj₂⟩)).2) hv₀_not_S
      · exact congrArg Sum.inr (Fin.ext (by omega))
  let emb : p4JoinClique n ↪g G :=
    { toEmbedding := ⟨fn, hfn_inj⟩
      map_rel_iff' {x y} := by
        change G.Adj (fn x) (fn y) ↔ (p4JoinClique n).Adj x y
        rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [fn]
        · exact f.map_adj_iff
        · by_cases hj₂ : j₂.val < n - 1 <;> simp only [hj₂, ↓reduceDIte]
          · exact f.map_adj_iff.trans (by simp)
          · exact iff_of_true (hS _ (f (.inl i₁)).2).symm (by simp)
        · by_cases hj₁ : j₁.val < n - 1 <;> simp only [hj₁, ↓reduceDIte]
          · exact f.map_adj_iff.trans (by simp)
          · exact iff_of_true (hS _ (f (.inl i₂)).2) (by simp)
        · by_cases hj₁ : j₁.val < n - 1 <;> by_cases hj₂ : j₂.val < n - 1 <;>
            simp only [hj₁, hj₂, ↓reduceDIte]
          · exact f.map_adj_iff.trans (by simp [Fin.ext_iff])
          · exact iff_of_true (hS _ (f (.inr ⟨j₁.val, hj₁⟩)).2).symm
              (by simp [show j₁ ≠ j₂ from fun h ↦ hj₂ (h ▸ hj₁)])
          · exact iff_of_true (hS _ (f (.inr ⟨j₂.val, hj₂⟩)).2)
              (by simp [show j₁ ≠ j₂ from fun h ↦ hj₁ (h ▸ hj₂)])
          · have heq : j₁ = j₂ := Fin.ext (by omega)
            subst heq; simp }
  exact fun hfree ↦ hfree ⟨emb⟩

/-- **Claim 16**: In Case 2, if `χ(H) = ω(H)`, then `χ(G) = ω(G)`. -/
theorem clm_case2_htog.{u} {V : Type u} [Finite V] {G : SimpleGraph V} {n g_prev : ℕ}
    (hn : 2 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_ah : ¬ HasAntiholeGe G 6)
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y)
    (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : (G.induce (partB q 1)).cliqueNum ≤ n)
    (hb4 : (G.induce (partB q 4)).cliqueNum ≤ n)
    (homega : max g_prev (4 * n + 2) + 10 * n ≤ G.cliqueNum)
    (ih : ∀ (W : Type u) [Finite W] (H' : SimpleGraph W),
      H'.IsInducedSubgraphFree twoK2Graph →
      H'.IsInducedSubgraphFree (p4JoinClique (n - 1)) →
      ¬ HasAntiholeGe H' 6 →
      g_prev ≤ H'.cliqueNum →
      H'.chromaticNumber = (H'.cliqueNum : ℕ∞))
    (hchiH : (G.induce (case2H q)).chromaticNumber =
      ((G.induce (case2H q)).cliqueNum : ℕ∞)) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  classical
  refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
  rw [chromaticNumber_le_iff_colorable]
  have hn1 : 1 ≤ n := by omega
  have homega_7 : 7 * n + 2 ≤ G.cliqueNum := by omega
  have homegaH_eq : (G.induce (case2H q)).cliqueNum = G.cliqueNum :=
    case2_cliqueNum_case2H_eq hn1 h2k2 hp4k hno_comp q hb0 hb1 hb4 homega_7
  have hG_le_B0 : G.cliqueNum ≤ (G.induce (partB q 0)).cliqueNum + (6 * n + 2) := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have h1 := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ partB q 0)
      (fun _ _ h ↦ h)
    have h2 := (card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ (partB q 0)ᶜ)
      (fun _ _ h ↦ h)).trans (case2_cliqueNum_compl_partB0_le hn1 h2k2 hp4k q hb0 hb1 hb4)
    have hcov : K ⊆ (K.filter fun x ↦ x ∈ partB q 0) ∪ (K.filter fun x ↦ x ∈ (partB q 0)ᶜ) :=
      fun x hx ↦ by by_cases h : x ∈ partB q 0 <;> simp [hx, h]
    have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [hK.card_eq] at hsum; omega
  set t : ℕ := max g_prev (4 * n + 2)
  have ht_ge_g : g_prev ≤ t := le_max_left _ _
  have ht_ge_4n2 : 4 * n + 2 ≤ t := le_max_right _ _
  have ht_omega : t + 10 * n ≤ G.cliqueNum := homega
  have ht_le_B0' := ht_omega.trans hG_le_B0
  have ht_le_B0 : t + (4 * n - 2) ≤ (G.induce (partB q 0)).cliqueNum := by omega
  obtain ⟨K₀, hK₀_sub, hK₀⟩ := exists_isNClique_subset_of_le_cliqueNum ht_le_B0
  let K : Finset V := K₀.filter fun b ↦ ∀ w ∈ case2H q \ partB q 0, G.Adj b w
  have hK_card_ge : t ≤ K.card := by
    have hclm := clm_case2_omegaofcomplete hn1 h2k2 hp4k q hb0 hK₀_sub hK₀
      (by omega : 4 * n - 1 ≤ t + (4 * n - 2))
    change t ≤ (K₀.filter fun b ↦ ∀ w ∈ case2H q \ partB q 0, G.Adj b w).card
    omega
  obtain ⟨K', hK'_sub, hK'_card⟩ := Finset.exists_subset_card_eq hK_card_ge
  have hK'_sub_B0 : (K' : Set V) ⊆ partB q 0 := fun x hx ↦
    hK₀_sub (Finset.filter_subset _ K₀ (hK'_sub hx))
  have hK'_comp : ∀ b ∈ K', ∀ w ∈ case2H q \ partB q 0, G.Adj b w := fun b hb ↦
    (Finset.mem_filter.mp (hK'_sub hb)).2
  have hK'_cl : G.IsNClique t K' := ⟨fun x hx y hy hxy ↦
    hK₀.isClique (Finset.filter_subset _ K₀ (hK'_sub hx))
      (Finset.filter_subset _ K₀ (hK'_sub hy)) hxy, hK'_card⟩
  have hcolH : (G.induce (case2H q)).Colorable G.cliqueNum := by
    rw [← homegaH_eq, ← chromaticNumber_le_iff_colorable, hchiH]
  obtain ⟨c⟩ := hcolH
  have hK'_sub_H : ∀ x ∈ K', x ∈ case2H q := fun x hx ↦ by
    have hxB := hK'_sub_B0 hx
    rw [mem_case2H_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (hA1 | rfl)
      · have h3 := (hA1.2 3).mp ((hxB.2 3).mpr (by decide)); revert h3; decide
      · exact hxB.1 (qZMod_mem_qRange q 1)
    · rintro (hA4 | rfl)
      · have h2 := (hA4.2 2).mp ((hxB.2 2).mpr (by decide)); revert h2; decide
      · exact hxB.1 (qZMod_mem_qRange q 4)
    · intro hZ; exact hZ.2 0 ((hxB.2 0).mpr (by decide))
  let CK : Finset (Fin G.cliqueNum) := K'.attach.image fun x ↦ c ⟨x.1, hK'_sub_H x.1 x.2⟩
  have hCK_inj : Function.Injective (fun x : K' ↦ c ⟨x.1, hK'_sub_H x.1 x.2⟩) := by
    intro x y h
    by_contra hne
    have hne_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
    exact c.valid (show (G.induce (case2H q)).Adj ⟨x.1, hK'_sub_H x.1 x.2⟩
      ⟨y.1, hK'_sub_H y.1 y.2⟩ from hK'_cl.isClique x.2 y.2 hne_val) h
  have hCK_card : CK.card = t := by
    rw [Finset.card_image_of_injective _ hCK_inj, Finset.card_attach, hK'_card]
  have ht_le_omega : t ≤ G.cliqueNum := by omega
  let L : Set V := {u : V | ∃ hu : u ∈ case2H q, c ⟨u, hu⟩ ∈ CK}
  let M : Set V := case2H q \ L
  have hL_sub_B0 : L ⊆ partB q 0 := by
    rintro u ⟨huH, hcu⟩
    by_contra huB0
    obtain ⟨x, -, hx_eq⟩ := Finset.mem_image.mp hcu
    have hne_ux : u ≠ x.1 := fun h ↦ huB0 (h ▸ hK'_sub_B0 x.2)
    have hadj : G.Adj u x.1 := (hK'_comp x.1 x.2 u ⟨huH, huB0⟩).symm
    exact c.valid (show (G.induce (case2H q)).Adj ⟨u, huH⟩ ⟨x.1, hK'_sub_H x.1 x.2⟩ from hadj)
      hx_eq.symm
  have hK'_sub_L : (K' : Set V) ⊆ L := fun x hx ↦
    ⟨hK'_sub_H x hx, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hL_col_t : (G.induce L).Colorable t := by
    let eCK : CK ≃ Fin t := CK.equivFin.trans (finCongr hCK_card)
    refine ⟨Coloring.mk (fun x : L ↦ eCK ⟨c ⟨x.1, x.2.1⟩, x.2.2⟩) ?_⟩
    intro x y hxy heq
    have hceq : c ⟨x.1, x.2.1⟩ = c ⟨y.1, y.2.1⟩ :=
      congrArg Subtype.val (eCK.injective heq)
    exact c.valid (show (G.induce (case2H q)).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ from hxy) hceq
  have hM_col : (G.induce M).Colorable (G.cliqueNum - t) := by
    let rem : Finset (Fin G.cliqueNum) := Finset.univ \ CK
    have hrem_card : rem.card = G.cliqueNum - t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ CK), Finset.card_univ,
        Fintype.card_fin, hCK_card]
    let eRem : rem ≃ Fin (G.cliqueNum - t) :=
      rem.equivFin.trans (finCongr hrem_card)
    have hmem_rem (x : M) : c ⟨x.1, x.2.1⟩ ∈ rem := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hCK ↦ x.2.2 ⟨x.2.1, hCK⟩⟩
    refine ⟨Coloring.mk (fun x : M ↦ eRem ⟨c ⟨x.1, x.2.1⟩, hmem_rem x⟩) ?_⟩
    intro x y hxy heq
    have hceq : c ⟨x.1, x.2.1⟩ = c ⟨y.1, y.2.1⟩ :=
      congrArg Subtype.val (eRem.injective heq)
    exact c.valid (show (G.induce (case2H q)).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ from hxy) hceq
  let Wset : Set V := L ∪ partS q 1 ∪ partS q 4 ∪ partZ q
  have hW_omega_eq : (G.induce Wset).cliqueNum = t := by
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      obtain ⟨R, hR_sub, hR⟩ := exists_isNClique_subset_of_le_cliqueNum (S := Wset)
        (by omega : t + 1 ≤ (G.induce Wset).cliqueNum)
      let RL := R.filter fun x ↦ x ∈ L
      have hS1_le := card_filter_le_cliqueNum_induce hR.isClique (fun x ↦ x ∈ partS q 1)
        (fun _ _ h ↦ h)
      have hS1_le1 :=
        hS1_le.trans (cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partS h2k2 q 1))
      have hS4_le := card_filter_le_cliqueNum_induce hR.isClique (fun x ↦ x ∈ partS q 4)
        (fun _ _ h ↦ h)
      have hS4_le1 :=
        hS4_le.trans (cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partS h2k2 q 4))
      have hZ_le := card_filter_le_cliqueNum_induce hR.isClique (fun x ↦ x ∈ partZ q)
        (fun _ _ h ↦ h)
      have hZ_le1 := hZ_le.trans (cliqueNum_induce_le_one_of_isIndepSet (isIndepSet_partZ h2k2 q))
      have hcov : R ⊆ RL ∪ (R.filter fun x ↦ x ∈ partS q 1) ∪
          (R.filter fun x ↦ x ∈ partS q 4) ∪ (R.filter fun x ↦ x ∈ partZ q) := fun x hx ↦ by
        rcases hR_sub hx with ((hxL | hxS1) | hxS4) | hxZ <;> simp [RL, *]
      have hsum := (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans
          (add_le_add ((Finset.card_union_le _ _).trans
            (add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
      rw [hR.card_eq] at hsum
      obtain ⟨Rsub, hRsub_sub, hRsub_card⟩ := Finset.exists_subset_card_eq (s := RL)
        (by omega : n ≤ RL.card)
      have hRsub_cl : G.IsNClique n Rsub := ⟨fun x hx y hy hxy ↦
        hR.isClique (Finset.mem_filter.mp (hRsub_sub hx)).1
          (Finset.mem_filter.mp (hRsub_sub hy)).1 hxy, hRsub_card⟩
      have hnot_sub_L : ¬ (R : Set V) ⊆ L := fun hsub ↦ by
        have hle := card_filter_le_cliqueNum_induce hR.isClique (fun x ↦ x ∈ L) (fun _ _ h ↦ h)
        rw [Finset.filter_true_of_mem fun x hx ↦ hsub hx, hR.card_eq] at hle
        have hL_le_t : (G.induce L).cliqueNum ≤ t := by
          obtain ⟨KL, hKL⟩ := (G.induce L).exists_isNClique_cliqueNum
          have hle' : (G.induce L).chromaticNumber ≤ (t : ℕ∞) :=
            chromaticNumber_le_iff_colorable.mpr hL_col_t
          have hcl_le : (KL.card : ℕ∞) ≤ (G.induce L).chromaticNumber :=
            hKL.isClique.card_le_chromaticNumber
          rw [hKL.card_eq] at hcl_le
          exact_mod_cast hcl_le.trans hle'
        omega
      obtain ⟨u, huR, huL⟩ := Set.not_subset.mp hnot_sub_L
      have hu_ne_L : ∀ w ∈ Rsub, u ≠ w := fun w hw huw ↦
        huL (huw ▸ (Finset.mem_filter.mp (hRsub_sub hw)).2)
      have hle_nbr (S' : Set V) (hsub_S' : ∀ w ∈ Rsub, w ∈ S') :
          n ≤ (G.induce S').cliqueNum := by
        have hle := card_filter_le_cliqueNum_induce hRsub_cl.isClique (fun w ↦ w ∈ S')
          (fun _ _ h ↦ h)
        rwa [Finset.filter_true_of_mem hsub_S', hRsub_card] at hle
      rcases hR_sub huR with ((huL' | huS1) | huS4) | huZ
      · exact absurd huL' huL
      · have hle := hle_nbr {w ∈ partB q 0 | G.Adj u w} fun w hw ↦
          ⟨hL_sub_B0 (Finset.mem_filter.mp (hRsub_sub hw)).2,
            hR.isClique huR (Finset.mem_filter.mp (hRsub_sub hw)).1 (hu_ne_L w hw)⟩
        rcases huS1 with hA1 | rfl
        · have := clm_neighbourhoodclique hp4k q 0 (u := u) (Or.inl hA1); omega
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Rsub.card)
          have hwB := hL_sub_B0 (Finset.mem_filter.mp (hRsub_sub hw)).2
          have hadj := hR.isClique huR (Finset.mem_filter.mp (hRsub_sub hw)).1 (hu_ne_L w hw)
          rw [G.adj_comm, hwB.2] at hadj; revert hadj; decide
      · have hle := hle_nbr {w ∈ partB q 0 | G.Adj u w} fun w hw ↦
          ⟨hL_sub_B0 (Finset.mem_filter.mp (hRsub_sub hw)).2,
            hR.isClique huR (Finset.mem_filter.mp (hRsub_sub hw)).1 (hu_ne_L w hw)⟩
        rcases huS4 with hA4 | rfl
        · have := clm_neighbourhoodclique hp4k q 0 (u := u) (Or.inr hA4); omega
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Rsub.card)
          have hwB := hL_sub_B0 (Finset.mem_filter.mp (hRsub_sub hw)).2
          have hadj := hR.isClique huR (Finset.mem_filter.mp (hRsub_sub hw)).1 (hu_ne_L w hw)
          rw [G.adj_comm, hwB.2] at hadj; revert hadj; decide
      · have hle := hle_nbr {w ∈ partB q 0 | G.Adj u w} fun w hw ↦
          ⟨hL_sub_B0 (Finset.mem_filter.mp (hRsub_sub hw)).2,
            hR.isClique huR (Finset.mem_filter.mp (hRsub_sub hw)).1 (hu_ne_L w hw)⟩
        have := clm_case2_zneighbourhoodclique hn1 h2k2 hp4k hno_comp q hb0 huZ; omega
    · have hsubW : ∀ x ∈ K', x ∈ Wset := fun x hx ↦ Or.inl (Or.inl (Or.inl (hK'_sub_L hx)))
      have hle := card_filter_le_cliqueNum_induce hK'_cl.isClique (fun x ↦ x ∈ Wset)
        (fun _ _ h ↦ h)
      rw [Finset.filter_true_of_mem hsubW, hK'_card] at hle
      exact hle
  have hW_p4k : (G.induce Wset).IsInducedSubgraphFree (p4JoinClique (n - 1)) := by
    rintro ⟨f⟩
    by_cases hexZ : ∃ i : Fin 4 ⊕ Fin (n - 1), (f i).1 ∈ partZ q
    · obtain ⟨i₀, hi₀Z⟩ := hexZ
      -- In `p4JoinClique (n - 1)`, every vertex has a clique of size `n` in its neighborhood
      have hex_cl_nbr : ∃ S₀ : Finset (Fin 4 ⊕ Fin (n - 1)),
          (p4JoinClique (n - 1)).IsNClique n S₀ ∧
            ∀ y ∈ S₀, (p4JoinClique (n - 1)).Adj i₀ y := by
        rcases i₀ with i | j
        · let nb : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
          have hnb_adj : (p4JoinClique (n - 1)).Adj (.inl i) (.inl nb) := by
            fin_cases i <;> rw [p4JoinClique_adj_inl] <;> decide
          have hnb_ne : i ≠ nb := fun h ↦ (p4JoinClique (n - 1)).loopless.irrefl (.inl i)
            (h ▸ hnb_adj)
          let S₀ : Finset (Fin 4 ⊕ Fin (n - 1)) :=
            insert (.inl nb) (Finset.univ.image Sum.inr)
          refine ⟨S₀, ⟨fun a ha b hb hab ↦ ?_, ?_⟩, fun y hy ↦ ?_⟩
          · change a ∈ insert (.inl nb) (Finset.univ.image Sum.inr) at ha
            change b ∈ insert (.inl nb) (Finset.univ.image Sum.inr) at hb
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
            rcases ha with rfl | ⟨j₁, rfl⟩ <;> rcases hb with rfl | ⟨j₂, rfl⟩
            exacts [absurd rfl hab, by simp, by simp,
              by simp [show j₁ ≠ j₂ from fun h ↦ hab (congrArg Sum.inr h)]]
          · dsimp [S₀]
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_univ, Fintype.card_fin]
            omega
          · change y ∈ insert (.inl nb) (Finset.univ.image Sum.inr) at hy
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
            rcases hy with rfl | ⟨j', rfl⟩
            exacts [hnb_adj, by simp]
        · let S₀ : Finset (Fin 4 ⊕ Fin (n - 1)) :=
            insert (.inl 0) (insert (.inl 1)
              ((Finset.univ.erase j).image Sum.inr))
          refine ⟨S₀, ⟨fun a ha b hb hab ↦ ?_, ?_⟩, fun y hy ↦ ?_⟩
          · change a ∈ insert (.inl 0) (insert (.inl 1) ((Finset.univ.erase j).image Sum.inr)) at ha
            change b ∈ insert (.inl 0) (insert (.inl 1) ((Finset.univ.erase j).image Sum.inr)) at hb
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
              Finset.mem_univ, and_true] at ha hb
            rcases ha with rfl | rfl | ⟨j₁, _, rfl⟩ <;>
              rcases hb with rfl | rfl | ⟨j₂, _, rfl⟩
            exacts [absurd rfl hab, p4JoinClique_adj_inl.mpr (by decide),
              by simp, p4JoinClique_adj_inl.mpr (by decide),
              absurd rfl hab, by simp,
              by simp, by simp, by simp [show j₁ ≠ j₂ from fun h ↦ hab (congrArg Sum.inr h)]]
          · dsimp [S₀]
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            omega
          · change y ∈ insert (.inl 0) (insert (.inl 1) ((Finset.univ.erase j).image Sum.inr)) at hy
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
              Finset.mem_univ, and_true] at hy
            rcases hy with rfl | rfl | ⟨j', hj', rfl⟩
            exacts [by simp, by simp, by simp [hj'.symm]]
      obtain ⟨S₀, hS₀_cl, hS₀_adj⟩ := hex_cl_nbr
      let K_nbr : Finset V := S₀.image fun y ↦ (f y).1
      have hK_nbr_card : K_nbr.card = n := by
        rw [Finset.card_image_of_injective _
          (fun a b h ↦ f.injective (Subtype.ext h)), hS₀_cl.card_eq]
      have hK_nbr_sub : (K_nbr : Set V) ⊆ {w ∈ partB q 0 | G.Adj (f i₀).1 w} := by
        intro w hw
        obtain ⟨y, hyS₀, rfl⟩ := Finset.mem_image.mp hw
        have hadj : G.Adj (f i₀).1 (f y).1 := f.map_adj_iff.mpr (hS₀_adj y hyS₀)
        refine ⟨?_, hadj⟩
        rcases (f y).2 with ((hyL | hyS1) | hyS4) | hyZ
        · exact hL_sub_B0 hyL
        · exact absurd hadj (isAntiCompleteBetween_partZ_partS h2k2 q 1 hi₀Z hyS1)
        · exact absurd hadj (isAntiCompleteBetween_partZ_partS h2k2 q 4 hi₀Z hyS4)
        · exact absurd hadj (isIndepSet_partZ h2k2 q hi₀Z hyZ (G.ne_of_adj hadj))
      have hle := card_filter_le_cliqueNum_induce
        (⟨fun a ha b hb hab ↦ by
            obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hb
            exact f.map_adj_iff.mpr (hS₀_cl.isClique hxa hxb fun h ↦ hab (congrArg _ (h ▸ rfl))),
          hK_nbr_card⟩ : G.IsNClique n K_nbr).isClique
        (fun w ↦ w ∈ {w ∈ partB q 0 | G.Adj (f i₀).1 w}) (fun _ _ h ↦ h)
      rw [Finset.filter_true_of_mem hK_nbr_sub, hK_nbr_card] at hle
      have := clm_case2_zneighbourhoodclique hn1 h2k2 hp4k hno_comp q hb0 hi₀Z
      omega
    · push Not at hexZ
      have hW_sub_N0 : ∀ w ∈ Wset \ partZ q, G.Adj (qZMod q 0) w := by
        rintro w ⟨((hwL | hwS1) | hwS4) | hwZ, hnotZ⟩
        · exact ((hL_sub_B0 hwL).2 0).mpr (by decide) |>.symm
        · rcases hwS1 with hA1 | rfl
          · exact ((hA1.2 0).mpr (by decide)).symm
          · exact (qZMod_adj_iff q 0 1).mpr (by decide)
        · rcases hwS4 with hA4 | rfl
          · exact ((hA4.2 0).mpr (by decide)).symm
          · exact (qZMod_adj_iff q 0 4).mpr (by decide)
        · exact absurd hwZ hnotZ
      have hsub_W' : (G.induce (Wset \ partZ q)).IsInducedSubgraphFree (p4JoinClique (n - 1)) →
          False := fun hfree ↦ hfree ⟨
        { toEmbedding := ⟨fun i ↦ ⟨(f i).1, (f i).2, hexZ i⟩,
            fun _ _ h ↦ f.injective (Subtype.ext (Subtype.mk.inj h))⟩
          map_rel_iff' := f.map_adj_iff }⟩
      exact not_isInducedSubgraphFree_p4JoinClique_of_nbr hn (qZMod q 0) hW_sub_N0 hsub_W' hp4k
  have hW_chi := ih (Wset : Type u) (G.induce Wset) (h2k2.induce Wset) hW_p4k
    (not_hasAntiholeGe_induce hno_ah Wset) (hW_omega_eq ▸ ht_ge_g)
  rw [hW_omega_eq] at hW_chi
  have hW_col : (G.induce Wset).Colorable t :=
    chromaticNumber_le_iff_colorable.mp hW_chi.le
  have hcov : Wset ∪ M = Set.univ := by
    ext u
    simp only [Wset, M, case2H, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, not_or,
      Set.mem_univ, iff_true]
    by_cases huL : u ∈ L
    · exact Or.inl (Or.inl (Or.inl (Or.inl huL)))
    · by_cases huS1 : u ∈ partS q 1
      · exact Or.inl (Or.inl (Or.inl (Or.inr huS1)))
      · by_cases huS4 : u ∈ partS q 4
        · exact Or.inl (Or.inl (Or.inr huS4))
        · by_cases huZ : u ∈ partZ q
          · exact Or.inl (Or.inr huZ)
          · exact Or.inr ⟨⟨⟨huS1, huS4⟩, huZ⟩, huL⟩
  have h_all := colorable_induce_union hW_col hM_col
  rw [hcov, Nat.add_sub_of_le ht_le_omega] at h_all
  exact h_all.of_hom G.induceUnivIso.symm.toHom

end CaseTwoCoreAndReduction


end Papers.arxiv_2303_18003
