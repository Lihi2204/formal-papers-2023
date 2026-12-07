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


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2308_00501.BicliqueScan

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Smaller-Side Union, Exhaustive Rule 1, and Branching-Set Construction

This module builds the three higher-level $O^*(2^d)$ biclique-scan procedures used in Sections 2–4
of `arXiv:2308.00501` on top of `Papers.«arxiv-2308.00501».BicliqueScan`.

## Main definitions

* `Papers.«arxiv-2308.00501».smallerSideUnionList`: exact duplicate-free list of
  $\bigcup_{S \in \mathcal{S}_G} S$.
* `Papers.«arxiv-2308.00501».applyRule1Graph`: exhaustive Rule 1 on edges.
* `Papers.«arxiv-2308.00501».findBranchSetX`: greedy minimal subcollection union
  $X = \bigcup \mathcal{X}$ for Lemma 6 (`lemma:branches`).

## Main results

* `Papers.«arxiv-2308.00501».smallerSideUnionList_spec`, `applyRule1GraphIso`,
  `findBranchSetX_spec`: exact correctness specifications.
* `Papers.«arxiv-2308.00501».computableInPolyTime_smallerSideUnionStep`,
  `computableInPolyTime_rule1MaskStep`, `computableInPolyTime_branchXStep`: polynomial-time step
  certificates.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-- Step function for computing the smaller-side union $\bigcup_{S \in \mathcal{S}_G} S$. -/
def smallerSideUnionStep (i j : ℕ) (A B acc : List ℕ) : List ℕ :=
  let acc₁ := if A.length == i && j ≤ B.length then addNewFromList acc A else acc
  if A.length == j && i ≤ B.length then addNewFromList acc₁ B else acc₁

/-- Exact duplicate-free list of all vertices in `smallerSideUnion G.induced i j`. -/
def smallerSideUnionList (G : Graph) (i j : ℕ) : List ℕ :=
  scanBicliques G (smallerSideUnionStep i j) []

private lemma subsetByMask_commonNeighbors_props (G : Graph) (r mask : ℕ) :
    let A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
    let B := commonNeighbors G A
    A.Nodup ∧ B.Nodup ∧ (∀ a ∈ A, a ∈ G.vertices) ∧ (∀ b ∈ B, b ∈ G.vertices) ∧
      ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true := by
  refine ⟨nodup_subsetByMask (nodup_laterNeighbors (nodup_degenOrder G) r) mask,
    nodup_commonNeighbors G _, ?_, fun b hb => (mem_commonNeighbors_iff.mp hb).1,
    fun a ha b hb => (mem_commonNeighbors_iff.mp hb).2 a ha⟩
  intro a ha
  exact mem_degenOrder_iff.mp (List.mem_of_mem_drop
    (mem_laterNeighbors_iff.mp ((subsetByMask_sublist _ _).subset ha)).1)

/-- Specification of `smallerSideUnionList` (for `1 ≤ i`, `1 ≤ j`). -/
theorem smallerSideUnionList_spec {G : Graph} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (smallerSideUnionList G i j).Nodup ∧
    (∀ v ∈ smallerSideUnionList G i j, v ∈ G.vertices) ∧
    ∀ x : { u // u ∈ G.vertices },
      x ∈ smallerSideUnion G.induced i j ↔ x.1 ∈ smallerSideUnionList G i j := by
  have hinv := scanBicliques_invariant G (smallerSideUnionStep i j) []
    (fun acc => acc.Nodup ∧ (∀ v ∈ acc, v ∈ G.vertices) ∧
      ∀ v ∈ acc, ∃ h : v ∈ G.vertices, ⟨v, h⟩ ∈ smallerSideUnion G.induced i j)
    ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    (fun r _ mask _ acc ⟨hnd, hmem, hss⟩ => by
      set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
      set B := commonNeighbors G A
      obtain ⟨(hAnd : A.Nodup), (hBnd : B.Nodup), (hA : ∀ a ∈ A, a ∈ G.vertices),
        (hB : ∀ b ∈ B, b ∈ G.vertices), (hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true)⟩ :=
        subsetByMask_commonNeighbors_props G r mask
      have hstep1 : let acc₁ := if A.length == i && j ≤ B.length then addNewFromList acc A else acc
          acc₁.Nodup ∧ (∀ v ∈ acc₁, v ∈ G.vertices) ∧
          ∀ v ∈ acc₁, ∃ h : v ∈ G.vertices, ⟨v, h⟩ ∈ smallerSideUnion G.induced i j := by
        dsimp only
        split_ifs with h1
        · have hAi : A.length = i := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
          have hBj : j ≤ B.length := by simpa using (Bool.and_eq_true _ _ |>.mp h1).2
          refine ⟨nodup_addNewFromList hnd hAnd, ?_, ?_⟩
          · intro v hv
            rcases mem_addNewFromList_iff.mp hv with h | h
            · exact hmem v h
            · exact hA v h
          · intro v hv
            rcases mem_addNewFromList_iff.mp hv with h | h
            · exact hss v h
            · obtain ⟨S, T, hST, hS, _⟩ := exists_biclique_of_pair hAnd hBnd hA hB hadj hAi hBj hj
              exact ⟨hA v h, mem_smallerSideUnion_iff.mpr ⟨S, T, hST, (hS ⟨v, hA v h⟩).mpr h⟩⟩
        · exact ⟨hnd, hmem, hss⟩
      dsimp only [smallerSideUnionStep]
      set acc₁ := if A.length == i && j ≤ B.length then addNewFromList acc A else acc
      obtain ⟨hnd1, hmem1, hss1⟩ := hstep1
      split_ifs with h2
      · have hAj : A.length = j := by simpa using (Bool.and_eq_true _ _ |>.mp h2).1
        have hBi : i ≤ B.length := by simpa using (Bool.and_eq_true _ _ |>.mp h2).2
        refine ⟨nodup_addNewFromList hnd1 hBnd, ?_, ?_⟩
        · intro v hv
          rcases mem_addNewFromList_iff.mp hv with h | h
          · exact hmem1 v h
          · exact hB v h
        · intro v hv
          rcases mem_addNewFromList_iff.mp hv with h | h
          · exact hss1 v h
          · obtain ⟨T, S, hTS, _, _, hvS⟩ :=
              exists_biclique_of_pair_mem hAnd hBnd hA hB hadj hAj hBi h hi
            exact ⟨hB v h, mem_smallerSideUnion_iff.mpr ⟨S, T, hTS.symm, hvS⟩⟩
      · exact ⟨hnd1, hmem1, hss1⟩)
  obtain ⟨hnd, hmem, hss⟩ := hinv
  refine ⟨hnd, hmem, fun x => ⟨?_, fun hx => by
    obtain ⟨_, hmemx⟩ := hss x.1 hx
    exact hmemx⟩⟩
  intro hx
  obtain ⟨S, T, hST, hxS⟩ := mem_smallerSideUnion_iff.mp hx
  obtain ⟨r, hr, mask, hmask, hcase⟩ := exists_degen_mask_of_isBiclique hi hj hST
  refine scanBicliques_of_visit G (smallerSideUnionStep i j) [] (fun acc => x.1 ∈ acc)
    (fun A B acc h => by
      dsimp only [smallerSideUnionStep]
      split_ifs
      · exact mem_addNewFromList_iff.mpr (Or.inl (mem_addNewFromList_iff.mpr (Or.inl h)))
      · exact mem_addNewFromList_iff.mpr (Or.inl h)
      · exact mem_addNewFromList_iff.mpr (Or.inl h)
      · exact h)
    hr hmask (fun acc => ?_)
  dsimp only [smallerSideUnionStep]
  rcases hcase with ⟨h1, h2, hS_iff, _⟩ | ⟨h1, h2, _, hS_sub⟩
  · have hxA : x.1 ∈ subsetByMask (laterNeighbors G (degenOrder G) r) mask := (hS_iff x).mp hxS
    have hc1 : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == i &&
        decide (j ≤ (commonNeighbors G
          (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
      simp [h1, h2]
    simp only [hc1, ↓reduceIte]
    split_ifs
    · exact mem_addNewFromList_iff.mpr (Or.inl (mem_addNewFromList_iff.mpr (Or.inr hxA)))
    · exact mem_addNewFromList_iff.mpr (Or.inr hxA)
  · have hxB : x.1 ∈ commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) r) mask) :=
      hS_sub x hxS
    have hc2 : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == j &&
        decide (i ≤ (commonNeighbors G
          (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
      simp [h1, h2]
    simp only [hc2, ↓reduceIte]
    exact mem_addNewFromList_iff.mpr (Or.inr hxB)

/-- Step function for exhaustive Rule 1: updates a Boolean mask over `G.edges` marking edges
belonging to at least one `K_{i, j}`. -/
def rule1MaskStep (G : Graph) (i j : ℕ) (A B : List ℕ) (mask : List Bool) : List Bool :=
  if (A.length == i && j ≤ B.length) || (A.length == j && i ≤ B.length) then
    (G.edges.zip mask).map (fun p =>
      p.2 || (A.any (· == p.1.1) && B.any (· == p.1.2)) ||
             (A.any (· == p.1.2) && B.any (· == p.1.1)))
  else mask

/-- Exhaustive Rule 1 on edges of an encoded graph `G`: retains precisely edges participating in at
least one `K_{i, j}` biclique. -/
def applyRule1Graph (G : Graph) (i j : ℕ) : Graph :=
  let finalMask := scanBicliques G (rule1MaskStep G i j) (List.replicate G.edges.length false)
  ⟨G.distinctVertices, ((G.edges.zip finalMask).filter Prod.snd).map Prod.fst⟩

/-- `(applyRule1Graph G i j).induced` is isomorphic to `bicliqueCore G.induced i j`
(for `1 ≤ i`, `1 ≤ j`). -/
def applyRule1GraphIso {G : Graph} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (applyRule1Graph G i j).induced ≃g bicliqueCore G.induced i j where
  toFun x := ⟨x.1, Graph.mem_distinctVertices.mp x.2⟩
  invFun y := ⟨y.1, Graph.mem_distinctVertices.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    set finalMask := scanBicliques G (rule1MaskStep G i j) (List.replicate G.edges.length false)
    have hinv := scanBicliques_invariant G (rule1MaskStep G i j)
      (List.replicate G.edges.length false)
      (fun mask => mask.length = G.edges.length ∧
        ∀ idx (hidx : idx < G.edges.length), mask.getD idx false = true →
          let e := G.edges[idx]
          ∃ hu : e.1 ∈ G.vertices, ∃ hv : e.2 ∈ G.vertices,
            PartOfBicliqueEdge G.induced i j ⟨e.1, hu⟩ ⟨e.2, hv⟩)
      ⟨by simp, fun idx hidx h => by simp [List.getD_eq_getElem?_getD, hidx] at h⟩
      (fun r _ mask_b _ mask ⟨hlen, hok⟩ => by
        set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask_b
        set B := commonNeighbors G A
        have hlat_nd : (laterNeighbors G (degenOrder G) r).Nodup :=
          nodup_laterNeighbors (nodup_degenOrder G) r
        have hAnd : A.Nodup := nodup_subsetByMask hlat_nd mask_b
        have hBnd : B.Nodup := nodup_commonNeighbors G A
        have hA : ∀ a ∈ A, a ∈ G.vertices := fun a ha =>
          mem_degenOrder_iff.mp (List.mem_of_mem_drop
            (mem_laterNeighbors_iff.mp ((subsetByMask_sublist _ _).subset ha)).1)
        have hB : ∀ b ∈ B, b ∈ G.vertices := fun b hb => (mem_commonNeighbors_iff.mp hb).1
        have hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true := fun a ha b hb =>
          (mem_commonNeighbors_iff.mp hb).2 a ha
        dsimp only [rule1MaskStep]
        split_ifs with hcond
        · refine ⟨by simp [hlen], fun idx hidx htrue => ?_⟩
          have hidx_m : idx < mask.length := by omega
          have hget : (((G.edges.zip mask).map (fun p =>
              p.2 || (A.any (· == p.1.1) && B.any (· == p.1.2)) ||
                     (A.any (· == p.1.2) && B.any (· == p.1.1)))).getD idx false) =
              (mask.getD idx false ||
                (A.any (· == G.edges[idx].1) && B.any (· == G.edges[idx].2)) ||
                (A.any (· == G.edges[idx].2) && B.any (· == G.edges[idx].1))) := by
            rw [List.getD_eq_getElem _ _ (by simp [hidx, hidx_m]), List.getElem_map,
              List.getElem_zip, List.getD_eq_getElem _ _ hidx_m]
          rw [hget] at htrue
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at htrue
          rcases htrue with (hold | ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩) | ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
          · exact hok idx hidx hold
          · have h1 : G.edges[idx].1 ∈ A := hae ▸ ha
            have h2 : G.edges[idx].2 ∈ B := hbe ▸ hb
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨hAi, hBj⟩ | ⟨hAj, hBi⟩
            · obtain ⟨S, T, hST, hS, _, hvT⟩ :=
                exists_biclique_of_pair_mem hAnd hBnd hA hB hadj hAi hBj h2 hj
              exact ⟨hA _ h1, hB _ h2, partOfBicliqueEdge_iff.mpr
                ⟨S, T, hST, Or.inl ⟨(hS _).mpr h1, hvT⟩⟩⟩
            · obtain ⟨T, S, hTS, hT, _, hvS⟩ :=
                exists_biclique_of_pair_mem hAnd hBnd hA hB hadj hAj hBi h2 hi
              exact ⟨hA _ h1, hB _ h2, partOfBicliqueEdge_iff.mpr
                ⟨S, T, hTS.symm, Or.inr ⟨hvS, (hT _).mpr h1⟩⟩⟩
          · have h1 : G.edges[idx].2 ∈ A := hae ▸ ha
            have h2 : G.edges[idx].1 ∈ B := hbe ▸ hb
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨hAi, hBj⟩ | ⟨hAj, hBi⟩
            · obtain ⟨S, T, hST, hS, _, hvT⟩ :=
                exists_biclique_of_pair_mem hAnd hBnd hA hB hadj hAi hBj h2 hj
              exact ⟨hB _ h2, hA _ h1, partOfBicliqueEdge_iff.mpr
                ⟨S, T, hST, Or.inr ⟨(hS _).mpr h1, hvT⟩⟩⟩
            · obtain ⟨T, S, hTS, hT, _, hvS⟩ :=
                exists_biclique_of_pair_mem hAnd hBnd hA hB hadj hAj hBi h2 hi
              exact ⟨hB _ h2, hA _ h1, partOfBicliqueEdge_iff.mpr
                ⟨S, T, hTS.symm, Or.inl ⟨hvS, (hT _).mpr h1⟩⟩⟩
        · exact ⟨hlen, hok⟩)
    obtain ⟨hlen, hok⟩ := hinv
    intro a b
    rw [bicliqueCore_adj_iff]
    constructor
    · intro hp
      obtain ⟨S, T, hST, hside⟩ := partOfBicliqueEdge_iff.mp hp
      have hadjG : G.induced.Adj ⟨a.1, Graph.mem_distinctVertices.mp a.2⟩
          ⟨b.1, Graph.mem_distinctVertices.mp b.2⟩ := by
        have hadjST := (isBiclique_iff.mp hST).2.2.2
        rcases hside with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact hadjST _ ha _ hb
        · exact (hadjST _ hb _ ha).symm
      obtain ⟨hne, hedge⟩ := hadjG
      obtain ⟨r, hr, mask_b, hmask_b, hcase⟩ := exists_degen_mask_of_isBiclique hi hj hST
      have hmark : ∀ idx (hidx : idx < G.edges.length),
          ((G.edges[idx].1 = a.1 ∧ G.edges[idx].2 = b.1) ∨
           (G.edges[idx].1 = b.1 ∧ G.edges[idx].2 = a.1)) →
          finalMask.getD idx false = true := by
        intro idx hidx he_ab
        refine scanBicliques_of_visit_inv G (rule1MaskStep G i j)
          (List.replicate G.edges.length false)
          (fun mask => mask.length = G.edges.length)
          (fun mask => mask.getD idx false = true)
          (by simp)
          (fun _ _ _ _ mask hl => by dsimp only [rule1MaskStep]; split_ifs <;> simp [hl])
          (fun A B mask hl htr => by
            dsimp only [rule1MaskStep]
            split_ifs
            · have hidx_m : idx < mask.length := by omega
              rw [List.getD_eq_getElem _ _ (by simp [hidx, hidx_m]), List.getElem_map,
                List.getElem_zip]
              have htr' : mask[idx] = true := by rwa [List.getD_eq_getElem _ _ hidx_m] at htr
              simp [htr']
            · exact htr)
          hr hmask_b (fun mask hl => ?_)
        set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask_b
        set B := commonNeighbors G A
        have hcond : ((A.length == i && decide (j ≤ B.length)) ||
            (A.length == j && decide (i ≤ B.length))) = true := by
          rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · simp [A, B, h1, h2]
          · simp [A, B, h1, h2]
        have hpair_mem : (a.1 ∈ A ∧ b.1 ∈ B) ∨ (b.1 ∈ A ∧ a.1 ∈ B) := by
          rcases hcase with ⟨_, _, hS_iff, hT_sub⟩ | ⟨_, _, hT_iff, hS_sub⟩
          · rcases hside with ⟨haS, hbT⟩ | ⟨hbS, haT⟩
            · exact Or.inl ⟨(hS_iff _).mp haS, hT_sub _ hbT⟩
            · exact Or.inr ⟨(hS_iff _).mp hbS, hT_sub _ haT⟩
          · rcases hside with ⟨haS, hbT⟩ | ⟨hbS, haT⟩
            · exact Or.inr ⟨(hT_iff _).mp hbT, hS_sub _ haS⟩
            · exact Or.inl ⟨(hT_iff _).mp haT, hS_sub _ hbS⟩
        dsimp only [rule1MaskStep]
        simp only [hcond, ↓reduceIte]
        have hidx_m : idx < mask.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp [hidx, hidx_m]), List.getElem_map, List.getElem_zip]
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
        rcases he_ab with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · rw [he1, he2]
          rcases hpair_mem with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
          · exact Or.inl (Or.inr ⟨⟨a.1, haA, rfl⟩, ⟨b.1, hbB, rfl⟩⟩)
          · exact Or.inr ⟨⟨b.1, hbA, rfl⟩, ⟨a.1, haB, rfl⟩⟩
        · rw [he1, he2]
          rcases hpair_mem with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
          · exact Or.inr ⟨⟨a.1, haA, rfl⟩, ⟨b.1, hbB, rfl⟩⟩
          · exact Or.inl (Or.inr ⟨⟨b.1, hbA, rfl⟩, ⟨a.1, haB, rfl⟩⟩)
      refine ⟨hne, ?_⟩
      have hzip_mem : ∀ e, e ∈ G.edges →
          ((e.1 = a.1 ∧ e.2 = b.1) ∨ (e.1 = b.1 ∧ e.2 = a.1)) →
          e ∈ ((G.edges.zip finalMask).filter Prod.snd).map Prod.fst := by
        intro e he hab
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        have htr := hmark idx hidx hab
        have hlen_fm : finalMask.length = G.edges.length := hlen
        have hidx_m : idx < finalMask.length := by omega
        have hfm : finalMask[idx] = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_m] using htr
        rw [List.mem_map]
        refine ⟨(G.edges[idx], true), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨idx, by simp [hidx, hidx_m], ?_⟩
        rw [List.getElem_zip, hfm]
      rcases hedge with h1 | h2
      · exact Or.inl (hzip_mem (a.1, b.1) h1 (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (hzip_mem (b.1, a.1) h2 (Or.inr ⟨rfl, rfl⟩))
    · intro hadj
      obtain ⟨_, hmem⟩ := hadj
      have hfrom : ∀ e ∈ ((G.edges.zip finalMask).filter Prod.snd).map Prod.fst,
          ∃ idx, ∃ hidx : idx < G.edges.length, G.edges[idx] = e ∧
            finalMask.getD idx false = true := by
        intro e he
        obtain ⟨⟨e', b'⟩, hmem', rfl⟩ := List.mem_map.mp he
        obtain ⟨hzip, hb'⟩ := List.mem_filter.mp hmem'
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hzip
        have hidx1 : idx < G.edges.length := (Nat.lt_min.mp (by rwa [List.length_zip] at hidx)).1
        have hidx2 : idx < finalMask.length := (Nat.lt_min.mp (by rwa [List.length_zip] at hidx)).2
        rw [List.getElem_zip] at hget
        have heq1 : G.edges[idx] = e' := congrArg Prod.fst hget
        have heq2 : finalMask[idx] = b' := congrArg Prod.snd hget
        refine ⟨idx, hidx1, heq1, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx2, heq2]
        exact hb'
      rcases hmem with h1 | h2
      · obtain ⟨idx, hidx, heq, htr⟩ := hfrom (a.1, b.1) h1
        obtain ⟨_, _, hp⟩ := hok idx hidx htr
        obtain ⟨S, T, hST, hside⟩ := partOfBicliqueEdge_iff.mp hp
        refine partOfBicliqueEdge_iff.mpr ⟨S, T, hST, ?_⟩
        have he1 : G.edges[idx].1 = a.1 := congrArg Prod.fst heq
        have he2 : G.edges[idx].2 = b.1 := congrArg Prod.snd heq
        simpa [he1, he2] using hside
      · obtain ⟨idx, hidx, heq, htr⟩ := hfrom (b.1, a.1) h2
        obtain ⟨_, _, hp⟩ := hok idx hidx htr
        obtain ⟨S, T, hST, hside⟩ := partOfBicliqueEdge_iff.mp hp
        refine partOfBicliqueEdge_iff.mpr ⟨S, T, hST, ?_⟩
        have he1 : G.edges[idx].1 = b.1 := congrArg Prod.fst heq
        have he2 : G.edges[idx].2 = a.1 := congrArg Prod.snd heq
        rcases hside with h | h
        · exact Or.inr (by simpa [he1, he2] using h)
        · exact Or.inl (by simpa [he1, he2] using h)

/-- Step function for Lemma 6 (`findBranchSetX`): greedily adds smaller sides `S ∈ 𝒮_G` to `X`
until `X.length ≥ threshold` (overshooting by at most `i`). -/
def branchXStep (i j threshold : ℕ) (A B X : List ℕ) : List ℕ :=
  if X.length < threshold then
    let X₁ := if A.length == i && j ≤ B.length then addNewFromList X A else X
    if A.length == j && i ≤ B.length then
      B.foldl (fun acc v =>
        if acc.length < threshold && !acc.any (· == v) then
          addNewFromList acc (v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1))
        else acc) X₁
    else X₁
  else X

/-- Greedy subcollection union $X = \bigcup \mathcal{X}$ for Lemma 6. -/
def findBranchSetX (G : Graph) (i j threshold : ℕ) : List ℕ :=
  scanBicliques G (branchXStep i j threshold) []

/-- Specification of `findBranchSetX` (for `1 ≤ i`, `1 ≤ j`): `X` is a duplicate-free list of
declared vertices equal to $\bigcup \mathcal{X}$ for some subcollection
$\mathcal{X} \subseteq \mathcal{S}_G$, has length at most `threshold + i`, and if
`X.length < threshold` then `X` equals `smallerSideUnion G.induced i j`. -/
theorem findBranchSetX_spec {G : Graph} {i j threshold : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    let X := findBranchSetX G i j threshold
    X.Nodup ∧ (∀ v ∈ X, v ∈ G.vertices) ∧ X.length ≤ threshold + i ∧
    (∃ 𝒳 : Set (Finset { u // u ∈ G.vertices }), 𝒳 ⊆ smallerSides G.induced i j ∧
      ∀ x : { u // u ∈ G.vertices }, x.1 ∈ X ↔ ∃ S ∈ 𝒳, x ∈ S) ∧
    (X.length < threshold →
      ∀ x : { u // u ∈ G.vertices }, x ∈ smallerSideUnion G.induced i j ↔ x.1 ∈ X) := by
  have hinv := scanBicliques_invariant G (branchXStep i j threshold) []
    (fun X => X.Nodup ∧ (∀ v ∈ X, v ∈ G.vertices) ∧ X.length ≤ threshold + i ∧
      ∃ 𝒳 : Set (Finset { u // u ∈ G.vertices }), 𝒳 ⊆ smallerSides G.induced i j ∧
        ∀ x : { u // u ∈ G.vertices }, x.1 ∈ X ↔ ∃ S ∈ 𝒳, x ∈ S)
    ⟨List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, ∅, Set.empty_subset _,
      fun x => by simp⟩
    (fun r _ mask _ X ⟨hnd, hmem, hlen, 𝒳, h𝒳sub, h𝒳eq⟩ => by
      set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
      set B := commonNeighbors G A
      obtain ⟨(hAnd : A.Nodup), (hBnd : B.Nodup), (hA : ∀ a ∈ A, a ∈ G.vertices),
        (hB : ∀ b ∈ B, b ∈ G.vertices), (hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true)⟩ :=
        subsetByMask_commonNeighbors_props G r mask
      dsimp only [branchXStep]
      by_cases hlt : X.length < threshold
      · simp only [hlt, ↓reduceIte]
        have hX₁ : let X₁ := if A.length == i && j ≤ B.length then addNewFromList X A else X
            X₁.Nodup ∧ (∀ v ∈ X₁, v ∈ G.vertices) ∧ X₁.length ≤ threshold + i ∧
            ∃ 𝒳₁ : Set (Finset { u // u ∈ G.vertices }), 𝒳₁ ⊆ smallerSides G.induced i j ∧
              ∀ x : { u // u ∈ G.vertices }, x.1 ∈ X₁ ↔ ∃ S ∈ 𝒳₁, x ∈ S := by
          dsimp only
          by_cases h1 : (A.length == i && decide (j ≤ B.length)) = true
          · simp only [h1, ↓reduceIte]
            have hAi : A.length = i := by simpa using (Bool.and_eq_true _ _ |>.mp h1).1
            have hBj : j ≤ B.length := by simpa using (Bool.and_eq_true _ _ |>.mp h1).2
            obtain ⟨S, T, hST, hS, _⟩ := exists_biclique_of_pair hAnd hBnd hA hB hadj hAi hBj hj
            refine ⟨nodup_addNewFromList hnd hAnd, ?_, ?_, insert S 𝒳, ?_, ?_⟩
            · intro v hv
              rcases mem_addNewFromList_iff.mp hv with h | h
              · exact hmem v h
              · exact hA v h
            · have := length_addNewFromList_le X A
              omega
            · intro U hU
              rcases Set.mem_insert_iff.mp hU with rfl | hU'
              · exact mem_smallerSides_iff.mpr ⟨T, hST⟩
              · exact h𝒳sub hU'
            · intro x
              rw [mem_addNewFromList_iff, h𝒳eq x, ← hS x]
              constructor
              · rintro (⟨U, hU, hxU⟩ | hxS)
                · exact ⟨U, Set.mem_insert_of_mem S hU, hxU⟩
                · exact ⟨S, Set.mem_insert S 𝒳, hxS⟩
              · rintro ⟨U, hU, hxU⟩
                rcases Set.mem_insert_iff.mp hU with rfl | hU'
                · exact Or.inr hxU
                · exact Or.inl ⟨U, hU', hxU⟩
          · have h1f := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hnd, hmem, hlen, 𝒳, h𝒳sub, h𝒳eq⟩
        set X₁ := if A.length == i && j ≤ B.length then addNewFromList X A else X
        by_cases h2 : (A.length == j && decide (i ≤ B.length)) = true
        · simp only [h2, ↓reduceIte]
          have hAj : A.length = j := by simpa using (Bool.and_eq_true _ _ |>.mp h2).1
          have hBi : i ≤ B.length := by simpa using (Bool.and_eq_true _ _ |>.mp h2).2
          have hfold : ∀ (vs : List ℕ) (acc : List ℕ), (∀ v ∈ vs, v ∈ B) →
              (acc.Nodup ∧ (∀ v ∈ acc, v ∈ G.vertices) ∧ acc.length ≤ threshold + i ∧
                ∃ 𝒴 : Set (Finset { u // u ∈ G.vertices }), 𝒴 ⊆ smallerSides G.induced i j ∧
                  ∀ x : { u // u ∈ G.vertices }, x.1 ∈ acc ↔ ∃ S ∈ 𝒴, x ∈ S) →
              let res := vs.foldl (fun acc v =>
                if acc.length < threshold && !acc.any (· == v) then
                  addNewFromList acc (v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1))
                else acc) acc
              res.Nodup ∧ (∀ v ∈ res, v ∈ G.vertices) ∧ res.length ≤ threshold + i ∧
              ∃ 𝒴 : Set (Finset { u // u ∈ G.vertices }), 𝒴 ⊆ smallerSides G.induced i j ∧
                ∀ x : { u // u ∈ G.vertices }, x.1 ∈ res ↔ ∃ S ∈ 𝒴, x ∈ S := by
            intro vs
            induction vs with
            | nil => intro acc _ hacc; exact hacc
            | cons v vs ih =>
              intro acc hvs ⟨hnd', hmem', hlen', 𝒴, h𝒴sub, h𝒴eq⟩
              dsimp only [List.foldl_cons]
              apply ih _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
              split_ifs with hcond
              · have hacc_lt : acc.length < threshold := by
                  simpa using (Bool.and_eq_true _ _ |>.mp hcond).1
                have hvB : v ∈ B := hvs v (List.mem_cons_self ..)
                let Slist := v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1)
                have hSsub : ∀ w ∈ Slist, w ∈ B := fun w hw => by
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact hvB
                  · exact (List.mem_filter.mp (List.mem_of_mem_take hw')).1
                have hSnd : Slist.Nodup := by
                  rw [List.nodup_cons]
                  refine ⟨?_, (hBnd.filter _).take⟩
                  intro hv'
                  have := List.mem_filter.mp (List.mem_of_mem_take hv')
                  simp at this
                have hfilt_len : (B.filter (fun w => decide (w ≠ v))).length = B.length - 1 := by
                  have hsum := List.length_eq_length_filter_add (fun w => decide (w ≠ v)) (l := B)
                  have hcount : (B.filter (fun w => !decide (w ≠ v))).length = 1 := by
                    have heq : B.filter (fun w => !decide (w ≠ v)) = B.filter (· == v) := by
                      congr 1; funext w; by_cases hwv : w = v <;> simp [hwv]
                    rw [heq, ← List.countP_eq_length_filter, ← List.count_eq_countP,
                      List.Nodup.count hBnd]
                    simp [hvB]
                  omega
                have hSlen : Slist.length = i := by
                  simp only [Slist, List.length_cons, List.length_take, hfilt_len]
                  omega
                obtain ⟨S, T, hST, hS, _⟩ := exists_biclique_of_pair hSnd hAnd
                  (fun w hw => hB w (hSsub w hw)) hA
                  (fun s hs a ha => (Graph.adjBool_eq_true_iff G s a).mpr
                    ((Graph.adjBool_eq_true_iff G a s).mp (hadj a ha s (hSsub s hs))).symm)
                  hSlen (by omega) hj
                refine ⟨nodup_addNewFromList hnd' hSnd, ?_, ?_, insert S 𝒴, ?_, ?_⟩
                · intro w hw
                  rcases mem_addNewFromList_iff.mp hw with h | h
                  · exact hmem' w h
                  · exact hB w (hSsub w h)
                · have := length_addNewFromList_le acc Slist
                  change (addNewFromList acc Slist).length ≤ threshold + i
                  omega
                · intro U hU
                  rcases Set.mem_insert_iff.mp hU with rfl | hU'
                  · exact mem_smallerSides_iff.mpr ⟨T, hST⟩
                  · exact h𝒴sub hU'
                · intro x
                  rw [mem_addNewFromList_iff, h𝒴eq x, ← hS x]
                  constructor
                  · rintro (⟨U, hU, hxU⟩ | hxS)
                    · exact ⟨U, Set.mem_insert_of_mem S hU, hxU⟩
                    · exact ⟨S, Set.mem_insert S 𝒴, hxS⟩
                  · rintro ⟨U, hU, hxU⟩
                    rcases Set.mem_insert_iff.mp hU with rfl | hU'
                    · exact Or.inr hxU
                    · exact Or.inl ⟨U, hU', hxU⟩
              · exact ⟨hnd', hmem', hlen', 𝒴, h𝒴sub, h𝒴eq⟩
          exact hfold B X₁ (fun _ h => h) hX₁
        · have h2f := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          exact hX₁
      · simp only [hlt, ↓reduceIte]
        exact ⟨hnd, hmem, hlen, 𝒳, h𝒳sub, h𝒳eq⟩)
  obtain ⟨hnd, hmem, hlen, 𝒳, h𝒳sub, h𝒳eq⟩ := hinv
  refine ⟨hnd, hmem, hlen, ⟨𝒳, h𝒳sub, h𝒳eq⟩, ?_⟩
  intro hlt_final x
  constructor
  · intro hx
    obtain ⟨S, T, hST, hxS⟩ := mem_smallerSideUnion_iff.mp hx
    obtain ⟨r, hr, mask, hmask, hcase⟩ := exists_degen_mask_of_isBiclique hi hj hST
    have hmono_len : ∀ A B acc, acc.length ≤ (branchXStep i j threshold A B acc).length := by
      intro A B acc
      dsimp only [branchXStep]
      by_cases h1 : acc.length < threshold
      · simp only [h1, ↓reduceIte]
        have hX₁ : acc.length ≤ (if A.length == i && j ≤ B.length then
            addNewFromList acc A else acc).length := by
          split_ifs
          · exact length_le_addNewFromList _ _
          · exact le_rfl
        have hfold_le : ∀ (vs : List ℕ) (a : List ℕ), a.length ≤ (vs.foldl (fun acc v =>
            if acc.length < threshold && !acc.any (· == v) then
              addNewFromList acc (v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1))
            else acc) a).length := by
          intro vs
          induction vs with
          | nil => intro a; exact le_rfl
          | cons v vs ih =>
            intro a
            dsimp only [List.foldl_cons]
            split_ifs
            · exact (length_le_addNewFromList _ _).trans (ih _)
            · exact ih a
        by_cases h2 : (A.length == j && decide (i ≤ B.length)) = true
        · simp only [h2, ↓reduceIte]
          exact hX₁.trans (hfold_le B _)
        · have h2f := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          exact hX₁
      · simp only [h1, ↓reduceIte]; exact le_rfl
    have hmono_mem : ∀ A B acc, x.1 ∈ acc → x.1 ∈ branchXStep i j threshold A B acc := by
      intro A B acc hxacc
      dsimp only [branchXStep]
      by_cases h1 : acc.length < threshold
      · simp only [h1, ↓reduceIte]
        have hX₁ : x.1 ∈ (if A.length == i && j ≤ B.length then
            addNewFromList acc A else acc) := by
          split_ifs
          · exact mem_addNewFromList_iff.mpr (Or.inl hxacc)
          · exact hxacc
        have hfold_mem : ∀ (vs : List ℕ) (a : List ℕ), x.1 ∈ a → x.1 ∈ (vs.foldl (fun acc v =>
            if acc.length < threshold && !acc.any (· == v) then
              addNewFromList acc (v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1))
            else acc) a) := by
          intro vs
          induction vs with
          | nil => intro a ha; exact ha
          | cons v vs ih =>
            intro a ha
            dsimp only [List.foldl_cons]
            split_ifs
            · exact ih _ (mem_addNewFromList_iff.mpr (Or.inl ha))
            · exact ih _ ha
        by_cases h2 : (A.length == j && decide (i ≤ B.length)) = true
        · simp only [h2, ↓reduceIte]
          exact hfold_mem B _ hX₁
        · have h2f := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          exact hX₁
      · simp only [h1, ↓reduceIte]; exact hxacc
    have hor : x.1 ∈ findBranchSetX G i j threshold ∨
        threshold ≤ (findBranchSetX G i j threshold).length := by
      refine scanBicliques_of_visit G (branchXStep i j threshold) []
        (fun acc => x.1 ∈ acc ∨ threshold ≤ acc.length)
        (fun A B acc h => by
          rcases h with hm | hl
          · exact Or.inl (hmono_mem A B acc hm)
          · exact Or.inr (hl.trans (hmono_len A B acc)))
        hr hmask (fun acc => ?_)
      by_cases hlt_acc : acc.length < threshold
      · dsimp only [branchXStep]
        simp only [hlt_acc, ↓reduceIte]
        rcases hcase with ⟨h1, h2, hS_iff, _⟩ | ⟨h1, h2, _, hS_sub⟩
        · have hxA : x.1 ∈ subsetByMask (laterNeighbors G (degenOrder G) r) mask :=
            (hS_iff x).mp hxS
          have hcond1 : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == i &&
              decide (j ≤ (commonNeighbors G
                (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
            simp [h1, h2]
          simp only [hcond1, ↓reduceIte]
          have hmemX₁ : x.1 ∈ addNewFromList acc
              (subsetByMask (laterNeighbors G (degenOrder G) r) mask) :=
            mem_addNewFromList_iff.mpr (Or.inr hxA)
          split_ifs
          · left
            have hfold_mem : ∀ (vs : List ℕ) (a : List ℕ), x.1 ∈ a → x.1 ∈ (vs.foldl (fun acc v =>
                if acc.length < threshold && !acc.any (· == v) then
                  addNewFromList acc (v :: ((commonNeighbors G
                    (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).filter
                    (fun w => decide (w ≠ v))).take (i - 1))
                else acc) a) := by
              intro vs
              induction vs with
              | nil => intro a ha; exact ha
              | cons v vs ih =>
                intro a ha
                dsimp only [List.foldl_cons]
                split_ifs
                · exact ih _ (mem_addNewFromList_iff.mpr (Or.inl ha))
                · exact ih _ ha
            exact hfold_mem _ _ hmemX₁
          · exact Or.inl hmemX₁
        · set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
          set B := commonNeighbors G A
          have hxB : x.1 ∈ B := hS_sub x hxS
          have hcond2 : (A.length == j && decide (i ≤ B.length)) = true := by simp [h1, h2]
          simp only [hcond2, ↓reduceIte]
          have hfold_hit : ∀ (vs : List ℕ) (a : List ℕ),
              (x.1 ∈ vs ∨ x.1 ∈ a ∨ threshold ≤ a.length) →
              let res := vs.foldl (fun acc v =>
                if acc.length < threshold && !acc.any (· == v) then
                  addNewFromList acc (v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1))
                else acc) a
              x.1 ∈ res ∨ threshold ≤ res.length := by
            intro vs
            induction vs with
            | nil =>
              intro a h
              rcases h with h1 | h2 | h3
              · cases h1
              · exact Or.inl h2
              · exact Or.inr h3
            | cons v vs ih =>
              intro a h
              dsimp only [List.foldl_cons]
              apply ih
              rcases h with hmem_vs | hmem_a | hlen_a
              · rcases List.mem_cons.mp hmem_vs with rfl | htail
                · by_cases hlt_a : a.length < threshold
                  · by_cases hxa : x.1 ∈ a
                    · have h1 : (!a.any (· == x.1)) = false := by
                        simp [List.any_eq_true, hxa]
                      simp [hlt_a, h1, hxa]
                    · have h1 : (!a.any (· == x.1)) = true := by
                        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
                        intro y hy hyx
                        exact hxa (hyx ▸ hy)
                      have hboth : (decide (a.length < threshold) && !a.any (· == x.1)) = true := by
                        simp [hlt_a, h1]
                      simp only [hboth, ↓reduceIte]
                      right; left
                      exact mem_addNewFromList_iff.mpr (Or.inr (List.mem_cons_self ..))
                  · have hboth : (decide (a.length < threshold) && !a.any (· == x.1)) = false := by
                      simp [hlt_a]
                    simp only [hboth, Bool.false_eq_true, ↓reduceIte]
                    right; right; omega
                · exact Or.inl htail
              · right; left
                split_ifs
                · exact mem_addNewFromList_iff.mpr (Or.inl hmem_a)
                · exact hmem_a
              · right; right
                split_ifs
                · exact hlen_a.trans (length_le_addNewFromList _ _)
                · exact hlen_a
          exact hfold_hit B _ (Or.inl hxB)
      · dsimp only [branchXStep]
        simp only [hlt_acc, ↓reduceIte]
        exact Or.inr (Nat.le_of_not_lt hlt_acc)
    exact hor.resolve_right (Nat.not_le_of_lt hlt_final)
  · intro hx
    obtain ⟨S, hS𝒳, hxS⟩ := (h𝒳eq x).mp hx
    obtain ⟨T, hST⟩ := mem_smallerSides_iff.mp (h𝒳sub hS𝒳)
    exact mem_smallerSideUnion_iff.mpr ⟨S, T, hST, hxS⟩


/-- `smallerSideUnionStep` is polynomial-time computable. -/
theorem computableInPolyTime_smallerSideUnionStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) =>
        smallerSideUnionStep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
      (encList encNat) := by
  let encIn := encPair (encPair encUnary encUnary)
    (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.1) encIn encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.2) encIn encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hA : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hacc : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.2) encIn (encList encNat) :=
    (snd (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hAlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1.length) encIn encUnary :=
    (length_list encNat).comp hA
  have hBlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.1.length) encIn encUnary :=
    (length_list encNat).comp hB
  have hc1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => p.2.1.length == p.1.1 && decide (p.1.2 ≤ p.2.2.1.length))
      encIn encBool :=
    bool_and.comp ((unary_beq hAlen hi).prod (unary_le.comp (hj.prod hBlen)))
  have hc2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => p.2.1.length == p.1.2 && decide (p.1.1 ≤ p.2.2.1.length))
      encIn encBool :=
    bool_and.comp ((unary_beq hAlen hj).prod (unary_le.comp (hi.prod hBlen)))
  have hacc1 := ComputableInPolyTime.ite hc1
    (computableInPolyTime_addNewFromList.comp (hacc.prod hA)) hacc
  unfold smallerSideUnionStep
  exact ComputableInPolyTime.ite hc2
    (computableInPolyTime_addNewFromList.comp (hacc1.prod hB)) hacc1

/-- `rule1MaskStep` is polynomial-time computable. -/
theorem computableInPolyTime_rule1MaskStep :
    ComputableInPolyTime
      (fun p : (Graph × ℕ × ℕ) × (List ℕ × List ℕ × List Bool) =>
        rule1MaskStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encGraph (encPair encUnary encUnary))
        (encPair (encList encNat) (encPair (encList encNat) (encList encBool))))
      (encList encBool) := by
  let encIn := encPair (encPair encGraph (encPair encUnary encUnary))
    (encPair (encList encNat) (encPair (encList encNat) (encList encBool)))
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.1) encIn encGraph :=
    (fst encGraph _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.2.1) encIn encUnary :=
    (fst encUnary encUnary).comp ((snd encGraph _).comp (fst _ _))
  have hj : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.2.2) encIn encUnary :=
    (snd encUnary encUnary).comp ((snd encGraph _).comp (fst _ _))
  have hA : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hmask : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.2)
      encIn (encList encBool) :=
    (snd (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hAlen : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.1.length) encIn encUnary :=
    (length_list encNat).comp hA
  have hBlen : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.1.length)
      encIn encUnary := (length_list encNat).comp hB
  have hc1 := bool_and.comp ((unary_beq hAlen hi).prod (unary_le.comp (hj.prod hBlen)))
  have hc2 := bool_and.comp ((unary_beq hAlen hj).prod (unary_le.comp (hi.prod hBlen)))
  have hcond := bool_or.comp (hc1.prod hc2)
  have hzip : ComputableInPolyTime
      (fun p : (Graph × ℕ × ℕ) × (List ℕ × List ℕ × List Bool) => p.1.1.edges.zip p.2.2.2)
      encIn (encList (encPair (encPair encNat encNat) encBool)) :=
    (zip (encPair encNat encNat) encBool).comp
      (((by fun_prop : ComputableInPolyTime Graph.edges encGraph
        (encList (encPair encNat encNat))).comp hG).prod hmask)
  have hmap : ComputableInPolyTime
      (fun p : (Graph × ℕ × ℕ) × (List ℕ × List ℕ × List Bool) =>
        (p.1.1.edges.zip p.2.2.2).map (fun q =>
          q.2 || (p.2.1.any (· == q.1.1) && p.2.2.1.any (· == q.1.2)) ||
                 (p.2.1.any (· == q.1.2) && p.2.2.1.any (· == q.1.1))))
      encIn (encList encBool) := by
    refine mapWithInput hzip ?_
    let encQ := encPair (encPair encNat encNat) encBool
    have hA' := hA.comp (fst encIn encQ)
    have hB' := hB.comp (fst encIn encQ)
    have hq := snd encIn encQ
    have hq1 := hq.fst'.fst'
    have hq2 := hq.fst'.snd'
    have hqb := hq.snd'
    have h1 := (anyWithInput (test := fun r x => x == r.2.1.1) hA'
      (ComputableInPolyTime.beq (snd _ encNat) (hq1.comp (fst _ encNat)))).of_enc_eq fun _ => rfl
    have h2 := (anyWithInput (test := fun r x => x == r.2.1.2) hB'
      (ComputableInPolyTime.beq (snd _ encNat) (hq2.comp (fst _ encNat)))).of_enc_eq fun _ => rfl
    have h3 := (anyWithInput (test := fun r x => x == r.2.1.2) hA'
      (ComputableInPolyTime.beq (snd _ encNat) (hq2.comp (fst _ encNat)))).of_enc_eq fun _ => rfl
    have h4 := (anyWithInput (test := fun r x => x == r.2.1.1) hB'
      (ComputableInPolyTime.beq (snd _ encNat) (hq1.comp (fst _ encNat)))).of_enc_eq fun _ => rfl
    exact (bool_or.comp ((bool_or.comp (hqb.prod (bool_and.comp (h1.prod h2)))).prod
      (bool_and.comp (h3.prod h4)))).of_enc_eq fun _ => rfl
  unfold rule1MaskStep
  exact ComputableInPolyTime.ite hcond hmap hmask

/-- `branchXStep` is polynomial-time computable. -/
theorem computableInPolyTime_branchXStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) =>
        branchXStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
      (encList encNat) := by
  let encIn := encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × _ => p.1.1) encIn encUnary :=
    (fst encUnary _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × _ => p.1.2.1) encIn encUnary :=
    (fst encUnary encUnary).comp ((snd encUnary _).comp (fst _ _))
  have hthr : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × _ => p.1.2.2) encIn encUnary :=
    (snd encUnary encUnary).comp ((snd encUnary _).comp (fst _ _))
  have hA : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × _ => p.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × _ => p.2.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hX : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × _ => p.2.2.2) encIn (encList encNat) :=
    (snd (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))
  have hAlen := (length_list encNat).comp hA
  have hBlen := (length_list encNat).comp hB
  have hXlen := (length_list encNat).comp hX
  have hlt := unary_lt.comp (hXlen.prod hthr)
  have hc1 := bool_and.comp ((unary_beq hAlen hi).prod (unary_le.comp (hj.prod hBlen)))
  have hc2 := bool_and.comp ((unary_beq hAlen hj).prod (unary_le.comp (hi.prod hBlen)))
  have hX1 := ComputableInPolyTime.ite hc1
    (computableInPolyTime_addNewFromList.comp (hX.prod hA)) hX
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) =>
        p.2.2.1.foldl (fun acc v =>
          if acc.length < p.1.2.2 && !acc.any (· == v) then
            addNewFromList acc (v :: (p.2.2.1.filter (fun w => decide (w ≠ v))).take (p.1.1 - 1))
          else acc)
          (if p.2.1.length == p.1.1 && decide (p.1.2.1 ≤ p.2.2.1.length) then
            addNewFromList p.2.2.2 p.2.1 else p.2.2.2))
      encIn (encList encNat) := by
    let encQ := encPair (encPair encIn (encList encNat)) encNat
    have hstep : ComputableInPolyTime
        (fun q : (((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × List ℕ) × ℕ =>
          if q.1.2.length < q.1.1.1.2.2 && !q.1.2.any (· == q.2) then
            addNewFromList q.1.2
              (q.2 :: (q.1.1.2.2.1.filter (fun w => decide (w ≠ q.2))).take (q.1.1.1.1 - 1))
          else q.1.2)
        encQ (encList encNat) := by
      have hp := (fst encIn (encList encNat)).comp (fst _ encNat)
      have hacc := (snd encIn (encList encNat)).comp (fst _ encNat)
      have hv := snd (encPair encIn (encList encNat)) encNat
      have hB' := hB.comp hp
      have hi' := hi.comp hp
      have hthr' := hthr.comp hp
      have hcond_lt := unary_lt.comp (((length_list encNat).comp hacc).prod hthr')
      have hcond_not := bool_not.comp
        (anyWithInput (test := fun q x => x == q.2) hacc
          (ComputableInPolyTime.beq (snd _ encNat) (hv.comp (fst _ encNat))))
      have hcond := bool_and.comp (hcond_lt.prod hcond_not)
      have hfilt := filterWithInput (test := fun q w => decide (w ≠ q.2)) hB'
        (decide_ne (snd _ encNat) (hv.comp (fst _ encNat)))
      have hsub := unary_sub.comp (hi'.prod (const 1))
      have hS := (cons encNat).comp (hv.prod (listTakeWithInput hfilt hsub))
      exact ComputableInPolyTime.ite hcond
        (computableInPolyTime_addNewFromList.comp (hacc.prod hS)) hacc
    refine foldlWith (encA := encNat) (encL := encList encNat) (encP := encIn)
      (encB := encList encNat) (par := id) (list := fun p => p.2.2.1)
      (init := fun p =>
        if p.2.1.length == p.1.1 && decide (p.1.2.1 ≤ p.2.2.1.length) then
          addNewFromList p.2.2.2 p.2.1 else p.2.2.2)
      (step := fun p acc v =>
        if acc.length < p.1.2.2 && !acc.any (· == v) then
          addNewFromList acc (v :: (p.2.2.1.filter (fun w => decide (w ≠ v))).take (p.1.1 - 1))
        else acc)
      id' hB hX1 hstep (B := fun p => 3 * (encIn p).length + 4)
      (((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 4)) ?_
    intro p k _
    set initX := if p.2.1.length == p.1.1 && decide (p.1.2.1 ≤ p.2.2.1.length) then
      addNewFromList p.2.2.2 p.2.1 else p.2.2.2
    have hsplit : ∀ (vs : List ℕ) (acc : List ℕ),
        (∃ pref : List ℕ, acc = pref ++ initX ∧ pref.Nodup ∧ (∀ u ∈ pref, u ∈ p.2.2.1)) →
        (∀ v ∈ vs, v ∈ p.2.2.1) →
        ∃ pref' : List ℕ,
          vs.foldl (fun acc v =>
            if acc.length < p.1.2.2 && !acc.any (· == v) then
              addNewFromList acc (v :: (p.2.2.1.filter (fun w => decide (w ≠ v))).take (p.1.1 - 1))
            else acc) acc = pref' ++ initX ∧
          pref'.Nodup ∧ (∀ u ∈ pref', u ∈ p.2.2.1) := by
      intro vs
      induction vs with
      | nil => intro acc h _; exact h
      | cons v vs ih =>
        intro acc ⟨pref, hacc, hpnd, hpmem⟩ hvs
        dsimp only [List.foldl_cons]
        apply ih _ _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        split_ifs
        · let S := v :: (p.2.2.1.filter (fun w => decide (w ≠ v))).take (p.1.1 - 1)
          have hSsub : ∀ u ∈ S, u ∈ p.2.2.1 := fun u hu => by
            rcases List.mem_cons.mp hu with heq | hu'
            · rw [heq]; exact hvs v (List.mem_cons_self ..)
            · exact (List.mem_filter.mp (List.mem_of_mem_take hu')).1
          obtain ⟨pref2, hadd, hp2nd, hp2mem, _⟩ := exists_prefix_addNewFromList acc S
          refine ⟨pref2 ++ pref, by rw [hadd, hacc, List.append_assoc], ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hp2nd, hpnd, fun a ha b hb hab => ?_⟩
            have hnot := (hp2mem a ha).2
            rw [hacc] at hnot
            exact hnot (List.mem_append_left _ (hab ▸ hb))
          · intro u hu
            rcases List.mem_append.mp hu with h1 | h2
            · exact hSsub u (hp2mem u h1).1
            · exact hpmem u h2
        · exact ⟨pref, hacc, hpnd, hpmem⟩
    obtain ⟨pref, hfold_eq, hpnd, hpmem⟩ := hsplit (p.2.2.1.take k) initX
      ⟨[], rfl, List.nodup_nil, (fun _ h => by cases h)⟩ (fun _ h => List.mem_of_mem_take h)
    dsimp only [id]
    rw [hfold_eq, encList_append, List.length_append]
    have hpref_len : (encList encNat pref).length ≤ (encList encNat p.2.2.1).length :=
      length_encList_nodup_subset_le hpnd hpmem
    have hinit_len : (encList encNat initX).length ≤
        (encList encNat p.2.1).length + (encList encNat p.2.2.2).length := by
      dsimp only [initX]
      split_ifs
      · obtain ⟨p1, h1, h1nd, h1mem, _⟩ := exists_prefix_addNewFromList p.2.2.2 p.2.1
        rw [h1, encList_append, List.length_append]
        have := length_encList_nodup_subset_le h1nd (fun u hu => (h1mem u hu).1)
        omega
      · omega
    have hA_le : (encList encNat p.2.1).length ≤ (encIn p).length :=
      (length_le_encPair_left _ _ p.2).trans (length_le_encPair_right _ _ p)
    have hB_le : (encList encNat p.2.2.1).length ≤ (encIn p).length :=
      ((length_le_encPair_left _ _ p.2.2).trans (length_le_encPair_right _ _ p.2)).trans
        (length_le_encPair_right _ _ p)
    have hX_le : (encList encNat p.2.2.2).length ≤ (encIn p).length :=
      ((length_le_encPair_right _ _ p.2.2).trans (length_le_encPair_right _ _ p.2)).trans
        (length_le_encPair_right _ _ p)
    omega
  unfold branchXStep
  exact (ComputableInPolyTime.ite hlt (ComputableInPolyTime.ite hc2 hfold hX1) hX).of_enc_eq
    fun _ => by simp

/-- `smallerSideUnionList G i j` equals `scanBicliques G (smallerSideUnionStep i j) []`. -/
theorem smallerSideUnionList_eq_scanBicliques (G : Graph) (i j : ℕ) :
    smallerSideUnionList G i j = scanBicliques G (smallerSideUnionStep i j) [] := by rfl

/-- `findBranchSetX G i j threshold` equals `scanBicliques G (branchXStep i j threshold) []`. -/
theorem findBranchSetX_eq_scanBicliques (G : Graph) (i j threshold : ℕ) :
    findBranchSetX G i j threshold = scanBicliques G (branchXStep i j threshold) [] := by rfl

/-- At every tick `t`, `paddedScanStep` with `smallerSideUnionStep` maintains a duplicate-free
subset of `G.vertices`. -/
theorem paddedScanStep_smallerSideUnion_inv (G : Graph) (i j t : ℕ) :
    let acc := ((paddedScanStep G (degenOrder G) (degenBound G (degenOrder G))
      (smallerSideUnionStep i j))^[t] (0, 0, [])).2.2
    acc.Nodup ∧ ∀ v ∈ acc, v ∈ G.vertices := by
  refine paddedScanStep_invariant G (degenOrder G) (degenBound G (degenOrder G))
    (smallerSideUnionStep i j) [] (fun acc => acc.Nodup ∧ ∀ v ∈ acc, v ∈ G.vertices)
    ⟨List.nodup_nil, fun _ h => by cases h⟩ ?_ t
  intro r _ mask _ acc ⟨hnd, hmem⟩
  set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
  set B := commonNeighbors G A
  obtain ⟨hAnd, hBnd, hA, hB, _⟩ := subsetByMask_commonNeighbors_props G r mask
  dsimp only [smallerSideUnionStep]
  have h1 : let acc₁ := if A.length == i && j ≤ B.length then addNewFromList acc A else acc
      acc₁.Nodup ∧ ∀ v ∈ acc₁, v ∈ G.vertices := by
    dsimp only
    split_ifs
    · exact ⟨nodup_addNewFromList hnd hAnd, fun v hv => by
        rcases mem_addNewFromList_iff.mp hv with h | h
        · exact hmem v h
        · exact hA v h⟩
    · exact ⟨hnd, hmem⟩
  by_cases h2 : (A.length == j && decide (i ≤ B.length)) = true
  · simp only [h2, ↓reduceIte]
    exact ⟨nodup_addNewFromList h1.1 hBnd, fun v hv => by
      rcases mem_addNewFromList_iff.mp hv with h | h
      · exact h1.2 v h
      · exact hB v h⟩
  · have h2f := Bool.eq_false_iff.mpr h2
    simp only [h2f, Bool.false_eq_true, ↓reduceIte]
    exact h1

/-- At every tick `t`, `paddedScanStep` with `branchXStep` maintains a duplicate-free subset of
`G.vertices`. -/
theorem paddedScanStep_branchX_inv (G : Graph) (i j threshold t : ℕ) :
    let acc := ((paddedScanStep G (degenOrder G) (degenBound G (degenOrder G))
      (branchXStep i j threshold))^[t] (0, 0, [])).2.2
    acc.Nodup ∧ ∀ v ∈ acc, v ∈ G.vertices := by
  refine paddedScanStep_invariant G (degenOrder G) (degenBound G (degenOrder G))
    (branchXStep i j threshold) [] (fun acc => acc.Nodup ∧ ∀ v ∈ acc, v ∈ G.vertices)
    ⟨List.nodup_nil, fun _ h => by cases h⟩ ?_ t
  intro r _ mask _ acc ⟨hnd, hmem⟩
  set A := subsetByMask (laterNeighbors G (degenOrder G) r) mask
  set B := commonNeighbors G A
  have hAnd : A.Nodup := nodup_subsetByMask (nodup_laterNeighbors (nodup_degenOrder G) r) mask
  have hA : ∀ a ∈ A, a ∈ G.vertices := fun a ha =>
    mem_degenOrder_iff.mp (List.mem_of_mem_drop
      (mem_laterNeighbors_iff.mp ((subsetByMask_sublist _ _).subset ha)).1)
  have hB : ∀ b ∈ B, b ∈ G.vertices := fun b hb => (mem_commonNeighbors_iff.mp hb).1
  dsimp only [branchXStep]
  by_cases hlt : acc.length < threshold
  · simp only [hlt, ↓reduceIte]
    have h1 : let acc₁ := if A.length == i && j ≤ B.length then addNewFromList acc A else acc
        acc₁.Nodup ∧ ∀ v ∈ acc₁, v ∈ G.vertices := by
      dsimp only
      split_ifs
      · exact ⟨nodup_addNewFromList hnd hAnd, fun v hv => by
          rcases mem_addNewFromList_iff.mp hv with h | h
          · exact hmem v h
          · exact hA v h⟩
      · exact ⟨hnd, hmem⟩
    by_cases h2 : (A.length == j && decide (i ≤ B.length)) = true
    · simp only [h2, ↓reduceIte]
      have hfold : ∀ (vs a : List ℕ), (∀ v ∈ vs, v ∈ B) → (a.Nodup ∧ ∀ v ∈ a, v ∈ G.vertices) →
          let res := vs.foldl (fun acc v =>
            if acc.length < threshold && !acc.any (· == v) then
              addNewFromList acc (v :: (B.filter (fun w => decide (w ≠ v))).take (i - 1))
            else acc) a
          res.Nodup ∧ ∀ v ∈ res, v ∈ G.vertices := by
        intro vs
        induction vs with
        | nil => intro a _ ha; exact ha
        | cons v vs ih =>
          intro a hvs ha
          dsimp only [List.foldl_cons]
          apply ih _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
          split_ifs
          · refine ⟨nodup_addNewFromList ha.1 (List.nodup_cons.mpr ⟨fun hv => by
                have := (List.mem_filter.mp (List.mem_of_mem_take hv)).2; simp at this,
              ((nodup_commonNeighbors G A).filter _).take⟩), fun u hu => ?_⟩
            rcases mem_addNewFromList_iff.mp hu with h | h
            · exact ha.2 u h
            · rcases List.mem_cons.mp h with heq | hu'
              · rw [heq]; exact hB v (hvs v (List.mem_cons_self ..))
              · exact hB u (List.mem_filter.mp (List.mem_of_mem_take hu')).1
          · exact ha
      exact hfold B _ (fun _ h => h) h1
    · have h2f := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      exact h1
  · simp only [hlt, ↓reduceIte]
    exact ⟨hnd, hmem⟩

end Papers.arxiv_2308_00501
