module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2305_08519.Automorphism
public import Papers.arxiv_2305_08519.Barycentric

import TauCeti.Order.Partition.Finpartition

/-!
# Equitable Partitions and Two-Way Reduced KKT Equivalence

Formalizes Section 7 (`\label{sec:hrf}`, lines 729–820) and the orbit-partition remark at line 633
of `arXiv:2305.08519v2` (*On Generalized KKT Points for the Motzkin-Straus Program* by Beretta,
Torcinovich, and Pelillo) in `0_main.tex` under standard Lean
axioms:

1. **Four-vertex paw counterexample (`Papers.arxiv_2305_08519`)**:
   explicit graph `pawCounterexampleGraph` (`Fig2.pdf`) and
   partition `pawPartition` (`![{0, 1}, {2, 3}]`) showing that `baryCoords pawPartition` maps
   `charVec Finset.univ` into the reduced open-simplex KKT set while `charVec Finset.univ` does
   not belong to `gkktSet pawCounterexampleGraph c` or `kktSet pawCounterexampleGraph c`.
2. **Equitable families and edge-density characterizations**:
   neighbor-count definition `IsEquitableFamily`, bridge `isEquitableFamily_induce_iff` with
   induced subgraphs `G.induce (S : Set V)`, edge-density criterion
   `isEquitableFamily_iff_edgeDensity_eq` (with subset invariance `.edgeDensity_subset_left` /
   `.edgeDensity_subset_right`), and structural regularity equivalence
   `isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq`.
3. **Standard constructions and automorphism-orbit partitions**:
   singleton and atomic `⊥` partitions (`isEquitableFamily_singleton`, `isEquitableFamily_bot`),
   unit and top regularity equivalences (`isRegularOfDegree_induce_iff_isEquitableFamily_unit`,
   `isRegularOfDegree_induce_iff_isEquitableFamily_top`), clique characterization
   `isClique_iff_forall_finpartition_isEquitableFamily`, and subgroup orbit partition
   `orbitFinpartition` (`isEquitableFamily_orbitFinpartition`,
   `separatesValues_orbitFinpartition_symmetrizeGKKT`).
4. **Two-way reduced KKT characterization**:
   exact equivalence `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet` (plus `Finpartition`,
   `IsEnumeration`, and convex-combination forms) and concrete joint witness
   `baryCoords_mem_gkktSet_witness`.

## Main declarations

* `Papers.arxiv_2305_08519.pawCounterexampleGraph`,
  `Papers.arxiv_2305_08519.pawPartition`,
  `Papers.arxiv_2305_08519.baryCoords_pawPartition_mem_relIntKKTSet`,
  `Papers.arxiv_2305_08519.charVec_univ_notMem_gkktSet_pawCounterexampleGraph`,
  `Papers.arxiv_2305_08519.charVec_univ_notMem_kktSet_pawCounterexampleGraph`.
* `Papers.arxiv_2305_08519.IsEquitableFamily`,
  `Papers.arxiv_2305_08519.isEquitableFamily_induce_iff`,
  `Papers.arxiv_2305_08519.isEquitableFamily_iff_edgeDensity_eq`,
  `Papers.arxiv_2305_08519.isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq`.
* `Papers.arxiv_2305_08519.isEquitableFamily_bot`,
  `Papers.arxiv_2305_08519.isRegularOfDegree_induce_iff_isEquitableFamily_unit`,
  `Papers.arxiv_2305_08519.isRegularOfDegree_induce_iff_isEquitableFamily_top`,
  `Papers.arxiv_2305_08519.isClique_iff_forall_finpartition_isEquitableFamily`,
  `Papers.arxiv_2305_08519.orbitFinpartition`,
  `Papers.arxiv_2305_08519.mem_part_orbitFinpartition_iff`,
  `Papers.arxiv_2305_08519.isEquitableFamily_orbitFinpartition`,
  `Papers.arxiv_2305_08519.separatesValues_orbitFinpartition_symmetrizeGKKT`.
* `Papers.arxiv_2305_08519.mem_gkktSet_iff_baryCoords_mem_relIntKKTSet`,
  `Papers.arxiv_2305_08519.mem_gkktSet_iff_baryCoords_mem_relIntKKTSet_finpartition`,
  `Papers.arxiv_2305_08519.mem_gkktSet_iff_baryCoords_mem_relIntKKTSet_of_isEnumeration`,
  `Papers.arxiv_2305_08519.sum_smul_charVec_mem_gkktSet_iff_mem_relIntKKTSet`,
  `Papers.arxiv_2305_08519.baryCoords_mem_gkktSet_witness`.

## Source correspondence

Corresponds to `0_main.tex`:
* `\label{fig:counterexample}` (`Fig2.pdf`, lines 730–762): `pawCounterexampleGraph`,
  `pawPartition`, `baryCoords_pawPartition_mem_relIntKKTSet`,
  `charVec_univ_notMem_gkktSet_pawCounterexampleGraph`,
  `charVec_univ_notMem_kktSet_pawCounterexampleGraph`.
* `\label{def:highly}` (lines 764–766): `IsEquitableFamily`, `isEquitableFamily_def`,
  `isEquitableFamily_iff`, `isEquitableFamily_induce_iff`.
* `\label{prop:criterion}` (lines 769–782): `isEquitableFamily_iff_edgeDensity_eq`,
  `IsEquitableFamily.edgeDensity_eq`, `IsEquitableFamily.edgeDensity_subset_left`,
  `IsEquitableFamily.edgeDensity_subset_right`, `isEquitableFamily_iff_subset_edgeDensity_eq`,
  `isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq`.
* `\label{prop:highly}` (lines 784–801) and remark at line 633:
  `isEquitableFamily_bot`, `isRegularOfDegree_induce_iff_isEquitableFamily_unit`,
  `isRegularOfDegree_induce_iff_isEquitableFamily_top`,
  `isClique_iff_forall_finpartition_isEquitableFamily`,
  `orbitFinpartition`, `mem_part_orbitFinpartition_iff`, `isEquitableFamily_orbitFinpartition`,
  `separatesValues_orbitFinpartition_symmetrizeGKKT`.
* `\label{thm:reduced-dynamics-converse}` (lines 803–820):
  `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet`,
  `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet_finpartition`,
  `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet_of_isEnumeration`,
  `sum_smul_charVec_mem_gkktSet_iff_mem_relIntKKTSet`,
  `baryCoords_mem_gkktSet_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open SimpleGraph Function
open scoped Finset Matrix

/-! ### 1. Four-Vertex Paw Counterexample to the Unrestricted Converse -/

section PawCounterexample

/-- The 4-vertex paw graph on `Fin 4` in which vertex `0` is adjacent to `1, 2, 3` and vertices `2`
and `3` are adjacent, refuting the unrestricted converse of the reduced KKT theorem
(`\label{fig:counterexample}`, `Fig2.pdf`). -/
@[expose] def pawCounterexampleGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem pawCounterexampleGraph_def :
    pawCounterexampleGraph =
      { Adj := fun i j : Fin 4 ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem pawCounterexampleGraph_adj (i j : Fin 4) :
    pawCounterexampleGraph.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := Iff.rfl

/-- Computable adjacency decision procedure on `pawCounterexampleGraph`. -/
instance instDecidableRelPawCounterexampleGraphAdj :
    DecidableRel pawCounterexampleGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))))

/-- The two-part vertex partition `![{0, 1}, {2, 3}]` of `Fin 4` for `pawCounterexampleGraph`. -/
@[expose] def pawPartition : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]

theorem pawPartition_def : pawPartition = ![({0, 1} : Finset (Fin 4)), {2, 3}] := rfl

@[simp]
theorem pawPartition_zero : pawPartition 0 = {0, 1} := rfl

@[simp]
theorem pawPartition_one : pawPartition 1 = {2, 3} := rfl

/-- `pawPartition` partitions the support of the uniform barycenter `charVec Finset.univ` on
`Fin 4`. -/
theorem isSupportPartition_pawPartition :
    IsSupportPartition (charVec (Finset.univ : Finset (Fin 4))) pawPartition := by
  rw [isSupportPartition_iff, suppFinset_charVec Finset.univ_nonempty]
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ; fin_cases ℓ <;> decide
  · intro ℓ m hne
    fin_cases ℓ <;> fin_cases m
    · exact absurd rfl hne
    · change Disjoint ({0, 1} : Finset (Fin 4)) {2, 3}; decide
    · change Disjoint ({2, 3} : Finset (Fin 4)) {0, 1}; decide
    · exact absurd rfl hne
  · decide

/-- `pawPartition` separates distinct values of `charVec Finset.univ`. -/
theorem separatesDistinctValues_pawPartition :
    SeparatesDistinctValues (charVec (Finset.univ : Finset (Fin 4))) pawPartition := by
  rw [isSupportPartition_pawPartition.separatesDistinctValues_iff]
  intro ℓ i _ j _
  rw [charVec_of_mem (Finset.mem_univ i), charVec_of_mem (Finset.mem_univ j)]

/-- Each part of `pawPartition` has cardinality `2`. -/
@[simp]
theorem card_pawPartition (ℓ : Fin 2) : (pawPartition ℓ).card = 2 := by
  fin_cases ℓ <;> decide

/-- Every pair of parts in `pawPartition` has edge density `1 / 2` in `pawCounterexampleGraph`. -/
@[simp]
theorem edgeDensity_pawPartition (ℓ m : Fin 2) :
    pawCounterexampleGraph.edgeDensity (pawPartition ℓ) (pawPartition m) = 1 / 2 := by
  have hcnt :
      (pawCounterexampleGraph.interedges (pawPartition ℓ) (pawPartition m)).card = 2 := by
    fin_cases ℓ <;> fin_cases m <;> decide
  rw [pawCounterexampleGraph.edgeDensity_def, hcnt, card_pawPartition, card_pawPartition]
  norm_num

/-- Every entry of `densityMatrix pawCounterexampleGraph pawPartition` equals `1 / 2`. -/
theorem densityMatrix_pawPartition_apply (ℓ m : Fin 2) :
    densityMatrix pawCounterexampleGraph pawPartition ℓ m = 1 / 2 := by
  rw [densityMatrix_apply, edgeDensity_pawPartition]
  norm_num

/-- The barycentric coordinates of `charVec Finset.univ` with respect to `pawPartition` equal
`(1 / 2, 1 / 2)`. -/
theorem baryCoords_pawPartition_apply (ℓ : Fin 2) :
    baryCoords pawPartition (charVec (Finset.univ : Finset (Fin 4))) ℓ = 1 / 2 := by
  fin_cases ℓ <;> simp [baryCoords_apply] <;> norm_num

/-- **Paw-graph reduced KKT membership**: for every `c : ℝ`, the barycentric coordinate vector of
`charVec Finset.univ` with respect to `pawPartition` belongs to the reduced open-simplex KKT set. -/
theorem baryCoords_pawPartition_mem_relIntKKTSet (c : ℝ) :
    baryCoords pawPartition (charVec (Finset.univ : Finset (Fin 4))) ∈
      relIntKKTSet
        (densityMatrix pawCounterexampleGraph pawPartition + c • (partCardDiag pawPartition)⁻¹)
        (Finset.univ : Finset (Fin 2)) := by
  rw [mem_relIntKKTSet_univ_iff
    (isSymm_densityMatrix_add_smul_inv_partCardDiag pawCounterexampleGraph pawPartition c)]
  refine ⟨baryCoords_mem_simplexRelInt_univ_of_separatesDistinctValues
    (charVec_mem_stdSimplexVec Finset.univ_nonempty) isSupportPartition_pawPartition
    separatesDistinctValues_pawPartition, 1 / 2 + c / 4, fun ℓ ↦ ?_⟩
  rw [densityMatrix_add_smul_inv_partCardDiag_mulVec_apply pawCounterexampleGraph
    isSupportPartition_pawPartition.nonempty, Fin.sum_univ_two]
  simp only [edgeDensity_pawPartition, baryCoords_pawPartition_apply, card_pawPartition,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat]
  ring

/-- **Paw-graph generalized-KKT non-membership**: for every `c : ℝ`, the uniform barycenter
`charVec Finset.univ` does not belong to `gkktSet pawCounterexampleGraph c`. -/
theorem charVec_univ_notMem_gkktSet_pawCounterexampleGraph (c : ℝ) :
    charVec (Finset.univ : Finset (Fin 4)) ∉ gkktSet pawCounterexampleGraph c := by
  rw [charVec_mem_gkktSet_iff pawCounterexampleGraph Finset.univ_nonempty]
  rintro ⟨d, hd⟩
  have hbij : Set.BijOn (SimpleGraph.Iso.refl : pawCounterexampleGraph ≃g pawCounterexampleGraph)
      ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) Set.univ := by
    rw [Finset.coe_univ]
    exact Set.bijOn_id _
  let e : pawCounterexampleGraph.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ≃g
      pawCounterexampleGraph :=
    ((SimpleGraph.Iso.refl : pawCounterexampleGraph ≃g pawCounterexampleGraph).induce hbij).trans
      (SimpleGraph.induceUnivIso pawCounterexampleGraph)
  have hd' : pawCounterexampleGraph.IsRegularOfDegree d := (iso_isRegularOfDegree_iff e).mp hd
  have h01 : pawCounterexampleGraph.degree 0 ≠ pawCounterexampleGraph.degree 1 := by decide
  exact h01 ((hd' 0).trans (hd' 1).symm)

/-- **Paw-graph KKT non-membership**: for every `c : ℝ`, `charVec Finset.univ` does not belong to
`kktSet pawCounterexampleGraph c`. -/
theorem charVec_univ_notMem_kktSet_pawCounterexampleGraph (c : ℝ) :
    charVec (Finset.univ : Finset (Fin 4)) ∉ kktSet pawCounterexampleGraph c :=
  fun hx ↦ charVec_univ_notMem_gkktSet_pawCounterexampleGraph c
    (kktSet_subset_gkktSet pawCounterexampleGraph c hx)

end PawCounterexample

/-! ### 2. Equitable Families and Induced-Subgraph Bridge -/

section EquitableDefs

/-- An indexed family `F : ι → Finset V` of nonempty pairwise disjoint subsets is **equitable**
for `G` if for every `ℓ, m : ι`, every vertex `i ∈ F ℓ` has the same
number `(F m ∩ G.neighborFinset i).card` of neighbors in `F m`. -/
def IsEquitableFamily {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : ι → Finset V) : Prop :=
  (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧
    ∀ ℓ m : ι, ∃ d : ℕ, ∀ i ∈ F ℓ, (F m ∩ G.neighborFinset i).card = d

theorem isEquitableFamily_def {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : ι → Finset V) :
    IsEquitableFamily G F ↔
      (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧
        ∀ ℓ m : ι, ∃ d : ℕ, ∀ i ∈ F ℓ, (F m ∩ G.neighborFinset i).card = d :=
  Iff.rfl

@[simp, grind =]
theorem isEquitableFamily_iff {V ι : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : ι → Finset V} :
    IsEquitableFamily G F ↔
      (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧
        ∀ ℓ m : ι, ∃ d : ℕ, ∀ i ∈ F ℓ, (F m ∩ G.neighborFinset i).card = d :=
  Iff.rfl

end EquitableDefs

section EquitableDot

variable {V ι : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : ι → Finset V}

theorem IsEquitableFamily.nonempty (h : IsEquitableFamily G F) (ℓ : ι) :
    (F ℓ).Nonempty :=
  (isEquitableFamily_iff.mp h).1 ℓ

theorem IsEquitableFamily.pairwise_disjoint (h : IsEquitableFamily G F) :
    Pairwise (Disjoint on F) :=
  (isEquitableFamily_iff.mp h).2.1

theorem IsEquitableFamily.exists_card_inter_neighborFinset_eq (h : IsEquitableFamily G F)
    (ℓ m : ι) :
    ∃ d : ℕ, ∀ i ∈ F ℓ, (F m ∩ G.neighborFinset i).card = d :=
  (isEquitableFamily_iff.mp h).2.2 ℓ m

end EquitableDot

section EquitableHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma card_inter_neighborFinset_eq_card_filter_adj (i : V) (S : Finset V) :
    (S ∩ G.neighborFinset i).card = (S.filter (G.Adj i)).card := by
  rw [filter_adj_eq_neighborFinset_inter G i S, Finset.inter_comm]

/-- Lifting a family of subsets of `↥(S : Set V)` to `V` via `Subtype.val` preserves
`IsEquitableFamily`. -/
theorem isEquitableFamily_map_subtype_iff {ι : Type*} {S : Finset V}
    (F : ι → Finset ↥(S : Set V)) :
    IsEquitableFamily G (fun ℓ ↦ (F ℓ).map (Function.Embedding.subtype _)) ↔
      IsEquitableFamily (G.induce (S : Set V)) F := by
  classical
  have hne_iff :
      (∀ ℓ, ((F ℓ).map (Function.Embedding.subtype _)).Nonempty) ↔ ∀ ℓ, (F ℓ).Nonempty := by
    refine forall_congr' fun ℓ ↦ ?_
    simp [Finset.map_nonempty]
  have hdisj_iff :
      Pairwise (Disjoint on fun ℓ ↦ (F ℓ).map (Function.Embedding.subtype _)) ↔
        Pairwise (Disjoint on F) := by
    refine forall₃_congr fun ℓ m _ ↦ ?_
    simp [Finset.disjoint_map]
  have hcard_eq : ∀ (ℓ m : ι) (u : ↥(S : Set V)),
      ((F m).map (Function.Embedding.subtype _) ∩ G.neighborFinset u.1).card =
        (F m ∩ (G.induce (S : Set V)).neighborFinset u).card := by
    intro ℓ m u
    refine (Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ?_)).symm
    · obtain ⟨hwF, hwb⟩ := Finset.mem_inter.mp hw
      have hadj : G.Adj u.1 w.1 := ((G.induce (S : Set V)).mem_neighborFinset u w).mp hwb
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨w, hwF, rfl⟩,
        (G.mem_neighborFinset u.1 w.1).mpr hadj⟩
    · obtain ⟨hjm, hjb⟩ := Finset.mem_inter.mp hj
      obtain ⟨w, hwF, hwj⟩ := Finset.mem_map.mp hjm
      have hwj' : w.1 = j := hwj
      have hadj : G.Adj u.1 w.1 := hwj' ▸ (G.mem_neighborFinset u.1 j).mp hjb
      exact ⟨w, Finset.mem_inter.mpr ⟨hwF,
        ((G.induce (S : Set V)).mem_neighborFinset u w).mpr hadj⟩, hwj⟩
  rw [isEquitableFamily_iff, isEquitableFamily_iff, hne_iff, hdisj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun ℓ m ↦ exists_congr fun d ↦ ?_
  constructor
  · intro h u hu
    rw [← hcard_eq ℓ m u]
    exact h u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  · intro h i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
    change ((F m).map (Function.Embedding.subtype _) ∩ G.neighborFinset u.1).card = d
    rw [hcard_eq ℓ m u]
    exact h u hu

/-- **Induced-subgraph equivalence for equitable families**: a family `F : ι → Finset V` with
`∀ ℓ, F ℓ ⊆ S` is equitable for `G` if and only if its restriction `fun ℓ ↦ (F ℓ).subtype (· ∈ S)`
is equitable for `G.induce (S : Set V)`. -/
theorem isEquitableFamily_induce_iff {ι : Type*} {S : Finset V} {F : ι → Finset V}
    (hsub : ∀ ℓ, F ℓ ⊆ S) :
    IsEquitableFamily (G.induce (S : Set V))
        (fun ℓ ↦ ((F ℓ).subtype (· ∈ S) : Finset ↥(S : Set V))) ↔
      IsEquitableFamily G F := by
  rw [← isEquitableFamily_map_subtype_iff G]
  have hfun : (fun ℓ ↦ ((F ℓ).subtype (· ∈ S) : Finset ↥(S : Set V)).map
      (Function.Embedding.subtype (fun x ↦ x ∈ (S : Set V)))) = F := by
    ext ℓ i
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨hsub ℓ hi, hi⟩⟩
  exact iff_of_eq (congrArg (IsEquitableFamily G) hfun)

end EquitableHelpers

/-! ### 3. Edge-Density and Regularity Characterizations -/

section EquitableDensity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Edge-density criterion for equitable families**: `F` is equitable
for `G` if and only if its parts are nonempty and pairwise disjoint and
`(G.edgeDensity (F ℓ) (F m) : ℝ) = (G.edgeDensity {i} (F m) : ℝ)` for all `ℓ, m` and `i ∈ F ℓ`. -/
theorem isEquitableFamily_iff_edgeDensity_eq {ι : Type*} (F : ι → Finset V) :
    IsEquitableFamily G F ↔
      (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧
        ∀ ℓ m : ι, ∀ i ∈ F ℓ,
          (G.edgeDensity (F ℓ) (F m) : ℝ) = (G.edgeDensity {i} (F m) : ℝ) := by
  rw [isEquitableFamily_iff]
  refine and_congr_right fun hne ↦ and_congr_right fun _ ↦ forall₂_congr fun ℓ m ↦ ?_
  have hFℓ : ((F ℓ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne ℓ).card_pos.ne'
  have hFm : ((F m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne m).card_pos.ne'
  constructor
  · rintro ⟨d, hd⟩ i hi
    have h1 := sum_edgeDensity_singleton_eq_card_mul_edgeDensity G (F ℓ) (F m)
    have h2 : ∑ j ∈ F ℓ, (G.edgeDensity {j} (F m) : ℝ) =
        ((F ℓ).card : ℝ) * ((d : ℝ) / ((F m).card : ℝ)) := by
      calc
        ∑ j ∈ F ℓ, (G.edgeDensity {j} (F m) : ℝ)
            = ∑ _j ∈ F ℓ, ((d : ℝ) / ((F m).card : ℝ)) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [edgeDensity_singleton_left_real G,
                  ← card_inter_neighborFinset_eq_card_filter_adj G, hd j hj]
        _ = ((F ℓ).card : ℝ) * ((d : ℝ) / ((F m).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hdens : (G.edgeDensity (F ℓ) (F m) : ℝ) = (d : ℝ) / ((F m).card : ℝ) :=
      mul_left_cancel₀ hFℓ (h1.symm.trans h2)
    rw [hdens, edgeDensity_singleton_left_real G,
      ← card_inter_neighborFinset_eq_card_filter_adj G, hd i hi]
  · intro hdens
    obtain ⟨i₀, hi₀⟩ := hne ℓ
    refine ⟨(F m ∩ G.neighborFinset i₀).card, fun i hi ↦ ?_⟩
    have heq : (G.edgeDensity {i} (F m) : ℝ) = (G.edgeDensity {i₀} (F m) : ℝ) :=
      (hdens i hi).symm.trans (hdens i₀ hi₀)
    rw [edgeDensity_singleton_left_real G, edgeDensity_singleton_left_real G,
      ← card_inter_neighborFinset_eq_card_filter_adj G,
      ← card_inter_neighborFinset_eq_card_filter_adj G, div_left_inj₀ hFm] at heq
    exact Nat.cast_inj.mp heq

end EquitableDensity

section EquitableDensityDot

variable {V ι : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : ι → Finset V}

/-- Every vertex `i ∈ F ℓ` has the same edge density toward `F m` as `F ℓ`. -/
theorem IsEquitableFamily.edgeDensity_eq (h : IsEquitableFamily G F) (ℓ m : ι) {i : V}
    (hi : i ∈ F ℓ) :
    (G.edgeDensity (F ℓ) (F m) : ℝ) = (G.edgeDensity {i} (F m) : ℝ) :=
  ((isEquitableFamily_iff_edgeDensity_eq G F).mp h).2.2 ℓ m i hi

/-- In an equitable family `F`, every nonempty subset `X ⊆ F ℓ` has the same edge density toward
`F m` as `F ℓ`. -/
theorem IsEquitableFamily.edgeDensity_subset_left (h : IsEquitableFamily G F) {ℓ : ι} (m : ι)
    {X : Finset V} (hXne : X.Nonempty) (hXsub : X ⊆ F ℓ) :
    (G.edgeDensity X (F m) : ℝ) = (G.edgeDensity (F ℓ) (F m) : ℝ) := by
  have hsum := sum_edgeDensity_singleton_eq_card_mul_edgeDensity G X (F m)
  have hconst : ∑ i ∈ X, (G.edgeDensity {i} (F m) : ℝ) =
      (X.card : ℝ) * (G.edgeDensity (F ℓ) (F m) : ℝ) := by
    calc
      ∑ i ∈ X, (G.edgeDensity {i} (F m) : ℝ)
          = ∑ _i ∈ X, (G.edgeDensity (F ℓ) (F m) : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ (h.edgeDensity_eq ℓ m (hXsub hi)).symm
      _ = (X.card : ℝ) * (G.edgeDensity (F ℓ) (F m) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hXne.card_pos.ne') (hsum.symm.trans hconst)

/-- In an equitable family `F`, every nonempty subset `Y ⊆ F m` has the same edge density from
`F ℓ` as `F m`. -/
theorem IsEquitableFamily.edgeDensity_subset_right (h : IsEquitableFamily G F) (ℓ : ι) {m : ι}
    {Y : Finset V} (hYne : Y.Nonempty) (hYsub : Y ⊆ F m) :
    (G.edgeDensity (F ℓ) Y : ℝ) = (G.edgeDensity (F ℓ) (F m) : ℝ) := by
  rw [G.edgeDensity_comm (F ℓ) Y, h.edgeDensity_subset_left ℓ hYne hYsub,
    G.edgeDensity_comm (F m) (F ℓ)]

end EquitableDensityDot

section EquitableStructural

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Subset-density characterization of `IsEquitableFamily G F`. -/
theorem isEquitableFamily_iff_subset_edgeDensity_eq {ι : Type*} (F : ι → Finset V) :
    IsEquitableFamily G F ↔
      (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧
        ∀ ℓ m : ι, ∀ ⦃X : Finset V⦄, X.Nonempty → X ⊆ F ℓ →
          ∀ ⦃Y : Finset V⦄, Y.Nonempty → Y ⊆ F m →
            (G.edgeDensity X (F m) : ℝ) = (G.edgeDensity (F ℓ) (F m) : ℝ) ∧
            (G.edgeDensity (F ℓ) (F m) : ℝ) = (G.edgeDensity (F ℓ) Y : ℝ) := by
  rw [isEquitableFamily_iff_edgeDensity_eq G F]
  refine and_congr_right fun hne ↦ and_congr_right fun hdisj ↦ ?_
  constructor
  · intro hdens
    have heq : IsEquitableFamily G F :=
      (isEquitableFamily_iff_edgeDensity_eq G F).mpr ⟨hne, hdisj, hdens⟩
    intro ℓ m X hXne hXsub Y hYne hYsub
    exact ⟨heq.edgeDensity_subset_left m hXne hXsub,
      (heq.edgeDensity_subset_right ℓ hYne hYsub).symm⟩
  · intro hsub ℓ m i hi
    exact (hsub ℓ m (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.mpr hi)
      (hne m) Finset.Subset.rfl).1.symm

/-- **Structural characterization of equitable families**: `F` is equitable for `G` if and only if
each `F ℓ` is nonempty and induces a regular subgraph `G[F ℓ]`, `F` is pairwise disjoint, and for
every `ℓ ≠ m` all vertices in `F ℓ` have the same number of neighbors in `F m`. -/
theorem isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq {ι : Type*}
    (F : ι → Finset V) :
    IsEquitableFamily G F ↔
      (∀ ℓ, (F ℓ).Nonempty ∧ ∃ d : ℕ, (G.induce (F ℓ : Set V)).IsRegularOfDegree d) ∧
      Pairwise (Disjoint on F) ∧
      ∀ ℓ m, ℓ ≠ m → ∃ d : ℕ, ∀ i ∈ F ℓ, (F m ∩ G.neighborFinset i).card = d := by
  rw [isEquitableFamily_iff]
  constructor
  · rintro ⟨hne, hdisj, hcard⟩
    refine ⟨fun ℓ ↦ ⟨hne ℓ, ?_⟩, hdisj, fun ℓ m _ ↦ hcard ℓ m⟩
    obtain ⟨d, hd⟩ := hcard ℓ ℓ
    refine ⟨d, fun u ↦ ?_⟩
    rw [degree_induce_eq_card_filter_adj G, ← card_inter_neighborFinset_eq_card_filter_adj G]
    exact hd u.1 u.2
  · rintro ⟨hreg, hdisj, hcross⟩
    refine ⟨fun ℓ ↦ (hreg ℓ).1, hdisj, fun ℓ m ↦ ?_⟩
    rcases eq_or_ne ℓ m with rfl | hne
    · obtain ⟨d, hd⟩ := (hreg ℓ).2
      refine ⟨d, fun i hi ↦ ?_⟩
      rw [card_inter_neighborFinset_eq_card_filter_adj G,
        ← degree_induce_eq_card_filter_adj G ⟨i, hi⟩]
      exact hd ⟨i, hi⟩
    · exact hcross ℓ m hne

/-- The singleton family `u ↦ {u.1}` indexed by `↥(S : Set V)` is equitable for `G`. -/
theorem isEquitableFamily_singleton (S : Finset V) :
    IsEquitableFamily G (fun u : ↥(S : Set V) ↦ ({u.1} : Finset V)) := by
  refine ⟨fun u ↦ Finset.singleton_nonempty u.1,
    fun u v huv ↦ Finset.disjoint_singleton.mpr (Subtype.coe_injective.ne huv),
    fun u v ↦ ⟨({v.1} ∩ G.neighborFinset u.1).card, fun i hi ↦ ?_⟩⟩
  rw [Finset.mem_singleton.mp hi]

end EquitableStructural

section EquitableCliqueAndEnum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any pairwise disjoint family `F` of nonempty subsets of a clique `S` is equitable for `G`. -/
theorem IsClique.isEquitableFamily {ι : Type*} {S : Finset V}
    (hcliq : G.IsClique (S : Set V)) {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty)
    (hdisj : Pairwise (Disjoint on F)) (hsub : ∀ ℓ, F ℓ ⊆ S) :
    IsEquitableFamily G F := by
  refine ⟨hne, hdisj, fun ℓ m ↦ ?_⟩
  rcases eq_or_ne ℓ m with rfl | hlm
  · refine ⟨(F ℓ).card - 1, fun i hi ↦ ?_⟩
    have hnb : F ℓ ∩ G.neighborFinset i = (F ℓ).erase i := by
      ext j
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hj, hadj⟩ ↦ ⟨(G.ne_of_adj hadj).symm, hj⟩,
        fun ⟨hji, hj⟩ ↦ ⟨hj, hcliq (hsub ℓ hi) (hsub ℓ hj) hji.symm⟩⟩
    rw [hnb, Finset.card_erase_of_mem hi]
  · refine ⟨(F m).card, fun i hi ↦ ?_⟩
    have hnb : F m ∩ G.neighborFinset i = F m := by
      ext j
      simp only [Finset.mem_inter, G.mem_neighborFinset, and_iff_left_iff_imp]
      intro hj
      have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp (hdisj hlm) hi (h ▸ hj)
      exact hcliq (hsub ℓ hi) (hsub m hj) hij
    rw [hnb]

/-- Every `Finpartition S` of a clique `S` is equitable for `G`. -/
theorem IsClique.isEquitableFamily_finpartition {S : Finset V} (hcliq : G.IsClique (S : Set V))
    (P : Finpartition S) :
    IsEquitableFamily G (Subtype.val : ↥P.parts → Finset V) :=
  IsClique.isEquitableFamily hcliq (fun B ↦ P.nonempty_of_mem_parts B.2)
    (fun A B hAB ↦ P.disjoint A.2 B.2 (Subtype.coe_injective.ne hAB)) (fun B ↦ P.le B.2)

/-- Transporting equitability from a `Finpartition` to any `IsEnumeration P.parts F`. -/
theorem IsEquitableFamily.of_isEnumeration {ι : Type*} [Fintype ι] {S : Finset V}
    {P : Finpartition S} {F : ι → Finset V} (henum : IsEnumeration P.parts F)
    (hhr : IsEquitableFamily G (Subtype.val : ↥P.parts → Finset V)) :
    IsEquitableFamily G F := by
  refine ⟨fun ℓ ↦ P.nonempty_of_mem_parts (henum.mem ℓ),
    fun ℓ m hne ↦ P.disjoint (henum.mem ℓ) (henum.mem m) (henum.injective.ne hne),
    fun ℓ m ↦ ?_⟩
  exact hhr.exists_card_inter_neighborFinset_eq ⟨F ℓ, henum.mem ℓ⟩ ⟨F m, henum.mem m⟩

end EquitableCliqueAndEnum

/-! ### 4. Standard Constructions and Automorphism-Orbit Partitions -/

section EquitableConstructions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private lemma parts_top_eq_singleton {S : Finset V} (hS : S.Nonempty) :
    (⊤ : Finpartition S).parts = {S} := by
  have hsub := Finpartition.parts_top_subset S
  rcases Finset.subset_singleton_iff.mp hsub with hemp | hsing
  · have hS_eq : S = ∅ := by
      simpa [hemp] using (⊤ : Finpartition S).sup_parts.symm
    exact absurd hS_eq hS.ne_empty
  · exact hsing

/-- **Discrete singleton partition**: the atomic partition
`⊥ : Finpartition S` is equitable for `G` (and hence for `G[S]`). -/
theorem isEquitableFamily_bot (S : Finset V) :
    IsEquitableFamily G (Subtype.val : ↥(⊥ : Finpartition S).parts → Finset V) := by
  refine ⟨fun B ↦ (⊥ : Finpartition S).nonempty_of_mem_parts B.2,
    fun A B hAB ↦ (⊥ : Finpartition S).disjoint A.2 B.2 (Subtype.coe_injective.ne hAB),
    fun B C ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := Finpartition.mem_bot_iff.mp B.2
  refine ⟨(C.1 ∩ G.neighborFinset a).card, fun i hi ↦ ?_⟩
  rw [← ha] at hi
  rw [Finset.mem_singleton.mp hi]

/-- **Single-set regularity criterion** (`\label{prop:highly}`, unit form): for nonempty
`S : Finset V`, `G[S]` is regular if and only if the one-element family `fun _ : Unit ↦ S` is
equitable for `G`. -/
theorem isRegularOfDegree_induce_iff_isEquitableFamily_unit {S : Finset V} (hS : S.Nonempty) :
    (∃ d : ℕ, (G.induce (S : Set V)).IsRegularOfDegree d) ↔
      IsEquitableFamily G (fun _ : Unit ↦ S) := by
  rw [isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq G]
  refine ⟨fun hreg ↦ ⟨fun _ ↦ ⟨hS, hreg⟩,
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab,
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab⟩,
    fun ⟨hreg, _, _⟩ ↦ (hreg ()).2⟩

/-- **Single-set regularity criterion** (`\label{prop:highly}`, top `Finpartition` form): for
nonempty `S : Finset V`, `G[S]` is regular if and only if `⊤ : Finpartition S` (`{S}`) is
equitable for `G`. -/
theorem isRegularOfDegree_induce_iff_isEquitableFamily_top {S : Finset V} (hS : S.Nonempty) :
    (∃ d : ℕ, (G.induce (S : Set V)).IsRegularOfDegree d) ↔
      IsEquitableFamily G (Subtype.val : ↥(⊤ : Finpartition S).parts → Finset V) := by
  have htop : (⊤ : Finpartition S).parts = {S} := parts_top_eq_singleton hS
  have hmemS : S ∈ (⊤ : Finpartition S).parts := by rw [htop]; exact Finset.mem_singleton_self S
  have hsub : Subsingleton ↥(⊤ : Finpartition S).parts := by
    refine ⟨fun A B ↦ Subtype.ext ?_⟩
    have hA : A.1 = S := Finset.mem_singleton.mp (htop ▸ A.2)
    have hB : B.1 = S := Finset.mem_singleton.mp (htop ▸ B.2)
    exact hA.trans hB.symm
  rw [isEquitableFamily_iff_isRegularOfDegree_and_neighbor_card_eq G]
  refine ⟨fun hreg ↦ ⟨fun B ↦ ?_,
    fun A B hAB ↦ absurd (Subsingleton.elim A B) hAB,
    fun A B hAB ↦ absurd (Subsingleton.elim A B) hAB⟩,
    fun ⟨hreg, _, _⟩ ↦ ?_⟩
  · have hBS : B.1 = S := Finset.mem_singleton.mp (htop ▸ B.2)
    rw [hBS]
    exact ⟨hS, hreg⟩
  · exact (hreg ⟨S, hmemS⟩).2

/-- **Clique characterization via equitable partitions**: if `S : Finset V`
is not an independent set in `G`, then `S` is a clique if and only if every `Finpartition S` is
equitable for `G`. -/
theorem isClique_iff_forall_finpartition_isEquitableFamily {S : Finset V}
    (hnind : ¬ G.IsIndepSet (S : Set V)) :
    G.IsClique (S : Set V) ↔
      ∀ P : Finpartition S, IsEquitableFamily G (Subtype.val : ↥P.parts → Finset V) := by
  refine ⟨fun hcliq P ↦ IsClique.isEquitableFamily_finpartition hcliq P, fun hP ↦ ?_⟩
  have hex_edge : ∃ i₁ ∈ S, ∃ i₂ ∈ S, G.Adj i₁ i₂ := by
    by_contra! hall
    exact hnind fun a ha b hb _ ↦ hall a ha b hb
  obtain ⟨i₁, hi₁S, i₂, hi₂S, hadj₁₂⟩ := hex_edge
  have hS : S.Nonempty := ⟨i₁, hi₁S⟩
  have hi₂_ne_i₁ : i₂ ≠ i₁ := (G.ne_of_adj hadj₁₂).symm
  have hi₂_sdiff : i₂ ∈ S \ {i₁} :=
    Finset.mem_sdiff.mpr ⟨hi₂S, Finset.notMem_singleton.mpr hi₂_ne_i₁⟩
  let P₁ : Finpartition S :=
    Finpartition.splitPartition S {i₁} (Finset.singleton_nonempty i₁)
      (Finset.singleton_subset_iff.mpr hi₁S)
  have hparts₁ : P₁.parts = {{i₁}, S \ {i₁}} := Finpartition.parts_splitPartition ⟨i₂, hi₂_sdiff⟩
  have hmem_sing : ({i₁} : Finset V) ∈ P₁.parts := by simp [hparts₁]
  have hmem_sdiff : S \ {i₁} ∈ P₁.parts := by simp [hparts₁]
  obtain ⟨d₁, hd₁⟩ := (hP P₁).exists_card_inter_neighborFinset_eq
    ⟨S \ {i₁}, hmem_sdiff⟩ ⟨{i₁}, hmem_sing⟩
  have hd₁_eq : d₁ = 1 := by
    have hi₂_inter : ({i₁} : Finset V) ∩ G.neighborFinset i₂ = {i₁} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_singleton, G.mem_neighborFinset,
        and_iff_left_iff_imp]
      rintro rfl
      exact hadj₁₂.symm
    simpa [hi₂_inter] using (hd₁ i₂ hi₂_sdiff).symm
  have hadj_i₁ : ∀ j ∈ S, j ≠ i₁ → G.Adj i₁ j := by
    intro j hjS hjne
    have hcard : (({i₁} : Finset V) ∩ G.neighborFinset j).card = 1 :=
      (hd₁ j (Finset.mem_sdiff.mpr ⟨hjS, Finset.notMem_singleton.mpr hjne⟩)).trans hd₁_eq
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hi₁_mem : i₁ ∈ ({i₁} : Finset V) ∩ G.neighborFinset j := by
      have hz_mem : z ∈ ({i₁} : Finset V) ∩ G.neighborFinset j :=
        hz ▸ Finset.mem_singleton_self z
      rwa [Finset.mem_singleton.mp (Finset.mem_inter.mp hz_mem).1] at hz_mem
    exact ((G.mem_neighborFinset j i₁).mp (Finset.mem_inter.mp hi₁_mem).2).symm
  have hdeg_i₁ : (G.induce (S : Set V)).degree ⟨i₁, hi₁S⟩ = (S.erase i₁).card := by
    rw [degree_induce_eq_card_filter_adj G]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hjS, h⟩ ↦ ⟨(G.ne_of_adj h).symm, hjS⟩,
      fun ⟨hjne, hjS⟩ ↦ ⟨hjS, hadj_i₁ j hjS hjne⟩⟩
  obtain ⟨d, hd⟩ := (isRegularOfDegree_induce_iff_isEquitableFamily_top G hS).mpr (hP ⊤)
  have hd_val : d = S.card - 1 := by
    rw [← hd ⟨i₁, hi₁S⟩, hdeg_i₁, Finset.card_erase_of_mem hi₁S]
  intro u huS v hvS huv
  have hsub_erase : S.filter (G.Adj u) ⊆ S.erase u := by
    intro w hw
    obtain ⟨hwS, huw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj huw).symm, hwS⟩
  have hcard_u : (S.filter (G.Adj u)).card = (S.erase u).card := by
    rw [← degree_induce_eq_card_filter_adj G ⟨u, huS⟩, hd ⟨u, huS⟩, hd_val,
      Finset.card_erase_of_mem huS]
  have hEq_erase : S.filter (G.Adj u) = S.erase u :=
    Finset.eq_of_subset_of_card_le hsub_erase hcard_u.ge
  have hv_mem : v ∈ S.filter (G.Adj u) := by
    rw [hEq_erase]
    exact Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
  exact (Finset.mem_filter.mp hv_mem).2

end EquitableConstructions

section OrbitFinpartition

/-- The equivalence relation on `V` identifying elements of `S` in the same `ℋ`-orbit and
leaving vertices outside `S` singleton-equivalent. -/
def orbitSetoid {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) : Setoid V where
  r i j :=
    (∃ (hi : i ∈ S) (hj : j ∈ S) (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)),
      σ ∈ ℋ ∧ (σ ⟨i, hi⟩ : V) = j) ∨ i = j
  iseqv := by
    refine ⟨fun _ ↦ Or.inr rfl, ?_, ?_⟩
    · rintro i j (⟨hi, hj, σ, hσ, hσeq⟩ | rfl)
      · refine Or.inl ⟨hj, hi, σ⁻¹, ℋ.inv_mem hσ, ?_⟩
        have hsub : σ ⟨i, hi⟩ = ⟨j, hj⟩ := Subtype.ext hσeq
        have hinv : σ⁻¹ ⟨j, hj⟩ = ⟨i, hi⟩ := by
          simpa using (congrArg (⇑σ⁻¹) hsub).symm
        exact congrArg Subtype.val hinv
      · exact Or.inr rfl
    · rintro i j k (⟨hi, hj, σ, hσ, hσeq⟩ | rfl) hjk
      · rcases hjk with ⟨hj', hk, τ, hτ, hτeq⟩ | rfl
        · refine Or.inl ⟨hi, hk, τ * σ, ℋ.mul_mem hτ hσ, ?_⟩
          have hsub : σ ⟨i, hi⟩ = ⟨j, hj'⟩ := Subtype.ext hσeq
          simpa [RelIso.mul_apply, hsub] using hτeq
        · exact Or.inl ⟨hi, hj, σ, hσ, hσeq⟩
      · exact hjk

/-- The partition of `S : Finset V` into orbits under a subgroup `ℋ` of automorphisms of
`G.induce (S : Set V)`. -/
@[expose] noncomputable def orbitFinpartition {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) : Finpartition S :=
  have := Classical.decRel (orbitSetoid G S ℋ).r
  Finpartition.ofSetSetoid (orbitSetoid G S ℋ) S

theorem orbitFinpartition_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    orbitFinpartition G S ℋ =
      @Finpartition.ofSetSetoid V _ (orbitSetoid G S ℋ) S (Classical.decRel _) := rfl

/-- Membership in the `orbitFinpartition G S ℋ` class of `i`. -/
@[simp, grind =]
theorem mem_part_orbitFinpartition_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V}
    {ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))} {i j : V} :
    j ∈ (orbitFinpartition G S ℋ).part i ↔
      ∃ (hi : i ∈ S) (_hj : j ∈ S) (σ : G.induce (S : Set V) ≃g G.induce (S : Set V)),
        σ ∈ ℋ ∧ (σ ⟨i, hi⟩ : V) = j := by
  rw [orbitFinpartition_def,
    @Finpartition.mem_part_ofSetSetoid_iff_rel V _ i (orbitSetoid G S ℋ) S (Classical.decRel _) j]
  constructor
  · rintro ⟨_, _, hrel | rfl⟩
    · exact hrel
    · exact ⟨‹_›, ‹_›, 1, ℋ.one_mem, rfl⟩
  · rintro ⟨hi, hj, σ, hσ, hσeq⟩
    exact ⟨hi, hj, Or.inl ⟨hi, hj, σ, hσ, hσeq⟩⟩

/-- **Automorphism-orbit equitable partition**:
the orbits of any subgroup `ℋ` of automorphisms of `G[S]` form an equitable partition for `G`
(and hence for `G[S]`). -/
theorem isEquitableFamily_orbitFinpartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    IsEquitableFamily G (Subtype.val : ↥(orbitFinpartition G S ℋ).parts → Finset V) := by
  classical
  let P := orbitFinpartition G S ℋ
  refine ⟨fun B ↦ P.nonempty_of_mem_parts B.2,
    fun A B hAB ↦ P.disjoint A.2 B.2 (Subtype.coe_injective.ne hAB), fun B C ↦ ?_⟩
  obtain ⟨i₀, hi₀B⟩ := P.nonempty_of_mem_parts B.2
  refine ⟨(C.1 ∩ G.neighborFinset i₀).card, fun i hiB ↦ ?_⟩
  have hpartB : P.part i₀ = B.1 := P.part_eq_of_mem B.2 hi₀B
  have hi_part : i ∈ P.part i₀ := hpartB.symm ▸ hiB
  obtain ⟨hi₀S, hiS, σ, hσ, hσi⟩ := mem_part_orbitFinpartition_iff.mp hi_part
  have hσ_sub : σ ⟨i₀, hi₀S⟩ = ⟨i, hiS⟩ := Subtype.ext hσi
  have hσ_inv_sub : σ⁻¹ ⟨i, hiS⟩ = ⟨i₀, hi₀S⟩ := by
    simpa using (congrArg (⇑σ⁻¹) hσ_sub).symm
  refine (Finset.card_bij (fun j hj ↦ (σ ⟨j, P.le C.2 (Finset.mem_inter.mp hj).1⟩ : V))
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_)).symm
  · obtain ⟨hjC, hjnb⟩ := Finset.mem_inter.mp hj
    have hjS : j ∈ S := P.le C.2 hjC
    have hpartC : P.part j = C.1 := P.part_eq_of_mem C.2 hjC
    have hmemC : (σ ⟨j, hjS⟩ : V) ∈ C.1 := by
      rw [← hpartC, mem_part_orbitFinpartition_iff]
      exact ⟨hjS, (σ ⟨j, hjS⟩).2, σ, hσ, rfl⟩
    have hadj0 : (G.induce (S : Set V)).Adj ⟨i₀, hi₀S⟩ ⟨j, hjS⟩ :=
      (G.mem_neighborFinset i₀ j).mp hjnb
    have hadj1 : (G.induce (S : Set V)).Adj ⟨i, hiS⟩ (σ ⟨j, hjS⟩) := by
      simpa [hσ_sub] using (σ.map_rel_iff).mpr hadj0
    exact Finset.mem_inter.mpr ⟨hmemC, (G.mem_neighborFinset i (σ ⟨j, hjS⟩ : V)).mpr hadj1⟩
  · have hsub : σ ⟨j₁, P.le C.2 (Finset.mem_inter.mp hj₁).1⟩ =
        σ ⟨j₂, P.le C.2 (Finset.mem_inter.mp hj₂).1⟩ := Subtype.ext h
    exact congrArg Subtype.val (σ.injective hsub)
  · obtain ⟨hkC, hknb⟩ := Finset.mem_inter.mp hk
    have hkS : k ∈ S := P.le C.2 hkC
    have hpartC : P.part k = C.1 := P.part_eq_of_mem C.2 hkC
    let j : V := (σ⁻¹ ⟨k, hkS⟩ : V)
    have hjS : j ∈ S := (σ⁻¹ ⟨k, hkS⟩).2
    have hjC : j ∈ C.1 := by
      rw [← hpartC, mem_part_orbitFinpartition_iff]
      exact ⟨hkS, hjS, σ⁻¹, ℋ.inv_mem hσ, rfl⟩
    have hadj1 : (G.induce (S : Set V)).Adj ⟨i, hiS⟩ ⟨k, hkS⟩ :=
      (G.mem_neighborFinset i k).mp hknb
    have hadj0 : (G.induce (S : Set V)).Adj ⟨i₀, hi₀S⟩ ⟨j, hjS⟩ := by
      have hj_eq : (⟨j, hjS⟩ : ↥(S : Set V)) = σ⁻¹ ⟨k, hkS⟩ := Subtype.eta _ _
      rw [hj_eq, ← hσ_inv_sub]
      exact ((σ⁻¹ : G.induce (S : Set V) ≃g G.induce (S : Set V)).map_rel_iff).mpr hadj1
    refine ⟨j, Finset.mem_inter.mpr ⟨hjC, (G.mem_neighborFinset i₀ j).mpr hadj0⟩, ?_⟩
    have hj_eq : (⟨j, P.le C.2 hjC⟩ : ↥(S : Set V)) = σ⁻¹ ⟨k, hkS⟩ := Subtype.eta _ _
    simp [hj_eq]

/-- **Orbit partition separation for symmetrized points** (`0_main.tex:633`): for
`x ∈ simplexRelInt S`, the orbit partition of `S` under `ℋ` separates distinct values of
`symmetrizeGKKT ℋ x`. -/
theorem separatesValues_orbitFinpartition_symmetrizeGKKT_of_mem_simplexRelInt
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x : V → ℝ}
    (hx : x ∈ simplexRelInt S)
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    SeparatesValues (symmetrizeGKKT ℋ x)
      ((orbitFinpartition G S ℋ).copy (suppFinset_symmetrizeGKKT ℋ hx).symm) := by
  rw [separatesValues_iff_forall_mem_parts_eq]
  intro B hB i hi j hj
  have hB' : B ∈ (orbitFinpartition G S ℋ).parts := hB
  have hpart : (orbitFinpartition G S ℋ).part i = B :=
    (orbitFinpartition G S ℋ).part_eq_of_mem hB' hi
  obtain ⟨hiS, _, σ, hσ, hσeq⟩ := mem_part_orbitFinpartition_iff.mp (hpart.symm ▸ hj)
  rw [← hσeq, symmetrizeGKKT_aut_invariant ℋ x ⟨i, hiS⟩ hσ]

/-- **Orbit partition separation for symmetrized generalized KKT points** (`0_main.tex:633`):
for `x ∈ gkktSet G c` with `suppFinset x = S`, the orbit partition of `S` under `ℋ` separates
distinct values of `symmetrizeGKKT ℋ x`. -/
theorem separatesValues_orbitFinpartition_symmetrizeGKKT
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} {S : Finset V} {x : V → ℝ} (hx : x ∈ gkktSet G c) (hS : suppFinset x = S)
    (ℋ : Subgroup (G.induce (S : Set V) ≃g G.induce (S : Set V))) :
    SeparatesValues (symmetrizeGKKT ℋ x)
      ((orbitFinpartition G S ℋ).copy
        (suppFinset_symmetrizeGKKT ℋ ⟨mem_stdSimplexVec_of_mem_gkktSet G hx, hS⟩).symm) :=
  separatesValues_orbitFinpartition_symmetrizeGKKT_of_mem_simplexRelInt
    ⟨mem_stdSimplexVec_of_mem_gkktSet G hx, hS⟩ ℋ

end OrbitFinpartition

/-! ### 5. Two-Way Reduced KKT Equivalence for Equitable Partitions -/

section EquitableConverse

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Two-way reduced KKT characterization for equitable partitions**: if `x ∈ stdSimplexVec V`
and `F` is an equitable support partition separating distinct values of `x`, then `x ∈ gkktSet G c`
holds if and only if `baryCoords F x` is an open-simplex KKT point of
`densityMatrix G F + c • (partCardDiag F)⁻¹`. -/
theorem mem_gkktSet_iff_baryCoords_mem_relIntKKTSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) {F : ι → Finset V}
    (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F)
    (hhr : IsEquitableFamily G F) :
    x ∈ gkktSet G c ↔
      baryCoords F x ∈
        relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) (Finset.univ : Finset ι) := by
  refine ⟨fun hgkkt ↦ baryCoords_mem_relIntKKTSet_of_mem_gkktSet G hgkkt hpart hsep, fun hy ↦ ?_⟩
  obtain ⟨_, lam, hlam⟩ :=
    (mem_relIntKKTSet_univ_iff (isSymm_densityMatrix_add_smul_inv_partCardDiag G F c)).mp hy
  have hconv : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) :=
    mem_convexHull_charVec_of_separatesDistinctValues hx hpart hsep
  refine (mem_gkktSet_iff_exists_const G).mpr ⟨hx, lam, fun i hi ↦ ?_⟩
  obtain ⟨ℓ, hiℓ⟩ := hpart.exists_mem hi
  have hxi : x i = baryCoords F x ℓ / ((F ℓ).card : ℝ) :=
    apply_eq_baryCoords_div_card hpart.pairwise_disjoint hconv hiℓ
  calc
    (msMatrix G c *ᵥ x) i
        = (G.adjMatrix ℝ *ᵥ x) i + c * x i := by
          simp [msMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
    _ = (∑ m : ι, (G.edgeDensity {i} (F m) : ℝ) * baryCoords F x m) +
          c * (((F ℓ).card : ℝ))⁻¹ * baryCoords F x ℓ := by
          rw [adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords G hx hpart hsep i, hxi,
            div_eq_mul_inv]
          ring
    _ = (∑ m : ι, (G.edgeDensity (F ℓ) (F m) : ℝ) * baryCoords F x m) +
          c * (((F ℓ).card : ℝ))⁻¹ * baryCoords F x ℓ := by
          congr 1
          exact Finset.sum_congr rfl fun m _ ↦ by rw [← hhr.edgeDensity_eq ℓ m hiℓ]
    _ = ((densityMatrix G F + c • (partCardDiag F)⁻¹) *ᵥ baryCoords F x) ℓ :=
          (densityMatrix_add_smul_inv_partCardDiag_mulVec_apply G hpart.nonempty c
            (baryCoords F x) ℓ).symm
    _ = lam := hlam ℓ

/-- `Finpartition` specialization of `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet`. -/
theorem mem_gkktSet_iff_baryCoords_mem_relIntKKTSet_finpartition {c : ℝ} {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V) {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P)
    (hhr : IsEquitableFamily G (Subtype.val : ↥P.parts → Finset V)) :
    x ∈ gkktSet G c ↔
      baryCoords (Subtype.val : ↥P.parts → Finset V) x ∈
        relIntKKTSet
          (densityMatrix G (Subtype.val : ↥P.parts → Finset V) +
            c • (partCardDiag (Subtype.val : ↥P.parts → Finset V))⁻¹)
          (Finset.univ : Finset ↥P.parts) :=
  mem_gkktSet_iff_baryCoords_mem_relIntKKTSet G hx (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep) hhr

/-- Enumeration form of `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet`. -/
theorem mem_gkktSet_iff_baryCoords_mem_relIntKKTSet_of_isEnumeration {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P) {F : ι → Finset V}
    (henum : IsEnumeration P.parts F)
    (hhr : IsEquitableFamily G (Subtype.val : ↥P.parts → Finset V)) :
    x ∈ gkktSet G c ↔
      baryCoords F x ∈
        relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) (Finset.univ : Finset ι) :=
  mem_gkktSet_iff_baryCoords_mem_relIntKKTSet G hx henum.isSupportPartition
    (henum.separatesDistinctValues_iff.mpr hsep) (hhr.of_isEnumeration henum)

/-- **Direct convex-combination reduced KKT equivalence**: for an equitable family `F` and strictly
positive simplex weights `y ∈ simplexRelInt Finset.univ`, `∑ ℓ, y ℓ • charVec (F ℓ)` belongs to
`gkktSet G c` if and only if `y` belongs to
`relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) Finset.univ`. -/
theorem sum_smul_charVec_mem_gkktSet_iff_mem_relIntKKTSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} {F : ι → Finset V} (hhr : IsEquitableFamily G F) {y : ι → ℝ}
    (hy : y ∈ simplexRelInt (Finset.univ : Finset ι)) :
    (∑ ℓ : ι, y ℓ • charVec (F ℓ)) ∈ gkktSet G c ↔
      y ∈ relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) (Finset.univ : Finset ι) := by
  set x : V → ℝ := ∑ ℓ : ι, y ℓ • charVec (F ℓ)
  have hconv : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) := by
    obtain ⟨hnn, hsum⟩ := mem_stdSimplexVec_iff.mp hy.1
    exact (convex_convexHull ℝ _).sum_mem (fun ℓ _ ↦ hnn ℓ) hsum
      fun ℓ _ ↦ subset_convexHull ℝ _ ⟨ℓ, rfl⟩
  have hxs : x ∈ stdSimplexVec V :=
    (convexHull_range_charVec_eq_stdSimplexVec_inter_span hhr.nonempty hhr.pairwise_disjoint ▸
      hconv).1
  have hbary : baryCoords F x = y :=
    baryCoords_sum_smul_charVec hhr.nonempty hhr.pairwise_disjoint y
  have hpart : IsSupportPartition x F :=
    isSupportPartition_of_baryCoords_mem_simplexRelInt_univ hhr.nonempty hhr.pairwise_disjoint
      hconv (hbary.symm ▸ hy)
  have hsep : SeparatesDistinctValues x F :=
    separatesDistinctValues_of_mem_span_charVec hhr.pairwise_disjoint
      (convexHull_min Submodule.subset_span (Submodule.convex _) hconv)
  rw [mem_gkktSet_iff_baryCoords_mem_relIntKKTSet G hxs hpart hsep hhr, hbary]

/-- Joint non-vacuity witness for `mem_gkktSet_iff_baryCoords_mem_relIntKKTSet` on `⊤` at
`c = 1`. -/
theorem baryCoords_mem_gkktSet_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    let F : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let x : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then 1 / 6 else 1 / 3
    x ∈ stdSimplexVec (Fin 4) ∧
      ¬ IsCharVec x ∧
      IsSupportPartition x F ∧
      SeparatesDistinctValues x F ∧
      IsEquitableFamily G F ∧
      (x ∈ gkktSet G 1 ↔
        baryCoords F x ∈
          relIntKKTSet (densityMatrix G F + (1 : ℝ) • (partCardDiag F)⁻¹) Finset.univ) ∧
      x ∈ gkktSet G 1 := by
  intro G F x
  have hx : x ∈ stdSimplexVec (Fin 4) := mem_stdSimplexVec_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x, Fin.sum_univ_four]; norm_num⟩
  have hnchar : ¬ IsCharVec x := fun h ↦ absurd ((isCharVec_iff_const_on_suppFinset hx).mp h)
    fun ⟨a, ha⟩ ↦ absurd ((ha 0 <| by simp [x]).trans (ha 2 <| by simp [x]).symm) (by norm_num [x])
  have hpart : IsSupportPartition x F := isSupportPartition_iff.mpr ⟨by decide, fun ℓ m h ↦ by
    fin_cases ℓ <;> fin_cases m <;> first | exact absurd rfl h | decide,
    by ext i; fin_cases i <;> simp [F, x]⟩
  have hsep : SeparatesDistinctValues x F := hpart.separatesDistinctValues_iff.mpr
    fun ℓ i hi j hj ↦ by fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> simp_all [F, x]
  have hgkkt : x ∈ gkktSet G 1 := (mem_gkktSet_iff_exists_const G).mpr ⟨hx, 1, fun i _ ↦ by
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, G, x, Fin.sum_univ_four] <;> norm_num⟩
  have hhr : IsEquitableFamily G F := IsClique.isEquitableFamily (fun _ _ _ _ h ↦ h)
    hpart.nonempty hpart.pairwise_disjoint fun _ ↦ Finset.subset_univ _
  exact ⟨hx, hnchar, hpart, hsep, hhr,
    mem_gkktSet_iff_baryCoords_mem_relIntKKTSet G hx hpart hsep hhr, hgkkt⟩

/-- Joint non-vacuity witness for `orbitFinpartition`, `isEquitableFamily_orbitFinpartition`, and
`separatesValues_orbitFinpartition_symmetrizeGKKT` on `starGraph (2 : Fin 3)` using
`cherryKKTPoint` and `cherrySwapAut`. -/
theorem orbitFinpartition_cherry_witness :
    let G : SimpleGraph (Fin 3) := starGraph (2 : Fin 3)
    let S : Finset (Fin 3) := Finset.univ
    ∃ ℋ : Subgroup (G.induce (S : Set (Fin 3)) ≃g G.induce (S : Set (Fin 3))),
      ℋ ≠ ⊥ ∧
      IsEquitableFamily G (Subtype.val : ↥(orbitFinpartition G S ℋ).parts → Finset (Fin 3)) ∧
      SeparatesValues (symmetrizeGKKT ℋ cherryKKTPoint)
        ((orbitFinpartition G S ℋ).copy
          (suppFinset_symmetrizeGKKT ℋ
            ⟨mem_stdSimplexVec_of_mem_gkktSet G
              (kktSet_subset_gkktSet G 0 cherryKKTPoint_mem_kktSet_zero),
              suppFinset_cherryKKTPoint⟩).symm) := by
  intro G S
  have hbij : Set.BijOn (SimpleGraph.Iso.refl : G ≃g G) (S : Set (Fin 3)) Set.univ := by
    rw [Finset.coe_univ]
    exact Set.bijOn_id _
  let e : G.induce (S : Set (Fin 3)) ≃g G :=
    ((SimpleGraph.Iso.refl : G ≃g G).induce hbij).trans (SimpleGraph.induceUnivIso G)
  let σ : G.induce (S : Set (Fin 3)) ≃g G.induce (S : Set (Fin 3)) :=
    (e.trans cherrySwapAut).trans e.symm
  let ℋ : Subgroup (G.induce (S : Set (Fin 3)) ≃g G.induce (S : Set (Fin 3))) :=
    Subgroup.zpowers σ
  have hne : σ ≠ 1 := by
    intro h1
    apply cherrySwapAut_ne_one
    refine RelIso.ext fun i ↦ ?_
    simpa only [σ, RelIso.trans_apply, RelIso.apply_symm_apply, RelIso.one_apply] using
      congrArg (fun ρ ↦ e (ρ (e.symm i))) h1
  refine ⟨ℋ, fun hbot ↦ hne ?_, isEquitableFamily_orbitFinpartition G S ℋ,
    separatesValues_orbitFinpartition_symmetrizeGKKT
      (kktSet_subset_gkktSet G 0 cherryKKTPoint_mem_kktSet_zero) suppFinset_cherryKKTPoint ℋ⟩
  have hmem : σ ∈ (⊥ : Subgroup _) := hbot ▸ Subgroup.mem_zpowers σ
  exact Subgroup.mem_bot.mp hmem

end EquitableConverse

end Papers.arxiv_2305_08519
