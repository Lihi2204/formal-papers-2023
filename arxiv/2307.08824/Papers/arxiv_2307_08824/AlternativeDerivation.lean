module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naivedya Amarnani, Amaury De Burgos, Wayne
   Broughton, "Packing and Covering Triangles in Bilaterally-Complete Tripartite Graphs",
   arXiv:2307.08824, https://arxiv.org/abs/2307.08824, DOI:
   https://doi.org/10.1007/s00373-024-02845-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08824.EdgeCoverPenalty
public import Papers.arxiv_2307_08824.FigureOneExample
public import Papers.arxiv_2307_08824.MainTheorem

/-!
# Alternative Derivation via Cai Mao Cheng's Matching Theorem

This module formalizes Section 5 ("Alternative Derivation") of Naivedya Amarnani, Amaury De
Burgos, and Wayne Broughton, *"Packing and Covering Triangles in Bilaterally-Complete Tripartite
Graphs"* (`arXiv:2307.08824`), anchored to `main.tex`, building on
`incidentEdges`, `bcEdgeCoverPenalty`, and the penalty minimization identity in
`Papers.arxiv_2307_08824.EdgeCoverPenalty`, `figureOneGraph` in `FigureOneExample`, and
`networkPathSubgraph` and `exists_isEdgeDisjointTriangleFamily_of_matchingPartition` in
`MainTheorem`:

1. **Matching-to-packing lift in $G[B \cup C]$**
   (`exists_isEdgeDisjointTriangleFamily_of_bc_matchings`): lifts `#A` pairwise edge-disjoint
   matchings in `bcResidualGraph G B C ∅` of total size `t` to an edge-disjoint triangle family in
   `G` of cardinality `t`.
2. **Cai Mao Cheng's theorem** (`\label{CMT}`, `caiMaoChengLiftGraph`,
   `caiMaoCheng_exists_matchings_iff`): proved under standard Lean axioms (generalized from
   $p, t \in \mathbb{N}^+$ to all $p, t \in \mathbb{N}$) by lifting a bipartite graph `H` on
   `(B, C)` to an apex-bilaterally-complete tripartite graph on `Fin p ⊕ (↥B ⊕ ↥C)` and combining
   the penalty minimization identity from `EdgeCoverPenalty` with Menger's theorem and Kőnig's
   line colouring theorem on `networkGraph` (without invoking Theorem 1).
3. **Alternative derivation of Theorem 1**
   (`exists_matchings_sum_card_eq_minTriangleTransversal`,
   `minTriangleTransversal_eq_maxEdgeDisjointTriangles_via_matchings`): deduces
   $\tau_\triangle(G) = \nu_\triangle(G)$ directly from Cai Mao Cheng's theorem,
   the penalty minimization identity in `EdgeCoverPenalty`, the matching-to-packing lift, and weak
   duality.
4. **Non-vacuity and sharpness witnesses on `figureOneGraph`**: verifies the Cai Mao Cheng
   threshold on `figureOneGraph` (`p = 2, t = 5`) and exhibits
   `(B'', C'') = ({3, 4, 5}, {6, 7, 8})` as a sharp obstruction for `p = 2, t = 6` with penalty
   `5 < 6`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824` (`incidentEdges`,
`bcEdgeCoverPenalty`, and the penalty minimization identity live in `EdgeCoverPenalty`):

- `exists_isEdgeDisjointTriangleFamily_of_bc_matchings`
- `caiMaoChengLiftGraph`, `caiMaoChengLiftGraph_def`, `caiMaoChengLiftGraph_adj`,
  `instDecidableRelCaiMaoChengLiftGraphAdj`, `caiMaoChengLiftA`, `caiMaoChengLiftA_def`,
  `mem_caiMaoChengLiftA_iff`, `card_caiMaoChengLiftA`, `caiMaoChengLiftB`, `caiMaoChengLiftB_def`,
  `mem_caiMaoChengLiftB_iff`, `card_caiMaoChengLiftB`, `caiMaoChengLiftC`, `caiMaoChengLiftC_def`,
  `mem_caiMaoChengLiftC_iff`, `card_caiMaoChengLiftC`,
  `isApexBilaterallyCompleteTripartite_caiMaoChengLiftGraph`, `caiMaoChengLiftSubsetB`,
  `caiMaoChengLiftSubsetB_def`, `mem_caiMaoChengLiftSubsetB_iff`, `caiMaoChengLiftSubsetB_subset`,
  `card_caiMaoChengLiftSubsetB`, `exists_caiMaoChengLiftSubsetB_eq`, `caiMaoChengLiftSubsetC`,
  `caiMaoChengLiftSubsetC_def`, `mem_caiMaoChengLiftSubsetC_iff`, `caiMaoChengLiftSubsetC_subset`,
  `card_caiMaoChengLiftSubsetC`, `exists_caiMaoChengLiftSubsetC_eq`,
  `bcEdgeCoverPenalty_caiMaoChengLiftGraph`,
  `isLeast_bcEdgeCoverPenalty_minTriangleTransversal_caiMaoChengLiftGraph`,
  `caiMaoCheng_exists_matchings_iff`
- `exists_matchings_sum_card_eq_minTriangleTransversal`,
  `minTriangleTransversal_eq_maxEdgeDisjointTriangles_via_matchings`
- Witnesses: `figureOne_bcResidualGraph_penalty_ge_five`,
  `figureOne_bcResidualGraph_exists_two_matchings_five`,
  `figureOne_bcResidualGraph_penalty_witness_five`,
  `figureOne_bcResidualGraph_not_exists_two_matchings_six`

## Source correspondence

Anchored to `main.tex` (with `incidentEdges`, `bcEdgeCoverPenalty`,
and the penalty minimization identity in `EdgeCoverPenalty`):

- Section 5 (`\label{CMT}`, Cai Mao Cheng's Theorem 6):
  `caiMaoChengLiftGraph`, `caiMaoCheng_exists_matchings_iff` (using `incidentEdges` and
  `bcEdgeCoverPenalty` from `EdgeCoverPenalty`).
- Section 5 (lines 507–517, alternative proof of `\label{thm:1}`):
  `exists_isEdgeDisjointTriangleFamily_of_bc_matchings`,
  `exists_matchings_sum_card_eq_minTriangleTransversal`,
  `minTriangleTransversal_eq_maxEdgeDisjointTriangles_via_matchings` (using
  `isLeast_bcEdgeCoverPenalty_minTriangleTransversal` from `EdgeCoverPenalty`).
- `\label{fig:1}` and `\label{fig:2}` (Figure 1/2 sharpness witness):
  `figureOne_bcResidualGraph_penalty_ge_five`,
  `figureOne_bcResidualGraph_exists_two_matchings_five`,
  `figureOne_bcResidualGraph_penalty_witness_five`,
  `figureOne_bcResidualGraph_not_exists_two_matchings_six`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph
open scoped Papers.arxiv_2307_08824

/-! ### Part 1: Lifting Edge-Disjoint Matchings in $G[B \cup C]$ to Triangle Packings -/

section MatchingsToPacking

/-- Given `#A` pairwise edge-disjoint matchings `M` in `bcResidualGraph G B C ∅` whose edge
cardinalities sum to `t`, constructs an edge-disjoint triangle family `𝒯` in `G` with `#𝒯 = t`. -/
theorem exists_isEdgeDisjointTriangleFamily_of_bc_matchings {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C)
    {M : Fin (#A) → (bcResidualGraph G B C ∅).Subgraph}
    (hM_match : ∀ i, (M i).IsMatching)
    (hM_disj : Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet))
    {t : ℕ} (hM_sum : ∑ i : Fin (#A), #((M i).edgeSet.toFinite.toFinset) = t) :
    ∃ 𝒯 : Finset (Finset V), G.IsEdgeDisjointTriangleFamily 𝒯 ∧ #𝒯 = t := by
  classical
  let E : Finset (Sym2 V) :=
    Finset.univ.biUnion (fun i : Fin (#A) ↦ (M i).edgeSet.toFinite.toFinset)
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ s(u, v) ∈ E
      symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩
      loopless := ⟨fun u h ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
        have he := (M i).edgeSet_subset ((Set.Finite.mem_toFinset _).mp hi)
        exact (bcResidualGraph G B C ∅).loopless.irrefl u
          ((bcResidualGraph G B C ∅).mem_edgeSet.mp he)⟩ }
  have hM_sub : ∀ (i : Fin (#A)) {u v : V}, (M i).Adj u v → F.Adj u v := fun i u v huv ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      (Set.Finite.mem_toFinset _).mpr (Subgraph.mem_edgeSet.mpr huv)⟩
  let M' : Fin (#A) → F.Subgraph := fun i ↦
    { verts := (M i).verts
      Adj := (M i).Adj
      adj_sub := fun hadj ↦ hM_sub i hadj
      edge_vert := fun hadj ↦ (M i).edge_vert hadj
      symm := (M i).symm }
  have hM'_edge : ∀ i : Fin (#A), (M' i).edgeSet = (M i).edgeSet := fun _ ↦ rfl
  have hM'_part : IsMatchingPartition F M' := by
    rw [isMatchingPartition_iff]
    refine ⟨hM_match, hM_disj, ?_⟩
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_iUnion, Subgraph.mem_edgeSet, F.mem_edgeSet]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr hi⟩
    · intro hE
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hE
      exact ⟨i, (Set.Finite.mem_toFinset _).mp hi⟩
  have hF_sub : F.edgeFinset ⊆ crossEdges G B C := by
    intro e he
    have heF : e ∈ F.edgeSet := mem_edgeFinset.mp he
    obtain ⟨i, hi⟩ := hM'_part.exists_mem_edgeSet heF
    have he_res : e ∈ (bcResidualGraph G B C ∅).edgeSet := (M i).edgeSet_subset hi
    induction e using Sym2.ind with | _ u v =>
    exact ((bcResidualGraph_adj G B C ∅ u v).mp
      ((bcResidualGraph G B C ∅).mem_edgeSet.mp he_res)).1
  obtain ⟨𝒯, h𝒯, h𝒯_card⟩ :=
    exists_isEdgeDisjointTriangleFamily_of_matchingPartition hApex hF_sub hM'_part
  have hF_card : #F.edgeFinset = t := by
    rw [← hM'_part.sum_card_edgeSet_eq]
    simpa only [hM'_edge] using hM_sum
  exact ⟨𝒯, h𝒯, h𝒯_card.trans hF_card⟩

end MatchingsToPacking

/-! ### Part 2: Cai Mao Cheng's Lift Graph and Matching Theorem -/

section CaiMaoCheng

/-- Auxiliary tripartite lift graph on `Fin p ⊕ (↥B ⊕ ↥C)` built from `p : ℕ`,
`H : SimpleGraph V`, and `B, C : Finset V`, joining every apex `i : Fin p` to all of `↥B ⊕ ↥C`
and inheriting edges of `H` between `↥B` and `↥C`. -/
def caiMaoChengLiftGraph {V : Type*} (p : ℕ) (H : SimpleGraph V) (B C : Finset V) :
    SimpleGraph (Fin p ⊕ (↥B ⊕ ↥C)) where
  Adj
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr (.inl b), .inr (.inr c) => H.Adj b.1 c.1
    | .inr (.inr c), .inr (.inl b) => H.Adj c.1 b.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;> simp_all [H.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | (b | c) <;> exact h⟩

/-- Definitional expansion of `caiMaoChengLiftGraph`. -/
theorem caiMaoChengLiftGraph_def {V : Type*} (p : ℕ) (H : SimpleGraph V) (B C : Finset V) :
    caiMaoChengLiftGraph p H B C =
      { Adj := fun u v ↦ match u, v with
          | .inl _, .inr _ => True
          | .inr _, .inl _ => True
          | .inr (.inl b), .inr (.inr c) => H.Adj b.1 c.1
          | .inr (.inr c), .inr (.inl b) => H.Adj c.1 b.1
          | _, _ => False
        symm := ⟨fun u v h ↦ by
          rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;> simp_all [H.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          rcases u with a | (b | c) <;> exact h⟩ } :=
  rfl

/-- Adjacency characterization for `caiMaoChengLiftGraph`. -/
@[simp, grind =]
theorem caiMaoChengLiftGraph_adj {V : Type*} (p : ℕ) (H : SimpleGraph V) (B C : Finset V)
    (u v : Fin p ⊕ (↥B ⊕ ↥C)) :
    (caiMaoChengLiftGraph p H B C).Adj u v ↔
      (∃ (i : Fin p) (x : ↥B ⊕ ↥C),
        (u = .inl i ∧ v = .inr x) ∨ (u = .inr x ∧ v = .inl i)) ∨
      (∃ (b : ↥B) (c : ↥C),
        ((u = .inr (.inl b) ∧ v = .inr (.inr c)) ∨
          (u = .inr (.inr c) ∧ v = .inr (.inl b))) ∧
        H.Adj b.1 c.1) := by
  rcases u with i | (b | c) <;> rcases v with j | (b' | c') <;>
    simp [caiMaoChengLiftGraph_def, H.adj_comm]

/-- Computable `DecidableRel` instance for `(caiMaoChengLiftGraph p H B C).Adj`. -/
scoped instance instDecidableRelCaiMaoChengLiftGraphAdj {V : Type*} (p : ℕ) (H : SimpleGraph V)
    (B C : Finset V) [DecidableRel H.Adj] :
    DecidableRel (caiMaoChengLiftGraph p H B C).Adj
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr (.inl b), .inr (.inr c) => inferInstanceAs (Decidable (H.Adj b.1 c.1))
  | .inr (.inr c), .inr (.inl b) => inferInstanceAs (Decidable (H.Adj c.1 b.1))
  | .inl _, .inl _ | .inr (.inl _), .inr (.inl _)
  | .inr (.inr _), .inr (.inr _) => isFalse id

/-- Apex vertex part `Fin p` inside `Fin p ⊕ (↥B ⊕ ↥C)`. -/
def caiMaoChengLiftA {V : Type*} (p : ℕ) (B C : Finset V) :
    Finset (Fin p ⊕ (↥B ⊕ ↥C)) :=
  (Finset.univ : Finset (Fin p)).map ⟨Sum.inl, Sum.inl_injective⟩

/-- Definitional expansion of `caiMaoChengLiftA`. -/
theorem caiMaoChengLiftA_def {V : Type*} (p : ℕ) (B C : Finset V) :
    caiMaoChengLiftA p B C = (Finset.univ : Finset (Fin p)).map ⟨Sum.inl, Sum.inl_injective⟩ :=
  rfl

/-- Membership characterization for `caiMaoChengLiftA`. -/
@[simp, grind =]
theorem mem_caiMaoChengLiftA_iff {V : Type*} (p : ℕ) (B C : Finset V)
    (x : Fin p ⊕ (↥B ⊕ ↥C)) :
    x ∈ caiMaoChengLiftA p B C ↔ ∃ i : Fin p, Sum.inl i = x := by
  simp [caiMaoChengLiftA_def]

/-- Cardinality of `caiMaoChengLiftA`: equals `p`. -/
theorem card_caiMaoChengLiftA {V : Type*} (p : ℕ) (B C : Finset V) :
    #(caiMaoChengLiftA p B C) = p := by
  rw [caiMaoChengLiftA_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Left bipartite vertex part `↥B` inside `Fin p ⊕ (↥B ⊕ ↥C)`. -/
def caiMaoChengLiftB {V : Type*} (p : ℕ) (B C : Finset V) :
    Finset (Fin p ⊕ (↥B ⊕ ↥C)) :=
  (Finset.univ : Finset ↥B).map ⟨fun b ↦ Sum.inr (Sum.inl b),
    Sum.inr_injective.comp Sum.inl_injective⟩

/-- Definitional expansion of `caiMaoChengLiftB`. -/
theorem caiMaoChengLiftB_def {V : Type*} (p : ℕ) (B C : Finset V) :
    caiMaoChengLiftB p B C =
      (Finset.univ : Finset ↥B).map ⟨fun b ↦ Sum.inr (Sum.inl b),
        Sum.inr_injective.comp Sum.inl_injective⟩ :=
  rfl

/-- Membership characterization for `caiMaoChengLiftB`. -/
@[simp, grind =]
theorem mem_caiMaoChengLiftB_iff {V : Type*} (p : ℕ) (B C : Finset V)
    (x : Fin p ⊕ (↥B ⊕ ↥C)) :
    x ∈ caiMaoChengLiftB p B C ↔ ∃ b : ↥B, Sum.inr (Sum.inl b) = x := by
  simp [caiMaoChengLiftB_def]

/-- Cardinality of `caiMaoChengLiftB`: equals `#B`. -/
theorem card_caiMaoChengLiftB {V : Type*} (p : ℕ) (B C : Finset V) :
    #(caiMaoChengLiftB p B C) = #B := by
  rw [caiMaoChengLiftB_def, Finset.card_map, Finset.card_univ, Fintype.card_coe]

/-- Right bipartite vertex part `↥C` inside `Fin p ⊕ (↥B ⊕ ↥C)`. -/
def caiMaoChengLiftC {V : Type*} (p : ℕ) (B C : Finset V) :
    Finset (Fin p ⊕ (↥B ⊕ ↥C)) :=
  (Finset.univ : Finset ↥C).map ⟨fun c ↦ Sum.inr (Sum.inr c),
    Sum.inr_injective.comp Sum.inr_injective⟩

/-- Definitional expansion of `caiMaoChengLiftC`. -/
theorem caiMaoChengLiftC_def {V : Type*} (p : ℕ) (B C : Finset V) :
    caiMaoChengLiftC p B C =
      (Finset.univ : Finset ↥C).map ⟨fun c ↦ Sum.inr (Sum.inr c),
        Sum.inr_injective.comp Sum.inr_injective⟩ :=
  rfl

/-- Membership characterization for `caiMaoChengLiftC`. -/
@[simp, grind =]
theorem mem_caiMaoChengLiftC_iff {V : Type*} (p : ℕ) (B C : Finset V)
    (x : Fin p ⊕ (↥B ⊕ ↥C)) :
    x ∈ caiMaoChengLiftC p B C ↔ ∃ c : ↥C, Sum.inr (Sum.inr c) = x := by
  simp [caiMaoChengLiftC_def]

/-- Cardinality of `caiMaoChengLiftC`: equals `#C`. -/
theorem card_caiMaoChengLiftC {V : Type*} (p : ℕ) (B C : Finset V) :
    #(caiMaoChengLiftC p B C) = #C := by
  rw [caiMaoChengLiftC_def, Finset.card_map, Finset.card_univ, Fintype.card_coe]

/-- `caiMaoChengLiftGraph` is apex-bilaterally-complete tripartite on
`(caiMaoChengLiftA p B C, caiMaoChengLiftB p B C, caiMaoChengLiftC p B C)`. -/
theorem isApexBilaterallyCompleteTripartite_caiMaoChengLiftGraph {V : Type*} [DecidableEq V]
    (p : ℕ) (H : SimpleGraph V) (B C : Finset V) :
    IsApexBilaterallyCompleteTripartite (caiMaoChengLiftGraph p H B C)
      (caiMaoChengLiftA p B C) (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) := by
  rw [isApexBilaterallyCompleteTripartite_iff, isTripartiteWith_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C x).mp hxA
    simp at hxB
  · rw [Finset.disjoint_left]
    intro x hxA hxC
    obtain ⟨i, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C x).mp hxA
    simp at hxC
  · rw [Finset.disjoint_left]
    intro x hxB hxC
    obtain ⟨b, rfl⟩ := (mem_caiMaoChengLiftB_iff p B C x).mp hxB
    simp at hxC
  · ext x
    rcases x with i | (b | c) <;> simp
  · intro u hu v hv
    obtain ⟨i, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C u).mp hu
    obtain ⟨j, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C v).mp hv
    simp
  · intro u hu v hv
    obtain ⟨b₁, rfl⟩ := (mem_caiMaoChengLiftB_iff p B C u).mp hu
    obtain ⟨b₂, rfl⟩ := (mem_caiMaoChengLiftB_iff p B C v).mp hv
    simp
  · intro u hu v hv
    obtain ⟨c₁, rfl⟩ := (mem_caiMaoChengLiftC_iff p B C u).mp hu
    obtain ⟨c₂, rfl⟩ := (mem_caiMaoChengLiftC_iff p B C v).mp hv
    simp
  · intro u hu v hv
    obtain ⟨i, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C u).mp (Finset.mem_coe.mp hu)
    obtain ⟨b, rfl⟩ := (mem_caiMaoChengLiftB_iff p B C v).mp (Finset.mem_coe.mp hv)
    simp
  · intro u hu v hv
    obtain ⟨i, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C u).mp (Finset.mem_coe.mp hu)
    obtain ⟨c, rfl⟩ := (mem_caiMaoChengLiftC_iff p B C v).mp (Finset.mem_coe.mp hv)
    simp

/-- Lift of a subset `B'' : Finset V` into `caiMaoChengLiftB p B C`. -/
def caiMaoChengLiftSubsetB {V : Type*} [DecidableEq V] (p : ℕ) (B C B'' : Finset V) :
    Finset (Fin p ⊕ (↥B ⊕ ↥C)) :=
  ((Finset.univ : Finset ↥B).filter (fun b ↦ b.1 ∈ B'')).map
    ⟨fun b ↦ Sum.inr (Sum.inl b), Sum.inr_injective.comp Sum.inl_injective⟩

/-- Definitional expansion of `caiMaoChengLiftSubsetB`. -/
theorem caiMaoChengLiftSubsetB_def {V : Type*} [DecidableEq V] (p : ℕ) (B C B'' : Finset V) :
    caiMaoChengLiftSubsetB p B C B'' =
      ((Finset.univ : Finset ↥B).filter (fun b ↦ b.1 ∈ B'')).map
        ⟨fun b ↦ Sum.inr (Sum.inl b), Sum.inr_injective.comp Sum.inl_injective⟩ :=
  rfl

/-- Membership characterization for `caiMaoChengLiftSubsetB`. -/
@[simp, grind =]
theorem mem_caiMaoChengLiftSubsetB_iff {V : Type*} [DecidableEq V] (p : ℕ) (B C B'' : Finset V)
    (x : Fin p ⊕ (↥B ⊕ ↥C)) :
    x ∈ caiMaoChengLiftSubsetB p B C B'' ↔
      ∃ b : ↥B, b.1 ∈ B'' ∧ Sum.inr (Sum.inl b) = x := by
  simp [caiMaoChengLiftSubsetB_def]

/-- `caiMaoChengLiftSubsetB p B C B''` is always a subset of `caiMaoChengLiftB p B C`. -/
theorem caiMaoChengLiftSubsetB_subset {V : Type*} [DecidableEq V] (p : ℕ) (B C B'' : Finset V) :
    caiMaoChengLiftSubsetB p B C B'' ⊆ caiMaoChengLiftB p B C := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := (mem_caiMaoChengLiftSubsetB_iff p B C B'' x).mp hx
  simp

/-- When `B'' ⊆ B`, `#(caiMaoChengLiftSubsetB p B C B'') = #B''`. -/
theorem card_caiMaoChengLiftSubsetB {V : Type*} [DecidableEq V] (p : ℕ) {B C B'' : Finset V}
    (hB : B'' ⊆ B) :
    #(caiMaoChengLiftSubsetB p B C B'') = #B'' := by
  rw [caiMaoChengLiftSubsetB_def, Finset.card_map]
  refine Finset.card_bij (fun b _ ↦ b.1) ?_ ?_ ?_
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · intro b₁ _ b₂ _ heq
    exact Subtype.ext heq
  · intro v hv
    exact ⟨⟨v, hB hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Every subset `BLift ⊆ caiMaoChengLiftB p B C` is `caiMaoChengLiftSubsetB p B C B''` for some
`B'' ⊆ B`. -/
theorem exists_caiMaoChengLiftSubsetB_eq {V : Type*} [DecidableEq V] {p : ℕ} {B C : Finset V}
    {BLift : Finset (Fin p ⊕ (↥B ⊕ ↥C))} (hBLift : BLift ⊆ caiMaoChengLiftB p B C) :
    ∃ B'' ⊆ B, BLift = caiMaoChengLiftSubsetB p B C B'' := by
  let B'' : Finset V := B.filter (fun v ↦ ∃ hv : v ∈ B, Sum.inr (Sum.inl ⟨v, hv⟩) ∈ BLift)
  refine ⟨B'', Finset.filter_subset _ _, ?_⟩
  ext x
  rw [mem_caiMaoChengLiftSubsetB_iff]
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := (mem_caiMaoChengLiftB_iff p B C x).mp (hBLift hx)
    subst hb
    exact ⟨b, Finset.mem_filter.mpr ⟨b.2, b.2, hx⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp hb
    exact hmem

/-- Lift of a subset `C'' : Finset V` into `caiMaoChengLiftC p B C`. -/
def caiMaoChengLiftSubsetC {V : Type*} [DecidableEq V] (p : ℕ) (B C C'' : Finset V) :
    Finset (Fin p ⊕ (↥B ⊕ ↥C)) :=
  ((Finset.univ : Finset ↥C).filter (fun c ↦ c.1 ∈ C'')).map
    ⟨fun c ↦ Sum.inr (Sum.inr c), Sum.inr_injective.comp Sum.inr_injective⟩

/-- Definitional expansion of `caiMaoChengLiftSubsetC`. -/
theorem caiMaoChengLiftSubsetC_def {V : Type*} [DecidableEq V] (p : ℕ) (B C C'' : Finset V) :
    caiMaoChengLiftSubsetC p B C C'' =
      ((Finset.univ : Finset ↥C).filter (fun c ↦ c.1 ∈ C'')).map
        ⟨fun c ↦ Sum.inr (Sum.inr c), Sum.inr_injective.comp Sum.inr_injective⟩ :=
  rfl

/-- Membership characterization for `caiMaoChengLiftSubsetC`. -/
@[simp, grind =]
theorem mem_caiMaoChengLiftSubsetC_iff {V : Type*} [DecidableEq V] (p : ℕ) (B C C'' : Finset V)
    (x : Fin p ⊕ (↥B ⊕ ↥C)) :
    x ∈ caiMaoChengLiftSubsetC p B C C'' ↔
      ∃ c : ↥C, c.1 ∈ C'' ∧ Sum.inr (Sum.inr c) = x := by
  simp [caiMaoChengLiftSubsetC_def]

/-- `caiMaoChengLiftSubsetC p B C C''` is always a subset of `caiMaoChengLiftC p B C`. -/
theorem caiMaoChengLiftSubsetC_subset {V : Type*} [DecidableEq V] (p : ℕ) (B C C'' : Finset V) :
    caiMaoChengLiftSubsetC p B C C'' ⊆ caiMaoChengLiftC p B C := by
  intro x hx
  obtain ⟨c, _, rfl⟩ := (mem_caiMaoChengLiftSubsetC_iff p B C C'' x).mp hx
  simp

/-- When `C'' ⊆ C`, `#(caiMaoChengLiftSubsetC p B C C'') = #C''`. -/
theorem card_caiMaoChengLiftSubsetC {V : Type*} [DecidableEq V] (p : ℕ) {B C C'' : Finset V}
    (hC : C'' ⊆ C) :
    #(caiMaoChengLiftSubsetC p B C C'') = #C'' := by
  rw [caiMaoChengLiftSubsetC_def, Finset.card_map]
  refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro c₁ _ c₂ _ heq
    exact Subtype.ext heq
  · intro v hv
    exact ⟨⟨v, hC hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Every subset `CLift ⊆ caiMaoChengLiftC p B C` is `caiMaoChengLiftSubsetC p B C C''` for some
`C'' ⊆ C`. -/
theorem exists_caiMaoChengLiftSubsetC_eq {V : Type*} [DecidableEq V] {p : ℕ} {B C : Finset V}
    {CLift : Finset (Fin p ⊕ (↥B ⊕ ↥C))} (hCLift : CLift ⊆ caiMaoChengLiftC p B C) :
    ∃ C'' ⊆ C, CLift = caiMaoChengLiftSubsetC p B C C'' := by
  let C'' : Finset V := C.filter (fun v ↦ ∃ hv : v ∈ C, Sum.inr (Sum.inr ⟨v, hv⟩) ∈ CLift)
  refine ⟨C'', Finset.filter_subset _ _, ?_⟩
  ext x
  rw [mem_caiMaoChengLiftSubsetC_iff]
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (mem_caiMaoChengLiftC_iff p B C x).mp (hCLift hx)
    subst hc
    exact ⟨c, Finset.mem_filter.mpr ⟨c.2, c.2, hx⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp hc
    exact hmem

private lemma card_crossEdges_eq_card_filter_product {V : Type*} [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {X Y : Finset V} (hXY : Disjoint X Y) :
    #(crossEdges K X Y) = #((X ×ˢ Y).filter (fun p ↦ K.Adj p.1 p.2)) := by
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2))
      (((X ×ˢ Y).filter (fun p ↦ K.Adj p.1 p.2)) : Set (V × V)) := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hXY hp₁.1.1 hp₂.1.2)
  rw [crossEdges_def, Finset.card_image_of_injOn hinj]

/-- Relates the bipartite edge-cover penalty on the residual graph of `caiMaoChengLiftGraph` to
`bcEdgeCoverPenalty H p B C B'' C''`. -/
theorem bcEdgeCoverPenalty_caiMaoChengLiftGraph {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj] {B C B'' C'' : Finset V}
    (hBC : H.IsBipartiteWith (B : Set V) (C : Set V)) (hB : B'' ⊆ B) (hC : C'' ⊆ C) :
    bcEdgeCoverPenalty
        (bcResidualGraph (caiMaoChengLiftGraph p H B C)
          (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) ∅)
        (#(caiMaoChengLiftA p B C)) (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C)
        (caiMaoChengLiftSubsetB p B C B'') (caiMaoChengLiftSubsetC p B C C'') =
      bcEdgeCoverPenalty H p B C B'' C'' := by
  have hdisj : Disjoint B C := Finset.disjoint_coe.mp hBC.disjoint
  have hApex := isApexBilaterallyCompleteTripartite_caiMaoChengLiftGraph p H B C
  have hdisj_lift : Disjoint (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) :=
    ((isTripartiteWith_iff _ _ _ _).mp hApex.isTripartiteWith).2.2.1
  have hbip_lift :
      (bcResidualGraph (caiMaoChengLiftGraph p H B C)
          (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) ∅).IsBipartiteWith
        (caiMaoChengLiftB p B C : Set _) (caiMaoChengLiftC p B C : Set _) :=
    bcResidualGraph_isBipartiteWith _ _ _ ∅ hdisj_lift
  have hB_sub := caiMaoChengLiftSubsetB_subset p B C B''
  have hC_sub := caiMaoChengLiftSubsetC_subset p B C C''
  rw [bcEdgeCoverPenalty_eq_crossEdges _ hbip_lift hB_sub hC_sub,
    crossEdges_bcResidualGraph_empty_eq hB_sub hC_sub,
    bcEdgeCoverPenalty_eq_crossEdges p hBC hB hC]
  have hcross_eq :
      #(crossEdges (caiMaoChengLiftGraph p H B C)
          (caiMaoChengLiftSubsetB p B C B'') (caiMaoChengLiftSubsetC p B C C'')) =
        #(crossEdges H B'' C'') := by
    rw [card_crossEdges_eq_card_filter_product _ (hdisj_lift.mono hB_sub hC_sub),
      card_crossEdges_eq_card_filter_product _ (hdisj.mono hB hC)]
    symm
    refine Finset.card_bij
      (fun q hq ↦
        (Sum.inr (Sum.inl ⟨q.1, hB (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1⟩),
         Sum.inr (Sum.inr ⟨q.2, hC (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2⟩)))
      ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq_prod, hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
      rw [Finset.mem_filter, Finset.mem_product, mem_caiMaoChengLiftSubsetB_iff,
        mem_caiMaoChengLiftSubsetC_iff]
      refine ⟨⟨⟨⟨q.1, hB hq1⟩, hq1, rfl⟩, ⟨⟨q.2, hC hq2⟩, hq2, rfl⟩⟩, ?_⟩
      rw [caiMaoChengLiftGraph_adj]
      exact Or.inr ⟨⟨q.1, hB hq1⟩, ⟨q.2, hC hq2⟩, Or.inl ⟨rfl, rfl⟩, hadj⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at heq
      exact Prod.ext heq.1 heq.2
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_product, mem_caiMaoChengLiftSubsetB_iff,
        mem_caiMaoChengLiftSubsetC_iff] at hr
      obtain ⟨⟨⟨b, hb, hr1⟩, ⟨c, hc, hr2⟩⟩, hadj⟩ := hr
      have hadjH : H.Adj b.1 c.1 := by
        rw [← hr1, ← hr2] at hadj
        simpa using hadj
      refine ⟨(b.1, c.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hc⟩, hadjH⟩, ?_⟩
      exact Prod.ext hr1 hr2
  have hdisj_diff_lift :
      Disjoint (caiMaoChengLiftB p B C \ caiMaoChengLiftSubsetB p B C B'')
        (caiMaoChengLiftC p B C \ caiMaoChengLiftSubsetC p B C C'') :=
    hdisj_lift.mono Finset.sdiff_subset Finset.sdiff_subset
  have hdisj_diff : Disjoint (B \ B'') (C \ C'') :=
    hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hdiff_eq :
      #((caiMaoChengLiftB p B C \ caiMaoChengLiftSubsetB p B C B'') ∪
          (caiMaoChengLiftC p B C \ caiMaoChengLiftSubsetC p B C C'')) =
        #((B \ B'') ∪ (C \ C'')) := by
    rw [Finset.card_union_of_disjoint hdisj_diff_lift,
      Finset.card_sdiff_of_subset hB_sub, Finset.card_sdiff_of_subset hC_sub,
      card_caiMaoChengLiftB, card_caiMaoChengLiftC,
      card_caiMaoChengLiftSubsetB p hB, card_caiMaoChengLiftSubsetC p hC,
      Finset.card_union_of_disjoint hdisj_diff,
      Finset.card_sdiff_of_subset hB, Finset.card_sdiff_of_subset hC]
  rw [hcross_eq, hdiff_eq, card_caiMaoChengLiftA]

/-- The minimum triangle transversal number of `caiMaoChengLiftGraph p H B C` is the least value
of `bcEdgeCoverPenalty H p B C B'' C''` over `B'' ⊆ B` and `C'' ⊆ C`. -/
theorem isLeast_bcEdgeCoverPenalty_minTriangleTransversal_caiMaoChengLiftGraph
    {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ) {H : SimpleGraph V} [DecidableRel H.Adj]
    {B C : Finset V} (hBC : H.IsBipartiteWith (B : Set V) (C : Set V)) :
    IsLeast
      {m : ℕ | ∃ B'' ⊆ B, ∃ C'' ⊆ C, m = bcEdgeCoverPenalty H p B C B'' C''}
      (caiMaoChengLiftGraph p H B C).minTriangleTransversal := by
  have hleast := isLeast_bcEdgeCoverPenalty_minTriangleTransversal
    (isApexBilaterallyCompleteTripartite_caiMaoChengLiftGraph p H B C)
  have hset :
      {m : ℕ | ∃ B'' ⊆ B, ∃ C'' ⊆ C, m = bcEdgeCoverPenalty H p B C B'' C''} =
        {m : ℕ | ∃ BLift ⊆ caiMaoChengLiftB p B C, ∃ CLift ⊆ caiMaoChengLiftC p B C,
          m = bcEdgeCoverPenalty
            (bcResidualGraph (caiMaoChengLiftGraph p H B C)
              (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) ∅)
            (#(caiMaoChengLiftA p B C)) (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C)
            BLift CLift} := by
    ext m
    constructor
    · rintro ⟨B'', hB, C'', hC, rfl⟩
      exact ⟨caiMaoChengLiftSubsetB p B C B'', caiMaoChengLiftSubsetB_subset p B C B'',
        caiMaoChengLiftSubsetC p B C C'', caiMaoChengLiftSubsetC_subset p B C C'',
        (bcEdgeCoverPenalty_caiMaoChengLiftGraph p hBC hB hC).symm⟩
    · rintro ⟨BLift, hBLift, CLift, hCLift, rfl⟩
      obtain ⟨B'', hB, rfl⟩ := exists_caiMaoChengLiftSubsetB_eq hBLift
      obtain ⟨C'', hC, rfl⟩ := exists_caiMaoChengLiftSubsetC_eq hCLift
      exact ⟨B'', hB, C'', hC, bcEdgeCoverPenalty_caiMaoChengLiftGraph p hBC hB hC⟩
  rwa [hset]

private lemma mem_tripartite_lift_of_mem {V : Type*} [DecidableEq V] {p : ℕ}
    {H : SimpleGraph V} {B C : Finset V} {T : Finset (Fin p ⊕ (↥B ⊕ ↥C))}
    (hT : (caiMaoChengLiftGraph p H B C).IsNClique 3 T) :
    ∃ (i : Fin p) (b : ↥B) (c : ↥C),
      H.Adj b.1 c.1 ∧ T = {.inl i, .inr (.inl b), .inr (.inr c)} := by
  classical
  have hApex := isApexBilaterallyCompleteTripartite_caiMaoChengLiftGraph p H B C
  obtain ⟨⟨x, y, z⟩, ht, hTeq⟩ :=
    (hApex.isTripartiteWith.existsUnique_mem_tripartiteTriangleFinset
      (mem_cliqueFinset_iff.mpr hT)).exists
  rw [mem_tripartiteTriangleFinset_iff] at ht
  obtain ⟨i, rfl⟩ := (mem_caiMaoChengLiftA_iff p B C x).mp ht.1
  obtain ⟨b, rfl⟩ := (mem_caiMaoChengLiftB_iff p B C y).mp ht.2.1
  obtain ⟨c, rfl⟩ := (mem_caiMaoChengLiftC_iff p B C z).mp ht.2.2.1
  have hadj : H.Adj b.1 c.1 := by
    have h : (caiMaoChengLiftGraph p H B C).Adj (.inr (.inl b)) (.inr (.inr c)) := ht.2.2.2.2.1
    simpa using h
  exact ⟨i, b, c, hadj, hTeq⟩

private lemma exists_lift_matchings_of_family {V : Type*} [Finite V] [DecidableEq V]
    {p : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] {B C : Finset V}
    (hBC : H.IsBipartiteWith (B : Set V) (C : Set V))
    {M : Fin p → H.Subgraph} (hM_match : ∀ i, (M i).IsMatching)
    (hM_disj : Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet)) :
    ∃ M' : Fin (#(caiMaoChengLiftA p B C)) →
        (bcResidualGraph (caiMaoChengLiftGraph p H B C)
          (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) ∅).Subgraph,
      (∀ i, (M' i).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (M' i).edgeSet (M' j).edgeSet) ∧
      ∑ i, #((M' i).edgeSet.toFinite.toFinset) =
        ∑ i : Fin p, #((M i).edgeSet.toFinite.toFinset) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdisj : Disjoint B C := Finset.disjoint_coe.mp hBC.disjoint
  let G := caiMaoChengLiftGraph p H B C
  let resG := bcResidualGraph G (caiMaoChengLiftB p B C) (caiMaoChengLiftC p B C) ∅
  let castIdx : Fin (#(caiMaoChengLiftA p B C)) ≃ Fin p :=
    finCongr (card_caiMaoChengLiftA p B C)
  let adjOf : Fin p → (Fin p ⊕ (↥B ⊕ ↥C)) → (Fin p ⊕ (↥B ⊕ ↥C)) → Prop
    | i₀, .inr (.inl b), .inr (.inr c) => (M i₀).Adj b.1 c.1
    | i₀, .inr (.inr c), .inr (.inl b) => (M i₀).Adj c.1 b.1
    | _, _, _ => False
  let M' : Fin (#(caiMaoChengLiftA p B C)) → resG.Subgraph := fun i ↦
    { verts := {x | ∃ y, adjOf (castIdx i) x y}
      Adj := adjOf (castIdx i)
      adj_sub := by
        intro x y hxy
        rcases x with _ | (b | c) <;> rcases y with _ | (b' | c')
        all_goals try exact False.elim hxy
        · rw [bcResidualGraph_adj, sym2_mem_crossEdges_iff]
          refine ⟨⟨?_, Or.inl ⟨by simp, by simp⟩⟩, Finset.notMem_empty _⟩
          simp [G, (M (castIdx i)).adj_sub hxy]
        · rw [bcResidualGraph_adj, sym2_mem_crossEdges_iff]
          refine ⟨⟨?_, Or.inr ⟨by simp, by simp⟩⟩, Finset.notMem_empty _⟩
          simp [G, ((M (castIdx i)).adj_sub hxy).symm]
      edge_vert := fun hxy ↦ ⟨_, hxy⟩
      symm := ⟨fun x y hxy ↦ by
        rcases x with _ | (b | c) <;> rcases y with _ | (b' | c')
        all_goals try exact False.elim hxy
        · exact ((M (castIdx i)).adj_comm _ _).mp hxy
        · exact ((M (castIdx i)).adj_comm _ _).mp hxy⟩ }
  have hM'_match : ∀ i, (M' i).IsMatching := by
    intro i x ⟨y, hxy⟩
    refine ⟨y, hxy, fun y' hxy' ↦ ?_⟩
    rcases x with _ | (b | c)
    · exact False.elim hxy
    · rcases y with _ | (b₁ | c₁)
      · exact False.elim hxy
      · exact False.elim hxy
      · rcases y' with _ | (b₂ | c₂)
        · exact False.elim hxy'
        · exact False.elim hxy'
        · have h₁ : (M (castIdx i)).Adj b.1 c₁.1 := hxy
          have h₂ : (M (castIdx i)).Adj b.1 c₂.1 := hxy'
          exact congrArg (fun z ↦ Sum.inr (Sum.inr z))
            (Subtype.ext ((hM_match (castIdx i)).eq_of_adj_left h₂ h₁))
    · rcases y with _ | (b₁ | c₁)
      · exact False.elim hxy
      · rcases y' with _ | (b₂ | c₂)
        · exact False.elim hxy'
        · have h₁ : (M (castIdx i)).Adj c.1 b₁.1 := hxy
          have h₂ : (M (castIdx i)).Adj c.1 b₂.1 := hxy'
          exact congrArg (fun z ↦ Sum.inr (Sum.inl z))
            (Subtype.ext ((hM_match (castIdx i)).eq_of_adj_left h₂ h₁))
        · exact False.elim hxy'
      · exact False.elim hxy
  have hM'_disj : Pairwise (fun i j ↦ Disjoint (M' i).edgeSet (M' j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ x y =>
    have h₁ : adjOf (castIdx i) x y := Subgraph.mem_edgeSet.mp he₁
    have h₂ : adjOf (castIdx j) x y := Subgraph.mem_edgeSet.mp he₂
    rcases x with _ | (b | c) <;> rcases y with _ | (b' | c')
    all_goals try exact False.elim h₁
    · exact Set.disjoint_left.mp (hM_disj (castIdx.injective.ne hij))
        (Subgraph.mem_edgeSet.mpr h₁) (Subgraph.mem_edgeSet.mpr h₂)
    · exact Set.disjoint_left.mp (hM_disj (castIdx.injective.ne hij))
        (Subgraph.mem_edgeSet.mpr h₁) (Subgraph.mem_edgeSet.mpr h₂)
  have hcard_each : ∀ i : Fin (#(caiMaoChengLiftA p B C)),
      #((M' i).edgeSet.toFinite.toFinset) = #((M (castIdx i)).edgeSet.toFinite.toFinset) := by
    intro i
    let P := (Finset.univ : Finset (↥B × ↥C)).filter
      (fun q ↦ (M (castIdx i)).Adj q.1.1 q.2.1)
    have hP_M : #P = #((M (castIdx i)).edgeSet.toFinite.toFinset) := by
      refine Finset.card_bij (fun q _ ↦ s(q.1.1, q.2.1)) ?_ ?_ ?_
      · intro q hq
        exact (Set.Finite.mem_toFinset _).mpr
          (Subgraph.mem_edgeSet.mpr (Finset.mem_filter.mp hq).2)
      · intro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨hb, hc⟩ | ⟨hbc, _⟩
        · exact Prod.ext (Subtype.ext hb) (Subtype.ext hc)
        · exact False.elim (Finset.disjoint_left.mp hdisj b₁.2 (hbc ▸ c₂.2))
      · intro e he
        induction e using Sym2.ind with | _ u v =>
        have hadjM : (M (castIdx i)).Adj u v :=
          Subgraph.mem_edgeSet.mp ((Set.Finite.mem_toFinset _).mp he)
        have hadjH : H.Adj u v := (M (castIdx i)).adj_sub hadjM
        rcases hBC.mem_of_adj hadjH with ⟨huB, hvC⟩ | ⟨huC, hvB⟩
        · refine ⟨(⟨u, huB⟩, ⟨v, hvC⟩), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjM⟩
        · refine ⟨(⟨v, hvB⟩, ⟨u, huC⟩), ?_, Sym2.eq_swap⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((M (castIdx i)).adj_comm _ _).mp hadjM⟩
    have hP_M' : #P = #((M' i).edgeSet.toFinite.toFinset) := by
      refine Finset.card_bij (fun q _ ↦ s(.inr (.inl q.1), .inr (.inr q.2))) ?_ ?_ ?_
      · intro q hq
        exact (Set.Finite.mem_toFinset _).mpr
          (Subgraph.mem_edgeSet.mpr (Finset.mem_filter.mp hq).2)
      · intro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨hb, hc⟩ | ⟨h0, _⟩
        · cases hb; cases hc; rfl
        · cases h0
      · intro e he
        induction e using Sym2.ind with | _ x y =>
        have hxy : adjOf (castIdx i) x y :=
          Subgraph.mem_edgeSet.mp ((Set.Finite.mem_toFinset _).mp he)
        rcases x with _ | (b | c) <;> rcases y with _ | (b' | c')
        all_goals try exact False.elim hxy
        · refine ⟨(b, c'), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        · refine ⟨(b', c), ?_, Sym2.eq_swap⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((M (castIdx i)).adj_comm _ _).mp hxy⟩
    exact hP_M'.symm.trans hP_M
  have hsum :
      ∑ i, #((M' i).edgeSet.toFinite.toFinset) =
        ∑ i : Fin p, #((M i).edgeSet.toFinite.toFinset) := by
    calc
      ∑ i, #((M' i).edgeSet.toFinite.toFinset)
          = ∑ i, #((M (castIdx i)).edgeSet.toFinite.toFinset) :=
            Finset.sum_congr rfl fun i _ ↦ hcard_each i
      _ = ∑ i : Fin p, #((M i).edgeSet.toFinite.toFinset) :=
            Fintype.sum_equiv castIdx _ _ fun _ ↦ rfl
  exact ⟨M', hM'_match, hM'_disj, hsum⟩

private lemma exists_matchings_of_lift_family {V : Type*} [Finite V] [DecidableEq V]
    {p : ℕ} {H : SimpleGraph V} {B C : Finset V}
    (hBC : H.IsBipartiteWith (B : Set V) (C : Set V))
    {𝒯 : Finset (Finset (Fin p ⊕ (↥B ⊕ ↥C)))}
    (h𝒯 : (caiMaoChengLiftGraph p H B C).IsEdgeDisjointTriangleFamily 𝒯) :
    ∃ M : Fin p → H.Subgraph,
      (∀ i, (M i).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
      ∑ i : Fin p, #((M i).edgeSet.toFinite.toFinset) = #𝒯 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdisj : Disjoint B C := Finset.disjoint_coe.mp hBC.disjoint
  let E : Fin p → Finset (Sym2 V) := fun i ↦
    H.edgeFinset.filter (fun e ↦ ∃ (b : ↥B) (c : ↥C),
      e = s(b.1, c.1) ∧ ({.inl i, .inr (.inl b), .inr (.inr c)} : Finset _) ∈ 𝒯)
  let M : Fin p → H.Subgraph := fun i ↦
    { verts := {u : V | ∃ v : V, s(u, v) ∈ E i}
      Adj := fun u v ↦ s(u, v) ∈ E i
      adj_sub := fun h ↦ H.mem_edgeSet.mp (mem_edgeFinset.mp (Finset.mem_filter.mp h).1)
      edge_vert := fun h ↦ ⟨_, h⟩
      symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩ }
  have hM_edge_eq : ∀ i : Fin p, (M i).edgeSet.toFinite.toFinset = E i := fun i ↦ by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [Subgraph.mem_edgeSet, M]
  have hE_pair : ∀ {i : Fin p} {u v : V}, s(u, v) ∈ E i →
      ∃ (b : ↥B) (c : ↥C),
        ((u = b.1 ∧ v = c.1) ∨ (u = c.1 ∧ v = b.1)) ∧
        ({.inl i, .inr (.inl b), .inr (.inr c)} : Finset _) ∈ 𝒯 := by
    intro i u v huv
    obtain ⟨_, b, c, heq, hT⟩ := Finset.mem_filter.mp huv
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨b, c, Or.inl ⟨hu, hv⟩, hT⟩
    · exact ⟨b, c, Or.inr ⟨hu, hv⟩, hT⟩
  have hM_match : ∀ i, (M i).IsMatching := by
    intro i u ⟨v₁, hv₁⟩
    refine ⟨v₁, hv₁, fun v₂ hv₂ ↦ ?_⟩
    obtain ⟨b₁, c₁, hpair₁, hT₁⟩ := hE_pair hv₁
    obtain ⟨b₂, c₂, hpair₂, hT₂⟩ := hE_pair hv₂
    rcases hpair₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair₂ with ⟨hu₂, hv₂'⟩ | ⟨hu₂, hv₂'⟩
    · have hb : b₁ = b₂ := Subtype.ext hu₂
      subst hb
      have hsub :
          ({Sum.inl i, Sum.inr (Sum.inl b₁)} : Finset (Fin p ⊕ (↥B ⊕ ↥C))) ⊆
            ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset _) ∩
            {Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₂)} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
      have hcard2 :
          #({Sum.inl i, Sum.inr (Sum.inl b₁)} : Finset (Fin p ⊕ (↥B ⊕ ↥C))) = 2 :=
        Finset.card_pair (fun h ↦ by cases h)
      have hle2 : 2 ≤ #(({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset _) ∩
          {Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₂)}) :=
        hcard2 ▸ Finset.card_le_card hsub
      have hTeq :
          ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} :
              Finset (Fin p ⊕ (↥B ⊕ ↥C))) =
            {Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₂)} := by
        by_contra hne
        exact absurd (h𝒯.card_inter_le_one hT₁ hT₂ hne) (by omega)
      have hc : c₁ = c₂ := by
        have hmem : Sum.inr (Sum.inr c₁) ∈
            ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₂)} :
              Finset (Fin p ⊕ (↥B ⊕ ↥C))) := by
          rw [← hTeq]
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
          false_or] at hmem
        exact hmem
      rw [hv₂', hc]
    · exact False.elim (Finset.disjoint_left.mp hdisj b₁.2 (hu₂ ▸ c₂.2))
    · exact False.elim (Finset.disjoint_left.mp hdisj b₂.2 (hu₂ ▸ c₁.2))
    · have hc : c₁ = c₂ := Subtype.ext hu₂
      subst hc
      have hsub :
          ({Sum.inl i, Sum.inr (Sum.inr c₁)} : Finset (Fin p ⊕ (↥B ⊕ ↥C))) ⊆
            ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset _) ∩
            {Sum.inl i, Sum.inr (Sum.inl b₂), Sum.inr (Sum.inr c₁)} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
      have hcard2 :
          #({Sum.inl i, Sum.inr (Sum.inr c₁)} : Finset (Fin p ⊕ (↥B ⊕ ↥C))) = 2 :=
        Finset.card_pair (fun h ↦ by cases h)
      have hle2 : 2 ≤ #(({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset _) ∩
          {Sum.inl i, Sum.inr (Sum.inl b₂), Sum.inr (Sum.inr c₁)}) :=
        hcard2 ▸ Finset.card_le_card hsub
      have hTeq :
          ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} :
              Finset (Fin p ⊕ (↥B ⊕ ↥C))) =
            {Sum.inl i, Sum.inr (Sum.inl b₂), Sum.inr (Sum.inr c₁)} := by
        by_contra hne
        exact absurd (h𝒯.card_inter_le_one hT₁ hT₂ hne) (by omega)
      have hb : b₁ = b₂ := by
        have hmem : Sum.inr (Sum.inl b₁) ∈
            ({Sum.inl i, Sum.inr (Sum.inl b₂), Sum.inr (Sum.inr c₁)} :
              Finset (Fin p ⊕ (↥B ⊕ ↥C))) := by
          rw [← hTeq]
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sum.inl.injEq, false_or, or_false] at hmem
        exact hmem
      rw [hv₂', hb]
  have hM_disj : Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    have hv₁ : s(u, v) ∈ E i := Subgraph.mem_edgeSet.mp he₁
    have hv₂ : s(u, v) ∈ E j := Subgraph.mem_edgeSet.mp he₂
    obtain ⟨_, b₁, c₁, heq₁, hT₁⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, b₂, c₂, heq₂, hT₂⟩ := Finset.mem_filter.mp hv₂
    have hbc : b₁ = b₂ ∧ c₁ = c₂ := by
      rcases Sym2.eq_iff.mp (heq₁.symm.trans heq₂) with ⟨hb, hc⟩ | ⟨hbc, _⟩
      · exact ⟨Subtype.ext hb, Subtype.ext hc⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj b₁.2 (hbc ▸ c₂.2))
    rcases hbc with ⟨rfl, rfl⟩
    have hsub :
        ({Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset (Fin p ⊕ (↥B ⊕ ↥C))) ⊆
          ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset _) ∩
          {Sum.inl j, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have hcard2 :
        #({Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset (Fin p ⊕ (↥B ⊕ ↥C))) = 2 :=
      Finset.card_pair (fun h ↦ by cases h)
    have hle2 : 2 ≤ #(({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} : Finset _) ∩
        {Sum.inl j, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)}) :=
      hcard2 ▸ Finset.card_le_card hsub
    have hTeq :
        ({Sum.inl i, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} :
            Finset (Fin p ⊕ (↥B ⊕ ↥C))) =
          {Sum.inl j, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} := by
      by_contra hne
      exact absurd (h𝒯.card_inter_le_one hT₁ hT₂ hne) (by omega)
    have hmem : Sum.inl i ∈
        ({Sum.inl j, Sum.inr (Sum.inl b₁), Sum.inr (Sum.inr c₁)} :
          Finset (Fin p ⊕ (↥B ⊕ ↥C))) := by
      rw [← hTeq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false] at hmem
    exact hij hmem
  let 𝒯i : Fin p → Finset (Finset (Fin p ⊕ (↥B ⊕ ↥C))) :=
    fun i ↦ 𝒯.filter (fun T ↦ Sum.inl i ∈ T)
  have h𝒯_card : ∑ i : Fin p, #(𝒯i i) = #𝒯 := by
    have huniv : Finset.univ.biUnion 𝒯i = 𝒯 := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, 𝒯i, Finset.mem_filter]
      constructor
      · rintro ⟨_, hT, _⟩
        exact hT
      · intro hT
        obtain ⟨i, _, _, _, hTeq⟩ := mem_tripartite_lift_of_mem (h𝒯.isNClique hT)
        exact ⟨i, hT, hTeq ▸ Finset.mem_insert_self _ _⟩
    have hpw : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint 𝒯i := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hTi hTj
      simp only [𝒯i, Finset.mem_filter] at hTi hTj
      obtain ⟨i₀, b₀, c₀, _, hTeq⟩ := mem_tripartite_lift_of_mem (h𝒯.isNClique hTi.1)
      have hi : Sum.inl i ∈
          ({Sum.inl i₀, Sum.inr (Sum.inl b₀), Sum.inr (Sum.inr c₀)} : Finset _) :=
        hTeq ▸ hTi.2
      have hj : Sum.inl j ∈
          ({Sum.inl i₀, Sum.inr (Sum.inl b₀), Sum.inr (Sum.inr c₀)} : Finset _) :=
        hTeq ▸ hTj.2
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
        or_false] at hi hj
      exact hij (hi.trans hj.symm)
    rw [← huniv, Finset.card_biUnion hpw]
  have hcard_each : ∀ i : Fin p, #(E i) = #(𝒯i i) := fun i ↦ by
    let P := (Finset.univ : Finset (↥B × ↥C)).filter
      (fun q ↦ ({.inl i, .inr (.inl q.1), .inr (.inr q.2)} : Finset _) ∈ 𝒯)
    have hPE : #P = #(E i) := by
      refine Finset.card_bij (fun q _ ↦ s(q.1.1, q.2.1)) ?_ ?_ ?_
      · intro q hq
        have hT : ({.inl i, .inr (.inl q.1), .inr (.inr q.2)} : Finset _) ∈ 𝒯 :=
          (Finset.mem_filter.mp hq).2
        have hcl := h𝒯.isNClique hT
        have hadj :
            (caiMaoChengLiftGraph p H B C).Adj (.inr (.inl q.1)) (.inr (.inr q.2)) :=
          hcl.isClique (by simp) (by simp) (fun h ↦ by cases h)
        have hbc : H.Adj q.1.1 q.2.1 := by simpa using hadj
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hbc, q.1, q.2, rfl, hT⟩
      · intro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨hb, hc⟩ | ⟨hbc, _⟩
        · exact Prod.ext (Subtype.ext hb) (Subtype.ext hc)
        · exact False.elim (Finset.disjoint_left.mp hdisj b₁.2 (hbc ▸ c₂.2))
      · intro e he
        obtain ⟨_, b, c, rfl, hT⟩ := Finset.mem_filter.mp he
        exact ⟨(b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, rfl⟩
    have hP𝒯 : #P = #(𝒯i i) := by
      refine Finset.card_bij
        (fun q _ ↦ ({.inl i, .inr (.inl q.1), .inr (.inr q.2)} : Finset _)) ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_insert_self _ _⟩
      · intro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
        have hbmem : Sum.inr (Sum.inl b₁) ∈
            ({Sum.inl i, Sum.inr (Sum.inl b₂), Sum.inr (Sum.inr c₂)} :
              Finset (Fin p ⊕ (↥B ⊕ ↥C))) := by
          rw [← heq]
          simp
        have hcmem : Sum.inr (Sum.inr c₁) ∈
            ({Sum.inl i, Sum.inr (Sum.inl b₂), Sum.inr (Sum.inr c₂)} :
              Finset (Fin p ⊕ (↥B ⊕ ↥C))) := by
          rw [← heq]
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sum.inl.injEq, false_or, or_false] at hbmem hcmem
        exact Prod.ext hbmem hcmem
      · intro T hT
        obtain ⟨hT_mem, hi_mem⟩ := Finset.mem_filter.mp hT
        obtain ⟨i₀, b, c, _, hTeq⟩ := mem_tripartite_lift_of_mem (h𝒯.isNClique hT_mem)
        have hi_eq : i = i₀ := by
          have hmem : Sum.inl i ∈
              ({Sum.inl i₀, Sum.inr (Sum.inl b), Sum.inr (Sum.inr c)} : Finset _) :=
            hTeq ▸ hi_mem
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
            or_false] at hmem
          exact hmem
        subst hi_eq
        exact ⟨(b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTeq ▸ hT_mem⟩, hTeq.symm⟩
    exact hPE.symm.trans hP𝒯
  refine ⟨M, hM_match, hM_disj, ?_⟩
  calc
    ∑ i : Fin p, #((M i).edgeSet.toFinite.toFinset) = ∑ i : Fin p, #(E i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hM_edge_eq]
    _ = ∑ i : Fin p, #(𝒯i i) := Finset.sum_congr rfl fun i _ ↦ hcard_each i
    _ = #𝒯 := h𝒯_card

/-- **Cai Mao Cheng's matching theorem (generalized to `p, t : ℕ`)**: in a finite bipartite graph
`H` with parts `B` and `C`, there exist `p` pairwise edge-disjoint matchings whose cardinalities
sum to `t` if and only if for all `B'' ⊆ B` and `C'' ⊆ C`,
`t ≤ #(incidentEdges H B'' ∩ incidentEdges H C'') + p * (#B + #C - #B'' - #C'')`. -/
theorem caiMaoCheng_exists_matchings_iff {V : Type*} [Fintype V] [DecidableEq V]
    (p t : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] {B C : Finset V}
    (hBC : H.IsBipartiteWith (B : Set V) (C : Set V)) :
    (∃ M : Fin p → H.Subgraph,
        (∀ i, (M i).IsMatching) ∧
        Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
        ∑ i : Fin p, #((M i).edgeSet.toFinite.toFinset) = t) ↔
      ∀ B'' ⊆ B, ∀ C'' ⊆ C,
        t ≤ #(incidentEdges H B'' ∩ incidentEdges H C'') + p * (#B + #C - #B'' - #C'') := by
  let G' := caiMaoChengLiftGraph p H B C
  let A' := caiMaoChengLiftA p B C
  let B' := caiMaoChengLiftB p B C
  let C' := caiMaoChengLiftC p B C
  have hApex : IsApexBilaterallyCompleteTripartite G' A' B' C' :=
    isApexBilaterallyCompleteTripartite_caiMaoChengLiftGraph p H B C
  have hleast := isLeast_bcEdgeCoverPenalty_minTriangleTransversal_caiMaoChengLiftGraph p hBC
  constructor
  · rintro ⟨M, hM_match, hM_disj, hM_sum⟩ B'' hB C'' hC
    obtain ⟨M', hM'_match, hM'_disj, hM'_sum⟩ :=
      exists_lift_matchings_of_family hBC hM_match hM_disj
    obtain ⟨𝒯, h𝒯, h𝒯_card⟩ :=
      exists_isEdgeDisjointTriangleFamily_of_bc_matchings hApex hM'_match hM'_disj
        (hM'_sum.trans hM_sum)
    have hle_min : t ≤ G'.minTriangleTransversal := by
      calc
        t = #𝒯 := h𝒯_card.symm
        _ ≤ G'.maxEdgeDisjointTriangles := h𝒯.card_le_maxEdgeDisjointTriangles
        _ ≤ G'.minTriangleTransversal := G'.maxEdgeDisjointTriangles_le_minTriangleTransversal
    exact hle_min.trans (hleast.2 ⟨B'', hB, C'', hC, rfl⟩)
  · intro hcond
    have hle_min : t ≤ G'.minTriangleTransversal := by
      obtain ⟨B'', hB, C'', hC, hmin⟩ := hleast.1
      exact (hcond B'' hB C'' hC).trans_eq hmin.symm
    have hdisjB'C' : Disjoint B' C' :=
      ((isTripartiteWith_iff G' A' B' C').mp hApex.isTripartiteWith).2.2.1
    obtain ⟨k, P, X, _, hP, hX, hX_card⟩ := exists_paths_isVertexSeparator_card_eq
      (networkGraph_source_ne_sink
        (A := A') (B := B') (C := C') (EBC := crossEdges G' B' C'))
      (not_networkGraph_adj_source_sink G' A' B' C')
    have hmin_le_k : G'.minTriangleTransversal ≤ k := by
      rw [← min_networkSeparator_eq_minTriangleTransversal hApex]
      exact Nat.sInf_le ⟨X, hX, hX_card⟩
    let F := networkPathSubgraph G' A' B' C' P
    obtain ⟨M₀, hM₀⟩ := (exists_isMatchingPartition_fin_iff_of_isBipartite
      (networkPathSubgraph_isBipartite hdisjB'C' P) (#A')).mpr
      (maxDegree_networkPathSubgraph_le hdisjB'C' hP)
    obtain ⟨𝒯₀, h𝒯₀, h𝒯₀_card⟩ := exists_isEdgeDisjointTriangleFamily_of_matchingPartition hApex
      (networkPathSubgraph_edgeFinset_subset_crossEdges P) hM₀
    have hle_card : t ≤ #𝒯₀ :=
      (hle_min.trans hmin_le_k).trans_eq
        ((card_edgeFinset_networkPathSubgraph hP).symm.trans h𝒯₀_card.symm)
    obtain ⟨𝒯, h𝒯_sub, h𝒯_card⟩ := Finset.exists_subset_card_eq hle_card
    obtain ⟨M, hM_match, hM_disj, hM_sum⟩ :=
      exists_matchings_of_lift_family hBC (h𝒯₀.subset h𝒯_sub)
    exact ⟨M, hM_match, hM_disj, hM_sum.trans h𝒯_card⟩

end CaiMaoCheng

/-! ### Part 3: Alternative Derivation of Packing–Covering Equality -/

section AlternativeDerivation

/-- Under `IsApexBilaterallyCompleteTripartite G A B C`, `bcResidualGraph G B C ∅` admits `#A`
pairwise edge-disjoint matchings whose edge cardinalities sum to `G.minTriangleTransversal`. -/
theorem exists_matchings_sum_card_eq_minTriangleTransversal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    ∃ M : Fin (#A) → (bcResidualGraph G B C ∅).Subgraph,
      (∀ i, (M i).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
      ∑ i : Fin (#A), #((M i).edgeSet.toFinite.toFinset) = G.minTriangleTransversal := by
  have hBC : Disjoint B C := ((isTripartiteWith_iff G A B C).mp hApex.isTripartiteWith).2.2.1
  have hres_bip : (bcResidualGraph G B C ∅).IsBipartiteWith (B : Set V) (C : Set V) :=
    bcResidualGraph_isBipartiteWith G B C ∅ hBC
  refine (caiMaoCheng_exists_matchings_iff (#A) G.minTriangleTransversal
    (bcResidualGraph G B C ∅) hres_bip).mpr ?_
  intro B'' hB C'' hC
  exact (isLeast_bcEdgeCoverPenalty_minTriangleTransversal hApex).2 ⟨B'', hB, C'', hC, rfl⟩

/-- Alternative derivation of $\tau_\triangle(G) = \nu_\triangle(G)$ for an
apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, combining the `#A` edge-disjoint
matchings of total size `G.minTriangleTransversal`, their lift to an edge-disjoint triangle
family, and weak packing–transversal duality. -/
theorem minTriangleTransversal_eq_maxEdgeDisjointTriangles_via_matchings {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    G.minTriangleTransversal = G.maxEdgeDisjointTriangles := by
  obtain ⟨M, hM_match, hM_disj, hM_sum⟩ :=
    exists_matchings_sum_card_eq_minTriangleTransversal hApex
  obtain ⟨𝒯, h𝒯, h𝒯_card⟩ :=
    exists_isEdgeDisjointTriangleFamily_of_bc_matchings hApex hM_match hM_disj hM_sum
  exact le_antisymm (h𝒯_card ▸ h𝒯.card_le_maxEdgeDisjointTriangles)
    G.maxEdgeDisjointTriangles_le_minTriangleTransversal

end AlternativeDerivation

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses on `figureOneGraph` -/

section Witnesses

/-- On `figureOneGraph`, the induced bipartite graph
`bcResidualGraph figureOneGraph figureOneB figureOneC ∅` satisfies the Cai Mao Cheng penalty
condition for `p = 2, t = 5`. -/
theorem figureOne_bcResidualGraph_penalty_ge_five :
    ∀ B'' ⊆ figureOneB, ∀ C'' ⊆ figureOneC,
      5 ≤
        #(incidentEdges (bcResidualGraph figureOneGraph figureOneB figureOneC ∅) B'' ∩
            incidentEdges (bcResidualGraph figureOneGraph figureOneB figureOneC ∅) C'') +
          2 * (#figureOneB + #figureOneC - #B'' - #C'') := by
  intro B'' hB C'' hC
  have hA2 : #figureOneA = 2 := by
    rw [figureOneA_def]
    decide
  have hle :=
    (isLeast_bcEdgeCoverPenalty_minTriangleTransversal
      isApexBilaterallyCompleteTripartite_figureOneGraph).2 ⟨B'', hB, C'', hC, rfl⟩
  rwa [minTriangleTransversal_figureOneGraph_eq_five, hA2, bcEdgeCoverPenalty_def] at hle

/-- Non-vacuity witness on `figureOneGraph`: `bcResidualGraph figureOneGraph figureOneB
figureOneC ∅` admits `2` pairwise edge-disjoint matchings whose edge cardinalities sum to `5`. -/
theorem figureOne_bcResidualGraph_exists_two_matchings_five :
    ∃ M : Fin 2 → (bcResidualGraph figureOneGraph figureOneB figureOneC ∅).Subgraph,
      (∀ i, (M i).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
      ∑ i : Fin 2, #((M i).edgeSet.toFinite.toFinset) = 5 := by
  have hBC : Disjoint figureOneB figureOneC := by
    rw [figureOneB_def, figureOneC_def]
    decide
  have hres_bip := bcResidualGraph_isBipartiteWith figureOneGraph figureOneB figureOneC ∅ hBC
  exact (caiMaoCheng_exists_matchings_iff 2 5
    (bcResidualGraph figureOneGraph figureOneB figureOneC ∅) hres_bip).mpr
    figureOne_bcResidualGraph_penalty_ge_five

/-- Sharpness witness on `figureOneGraph`: at `(B'', C'') = ({3, 4, 5}, {6, 7, 8})`, the
bipartite edge-cover penalty for `p = 2` equals `5` (`1 + 2 * (4 + 4 - 3 - 3) = 5 < 6`). -/
theorem figureOne_bcResidualGraph_penalty_witness_five :
    ({3, 4, 5} : Finset (Fin 10)) ⊆ figureOneB ∧
      ({6, 7, 8} : Finset (Fin 10)) ⊆ figureOneC ∧
      bcEdgeCoverPenalty (bcResidualGraph figureOneGraph figureOneB figureOneC ∅) 2
          figureOneB figureOneC {3, 4, 5} {6, 7, 8} = 5 := by
  have hB : ({3, 4, 5} : Finset (Fin 10)) ⊆ figureOneB := by
    rw [figureOneB_def]
    decide
  have hC : ({6, 7, 8} : Finset (Fin 10)) ⊆ figureOneC := by
    rw [figureOneC_def]
    decide
  have hBC : Disjoint figureOneB figureOneC := by
    rw [figureOneB_def, figureOneC_def]
    decide
  have hres_bip := bcResidualGraph_isBipartiteWith figureOneGraph figureOneB figureOneC ∅ hBC
  have hcross : crossEdges figureOneGraph {3, 4, 5} {6, 7, 8} = {s(3, 8)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [sym2_mem_crossEdges_iff, figureOneGraph_adj]
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    revert u v
    rw [figureOneA_def, figureOneB_def, figureOneC_def, figureOneBCEdges_def]
    decide
  refine ⟨hB, hC, ?_⟩
  rw [bcEdgeCoverPenalty_eq_crossEdges 2 hres_bip hB hC,
    crossEdges_bcResidualGraph_empty_eq hB hC, hcross, figureOneB_def, figureOneC_def]
  decide

/-- Sharpness obstruction on `figureOneGraph`: `bcResidualGraph figureOneGraph figureOneB
figureOneC ∅` admits no `2` pairwise edge-disjoint matchings whose edge cardinalities sum to `6`,
witnessed by the Cai Mao Cheng violation at `(B'', C'') = ({3, 4, 5}, {6, 7, 8})`. -/
theorem figureOne_bcResidualGraph_not_exists_two_matchings_six :
    ¬ ∃ M : Fin 2 → (bcResidualGraph figureOneGraph figureOneB figureOneC ∅).Subgraph,
      (∀ i, (M i).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
      ∑ i : Fin 2, #((M i).edgeSet.toFinite.toFinset) = 6 := by
  have hBC : Disjoint figureOneB figureOneC := by
    rw [figureOneB_def, figureOneC_def]
    decide
  have hres_bip := bcResidualGraph_isBipartiteWith figureOneGraph figureOneB figureOneC ∅ hBC
  rw [caiMaoCheng_exists_matchings_iff 2 6
    (bcResidualGraph figureOneGraph figureOneB figureOneC ∅) hres_bip]
  push Not
  obtain ⟨hB, hC, hpen⟩ := figureOne_bcResidualGraph_penalty_witness_five
  rw [bcEdgeCoverPenalty_def] at hpen
  refine ⟨{3, 4, 5}, hB, {6, 7, 8}, hC, ?_⟩
  omega

end Witnesses

end Papers.arxiv_2307_08824
