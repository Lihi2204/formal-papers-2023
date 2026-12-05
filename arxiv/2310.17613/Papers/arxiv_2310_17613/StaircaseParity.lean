module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17613.StaircaseGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Euler Relation, Ferrers Subgraph Poset, Parity Pairs, and Two-Colour Separations

This module continues `Papers.«arxiv-2310.17613».StaircaseGraph` and formalizes under standard
Lean axioms:

1. **Vertex, edge, and $4$-cycle counts and the Euler relation**: genuine walk-cycle $4$-cycle
   enumeration `fourCycleFinset`, exact vertex/edge/$4$-cycle counts on `staircaseGraph`, the
   planar Euler relation $v + c_4 - e = 1$, counterexamples to the printed edge count
   $\ell(\ell + 1)$, and an explicit simple $6$-cycle witness on $\delta_4$.
2. **Subgraph poset and parity pairs**: Ferrers subgraph poset characterization, consecutive
   staircase pairs `IsConsecutiveStaircase`, odd/even positions `InOddPosition` / `InEvenPosition`,
   parity pairs `IsParityPair`, the three-way equivalence with main-diagonal odd hook counts via
   `Nat.Partition.selfConjugateEquivOddFinset`, and the sharp modulo-$4$ parity-pair vertex
   characterization with counterexamples to swapped residues.
3. **Two-colour separations and colour balance**: `oddLayerCells` / `evenLayerCells`, cardinalities
   `μCard` / `κCard`, summation formulas, `κCard_lt_μCard`, and `colorBalance`.

## Main declarations

- `Papers.«arxiv-2310.17613».fourCycleFinset`,
  `Papers.«arxiv-2310.17613».card_verts_staircaseGraph`,
  `Papers.«arxiv-2310.17613».card_edgeFinset_staircaseGraph`,
  `Papers.«arxiv-2310.17613».card_fourCycleFinset_staircaseGraph`,
  `Papers.«arxiv-2310.17613».euler_identity_staircaseGraph`,
  `Papers.«arxiv-2310.17613».exists_sixCycle_staircaseGraph_four`,
  `Papers.«arxiv-2310.17613».ferrersSubgraph_lt_iff_ofPartition_lt`,
  `Papers.«arxiv-2310.17613».IsConsecutiveStaircase`,
  `Papers.«arxiv-2310.17613».InOddPosition`,
  `Papers.«arxiv-2310.17613».InEvenPosition`,
  `Papers.«arxiv-2310.17613».IsParityPair`,
  `Papers.«arxiv-2310.17613».isConsecutiveStaircase_tfae`,
  `Papers.«arxiv-2310.17613».IsParityPair.even_card_iff_mod_four_eq_three`,
  `Papers.«arxiv-2310.17613».IsParityPair.odd_card_iff_mod_four_eq_one`,
  `Papers.«arxiv-2310.17613».oddLayerCells`,
  `Papers.«arxiv-2310.17613».evenLayerCells`,
  `Papers.«arxiv-2310.17613».μCard`,
  `Papers.«arxiv-2310.17613».κCard`,
  `Papers.«arxiv-2310.17613».colorBalance`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, lines 334–387 and
510–534):

- Section 2, Theorem 2.7, Corollary 2.8, Proposition 2.9, Definitions 2.10–2.12, Theorem 2.13, and
  Corollary 2.14 (lines 334–387):
  `fourCycleFinset`, `card_fourCycleFinset_eq_of_iso`, `card_verts_staircaseGraph`,
  `card_edgeFinset_staircaseGraph`, `card_edgeFinset_staircaseGraph_ne_mul_add_one`,
  `card_edgeFinset_staircaseGraph_three_ne_twelve`, `card_fourCycleFinset_staircaseGraph`,
  `card_edgeFinset_staircaseGraph_le_verts_add_fourCycles`, `euler_identity_staircaseGraph`,
  `exists_sixCycle_staircaseGraph_four`, `ferrersSubgraph_lt_iff_ofPartition_lt`,
  `ferrersSubgraph_lt_iff_card_parts_lt`, `ferrersSubgraph_le_iff_ofPartition_le`,
  `nonempty_partitionGraph_embedding_iff_card_parts_le`, `IsConsecutiveStaircase`,
  `isConsecutiveStaircase_iff_card_parts`, `InOddPosition`, `InEvenPosition`, `IsParityPair`,
  `isParityPair_staircasePartition_three_four`, `not_isParityPair_staircasePartition_four_five`,
  `isConsecutiveStaircase_tfae`, `isParityPair_staircasePartition_three_four_counterexample`,
  `isParityPair_staircasePartition_five_six_counterexample`,
  `IsParityPair.even_card_iff_mod_four_eq_three`, `IsParityPair.odd_card_iff_mod_four_eq_one`.
- Section 3, $2$-colour separations Eqs. (3.1)–(3.2), Propositions 3.4–3.5, and Remark 3.6
  (lines 510–534):
  `oddLayerCells`, `evenLayerCells`, `μCard`, `κCard`, `colorBalance`, `μCard_odd_eq_sum`,
  `κCard_odd_eq_sum`, `μCard_even_eq_sum`, `κCard_even_eq_sum`, `μCard_two_mul_add_one`,
  `κCard_two_mul_add_one`, `μCard_two_mul`, `κCard_two_mul`, `κCard_lt_μCard`,
  `colorBalance_pos`, `colorBalance_eq_div`, `colorBalance_eq_natCeil_half`,
  `colorBalance_le_natCeil_half`, `IsParityPair.colorBalance_eq`,
  `colorBalance_eq_card_selfConjugateOddFinset`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2310_17613

/-! ### 1. 4-Cycles, Vertex/Edge/4-Cycle Counts, and Euler Identity -/

/-- The finite set of unoriented $4$-cycles (represented as their $4$-element edge sets) of a finite
simple graph `G`. -/
noncomputable def fourCycleFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun E ↦
    ∃ u : V, ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 4 ∧ w.edges.toFinset = E

/-- Definitional formula for `fourCycleFinset`. -/
theorem fourCycleFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    fourCycleFinset G =
      @Finset.filter (Finset (Sym2 V))
        (fun E ↦ ∃ u : V, ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 4 ∧ w.edges.toFinset = E)
        (Classical.decPred _) Finset.univ := by
  classical
  ext E
  simp [fourCycleFinset]

/-- Membership characterization for `fourCycleFinset`. -/
@[simp, grind =]
theorem mem_fourCycleFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} :
    E ∈ fourCycleFinset G ↔
      ∃ u : V, ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 4 ∧ w.edges.toFinset = E := by
  classical
  simp [fourCycleFinset]

/-- Graph isomorphism preserves the cardinality of `fourCycleFinset`. -/
theorem card_fourCycleFinset_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (fourCycleFinset G).card = (fourCycleFinset H).card := by
  refine Finset.card_nbij (fun E ↦ E.image (Sym2.map e))
    (fun E hE ↦ ?_) (fun E₁ _ E₂ _ heq ↦ ?_) (fun F hF ↦ ?_)
  · rcases mem_fourCycleFinset_iff.mp hE with ⟨u, w, hcyc, hlen, rfl⟩
    rw [Finset.mem_coe, mem_fourCycleFinset_iff]
    refine ⟨e u, w.map e.toHom, hcyc.map e.injective, by simpa using hlen, ?_⟩
    rw [SimpleGraph.Walk.edges_map]
    ext x
    simp
  · exact Finset.image_injective (Sym2.map.injective e.injective) heq
  · rcases mem_fourCycleFinset_iff.mp hF with ⟨u', w', hcyc', hlen', rfl⟩
    refine ⟨(w'.map e.symm.toHom).edges.toFinset, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_fourCycleFinset_iff]
      exact ⟨e.symm u', w'.map e.symm.toHom, hcyc'.map e.symm.injective, by simpa using hlen', rfl⟩
    · ext x
      simp only [SimpleGraph.Walk.edges_map, List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        convert hz using 1
        induction z using Sym2.ind with
        | _ a b => simp
      · intro hx
        refine ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, ?_⟩
        induction x using Sym2.ind with
        | _ a b => simp

/-- Exact vertex count of `staircaseGraph ℓ`: `|V| = triangularNumber ℓ`. -/
theorem card_verts_staircaseGraph (ℓ : ℕ) :
    Fintype.card (YoungDiagram.staircase ℓ) = triangularNumber ℓ := by
  rw [card_cells_youngDiagram, YoungDiagram.card_staircase, triangularNumber_def]

/-- Exact edge count of `staircaseGraph ℓ`: `|E| = ℓ * (ℓ - 1)` for all `ℓ`. -/
theorem card_edgeFinset_staircaseGraph (ℓ : ℕ) :
    (staircaseGraph ℓ).edgeFinset.card = ℓ * (ℓ - 1) := by
  rw [← biUnion_interLayerEdges_eq_edgeFinset, Finset.card_biUnion
    (fun i _ j _ hij ↦ disjoint_interLayerEdges hij)]
  rcases ℓ with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    have hcongr : ∑ i ∈ Finset.Icc 1 m, (interLayerEdges (m + 1) i).card =
        ∑ i ∈ Finset.Icc 1 m, 2 * (m + 1 - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact card_interLayerEdges_staircaseGraph hi.1 (by omega)
    rw [hcongr]
    clear hcongr
    have hrev : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, 2 * (n + 1 - i) =
        ∑ k ∈ Finset.range n, 2 * (k + 1) := fun n ↦ by
      refine Finset.sum_nbij (fun i ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun k hk ↦ ?_) (fun i hi ↦ ?_)
      · rw [Finset.mem_Icc] at hi
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
        dsimp only at h
        omega
      · rw [Finset.coe_range, Set.mem_Iio] at hk
        refine ⟨n - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only
        omega
      · rw [Finset.mem_Icc] at hi
        omega
    rw [hrev m]
    clear hrev
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Counterexample to the edge-count formula `ℓ(ℓ + 1)` for every `ℓ ≥ 1`. -/
theorem card_edgeFinset_staircaseGraph_ne_mul_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (staircaseGraph ℓ).edgeFinset.card ≠ ℓ * (ℓ + 1) := by
  rw [card_edgeFinset_staircaseGraph]
  intro heq
  have hlt : ℓ * (ℓ - 1) < ℓ * (ℓ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- Concrete counterexample at `ℓ = 3` (`λ = (3, 2, 1)`): `staircaseGraph 3` has `6` edges, not
`3 * (3 + 1) = 12`. -/
theorem card_edgeFinset_staircaseGraph_three_ne_twelve :
    (staircaseGraph 3).edgeFinset.card = 6 ∧ (staircaseGraph 3).edgeFinset.card ≠ 3 * (3 + 1) :=
  ⟨by rw [card_edgeFinset_staircaseGraph], card_edgeFinset_staircaseGraph_ne_mul_add_one (by omega)⟩

/-- Unit-square edge set at top-left cell `(a, b)` with `a + b + 2 < ℓ` in `staircaseGraph ℓ`. -/
private def unitSquareEdges {ℓ a b : ℕ} (hab : a + b + 2 < ℓ) :
    Finset (Sym2 (YoungDiagram.staircase ℓ)) :=
  let v00 : YoungDiagram.staircase ℓ := ⟨(a, b), mem_staircase_iff.mpr (by omega)⟩
  let v10 : YoungDiagram.staircase ℓ := ⟨(a + 1, b), mem_staircase_iff.mpr (by omega)⟩
  let v11 : YoungDiagram.staircase ℓ := ⟨(a + 1, b + 1), mem_staircase_iff.mpr (by omega)⟩
  let v01 : YoungDiagram.staircase ℓ := ⟨(a, b + 1), mem_staircase_iff.mpr (by omega)⟩
  {s(v00, v10), s(v10, v11), s(v11, v01), s(v01, v00)}

/-- Every `unitSquareEdges hab` is a genuine $4$-cycle in `fourCycleFinset (staircaseGraph ℓ)`. -/
private lemma unitSquareEdges_mem_fourCycleFinset {ℓ a b : ℕ} (hab : a + b + 2 < ℓ) :
    unitSquareEdges hab ∈ fourCycleFinset (staircaseGraph ℓ) := by
  let v00 : YoungDiagram.staircase ℓ := ⟨(a, b), mem_staircase_iff.mpr (by omega)⟩
  let v10 : YoungDiagram.staircase ℓ := ⟨(a + 1, b), mem_staircase_iff.mpr (by omega)⟩
  let v11 : YoungDiagram.staircase ℓ := ⟨(a + 1, b + 1), mem_staircase_iff.mpr (by omega)⟩
  let v01 : YoungDiagram.staircase ℓ := ⟨(a, b + 1), mem_staircase_iff.mpr (by omega)⟩
  have h01 : (staircaseGraph ℓ).Adj v00 v10 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have h12 : (staircaseGraph ℓ).Adj v10 v11 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  have h23 : (staircaseGraph ℓ).Adj v11 v01 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inl ⟨rfl, Or.inr rfl⟩
  have h30 : (staircaseGraph ℓ).Adj v01 v00 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inr ⟨rfl, Or.inr rfl⟩
  let w : (staircaseGraph ℓ).Walk v00 v00 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  rw [mem_fourCycleFinset_iff]
  refine ⟨v00, w, ?_, rfl, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or, true_and, Subtype.ext_iff, Prod.mk.injEq,
        v00, v10, v11, v01]
      omega
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, Subtype.ext_iff, Prod.mk.injEq,
        v00, v10, v11, v01]
      omega
  · simp [w, unitSquareEdges, v00, v10, v11, v01]

/-- Set/Finset equality helper for the $8$ cyclic/dihedral orientations of a unit square. -/
private lemma fourCycle_unitSquare_perm (a b : ℕ) {w₀ w₁ w₂ w₃ : ℕ × ℕ}
    (hc :
      (w₀ = (a, b) ∧ w₁ = (a + 1, b) ∧ w₂ = (a + 1, b + 1) ∧ w₃ = (a, b + 1)) ∨
      (w₀ = (a + 1, b) ∧ w₁ = (a, b) ∧ w₂ = (a, b + 1) ∧ w₃ = (a + 1, b + 1)) ∨
      (w₀ = (a, b + 1) ∧ w₁ = (a + 1, b + 1) ∧ w₂ = (a + 1, b) ∧ w₃ = (a, b)) ∨
      (w₀ = (a + 1, b + 1) ∧ w₁ = (a, b + 1) ∧ w₂ = (a, b) ∧ w₃ = (a + 1, b)) ∨
      (w₀ = (a, b) ∧ w₁ = (a, b + 1) ∧ w₂ = (a + 1, b + 1) ∧ w₃ = (a + 1, b)) ∨
      (w₀ = (a, b + 1) ∧ w₁ = (a, b) ∧ w₂ = (a + 1, b) ∧ w₃ = (a + 1, b + 1)) ∨
      (w₀ = (a + 1, b) ∧ w₁ = (a + 1, b + 1) ∧ w₂ = (a, b + 1) ∧ w₃ = (a, b)) ∨
      (w₀ = (a + 1, b + 1) ∧ w₁ = (a + 1, b) ∧ w₂ = (a, b) ∧ w₃ = (a, b + 1))) :
    ({w₀, w₁, w₂, w₃} : Set (ℕ × ℕ)) = {(a, b), (a + 1, b), (a + 1, b + 1), (a, b + 1)} ∧
      ({s(w₀, w₁), s(w₁, w₂), s(w₂, w₃), s(w₃, w₀)} : Finset (Sym2 (ℕ × ℕ))) =
        {s((a, b), (a + 1, b)), s((a + 1, b), (a + 1, b + 1)),
          s((a + 1, b + 1), (a, b + 1)), s((a, b + 1), (a, b))} := by
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show s((a + 1, b), (a, b)) = s((a, b), (a + 1, b)) from Sym2.eq_swap,
      show s((a, b), (a, b + 1)) = s((a, b + 1), (a, b)) from Sym2.eq_swap,
      show s((a, b + 1), (a + 1, b + 1)) = s((a + 1, b + 1), (a, b + 1)) from Sym2.eq_swap,
      show s((a + 1, b + 1), (a + 1, b)) = s((a + 1, b), (a + 1, b + 1)) from Sym2.eq_swap]
    tauto
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show s((a, b + 1), (a + 1, b + 1)) = s((a + 1, b + 1), (a, b + 1)) from Sym2.eq_swap,
      show s((a + 1, b + 1), (a + 1, b)) = s((a + 1, b), (a + 1, b + 1)) from Sym2.eq_swap,
      show s((a + 1, b), (a, b)) = s((a, b), (a + 1, b)) from Sym2.eq_swap,
      show s((a, b), (a, b + 1)) = s((a, b + 1), (a, b)) from Sym2.eq_swap]
    tauto
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show s((a, b), (a, b + 1)) = s((a, b + 1), (a, b)) from Sym2.eq_swap,
      show s((a, b + 1), (a + 1, b + 1)) = s((a + 1, b + 1), (a, b + 1)) from Sym2.eq_swap,
      show s((a + 1, b + 1), (a + 1, b)) = s((a + 1, b), (a + 1, b + 1)) from Sym2.eq_swap,
      show s((a + 1, b), (a, b)) = s((a, b), (a + 1, b)) from Sym2.eq_swap]
    tauto
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, ?_⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show s((a + 1, b + 1), (a + 1, b)) = s((a + 1, b), (a + 1, b + 1)) from Sym2.eq_swap,
      show s((a + 1, b), (a, b)) = s((a, b), (a + 1, b)) from Sym2.eq_swap,
      show s((a, b), (a, b + 1)) = s((a, b + 1), (a, b)) from Sym2.eq_swap,
      show s((a, b + 1), (a + 1, b + 1)) = s((a + 1, b + 1), (a, b + 1)) from Sym2.eq_swap]
    tauto

/-- Any $4$-cycle in `natGridGraph` has edge set `{s(v00, v10), s(v10, v11), s(v11, v01),
s(v01, v00)}` around a unique top-left lattice point `(a, b)` visited by the cycle. -/
private lemma fourCycle_natGridGraph_eq_unitSquare {u₀ u₁ u₂ u₃ : ℕ × ℕ}
    (h01 : natGridGraph.Adj u₀ u₁) (h12 : natGridGraph.Adj u₁ u₂)
    (h23 : natGridGraph.Adj u₂ u₃) (h30 : natGridGraph.Adj u₃ u₀)
    (hne02 : u₀ ≠ u₂) (hne13 : u₁ ≠ u₃) :
    let a := min (min u₀.1 u₁.1) (min u₂.1 u₃.1)
    let b := min (min u₀.2 u₁.2) (min u₂.2 u₃.2)
    ({u₀, u₁, u₂, u₃} : Set (ℕ × ℕ)) = {(a, b), (a + 1, b), (a + 1, b + 1), (a, b + 1)} ∧
      ({s(u₀, u₁), s(u₁, u₂), s(u₂, u₃), s(u₃, u₀)} : Finset (Sym2 (ℕ × ℕ))) =
        {s((a, b), (a + 1, b)), s((a + 1, b), (a + 1, b + 1)),
          s((a + 1, b + 1), (a, b + 1)), s((a, b + 1), (a, b))} := by
  rw [natGridGraph_adj_iff_step] at h01 h12 h23 h30
  have hpar : u₀.1 + u₂.1 = u₁.1 + u₃.1 ∧ u₀.2 + u₂.2 = u₁.2 + u₃.2 ∧
      ((u₀.2 = u₁.2 ∧ u₁.1 = u₂.1 ∧ u₂.2 = u₃.2 ∧ u₃.1 = u₀.1) ∨
        (u₀.1 = u₁.1 ∧ u₁.2 = u₂.2 ∧ u₂.1 = u₃.1 ∧ u₃.2 = u₀.2)) := by
    rcases h01 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
      rcases h12 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
      rcases h23 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
      rcases h30 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
      first
      | (exfalso; apply hne02; ext <;> omega)
      | (exfalso; apply hne13; ext <;> omega)
      | omega
  dsimp only
  set a := min (min u₀.1 u₁.1) (min u₂.1 u₃.1)
  set b := min (min u₀.2 u₁.2) (min u₂.2 u₃.2)
  have hcases :
      (u₀ = (a, b) ∧ u₁ = (a + 1, b) ∧ u₂ = (a + 1, b + 1) ∧ u₃ = (a, b + 1)) ∨
      (u₀ = (a + 1, b) ∧ u₁ = (a, b) ∧ u₂ = (a, b + 1) ∧ u₃ = (a + 1, b + 1)) ∨
      (u₀ = (a, b + 1) ∧ u₁ = (a + 1, b + 1) ∧ u₂ = (a + 1, b) ∧ u₃ = (a, b)) ∨
      (u₀ = (a + 1, b + 1) ∧ u₁ = (a, b + 1) ∧ u₂ = (a, b) ∧ u₃ = (a + 1, b)) ∨
      (u₀ = (a, b) ∧ u₁ = (a, b + 1) ∧ u₂ = (a + 1, b + 1) ∧ u₃ = (a + 1, b)) ∨
      (u₀ = (a, b + 1) ∧ u₁ = (a, b) ∧ u₂ = (a + 1, b) ∧ u₃ = (a + 1, b + 1)) ∨
      (u₀ = (a + 1, b) ∧ u₁ = (a + 1, b + 1) ∧ u₂ = (a, b + 1) ∧ u₃ = (a, b)) ∨
      (u₀ = (a + 1, b + 1) ∧ u₁ = (a + 1, b) ∧ u₂ = (a, b) ∧ u₃ = (a, b + 1)) := by
    rcases hpar with ⟨hx, hy, ⟨h01y, h12x, h23y, h30x⟩ | ⟨h01x, h12y, h23x, h30y⟩⟩
    · have h01s : u₀.1 + 1 = u₁.1 ∨ u₁.1 + 1 = u₀.1 := by
        rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; omega]
      have h12s : u₁.2 + 1 = u₂.2 ∨ u₂.2 + 1 = u₁.2 := by
        rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> [omega; exact h]
      rcases h01s with h01s | h01s <;> rcases h12s with h12s | h12s
      · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
      · right; right; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
      · right; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
      · right; right; right; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
    · have h01s : u₀.2 + 1 = u₁.2 ∨ u₁.2 + 1 = u₀.2 := by
        rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have h12s : u₁.1 + 1 = u₂.1 ∨ u₂.1 + 1 = u₁.1 := by
        rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; omega]
      rcases h01s with h01s | h01s <;> rcases h12s with h12s | h12s
      · right; right; right; right; left
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
      · right; right; right; right; right; right; left
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
      · right; right; right; right; right; left
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
      · right; right; right; right; right; right; right
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp [a, b] <;> omega
  exact fourCycle_unitSquare_perm a b hcases

/-- Exact $4$-cycle count of `staircaseGraph ℓ`: `|C_4| = (ℓ - 1).choose 2` (which equals
`triangularNumber (ℓ - 2)` for all `ℓ`, and `(ℓ - 1) * (ℓ - 2) / 2`). -/
theorem card_fourCycleFinset_staircaseGraph (ℓ : ℕ) :
    (fourCycleFinset (staircaseGraph ℓ)).card = (ℓ - 1).choose 2 := by
  have htri : (ℓ - 1).choose 2 = (YoungDiagram.staircase (ℓ - 2)).cells.card := by
    rcases ℓ with _ | _ | k
    · simp
    · simp
    · rw [Nat.add_sub_cancel, ← YoungDiagram.card_staircase k]; rfl
  rw [htri]
  let fstMin : Sym2 (YoungDiagram.staircase ℓ) → ℕ :=
    Sym2.lift ⟨fun x y ↦ min x.1.1 y.1.1, fun x y ↦ min_comm _ _⟩
  let sndMin : Sym2 (YoungDiagram.staircase ℓ) → ℕ :=
    Sym2.lift ⟨fun x y ↦ min x.1.2 y.1.2, fun x y ↦ min_comm _ _⟩
  let cornerFn : Finset (Sym2 (YoungDiagram.staircase ℓ)) → ℕ × ℕ := fun E ↦
    if h : E.Nonempty then ((E.image fstMin).min' (h.image _), (E.image sndMin).min' (h.image _))
    else (0, 0)
  have hcorner_eq : ∀ {v00 v10 v11 v01 : YoungDiagram.staircase ℓ} {a b : ℕ}
      (E : Finset (Sym2 (YoungDiagram.staircase ℓ))),
      v00.1 = (a, b) → v10.1 = (a + 1, b) → v11.1 = (a + 1, b + 1) → v01.1 = (a, b + 1) →
      E = {s(v00, v10), s(v10, v11), s(v11, v01), s(v01, v00)} →
      cornerFn E = (a, b) := by
    intro v00 v10 v11 v01 a b E h00 h10 h11 h01 rfl
    have hne : ({s(v00, v10), s(v10, v11), s(v11, v01), s(v01, v00)} :
        Finset (Sym2 (YoungDiagram.staircase ℓ))).Nonempty := by simp
    dsimp only [cornerFn]
    rw [dite_eq_left hne]
    have h1 : ({s(v00, v10), s(v10, v11), s(v11, v01), s(v01, v00)} :
        Finset (Sym2 (YoungDiagram.staircase ℓ))).image fstMin = {a, a + 1} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, fstMin]
      constructor
      · rintro ⟨e, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [h00, h10, h11, h01]
      · rintro (rfl | rfl)
        · exact ⟨s(v00, v10), Or.inl rfl, by simp [h00, h10]⟩
        · exact ⟨s(v10, v11), Or.inr (Or.inl rfl), by simp [h10, h11]⟩
    have h2 : ({s(v00, v10), s(v10, v11), s(v11, v01), s(v01, v00)} :
        Finset (Sym2 (YoungDiagram.staircase ℓ))).image sndMin = {b, b + 1} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, sndMin]
      constructor
      · rintro ⟨e, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [h00, h10, h11, h01]
      · rintro (rfl | rfl)
        · exact ⟨s(v00, v10), Or.inl rfl, by simp [h00, h10]⟩
        · exact ⟨s(v11, v01), Or.inr (Or.inr (Or.inl rfl)), by simp [h11, h01]⟩
    have hmin1 : ({a, a + 1} : Finset ℕ).min' (by simp) = a := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · exact Finset.le_min' _ _ _ fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          omega
    have hmin2 : ({b, b + 1} : Finset ℕ).min' (by simp) = b := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · exact Finset.le_min' _ _ _ fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          omega
    simp_rw [h1, h2, hmin1, hmin2]
  refine Finset.card_nbij' cornerFn
    (fun p ↦ if hp : p.1 + p.2 + 2 < ℓ then unitSquareEdges hp else ∅)
    (fun E hE ↦ ?_) (fun p hp ↦ ?_) (fun E hE ↦ ?_) (fun p hp ↦ ?_)
  · rcases mem_fourCycleFinset_iff.mp hE with ⟨v₀, w, hcyc, hlen, rfl⟩
    match w with
    | .cons (v := v₁) h01 (.cons (v := v₂) h12 (.cons (v := v₃) h23 (.cons h30 .nil))) =>
      have hsup := hcyc.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsup
      have hne02 : v₀.1 ≠ v₂.1 := fun h ↦ hsup.2.1.2 (Subtype.ext h.symm)
      have hne13 : v₁.1 ≠ v₃.1 := fun h ↦ hsup.1.2.1 (Subtype.ext h)
      obtain ⟨hverts, hedges⟩ := fourCycle_natGridGraph_eq_unitSquare h01 h12 h23 h30 hne02 hne13
      set a := min (min v₀.1.1 v₁.1.1) (min v₂.1.1 v₃.1.1)
      set b := min (min v₀.1.2 v₁.1.2) (min v₂.1.2 v₃.1.2)
      have h11_mem : (a + 1, b + 1) ∈ ({v₀.1, v₁.1, v₂.1, v₃.1} : Set (ℕ × ℕ)) := by
        rw [hverts]; simp
      have hab : a + b + 2 < ℓ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h11_mem
        rcases h11_mem with h | h | h | h
        · have hv : v₀.1.1 + v₀.1.2 < ℓ := mem_staircase_iff.mp v₀.2
          have h' : v₀.1 = (a + 1, b + 1) := h.symm
          change (v₀.1).1 + (v₀.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
        · have hv : v₁.1.1 + v₁.1.2 < ℓ := mem_staircase_iff.mp v₁.2
          have h' : v₁.1 = (a + 1, b + 1) := h.symm
          change (v₁.1).1 + (v₁.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
        · have hv : v₂.1.1 + v₂.1.2 < ℓ := mem_staircase_iff.mp v₂.2
          have h' : v₂.1 = (a + 1, b + 1) := h.symm
          change (v₂.1).1 + (v₂.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
        · have hv : v₃.1.1 + v₃.1.2 < ℓ := mem_staircase_iff.mp v₃.2
          have h' : v₃.1 = (a + 1, b + 1) := h.symm
          change (v₃.1).1 + (v₃.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
      let u00 : YoungDiagram.staircase ℓ := ⟨(a, b), mem_staircase_iff.mpr (by omega)⟩
      let u10 : YoungDiagram.staircase ℓ := ⟨(a + 1, b), mem_staircase_iff.mpr (by omega)⟩
      let u11 : YoungDiagram.staircase ℓ := ⟨(a + 1, b + 1), mem_staircase_iff.mpr (by omega)⟩
      let u01 : YoungDiagram.staircase ℓ := ⟨(a, b + 1), mem_staircase_iff.mpr (by omega)⟩
      have hEeq : ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} :
          Finset (Sym2 (YoungDiagram.staircase ℓ))) =
          {s(u00, u10), s(u10, u11), s(u11, u01), s(u01, u00)} :=
        Finset.image_injective (Sym2.map.injective Subtype.val_injective)
          (by simpa using hedges)
      have hcval : cornerFn ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} :
          Finset (Sym2 (YoungDiagram.staircase ℓ))) = (a, b) :=
        hcorner_eq _ rfl rfl rfl rfl hEeq
      have hlist :
          (SimpleGraph.Walk.cons h01
            (.cons h12 (.cons h23 (.cons h30 .nil)))).edges.toFinset =
            {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} := by
        ext e; simp
      rw [hlist, hcval, Finset.mem_coe, YoungDiagram.mem_cells, mem_staircase_iff]
      omega
  · rw [Finset.mem_coe, YoungDiagram.mem_cells, mem_staircase_iff] at hp
    have hab : p.1 + p.2 + 2 < ℓ := by omega
    dsimp only
    rw [dite_eq_left hab, Finset.mem_coe]
    exact unitSquareEdges_mem_fourCycleFinset hab
  · rcases mem_fourCycleFinset_iff.mp hE with ⟨v₀, w, hcyc, hlen, rfl⟩
    match w with
    | .cons (v := v₁) h01 (.cons (v := v₂) h12 (.cons (v := v₃) h23 (.cons h30 .nil))) =>
      have hsup := hcyc.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsup
      have hne02 : v₀.1 ≠ v₂.1 := fun h ↦ hsup.2.1.2 (Subtype.ext h.symm)
      have hne13 : v₁.1 ≠ v₃.1 := fun h ↦ hsup.1.2.1 (Subtype.ext h)
      obtain ⟨hverts, hedges⟩ := fourCycle_natGridGraph_eq_unitSquare h01 h12 h23 h30 hne02 hne13
      set a := min (min v₀.1.1 v₁.1.1) (min v₂.1.1 v₃.1.1)
      set b := min (min v₀.1.2 v₁.1.2) (min v₂.1.2 v₃.1.2)
      have h11_mem : (a + 1, b + 1) ∈ ({v₀.1, v₁.1, v₂.1, v₃.1} : Set (ℕ × ℕ)) := by
        rw [hverts]; simp
      have hab : a + b + 2 < ℓ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h11_mem
        rcases h11_mem with h | h | h | h
        · have hv : v₀.1.1 + v₀.1.2 < ℓ := mem_staircase_iff.mp v₀.2
          have h' : v₀.1 = (a + 1, b + 1) := h.symm
          change (v₀.1).1 + (v₀.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
        · have hv : v₁.1.1 + v₁.1.2 < ℓ := mem_staircase_iff.mp v₁.2
          have h' : v₁.1 = (a + 1, b + 1) := h.symm
          change (v₁.1).1 + (v₁.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
        · have hv : v₂.1.1 + v₂.1.2 < ℓ := mem_staircase_iff.mp v₂.2
          have h' : v₂.1 = (a + 1, b + 1) := h.symm
          change (v₂.1).1 + (v₂.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
        · have hv : v₃.1.1 + v₃.1.2 < ℓ := mem_staircase_iff.mp v₃.2
          have h' : v₃.1 = (a + 1, b + 1) := h.symm
          change (v₃.1).1 + (v₃.1).2 < ℓ at hv
          rw [h'] at hv; dsimp only at hv; omega
      let u00 : YoungDiagram.staircase ℓ := ⟨(a, b), mem_staircase_iff.mpr (by omega)⟩
      let u10 : YoungDiagram.staircase ℓ := ⟨(a + 1, b), mem_staircase_iff.mpr (by omega)⟩
      let u11 : YoungDiagram.staircase ℓ := ⟨(a + 1, b + 1), mem_staircase_iff.mpr (by omega)⟩
      let u01 : YoungDiagram.staircase ℓ := ⟨(a, b + 1), mem_staircase_iff.mpr (by omega)⟩
      have hEeq : ({s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} :
          Finset (Sym2 (YoungDiagram.staircase ℓ))) =
          {s(u00, u10), s(u10, u11), s(u11, u01), s(u01, u00)} :=
        Finset.image_injective (Sym2.map.injective Subtype.val_injective)
          (by simpa using hedges)
      have hlist :
          (SimpleGraph.Walk.cons h01
            (.cons h12 (.cons h23 (.cons h30 .nil)))).edges.toFinset =
            {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} := by
        ext e; simp
      rw [hlist, hcorner_eq _ rfl rfl rfl rfl hEeq]
      dsimp only
      rw [dite_eq_left hab]
      exact hEeq.symm
  · rw [Finset.mem_coe, YoungDiagram.mem_cells, mem_staircase_iff] at hp
    have hab : p.1 + p.2 + 2 < ℓ := by omega
    dsimp only
    rw [dite_eq_left hab]
    have hres := hcorner_eq (unitSquareEdges hab) rfl rfl rfl rfl rfl
    simpa [Prod.ext_iff] using hres

/-- For `1 ≤ ℓ`, the edge count of `staircaseGraph ℓ` never exceeds its vertex count plus its
$4$-cycle count. -/
theorem card_edgeFinset_staircaseGraph_le_verts_add_fourCycles {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (staircaseGraph ℓ).edgeFinset.card ≤
      Fintype.card (YoungDiagram.staircase ℓ) + (fourCycleFinset (staircaseGraph ℓ)).card := by
  rw [card_edgeFinset_staircaseGraph, card_verts_staircaseGraph,
    card_fourCycleFinset_staircaseGraph]
  rcases ℓ with _ | _ | k
  · omega
  · simp
  · rw [show k + 1 + 1 - 1 = k + 1 by omega, ← triangularNumber_def]
    have h1 := two_mul_triangularNumber (k + 2)
    have h2 := two_mul_triangularNumber k
    nlinarith

/-- Planar Euler relation for `staircaseGraph ℓ` (`1 ≤ ℓ`):
`|V| + |C_4| - |E| = 1`. -/
theorem euler_identity_staircaseGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Fintype.card (YoungDiagram.staircase ℓ) : ℤ) +
        (fourCycleFinset (staircaseGraph ℓ)).card -
        (staircaseGraph ℓ).edgeFinset.card = 1 := by
  rw [card_verts_staircaseGraph, card_fourCycleFinset_staircaseGraph,
    card_edgeFinset_staircaseGraph]
  rcases ℓ with _ | _ | k
  · omega
  · simp
  · rw [show k + 1 + 1 - 1 = k + 1 by omega, ← triangularNumber_def]
    have h1 := two_mul_triangularNumber (k + 2)
    have h2 := two_mul_triangularNumber k
    zify [h1, h2]
    nlinarith

/-- Explicit simple $6$-cycle witness in `staircaseGraph 4` (`B_{4,3,2,1}`), showing that `B_λ`
contains simple cycles strictly longer than $4$ for `ℓ ≥ 4` (bounding the two adjacent unit squares
`(0,0)-(2,1)`). -/
theorem exists_sixCycle_staircaseGraph_four :
    ∃ u : YoungDiagram.staircase 4, ∃ w : (staircaseGraph 4).Walk u u,
      w.IsCycle ∧ w.length = 6 := by
  let v00 : YoungDiagram.staircase 4 := ⟨(0, 0), mem_staircase_iff.mpr (by omega)⟩
  let v10 : YoungDiagram.staircase 4 := ⟨(1, 0), mem_staircase_iff.mpr (by omega)⟩
  let v20 : YoungDiagram.staircase 4 := ⟨(2, 0), mem_staircase_iff.mpr (by omega)⟩
  let v21 : YoungDiagram.staircase 4 := ⟨(2, 1), mem_staircase_iff.mpr (by omega)⟩
  let v11 : YoungDiagram.staircase 4 := ⟨(1, 1), mem_staircase_iff.mpr (by omega)⟩
  let v01 : YoungDiagram.staircase 4 := ⟨(0, 1), mem_staircase_iff.mpr (by omega)⟩
  have h1 : (staircaseGraph 4).Adj v00 v10 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have h2 : (staircaseGraph 4).Adj v10 v20 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have h3 : (staircaseGraph 4).Adj v20 v21 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  have h4 : (staircaseGraph 4).Adj v21 v11 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inl ⟨rfl, Or.inr rfl⟩
  have h5 : (staircaseGraph 4).Adj v11 v01 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inl ⟨rfl, Or.inr rfl⟩
  have h6 : (staircaseGraph 4).Adj v01 v00 := by
    rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    exact Or.inr ⟨rfl, Or.inr rfl⟩
  let w : (staircaseGraph 4).Walk v00 v00 :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil)))))
  refine ⟨v00, w, ?_, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, true_and, Subtype.ext_iff]
    decide
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Sym2.eq_iff, Subtype.ext_iff]
    decide

/-! ### 2. Subgraph Poset, Consecutive Staircases, and Parity Pairs -/

/-- Subgraph poset strict inclusion for staircase partitions via `ferrersSubgraph`. -/
theorem ferrersSubgraph_lt_iff_ofPartition_lt {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} :
    ferrersSubgraph (YoungDiagram.ofPartition p₁) <
      ferrersSubgraph (YoungDiagram.ofPartition p₂) ↔
      YoungDiagram.ofPartition p₁ < YoungDiagram.ofPartition p₂ :=
  ferrersSubgraph_lt_iff

/-- Containment of staircase Young diagrams corresponds to comparison of indices. -/
@[scoped simp, scoped grind =]
theorem staircase_le_staircase_iff {r₁ r₂ : ℕ} :
    YoungDiagram.staircase r₁ ≤ YoungDiagram.staircase r₂ ↔ r₁ ≤ r₂ := by
  constructor
  · intro h
    by_contra! hlt
    have hmem : (r₂, 0) ∈ YoungDiagram.staircase r₁ := mem_staircase_iff.mpr (by omega)
    have hmem2 : (r₂, 0) ∈ YoungDiagram.staircase r₂ := h hmem
    rw [mem_staircase_iff] at hmem2
    omega
  · intro h c hc
    have hsum := mem_staircase_iff.mp hc
    exact mem_staircase_iff.mpr (by omega)

/-- Strict containment of staircase Young diagrams corresponds to strict comparison of indices. -/
@[scoped simp, scoped grind =]
theorem staircase_lt_staircase_iff {r₁ r₂ : ℕ} :
    YoungDiagram.staircase r₁ < YoungDiagram.staircase r₂ ↔ r₁ < r₂ := by
  rw [lt_iff_le_not_ge, staircase_le_staircase_iff, staircase_le_staircase_iff]
  omega

/-- For staircase partitions `p₁, p₂`, strict inclusion of `ferrersSubgraph` holds iff
`p₁.parts.card < p₂.parts.card`. -/
theorem ferrersSubgraph_lt_iff_card_parts_lt {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (hp₁ : IsStaircase p₁) (hp₂ : IsStaircase p₂) :
    ferrersSubgraph (YoungDiagram.ofPartition p₁) <
      ferrersSubgraph (YoungDiagram.ofPartition p₂) ↔
      p₁.parts.card < p₂.parts.card := by
  rw [ferrersSubgraph_lt_iff, hp₁.eq_staircase_of_card_parts.2.1,
    hp₂.eq_staircase_of_card_parts.2.1, staircase_lt_staircase_iff]

/-- Weak inclusion of `ferrersSubgraph` for partitions. -/
theorem ferrersSubgraph_le_iff_ofPartition_le {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} :
    ferrersSubgraph (YoungDiagram.ofPartition p₁) ≤
      ferrersSubgraph (YoungDiagram.ofPartition p₂) ↔
      YoungDiagram.ofPartition p₁ ≤ YoungDiagram.ofPartition p₂ :=
  ferrersSubgraph_le_iff

/-- For staircase partitions `p₁, p₂`, `partitionGraph p₁` embeds into `partitionGraph p₂` as an
induced subgraph (`partitionGraph p₁ ↪g partitionGraph p₂`) iff `p₁.parts.card ≤ p₂.parts.card`. -/
theorem nonempty_partitionGraph_embedding_iff_card_parts_le {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} (hp₁ : IsStaircase p₁) (hp₂ : IsStaircase p₂) :
    Nonempty (partitionGraph p₁ ↪g partitionGraph p₂) ↔ p₁.parts.card ≤ p₂.parts.card := by
  constructor
  · rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    rw [card_cells_youngDiagram, card_cells_youngDiagram, YoungDiagram.card_ofPartition,
      YoungDiagram.card_ofPartition, hp₁.eq_staircase_of_card_parts.2.2,
      hp₂.eq_staircase_of_card_parts.2.2] at hcard
    exact strictMono_triangularNumber.le_iff_le.mp hcard
  · intro hle
    have hsub : YoungDiagram.ofPartition p₁ ≤ YoungDiagram.ofPartition p₂ := by
      rw [hp₁.eq_staircase_of_card_parts.2.1, hp₂.eq_staircase_of_card_parts.2.1,
        staircase_le_staircase_iff]
      exact hle
    exact ⟨{
      toFun := fun c ↦ ⟨c.1, hsub c.2⟩
      inj' := fun a b h ↦ Subtype.ext (congrArg (fun x : YoungDiagram.ofPartition p₂ ↦ x.1) h)
      map_rel_iff' := Iff.rfl }⟩

/-- Two staircase partitions `(p₁, p₂)` are consecutive (`p₁ ≺ p₂`) in the Ferrers subgraph poset if
`p₁ < p₂` with no staircase partition strictly between them. -/
def IsConsecutiveStaircase {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition) : Prop :=
  IsStaircase p₁ ∧ IsStaircase p₂ ∧
    YoungDiagram.ofPartition p₁ < YoungDiagram.ofPartition p₂ ∧
    ¬ ∃ (m : ℕ) (q : m.Partition), IsStaircase q ∧
      YoungDiagram.ofPartition p₁ < YoungDiagram.ofPartition q ∧
      YoungDiagram.ofPartition q < YoungDiagram.ofPartition p₂

/-- Definitional formula for `IsConsecutiveStaircase`. -/
theorem isConsecutiveStaircase_def {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition) :
    IsConsecutiveStaircase p₁ p₂ ↔
      IsStaircase p₁ ∧ IsStaircase p₂ ∧
        YoungDiagram.ofPartition p₁ < YoungDiagram.ofPartition p₂ ∧
        ¬ ∃ (m : ℕ) (q : m.Partition), IsStaircase q ∧
          YoungDiagram.ofPartition p₁ < YoungDiagram.ofPartition q ∧
          YoungDiagram.ofPartition q < YoungDiagram.ofPartition p₂ :=
  Iff.rfl

/-- Two staircase partitions `(p₁, p₂)` are consecutive iff `p₂.parts.card = p₁.parts.card + 1`. -/
@[simp, grind =]
theorem isConsecutiveStaircase_iff_card_parts {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} :
    IsConsecutiveStaircase p₁ p₂ ↔
      IsStaircase p₁ ∧ IsStaircase p₂ ∧ p₂.parts.card = p₁.parts.card + 1 := by
  rw [isConsecutiveStaircase_def]
  refine and_congr_right fun hp₁ ↦ and_congr_right fun hp₂ ↦ ?_
  rw [hp₁.eq_staircase_of_card_parts.2.1, hp₂.eq_staircase_of_card_parts.2.1,
    staircase_lt_staircase_iff]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    refine hno ⟨triangularNumber (p₁.parts.card + 1), staircasePartition (p₁.parts.card + 1),
      isStaircase_staircasePartition (by omega), ?_, ?_⟩ <;>
      rw [ofPartition_staircasePartition, staircase_lt_staircase_iff] <;> omega
  · intro heq
    refine ⟨by omega, ?_⟩
    rintro ⟨m, q, hq, h1, h2⟩
    rw [hq.eq_staircase_of_card_parts.2.1, staircase_lt_staircase_iff] at h1 h2
    omega

/-- Canonical witness: `(staircasePartition r, staircasePartition (r + 1))` is a consecutive
staircase pair for every `1 ≤ r`. -/
theorem isConsecutiveStaircase_staircasePartition {r : ℕ} (hr : 1 ≤ r) :
    IsConsecutiveStaircase (staircasePartition r) (staircasePartition (r + 1)) := by
  rw [isConsecutiveStaircase_iff_card_parts]
  exact ⟨isStaircase_staircasePartition hr, isStaircase_staircasePartition (by omega), by simp⟩

/-- A staircase partition `p` is in odd position in the staircase poset if `Odd p.parts.card`. -/
def InOddPosition {n : ℕ} (p : n.Partition) : Prop :=
  IsStaircase p ∧ Odd p.parts.card

/-- Definitional formula for `InOddPosition`. -/
theorem inOddPosition_def {n : ℕ} (p : n.Partition) :
    InOddPosition p ↔ IsStaircase p ∧ Odd p.parts.card :=
  Iff.rfl

/-- Characterization of `InOddPosition`. -/
@[simp, grind =]
theorem inOddPosition_iff {n : ℕ} {p : n.Partition} :
    InOddPosition p ↔ IsStaircase p ∧ Odd p.parts.card :=
  Iff.rfl

/-- A staircase partition `p` is in even position in the staircase poset if `Even p.parts.card`. -/
def InEvenPosition {n : ℕ} (p : n.Partition) : Prop :=
  IsStaircase p ∧ Even p.parts.card

/-- Definitional formula for `InEvenPosition`. -/
theorem inEvenPosition_def {n : ℕ} (p : n.Partition) :
    InEvenPosition p ↔ IsStaircase p ∧ Even p.parts.card :=
  Iff.rfl

/-- Characterization of `InEvenPosition`. -/
@[simp, grind =]
theorem inEvenPosition_iff {n : ℕ} {p : n.Partition} :
    InEvenPosition p ↔ IsStaircase p ∧ Even p.parts.card :=
  Iff.rfl

/-- A consecutive staircase pair `(p₁, p₂)` is a parity pair if `n₁` and `n₂` have the same parity
(`n₁ % 2 = n₂ % 2`). -/
def IsParityPair {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition) : Prop :=
  IsConsecutiveStaircase p₁ p₂ ∧ n₁ % 2 = n₂ % 2

/-- Definitional formula for `IsParityPair`. -/
theorem isParityPair_def {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition) :
    IsParityPair p₁ p₂ ↔ IsConsecutiveStaircase p₁ p₂ ∧ n₁ % 2 = n₂ % 2 :=
  Iff.rfl

/-- Characterization of `IsParityPair`. -/
@[simp, grind =]
theorem isParityPair_iff {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition} :
    IsParityPair p₁ p₂ ↔ IsConsecutiveStaircase p₁ p₂ ∧ n₁ % 2 = n₂ % 2 :=
  Iff.rfl

/-- Positive benchmark witness: `(staircasePartition 3, staircasePartition 4)` (`(3,2,1)` and
`(4,3,2,1)`, with `6` and `10` vertices) is a parity pair. -/
theorem isParityPair_staircasePartition_three_four :
    IsParityPair (staircasePartition 3) (staircasePartition 4) := by
  rw [isParityPair_iff]
  exact ⟨isConsecutiveStaircase_staircasePartition (by omega), by decide⟩

/-- Negative benchmark witness: `(staircasePartition 4, staircasePartition 5)` (`10` and `15`
vertices) is consecutive but not a parity pair. -/
theorem not_isParityPair_staircasePartition_four_five :
    ¬ IsParityPair (staircasePartition 4) (staircasePartition 5) := by
  rw [isParityPair_iff]
  rintro ⟨-, hmod⟩
  revert hmod
  decide

/-- Exact Durfee square size of `YoungDiagram.staircase r`: `durfee (staircase r) = (r + 1) / 2`. -/
@[scoped simp, scoped grind =]
theorem durfee_staircase (r : ℕ) : (YoungDiagram.staircase r).durfee = (r + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    have hmem : ((r + 1) / 2, (r + 1) / 2) ∈ YoungDiagram.staircase r :=
      YoungDiagram.lt_durfee_iff.mp hgt
    rw [mem_staircase_iff] at hmem
    omega
  · rw [YoungDiagram.le_durfee_iff_subset]
    intro i hi j hj
    rw [mem_staircase_iff]
    omega

/-- Main-diagonal odd-part cardinality of a staircase partition via
`Nat.Partition.selfConjugateEquivOddFinset` equals `(p.parts.card + 1) / 2`. -/
theorem card_selfConjugateEquivOddFinset_of_isStaircase {n : ℕ} (p : n.Partition)
    (hp : IsStaircase p) :
    ((Nat.Partition.selfConjugateEquivOddFinset ⟨n, ⟨p, hp.isSelfConjugate⟩⟩ :
      Finset ℕ)).card = (p.parts.card + 1) / 2 := by
  rw [Nat.Partition.selfConjugateEquivOddFinset_apply, YoungDiagram.card_mainDiagHooks,
    hp.eq_staircase_of_card_parts.2.1, durfee_staircase]

/-- Three-way equivalence for a consecutive staircase pair `(p₁, p₂)`:
1. `(p₁, p₂)` is a parity pair;
2. `p₁` is in odd position and `p₂` is in even position;
3. `p₁` and `p₂` correspond under `Nat.Partition.selfConjugateEquivOddFinset` to distinct-odd
   subsets of equal cardinality. -/
theorem isConsecutiveStaircase_tfae {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (hcons : IsConsecutiveStaircase p₁ p₂) :
    List.TFAE
      [IsParityPair p₁ p₂,
       InOddPosition p₁ ∧ InEvenPosition p₂,
       ((Nat.Partition.selfConjugateEquivOddFinset
           ⟨n₁, ⟨p₁, (isConsecutiveStaircase_iff_card_parts.mp hcons).1.isSelfConjugate⟩⟩ :
             Finset ℕ)).card =
         ((Nat.Partition.selfConjugateEquivOddFinset
           ⟨n₂, ⟨p₂, (isConsecutiveStaircase_iff_card_parts.mp hcons).2.1.isSelfConjugate⟩⟩ :
             Finset ℕ)).card] := by
  obtain ⟨hp₁, hp₂, hlen⟩ := isConsecutiveStaircase_iff_card_parts.mp hcons
  have hn₁ := hp₁.eq_staircase_of_card_parts.2.2
  have hn₂ := hp₂.eq_staircase_of_card_parts.2.2
  set r := p₁.parts.card
  have hn₂_eq : n₂ = n₁ + (r + 1) := by
    rw [hn₂, hlen, triangularNumber_succ, ← hn₁]
  tfae_have 1 → 2
  | hpar => by
    have hmod := hpar.2
    rw [hn₂_eq] at hmod
    have heven : Even (r + 1) := by
      rw [Nat.even_iff]
      omega
    refine ⟨⟨hp₁, ?_⟩, ⟨hp₂, ?_⟩⟩
    · obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    · rwa [hlen]
  tfae_have 2 → 3
  | hodd_even => by
    obtain ⟨⟨-, hodd⟩, -⟩ := hodd_even
    rw [card_selfConjugateEquivOddFinset_of_isStaircase p₁ hp₁,
      card_selfConjugateEquivOddFinset_of_isStaircase p₂ hp₂, hlen]
    obtain ⟨k, hk⟩ := hodd
    change (r + 1) / 2 = (r + 1 + 1) / 2
    omega
  tfae_have 3 → 1
  | hcard => by
    rw [card_selfConjugateEquivOddFinset_of_isStaircase p₁ hp₁,
      card_selfConjugateEquivOddFinset_of_isStaircase p₂ hp₂, hlen] at hcard
    change (r + 1) / 2 = (r + 1 + 1) / 2 at hcard
    exact ⟨hcons, by omega⟩
  tfae_finish

/-- Counterexample to the `≡ 1 (mod 4)` condition for even vertex counts:
`(staircasePartition 3, staircasePartition 4)` is a parity pair with even vertex counts `6` and
`10`, yet `3 % 4 = 3 ≠ 1`. -/
theorem isParityPair_staircasePartition_three_four_counterexample :
    IsParityPair (staircasePartition 3) (staircasePartition 4) ∧
      Even (Fintype.card (YoungDiagram.ofPartition (staircasePartition 3))) ∧
      Even (Fintype.card (YoungDiagram.ofPartition (staircasePartition 4))) ∧
      (staircasePartition 3).parts.card % 4 = 3 ∧
      (staircasePartition 3).parts.card % 4 ≠ 1 := by
  refine ⟨isParityPair_staircasePartition_three_four, ?_, ?_, by simp, by simp⟩ <;>
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition] <;> decide

/-- Counterexample to the `≡ 3 (mod 4)` condition for odd vertex counts:
`(staircasePartition 5, staircasePartition 6)` is a parity pair with odd vertex counts `15` and
`21`, yet `5 % 4 = 1 ≠ 3`. -/
theorem isParityPair_staircasePartition_five_six_counterexample :
    IsParityPair (staircasePartition 5) (staircasePartition 6) ∧
      Odd (Fintype.card (YoungDiagram.ofPartition (staircasePartition 5))) ∧
      Odd (Fintype.card (YoungDiagram.ofPartition (staircasePartition 6))) ∧
      (staircasePartition 5).parts.card % 4 = 1 ∧
      (staircasePartition 5).parts.card % 4 ≠ 3 := by
  refine ⟨⟨isConsecutiveStaircase_staircasePartition (by omega), by decide⟩,
    ?_, ?_, by simp, by simp⟩ <;>
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition] <;> decide

/-- Sharp modulo-$4$ characterization of even vertex counts: for a parity pair `(p₁, p₂)`, both
`partitionGraph p₁` and `partitionGraph p₂` have an even number of vertices iff
`p₁.parts.card % 4 = 3`. -/
theorem IsParityPair.even_card_iff_mod_four_eq_three {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} (hpar : IsParityPair p₁ p₂) :
    (Even (Fintype.card (YoungDiagram.ofPartition p₁)) ∧
      Even (Fintype.card (YoungDiagram.ofPartition p₂))) ↔
      p₁.parts.card % 4 = 3 := by
  have hodd : InOddPosition p₁ ∧ InEvenPosition p₂ :=
    ((isConsecutiveStaircase_tfae hpar.1).out 1 2).mp hpar
  obtain ⟨hp₁, hp₂, hlen⟩ := isConsecutiveStaircase_iff_card_parts.mp hpar.1
  have hn₁ : Fintype.card (YoungDiagram.ofPartition p₁) = triangularNumber p₁.parts.card := by
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition]
    exact hp₁.eq_staircase_of_card_parts.2.2
  have hn₂ : Fintype.card (YoungDiagram.ofPartition p₂) = triangularNumber p₂.parts.card := by
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition]
    exact hp₂.eq_staircase_of_card_parts.2.2
  rw [hn₁, hn₂, hlen]
  set r := p₁.parts.card
  obtain ⟨k, hk⟩ := hodd.1.2
  have ht1 := two_mul_triangularNumber r
  have ht2 := two_mul_triangularNumber (r + 1)
  rw [Nat.even_iff, Nat.even_iff]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hr : r = 4 * m + 1 := by omega
    have ht1' : 2 * triangularNumber r = 2 * ((2 * m + 1) * (4 * m + 1)) := by
      rw [ht1, hr]; ring
    have htr1 : triangularNumber r = 2 * (4 * m ^ 2 + 3 * m) + 1 := by
      have : triangularNumber r = (2 * m + 1) * (4 * m + 1) := by omega
      rw [this]; ring
    have hmod4 : r % 4 = 1 := by omega
    rw [htr1, hmod4]
    omega
  · have hr : r = 4 * m + 3 := by omega
    have ht1' : 2 * triangularNumber r = 2 * ((4 * m + 3) * (2 * m + 2)) := by
      rw [ht1, hr]; ring
    have ht2' : 2 * triangularNumber (r + 1) = 2 * ((2 * m + 2) * (4 * m + 5)) := by
      rw [ht2, hr]; ring
    have htr1 : triangularNumber r = 2 * ((4 * m + 3) * (m + 1)) := by
      have : triangularNumber r = (4 * m + 3) * (2 * m + 2) := by omega
      rw [this]; ring
    have htr2 : triangularNumber (r + 1) = 2 * ((m + 1) * (4 * m + 5)) := by
      have : triangularNumber (r + 1) = (2 * m + 2) * (4 * m + 5) := by omega
      rw [this]; ring
    have hmod4 : r % 4 = 3 := by omega
    rw [htr1, htr2, hmod4]
    omega

/-- Sharp modulo-$4$ characterization of odd vertex counts: for a parity pair `(p₁, p₂)`, both
`partitionGraph p₁` and `partitionGraph p₂` have an odd number of vertices iff
`p₁.parts.card % 4 = 1`. -/
theorem IsParityPair.odd_card_iff_mod_four_eq_one {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} (hpar : IsParityPair p₁ p₂) :
    (Odd (Fintype.card (YoungDiagram.ofPartition p₁)) ∧
      Odd (Fintype.card (YoungDiagram.ofPartition p₂))) ↔
      p₁.parts.card % 4 = 1 := by
  have hodd : InOddPosition p₁ ∧ InEvenPosition p₂ :=
    ((isConsecutiveStaircase_tfae hpar.1).out 1 2).mp hpar
  obtain ⟨hp₁, hp₂, hlen⟩ := isConsecutiveStaircase_iff_card_parts.mp hpar.1
  have hn₁ : Fintype.card (YoungDiagram.ofPartition p₁) = triangularNumber p₁.parts.card := by
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition]
    exact hp₁.eq_staircase_of_card_parts.2.2
  have hn₂ : Fintype.card (YoungDiagram.ofPartition p₂) = triangularNumber p₂.parts.card := by
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition]
    exact hp₂.eq_staircase_of_card_parts.2.2
  rw [hn₁, hn₂, hlen]
  set r := p₁.parts.card
  obtain ⟨k, hk⟩ := hodd.1.2
  have ht1 := two_mul_triangularNumber r
  have ht2 := two_mul_triangularNumber (r + 1)
  rw [Nat.odd_iff, Nat.odd_iff]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hr : r = 4 * m + 1 := by omega
    have ht1' : 2 * triangularNumber r = 2 * ((2 * m + 1) * (4 * m + 1)) := by
      rw [ht1, hr]; ring
    have ht2' : 2 * triangularNumber (r + 1) = 2 * ((2 * m + 1) * (4 * m + 3)) := by
      rw [ht2, hr]; ring
    have htr1 : triangularNumber r = 2 * (4 * m ^ 2 + 3 * m) + 1 := by
      have : triangularNumber r = (2 * m + 1) * (4 * m + 1) := by omega
      rw [this]; ring
    have htr2 : triangularNumber (r + 1) = 2 * (4 * m ^ 2 + 5 * m + 1) + 1 := by
      have : triangularNumber (r + 1) = (2 * m + 1) * (4 * m + 3) := by omega
      rw [this]; ring
    have hmod4 : r % 4 = 1 := by omega
    rw [htr1, htr2, hmod4]
    omega
  · have hr : r = 4 * m + 3 := by omega
    have ht1' : 2 * triangularNumber r = 2 * ((4 * m + 3) * (2 * m + 2)) := by
      rw [ht1, hr]; ring
    have htr1 : triangularNumber r = 2 * ((4 * m + 3) * (m + 1)) := by
      have : triangularNumber r = (4 * m + 3) * (2 * m + 2) := by omega
      rw [this]; ring
    have hmod4 : r % 4 = 3 := by omega
    rw [htr1, hmod4]
    omega

/-! ### 3. Two-Colour Separations, Cardinalities μ and κ, and Colour Balance -/

/-- The union of odd-indexed anti-diagonal layers $\bigcup_{k \text{ odd}} V_k$ of
`staircaseGraph ℓ`. -/
def oddLayerCells (ℓ : ℕ) : Finset (YoungDiagram.staircase ℓ) :=
  ((Finset.Icc 1 ℓ).filter Odd).biUnion (diagonalLayer ℓ)

/-- Definitional formula for `oddLayerCells`. -/
theorem oddLayerCells_def (ℓ : ℕ) :
    oddLayerCells ℓ = ((Finset.Icc 1 ℓ).filter Odd).biUnion (diagonalLayer ℓ) :=
  rfl

/-- Membership characterization for `oddLayerCells`. -/
@[simp, grind =]
theorem mem_oddLayerCells_iff {ℓ : ℕ} {c : YoungDiagram.staircase ℓ} :
    c ∈ oddLayerCells ℓ ↔ Odd (ℓ - (c.1.1 + c.1.2)) := by
  rw [oddLayerCells_def, Finset.mem_biUnion]
  have hc : c.1.1 + c.1.2 < ℓ := mem_staircase_iff.mp c.2
  constructor
  · rintro ⟨i, hi, hci⟩
    rw [Finset.mem_filter] at hi
    rw [mem_diagonalLayer_iff] at hci
    have heq : i = ℓ - (c.1.1 + c.1.2) := by omega
    exact heq ▸ hi.2
  · intro hodd
    refine ⟨ℓ - (c.1.1 + c.1.2), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hodd⟩
    · exact mem_diagonalLayer_iff.mpr ⟨by omega, by omega, by omega⟩

/-- The union of even-indexed anti-diagonal layers $\bigcup_{k \text{ even}} V_k$ of
`staircaseGraph ℓ`. -/
def evenLayerCells (ℓ : ℕ) : Finset (YoungDiagram.staircase ℓ) :=
  ((Finset.Icc 1 ℓ).filter Even).biUnion (diagonalLayer ℓ)

/-- Definitional formula for `evenLayerCells`. -/
theorem evenLayerCells_def (ℓ : ℕ) :
    evenLayerCells ℓ = ((Finset.Icc 1 ℓ).filter Even).biUnion (diagonalLayer ℓ) :=
  rfl

/-- Membership characterization for `evenLayerCells`. -/
@[simp, grind =]
theorem mem_evenLayerCells_iff {ℓ : ℕ} {c : YoungDiagram.staircase ℓ} :
    c ∈ evenLayerCells ℓ ↔ Even (ℓ - (c.1.1 + c.1.2)) := by
  rw [evenLayerCells_def, Finset.mem_biUnion]
  have hc : c.1.1 + c.1.2 < ℓ := mem_staircase_iff.mp c.2
  constructor
  · rintro ⟨i, hi, hci⟩
    rw [Finset.mem_filter] at hi
    rw [mem_diagonalLayer_iff] at hci
    have heq : i = ℓ - (c.1.1 + c.1.2) := by omega
    exact heq ▸ hi.2
  · intro heven
    refine ⟨ℓ - (c.1.1 + c.1.2), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven⟩
    · exact mem_diagonalLayer_iff.mpr ⟨by omega, by omega, by omega⟩

/-- Disjointness of `oddLayerCells ℓ` and `evenLayerCells ℓ`. -/
theorem disjoint_oddLayerCells_evenLayerCells (ℓ : ℕ) :
    Disjoint (oddLayerCells ℓ) (evenLayerCells ℓ) := by
  rw [Finset.disjoint_left]
  intro c ho he
  rw [mem_oddLayerCells_iff] at ho
  rw [mem_evenLayerCells_iff] at he
  exact (Nat.not_even_iff_odd.mpr ho) he

/-- `oddLayerCells ℓ` and `evenLayerCells ℓ` partition `YoungDiagram.staircase ℓ`. -/
@[simp]
theorem oddLayerCells_union_evenLayerCells (ℓ : ℕ) :
    oddLayerCells ℓ ∪ evenLayerCells ℓ = Finset.univ := by
  ext c
  simp only [Finset.mem_union, mem_oddLayerCells_iff, mem_evenLayerCells_iff, Finset.mem_univ,
    iff_true]
  exact (Nat.even_or_odd _).symm

/-- Both `oddLayerCells ℓ` and `evenLayerCells ℓ` are independent sets in `staircaseGraph ℓ`
(forming the canonical $2$-colouring of the bipartite graph `staircaseGraph ℓ`). -/
theorem isIndepSet_oddLayerCells_and_evenLayerCells (ℓ : ℕ) :
    (staircaseGraph ℓ).IsIndepSet (oddLayerCells ℓ : Set (YoungDiagram.staircase ℓ)) ∧
      (staircaseGraph ℓ).IsIndepSet (evenLayerCells ℓ : Set (YoungDiagram.staircase ℓ)) := by
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu v hv _ hadj ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_oddLayerCells_iff] at hu hv
    obtain ⟨i, -, -, ⟨hui, hvi⟩ | ⟨hvi, hui⟩⟩ := staircaseGraph_adj_diagonalLayer hadj <;>
      rw [mem_diagonalLayer_iff] at hui hvi <;>
      (have h1 : ℓ - (u.1.1 + u.1.2) = i ∨ ℓ - (u.1.1 + u.1.2) = i + 1 := by omega
       have h2 : ℓ - (v.1.1 + v.1.2) = i ∨ ℓ - (v.1.1 + v.1.2) = i + 1 := by omega
       rw [Nat.odd_iff] at hu hv; omega)
  · simp only [Finset.mem_coe, mem_evenLayerCells_iff] at hu hv
    obtain ⟨i, -, -, ⟨hui, hvi⟩ | ⟨hvi, hui⟩⟩ := staircaseGraph_adj_diagonalLayer hadj <;>
      rw [mem_diagonalLayer_iff] at hui hvi <;>
      (have h1 : ℓ - (u.1.1 + u.1.2) = i ∨ ℓ - (u.1.1 + u.1.2) = i + 1 := by omega
       have h2 : ℓ - (v.1.1 + v.1.2) = i ∨ ℓ - (v.1.1 + v.1.2) = i + 1 := by omega
       rw [Nat.even_iff] at hu hv; omega)

/-- Majority colour-class size $\mu(\ell) = |\bigcup_{k \text{ odd}} V_k|$ of `staircaseGraph ℓ`. -/
def μCard (ℓ : ℕ) : ℕ :=
  (oddLayerCells ℓ).card

/-- Definitional formula for `μCard`. -/
theorem μCard_def (ℓ : ℕ) : μCard ℓ = (oddLayerCells ℓ).card :=
  rfl

/-- Minority colour-class size $\kappa(\ell) = |\bigcup_{k \text{ even}} V_k|$ of
`staircaseGraph ℓ`. -/
def κCard (ℓ : ℕ) : ℕ :=
  (evenLayerCells ℓ).card

/-- Definitional formula for `κCard`. -/
theorem κCard_def (ℓ : ℕ) : κCard ℓ = (evenLayerCells ℓ).card :=
  rfl

/-- The colour balance $\mu(\ell) - \kappa(\ell)$ of `staircaseGraph ℓ`. -/
def colorBalance (ℓ : ℕ) : ℕ :=
  μCard ℓ - κCard ℓ

/-- Definitional formula for `colorBalance`. -/
theorem colorBalance_def (ℓ : ℕ) : colorBalance ℓ = μCard ℓ - κCard ℓ :=
  rfl

/-- Sum of `μCard ℓ` and `κCard ℓ` equals `triangularNumber ℓ`. -/
theorem μCard_add_κCard (ℓ : ℕ) : μCard ℓ + κCard ℓ = triangularNumber ℓ := by
  rw [μCard_def, κCard_def,
    ← Finset.card_union_of_disjoint (disjoint_oddLayerCells_evenLayerCells ℓ),
    oddLayerCells_union_evenLayerCells, Finset.card_univ, card_verts_staircaseGraph]

/-- Layer-sum expansion for `μCard ℓ`. -/
private lemma μCard_eq_sum_filter_odd (ℓ : ℕ) :
    μCard ℓ = ∑ k ∈ (Finset.Icc 1 ℓ).filter Odd, (ℓ + 1 - k) := by
  rw [μCard_def, oddLayerCells_def, Finset.card_biUnion
    (fun i _ j _ hij ↦ disjoint_diagonalLayer hij)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  exact card_diagonalLayer hk.1.1 hk.1.2

/-- Layer-sum expansion for `κCard ℓ`. -/
private lemma κCard_eq_sum_filter_even (ℓ : ℕ) :
    κCard ℓ = ∑ k ∈ (Finset.Icc 1 ℓ).filter Even, (ℓ + 1 - k) := by
  rw [κCard_def, evenLayerCells_def, Finset.card_biUnion
    (fun i _ j _ hij ↦ disjoint_diagonalLayer hij)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  exact card_diagonalLayer hk.1.1 hk.1.2

/-- Step recurrence `μCard (ℓ + 1) = κCard ℓ + (ℓ + 1)` (since shifting `k ↦ k + 1` swaps odd and
even anti-diagonal layer indices and adds `|V_1| = ℓ + 1`). -/
@[simp, grind =]
theorem μCard_succ (ℓ : ℕ) : μCard (ℓ + 1) = κCard ℓ + (ℓ + 1) := by
  rw [μCard_eq_sum_filter_odd, κCard_eq_sum_filter_even]
  have hmem1 : 1 ∈ (Finset.Icc 1 (ℓ + 1)).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ⟨0, rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem1, add_comm]
  congr 1
  · refine Finset.sum_nbij (fun k ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨m, hm⟩ := hk.2.2
      exact ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at h
      omega
    · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hj
      obtain ⟨m, rfl⟩ := hj.2
      refine ⟨2 * m + 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by omega, ⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hk
      omega

/-- Step recurrence `κCard (ℓ + 1) = μCard ℓ`. -/
@[simp, grind =]
theorem κCard_succ (ℓ : ℕ) : κCard (ℓ + 1) = μCard ℓ := by
  have hsum := μCard_add_κCard (ℓ + 1)
  have hsum0 := μCard_add_κCard ℓ
  rw [μCard_succ, triangularNumber_succ] at hsum
  omega

/-- Closed-form polynomial formula for `μCard (2 * m + 1)`: `(m + 1) ^ 2`. -/
@[grind =]
theorem μCard_two_mul_add_one (m : ℕ) : μCard (2 * m + 1) = (m + 1) ^ 2 := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add, μCard_eq_sum_filter_odd]
    decide
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    rw [h1, μCard_succ, h2, κCard_succ, ih]
    ring

/-- Closed-form polynomial formula for `κCard (2 * m + 1)`: `m * (m + 1)`. -/
@[grind =]
theorem κCard_two_mul_add_one (m : ℕ) : κCard (2 * m + 1) = m * (m + 1) := by
  have hsum := μCard_add_κCard (2 * m + 1)
  have htri := two_mul_triangularNumber (2 * m + 1)
  rw [μCard_two_mul_add_one] at hsum
  nlinarith

/-- Closed-form polynomial formula for `μCard (2 * m)`: `m * (m + 1)`. -/
@[simp, grind =]
theorem μCard_two_mul (m : ℕ) : μCard (2 * m) = m * (m + 1) := by
  rcases m with _ | k
  · rw [mul_zero, μCard_eq_sum_filter_odd]; simp
  · have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, μCard_succ, κCard_two_mul_add_one]
    ring

/-- Closed-form polynomial formula for `κCard (2 * m)`: `m ^ 2`. -/
@[simp, grind =]
theorem κCard_two_mul (m : ℕ) : κCard (2 * m) = m ^ 2 := by
  rcases m with _ | k
  · rw [mul_zero, κCard_eq_sum_filter_even]; simp
  · have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, κCard_succ, μCard_two_mul_add_one]

/-- For odd `ℓ`, `μCard ℓ = ∑_{c ∈ {1..ℓ}, Odd c} c` (`1 + 3 + ... + ℓ`). -/
theorem μCard_odd_eq_sum {ℓ : ℕ} (hℓ : Odd ℓ) :
    μCard ℓ = ∑ c ∈ (Finset.Icc 1 ℓ).filter Odd, c := by
  rw [μCard_eq_sum_filter_odd]
  obtain ⟨m, rfl⟩ := hℓ
  refine Finset.sum_nbij (fun k ↦ 2 * m + 2 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨j, rfl⟩ := hk.2
    exact ⟨⟨by omega, by omega⟩, ⟨m - j, by omega⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at h
    omega
  · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hc
    obtain ⟨j, rfl⟩ := hc.2
    refine ⟨2 * m + 2 - (2 * j + 1), ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨m - j, by omega⟩⟩

/-- For odd `ℓ`, `κCard ℓ = ∑_{c ∈ {1..ℓ-1}, Even c} c` (`2 + 4 + ... + (ℓ - 1)`). -/
theorem κCard_odd_eq_sum {ℓ : ℕ} (hℓ : Odd ℓ) :
    κCard ℓ = ∑ c ∈ (Finset.Icc 1 (ℓ - 1)).filter Even, c := by
  rw [κCard_eq_sum_filter_even]
  obtain ⟨m, rfl⟩ := hℓ
  refine Finset.sum_nbij (fun k ↦ 2 * m + 2 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨j, rfl⟩ := hk.2
    exact ⟨⟨by omega, by omega⟩, ⟨m + 1 - j, by omega⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at h
    omega
  · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hc
    obtain ⟨j, rfl⟩ := hc.2
    refine ⟨2 * m + 2 - 2 * j, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨m + 1 - j, by omega⟩⟩

/-- For even `ℓ`, `μCard ℓ = ∑_{c ∈ {1..ℓ}, Even c} c` (`2 + 4 + ... + ℓ`). -/
theorem μCard_even_eq_sum {ℓ : ℕ} (hℓ : Even ℓ) :
    μCard ℓ = ∑ c ∈ (Finset.Icc 1 ℓ).filter Even, c := by
  rw [μCard_eq_sum_filter_odd]
  obtain ⟨m, rfl⟩ := hℓ
  refine Finset.sum_nbij (fun k ↦ 2 * m + 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun c hc ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨j, rfl⟩ := hk.2
    exact ⟨⟨by omega, by omega⟩, ⟨m - j, by omega⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at h
    omega
  · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hc
    obtain ⟨j, rfl⟩ := hc.2
    refine ⟨2 * m + 1 - 2 * j, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨m - j, by omega⟩⟩
  · omega

/-- For even `ℓ`, `κCard ℓ = ∑_{c ∈ {1..ℓ-1}, Odd c} c` (`1 + 3 + ... + (ℓ - 1)`). -/
theorem κCard_even_eq_sum {ℓ : ℕ} (hℓ : Even ℓ) :
    κCard ℓ = ∑ c ∈ (Finset.Icc 1 (ℓ - 1)).filter Odd, c := by
  rw [κCard_eq_sum_filter_even]
  obtain ⟨m, rfl⟩ := hℓ
  refine Finset.sum_nbij (fun k ↦ 2 * m + 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun c hc ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨j, rfl⟩ := hk.2
    exact ⟨⟨by omega, by omega⟩, ⟨m - j, by omega⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at h
    omega
  · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hc
    obtain ⟨j, rfl⟩ := hc.2
    refine ⟨2 * m + 1 - (2 * j + 1), ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨m - j, by omega⟩⟩
  · omega

/-- For every `1 ≤ ℓ`, `κCard ℓ < μCard ℓ` (strict majority of `oddLayerCells`). -/
theorem κCard_lt_μCard {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : κCard ℓ < μCard ℓ := by
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, κCard_two_mul, μCard_two_mul]
    nlinarith
  · rw [κCard_two_mul_add_one, μCard_two_mul_add_one]
    nlinarith

/-- For every `1 ≤ ℓ`, the colour balance `colorBalance ℓ` is strictly positive. -/
theorem colorBalance_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < colorBalance ℓ :=
  Nat.sub_pos_of_lt (κCard_lt_μCard hℓ)

/-- Closed-form integer-division formula for `colorBalance ℓ = (ℓ + 1) / 2`. -/
@[simp, grind =]
theorem colorBalance_eq_div (ℓ : ℕ) : colorBalance ℓ = (ℓ + 1) / 2 := by
  rw [colorBalance_def]
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, μCard_two_mul, κCard_two_mul]
    have hsub : m * (m + 1) - m ^ 2 = m := by
      have h : m * (m + 1) = m ^ 2 + m := by ring
      omega
    rw [hsub]
    omega
  · rw [μCard_two_mul_add_one, κCard_two_mul_add_one]
    have hsub : (m + 1) ^ 2 - m * (m + 1) = m + 1 := by
      have h : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
      omega
    rw [hsub]
    omega

/-- Exact rational-ceiling formula `colorBalance ℓ = ⌈(ℓ : ℚ) / 2⌉₊` for every `ℓ : ℕ`,
witnessing sharpness of the ceiling upper bound on colour balance. -/
theorem colorBalance_eq_natCeil_half (ℓ : ℕ) : colorBalance ℓ = ⌈(ℓ : ℚ) / 2⌉₊ := by
  rw [colorBalance_eq_div]
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (((m + m : ℕ) : ℚ) / 2) = (m : ℚ) := by push_cast; ring
    rw [hdiv, Nat.ceil_natCast]
    omega
  · have hceil : ⌈(((2 * m + 1 : ℕ) : ℚ) / 2)⌉₊ = m + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      simp only [Nat.add_sub_cancel]
      push_cast
      constructor <;> linarith
    rw [hceil]
    omega

/-- Rational-ceiling upper bound `colorBalance ℓ ≤ ⌈(ℓ : ℚ) / 2⌉₊` on the balance of the
two-colour separation of `staircaseGraph ℓ`. -/
theorem colorBalance_le_natCeil_half (ℓ : ℕ) : colorBalance ℓ ≤ ⌈(ℓ : ℚ) / 2⌉₊ :=
  (colorBalance_eq_natCeil_half ℓ).le

/-- Every parity pair `(p₁, p₂)` has equal colour balance
`colorBalance p₁.parts.card = colorBalance p₂.parts.card`. -/
theorem IsParityPair.colorBalance_eq {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (hpar : IsParityPair p₁ p₂) :
    colorBalance p₁.parts.card = colorBalance p₂.parts.card := by
  have hodd : InOddPosition p₁ ∧ InEvenPosition p₂ :=
    ((isConsecutiveStaircase_tfae hpar.1).out 1 2).mp hpar
  obtain ⟨-, -, hlen⟩ := isConsecutiveStaircase_iff_card_parts.mp hpar.1
  rw [colorBalance_eq_div, colorBalance_eq_div, hlen]
  obtain ⟨k, hk⟩ := hodd.1.2
  omega

/-- For any staircase partition `p : n.Partition`, its colour balance
`colorBalance p.parts.card` equals the number of distinct odd parts in its conjugate-odd image
`Nat.Partition.selfConjugateEquivOddFinset ⟨n, ⟨p, hp.isSelfConjugate⟩⟩`. -/
theorem colorBalance_eq_card_selfConjugateOddFinset {n : ℕ} (p : n.Partition) (hp : IsStaircase p) :
    colorBalance p.parts.card =
      ((Nat.Partition.selfConjugateEquivOddFinset ⟨n, ⟨p, hp.isSelfConjugate⟩⟩ :
        Finset ℕ)).card := by
  rw [colorBalance_eq_div, card_selfConjugateEquivOddFinset_of_isStaircase p hp]

end Papers.arxiv_2310_17613
