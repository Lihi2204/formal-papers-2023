module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2312_05969.Defs

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Doubling and Leaf-Attachment Operations on Partially Labeled Graphs

This module formalizes the doubling operation `doubleOver` ($\mathrm{db}_I(F)$) and
leaf-attachment operation `attachLeaves` ($F^{(k)}$) on partially labeled graphs, their universal
properties and conditional/rooted homomorphism count identities, the isomorphism
`doubleOverZeroOneAttachOneIso` ($\mathrm{db}_{0,1}(F') \simeq \mathrm{db}_0(F)'$), and the base
graphs `singleEdge`, `pathTwo`, and `fourCycle` from Nikola Spasić, "A note on forcing triples with
no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Main declarations

- **Doubling operation `doubleOver`**:
  `IsKept`, `DoubleOverVert`, `doubleOverAdj`, `doubleOverGraph`, `doubleOver`,
  `doubleOverLeftHom`, `doubleOverRightHom`, `doubleOverFoldFun`, `doubleOverFoldHom`,
  `doubleOverHomEquiv`, `condHomCount_doubleOver_eq_sq`,
  `card_doubleOver_hom_eq_sum_condHomCount_sq`, `rootedHomCount_doubleOver_zero`.
- **Leaf-attachment operation `attachLeaves`**:
  `attachLeavesGraph`, `attachLeaves`, `attachLeavesInlHom`, `attachOne`, `attachTwo`,
  `doubleOverZeroOneAttachOneIso`, `rootedHomCount_attachLeaves`, `card_attachLeaves_hom`.
- **Base labeled graphs and conditional identities**:
  `singleEdge`, `singleEdgeIsoTopTwo`, `pathTwo`, `fourCycle`, `fourCycleIsoCycleFour`,
  `labelSubgraph_singleVertex_singleEdge`, `labelSubgraph_singleVertex_pathTwo`,
  `labelSubgraph_disconnectedPair_attachTwo`, `labelSubgraph_disconnectedPair_pathTwo`,
  `labelSubgraph_singleEdge_attachOne`, `mem_zero_one_iff_singleEdge_label_isSome`,
  `mem_one_two_iff_disconnectedPair_label_isSome`, `condHomCount_pathTwo_singleVertex_eq_sq`,
  `condHomCount_fourCycle_disconnectedPair_eq_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 3 (`\label{section:construction}` and `\label{fig:operations}`): doubling `db_I(F)`,
  leaf attachment `F^{(k)}`, universal properties, and base labeled graphs `e`, `P_2 = v''`,
  `C_4 = db_{1,2}(v'')`.
- Section 4: conditional count identities for `P_2` over `v` and
  `C_4` over `\overline{e}`, plus rooted homomorphism identities for `F^{(k)}` and `db_0(F)`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_05969

/-! ### 1. Doubling Operation `doubleOver` -/

section Doubling

/-- Predicate stating that vertex $u$ of $F$ carries some label belonging to the finite label set
$I$. -/
def IsKept {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) (u : V) : Prop :=
  ∃ i ∈ I, F.label i = some u

/-- Definitional expansion of `IsKept`. -/
theorem isKept_def {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) (u : V) :
    IsKept I F u = (∃ i ∈ I, F.label i = some u) := by rfl

/-- Characterization of `IsKept I F u` via labels in `I`. -/
@[simp, grind =]
theorem isKept_iff {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) (u : V) :
    IsKept I F u ↔ ∃ i ∈ I, F.label i = some u := by rfl

/-- Decidable predicate instance for `IsKept` when `V` has decidable equality. -/
instance instDecidablePredIsKept {V : Type*} [DecidableEq V] (I : Finset ℕ)
    (F : PartLabeledGraph V) : DecidablePred (IsKept I F) :=
  fun u ↦ decidable_of_iff (∃ i ∈ I, F.label i = some u) (isKept_iff I F u).symm

/-- Vertex carrier type of `doubleOver I F`: shared vertices carrying labels in `I` together with
two disjoint copies of the remaining vertices. -/
inductive DoubleOverVert {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) : Type _
  | shared (u : {x : V // IsKept I F x}) : DoubleOverVert I F
  | left (u : {x : V // ¬ IsKept I F x}) : DoubleOverVert I F
  | right (u : {x : V // ¬ IsKept I F x}) : DoubleOverVert I F

/-- Equivalence decomposing `DoubleOverVert I F` into a disjoint sum of shared, left, and right
vertices. -/
def doubleOverVertEquiv {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    DoubleOverVert I F ≃
      {x : V // IsKept I F x} ⊕ ({x : V // ¬ IsKept I F x} ⊕ {x : V // ¬ IsKept I F x}) where
  toFun
    | .shared u => Sum.inl u
    | .left u => Sum.inr (Sum.inl u)
    | .right u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl u => .shared u
    | Sum.inr (Sum.inl u) => .left u
    | Sum.inr (Sum.inr u) => .right u
  left_inv
    | .shared _ => rfl
    | .left _ => rfl
    | .right _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

/-- Finiteness of `DoubleOverVert I F` when `V` is finite. -/
instance instFiniteDoubleOverVert {V : Type*} [Finite V] (I : Finset ℕ)
    (F : PartLabeledGraph V) : Finite (DoubleOverVert I F) :=
  Finite.of_equiv _ (doubleOverVertEquiv I F).symm

/-- Finite-type instance on `DoubleOverVert I F` requiring only `[Fintype V]`. -/
noncomputable instance instFintypeDoubleOverVert {V : Type*} [Fintype V] (I : Finset ℕ)
    (F : PartLabeledGraph V) : Fintype (DoubleOverVert I F) := by
  classical
  exact Fintype.ofEquiv _ (doubleOverVertEquiv I F).symm

/-- Decidable equality on `DoubleOverVert I F` when `V` has decidable equality. -/
instance instDecidableEqDoubleOverVert {V : Type*} [DecidableEq V] (I : Finset ℕ)
    (F : PartLabeledGraph V) : DecidableEq (DoubleOverVert I F)
  | .shared u, .shared v =>
      decidable_of_iff (u = v) ⟨congrArg DoubleOverVert.shared, fun h ↦ by cases h; rfl⟩
  | .left u, .left v =>
      decidable_of_iff (u = v) ⟨congrArg DoubleOverVert.left, fun h ↦ by cases h; rfl⟩
  | .right u, .right v =>
      decidable_of_iff (u = v) ⟨congrArg DoubleOverVert.right, fun h ↦ by cases h; rfl⟩
  | .shared _, .left _ | .shared _, .right _ | .left _, .shared _ | .left _, .right _
  | .right _, .shared _ | .right _, .left _ => isFalse (fun h ↦ by cases h)

/-- Cardinality identity for `DoubleOverVert I F`:
`|DoubleOverVert I F| + |IsKept I F| = 2 |V|`. -/
theorem card_doubleOverVert {V : Type*} [Fintype V] [DecidableEq V] (I : Finset ℕ)
    (F : PartLabeledGraph V) :
    Fintype.card (DoubleOverVert I F) + Fintype.card {u : V // IsKept I F u} =
      2 * Fintype.card V := by
  rw [Fintype.card_congr (doubleOverVertEquiv I F), Fintype.card_sum, Fintype.card_sum]
  have hc := Fintype.card_subtype_compl (IsKept I F)
  have hle : Fintype.card {u : V // IsKept I F u} ≤ Fintype.card V :=
    Fintype.card_subtype_le (IsKept I F)
  omega

/-- Adjacency relation of `doubleOver I F`. -/
@[expose] def doubleOverAdj {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    DoubleOverVert I F → DoubleOverVert I F → Prop
  | .shared u, .shared v | .shared u, .left v | .shared u, .right v
  | .left u, .shared v | .left u, .left v
  | .right u, .shared v | .right u, .right v =>
    F.graph.Adj u.1 v.1
  | .left _, .right _ | .right _, .left _ => False

/-- Decidable adjacency instance on `doubleOverAdj`. -/
instance instDecidableRelDoubleOverAdj {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    [DecidableRel F.graph.Adj] : DecidableRel (doubleOverAdj I F)
  | .shared u, .shared v | .shared u, .left v | .shared u, .right v
  | .left u, .shared v | .left u, .left v
  | .right u, .shared v | .right u, .right v =>
    inferInstanceAs (Decidable (F.graph.Adj u.1 v.1))
  | .left _, .right _ | .right _, .left _ =>
    isFalse id

/-- Underlying simple graph of `doubleOver I F`. -/
def doubleOverGraph {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    SimpleGraph (DoubleOverVert I F) where
  Adj := doubleOverAdj I F
  symm := by
    exact ⟨fun x y hxy ↦ by
      rcases x with u | u | u <;> rcases y with v | v | v <;>
        simp_all [doubleOverAdj, SimpleGraph.adj_comm]⟩
  loopless := by
    exact ⟨fun x hx ↦ by
      rcases x with u | u | u <;> exact F.graph.loopless.irrefl _ hx⟩

/-- Adjacency characterization of `doubleOverGraph I F`. -/
theorem doubleOverGraph_adj {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (x y : DoubleOverVert I F) :
    (doubleOverGraph I F).Adj x y ↔ doubleOverAdj I F x y := by rfl

/-- Decidable adjacency instance on `doubleOverGraph`. -/
instance instDecidableRelDoubleOverGraph {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    [DecidableRel F.graph.Adj] : DecidableRel (doubleOverGraph I F).Adj :=
  fun x y ↦ decidable_of_iff (doubleOverAdj I F x y) (doubleOverGraph_adj I F x y).symm

private def doubleOverLabel {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) (i : ℕ) :
    Option (DoubleOverVert I F) :=
  if h : i ∈ I ∧ (F.label i).isSome then
    some (.shared ⟨(F.label i).get h.2,
      (isKept_iff I F _).mpr ⟨i, h.1, (Option.some_get h.2).symm⟩⟩)
  else none

private theorem doubleOverLabel_eq_some_aux {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (i : ℕ) (w : DoubleOverVert I F) :
    doubleOverLabel I F i = some w ↔
      ∃ (hi : i ∈ I) (u : V) (hu : F.label i = some u),
        w = .shared ⟨u, (isKept_iff I F u).mpr ⟨i, hi, hu⟩⟩ := by
  unfold doubleOverLabel
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun hw ↦ ⟨h.1, (F.label i).get h.2, (Option.some_get h.2).symm, hw.symm⟩, ?_⟩
    rintro ⟨_, u, hu, rfl⟩
    have hget : (F.label i).get h.2 = u := by simp [hu]
    exact congrArg DoubleOverVert.shared (Subtype.ext hget)
  · simp only [false_iff]; rintro ⟨hi, u, hu, _⟩; exact h ⟨hi, by simp [hu]⟩

/-- The doubling $\mathrm{db}_I(F)$ of a partially labeled graph $F$ over a finite label set $I$:
two copies of $F$ glued along all vertices carrying labels in $I$, preserving labels in $I$ and
clearing labels outside $I$. -/
def doubleOver {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    PartLabeledGraph (DoubleOverVert I F) where
  graph := doubleOverGraph I F
  label := doubleOverLabel I F
  label_injective := by
    intro i j w hi hj
    obtain ⟨_, u, hFi, hw₁⟩ := (doubleOverLabel_eq_some_aux I F i w).mp hi
    obtain ⟨_, v, hFj, hw₂⟩ := (doubleOverLabel_eq_some_aux I F j w).mp hj
    rw [hw₁] at hw₂
    cases hw₂
    exact F.label_injective hFi hFj

/-- Underlying graph of `doubleOver I F`. -/
@[simp]
theorem doubleOver_graph {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    (doubleOver I F).graph = doubleOverGraph I F := by rfl

/-- Decidable adjacency instance on `(doubleOver I F).graph`. -/
instance instDecidableRelDoubleOver {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    [DecidableRel F.graph.Adj] : DecidableRel (doubleOver I F).graph.Adj :=
  fun x y ↦ decidable_of_iff ((doubleOverGraph I F).Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (doubleOver_graph I F)) x) y)).symm

/-- Adjacency in `doubleOverGraph I F` between two shared vertices. -/
@[simp]
theorem doubleOverGraph_adj_shared_shared {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u v : {x : V // IsKept I F x}) :
    (doubleOverGraph I F).Adj (.shared u) (.shared v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Adjacency in `doubleOverGraph I F` between a shared vertex and a left-copy vertex. -/
@[simp]
theorem doubleOverGraph_adj_shared_left {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // IsKept I F x}) (v : {x : V // ¬ IsKept I F x}) :
    (doubleOverGraph I F).Adj (.shared u) (.left v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Adjacency in `doubleOverGraph I F` between a shared vertex and a right-copy vertex. -/
@[simp]
theorem doubleOverGraph_adj_shared_right {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // IsKept I F x}) (v : {x : V // ¬ IsKept I F x}) :
    (doubleOverGraph I F).Adj (.shared u) (.right v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Adjacency in `doubleOverGraph I F` between a left-copy vertex and a shared vertex. -/
@[simp]
theorem doubleOverGraph_adj_left_shared {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // ¬ IsKept I F x}) (v : {x : V // IsKept I F x}) :
    (doubleOverGraph I F).Adj (.left u) (.shared v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Adjacency in `doubleOverGraph I F` between two left-copy vertices. -/
@[simp]
theorem doubleOverGraph_adj_left_left {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u v : {x : V // ¬ IsKept I F x}) :
    (doubleOverGraph I F).Adj (.left u) (.left v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Left-copy and right-copy non-kept vertices are never adjacent in `doubleOverGraph I F`. -/
@[simp]
theorem doubleOverGraph_adj_left_right {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u v : {x : V // ¬ IsKept I F x}) :
    ¬ (doubleOverGraph I F).Adj (.left u) (.right v) := by
  rw [doubleOverGraph_adj]; exact id

/-- Adjacency in `doubleOverGraph I F` between a right-copy vertex and a shared vertex. -/
@[simp]
theorem doubleOverGraph_adj_right_shared {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // ¬ IsKept I F x}) (v : {x : V // IsKept I F x}) :
    (doubleOverGraph I F).Adj (.right u) (.shared v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Right-copy and left-copy non-kept vertices are never adjacent in `doubleOverGraph I F`. -/
@[simp]
theorem doubleOverGraph_adj_right_left {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u v : {x : V // ¬ IsKept I F x}) :
    ¬ (doubleOverGraph I F).Adj (.right u) (.left v) := by
  rw [doubleOverGraph_adj]; exact id

/-- Adjacency in `doubleOverGraph I F` between two right-copy vertices. -/
@[simp]
theorem doubleOverGraph_adj_right_right {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u v : {x : V // ¬ IsKept I F x}) :
    (doubleOverGraph I F).Adj (.right u) (.right v) ↔ F.graph.Adj u.1 v.1 := by
  rw [doubleOverGraph_adj]; rfl

/-- Characterization of when `(doubleOver I F).label i = some w`. -/
theorem doubleOverLabel_eq_some_iff {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (i : ℕ) (w : DoubleOverVert I F) :
    (doubleOver I F).label i = some w ↔
      ∃ (hi : i ∈ I) (u : V) (hu : F.label i = some u),
        w = .shared ⟨u, (isKept_iff I F u).mpr ⟨i, hi, hu⟩⟩ := by
  change doubleOverLabel I F i = some w ↔ _
  exact doubleOverLabel_eq_some_aux I F i w

private noncomputable def doubleOverLeftFun {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : V) : DoubleOverVert I F := by
  classical
  exact if h : IsKept I F u then .shared ⟨u, h⟩ else .left ⟨u, h⟩

private noncomputable def doubleOverRightFun {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : V) : DoubleOverVert I F := by
  classical
  exact if h : IsKept I F u then .shared ⟨u, h⟩ else .right ⟨u, h⟩

private theorem doubleOverLeftFun_of_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : IsKept I F u) : doubleOverLeftFun I F u = .shared ⟨u, hu⟩ := by
  classical dsimp only [doubleOverLeftFun]; split_ifs; rfl

private theorem doubleOverLeftFun_of_not_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : ¬ IsKept I F u) : doubleOverLeftFun I F u = .left ⟨u, hu⟩ := by
  classical dsimp only [doubleOverLeftFun]; split_ifs; rfl

private theorem doubleOverRightFun_of_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : IsKept I F u) : doubleOverRightFun I F u = .shared ⟨u, hu⟩ := by
  classical dsimp only [doubleOverRightFun]; split_ifs; rfl

private theorem doubleOverRightFun_of_not_isKept {V : Type*} {I : Finset ℕ}
    {F : PartLabeledGraph V} {u : V} (hu : ¬ IsKept I F u) :
    doubleOverRightFun I F u = .right ⟨u, hu⟩ := by
  classical dsimp only [doubleOverRightFun]; split_ifs; rfl

/-- Left graph homomorphism from $F$ into $\mathrm{db}_I(F)$. -/
noncomputable def doubleOverLeftHom {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    F.graph →g (doubleOver I F).graph where
  toFun := doubleOverLeftFun I F
  map_rel' {u v} huv := by
    rw [doubleOver_graph, doubleOverGraph_adj]
    by_cases hu : IsKept I F u <;> by_cases hv : IsKept I F v
    · rw [doubleOverLeftFun_of_isKept hu, doubleOverLeftFun_of_isKept hv]; exact huv
    · rw [doubleOverLeftFun_of_isKept hu, doubleOverLeftFun_of_not_isKept hv]; exact huv
    · rw [doubleOverLeftFun_of_not_isKept hu, doubleOverLeftFun_of_isKept hv]; exact huv
    · rw [doubleOverLeftFun_of_not_isKept hu, doubleOverLeftFun_of_not_isKept hv]; exact huv

/-- Right graph homomorphism from $F$ into $\mathrm{db}_I(F)$. -/
noncomputable def doubleOverRightHom {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    F.graph →g (doubleOver I F).graph where
  toFun := doubleOverRightFun I F
  map_rel' {u v} huv := by
    rw [doubleOver_graph, doubleOverGraph_adj]
    by_cases hu : IsKept I F u <;> by_cases hv : IsKept I F v
    · rw [doubleOverRightFun_of_isKept hu, doubleOverRightFun_of_isKept hv]; exact huv
    · rw [doubleOverRightFun_of_isKept hu, doubleOverRightFun_of_not_isKept hv]; exact huv
    · rw [doubleOverRightFun_of_not_isKept hu, doubleOverRightFun_of_isKept hv]; exact huv
    · rw [doubleOverRightFun_of_not_isKept hu, doubleOverRightFun_of_not_isKept hv]; exact huv

/-- `doubleOverLeftHom` sends every kept vertex to the shared branch `.shared`. -/
theorem doubleOverLeftHom_apply_of_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : IsKept I F u) : doubleOverLeftHom I F u = .shared ⟨u, hu⟩ :=
  doubleOverLeftFun_of_isKept hu

/-- `doubleOverLeftHom` sends every non-kept vertex to the left branch `.left`. -/
theorem doubleOverLeftHom_apply_of_not_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : ¬ IsKept I F u) : doubleOverLeftHom I F u = .left ⟨u, hu⟩ :=
  doubleOverLeftFun_of_not_isKept hu

/-- `doubleOverRightHom` sends every kept vertex to the shared branch `.shared`. -/
theorem doubleOverRightHom_apply_of_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : IsKept I F u) : doubleOverRightHom I F u = .shared ⟨u, hu⟩ :=
  doubleOverRightFun_of_isKept hu

/-- `doubleOverRightHom` sends every non-kept vertex to the right branch `.right`. -/
theorem doubleOverRightHom_apply_of_not_isKept {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    {u : V} (hu : ¬ IsKept I F u) : doubleOverRightHom I F u = .right ⟨u, hu⟩ :=
  doubleOverRightFun_of_not_isKept hu

/-- Fold map combining two vertex maps on `DoubleOverVert I F`. -/
def doubleOverFoldFun {V W : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    (f₁ f₂ : V → W) : DoubleOverVert I F → W
  | .shared u | .left u => f₁ u.1
  | .right u => f₂ u.1

/-- Evaluation of `doubleOverFoldFun` on a shared vertex. -/
@[simp]
theorem doubleOverFoldFun_shared {V W : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    (f₁ f₂ : V → W) (u : {x : V // IsKept I F x}) :
    doubleOverFoldFun f₁ f₂ (.shared u) = f₁ u.1 := by rfl

/-- Evaluation of `doubleOverFoldFun` on a left-copy vertex. -/
@[simp]
theorem doubleOverFoldFun_left {V W : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    (f₁ f₂ : V → W) (u : {x : V // ¬ IsKept I F x}) :
    doubleOverFoldFun f₁ f₂ (.left u) = f₁ u.1 := by rfl

/-- Evaluation of `doubleOverFoldFun` on a right-copy vertex. -/
@[simp]
theorem doubleOverFoldFun_right {V W : Type*} {I : Finset ℕ} {F : PartLabeledGraph V}
    (f₁ f₂ : V → W) (u : {x : V // ¬ IsKept I F x}) :
    doubleOverFoldFun f₁ f₂ (.right u) = f₂ u.1 := by rfl

/-- Canonical retraction homomorphism from $\mathrm{db}_I(F)$ onto $F$. -/
def doubleOverFoldHom {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    (doubleOver I F).graph →g F.graph where
  toFun := doubleOverFoldFun id id
  map_rel' {x y} hxy := by
    rw [doubleOver_graph, doubleOverGraph_adj] at hxy
    rcases x with u | u | u <;> rcases y with v | v | v <;>
      first | exact hxy | cases hxy

/-- Evaluation of `doubleOverFoldHom` on a shared vertex. -/
@[simp]
theorem doubleOverFoldHom_shared {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // IsKept I F x}) : doubleOverFoldHom I F (.shared u) = u.1 := by rfl

/-- Evaluation of `doubleOverFoldHom` on a left-copy vertex. -/
@[simp]
theorem doubleOverFoldHom_left {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // ¬ IsKept I F x}) : doubleOverFoldHom I F (.left u) = u.1 := by rfl

/-- Evaluation of `doubleOverFoldHom` on a right-copy vertex. -/
@[simp]
theorem doubleOverFoldHom_right {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (u : {x : V // ¬ IsKept I F x}) : doubleOverFoldHom I F (.right u) = u.1 := by rfl

/-- Universal property of $\mathrm{db}_I(F)$: homomorphisms $\mathrm{db}_I(F) \to G$ correspond
bijectively to pairs of homomorphisms $F \to G$ agreeing on all vertices kept by $I$. -/
noncomputable def doubleOverHomEquiv {V W : Type*} (I : Finset ℕ) (F : PartLabeledGraph V)
    (G : SimpleGraph W) :
    ((doubleOver I F).graph →g G) ≃
      {p : (F.graph →g G) × (F.graph →g G) // ∀ u : V, IsKept I F u → p.1 u = p.2 u} where
  toFun Φ :=
    ⟨(Φ.comp (doubleOverLeftHom I F), Φ.comp (doubleOverRightHom I F)), by
      intro u hu
      change Φ (doubleOverLeftHom I F u) = Φ (doubleOverRightHom I F u)
      rw [doubleOverLeftHom_apply_of_isKept hu, doubleOverRightHom_apply_of_isKept hu]⟩
  invFun p :=
    { toFun := doubleOverFoldFun p.1.1 p.1.2
      map_rel' {x y} hxy := by
        rw [doubleOver_graph, doubleOverGraph_adj] at hxy
        rcases x with u | u | u <;> rcases y with v | v | v
        · exact p.1.1.map_rel hxy
        · exact p.1.1.map_rel hxy
        · change G.Adj (p.1.1 u.1) (p.1.2 v.1); rw [p.2 u.1 u.2]; exact p.1.2.map_rel hxy
        · exact p.1.1.map_rel hxy
        · exact p.1.1.map_rel hxy
        · cases hxy
        · change G.Adj (p.1.2 u.1) (p.1.1 v.1); rw [p.2 v.1 v.2]; exact p.1.2.map_rel hxy
        · cases hxy
        · exact p.1.2.map_rel hxy }
  left_inv Φ := by
    ext x; rcases x with ⟨u, hu⟩ | ⟨u, hnu⟩ | ⟨u, hnu⟩
    · change Φ (doubleOverLeftHom I F u) = _; rw [doubleOverLeftHom_apply_of_isKept hu]
    · change Φ (doubleOverLeftHom I F u) = _; rw [doubleOverLeftHom_apply_of_not_isKept hnu]
    · change Φ (doubleOverRightHom I F u) = _; rw [doubleOverRightHom_apply_of_not_isKept hnu]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_) <;> ext u
    · change doubleOverFoldFun p.1.1 p.1.2 (doubleOverLeftHom I F u) = p.1.1 u
      by_cases hu : IsKept I F u
      · rw [doubleOverLeftHom_apply_of_isKept hu, doubleOverFoldFun_shared]
      · rw [doubleOverLeftHom_apply_of_not_isKept hu, doubleOverFoldFun_left]
    · change doubleOverFoldFun p.1.1 p.1.2 (doubleOverRightHom I F u) = p.1.2 u
      by_cases hu : IsKept I F u
      · rw [doubleOverRightHom_apply_of_isKept hu, doubleOverFoldFun_shared]; exact p.2 u hu
      · rw [doubleOverRightHom_apply_of_not_isKept hu, doubleOverFoldFun_right]

/-- Conditional homomorphism count identity for doubling over the label set of $H$:
$\#\{\mathrm{db}_{V(H)}(F) \mid H\}(\psi) = \#\{F \mid H\}(\psi)^2$. -/
theorem condHomCount_doubleOver_eq_sq {U V W : Type*} (F : PartLabeledGraph V)
    (H : PartLabeledGraph U) {I : Finset ℕ} (hI : ∀ i : ℕ, i ∈ I ↔ (H.label i).isSome)
    (G : SimpleGraph W) (ψ : H.graph →g G) :
    condHomCount (doubleOver I F) H G ψ = (condHomCount F H G ψ) ^ 2 := by
  rw [condHomCount_def, condHomCount_def, sq, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun Φ ↦
        let p := doubleOverHomEquiv I F G Φ.1
        (⟨p.1.1, fun i u₁ u₂ hF hH ↦ ?_⟩, ⟨p.1.2, fun i u₁ u₂ hF hH ↦ ?_⟩)
      invFun := fun q ↦
        ⟨(doubleOverHomEquiv I F G).symm ⟨(q.1.1, q.2.1), fun u hu ↦ ?_⟩,
          fun i w u₂ hDF hH ↦ ?_⟩
      left_inv := fun Φ ↦ Subtype.ext ((doubleOverHomEquiv I F G).symm_apply_apply Φ.1)
      right_inv := fun q ↦ ?_ }
  · have hi : i ∈ I := (hI i).mpr (by simp [hH])
    have hval := Φ.2 ((doubleOverLabel_eq_some_iff I F i _).mpr ⟨hi, u₁, hF, rfl⟩) hH
    change Φ.1 (doubleOverLeftHom I F u₁) = ψ u₂
    rwa [doubleOverLeftHom_apply_of_isKept ((isKept_iff I F u₁).mpr ⟨i, hi, hF⟩)]
  · have hi : i ∈ I := (hI i).mpr (by simp [hH])
    have hval := Φ.2 ((doubleOverLabel_eq_some_iff I F i _).mpr ⟨hi, u₁, hF, rfl⟩) hH
    change Φ.1 (doubleOverRightHom I F u₁) = ψ u₂
    rwa [doubleOverRightHom_apply_of_isKept ((isKept_iff I F u₁).mpr ⟨i, hi, hF⟩)]
  · obtain ⟨i, hi, hF⟩ := hu
    obtain ⟨u₂, hH⟩ := Option.isSome_iff_exists.mp ((hI i).mp hi)
    exact (q.1.2 hF hH).trans (q.2.2 hF hH).symm
  · obtain ⟨_, u₁, hF, rfl⟩ := (doubleOverLabel_eq_some_iff I F i w).mp hDF
    exact q.1.2 hF hH
  · have hp := (doubleOverHomEquiv I F G).apply_symm_apply
      ⟨(q.1.1, q.2.1), fun u hu ↦ by
        obtain ⟨i, hi, hF⟩ := (isKept_iff I F u).mp hu
        obtain ⟨u₂, hH⟩ := Option.isSome_iff_exists.mp ((hI i).mp hi)
        exact (q.1.2 hF hH).trans (q.2.2 hF hH).symm⟩
    exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) hp))
      (Subtype.ext (congrArg (fun x ↦ x.1.2) hp))

private noncomputable def LabelSubgraph.toDoubleOver {U V : Type*} {H : PartLabeledGraph U}
    {F : PartLabeledGraph V} (s : LabelSubgraph H F) {I : Finset ℕ}
    (hI : ∀ i : ℕ, i ∈ I ↔ (H.label i).isSome) : LabelSubgraph H (doubleOver I F) where
  toHom := (doubleOverLeftHom I F).comp s.toHom
  map_label {i u} hH := by
    have hi : i ∈ I := (hI i).mpr (by simp [hH])
    exact (doubleOverLabel_eq_some_iff I F i _).mpr
      ⟨hi, s.toHom u, s.map_label hH,
       doubleOverLeftHom_apply_of_isKept ((isKept_iff I F (s.toHom u)).mpr ⟨i, hi, s.map_label hH⟩)⟩
  every_labeled := s.every_labeled

/-- Homomorphism count of $\mathrm{db}_{V(H)}(F)$ as the sum of squared conditional counts over
homomorphisms from $H$ into $G$. -/
theorem card_doubleOver_hom_eq_sum_condHomCount_sq {U V W : Type*} [Fintype U] [Finite V]
    [Fintype W] {H : PartLabeledGraph U} {F : PartLabeledGraph V} (s : LabelSubgraph H F)
    {I : Finset ℕ} (hI : ∀ i : ℕ, i ∈ I ↔ (H.label i).isSome) (G : SimpleGraph W) :
    Nat.card ((doubleOver I F).graph →g G) = ∑ ψ : H.graph →g G, (condHomCount F H G ψ) ^ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (DoubleOverVert I F) := Finite.of_fintype _
  rw [card_hom_eq_sum_condHomCount (s.toDoubleOver hI) G]
  exact Finset.sum_congr rfl fun ψ _ ↦ condHomCount_doubleOver_eq_sq F H hI G ψ

/-- When `F.label 0 = some u₀`, the vertices kept by `{0}` are precisely `{u₀}`. -/
theorem isKept_zero_iff {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) (u : V) : IsKept ({0} : Finset ℕ) F u ↔ u = u₀ := by
  simp only [isKept_iff, Finset.mem_singleton, exists_eq_left, hu₀, Option.some.injEq]
  exact eq_comm

/-- Label `0` of `doubleOver {0} F` when `F.label 0 = some u₀`. -/
theorem doubleOver_zero_label_zero {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) :
    (doubleOver ({0} : Finset ℕ) F).label 0 =
      some (.shared ⟨u₀, (isKept_iff ({0} : Finset ℕ) F u₀).mpr
        ⟨0, Finset.mem_singleton_self 0, hu₀⟩⟩) :=
  (doubleOverLabel_eq_some_iff ({0} : Finset ℕ) F 0 _).mpr
    ⟨Finset.mem_singleton_self 0, u₀, hu₀, rfl⟩

/-- Doubling $F$ at a vertex $u_0$ carrying label $0$ squares the rooted homomorphism count at
$u_0$. -/
theorem rootedHomCount_doubleOver_zero {V W : Type*}
    {F : PartLabeledGraph V} {u₀ : V} (hu₀ : F.label 0 = some u₀)
    (G : SimpleGraph W) (x : W) :
    rootedHomCount (doubleOver ({0} : Finset ℕ) F).graph
        (.shared ⟨u₀, (isKept_iff ({0} : Finset ℕ) F u₀).mpr
          ⟨0, Finset.mem_singleton_self 0, hu₀⟩⟩) G x =
      rootedHomCount F.graph u₀ G x ^ 2 := by
  have hkept₀ : IsKept ({0} : Finset ℕ) F u₀ :=
    (isKept_iff ({0} : Finset ℕ) F u₀).mpr ⟨0, Finset.mem_singleton_self 0, hu₀⟩
  let e : {Φ : (doubleOver ({0} : Finset ℕ) F).graph →g G // Φ (.shared ⟨u₀, hkept₀⟩) = x} ≃
      {φ : F.graph →g G // φ u₀ = x} × {φ : F.graph →g G // φ u₀ = x} :=
    { toFun := fun Φ ↦
        let p := doubleOverHomEquiv ({0} : Finset ℕ) F G Φ.1
        have hp1 : p.1.1 u₀ = x := by
          change Φ.1 (doubleOverLeftHom ({0} : Finset ℕ) F u₀) = x
          rw [doubleOverLeftHom_apply_of_isKept hkept₀]; exact Φ.2
        (⟨p.1.1, hp1⟩, ⟨p.1.2, (p.2 u₀ hkept₀).symm.trans hp1⟩)
      invFun := fun q ↦
        ⟨(doubleOverHomEquiv ({0} : Finset ℕ) F G).symm ⟨(q.1.1, q.2.1), fun u hu ↦ by
          rw [(isKept_zero_iff hu₀ u).mp hu]; exact q.1.2.trans q.2.2.symm⟩, q.1.2⟩
      left_inv := fun Φ ↦
        Subtype.ext ((doubleOverHomEquiv ({0} : Finset ℕ) F G).symm_apply_apply Φ.1)
      right_inv := fun q ↦ by
        have hp := (doubleOverHomEquiv ({0} : Finset ℕ) F G).apply_symm_apply
          ⟨(q.1.1, q.2.1), fun u hu ↦ by
            rw [(isKept_zero_iff hu₀ u).mp hu]; exact q.1.2.trans q.2.2.symm⟩
        exact Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) hp))
          (Subtype.ext (congrArg (fun z ↦ z.1.2) hp)) }
  rw [rootedHomCount_def, rootedHomCount_def, sq, ← Nat.card_prod]
  exact Nat.card_congr e

end Doubling

/-! ### 2. Leaf-Attachment Operation `attachLeaves` and Isomorphism `db_{0,1}(F') ≃ db_0(F)'` -/

section LeafAttachment

/-- Underlying simple graph of `attachLeaves k F`. -/
def attachLeavesGraph {V : Type*} (k : ℕ) (F : PartLabeledGraph V) :
    SimpleGraph (V ⊕ Fin k) where
  Adj
    | Sum.inl u, Sum.inl v => F.graph.Adj u v
    | Sum.inl u, Sum.inr _ => F.label 0 = some u
    | Sum.inr _, Sum.inl v => F.label 0 = some v
    | Sum.inr _, Sum.inr _ => False
  symm := by
    exact ⟨fun x y hxy ↦ by
      rcases x with u | j <;> rcases y with v | j'
      · exact hxy.symm
      · exact hxy
      · exact hxy
      · exact hxy⟩
  loopless := by
    exact ⟨fun x hx ↦ by
      rcases x with u | j
      · exact F.graph.loopless.irrefl _ hx
      · exact hx⟩

/-- Adjacency in `attachLeavesGraph k F` between two vertices of `F`. -/
@[simp]
theorem attachLeavesGraph_adj_inl_inl {V : Type*} (k : ℕ) (F : PartLabeledGraph V) (u v : V) :
    (attachLeavesGraph k F).Adj (Sum.inl u) (Sum.inl v) ↔ F.graph.Adj u v := by rfl

/-- Adjacency in `attachLeavesGraph k F` between a vertex of `F` and an attached leaf. -/
@[simp]
theorem attachLeavesGraph_adj_inl_inr {V : Type*} (k : ℕ) (F : PartLabeledGraph V) (u : V)
    (j : Fin k) :
    (attachLeavesGraph k F).Adj (Sum.inl u) (Sum.inr j) ↔ F.label 0 = some u := by rfl

/-- Adjacency in `attachLeavesGraph k F` between an attached leaf and a vertex of `F`. -/
@[simp]
theorem attachLeavesGraph_adj_inr_inl {V : Type*} (k : ℕ) (F : PartLabeledGraph V) (j : Fin k)
    (v : V) :
    (attachLeavesGraph k F).Adj (Sum.inr j) (Sum.inl v) ↔ F.label 0 = some v := by rfl

/-- Attached leaves in `attachLeavesGraph k F` form an independent set. -/
@[simp]
theorem attachLeavesGraph_adj_inr_inr {V : Type*} (k : ℕ) (F : PartLabeledGraph V)
    (j j' : Fin k) : ¬ (attachLeavesGraph k F).Adj (Sum.inr j) (Sum.inr j') := by
  change ¬ False; exact id

/-- Decidable adjacency instance on `attachLeavesGraph`. -/
instance instDecidableRelAttachLeavesGraph {V : Type*} [DecidableEq V] (k : ℕ)
    (F : PartLabeledGraph V) [DecidableRel F.graph.Adj] :
    DecidableRel (attachLeavesGraph k F).Adj
  | Sum.inl u, Sum.inl v => decidable_of_iff (F.graph.Adj u v)
      (attachLeavesGraph_adj_inl_inl k F u v).symm
  | Sum.inl u, Sum.inr j => decidable_of_iff (F.label 0 = some u)
      (attachLeavesGraph_adj_inl_inr k F u j).symm
  | Sum.inr j, Sum.inl v => decidable_of_iff (F.label 0 = some v)
      (attachLeavesGraph_adj_inr_inl k F j v).symm
  | Sum.inr j, Sum.inr j' => isFalse (attachLeavesGraph_adj_inr_inr k F j j')

private def attachLeavesLabel {V : Type*} (k : ℕ) (F : PartLabeledGraph V) (i : ℕ) :
    Option (V ⊕ Fin k) :=
  if i = 0 then (F.label 0).map Sum.inl
  else if h : i - 1 < k then some (Sum.inr ⟨i - 1, h⟩)
  else none

/-- Leaf-attachment operation $F^{(k)}$: adjoins $k$ new leaf vertices labeled $1, \dots, k$
connected to the vertex labeled $0$ in $F$ (when present), preserving label $0$ and clearing
all other labels of $F$. -/
def attachLeaves {V : Type*} (k : ℕ) (F : PartLabeledGraph V) : PartLabeledGraph (V ⊕ Fin k) where
  graph := attachLeavesGraph k F
  label := attachLeavesLabel k F
  label_injective := by
    intro i j w hi hj
    unfold attachLeavesLabel at hi hj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact hi0.trans hj0.symm
    · simp only [hi0, hj0, ↓reduceIte] at hi hj; split_ifs at hj
      cases hF0 : F.label 0 <;> simp [hF0] at hi hj; cases hi.trans hj.symm
    · simp only [hi0, hj0, ↓reduceIte] at hi hj; split_ifs at hi
      cases hF0 : F.label 0 <;> simp [hF0] at hi hj; cases hi.trans hj.symm
    · simp only [hi0, hj0, ↓reduceIte] at hi hj; split_ifs at hi; split_ifs at hj
      have hval := congrArg Fin.val (Sum.inr.inj (Option.some.inj (hi.trans hj.symm)))
      dsimp only at hval; omega

/-- Underlying graph of `attachLeaves k F`. -/
@[simp]
theorem attachLeaves_graph {V : Type*} (k : ℕ) (F : PartLabeledGraph V) :
    (attachLeaves k F).graph = attachLeavesGraph k F := by rfl

/-- Decidable adjacency instance on `(attachLeaves k F).graph`. -/
instance instDecidableRelAttachLeaves {V : Type*} [DecidableEq V] (k : ℕ)
    (F : PartLabeledGraph V) [DecidableRel F.graph.Adj] :
    DecidableRel (attachLeaves k F).graph.Adj :=
  fun x y ↦ decidable_of_iff ((attachLeavesGraph k F).Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (attachLeaves_graph k F)) x) y)).symm

/-- Label `0` in `attachLeaves k F` maps `F.label 0` along `Sum.inl`. -/
@[simp]
theorem attachLeaves_label_zero {V : Type*} (k : ℕ) (F : PartLabeledGraph V) :
    (attachLeaves k F).label 0 = (F.label 0).map Sum.inl := by
  change attachLeavesLabel k F 0 = _
  simp [attachLeavesLabel]

/-- Positive labels `i + 1` in `attachLeaves k F` name the `k` attached leaves. -/
@[simp]
theorem attachLeaves_label_succ {V : Type*} (k i : ℕ) (F : PartLabeledGraph V) :
    (attachLeaves k F).label (i + 1) = if h : i < k then some (Sum.inr ⟨i, h⟩) else none := by
  change attachLeavesLabel k F (i + 1) = _
  simp [attachLeavesLabel]

/-- Canonical inclusion homomorphism of $F$ into $F^{(k)}$. -/
def attachLeavesInlHom {V : Type*} (k : ℕ) (F : PartLabeledGraph V) :
    F.graph →g (attachLeaves k F).graph where
  toFun := Sum.inl
  map_rel' huv := by rw [attachLeaves_graph, attachLeavesGraph_adj_inl_inl]; exact huv

/-- `attachLeavesInlHom` evaluates as `Sum.inl`. -/
@[simp]
theorem attachLeavesInlHom_apply {V : Type*} (k : ℕ) (F : PartLabeledGraph V) (u : V) :
    attachLeavesInlHom k F u = Sum.inl u := by rfl

/-- Attaching a single leaf $F' = F^{(1)}$ to the vertex labeled $0$. -/
abbrev attachOne {V : Type*} (F : PartLabeledGraph V) : PartLabeledGraph (V ⊕ Fin 1) :=
  attachLeaves 1 F

/-- Definitional expansion of `attachOne`. -/
theorem attachOne_def {V : Type*} (F : PartLabeledGraph V) :
    attachOne F = attachLeaves 1 F := by rfl

/-- Attaching two leaves $F'' = F^{(2)}$ to the vertex labeled $0$. -/
abbrev attachTwo {V : Type*} (F : PartLabeledGraph V) : PartLabeledGraph (V ⊕ Fin 2) :=
  attachLeaves 2 F

/-- Definitional expansion of `attachTwo`. -/
theorem attachTwo_def {V : Type*} (F : PartLabeledGraph V) :
    attachTwo F = attachLeaves 2 F := by rfl

/-- The vertices of `attachTwo F` kept by `{1, 2}` are precisely the two attached leaves. -/
theorem isKept_one_two_attachTwo {V : Type*} {F : PartLabeledGraph V} (x : V ⊕ Fin 2) :
    IsKept ({1, 2} : Finset ℕ) (attachTwo F) x ↔ ∃ j : Fin 2, x = Sum.inr j := by
  simp only [isKept_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ by
    subst hj; fin_cases j; exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]⟩
  rintro ⟨i, rfl | rfl, hi⟩
  · exact ⟨0, (Option.some.inj hi).symm⟩
  · exact ⟨1, (Option.some.inj hi).symm⟩

private theorem isKept_zero_one_attachOne {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) (z : V ⊕ Fin 1) :
    IsKept ({0, 1} : Finset ℕ) (attachOne F) z ↔ z = Sum.inl u₀ ∨ z = Sum.inr 0 := by
  simp only [isKept_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl, hi⟩
    · simp only [attachOne, attachLeaves_label_zero, hu₀, Option.map_some,
        Option.some.injEq] at hi
      exact Or.inl hi.symm
    · simp only [attachOne, attachLeaves_label_succ, zero_lt_one, ↓reduceDIte,
        Option.some.injEq] at hi
      exact Or.inr hi.symm
  · rintro (rfl | rfl)
    · refine ⟨0, Or.inl rfl, ?_⟩
      simp [attachOne, hu₀]
    · exact ⟨1, Or.inr rfl, rfl⟩

/-- Graph isomorphism between $\mathrm{db}_{0,1}(F')$ and $\mathrm{db}_0(F)'$ when vertex $u_0$
carries label $0$ in $F$: doubling $F'$ over the attached edge $\{0, 1\}$ is isomorphic to
doubling $F$ at $0$ and then attaching a single leaf. -/
def doubleOverZeroOneAttachOneIso {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) :
    (doubleOver ({0, 1} : Finset ℕ) (attachOne F)).graph ≃g
      (attachOne (doubleOver ({0} : Finset ℕ) F)).graph := by
  have hk0 : IsKept ({0} : Finset ℕ) F u₀ :=
    (isKept_iff ({0} : Finset ℕ) F u₀).mpr ⟨0, Finset.mem_singleton_self 0, hu₀⟩
  have hk01_u : IsKept ({0, 1} : Finset ℕ) (attachOne F) (Sum.inl u₀) :=
    (isKept_zero_one_attachOne hu₀ _).mpr (Or.inl rfl)
  have hk01_l : IsKept ({0, 1} : Finset ℕ) (attachOne F) (Sum.inr 0) :=
    (isKept_zero_one_attachOne hu₀ _).mpr (Or.inr rfl)
  let toF : DoubleOverVert ({0, 1} : Finset ℕ) (attachOne F) →
      DoubleOverVert ({0} : Finset ℕ) F ⊕ Fin 1
    | .shared ⟨Sum.inl _, _⟩ => Sum.inl (.shared ⟨u₀, hk0⟩)
    | .shared ⟨Sum.inr j, _⟩ => Sum.inr j
    | .left ⟨Sum.inl u, hnu⟩ =>
        Sum.inl (.left ⟨u, fun h ↦ hnu ((isKept_zero_one_attachOne hu₀ _).mpr
          (Or.inl (congrArg Sum.inl ((isKept_zero_iff hu₀ u).mp h))))⟩)
    | .left ⟨Sum.inr j, hnu⟩ =>
        False.elim (hnu (by fin_cases j; exact hk01_l))
    | .right ⟨Sum.inl u, hnu⟩ =>
        Sum.inl (.right ⟨u, fun h ↦ hnu ((isKept_zero_one_attachOne hu₀ _).mpr
          (Or.inl (congrArg Sum.inl ((isKept_zero_iff hu₀ u).mp h))))⟩)
    | .right ⟨Sum.inr j, hnu⟩ =>
        False.elim (hnu (by fin_cases j; exact hk01_l))
  let invF : DoubleOverVert ({0} : Finset ℕ) F ⊕ Fin 1 →
      DoubleOverVert ({0, 1} : Finset ℕ) (attachOne F)
    | Sum.inl (.shared _) => .shared ⟨Sum.inl u₀, hk01_u⟩
    | Sum.inl (.left ⟨u, hnu⟩) =>
        .left ⟨Sum.inl u, fun h ↦ by
          rcases (isKept_zero_one_attachOne hu₀ _).mp h with h1 | h2
          · exact hnu ((isKept_zero_iff hu₀ u).mpr (Sum.inl.inj h1))
          · cases h2⟩
    | Sum.inl (.right ⟨u, hnu⟩) =>
        .right ⟨Sum.inl u, fun h ↦ by
          rcases (isKept_zero_one_attachOne hu₀ _).mp h with h1 | h2
          · exact hnu ((isKept_zero_iff hu₀ u).mpr (Sum.inl.inj h1))
          · cases h2⟩
    | Sum.inr _ => .shared ⟨Sum.inr 0, hk01_l⟩
  have hleft : ∀ x, invF (toF x) = x := by
    rintro (⟨u | j, hk⟩ | ⟨u | j, hnk⟩ | ⟨u | j, hnk⟩)
    · rcases (isKept_zero_one_attachOne hu₀ _).mp hk with h1 | h2
      · cases Sum.inl.inj h1; rfl
      · cases h2
    · fin_cases j; rfl
    · rfl
    · fin_cases j; exact False.elim (hnk hk01_l)
    · rfl
    · fin_cases j; exact False.elim (hnk hk01_l)
  have hright : ∀ y, toF (invF y) = y := by
    rintro ((⟨u, hk⟩ | ⟨u, hnk⟩ | ⟨u, hnk⟩) | j)
    · cases (isKept_zero_iff hu₀ u).mp hk; rfl
    · rfl
    · rfl
    · fin_cases j; rfl
  have hl0 : (doubleOver ({0} : Finset ℕ) F).label 0 = some (.shared ⟨u₀, hk0⟩) :=
    doubleOver_zero_label_zero hu₀
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_⟩
  suffices hadj : ∀ a b,
      (attachOne (doubleOver ({0} : Finset ℕ) F)).graph.Adj a b ↔
        (doubleOver ({0, 1} : Finset ℕ) (attachOne F)).graph.Adj (invF a) (invF b) by
    intro x y
    change (attachOne (doubleOver ({0} : Finset ℕ) F)).graph.Adj (toF x) (toF y) ↔ _
    rw [hadj, hleft x, hleft y]
  rintro ((⟨u, hu⟩ | ⟨u, hnu⟩ | ⟨u, hnu⟩) | j) ((⟨v, hv⟩ | ⟨v, hnv⟩ | ⟨v, hnv⟩) | j')
  · cases (isKept_zero_iff hu₀ u).mp hu; cases (isKept_zero_iff hu₀ v).mp hv; rfl
  · cases (isKept_zero_iff hu₀ u).mp hu; rfl
  · cases (isKept_zero_iff hu₀ u).mp hu; rfl
  · cases (isKept_zero_iff hu₀ u).mp hu; fin_cases j'
    simp [invF, hu₀, hl0]
  · cases (isKept_zero_iff hu₀ v).mp hv; rfl
  · rfl
  · rfl
  · fin_cases j'
    simp only [attachOne, attachLeaves_graph, attachLeavesGraph_adj_inl_inr, hl0,
      invF, doubleOver_graph, doubleOverGraph_adj_left_shared]
    exact Iff.intro (fun h ↦ by cases h)
      (fun h ↦ False.elim (hnu ((isKept_zero_iff hu₀ u).mpr (Option.some.inj (h.symm.trans hu₀)))))
  · cases (isKept_zero_iff hu₀ v).mp hv; rfl
  · rfl
  · rfl
  · fin_cases j'
    simp only [attachOne, attachLeaves_graph, attachLeavesGraph_adj_inl_inr, hl0,
      invF, doubleOver_graph, doubleOverGraph_adj_right_shared]
    exact Iff.intro (fun h ↦ by cases h)
      (fun h ↦ False.elim (hnu ((isKept_zero_iff hu₀ u).mpr (Option.some.inj (h.symm.trans hu₀)))))
  · cases (isKept_zero_iff hu₀ v).mp hv; fin_cases j
    simp [invF, hu₀, hl0]
  · fin_cases j
    simp only [attachOne, attachLeaves_graph, attachLeavesGraph_adj_inr_inl, hl0,
      invF, doubleOver_graph, doubleOverGraph_adj_shared_left]
    exact Iff.intro (fun h ↦ by cases h)
      (fun h ↦ False.elim (hnv ((isKept_zero_iff hu₀ v).mpr (Option.some.inj (h.symm.trans hu₀)))))
  · fin_cases j
    simp only [attachOne, attachLeaves_graph, attachLeavesGraph_adj_inr_inl, hl0,
      invF, doubleOver_graph, doubleOverGraph_adj_shared_right]
    exact Iff.intro (fun h ↦ by cases h)
      (fun h ↦ False.elim (hnv ((isKept_zero_iff hu₀ v).mpr (Option.some.inj (h.symm.trans hu₀)))))
  · fin_cases j; fin_cases j'
    simp [invF]

private def attachLeavesHomEquiv {V W : Type*} {k : ℕ} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) (G : SimpleGraph W) :
    ((attachLeaves k F).graph →g G) ≃
      Σ φ : F.graph →g G, (Fin k → {y : W // G.Adj (φ u₀) y}) where
  toFun Φ :=
    ⟨Φ.comp (attachLeavesInlHom k F), fun j ↦ ⟨Φ (Sum.inr j), by
      have h : (attachLeaves k F).graph.Adj (Sum.inl u₀) (Sum.inr j) := by
        rw [attachLeaves_graph, attachLeavesGraph_adj_inl_inr]; exact hu₀
      exact Φ.map_rel h⟩⟩
  invFun p :=
    { toFun := Sum.elim p.1 (fun j ↦ (p.2 j).1)
      map_rel' {x y} hxy := by
        rw [attachLeaves_graph] at hxy
        rcases x with u | j <;> rcases y with v | j'
        · exact p.1.map_rel hxy
        · rw [attachLeavesGraph_adj_inl_inr] at hxy
          cases Option.some.inj (hu₀.symm.trans hxy); exact (p.2 j').2
        · rw [attachLeavesGraph_adj_inr_inl] at hxy
          cases Option.some.inj (hu₀.symm.trans hxy); exact (p.2 j).2.symm
        · exact False.elim (attachLeavesGraph_adj_inr_inr k F j j' hxy) }
  left_inv Φ := by ext x; rcases x with u | j <;> rfl
  right_inv _ := by ext <;> rfl

/-- Rooted homomorphism count of $F^{(k)}$ at $u_0$ multiplies the rooted count of $F$ by
$\deg_G(x)^k$. -/
theorem rootedHomCount_attachLeaves {V W : Type*} [Fintype W] {k : ℕ}
    {F : PartLabeledGraph V} {u₀ : V} (hu₀ : F.label 0 = some u₀)
    (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) :
    rootedHomCount (attachLeaves k F).graph (Sum.inl u₀) G x =
      rootedHomCount F.graph u₀ G x * G.degree x ^ k := by
  let e₁ : {Φ : (attachLeaves k F).graph →g G // Φ (Sum.inl u₀) = x} ≃
      {φ : F.graph →g G // φ u₀ = x} × (Fin k → {y : W // G.Adj x y}) :=
    { toFun := fun Φ ↦
        let q := attachLeavesHomEquiv hu₀ G Φ.1
        (⟨q.1, Φ.2⟩, fun j ↦ ⟨(q.2 j).1, Φ.2 ▸ (q.2 j).2⟩)
      invFun := fun p ↦
        ⟨(attachLeavesHomEquiv hu₀ G).symm ⟨p.1.1, fun j ↦ ⟨(p.2 j).1, p.1.2.symm ▸ (p.2 j).2⟩⟩,
          p.1.2⟩
      left_inv := fun Φ ↦ by ext z; rcases z with u | j <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  rw [rootedHomCount_def, rootedHomCount_def, Nat.card_congr e₁, Nat.card_prod, Nat.card_fun,
    Nat.card_fin]
  congr 1
  rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (G.mem_neighborFinset x y).symm)

/-- Total homomorphism count of $F^{(k)}$ into $G$ decomposed by target root vertex $x$. -/
theorem card_attachLeaves_hom {V W : Type*} [Finite V] [Fintype W] {k : ℕ}
    {F : PartLabeledGraph V} {u₀ : V} (hu₀ : F.label 0 = some u₀)
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card ((attachLeaves k F).graph →g G) =
      ∑ x : W, rootedHomCount F.graph u₀ G x * G.degree x ^ k := by
  have := Fintype.ofFinite V
  rw [← sum_rootedHomCount_eq_card_hom (attachLeaves k F).graph (Sum.inl u₀) G]
  exact Finset.sum_congr rfl fun x _ ↦ rootedHomCount_attachLeaves hu₀ G x

end LeafAttachment

/-! ### 3. Base Labeled Graphs `e`, `P₂`, `C₄` and Conditional Identities -/

section BaseBuildingBlocks

/-- Single-edge partially labeled graph $e = v'$ with endpoints labeled $0$ and $1$. -/
def singleEdge : PartLabeledGraph (Fin 1 ⊕ Fin 1) := attachOne singleVertex

/-- Definitional expansion of `singleEdge`. -/
theorem singleEdge_def : singleEdge = attachOne singleVertex := by rfl

/-- Graph isomorphism between `singleEdge.graph` and the complete graph on `Fin 2`. -/
def singleEdgeIsoTopTwo : singleEdge.graph ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := by
        rintro (u | j)
        · fin_cases u; rfl
        · fin_cases j; rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    rw [singleEdge_def, attachOne, attachLeaves_graph]
    rcases a with u | j <;> rcases b with v | j'
    · fin_cases u; fin_cases v; simp
    · fin_cases u; fin_cases j'; simp
    · fin_cases j; fin_cases v; simp
    · fin_cases j; fin_cases j'; simp

/-- Path of length two $P_2 = v''$ with center labeled $0$ and leaves labeled $1, 2$. -/
def pathTwo : PartLabeledGraph (Fin 1 ⊕ Fin 2) := attachTwo singleVertex

/-- Definitional expansion of `pathTwo`. -/
theorem pathTwo_def : pathTwo = attachTwo singleVertex := by rfl

/-- Four-cycle partially labeled graph $C_4 = \mathrm{db}_{1,2}(v'')$ obtained by doubling $P_2$
over its leaf labels $\{1, 2\}$. -/
def fourCycle : PartLabeledGraph (DoubleOverVert ({1, 2} : Finset ℕ) pathTwo) :=
  doubleOver ({1, 2} : Finset ℕ) pathTwo

/-- Definitional expansion of `fourCycle`. -/
theorem fourCycle_def : fourCycle = doubleOver ({1, 2} : Finset ℕ) pathTwo := by rfl

private theorem pathTwo_isKept_inr_zero :
    IsKept ({1, 2} : Finset ℕ) pathTwo (Sum.inr 0) := by
  rw [pathTwo_def, isKept_one_two_attachTwo]; exact ⟨0, rfl⟩

private theorem pathTwo_isKept_inr_one :
    IsKept ({1, 2} : Finset ℕ) pathTwo (Sum.inr 1) := by
  rw [pathTwo_def, isKept_one_two_attachTwo]; exact ⟨1, rfl⟩

private theorem pathTwo_not_isKept_inl :
    ¬ IsKept ({1, 2} : Finset ℕ) pathTwo (Sum.inl 0) := by
  rw [pathTwo_def, isKept_one_two_attachTwo]; rintro ⟨_, hj⟩; cases hj

private theorem pathTwo_adj_inl_inr (j : Fin 2) :
    pathTwo.graph.Adj (Sum.inl 0) (Sum.inr j) := by
  rw [pathTwo_def, attachTwo, attachLeaves_graph, attachLeavesGraph_adj_inl_inr]
  exact singleVertex_label_zero

private theorem pathTwo_adj_inr_inl (j : Fin 2) :
    pathTwo.graph.Adj (Sum.inr j) (Sum.inl 0) :=
  (pathTwo_adj_inl_inr j).symm

private theorem pathTwo_not_adj_inr_inr (j j' : Fin 2) :
    ¬ pathTwo.graph.Adj (Sum.inr j) (Sum.inr j') := by
  rw [pathTwo_def, attachTwo, attachLeaves_graph]
  exact attachLeavesGraph_adj_inr_inr 2 singleVertex j j'

private def fourCycleToFin4 : DoubleOverVert ({1, 2} : Finset ℕ) pathTwo → Fin 4
  | .shared ⟨Sum.inr 0, _⟩ => 1
  | .shared ⟨Sum.inr 1, _⟩ => 3
  | .shared ⟨Sum.inl u, hu⟩ => False.elim (by fin_cases u; exact pathTwo_not_isKept_inl hu)
  | .left _ => 0
  | .right _ => 2

private def fin4ToFourCycle : Fin 4 → DoubleOverVert ({1, 2} : Finset ℕ) pathTwo
  | 0 => .left ⟨Sum.inl 0, pathTwo_not_isKept_inl⟩
  | 1 => .shared ⟨Sum.inr 0, pathTwo_isKept_inr_zero⟩
  | 2 => .right ⟨Sum.inl 0, pathTwo_not_isKept_inl⟩
  | 3 => .shared ⟨Sum.inr 1, pathTwo_isKept_inr_one⟩

/-- Graph isomorphism between `fourCycle.graph` and `SimpleGraph.cycleGraph 4`, sending the left
center to `0`, the two shared leaf vertices to `1` and `3`, and the right center to `2`. -/
def fourCycleIsoCycleFour : fourCycle.graph ≃g SimpleGraph.cycleGraph 4 where
  toEquiv :=
    { toFun := fourCycleToFin4
      invFun := fin4ToFourCycle
      left_inv := by
        rintro (⟨u | j, hw⟩ | ⟨u | j, hnw⟩ | ⟨u | j, hnw⟩)
        · fin_cases u; exact False.elim (pathTwo_not_isKept_inl hw)
        · fin_cases j <;> rfl
        · fin_cases u; rfl
        · exact False.elim (hnw (by rw [pathTwo_def, isKept_one_two_attachTwo]; exact ⟨j, rfl⟩))
        · fin_cases u; rfl
        · exact False.elim (hnw (by rw [pathTwo_def, isKept_one_two_attachTwo]; exact ⟨j, rfl⟩))
      right_inv := by intro i; fin_cases i <;> rfl }
  map_rel_iff' := by
    suffices h : ∀ a b : Fin 4,
        (SimpleGraph.cycleGraph 4).Adj a b ↔ fourCycle.graph.Adj (fin4ToFourCycle a)
          (fin4ToFourCycle b) by
      intro x y
      change (SimpleGraph.cycleGraph 4).Adj (fourCycleToFin4 x) (fourCycleToFin4 y) ↔ _
      rw [h]
      have hl : ∀ z : DoubleOverVert ({1, 2} : Finset ℕ) pathTwo,
          fin4ToFourCycle (fourCycleToFin4 z) = z := by
        rintro (⟨u | j, hw⟩ | ⟨u | j, hnw⟩ | ⟨u | j, hnw⟩)
        · fin_cases u; exact False.elim (pathTwo_not_isKept_inl hw)
        · fin_cases j <;> rfl
        · fin_cases u; rfl
        · exact False.elim (hnw (by rw [pathTwo_def, isKept_one_two_attachTwo]; exact ⟨j, rfl⟩))
        · fin_cases u; rfl
        · exact False.elim (hnw (by rw [pathTwo_def, isKept_one_two_attachTwo]; exact ⟨j, rfl⟩))
      rw [hl x, hl y]
    intro a b
    rw [fourCycle_def, doubleOver_graph]
    fin_cases a <;> fin_cases b <;>
      simp only [fin4ToFourCycle, SimpleGraph.cycleGraph_adj, doubleOverGraph_adj_shared_shared,
        doubleOverGraph_adj_shared_left, doubleOverGraph_adj_shared_right,
        doubleOverGraph_adj_left_shared, doubleOverGraph_adj_left_right,
        doubleOverGraph_adj_right_shared, doubleOverGraph_adj_right_left,
        pathTwo_adj_inl_inr, pathTwo_adj_inr_inl, pathTwo_not_adj_inr_inr,
        SimpleGraph.irrefl, iff_true, iff_false] <;>
      decide

/-- Label-respecting inclusion of `singleVertex` into `singleEdge`. -/
def labelSubgraph_singleVertex_singleEdge : LabelSubgraph singleVertex singleEdge where
  toHom :=
    { toFun := Sum.inl
      map_rel' {a b} hab := by
        rw [singleVertex_graph] at hab; exact False.elim hab }
  map_label {i u} hu := by
    rw [singleVertex_label_apply] at hu
    split_ifs at hu with hi0
    subst hi0; cases Option.some.inj hu.symm
    rw [singleEdge_def, attachOne, attachLeaves_label_zero, singleVertex_label_zero]; rfl
  every_labeled u := by fin_cases u; exact ⟨0, by simp⟩

/-- Label-respecting inclusion of `singleVertex` into `pathTwo`. -/
def labelSubgraph_singleVertex_pathTwo : LabelSubgraph singleVertex pathTwo where
  toHom :=
    { toFun := Sum.inl
      map_rel' {a b} hab := by
        rw [singleVertex_graph] at hab; exact False.elim hab }
  map_label {i u} hu := by
    rw [singleVertex_label_apply] at hu
    split_ifs at hu with hi0
    subst hi0; cases Option.some.inj hu.symm
    rw [pathTwo_def, attachTwo, attachLeaves_label_zero, singleVertex_label_zero]; rfl
  every_labeled u := by fin_cases u; exact ⟨0, by simp⟩

/-- Label-respecting inclusion of `disconnectedPair` into `attachTwo F` for any `F`. -/
def labelSubgraph_disconnectedPair_attachTwo {V : Type*} (F : PartLabeledGraph V) :
    LabelSubgraph disconnectedPair (attachTwo F) where
  toHom :=
    { toFun := Sum.inr
      map_rel' {a b} h := by
        rw [disconnectedPair_graph] at h; exact False.elim h }
  map_label {i j} hj := by
    rw [disconnectedPair_label_apply] at hj
    split_ifs at hj with hi1 hi2
    · subst hi1; cases Option.some.inj hj.symm; exact attachLeaves_label_succ 2 0 F
    · subst hi2; cases Option.some.inj hj.symm; exact attachLeaves_label_succ 2 1 F
  every_labeled j := by fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]

/-- Label-respecting inclusion of `disconnectedPair` into `pathTwo`. -/
def labelSubgraph_disconnectedPair_pathTwo : LabelSubgraph disconnectedPair pathTwo :=
  labelSubgraph_disconnectedPair_attachTwo singleVertex

/-- Label-respecting inclusion of `singleEdge` into `attachOne F` whenever `F.label 0 = some u₀`. -/
def labelSubgraph_singleEdge_attachOne {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) : LabelSubgraph singleEdge (attachOne F) where
  toHom :=
    { toFun := Sum.elim (fun _ ↦ Sum.inl u₀) Sum.inr
      map_rel' {a b} hab := by
        rw [singleEdge_def, attachOne, attachLeaves_graph] at hab
        rw [attachLeaves_graph]
        rcases a with u | j <;> rcases b with v | j'
        · rw [attachLeavesGraph_adj_inl_inl, singleVertex_graph] at hab; exact False.elim hab
        · dsimp only [Sum.elim_inl, Sum.elim_inr]
          rw [attachLeavesGraph_adj_inl_inr]; exact hu₀
        · dsimp only [Sum.elim_inl, Sum.elim_inr]
          rw [attachLeavesGraph_adj_inr_inl]; exact hu₀
        · exact False.elim (attachLeavesGraph_adj_inr_inr 1 singleVertex j j' hab) }
  map_label {i z} hz := by
    rw [singleEdge_def, attachOne] at hz
    rcases i with _ | (_ | i)
    · rw [attachLeaves_label_zero, singleVertex_label_zero] at hz
      cases Option.some.inj hz.symm
      change (attachLeaves 1 F).label 0 = some (Sum.inl u₀)
      rw [attachLeaves_label_zero, hu₀]; rfl
    · rw [attachLeaves_label_succ] at hz
      simp only [zero_lt_one, ↓reduceDIte, Option.some.injEq] at hz
      subst hz; exact attachLeaves_label_succ 1 0 F
    · rw [attachLeaves_label_succ] at hz
      simp at hz
  every_labeled z := by
    rcases z with u | j
    · fin_cases u; exact ⟨0, by simp [singleEdge_def, attachOne]⟩
    · fin_cases j; exact ⟨1, by simp [singleEdge_def, attachOne]⟩

/-- Labels carried by `singleEdge` are precisely `{0, 1}`. -/
theorem mem_zero_one_iff_singleEdge_label_isSome (i : ℕ) :
    i ∈ ({0, 1} : Finset ℕ) ↔ (singleEdge.label i).isSome := by
  rw [singleEdge_def, attachOne]
  rcases i with _ | (_ | i) <;> simp

/-- Labels carried by `disconnectedPair` are precisely `{1, 2}`. -/
theorem mem_one_two_iff_disconnectedPair_label_isSome (i : ℕ) :
    i ∈ ({1, 2} : Finset ℕ) ↔ (disconnectedPair.label i).isSome := by
  simp only [Finset.mem_insert, Finset.mem_singleton, disconnectedPair_label_apply]
  rcases i with _ | _ | _ | _ <;> simp

/-- Conditional homomorphism identity $\#\{P_2 \mid v\}(\psi) = \#\{e \mid v\}(\psi)^2$. -/
theorem condHomCount_pathTwo_singleVertex_eq_sq {W : Type*} (G : SimpleGraph W)
    (ψ : singleVertex.graph →g G) :
    condHomCount pathTwo singleVertex G ψ = condHomCount singleEdge singleVertex G ψ ^ 2 := by
  rw [condHomCount_def, condHomCount_def, sq, ← Nat.card_prod]
  have hp0 : pathTwo.label 0 = some (Sum.inl 0) := by rw [pathTwo_def]; simp
  have he0 : singleEdge.label 0 = some (Sum.inl 0) := by rw [singleEdge_def]; simp
  have hv0 : singleVertex.label 0 = some 0 := singleVertex_label_zero
  have hadjP0 : pathTwo.graph.Adj (Sum.inl 0) (Sum.inr 0) := pathTwo_adj_inl_inr 0
  have hadjP1 : pathTwo.graph.Adj (Sum.inl 0) (Sum.inr 1) := pathTwo_adj_inl_inr 1
  have hadjE : singleEdge.graph.Adj (Sum.inl 0) (Sum.inr 0) := by
    rw [singleEdge_def, attachOne, attachLeaves_graph, attachLeavesGraph_adj_inl_inr]
    exact singleVertex_label_zero
  let mkEdge (x y : W) (hxy : G.Adj x y) : singleEdge.graph →g G :=
    { toFun := Sum.elim (fun _ ↦ x) (fun _ ↦ y)
      map_rel' {a b} hab := by
        rw [singleEdge_def, attachOne, attachLeaves_graph] at hab
        rcases a with u | j <;> rcases b with v | j'
        · rw [attachLeavesGraph_adj_inl_inl, singleVertex_graph] at hab; exact False.elim hab
        · exact hxy
        · exact hxy.symm
        · exact False.elim (attachLeavesGraph_adj_inr_inr 1 singleVertex j j' hab) }
  let mkPath (x y₁ y₂ : W) (h₁ : G.Adj x y₁) (h₂ : G.Adj x y₂) : pathTwo.graph →g G :=
    { toFun := Sum.elim (fun _ ↦ x) ![y₁, y₂]
      map_rel' {a b} hab := by
        rw [pathTwo_def, attachTwo, attachLeaves_graph] at hab
        rcases a with u | j <;> rcases b with v | j'
        · rw [attachLeavesGraph_adj_inl_inl, singleVertex_graph] at hab; exact False.elim hab
        · fin_cases j'; exacts [h₁, h₂]
        · fin_cases j; exacts [h₁.symm, h₂.symm]
        · exact False.elim (attachLeavesGraph_adj_inr_inr 2 singleVertex j j' hab) }
  refine Nat.card_congr
    { toFun := fun Φ ↦
        have h0 : Φ.1 (Sum.inl 0) = ψ 0 := Φ.2 hp0 hv0
        have hadj0 : G.Adj (ψ 0) (Φ.1 (Sum.inr 0)) := h0 ▸ Φ.1.map_rel hadjP0
        have hadj1 : G.Adj (ψ 0) (Φ.1 (Sum.inr 1)) := h0 ▸ Φ.1.map_rel hadjP1
        (⟨mkEdge (ψ 0) (Φ.1 (Sum.inr 0)) hadj0, fun i u₁ u₂ hE hV ↦ by
            rw [singleVertex_label_apply] at hV
            split_ifs at hV with hi0
            subst hi0; cases Option.some.inj (hE.symm.trans he0)
            cases Option.some.inj hV.symm; rfl⟩,
         ⟨mkEdge (ψ 0) (Φ.1 (Sum.inr 1)) hadj1, fun i u₁ u₂ hE hV ↦ by
            rw [singleVertex_label_apply] at hV
            split_ifs at hV with hi0
            subst hi0; cases Option.some.inj (hE.symm.trans he0)
            cases Option.some.inj hV.symm; rfl⟩)
      invFun := fun q ↦
        have h1 : q.1.1 (Sum.inl 0) = ψ 0 := q.1.2 he0 hv0
        have h2 : q.2.1 (Sum.inl 0) = ψ 0 := q.2.2 he0 hv0
        have hadj1 : G.Adj (ψ 0) (q.1.1 (Sum.inr 0)) := h1 ▸ q.1.1.map_rel hadjE
        have hadj2 : G.Adj (ψ 0) (q.2.1 (Sum.inr 0)) := h2 ▸ q.2.1.map_rel hadjE
        ⟨mkPath (ψ 0) (q.1.1 (Sum.inr 0)) (q.2.1 (Sum.inr 0)) hadj1 hadj2,
          fun i u₁ u₂ hP hV ↦ by
            rw [singleVertex_label_apply] at hV
            split_ifs at hV with hi0
            subst hi0; cases Option.some.inj (hP.symm.trans hp0)
            cases Option.some.inj hV.symm; rfl⟩
      left_inv := fun Φ ↦ by
        apply Subtype.ext; ext z; rcases z with u | j
        · fin_cases u; exact (Φ.2 hp0 hv0).symm
        · fin_cases j <;> rfl
      right_inv := fun q ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext z <;> rcases z with u | j
        · fin_cases u; exact (q.1.2 he0 hv0).symm
        · fin_cases j; rfl
        · fin_cases u; exact (q.2.2 he0 hv0).symm
        · fin_cases j; rfl }

/-- Conditional homomorphism identity $\#\{C_4 \mid \overline{e}\}(\psi) =
\#\{P_2 \mid \overline{e}\}(\psi)^2$. -/
theorem condHomCount_fourCycle_disconnectedPair_eq_sq {W : Type*} (G : SimpleGraph W)
    (ψ : disconnectedPair.graph →g G) :
    condHomCount fourCycle disconnectedPair G ψ =
      condHomCount pathTwo disconnectedPair G ψ ^ 2 := by
  rw [fourCycle_def]
  exact condHomCount_doubleOver_eq_sq pathTwo disconnectedPair
    mem_one_two_iff_disconnectedPair_label_isSome G ψ

end BaseBuildingBlocks

end Papers.arxiv_2312_05969
