module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Tactic.FinCases

/-!
# Attack Trees, Attacks, Structure Functions, and Sub-Attack Trees

Formalizes the foundational attack-tree model of Lopuhaä-Zwakenberg and Stoelinga
(*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`, Section 3):

- **Attack trees (`AttackTree`)**: rooted finite/general directed acyclic graphs `(V, graph)` with
  root `root` and node types `NodeType` (`bas`, `or`, `and`) such that a node has type `bas` if and
  only if it is a sink (leaf) of `graph`.
- **Treelike and binary attack trees**: `AttackTree.IsTreelike` (reusing `Digraph.IsOutForest` and
  proved equivalent to `Digraph.IsRootedTree` via `isTreelike_iff_isRootedTree`) and
  `AttackTree.IsBinary` (`|(T.children v)| ∈ {0, 2}`).
- **Attacks and structure function**: `AttackTree.Attack` (`T.Bas → Bool` with pointwise partial
  order `≤`) and `AttackTree.structureFun`, defined by well-founded recursion along reverse
  reachability in the DAG, together with monotonicity (`structureFun_mono`), all-zero evaluation
  (`structureFun_bot`), and sub-attack-tree restriction (`AttackTree.subtree`).

## Main declarations

- `Papers.arxiv_2304_05812.NodeType`
- `Papers.arxiv_2304_05812.AttackTree`
- `Papers.arxiv_2304_05812.AttackTree.Bas`, `Papers.arxiv_2304_05812.AttackTree.children`
- `Papers.arxiv_2304_05812.AttackTree.IsTreelike`,
  `Papers.arxiv_2304_05812.AttackTree.isTreelike_iff_isRootedTree`,
  `Papers.arxiv_2304_05812.AttackTree.IsBinary`
- `Papers.arxiv_2304_05812.AttackTree.Attack`,
  `Papers.arxiv_2304_05812.AttackTree.structureFun`
- `Papers.arxiv_2304_05812.AttackTree.subtreeNodes`,
  `Papers.arxiv_2304_05812.AttackTree.subtree`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 3):
  - Definition 1 (`camready_heavy.tex:317`): `NodeType`, `AttackTree`, `AttackTree.Bas`,
    `AttackTree.children`, `AttackTree.IsTreelike`
  - Definition 2 (`camready_heavy.tex:329`): `AttackTree.Attack`
  - Definition 3 (`camready_heavy.tex:340`): `AttackTree.structureFun`, `structureFun_bas`,
    `structureFun_or`, `structureFun_and`
  - Section 6 / Appendix E: `AttackTree.IsBinary`,
    `AttackTree.subtreeNodes`, `AttackTree.subtree`, `disjoint_subtreeNodes_of_isTreelike`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

/-- Type of a node in an attack tree: basic attack step (`bas`), disjunctive gate (`or`), or
conjunctive gate (`and`). -/
inductive NodeType : Type
  | bas
  | or
  | and
  deriving DecidableEq, Repr

/-- Canonical equivalence between `NodeType` and `Fin 3`. -/
@[expose] def nodeTypeEquivFinThree : NodeType ≃ Fin 3 where
  toFun
    | .bas => 0
    | .or => 1
    | .and => 2
  invFun
    | ⟨0, _⟩ => .bas
    | ⟨1, _⟩ => .or
    | ⟨2, _⟩ => .and
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance for `NodeType`. -/
instance instFintypeNodeType : Fintype NodeType :=
  Fintype.ofEquiv (Fin 3) nodeTypeEquivFinThree.symm

/-- An attack tree `T = (V, E)` on vertex type `V`: a rooted directed acyclic graph where each
node `v` has a type `nodeType v ∈ {bas, or, and}` such that `nodeType v = bas` if and only if
`v` is a leaf (sink). -/
@[ext]
structure AttackTree (V : Type*) where
  /-- Directed edge relation `(u, v)` meaning `v` is a child of `u`. -/
  graph : Digraph V
  /-- Distinguished root node `R_T`. -/
  root : V
  /-- Type label `γ(v)` of each node `v`. -/
  nodeType : V → NodeType
  /-- Directed acyclicity of `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Every node is reachable from `root` along directed paths. -/
  reachable_from_root : ∀ v : V, ReflTransGen graph.Adj root v
  /-- A node is a basic attack step iff it is a sink (has no children). -/
  bas_iff_isSink : ∀ v : V, nodeType v = .bas ↔ graph.IsSink v

namespace AttackTree

section General
variable {V : Type*}

/-- The subtype of basic attack steps (leaves) of an attack tree `T`. -/
abbrev Bas (T : AttackTree V) : Type _ := {v : V // T.nodeType v = .bas}

/-- Definitional unfolding of `AttackTree.Bas`. -/
lemma bas_def (T : AttackTree V) : T.Bas = {v : V // T.nodeType v = .bas} := rfl

/-- Finite type instance for basic attack steps `T.Bas`. -/
instance instFintypeBas (T : AttackTree V) [Fintype V] : Fintype T.Bas :=
  Subtype.fintype (fun v ↦ T.nodeType v = .bas)

/-- Decidable equality instance for basic attack steps `T.Bas`. -/
instance instDecidableEqBas (T : AttackTree V) [DecidableEq V] : DecidableEq T.Bas :=
  Subtype.instDecidableEq

/-- The root of an attack tree is a source (has no incoming arcs). -/
theorem isSource_root (T : AttackTree V) : T.graph.IsSource T.root := by
  intro u hu
  exact T.acyclic u (TransGen.head' hu (T.reachable_from_root u))

/-- Every finite attack tree has at least one basic attack step (leaf). -/
theorem nonempty_bas (T : AttackTree V) [Finite V] : Nonempty T.Bas := by
  obtain ⟨l, hl, _⟩ := T.acyclic.exists_isSink_reflTransGen T.root
  exact ⟨⟨l, (T.bas_iff_isSink l).mpr hl⟩⟩

/-- An attack tree is *treelike* when its underlying digraph is an out-forest (equivalently, a
rooted tree directed away from `root`). -/
@[expose] def IsTreelike (T : AttackTree V) : Prop := T.graph.IsOutForest

/-- Definitional unfolding of `AttackTree.IsTreelike`. -/
lemma isTreelike_def (T : AttackTree V) : T.IsTreelike = T.graph.IsOutForest := by rfl

/-- Characterization of `AttackTree.IsTreelike`. -/
@[simp, grind =]
theorem isTreelike_iff {T : AttackTree V} : T.IsTreelike ↔ T.graph.IsOutForest := by rfl

private lemma reachable_toSimpleGraphInclusive_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : D.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · subst heq; exact ih
    · exact ih.trans (SimpleGraph.Adj.reachable (by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨heq, .inl hbc⟩))

/-- An attack tree is treelike if and only if its underlying digraph is a `Digraph.IsRootedTree`. -/
theorem isTreelike_iff_isRootedTree (T : AttackTree V) [Nonempty V] :
    T.IsTreelike ↔ T.graph.IsRootedTree := by
  refine ⟨fun h ↦ ⟨⟨h.isOriented, ⟨⟨fun u v ↦ ?_⟩, h.isAcyclic_toSimpleGraphInclusive⟩⟩,
      fun v ↦ h.inNeighborSet_subsingleton v⟩,
    fun h ↦ ⟨h.isAcyclic, fun u₁ u₂ v h₁ h₂ ↦ h.2 v h₁ h₂⟩⟩
  exact (reachable_toSimpleGraphInclusive_of_reflTransGen (T.reachable_from_root u)).symm.trans
    (reachable_toSimpleGraphInclusive_of_reflTransGen (T.reachable_from_root v))

/-- An attack on `T` is a Boolean assignment `x : T.Bas → Bool` indicating which basic attack
steps are activated. -/
abbrev Attack (T : AttackTree V) : Type _ := T.Bas → Bool

/-- Definitional unfolding of `AttackTree.Attack`. -/
lemma attack_def (T : AttackTree V) : T.Attack = (T.Bas → Bool) := rfl

end General

section FiniteChildren
variable {V : Type*}

/-- The finite set `Ch(v) = {w | (v, w) ∈ E}` of children of node `v`. -/
noncomputable def children [Fintype V] (T : AttackTree V) (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ T.graph.Adj v w) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `AttackTree.children`. -/
lemma children_def [Fintype V] (T : AttackTree V) (v : V) :
    T.children v = @Finset.filter V (fun w ↦ T.graph.Adj v w) (Classical.decPred _) Finset.univ :=
  by rfl

/-- Membership characterization for `AttackTree.children`. -/
@[simp, grind =]
theorem mem_children_iff [Fintype V] {T : AttackTree V} {v w : V} :
    w ∈ T.children v ↔ T.graph.Adj v w := by
  simp [children_def]

/-- A node has no children if and only if its type is `NodeType.bas`. -/
theorem children_eq_empty_iff [Fintype V] {T : AttackTree V} {v : V} :
    T.children v = ∅ ↔ T.nodeType v = .bas := by
  rw [T.bas_iff_isSink v, Digraph.isSink_iff, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_children_iff]

/-- Every non-BAS internal node has at least one child. -/
theorem nonempty_children_of_ne_bas [Fintype V] {T : AttackTree V} {v : V}
    (hv : T.nodeType v ≠ .bas) : (T.children v).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, children_eq_empty_iff]
  exact hv

/-- An attack tree is *binary* if every node has either `0` or `2` children. -/
@[expose] def IsBinary [Fintype V] (T : AttackTree V) : Prop :=
  ∀ v : V, (T.children v).card = 0 ∨ (T.children v).card = 2

/-- Definitional unfolding of `AttackTree.IsBinary`. -/
lemma isBinary_def [Fintype V] (T : AttackTree V) :
    T.IsBinary = ∀ v : V, (T.children v).card = 0 ∨ (T.children v).card = 2 := by rfl

/-- Characterization of `AttackTree.IsBinary`. -/
@[simp, grind =]
theorem isBinary_iff [Fintype V] {T : AttackTree V} :
    T.IsBinary ↔ ∀ v : V, (T.children v).card = 0 ∨ (T.children v).card = 2 := by rfl

/-- Every internal node of a binary attack tree has two distinct children `v₁ ≠ v₂`. -/
theorem exists_two_children_of_isBinary [Fintype V] [DecidableEq V] {T : AttackTree V}
    (hbin : T.IsBinary) {v : V} (hv : T.nodeType v ≠ .bas) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ T.children v = {v₁, v₂} := by
  rcases hbin v with h0 | h2
  · exact absurd (children_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)) hv
  · exact Finset.card_eq_two.mp h2

/-- Well-founded reverse reachability relation on a finite attack tree. -/
lemma wellFounded_revTransGen [Finite V] (T : AttackTree V) :
    WellFounded (flip (TransGen T.graph.Adj)) := by
  have : IsTrans V (flip (TransGen T.graph.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen T.graph.Adj)) := ⟨T.acyclic⟩
  exact Finite.wellFounded_of_trans_of_irrefl (flip (TransGen T.graph.Adj))

/-- Auxiliary recursive definition for `AttackTree.structureFun`. -/
noncomputable def structureFunAux [Finite V] (T : AttackTree V) (x : T.Attack) :
    V → Bool :=
  (wellFounded_revTransGen T).fix fun v rec ↦
    if h : T.nodeType v = .bas then x ⟨v, h⟩
    else match T.nodeType v with
    | .bas => false
    | .or =>
      @decide (∃ (w : V) (hw : T.graph.Adj v w), rec w (TransGen.single hw) = true)
        (Classical.propDecidable _)
    | .and =>
      @decide (∀ (w : V) (hw : T.graph.Adj v w), rec w (TransGen.single hw) = true)
        (Classical.propDecidable _)

private lemma structureFunAux_eq [Finite V] (T : AttackTree V) (x : T.Attack) (v : V) :
    structureFunAux T x v =
      if h : T.nodeType v = .bas then x ⟨v, h⟩
      else match T.nodeType v with
      | .bas => false
      | .or =>
        @decide (∃ w : V, T.graph.Adj v w ∧ structureFunAux T x w = true)
          (Classical.propDecidable _)
      | .and =>
        @decide (∀ w : V, T.graph.Adj v w → structureFunAux T x w = true)
          (Classical.propDecidable _) := by
  classical
  rw [structureFunAux, WellFounded.fix_eq]
  split_ifs with h
  · rfl
  · cases ht : T.nodeType v with
    | bas => exact absurd ht h
    | or =>
      simp only [decide_eq_decide]
      exact ⟨fun ⟨w, hw, hrec⟩ ↦ ⟨w, hw, hrec⟩, fun ⟨w, hw, hrec⟩ ↦ ⟨w, hw, hrec⟩⟩
    | and =>
      rfl

/-- The structure function `S(x, v) ∈ Bool` indicating whether node `v` is reached by attack `x`. -/
noncomputable def structureFun [Finite V] (T : AttackTree V) (x : T.Attack) (v : V) : Bool :=
  structureFunAux T x v

/-- Definitional unfolding of `AttackTree.structureFun`. -/
lemma structureFun_def [Finite V] (T : AttackTree V) (x : T.Attack) (v : V) :
    T.structureFun x v = structureFunAux T x v := by rfl

private lemma structureFunAux_cases [Finite V] (T : AttackTree V) (x : T.Attack) (v : V) :
    (∀ hv : T.nodeType v = .bas, structureFunAux T x v = x ⟨v, hv⟩) ∧
    (T.nodeType v = .or → structureFunAux T x v =
      @decide (∃ w : V, T.graph.Adj v w ∧ structureFunAux T x w = true)
        (Classical.propDecidable _)) ∧
    (T.nodeType v = .and → structureFunAux T x v =
      @decide (∀ w : V, T.graph.Adj v w → structureFunAux T x w = true)
        (Classical.propDecidable _)) := by
  have heq := structureFunAux_eq T x v
  refine ⟨fun hv ↦ ?_, fun hor ↦ ?_, fun hand ↦ ?_⟩
  · simpa [hv] using heq
  · split_ifs at heq with h
    · rw [hor] at h; cases h
    · simpa [hor] using heq
  · split_ifs at heq with h
    · rw [hand] at h; cases h
    · simpa [hand] using heq

/-- Evaluation of `structureFun` at a basic attack step `v`. -/
@[simp]
theorem structureFun_bas [Finite V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .bas) : T.structureFun x v = x ⟨v, hv⟩ :=
  (structureFunAux_cases T x v).1 hv

private lemma structureFun_or_adj [Finite V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .or) :
    T.structureFun x v =
      @decide (∃ w : V, T.graph.Adj v w ∧ T.structureFun x w = true)
        (Classical.propDecidable _) :=
  (structureFunAux_cases T x v).2.1 hv

private lemma structureFun_and_adj [Finite V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .and) :
    T.structureFun x v =
      @decide (∀ w : V, T.graph.Adj v w → T.structureFun x w = true)
        (Classical.propDecidable _) :=
  (structureFunAux_cases T x v).2.2 hv

/-- Evaluation of `structureFun` at an `OR`-gate `v`. -/
theorem structureFun_or [Fintype V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .or) :
    T.structureFun x v =
      @decide (∃ w ∈ T.children v, T.structureFun x w = true) (Classical.propDecidable _) := by
  rw [structureFun_or_adj x hv]
  simp only [decide_eq_decide, mem_children_iff]

/-- Evaluation of `structureFun` at an `AND`-gate `v`. -/
theorem structureFun_and [Fintype V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .and) :
    T.structureFun x v =
      @decide (∀ w ∈ T.children v, T.structureFun x w = true) (Classical.propDecidable _) := by
  rw [structureFun_and_adj x hv]
  simp only [decide_eq_decide, mem_children_iff]

/-- Characterization of `structureFun x v = true` at an `OR`-gate `v`. -/
theorem structureFun_or_eq_true [Finite V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .or) :
    T.structureFun x v = true ↔ ∃ w : V, T.graph.Adj v w ∧ T.structureFun x w = true := by
  classical
  rw [structureFun_or_adj x hv, decide_eq_true_iff]

/-- Characterization of `structureFun x v = true` at an `AND`-gate `v`. -/
theorem structureFun_and_eq_true [Finite V] {T : AttackTree V} (x : T.Attack) {v : V}
    (hv : T.nodeType v = .and) :
    T.structureFun x v = true ↔ ∀ w : V, T.graph.Adj v w → T.structureFun x w = true := by
  classical
  rw [structureFun_and_adj x hv, decide_eq_true_iff]

/-- Monotonicity of `structureFun` with respect to the pointwise attack partial order. -/
theorem structureFun_mono [Finite V] (T : AttackTree V) {x y : T.Attack} (hxy : x ≤ y) (v : V) :
    T.structureFun x v ≤ T.structureFun y v := by
  induction v using (wellFounded_revTransGen T).induction with
  | h v ih =>
    cases hv : T.nodeType v with
    | bas =>
      rw [structureFun_bas x hv, structureFun_bas y hv]
      exact hxy ⟨v, hv⟩
    | or =>
      cases hx : T.structureFun x v
      · exact Bool.false_le _
      · rw [structureFun_or_eq_true x hv] at hx
        rcases hx with ⟨w, hw, hxw⟩
        have hle := ih w (TransGen.single hw)
        rw [hxw] at hle
        have hyw : T.structureFun y w = true := Bool.eq_true_of_true_le hle
        have hyv : T.structureFun y v = true :=
          (structureFun_or_eq_true y hv).mpr ⟨w, hw, hyw⟩
        rw [hyv]
    | and =>
      cases hx : T.structureFun x v
      · exact Bool.false_le _
      · rw [structureFun_and_eq_true x hv] at hx
        have hyv : T.structureFun y v = true := by
          rw [structureFun_and_eq_true y hv]
          intro w hw
          have hle := ih w (TransGen.single hw)
          rw [hx w hw] at hle
          exact Bool.eq_true_of_true_le hle
        rw [hyv]

/-- Under the all-zero attack `fun _ ↦ false`, no node in the attack tree is reached. -/
@[simp]
theorem structureFun_bot [Finite V] (T : AttackTree V) (v : V) :
    T.structureFun (fun _ ↦ false) v = false := by
  induction v using (wellFounded_revTransGen T).induction with
  | h v ih =>
    cases hv : T.nodeType v with
    | bas => simp [hv]
    | or =>
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [structureFun_or_eq_true _ hv] at htrue
      rcases htrue with ⟨w, hw, hwt⟩
      rw [ih w (TransGen.single hw)] at hwt
      exact Bool.false_ne_true hwt
    | and =>
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [structureFun_and_eq_true _ hv] at htrue
      have hnsink : ¬ T.graph.IsSink v := by
        rw [← T.bas_iff_isSink v, hv]
        decide
      rw [Digraph.isSink_iff] at hnsink
      push Not at hnsink
      rcases hnsink with ⟨w, hw⟩
      have hwt := htrue w hw
      rw [ih w (TransGen.single hw)] at hwt
      exact Bool.false_ne_true hwt

end FiniteChildren

section Subtree
variable {V : Type*}

/-- The set of nodes `N_v = {w | v →* w}` in the sub-attack tree rooted at `v`. -/
abbrev subtreeNodes (T : AttackTree V) (v : V) : Set V :=
  {w : V | ReflTransGen T.graph.Adj v w}

/-- Definitional unfolding of `AttackTree.subtreeNodes`. -/
lemma subtreeNodes_def (T : AttackTree V) (v : V) :
    T.subtreeNodes v = {w : V | ReflTransGen T.graph.Adj v w} := rfl

/-- Membership characterization for `AttackTree.subtreeNodes`. -/
@[simp, grind =]
theorem mem_subtreeNodes_iff {T : AttackTree V} {v w : V} :
    w ∈ T.subtreeNodes v ↔ ReflTransGen T.graph.Adj v w := Iff.rfl

/-- Every node belongs to its own sub-attack tree. -/
theorem self_mem_subtreeNodes (T : AttackTree V) (v : V) : v ∈ T.subtreeNodes v := by
  rw [T.subtreeNodes_def]
  exact ReflTransGen.refl

/-- Directed reachability in the induced subdigraph on `T.subtreeNodes v` from root `v`. -/
lemma reflTransGen_induce_subtreeNodes {T : AttackTree V} {v w : V}
    (hw : ReflTransGen T.graph.Adj v w) :
    ReflTransGen (T.graph.induce (T.subtreeNodes v)).Adj ⟨v, .refl⟩ ⟨w, hw⟩ := by
  induction hw with
  | refl => exact .refl
  | @tail a b ha hab ih =>
    exact ih.tail (Digraph.induce_adj.mpr hab)

/-- The sub-attack tree `T_v` rooted at node `v : V`. -/
@[expose] def subtree (T : AttackTree V) (v : V) : AttackTree (T.subtreeNodes v) where
  graph := T.graph.induce (T.subtreeNodes v)
  root := ⟨v, .refl⟩
  nodeType w := T.nodeType w.1
  acyclic := T.acyclic.induce (T.subtreeNodes v)
  reachable_from_root w := reflTransGen_induce_subtreeNodes w.2
  bas_iff_isSink w := by
    rw [T.bas_iff_isSink w.1, Digraph.isSink_iff, Digraph.isSink_iff]
    refine ⟨fun h u hu ↦ h u.1 (Digraph.induce_adj.mp hu), fun h u hwu ↦ ?_⟩
    exact h ⟨u, w.2.tail hwu⟩ (Digraph.induce_adj.mpr hwu)

/-- Sub-attack trees inherit the treelike property. -/
theorem IsTreelike.subtree {T : AttackTree V} (htree : T.IsTreelike) (v : V) :
    (T.subtree v).IsTreelike :=
  htree.induce (T.subtreeNodes v)

/-- Sub-attack trees inherit the binary property. -/
theorem IsBinary.subtree {T : AttackTree V} [Fintype V] (hbin : T.IsBinary)
    (v : V) [Fintype (T.subtreeNodes v)] :
    (T.subtree v).IsBinary := by
  classical
  intro w
  let f : {x : V // x ∈ T.children w.1} → T.subtreeNodes v :=
    fun u ↦ ⟨u.1, w.2.tail (mem_children_iff.mp u.2)⟩
  let chSub : Finset (T.subtreeNodes v) := Finset.image f Finset.univ
  have heq : (T.subtree v).children w = chSub := by
    ext ⟨u, hu⟩
    rw [mem_children_iff, show (T.subtree v).graph.Adj w ⟨u, hu⟩ ↔ T.graph.Adj w.1 u from
      Digraph.induce_adj]
    simp only [chSub, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    refine ⟨fun hwu ↦ ⟨u, mem_children_iff.mpr hwu, rfl⟩, ?_⟩
    rintro ⟨u', hu', hequ⟩
    have : u' = u := congrArg (@Subtype.val V (· ∈ T.subtreeNodes v)) hequ
    subst this
    exact mem_children_iff.mp hu'
  have hinj : Function.Injective f := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    exact Subtype.ext (congrArg (@Subtype.val V (· ∈ T.subtreeNodes v)) h)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  exact hbin w.1

/-- Evaluation of `structureFun` on `T.subtree v` agrees with `T.structureFun`. -/
theorem structureFun_subtree_eq {T : AttackTree V} [Finite V] (v : V) (x : T.Attack)
    (w : T.subtreeNodes v) :
    (T.subtree v).structureFun (fun b ↦ x ⟨b.1.1, b.2⟩) w = T.structureFun x w.1 := by
  rcases w with ⟨w, hw⟩
  induction w using (wellFounded_revTransGen T).induction with
  | h w ih =>
    cases hwt : T.nodeType w with
    | bas =>
      have hwt' : (T.subtree v).nodeType ⟨w, hw⟩ = .bas := hwt
      rw [structureFun_bas _ hwt', structureFun_bas _ hwt]
    | or =>
      have hwt' : (T.subtree v).nodeType ⟨w, hw⟩ = .or := hwt
      apply Bool.eq_iff_iff.mpr
      rw [structureFun_or_eq_true _ hwt', structureFun_or_eq_true _ hwt]
      simp only [subtree, Digraph.induce_adj, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, hwu, htrue⟩
        refine ⟨u, hwu, ?_⟩
        rw [← ih u (TransGen.single hwu) hu]
        exact htrue
      · rintro ⟨u, hwu, htrue⟩
        have hu : u ∈ T.subtreeNodes v := hw.tail hwu
        refine ⟨u, hu, hwu, ?_⟩
        change (T.subtree v).structureFun (fun b ↦ x ⟨b.1.1, b.2⟩) ⟨u, hu⟩ = true
        rw [ih u (TransGen.single hwu) hu]
        exact htrue
    | and =>
      have hwt' : (T.subtree v).nodeType ⟨w, hw⟩ = .and := hwt
      apply Bool.eq_iff_iff.mpr
      rw [structureFun_and_eq_true _ hwt', structureFun_and_eq_true _ hwt]
      simp only [subtree, Digraph.induce_adj, Subtype.forall]
      refine ⟨?_, ?_⟩
      · intro hall u hwu
        have hu : u ∈ T.subtreeNodes v := hw.tail hwu
        rw [← ih u (TransGen.single hwu) hu]
        exact hall u hu hwu
      · intro hall u hu hwu
        change (T.subtree v).structureFun (fun b ↦ x ⟨b.1.1, b.2⟩) ⟨u, hu⟩ = true
        rw [ih u (TransGen.single hwu) hu]
        exact hall u hwu

/-- In a treelike attack tree, distinct children `v₁ ≠ v₂` of `v` have disjoint descendant sets
not containing `v`. -/
theorem disjoint_subtreeNodes_of_isTreelike {T : AttackTree V} (htree : T.IsTreelike)
    {v v₁ v₂ : V} (hv₁ : T.graph.Adj v v₁) (hv₂ : T.graph.Adj v v₂) (hne : v₁ ≠ v₂) :
    Disjoint (T.subtreeNodes v₁) (T.subtreeNodes v₂) ∧
      v ∉ T.subtreeNodes v₁ ∧ v ∉ T.subtreeNodes v₂ := by
  have hnot1 : v ∉ T.subtreeNodes v₁ := fun hv ↦
    T.acyclic v (TransGen.head' hv₁ hv)
  have hnot2 : v ∉ T.subtreeNodes v₂ := fun hv ↦
    T.acyclic v (TransGen.head' hv₂ hv)
  refine ⟨Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_, hnot1, hnot2⟩
  rcases htree.comparable_of_reflTransGen_right hw₁ hw₂ with h12 | h21
  · rcases h12.cases_tail with rfl | ⟨u, h1u, huv₂⟩
    · exact hne rfl
    · have huv : u = v := htree.eq_of_adj_right huv₂ hv₂
      subst huv
      exact hnot1 h1u
  · rcases h21.cases_tail with rfl | ⟨u, h2u, huv₁⟩
    · exact hne rfl
    · have huv : u = v := htree.eq_of_adj_right huv₁ hv₁
      subst huv
      exact hnot2 h2u

/-- In a binary attack tree, the descendant set of an internal node `v` with children `v₁, v₂` is
`{v} ∪ N_{v₁} ∪ N_{v₂}`. -/
theorem subtreeNodes_eq_of_isBinary {T : AttackTree V} [Fintype V] [DecidableEq V]
    {v v₁ v₂ : V} (hch : T.children v = {v₁, v₂}) :
    T.subtreeNodes v = insert v (T.subtreeNodes v₁ ∪ T.subtreeNodes v₂) := by
  have hv₁ : T.graph.Adj v v₁ := mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : T.graph.Adj v v₂ := mem_children_iff.mp (by rw [hch]; simp)
  ext w
  simp only [mem_subtreeNodes_iff, Set.mem_insert_iff, Set.mem_union]
  refine ⟨fun hvw ↦ ?_, ?_⟩
  · rcases hvw.cases_head with rfl | ⟨u, hvu, huw⟩
    · exact .inl rfl
    · have hu : u ∈ T.children v := mem_children_iff.mpr hvu
      rw [hch, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact .inr (.inl huw)
      · exact .inr (.inr huw)
  · rintro (rfl | h | h)
    · exact .refl
    · exact .head hv₁ h
    · exact .head hv₂ h

end Subtree

end AttackTree

end Papers.arxiv_2304_05812
