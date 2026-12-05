module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Shi, Hao Chen, Ruibang Liu,
   Guoqiang Li, "Data-Flow-Based Normalization Generation Algorithm of R1CS for Zero-Knowledge
   Proof", arXiv:2309.04274, https://arxiv.org/abs/2309.04274. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2309_04274.Defs

import Mathlib.Tactic.Ring

/-!
# RNode Graphs, Tile Selection, and Graph Abstraction (`arXiv:2309.04274`, Sections 4.1–4.3)

This module formalizes the graph-theoretic structures and invariance theorems from Sections 4.1–4.3
of Shi, Chen, Liu, and Li (`arXiv:2309.04274`, `main.tex`):

* Definition 4.1 (`def:RNode_def`, `main.tex:370-391`): `RNodeOp`, `RNodeKind`, `RNodeGraph`,
  its well-founded DAG evaluation semantics, its induced bipartite `DataFlowGraph`, and a witness
  documenting the swapped `child`/`father` convention in the literal printed conditions at
  `main.tex:385-386`.
* Definition 4.2 (`def:tile_def`, `main.tex:467-474`): Tile classification (`Quadratic`,
  `MulLinear`, `AddLinear`), `LinearTileTree`, and the proof that reassociating, permuting, or
  merging/splitting linear addition trees yields the exact same canonical linear form
  (`main.tex:460, 488, 654`).
* Section 4.3 (`main.tex:490-498`): The abstracted data flow graph `abstractDigraph` with all
  three edge types, its isomorphism equivariance, and invariance under linear-tile internal
  tree restructuring.
-/

public section

namespace Papers.arxiv_2309_04274

/-! ### Section 4.1: RNode Graph -/

/-- Operation stored at an `RNode` (Definition 4.1, `main.tex:376-387`). -/
inductive RNodeOp : Type
  /-- Leaf node with no parent operation (`Null`). -/
  | null
  /-- Binary addition (`Add`). -/
  | add
  /-- Binary multiplication (`Mul`). -/
  | mul
  deriving DecidableEq

/-- Node category of an `RNode`: either a constant node carrying a field value or a variable node
(Definition 4.1, `main.tex:375-377`). -/
inductive RNodeKind (F : Type*) : Type _
  /-- Constant node with stored value `ConstValue`. -/
  | constNode (val : F)
  /-- Variable node (original or intermediate variable in the R1CS). -/
  | varNode
  deriving DecidableEq

/-- An RNode graph on vertex type `V` over scalar type `F` (Definition 4.1, `main.tex:370-394`).
Each internal node (`add`/`mul`) stores its two parent (`father`) nodes and represents the
computed value of the subtree rooted at itself. -/
@[ext]
structure RNodeGraph (F : Type*) (V : Type*) where
  /-- Category (`ConstNode` or `VarNode`) of each vertex. -/
  kind : V → RNodeKind F
  /-- Operation (`Null`, `Add`, or `Mul`) of each vertex. -/
  op : V → RNodeOp
  /-- Ordered pair of father (input) vertices for each internal node, or `none` for leaves. -/
  fathers : V → Option (V × V)

namespace RNodeGraph

section GraphStructure

variable {F V : Type*}

/-- Directed data-flow graph of an `RNodeGraph`: an edge `u → v` exists iff `u` is a father of
`v` (so data flows from fathers to children, `main.tex:394`). -/
@[expose]
def digraph (G : RNodeGraph F V) : Digraph V where
  Adj u v := ∃ l r : V, G.fathers v = some (l, r) ∧ (u = l ∨ u = r)

/-- Set of father (predecessor) vertices of `v` in `G`. -/
def fatherSet (G : RNodeGraph F V) (v : V) : Set V :=
  {u | G.digraph.Adj u v}

/-- Set of child (successor) vertices of `v` in `G`. -/
def childSet (G : RNodeGraph F V) (v : V) : Set V :=
  {w | G.digraph.Adj v w}

/-- Characterization of `fatherSet` membership. -/
theorem mem_fatherSet_iff {G : RNodeGraph F V} {u v : V} :
    u ∈ G.fatherSet v ↔ ∃ l r : V, G.fathers v = some (l, r) ∧ (u = l ∨ u = r) :=
  Iff.rfl

/-- Characterization of `childSet` membership. -/
theorem mem_childSet_iff {G : RNodeGraph F V} {v w : V} :
    w ∈ G.childSet v ↔ ∃ l r : V, G.fathers w = some (l, r) ∧ (v = l ∨ v = r) :=
  Iff.rfl

/-- Duality between `fatherSet` and `childSet`: `u` is a father of `v` iff `v` is a child of `u`.
-/
theorem mem_fatherSet_iff_mem_childSet (G : RNodeGraph F V) (u v : V) :
    u ∈ G.fatherSet v ↔ v ∈ G.childSet u :=
  Iff.rfl

/-- Structural well-formedness of an `RNodeGraph` (`main.tex:370-402`):
1. The underlying directed graph is well-founded (a DAG);
2. A vertex has operation `.null` iff it has no fathers (`fathers v = none`);
3. Every `constNode` leaf has operation `.null`. -/
def IsWellFormed (G : RNodeGraph F V) : Prop :=
  WellFounded G.digraph.Adj ∧
  (∀ v : V, G.op v = .null ↔ G.fathers v = none) ∧
  (∀ (v : V) (c : F), G.kind v = .constNode c → G.op v = .null)

/-- In a well-formed `RNodeGraph`, every `constNode` has an empty `fatherSet`. -/
theorem IsWellFormed.fatherSet_constNode_eq_empty {G : RNodeGraph F V} (hG : G.IsWellFormed)
    {v : V} {c : F} (hk : G.kind v = .constNode c) :
    G.fatherSet v = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨l, r, hf, _⟩
  have hnone : G.fathers v = none := (hG.2.1 v).mp (hG.2.2 v c hk)
  rw [hnone] at hf
  cases hf

/-- Literal printed invariant of Definition 4.1 (`main.tex:385-386`), which writes `c.child = ∅`
for `c.Operation = Null` and `c.father = ∅` for `c.Operation ∈ {Add, Mul}`. -/
def LiteralConstNodeInvariant (G : RNodeGraph F V) : Prop :=
  (∀ (v : V) (c : F), G.kind v = .constNode c → G.op v = .null → G.childSet v = ∅) ∧
  (∀ (v : V) (c : F), G.kind v = .constNode c →
    (G.op v = .add ∨ G.op v = .mul) → G.fatherSet v = ∅)

/-- Any `RNodeGraph` in which a `.null` `ConstNode` feeds an `Add` or `Mul` node violates the
literal printed condition `c.child = ∅` at `main.tex:385` (confirming that `child` and `father`
were transposed in `main.tex:385-386`). -/
theorem not_literalConstNodeInvariant_of_used_const (G : RNodeGraph F V)
    {cNode outNode : V} {val : F}
    (hk : G.kind cNode = .constNode val) (hop : G.op cNode = .null)
    (hedge : G.digraph.Adj cNode outNode) :
    ¬ G.LiteralConstNodeInvariant := by
  intro hlit
  have hempty : G.childSet cNode = ∅ := hlit.1 cNode val hk hop
  have hmem : outNode ∈ G.childSet cNode := hedge
  rw [hempty] at hmem
  exact hmem

/-- Concrete 3-vertex `RNodeGraph` representing `5 + x` over `PrimeField 7`, witnessing both
`IsWellFormed` and the failure of `LiteralConstNodeInvariant`. -/
theorem exists_wellFormed_not_literalConstNodeInvariant :
    ∃ G : RNodeGraph (PrimeField 7) (Fin 3),
      G.IsWellFormed ∧ ¬ G.LiteralConstNodeInvariant := by
  let G : RNodeGraph (PrimeField 7) (Fin 3) :=
    { kind := fun i ↦ match i with
        | 0 => .constNode 5
        | 1 => .varNode
        | 2 => .varNode
      op := fun i ↦ match i with
        | 0 => .null
        | 1 => .null
        | 2 => .add
      fathers := fun i ↦ match i with
        | 0 => none
        | 1 => none
        | 2 => some (0, 1) }
  have hadj : ∀ u v : Fin 3, G.digraph.Adj u v ↔ v = 2 ∧ (u = 0 ∨ u = 1) := by
    intro u v
    fin_cases v <;> simp [digraph, G]
  have hwf : WellFounded G.digraph.Adj := by
    refine ⟨fun v ↦ ?_⟩
    fin_cases v
    · exact Acc.intro 0 fun u hu ↦ by simp [hadj] at hu
    · exact Acc.intro 1 fun u hu ↦ by simp [hadj] at hu
    · refine Acc.intro 2 fun u hu ↦ ?_
      rw [hadj] at hu
      rcases hu.2 with rfl | rfl
      · exact Acc.intro 0 fun w hw ↦ by simp [hadj] at hw
      · exact Acc.intro 1 fun w hw ↦ by simp [hadj] at hw
  refine ⟨G, ⟨hwf, ?_, ?_⟩, ?_⟩
  · intro v
    fin_cases v <;> simp [G]
  · intro v c hk
    fin_cases v <;> simp [G] at hk ⊢
  · exact not_literalConstNodeInvariant_of_used_const G
      (cNode := 0) (outNode := 2) (val := 5) rfl rfl (by rw [hadj]; exact ⟨rfl, Or.inl rfl⟩)

/-- Every `RNodeGraph` induces a bipartite `DataFlowGraph` (Definition 2.6) whose actors are
internal operation nodes (`op v ≠ .null`) and whose links are value vertices `V`. -/
def toDataFlowGraph (G : RNodeGraph F V) :
    DataFlowGraph {v : V // G.op v ≠ .null} V :=
  DataFlowGraph.ofRelations
    (fun a l ↦ l = a.1)
    (fun l a ↦ G.digraph.Adj l a.1)

/-- In `G.toDataFlowGraph`, an actor sends its computed value to its own link vertex. -/
theorem toDataFlowGraph_adj_actor_link (G : RNodeGraph F V)
    (a : {v : V // G.op v ≠ .null}) (l : V) :
    G.toDataFlowGraph.graph.Adj (.inl a) (.inr l) ↔ l = a.1 :=
  Iff.rfl

/-- In `G.toDataFlowGraph`, a link feeds an actor iff the link is a father of the actor vertex. -/
theorem toDataFlowGraph_adj_link_actor (G : RNodeGraph F V)
    (l : V) (a : {v : V // G.op v ≠ .null}) :
    G.toDataFlowGraph.graph.Adj (.inr l) (.inl a) ↔ G.digraph.Adj l a.1 :=
  Iff.rfl

end GraphStructure

section Evaluation

variable {F V : Type*} [CommSemiring F]

/-- Bottom-up evaluation of a well-founded `RNodeGraph` given values `env` for variable leaves
(`main.tex:394`). -/
noncomputable def eval (G : RNodeGraph F V) (hwf : WellFounded G.digraph.Adj)
    (env : V → F) : V → F :=
  hwf.fix fun v rec ↦
    match hf : G.fathers v with
    | none =>
      match G.kind v with
      | .constNode c => c
      | .varNode => env v
    | some (l, r) =>
      let vl := rec l ⟨l, r, hf, Or.inl rfl⟩
      let vr := rec r ⟨l, r, hf, Or.inr rfl⟩
      match G.op v with
      | .null =>
        match G.kind v with
        | .constNode c => c
        | .varNode => env v
      | .add => vl + vr
      | .mul => vl * vr

/-- A constant leaf evaluates to its stored constant value. -/
theorem eval_const (G : RNodeGraph F V) (hwf : WellFounded G.digraph.Adj) (env : V → F)
    {v : V} {c : F} (hf : G.fathers v = none) (hk : G.kind v = .constNode c) :
    G.eval hwf env v = c := by
  rw [eval, WellFounded.fix_eq]
  split <;> simp_all

/-- A variable leaf evaluates to `env v`. -/
theorem eval_var_leaf (G : RNodeGraph F V) (hwf : WellFounded G.digraph.Adj) (env : V → F)
    {v : V} (hf : G.fathers v = none) (hk : G.kind v = .varNode) :
    G.eval hwf env v = env v := by
  rw [eval, WellFounded.fix_eq]
  split <;> simp_all

/-- An internal `Add` node evaluates to the sum of the values of its two fathers. -/
theorem eval_add (G : RNodeGraph F V) (hwf : WellFounded G.digraph.Adj) (env : V → F)
    {v l r : V} (hf : G.fathers v = some (l, r)) (hop : G.op v = .add) :
    G.eval hwf env v = G.eval hwf env l + G.eval hwf env r := by
  conv_lhs => rw [eval, WellFounded.fix_eq]
  split
  · simp_all
  · rename_i l' r' hf'
    rw [hf] at hf'
    rcases Option.some.inj hf' with ⟨rfl, rfl⟩
    simp only [hop]
    rfl

/-- An internal `Mul` node evaluates to the product of the values of its two fathers. -/
theorem eval_mul (G : RNodeGraph F V) (hwf : WellFounded G.digraph.Adj) (env : V → F)
    {v l r : V} (hf : G.fathers v = some (l, r)) (hop : G.op v = .mul) :
    G.eval hwf env v = G.eval hwf env l * G.eval hwf env r := by
  conv_lhs => rw [eval, WellFounded.fix_eq]
  split
  · simp_all
  · rename_i l' r' hf'
    rw [hf] at hf'
    rcases Option.some.inj hf' with ⟨rfl, rfl⟩
    simp only [hop]
    rfl

end Evaluation

end RNodeGraph

/-! ### Section 4.2: Tile Selection and Linear-Tile Addition-Order Invariance -/

/-- The three categories of tiles in an `RNodeGraph` (Definition 4.2, `main.tex:467-474`). -/
inductive TileKind : Type
  /-- Quadratic tile `x * y = z` where `x`, `y`, and `z` are variable nodes (`main.tex:470`). -/
  | quadratic
  /-- Multiplicative linear tile whose root multiplies its two parents with at least one constant
  parent (`main.tex:471`). -/
  | mulLinear
  /-- Additive linear tile whose root adds its two parents (`main.tex:472`). -/
  | addLinear
  deriving DecidableEq

/-- Classify the tile type rooted at vertex `v` of an `RNodeGraph` (Definition 4.2,
`main.tex:467-474`). Returns `none` on leaf nodes. -/
def RNodeGraph.classifyRoot {F V : Type*} (G : RNodeGraph F V) (v : V) : Option TileKind :=
  match G.op v, G.fathers v with
  | .add, some _ => some .addLinear
  | .mul, some (l, r) =>
    match G.kind v, G.kind l, G.kind r with
    | .varNode, .varNode, .varNode => some .quadratic
    | _, _, _ => some .mulLinear
  | _, _ => none

/-- A tile is a rooted subgraph of an `RNodeGraph` carrying its `TileKind`
(Definition 4.2, `main.tex:467-474`). -/
@[ext]
structure Tile (V : Type*) where
  /-- Root vertex of the tile. -/
  root : V
  /-- Vertices belonging to the tile subgraph. -/
  nodes : Set V
  /-- Category (`quadratic`, `mulLinear`, or `addLinear`) of the tile. -/
  kind : TileKind
  /-- The root belongs to the tile's vertex set. -/
  root_mem : root ∈ nodes

/-- Whether a `TileKind` is linear (`mulLinear` or `addLinear`, `main.tex:478`). -/
@[expose]
def TileKind.isLinear : TileKind → Bool
  | .quadratic => false
  | .mulLinear => true
  | .addLinear => true

/-- A binary expression tree formed by `AddLinear` and `MulLinear` tiles over non-abstract
variable leaves `ι` and scalar constants `F` (Section 4.2, `main.tex:467-488`). -/
inductive LinearTileTree (F : Type*) (ι : Type*) : Type _
  /-- A non-abstract variable leaf. -/
  | var (i : ι)
  /-- A constant leaf. -/
  | const (c : F)
  /-- An `AddLinear` tile combining two linear subtrees. -/
  | add (t₁ t₂ : LinearTileTree F ι)
  /-- A `MulLinear` tile scaling a subtree on the left by a constant. -/
  | mulLeft (c : F) (t : LinearTileTree F ι)
  /-- A `MulLinear` tile scaling a subtree on the right by a constant. -/
  | mulRight (t : LinearTileTree F ι) (c : F)

namespace LinearTileTree

section Semantics

variable {F ι : Type*}

/-- Evaluate a `LinearTileTree` at an assignment `x : ι → F`. -/
@[expose]
def eval [CommSemiring F] (x : ι → F) : LinearTileTree F ι → F
  | .var i => x i
  | .const c => c
  | .add t₁ t₂ => t₁.eval x + t₂.eval x
  | .mulLeft c t => c * t.eval x
  | .mulRight t c => t.eval x * c

/-- Constant term of the affine form represented by a `LinearTileTree`. -/
@[expose]
def constTerm [CommSemiring F] : LinearTileTree F ι → F
  | .var _ => 0
  | .const c => c
  | .add t₁ t₂ => t₁.constTerm + t₂.constTerm
  | .mulLeft c t => c * t.constTerm
  | .mulRight t c => t.constTerm * c

/-- Canonical sparse variable-coefficient map (`ι →₀ F`) of a `LinearTileTree`
(Section 4.2, `main.tex:488`: viewing a linear tile by its selected nodes and coefficients). -/
noncomputable def coeffs [CommSemiring F] : LinearTileTree F ι → (ι →₀ F)
  | .var i => Finsupp.single i 1
  | .const _ => 0
  | .add t₁ t₂ => t₁.coeffs + t₂.coeffs
  | .mulLeft c t => c • t.coeffs
  | .mulRight t c => c • t.coeffs

@[simp]
theorem coeffs_var [CommSemiring F] (i : ι) :
    (LinearTileTree.var i : LinearTileTree F ι).coeffs = Finsupp.single i 1 := by
  rw [coeffs]

@[simp]
theorem coeffs_const [CommSemiring F] (c : F) :
    (LinearTileTree.const c : LinearTileTree F ι).coeffs = 0 := by
  rw [coeffs]

@[simp]
theorem coeffs_add [CommSemiring F] (t₁ t₂ : LinearTileTree F ι) :
    (t₁.add t₂).coeffs = t₁.coeffs + t₂.coeffs := by
  rw [coeffs]

@[simp]
theorem coeffs_mulLeft [CommSemiring F] (c : F) (t : LinearTileTree F ι) :
    (t.mulLeft c).coeffs = c • t.coeffs := by
  rw [coeffs]

@[simp]
theorem coeffs_mulRight [CommSemiring F] (t : LinearTileTree F ι) (c : F) :
    (t.mulRight c).coeffs = c • t.coeffs := by
  rw [coeffs]

/-- Evaluating a `LinearTileTree` agrees identically with its canonical affine form
`constTerm + ∑ i, coeffs i * x i`. -/
theorem eval_eq_constTerm_add_sum [CommSemiring F] (x : ι → F) (t : LinearTileTree F ι) :
    t.eval x = t.constTerm + t.coeffs.sum (fun i c ↦ c * x i) := by
  induction t with
  | var i =>
    simp [eval, constTerm, Finsupp.sum_single_index]
  | const c =>
    simp [eval, constTerm]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [eval, constTerm, coeffs_add, ih₁, ih₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    ring
  | mulLeft c t ih =>
    rw [eval, constTerm, coeffs_mulLeft, ih, mul_add]
    congr 1
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    simp [smul_eq_mul, mul_assoc]
  | mulRight t c ih =>
    rw [eval, constTerm, coeffs_mulRight, ih, add_mul]
    congr 1
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.sum_mul]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    simp [smul_eq_mul]
    ring

/-- Addition-commutativity invariance (`main.tex:488`): swapping the children of an `AddLinear`
tile yields the identical canonical linear tile. -/
theorem add_comm_canonical [CommSemiring F] (t₁ t₂ : LinearTileTree F ι) :
    (t₁.add t₂).coeffs = (t₂.add t₁).coeffs ∧
    (t₁.add t₂).constTerm = (t₂.add t₁).constTerm :=
  ⟨add_comm _ _, add_comm _ _⟩

/-- Addition-associativity invariance (`main.tex:488`): reassociating a continuous addition chain
yields the identical canonical linear tile. -/
theorem add_assoc_canonical [CommSemiring F] (t₁ t₂ t₃ : LinearTileTree F ι) :
    ((t₁.add t₂).add t₃).coeffs = (t₁.add (t₂.add t₃)).coeffs ∧
    ((t₁.add t₂).add t₃).constTerm = (t₁.add (t₂.add t₃)).constTerm :=
  ⟨add_assoc _ _ _, add_assoc _ _ _⟩

/-- Commutativity of scalar multiplication (`MulLinear`): `c * t` and `t * c` produce the
identical canonical linear tile. -/
theorem mulLeft_mulRight_canonical [CommSemiring F] (c : F) (t : LinearTileTree F ι) :
    (t.mulLeft c).coeffs = (t.mulRight c).coeffs ∧
    (t.mulLeft c).constTerm = (t.mulRight c).constTerm :=
  ⟨rfl, mul_comm _ _⟩

/-- Substitute a linear subtree `s` for variable `v` throughout a `LinearTileTree`
(formalizing merging/splitting of linear constraints, `main.tex:409-460, 654`). -/
@[expose]
def substVar [DecidableEq ι] (v : ι) (s : LinearTileTree F ι) :
    LinearTileTree F ι → LinearTileTree F ι
  | .var i => if i = v then s else .var i
  | .const c => .const c
  | .add t₁ t₂ => .add (substVar v s t₁) (substVar v s t₂)
  | .mulLeft c t => .mulLeft c (substVar v s t)
  | .mulRight t c => .mulRight (substVar v s t) c

/-- Substituting `s` for `v` preserves evaluation exactly under `Function.update x v (s.eval x)`
(merging/splitting soundness, `main.tex:460, 654`). -/
theorem eval_substVar [CommSemiring F] [DecidableEq ι] (v : ι) (s t : LinearTileTree F ι)
    (x : ι → F) :
    (substVar v s t).eval x = t.eval (Function.update x v (s.eval x)) := by
  induction t with
  | var i =>
    by_cases h : i = v
    · subst h
      simp [substVar, eval]
    · simp [substVar, eval, h]
  | const c => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [substVar, eval, ih₁, ih₂]
  | mulLeft c t ih =>
    simp only [substVar, eval, ih]
  | mulRight t c ih =>
    simp only [substVar, eval, ih]

/-- Two `LinearTileTree`s with identical canonical linear forms (`coeffs` and `constTerm`) compute
the exact same function on every variable assignment. -/
theorem eval_eq_of_canonical_eq [CommSemiring F] {t₁ t₂ : LinearTileTree F ι}
    (hc : t₁.coeffs = t₂.coeffs) (hk : t₁.constTerm = t₂.constTerm) (x : ι → F) :
    t₁.eval x = t₂.eval x := by
  rw [eval_eq_constTerm_add_sum, eval_eq_constTerm_add_sum, hc, hk]

end Semantics

end LinearTileTree

/-! ### Section 4.3: Graph Abstraction -/

/-- Vertex type of an abstracted data flow graph (Section 4.3, `main.tex:490-498`):
`Sum.inl q` denotes a retained non-linear (quadratic) vertex and `Sum.inr l` denotes an
abstracted linear-tile vertex. -/
abbrev AbstractNode (Q L : Type*) : Type _ := Q ⊕ L

/-- Whether non-linear vertex `q` is incident to linear tile `l` (as either an input or output). -/
@[expose]
def LinearTileIncident {Q L : Type*} (qToL : Q → L → Prop) (lToQ : L → Q → Prop)
    (q : Q) (l : L) : Prop :=
  qToL q l ∨ lToQ l q

/-- The abstracted data flow graph constructed from a non-linear subgraph `G_Q` and linear-tile
incidence relations `qToL` / `lToQ` (Section 4.3, `main.tex:493-497`):
1. Non-linear to non-linear edges are preserved verbatim from `G_Q`;
2. Non-linear to/from linear abstract node edges reflect incidence between `q` and tile `l`;
3. Two distinct linear abstract nodes are linked iff they share a common incident non-abstract
   vertex `q`. -/
@[expose]
def abstractDigraph {Q L : Type*} (G_Q : Digraph Q)
    (qToL : Q → L → Prop) (lToQ : L → Q → Prop) : Digraph (AbstractNode Q L) where
  Adj u v :=
    match u, v with
    | .inl q₁, .inl q₂ => G_Q.Adj q₁ q₂
    | .inl q, .inr l => qToL q l
    | .inr l, .inl q => lToQ l q
    | .inr l₁, .inr l₂ =>
      l₁ ≠ l₂ ∧ ∃ q : Q,
        LinearTileIncident qToL lToQ q l₁ ∧ LinearTileIncident qToL lToQ q l₂

/-- Rule 1 of Section 4.3 (`main.tex:494`): edges between non-linear nodes match `G_Q`. -/
theorem abstractDigraph_adj_inl_inl {Q L : Type*} (G_Q : Digraph Q)
    (qToL : Q → L → Prop) (lToQ : L → Q → Prop) (q₁ q₂ : Q) :
    (abstractDigraph G_Q qToL lToQ).Adj (.inl q₁) (.inl q₂) ↔ G_Q.Adj q₁ q₂ :=
  Iff.rfl

/-- Rule 2 of Section 4.3 (`main.tex:495`): edges from a non-linear node to a linear abstract
node reflect `qToL`. -/
theorem abstractDigraph_adj_inl_inr {Q L : Type*} (G_Q : Digraph Q)
    (qToL : Q → L → Prop) (lToQ : L → Q → Prop) (q : Q) (l : L) :
    (abstractDigraph G_Q qToL lToQ).Adj (.inl q) (.inr l) ↔ qToL q l :=
  Iff.rfl

/-- Rule 2 of Section 4.3 (`main.tex:495`): edges from a linear abstract node to a non-linear
node reflect `lToQ`. -/
theorem abstractDigraph_adj_inr_inl {Q L : Type*} (G_Q : Digraph Q)
    (qToL : Q → L → Prop) (lToQ : L → Q → Prop) (l : L) (q : Q) :
    (abstractDigraph G_Q qToL lToQ).Adj (.inr l) (.inl q) ↔ lToQ l q :=
  Iff.rfl

/-- Rule 3 of Section 4.3 (`main.tex:496`): distinct linear abstract nodes share an edge iff
they share an incident non-abstract vertex. -/
theorem abstractDigraph_adj_inr_inr {Q L : Type*} (G_Q : Digraph Q)
    (qToL : Q → L → Prop) (lToQ : L → Q → Prop) (l₁ l₂ : L) :
    (abstractDigraph G_Q qToL lToQ).Adj (.inr l₁) (.inr l₂) ↔
      l₁ ≠ l₂ ∧ ∃ q : Q,
        LinearTileIncident qToL lToQ q l₁ ∧ LinearTileIncident qToL lToQ q l₂ :=
  Iff.rfl

/-- Rule 3 edges between distinct linear abstract nodes are symmetric. -/
theorem abstractDigraph_adj_inr_inr_symm {Q L : Type*} (G_Q : Digraph Q)
    (qToL : Q → L → Prop) (lToQ : L → Q → Prop) {l₁ l₂ : L}
    (h : (abstractDigraph G_Q qToL lToQ).Adj (.inr l₁) (.inr l₂)) :
    (abstractDigraph G_Q qToL lToQ).Adj (.inr l₂) (.inr l₁) := by
  rcases h with ⟨hne, q, h₁, h₂⟩
  exact ⟨hne.symm, q, h₂, h₁⟩

/-- Isomorphism invariance of graph abstraction (Section 4.3 & Section 5.2,
`main.tex:491, 649, 654`): any isomorphism of non-linear subgraphs and linear-tile incidences
induces a digraph isomorphism on the abstracted data flow graphs. -/
theorem abstractDigraph_iso_of_equiv {Q₁ Q₂ L₁ L₂ : Type*}
    {G₁ : Digraph Q₁} {G₂ : Digraph Q₂}
    {qToL₁ : Q₁ → L₁ → Prop} {lToQ₁ : L₁ → Q₁ → Prop}
    {qToL₂ : Q₂ → L₂ → Prop} {lToQ₂ : L₂ → Q₂ → Prop}
    (eQ : Q₁ ≃ Q₂) (eL : L₁ ≃ L₂)
    (hG : ∀ q q', G₂.Adj (eQ q) (eQ q') ↔ G₁.Adj q q')
    (hqL : ∀ q l, qToL₂ (eQ q) (eL l) ↔ qToL₁ q l)
    (hlQ : ∀ l q, lToQ₂ (eL l) (eQ q) ↔ lToQ₁ l q) :
    ∀ u v : AbstractNode Q₁ L₁,
      (abstractDigraph G₂ qToL₂ lToQ₂).Adj (Equiv.sumCongr eQ eL u) (Equiv.sumCongr eQ eL v) ↔
        (abstractDigraph G₁ qToL₁ lToQ₁).Adj u v := by
  intro u v
  cases u with
  | inl q₁ =>
    cases v with
    | inl q₂ => exact hG q₁ q₂
    | inr l => exact hqL q₁ l
  | inr l₁ =>
    cases v with
    | inl q₂ => exact hlQ l₁ q₂
    | inr l₂ =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, abstractDigraph_adj_inr_inr]
      constructor
      · rintro ⟨hne, q₂, h₁, h₂⟩
        refine ⟨fun h ↦ hne (congrArg eL h), eQ.symm q₂, ?_, ?_⟩
        · rcases h₁ with h₁ | h₁
          · exact Or.inl ((hqL (eQ.symm q₂) l₁).mp (by simpa using h₁))
          · exact Or.inr ((hlQ l₁ (eQ.symm q₂)).mp (by simpa using h₁))
        · rcases h₂ with h₂ | h₂
          · exact Or.inl ((hqL (eQ.symm q₂) l₂).mp (by simpa using h₂))
          · exact Or.inr ((hlQ l₂ (eQ.symm q₂)).mp (by simpa using h₂))
      · rintro ⟨hne, q₁, h₁, h₂⟩
        refine ⟨fun h ↦ hne (eL.injective h), eQ q₁, ?_, ?_⟩
        · simpa [LinearTileIncident, hqL, hlQ] using h₁
        · simpa [LinearTileIncident, hqL, hlQ] using h₂

/-- Restructuring the internal binary addition/scaling trees of linear tiles without changing
their canonical coefficient maps leaves the abstracted data flow graph strictly identical
(Section 4.2–4.3, `main.tex:488-497`). -/
theorem abstractDigraph_invariant_of_linearTileTree_coeffs_eq {F Q L : Type*} [CommSemiring F]
    (G_Q : Digraph Q) (trees₁ trees₂ : L → LinearTileTree F Q)
    (hcoeff : ∀ l : L, (trees₁ l).coeffs = (trees₂ l).coeffs)
    (lToQ : L → Q → Prop) :
    abstractDigraph G_Q (fun q l ↦ q ∈ (trees₁ l).coeffs.support) lToQ =
    abstractDigraph G_Q (fun q l ↦ q ∈ (trees₂ l).coeffs.support) lToQ := by
  ext u v
  cases u with
  | inl q₁ =>
    cases v with
    | inl q₂ => rfl
    | inr l => simp [abstractDigraph, hcoeff l]
  | inr l₁ =>
    cases v with
    | inl q₂ => rfl
    | inr l₂ => simp [abstractDigraph, LinearTileIncident, hcoeff]

end Papers.arxiv_2309_04274
