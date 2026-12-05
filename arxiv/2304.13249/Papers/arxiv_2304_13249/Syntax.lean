module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Ohno, Misato Nakabayashi, "A
   Security Verification Framework of Cryptographic Protocols Using Machine Learning",
   arXiv:2304.13249, https://arxiv.org/abs/2304.13249. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Syntax Tree Representation of Cryptographic Protocols

Formalizes the abstract syntax tree representation of cryptographic protocols from
Ohno & Nakabayashi, *A Security Verification Framework of Cryptographic Protocols Using Machine
Learning* (`arXiv:2304.13249`, Sections 3.1, 4.1, 4.2.3, 4.3, and 5.1; Tables 1–3; Equation (10)).

## Main definitions

* `LabeledTree`: finite rooted ordered rose trees with arbitrary branching, carrying node counts,
  edge counts, depth, maximum branching degree, order-oblivious label multisets, and sibling
  permutation equivalence (`LabeledTree.ChildPerm`).
* `NodeLabel`, `MessageTerm`, `ProtocolStep`, `Protocol`: the three-tier protocol grammar
  distinguishing behavior root nodes ($\mathbf{BN}$), function internal nodes ($\mathbf{FN}$),
  and atomic leaf nodes ($\mathbf{AN}$), together with protocol size (`protocolSize`).
* `Party`, `KeyExchangeAtom`, `KeyExchangeFunc`, `KeyExchangeBehavior`: the concrete two-party
  key exchange vocabulary of Tables 1–3 (`main.tex:836-908`), public atoms
  $\mathbf{AN}_{\mathbf{Pub}}$, and initial party knowledge sets $\mathbf{AN}_I, \mathbf{AN}_R$.
* Concrete benchmark protocols from the paper: ISO/IEC 11770-3 Key Transport Mechanism 4
  (`iso11770Protocol`, Eq. (10)), its Rule-1 insecure augmentation (`iso11770AugmentedProtocol`,
  `main.tex:758-762`), the worked generation example (`exampleGeneratedProtocol` and
  `exampleKeyEstProtocol`, `main.tex:631-686`), and the sign/encrypt structural pair
  (`signThenEncryptProtocol`, `encryptThenSignProtocol`, `main.tex:773-782`).

## Main results

* `LabeledTree.edgeCount_add_one`: for every rooted tree `t`, `t.edgeCount + 1 = t.nodeCount`.
* `ProtocolStep.toLabeledTree_injective`: conversion to `LabeledTree` is injective.
* `length_le_protocolSize`: the number of messages in a protocol is bounded by `protocolSize P`.
* `protocolEdgeCount_add_length`: total child edges plus message count equals `protocolSize P`.
-/

namespace Papers.arxiv_2304_13249

public section

universe u v w

/-! ### General Rooted Labeled Trees -/

/-- A finite rooted ordered tree whose nodes carry labels in `α` and have arbitrary finite
branching. Used to represent message syntax trees (`main.tex:472`). -/
inductive LabeledTree (α : Type u) : Type u where
  | node (label : α) (children : List (LabeledTree α)) : LabeledTree α
  deriving Repr

namespace LabeledTree

/-- Structural induction principle for `LabeledTree`. -/
theorem induction {α : Type u} {motive : LabeledTree α → Prop}
    (hnode : ∀ (a : α) (cs : List (LabeledTree α)),
      (∀ c ∈ cs, motive c) → motive (.node a cs)) :
    ∀ t : LabeledTree α, motive t
  | .node a cs => hnode a cs (fun c hc ↦
      have : sizeOf c < sizeOf (LabeledTree.node a cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]
        omega
      induction hnode c)
termination_by t => sizeOf t

/-- Root label of a `LabeledTree`. -/
def rootLabel {α : Type u} : LabeledTree α → α
  | .node a _ => a

/-- Direct children of the root of a `LabeledTree`. -/
def rootChildren {α : Type u} : LabeledTree α → List (LabeledTree α)
  | .node _ cs => cs

@[simp]
theorem rootLabel_node {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    rootLabel (.node a cs) = a := by rfl

@[simp]
theorem rootChildren_node {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    rootChildren (.node a cs) = cs := by rfl

/-- Total number of nodes in a `LabeledTree`. -/
def nodeCount {α : Type u} : LabeledTree α → ℕ
  | .node _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ ↦ nodeCount c).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [node.sizeOf_spec]
  omega

@[simp]
theorem nodeCount_node {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    nodeCount (.node a cs) = 1 + (cs.map nodeCount).sum := by
  rw [nodeCount]
  congr 1
  simp

/-- Every `LabeledTree` contains at least its root node. -/
theorem one_le_nodeCount {α : Type u} (t : LabeledTree α) : 1 ≤ t.nodeCount := by
  cases t with
  | node a cs =>
    rw [nodeCount_node]
    omega

/-- Every `LabeledTree` has positive node count. -/
theorem nodeCount_pos {α : Type u} (t : LabeledTree α) : 0 < t.nodeCount :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one t.one_le_nodeCount

/-- Sum of child counts (number of parent-to-child edges) across all nodes of a `LabeledTree`. -/
def edgeCount {α : Type u} : LabeledTree α → ℕ
  | .node _ cs => cs.length + (cs.attach.map fun ⟨c, _⟩ ↦ edgeCount c).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [node.sizeOf_spec]
  omega

@[simp]
theorem edgeCount_node {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    edgeCount (.node a cs) = cs.length + (cs.map edgeCount).sum := by
  rw [edgeCount]
  congr 1
  simp

/-- Fundamental tree edge-count identity: a finite rooted tree with `N` nodes has exactly `N - 1`
parent-to-child edges (`edgeCount t + 1 = nodeCount t`). -/
theorem edgeCount_add_one {α : Type u} (t : LabeledTree α) :
    t.edgeCount + 1 = t.nodeCount := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    rw [edgeCount_node, nodeCount_node]
    have hsum : (cs.map edgeCount).sum + cs.length = (cs.map nodeCount).sum := by
      clear a
      induction cs with
      | nil => simp
      | cons c rest hrest =>
        have hc : c.edgeCount + 1 = c.nodeCount := ih c (List.mem_cons_self ..)
        have hrec : (rest.map edgeCount).sum + rest.length = (rest.map nodeCount).sum :=
          hrest (fun x hx ↦ ih x (List.mem_cons_of_mem c hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    omega

/-- Equivalent subtraction form of `edgeCount_add_one`. -/
theorem edgeCount_eq_nodeCount_sub_one {α : Type u} (t : LabeledTree α) :
    t.edgeCount = t.nodeCount - 1 := by
  have h := t.edgeCount_add_one
  omega

/-- Maximum number of direct children of any node in a `LabeledTree`. -/
def maxDegree {α : Type u} : LabeledTree α → ℕ
  | .node _ cs =>
    max cs.length ((cs.attach.map fun ⟨c, _⟩ ↦ maxDegree c).foldr max 0)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [node.sizeOf_spec]
  omega

@[simp]
theorem maxDegree_node {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    maxDegree (.node a cs) = max cs.length ((cs.map maxDegree).foldr max 0) := by
  rw [maxDegree]
  congr 2
  simp

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- The root's child count is bounded by `maxDegree`. -/
theorem length_children_le_maxDegree {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    cs.length ≤ maxDegree (.node a cs) := by
  rw [maxDegree_node]
  exact le_max_left _ _

/-- Every child subtree has `maxDegree` bounded by the parent tree's `maxDegree`. -/
theorem maxDegree_le_of_mem_children {α : Type u} {a : α} {cs : List (LabeledTree α)}
    {c : LabeledTree α} (hc : c ∈ cs) :
    c.maxDegree ≤ maxDegree (.node a cs) := by
  rw [maxDegree_node]
  exact le_trans (le_foldr_max (List.mem_map_of_mem hc)) (le_max_right _ _)

/-- Height (depth) of a `LabeledTree`, with a leaf having depth `0`. -/
def depth {α : Type u} : LabeledTree α → ℕ
  | .node _ [] => 0
  | .node _ (c :: cs) =>
    1 + (((c :: cs).attach.map fun ⟨t, _⟩ ↦ depth t).foldr max 0)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf t < sizeOf (c :: cs) := List.sizeOf_lt_of_mem ‹t ∈ c :: cs›
  simp only [node.sizeOf_spec]
  omega

@[simp]
theorem depth_leaf {α : Type u} (a : α) : depth (.node a []) = 0 := by
  rw [depth]

/-- Order-oblivious multiset of all node labels in a `LabeledTree`. -/
def labelMultiset {α : Type u} : LabeledTree α → Multiset α
  | .node a cs => a ::ₘ (cs.attach.map fun ⟨c, _⟩ ↦ labelMultiset c).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [node.sizeOf_spec]
  omega

@[simp]
theorem labelMultiset_node {α : Type u} (a : α) (cs : List (LabeledTree α)) :
    labelMultiset (.node a cs) = a ::ₘ (cs.map labelMultiset).sum := by
  rw [labelMultiset]
  congr 2
  simp

/-- The cardinality of `labelMultiset t` equals `nodeCount t`. -/
theorem card_labelMultiset {α : Type u} (t : LabeledTree α) :
    (t.labelMultiset).card = t.nodeCount := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    rw [labelMultiset_node, nodeCount_node, Multiset.card_cons]
    have hsum : ((cs.map labelMultiset).sum).card = (cs.map nodeCount).sum := by
      clear a
      induction cs with
      | nil => simp
      | cons c rest hrest =>
        simp only [List.map_cons, List.sum_cons, Multiset.card_add]
        rw [ih c (List.mem_cons_self ..), hrest (fun x hx ↦ ih x (List.mem_cons_of_mem c hx))]
    omega

mutual
/-- Equivalence of `LabeledTree`s up to arbitrary permutation of sibling children at any node.
Child-Sum Tree-LSTM (Eqs. (4)–(5)) is invariant under `ChildPerm`. -/
inductive ChildPerm {α : Type u} : LabeledTree α → LabeledTree α → Prop where
  | node {a : α} {cs₁ cs' cs₂ : List (LabeledTree α)}
      (hperm : List.Perm cs₁ cs') (hlist : ChildPermList cs' cs₂) :
      ChildPerm (.node a cs₁) (.node a cs₂)

/-- Elementwise lift of `ChildPerm` to child lists. -/
inductive ChildPermList {α : Type u} :
    List (LabeledTree α) → List (LabeledTree α) → Prop where
  | nil : ChildPermList [] []
  | cons {x y : LabeledTree α} {xs ys : List (LabeledTree α)}
      (hxy : ChildPerm x y) (hxs : ChildPermList xs ys) :
      ChildPermList (x :: xs) (y :: ys)
end

/-- Reflexivity of `ChildPermList`. -/
theorem ChildPermList.refl {α : Type u} (cs : List (LabeledTree α))
    (h : ∀ c ∈ cs, ChildPerm c c) : ChildPermList cs cs := by
  induction cs with
  | nil => exact .nil
  | cons c rest ih =>
    exact .cons (h c (List.mem_cons_self ..))
      (ih (fun x hx ↦ h x (List.mem_cons_of_mem c hx)))

/-- Reflexivity of `ChildPerm`. -/
theorem ChildPerm.refl {α : Type u} (t : LabeledTree α) : ChildPerm t t := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    exact .node (List.Perm.refl cs) (ChildPermList.refl cs ih)

/-- Direct sibling permutation implies `ChildPerm`. -/
theorem ChildPerm.of_perm {α : Type u} (a : α) {cs₁ cs₂ : List (LabeledTree α)}
    (hp : List.Perm cs₁ cs₂) : ChildPerm (.node a cs₁) (.node a cs₂) :=
  .node hp (ChildPermList.refl cs₂ (fun c _ ↦ ChildPerm.refl c))

/-- If `f` agrees on all pairs related by `ChildPerm`, then `List.map f` agrees on lists related by
`ChildPermList`. -/
theorem ChildPermList.map_eq {α : Type u} {β : Type v} {f : LabeledTree α → β}
    {cs₁ cs₂ : List (LabeledTree α)} (hf : ChildPermList cs₁ cs₂)
    (heq : ∀ c ∈ cs₁, ∀ d, ChildPerm c d → f c = f d) :
    cs₁.map f = cs₂.map f := by
  induction cs₁ generalizing cs₂ with
  | nil =>
    cases hf
    rfl
  | cons x xs ih =>
    cases hf with
    | cons hxy hxs =>
      simp only [List.map_cons]
      rw [heq x (List.mem_cons_self ..) _ hxy,
        ih hxs (fun z hz ↦ heq z (List.mem_cons_of_mem x hz))]

/-- `ChildPerm` preserves `nodeCount`. -/
theorem ChildPerm.nodeCount_eq {α : Type u} {t₁ t₂ : LabeledTree α} (h : ChildPerm t₁ t₂) :
    t₁.nodeCount = t₂.nodeCount := by
  induction t₁ using LabeledTree.induction generalizing t₂ with
  | hnode a cs₁ ih =>
    cases h with
    | node hp hf =>
      rw [nodeCount_node, nodeCount_node]
      congr 1
      rw [(hp.map nodeCount).sum_eq,
        hf.map_eq (fun c hc d ↦ ih c (hp.mem_iff.mpr hc))]

/-- `ChildPerm` preserves `labelMultiset`. -/
theorem ChildPerm.labelMultiset_eq {α : Type u} {t₁ t₂ : LabeledTree α} (h : ChildPerm t₁ t₂) :
    t₁.labelMultiset = t₂.labelMultiset := by
  induction t₁ using LabeledTree.induction generalizing t₂ with
  | hnode a cs₁ ih =>
    cases h with
    | node hp hf =>
      rw [labelMultiset_node, labelMultiset_node]
      congr 1
      rw [(hp.map labelMultiset).sum_eq,
        hf.map_eq (fun c hc d ↦ ih c (hp.mem_iff.mpr hc))]

end LabeledTree

/-! ### Three-Tier Cryptographic Protocol Grammar (`AN`, `FN`, `BN`) -/

/-- Disjoint union of the three node kinds in Section 4.1 (`main.tex:496-499`):
behavior nodes $\mathbf{BN}$ (root), function nodes $\mathbf{FN}$ (internal), and atomic nodes
$\mathbf{AN}$ (leaf). -/
inductive NodeLabel (Behav : Type u) (Atom : Type v) (Func : Type w) :
    Type (max u v w) where
  | behavior (b : Behav) : NodeLabel Behav Atom Func
  | func (f : Func) : NodeLabel Behav Atom Func
  | atom (a : Atom) : NodeLabel Behav Atom Func
  deriving DecidableEq, Repr

/-- Message syntax tree built from atomic leaf nodes `Atom` ($\mathbf{AN}$) and function
internal nodes `Func` ($\mathbf{FN}$) with arbitrary-arity child lists (`main.tex:471-472`). -/
inductive MessageTerm (Atom : Type v) (Func : Type w) : Type (max v w) where
  | atom (a : Atom) : MessageTerm Atom Func
  | app (f : Func) (args : List (MessageTerm Atom Func)) : MessageTerm Atom Func
  deriving Repr

namespace MessageTerm

/-- Structural induction principle for `MessageTerm`. -/
theorem induction {Atom : Type v} {Func : Type w} {motive : MessageTerm Atom Func → Prop}
    (hatom : ∀ a, motive (.atom a))
    (happ : ∀ f args, (∀ t ∈ args, motive t) → motive (.app f args)) :
    ∀ t : MessageTerm Atom Func, motive t
  | .atom a => hatom a
  | .app f args => happ f args (fun t ht ↦
      have : sizeOf t < sizeOf (MessageTerm.app f args) := by
        have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ht
        simp only [app.sizeOf_spec]
        omega
      induction hatom happ t)
termination_by t => sizeOf t

/-- Computable Boolean structural equality test for `MessageTerm`. -/
@[expose] def beq {Atom : Type v} {Func : Type w} [DecidableEq Atom] [DecidableEq Func] :
    MessageTerm Atom Func → MessageTerm Atom Func → Bool
  | .atom a₁, .atom a₂ => decide (a₁ = a₂)
  | .app f₁ args₁, .app f₂ args₂ =>
    decide (f₁ = f₂) && beqList args₁ args₂
  | _, _ => false
where
  /-- List lift of `MessageTerm.beq`. -/
  beqList : List (MessageTerm Atom Func) → List (MessageTerm Atom Func) → Bool
  | [], [] => true
  | t₁ :: ts₁, t₂ :: ts₂ => beq t₁ t₂ && beqList ts₁ ts₂
  | _, _ => false

/-- Correctness of `MessageTerm.beq`. -/
theorem beq_eq_true_iff {Atom : Type v} {Func : Type w}
    [DecidableEq Atom] [DecidableEq Func] :
    ∀ t₁ t₂ : MessageTerm Atom Func, beq t₁ t₂ = true ↔ t₁ = t₂ := by
  intro t₁
  induction t₁ using MessageTerm.induction with
  | hatom a₁ =>
    intro t₂
    cases t₂ with
    | atom a₂ => simp [beq]
    | app f₂ args₂ => simp [beq]
  | happ f₁ args₁ ih =>
    intro t₂
    cases t₂ with
    | atom a₂ => simp [beq]
    | app f₂ args₂ =>
      simp only [beq, Bool.and_eq_true, decide_eq_true_eq, app.injEq]
      constructor
      · rintro ⟨rfl, hlist⟩
        refine ⟨rfl, ?_⟩
        clear f₁
        induction args₁ generalizing args₂ with
        | nil =>
          cases args₂ with
          | nil => rfl
          | cons _ _ => simp [beq.beqList] at hlist
        | cons x xs hxs =>
          cases args₂ with
          | nil => simp [beq.beqList] at hlist
          | cons y ys =>
            simp only [beq.beqList, Bool.and_eq_true] at hlist
            have hxy : x = y := (ih x (List.mem_cons_self ..) y).mp hlist.1
            have hys : xs = ys :=
              hxs (fun z hz ↦ ih z (List.mem_cons_of_mem x hz)) ys hlist.2
            rw [hxy, hys]
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        clear f₁
        induction args₁ with
        | nil => rfl
        | cons x xs hxs =>
          simp only [beq.beqList, Bool.and_eq_true]
          exact ⟨(ih x (List.mem_cons_self ..) x).mpr rfl,
            hxs (fun z hz ↦ ih z (List.mem_cons_of_mem x hz))⟩

instance instDecidableEq {Atom : Type v} {Func : Type w}
    [DecidableEq Atom] [DecidableEq Func] : DecidableEq (MessageTerm Atom Func) :=
  fun t₁ t₂ ↦
    if h : beq t₁ t₂ = true then
      isTrue ((beq_eq_true_iff t₁ t₂).mp h)
    else
      isFalse (fun heq ↦ h ((beq_eq_true_iff t₁ t₂).mpr heq))

/-- Number of nodes in a `MessageTerm`. -/
def nodeCount {Atom : Type v} {Func : Type w} : MessageTerm Atom Func → ℕ
  | .atom _ => 1
  | .app _ args => 1 + (args.attach.map fun ⟨t, _⟩ ↦ nodeCount t).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
  simp only [app.sizeOf_spec]
  omega

@[simp]
theorem nodeCount_atom {Atom : Type v} {Func : Type w} (a : Atom) :
    nodeCount (Func := Func) (.atom a) = 1 := by
  rw [nodeCount]

@[simp]
theorem nodeCount_app {Atom : Type v} {Func : Type w} (f : Func)
    (args : List (MessageTerm Atom Func)) :
    nodeCount (.app f args) = 1 + (args.map nodeCount).sum := by
  rw [nodeCount]
  congr 1
  simp

/-- Every `MessageTerm` has at least one node. -/
theorem one_le_nodeCount {Atom : Type v} {Func : Type w} (t : MessageTerm Atom Func) :
    1 ≤ t.nodeCount := by
  cases t with
  | atom a => simp
  | app f args =>
    rw [nodeCount_app]
    omega

/-- Embedding of a `MessageTerm` into a `LabeledTree (NodeLabel Behav Atom Func)`. -/
def toLabeledTree {Behav : Type u} {Atom : Type v} {Func : Type w} :
    MessageTerm Atom Func → LabeledTree (NodeLabel Behav Atom Func)
  | .atom a => .node (.atom a) []
  | .app f args => .node (.func f) (args.attach.map fun ⟨t, _⟩ ↦ toLabeledTree t)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
  simp only [app.sizeOf_spec]
  omega

@[simp]
theorem toLabeledTree_atom {Behav : Type u} {Atom : Type v} {Func : Type w} (a : Atom) :
    toLabeledTree (Behav := Behav) (Func := Func) (.atom a) = .node (.atom a) [] := by
  rw [toLabeledTree]

@[simp]
theorem toLabeledTree_app {Behav : Type u} {Atom : Type v} {Func : Type w} (f : Func)
    (args : List (MessageTerm Atom Func)) :
    toLabeledTree (Behav := Behav) (.app f args) =
      .node (.func f) (args.map toLabeledTree) := by
  rw [toLabeledTree]
  congr 1
  simp

/-- `MessageTerm.toLabeledTree` preserves node count. -/
@[simp]
theorem nodeCount_toLabeledTree {Behav : Type u} {Atom : Type v} {Func : Type w}
    (t : MessageTerm Atom Func) :
    (t.toLabeledTree (Behav := Behav)).nodeCount = t.nodeCount := by
  induction t using MessageTerm.induction with
  | hatom a => simp
  | happ f args ih =>
    rw [toLabeledTree_app, LabeledTree.nodeCount_node, nodeCount_app, List.map_map]
    congr 1
    have hmap : args.map (LabeledTree.nodeCount ∘ toLabeledTree (Behav := Behav)) =
        args.map nodeCount := by
      refine List.map_congr_left (fun x hx ↦ ?_)
      exact ih x hx
    rw [hmap]

/-- `MessageTerm.toLabeledTree` is injective: distinct message terms have distinct syntax trees. -/
theorem toLabeledTree_injective {Behav : Type u} {Atom : Type v} {Func : Type w} :
    Function.Injective (toLabeledTree (Behav := Behav) (Atom := Atom) (Func := Func)) := by
  intro t₁
  induction t₁ using MessageTerm.induction with
  | hatom a₁ =>
    intro t₂ h
    cases t₂ with
    | atom a₂ =>
      simp only [toLabeledTree_atom, LabeledTree.node.injEq, NodeLabel.atom.injEq,
        and_true] at h
      rw [h]
    | app f₂ args₂ =>
      simp [toLabeledTree_atom, toLabeledTree_app] at h
  | happ f₁ args₁ ih =>
    intro t₂ h
    cases t₂ with
    | atom a₂ =>
      simp [toLabeledTree_atom, toLabeledTree_app] at h
    | app f₂ args₂ =>
      simp only [toLabeledTree_app, LabeledTree.node.injEq, NodeLabel.func.injEq] at h
      rcases h with ⟨rfl, hmap⟩
      congr 1
      clear f₁
      induction args₁ generalizing args₂ with
      | nil =>
        cases args₂ with
        | nil => rfl
        | cons _ _ => simp at hmap
      | cons x xs hxs =>
        cases args₂ with
        | nil => simp at hmap
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rw [ih x (List.mem_cons_self ..) hmap.1,
            hxs (fun z hz ↦ ih z (List.mem_cons_of_mem x hz)) ys hmap.2]

/-- Finite set of all atomic leaves occurring in a `MessageTerm`. -/
def atoms {Atom : Type v} {Func : Type w} [DecidableEq Atom] :
    MessageTerm Atom Func → Finset Atom
  | .atom a => {a}
  | .app _ args => (args.attach.map fun ⟨t, _⟩ ↦ atoms t).foldr (· ∪ ·) ∅
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
  simp only [app.sizeOf_spec]
  omega

@[simp]
theorem atoms_atom {Atom : Type v} {Func : Type w} [DecidableEq Atom] (a : Atom) :
    atoms (Func := Func) (.atom a) = {a} := by
  rw [atoms]

@[simp]
theorem atoms_app {Atom : Type v} {Func : Type w} [DecidableEq Atom] (f : Func)
    (args : List (MessageTerm Atom Func)) :
    atoms (.app f args) = (args.map atoms).foldr (· ∪ ·) ∅ := by
  rw [atoms]
  congr 1
  simp

/-- Membership in `atoms (.app f args)` holds iff the atom appears in some argument. -/
theorem mem_atoms_app {Atom : Type v} {Func : Type w} [DecidableEq Atom] {f : Func}
    {args : List (MessageTerm Atom Func)} {a : Atom} :
    a ∈ atoms (.app f args) ↔ ∃ t ∈ args, a ∈ t.atoms := by
  rw [atoms_app]
  induction args with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    rw [ih]

/-- Finite set of all function symbols occurring in a `MessageTerm`. -/
def funcs {Atom : Type v} {Func : Type w} [DecidableEq Func] :
    MessageTerm Atom Func → Finset Func
  | .atom _ => ∅
  | .app f args => insert f ((args.attach.map fun ⟨t, _⟩ ↦ funcs t).foldr (· ∪ ·) ∅)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
  simp only [app.sizeOf_spec]
  omega

@[simp]
theorem funcs_atom {Atom : Type v} {Func : Type w} [DecidableEq Func] (a : Atom) :
    funcs (Func := Func) (.atom a) = ∅ := by
  rw [funcs]

@[simp]
theorem funcs_app {Atom : Type v} {Func : Type w} [DecidableEq Func] (f : Func)
    (args : List (MessageTerm Atom Func)) :
    funcs (.app f args) = insert f ((args.map funcs).foldr (· ∪ ·) ∅) := by
  rw [funcs]
  congr 2
  simp

/-- Membership in `funcs (.app f args)` holds iff `g = f` or `g` occurs in some child term. -/
theorem mem_funcs_app {Atom : Type v} {Func : Type w} [DecidableEq Func] {f g : Func}
    {args : List (MessageTerm Atom Func)} :
    g ∈ funcs (.app f args) ↔ g = f ∨ ∃ t ∈ args, g ∈ t.funcs := by
  rw [funcs_app, Finset.mem_insert]
  refine or_congr_right ?_
  induction args with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    rw [ih]

/-- Maximum branching degree inside a `MessageTerm`. -/
def maxDegree {Atom : Type v} {Func : Type w} : MessageTerm Atom Func → ℕ
  | .atom _ => 0
  | .app _ args => max args.length ((args.attach.map fun ⟨t, _⟩ ↦ maxDegree t).foldr max 0)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
  simp only [app.sizeOf_spec]
  omega

@[simp]
theorem maxDegree_atom {Atom : Type v} {Func : Type w} (a : Atom) :
    maxDegree (Func := Func) (.atom a) = 0 := by
  rw [maxDegree]

@[simp]
theorem maxDegree_app {Atom : Type v} {Func : Type w} (f : Func)
    (args : List (MessageTerm Atom Func)) :
    maxDegree (.app f args) = max args.length ((args.map maxDegree).foldr max 0) := by
  rw [maxDegree]
  congr 2
  simp

end MessageTerm

/-- A single message/action step of a cryptographic protocol: a root behavior node `behavior`
($\in \mathbf{BN}$) together with its payload list of message syntax trees (`main.tex:472, 498`). -/
@[ext]
structure ProtocolStep (Behav : Type u) (Atom : Type v) (Func : Type w) :
    Type (max u v w) where
  /-- Root behavior node (e.g. `sendIR`, `sendRI`, `acceptI`, `acceptR`). -/
  behavior : Behav
  /-- Sequence of top-level message elements attached to the root behavior node. -/
  payload : List (MessageTerm Atom Func)
  deriving DecidableEq, Repr

namespace ProtocolStep

/-- Syntax-tree representation of a protocol step (`main.tex:472`, Fig. 3). -/
@[expose] def toLabeledTree {Behav : Type u} {Atom : Type v} {Func : Type w}
    (step : ProtocolStep Behav Atom Func) : LabeledTree (NodeLabel Behav Atom Func) :=
  .node (.behavior step.behavior) (step.payload.map MessageTerm.toLabeledTree)

/-- Constructor equation for `ProtocolStep.toLabeledTree`. -/
@[simp]
theorem toLabeledTree_mk {Behav : Type u} {Atom : Type v} {Func : Type w}
    (b : Behav) (payload : List (MessageTerm Atom Func)) :
    (⟨b, payload⟩ : ProtocolStep Behav Atom Func).toLabeledTree =
      .node (.behavior b) (payload.map MessageTerm.toLabeledTree) := by rfl

/-- Number of nodes in a protocol step's syntax tree (root behavior node plus all payload nodes). -/
@[expose] def nodeCount {Behav : Type u} {Atom : Type v} {Func : Type w}
    (step : ProtocolStep Behav Atom Func) : ℕ :=
  1 + (step.payload.map MessageTerm.nodeCount).sum

/-- Constructor equation for `ProtocolStep.nodeCount`. -/
@[simp]
theorem nodeCount_mk {Behav : Type u} {Atom : Type v} {Func : Type w}
    (b : Behav) (payload : List (MessageTerm Atom Func)) :
    (⟨b, payload⟩ : ProtocolStep Behav Atom Func).nodeCount =
      1 + (payload.map MessageTerm.nodeCount).sum := by rfl

/-- `ProtocolStep.nodeCount` agrees with `LabeledTree.nodeCount` of its syntax tree. -/
@[simp]
theorem nodeCount_toLabeledTree {Behav : Type u} {Atom : Type v} {Func : Type w}
    (step : ProtocolStep Behav Atom Func) :
    step.toLabeledTree.nodeCount = step.nodeCount := by
  simp only [toLabeledTree, nodeCount, LabeledTree.nodeCount_node, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  exact MessageTerm.nodeCount_toLabeledTree t

/-- Every protocol step has at least one node (its root behavior node). -/
theorem one_le_nodeCount {Behav : Type u} {Atom : Type v} {Func : Type w}
    (step : ProtocolStep Behav Atom Func) : 1 ≤ step.nodeCount := by
  simp only [nodeCount]
  omega

/-- Conversion of protocol steps to `LabeledTree` is injective. -/
theorem toLabeledTree_injective {Behav : Type u} {Atom : Type v} {Func : Type w} :
    Function.Injective (toLabeledTree (Behav := Behav) (Atom := Atom) (Func := Func)) := by
  intro s₁ s₂ h
  simp only [toLabeledTree, LabeledTree.node.injEq, NodeLabel.behavior.injEq] at h
  rcases h with ⟨hb, hp⟩
  have hpay : s₁.payload = s₂.payload :=
    List.map_injective_iff.mpr MessageTerm.toLabeledTree_injective hp
  exact ProtocolStep.ext hb hpay

end ProtocolStep

/-- A cryptographic protocol is a finite sequence of message/behavior steps (`main.tex:470`). -/
abbrev Protocol (Behav : Type u) (Atom : Type v) (Func : Type w) :=
  List (ProtocolStep Behav Atom Func)

/-- Protocol size, defined as the total number of nodes across all message syntax trees in the
protocol (`main.tex:811`). -/
def protocolSize {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P : Protocol Behav Atom Func) : ℕ :=
  (P.map ProtocolStep.nodeCount).sum

@[simp]
theorem protocolSize_nil {Behav : Type u} {Atom : Type v} {Func : Type w} :
    protocolSize ([] : Protocol Behav Atom Func) = 0 := by rfl

@[simp]
theorem protocolSize_cons {Behav : Type u} {Atom : Type v} {Func : Type w}
    (s : ProtocolStep Behav Atom Func) (P : Protocol Behav Atom Func) :
    protocolSize (s :: P) = s.nodeCount + protocolSize P := by rfl

@[simp]
theorem protocolSize_append {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P₁ P₂ : Protocol Behav Atom Func) :
    protocolSize (P₁ ++ P₂) = protocolSize P₁ + protocolSize P₂ := by
  simp [protocolSize, List.map_append, List.sum_append]

/-- The number of messages in a protocol is bounded by the total number of nodes in the protocol
(`main.tex:817`). -/
theorem length_le_protocolSize {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P : Protocol Behav Atom Func) : P.length ≤ protocolSize P := by
  induction P with
  | nil => simp
  | cons s rest ih =>
    have hs : 1 ≤ s.nodeCount := s.one_le_nodeCount
    simp only [List.length_cons, protocolSize_cons]
    omega

/-- A nonempty protocol has positive `protocolSize`. -/
theorem protocolSize_pos_of_ne_nil {Behav : Type u} {Atom : Type v} {Func : Type w}
    {P : Protocol Behav Atom Func} (hP : P ≠ []) : 0 < protocolSize P := by
  have h1 : 0 < P.length := List.length_pos_of_ne_nil hP
  exact lt_of_lt_of_le h1 (length_le_protocolSize P)

/-- Total number of parent-to-child edges summed across all syntax trees of a protocol. -/
def protocolEdgeCount {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P : Protocol Behav Atom Func) : ℕ :=
  (P.map fun s ↦ s.toLabeledTree.edgeCount).sum

@[simp]
theorem protocolEdgeCount_nil {Behav : Type u} {Atom : Type v} {Func : Type w} :
    protocolEdgeCount ([] : Protocol Behav Atom Func) = 0 := by rfl

@[simp]
theorem protocolEdgeCount_cons {Behav : Type u} {Atom : Type v} {Func : Type w}
    (s : ProtocolStep Behav Atom Func) (P : Protocol Behav Atom Func) :
    protocolEdgeCount (s :: P) = s.toLabeledTree.edgeCount + protocolEdgeCount P := by rfl

/-- Total tree edges plus number of protocol steps equals total protocol size. -/
theorem protocolEdgeCount_add_length {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P : Protocol Behav Atom Func) :
    protocolEdgeCount P + P.length = protocolSize P := by
  induction P with
  | nil => simp
  | cons s rest ih =>
    have hs : s.toLabeledTree.edgeCount + 1 = s.nodeCount := by
      rw [← s.nodeCount_toLabeledTree]
      exact s.toLabeledTree.edgeCount_add_one
    simp only [protocolEdgeCount_cons, List.length_cons, protocolSize_cons]
    omega

/-- Order-oblivious multiset of all node labels occurring across a protocol (modeling
bag-of-nodes / fixed-vector conversions such as TLM that ignore nesting hierarchy). -/
def protocolMultiset {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P : Protocol Behav Atom Func) : Multiset (NodeLabel Behav Atom Func) :=
  (P.map fun s ↦ s.toLabeledTree.labelMultiset).sum

@[simp]
theorem protocolMultiset_nil {Behav : Type u} {Atom : Type v} {Func : Type w} :
    protocolMultiset ([] : Protocol Behav Atom Func) = 0 := by rfl

@[simp]
theorem protocolMultiset_cons {Behav : Type u} {Atom : Type v} {Func : Type w}
    (s : ProtocolStep Behav Atom Func) (P : Protocol Behav Atom Func) :
    protocolMultiset (s :: P) = s.toLabeledTree.labelMultiset + protocolMultiset P := by rfl

/-- The cardinality of `protocolMultiset P` equals `protocolSize P`. -/
theorem card_protocolMultiset {Behav : Type u} {Atom : Type v} {Func : Type w}
    (P : Protocol Behav Atom Func) : (protocolMultiset P).card = protocolSize P := by
  induction P with
  | nil => simp
  | cons s rest ih =>
    rw [protocolMultiset_cons, Multiset.card_add, LabeledTree.card_labelMultiset,
      ProtocolStep.nodeCount_toLabeledTree, ih, protocolSize_cons]

/-! ### Concrete Two-Party Key Exchange Primitives (Tables 1–3, `main.tex:836-908`) -/

/-- The two protocol parties: initiator $I$ and responder $R$ (`main.tex:303, 838`). -/
inductive Party : Type where
  | initiator : Party
  | responder : Party
  deriving DecidableEq, Repr

namespace Party

/-- The communicating partner of a party. -/
def other : Party → Party
  | .initiator => .responder
  | .responder => .initiator

@[simp]
theorem other_initiator : other .initiator = .responder := by rfl

@[simp]
theorem other_responder : other .responder = .initiator := by rfl

@[simp]
theorem other_other (p : Party) : p.other.other = p := by
  cases p <;> rfl

instance instFintype : Fintype Party where
  elems := {.initiator, .responder}
  complete := fun p ↦ by cases p <;> simp

end Party

/-- Atomic protocol message components $\mathbf{AN}$ (Table 1, `main.tex:844-861`). -/
inductive KeyExchangeAtom : Type where
  /-- Party identifier $\mathit{ID}_P$. -/
  | id (p : Party) : KeyExchangeAtom
  /-- Ephemeral secret key $\mathit{esk}_P$. -/
  | esk (p : Party) : KeyExchangeAtom
  /-- Static / long-term secret key $\mathit{lsk}_P$. -/
  | lsk (p : Party) : KeyExchangeAtom
  /-- Public key $\mathit{pk}_P$. -/
  | pk (p : Party) : KeyExchangeAtom
  /-- Timestamp $T_P$. -/
  | timestamp (p : Party) : KeyExchangeAtom
  /-- Pre-shared symmetric key $K$. -/
  | presharedKey : KeyExchangeAtom
  /-- Session key $\mathit{SK}_P$. -/
  | sessionKey (p : Party) : KeyExchangeAtom
  deriving DecidableEq, Repr

/-- Cryptographic operations $\mathbf{FN}$ composing message structures (Table 2,
`main.tex:870-884`). -/
inductive KeyExchangeFunc : Type where
  /-- Symmetric-key encryption $\mathrm{senc}(\vec{m}; K)$. -/
  | senc : KeyExchangeFunc
  /-- Public-key encryption $\mathrm{aenc}(\vec{m}; \mathit{pk})$. -/
  | aenc : KeyExchangeFunc
  /-- Digital signature $\mathrm{sign}(\vec{m}; \mathit{lsk})$. -/
  | sign : KeyExchangeFunc
  /-- Cryptographic hash $\mathrm{hash}(\vec{m})$. -/
  | hash : KeyExchangeFunc
  /-- Exponentiation $\mathrm{exp}(m_0; m_1)$. -/
  | exp : KeyExchangeFunc
  deriving DecidableEq, Repr

instance instFintypeKeyExchangeFunc : Fintype KeyExchangeFunc where
  elems := {.senc, .aenc, .sign, .hash, .exp}
  complete := fun f ↦ by cases f <;> simp

/-- Cardinality of the function node set $\mathbf{FN}$ from Table 2 is 5. -/
theorem card_keyExchangeFunc : Fintype.card KeyExchangeFunc = 5 := by
  decide

/-- Party behaviors $\mathbf{BN}$ at the root of each protocol syntax tree (Table 3,
`main.tex:895-908`). -/
inductive KeyExchangeBehavior : Type where
  /-- Send message from $I$ to $R$ ($\mathrm{sendIR}$). -/
  | sendIR : KeyExchangeBehavior
  /-- Send message from $R$ to $I$ ($\mathrm{sendRI}$). -/
  | sendRI : KeyExchangeBehavior
  /-- Initiator accepts a session key ($\mathrm{acceptI}$). -/
  | acceptI : KeyExchangeBehavior
  /-- Responder accepts a session key ($\mathrm{acceptR}$). -/
  | acceptR : KeyExchangeBehavior
  deriving DecidableEq, Repr

instance instFintypeKeyExchangeBehavior : Fintype KeyExchangeBehavior where
  elems := {.sendIR, .sendRI, .acceptI, .acceptR}
  complete := fun b ↦ by cases b <;> simp

/-- Abbreviations for key-exchange message terms, steps, and protocols. -/
abbrev KeyExchangeTerm := MessageTerm KeyExchangeAtom KeyExchangeFunc

/-- A single step of a two-party key exchange protocol. -/
abbrev KeyExchangeStep :=
  ProtocolStep KeyExchangeBehavior KeyExchangeAtom KeyExchangeFunc

/-- A two-party key exchange protocol. -/
abbrev KeyExchangeProtocol :=
  Protocol KeyExchangeBehavior KeyExchangeAtom KeyExchangeFunc

/-- Public atomic nodes $\mathbf{AN}_{\mathbf{Pub}}$ known to both parties and the adversary
(`main.tex:592, 840`): party IDs, public keys, and timestamps. -/
@[expose] def publicAtoms : Finset KeyExchangeAtom :=
  {.id .initiator, .id .responder, .pk .initiator, .pk .responder,
   .timestamp .initiator, .timestamp .responder}

/-- Initial knowledge set $\mathbf{AN}_P = \mathbf{AN}_{\mathbf{Pub}} \cup
\{\mathit{esk}_P, \mathit{lsk}_P, K\}$ of party $P$ (Algorithm 1 lines 1–2, `main.tex:524-525`). -/
@[expose] def initialPartyKnowledge (p : Party) : Finset KeyExchangeAtom :=
  publicAtoms ∪ {.esk p, .lsk p, .presharedKey}

/-- `publicAtoms` has cardinality 6. -/
theorem card_publicAtoms : publicAtoms.card = 6 := by
  decide

/-- Party identifiers belong to `publicAtoms`. -/
theorem id_mem_publicAtoms (p : Party) : KeyExchangeAtom.id p ∈ publicAtoms := by
  cases p <;> simp [publicAtoms]

/-- Public keys belong to `publicAtoms`. -/
theorem pk_mem_publicAtoms (p : Party) : KeyExchangeAtom.pk p ∈ publicAtoms := by
  cases p <;> simp [publicAtoms]

/-- Timestamps belong to `publicAtoms`. -/
theorem timestamp_mem_publicAtoms (p : Party) : KeyExchangeAtom.timestamp p ∈ publicAtoms := by
  cases p <;> simp [publicAtoms]

/-- Session keys do not belong to `publicAtoms`. -/
theorem sessionKey_not_mem_publicAtoms (p : Party) :
    KeyExchangeAtom.sessionKey p ∉ publicAtoms := by
  cases p <;> simp [publicAtoms]

/-- Static secret keys do not belong to `publicAtoms`. -/
theorem lsk_not_mem_publicAtoms (p : Party) : KeyExchangeAtom.lsk p ∉ publicAtoms := by
  cases p <;> simp [publicAtoms]

/-- Each party's initial knowledge set $\mathbf{AN}_P$ has cardinality 9. -/
theorem card_initialPartyKnowledge (p : Party) : (initialPartyKnowledge p).card = 9 := by
  cases p <;> decide

/-- `publicAtoms` is contained in each party's initial knowledge set. -/
theorem publicAtoms_subset_initialPartyKnowledge (p : Party) :
    publicAtoms ⊆ initialPartyKnowledge p :=
  Finset.subset_union_left

/-- A party's own ephemeral secret key is in its initial knowledge set. -/
theorem esk_mem_initialPartyKnowledge (p : Party) :
    KeyExchangeAtom.esk p ∈ initialPartyKnowledge p := by
  simp [initialPartyKnowledge]

/-- A party's own static secret key is in its initial knowledge set. -/
theorem lsk_mem_initialPartyKnowledge (p : Party) :
    KeyExchangeAtom.lsk p ∈ initialPartyKnowledge p := by
  simp [initialPartyKnowledge]

/-- The pre-shared key $K$ is in each party's initial knowledge set. -/
theorem presharedKey_mem_initialPartyKnowledge (p : Party) :
    KeyExchangeAtom.presharedKey ∈ initialPartyKnowledge p := by
  simp [initialPartyKnowledge]

/-- All 5 function nodes from Table 2 as a `Finset`. -/
@[expose] def allKeyExchangeFuncs : Finset KeyExchangeFunc := Finset.univ

/-- `allKeyExchangeFuncs` has cardinality 5. -/
theorem card_allKeyExchangeFuncs : allKeyExchangeFuncs.card = 5 := by
  decide

/-! ### Convenience Term Constructors & Paper Benchmark Protocols -/

/-- Symmetric encryption $\mathrm{senc}(\vec{m}; k)$ with explicit key term appended as final child
(Table 2, `main.tex:875`). -/
@[expose] def mkSenc (ms : List KeyExchangeTerm) (k : KeyExchangeTerm) : KeyExchangeTerm :=
  .app .senc (ms ++ [k])

/-- Constructor equation for `mkSenc`. -/
theorem mkSenc_eq_app (ms : List KeyExchangeTerm) (k : KeyExchangeTerm) :
    mkSenc ms k = .app .senc (ms ++ [k]) := by rfl

/-- Public-key encryption $\mathrm{aenc}(\vec{m}; \mathit{pk})$ with explicit key term appended
(Table 2, `main.tex:876`). -/
@[expose] def mkAenc (ms : List KeyExchangeTerm) (k : KeyExchangeTerm) : KeyExchangeTerm :=
  .app .aenc (ms ++ [k])

/-- Constructor equation for `mkAenc`. -/
theorem mkAenc_eq_app (ms : List KeyExchangeTerm) (k : KeyExchangeTerm) :
    mkAenc ms k = .app .aenc (ms ++ [k]) := by rfl

/-- Digital signature $\mathrm{sign}(\vec{m}; \mathit{lsk})$ with explicit signing key appended
(Table 2, `main.tex:877`). -/
@[expose] def mkSign (ms : List KeyExchangeTerm) (k : KeyExchangeTerm) : KeyExchangeTerm :=
  .app .sign (ms ++ [k])

/-- Constructor equation for `mkSign`. -/
theorem mkSign_eq_app (ms : List KeyExchangeTerm) (k : KeyExchangeTerm) :
    mkSign ms k = .app .sign (ms ++ [k]) := by rfl

/-- Public-key encryption $\mathrm{aenc}_P(\vec{m})$ using party $P$'s public key $\mathit{pk}_P$
(`main.tex:493`). -/
@[expose] def mkAencParty (p : Party) (ms : List KeyExchangeTerm) : KeyExchangeTerm :=
  mkAenc ms (.atom (.pk p))

/-- Constructor equation for `mkAencParty`. -/
theorem mkAencParty_eq_app (p : Party) (ms : List KeyExchangeTerm) :
    mkAencParty p ms = .app .aenc (ms ++ [.atom (.pk p)]) := by rfl

/-- Digital signature $\mathrm{sign}_P(\vec{m})$ using party $P$'s static secret key
$\mathit{lsk}_P$ (`main.tex:493`). -/
@[expose] def mkSignParty (p : Party) (ms : List KeyExchangeTerm) : KeyExchangeTerm :=
  mkSign ms (.atom (.lsk p))

/-- Constructor equation for `mkSignParty`. -/
theorem mkSignParty_eq_app (p : Party) (ms : List KeyExchangeTerm) :
    mkSignParty p ms = .app .sign (ms ++ [.atom (.lsk p)]) := by rfl

/-- ISO/IEC 11770-3 Key Transport Mechanism 4 (Eq. (10), `main.tex:476-482`):
1. $I \to R : \mathit{esk}_I$
2. $R \to I : \mathit{ID}_I, \mathit{esk}_I, \mathit{esk}_R,
   \mathrm{aenc}_I(\mathit{ID}_R, \mathit{SK}),
   \mathrm{sign}_R(\mathit{ID}_I, \mathit{esk}_I, \mathit{esk}_R,
   \mathrm{aenc}_I(\mathit{ID}_R, \mathit{SK}))$. -/
@[expose] def iso11770Protocol : KeyExchangeProtocol :=
  let aencTerm : KeyExchangeTerm :=
    mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]
  let signTerm : KeyExchangeTerm :=
    mkSignParty .responder
      [.atom (.id .initiator), .atom (.esk .initiator), .atom (.esk .responder), aencTerm]
  [ ⟨.sendIR, [.atom (.esk .initiator)]⟩,
    ⟨.sendRI, [.atom (.id .initiator), .atom (.esk .initiator),
      .atom (.esk .responder), aencTerm, signTerm]⟩ ]

/-- Explicit step list of `iso11770Protocol`. -/
theorem iso11770Protocol_eq :
    iso11770Protocol =
      [ ⟨.sendIR, [.atom (.esk .initiator)]⟩,
        ⟨.sendRI, [.atom (.id .initiator), .atom (.esk .initiator),
          .atom (.esk .responder),
          mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)],
          mkSignParty .responder [.atom (.id .initiator), .atom (.esk .initiator),
            .atom (.esk .responder),
            mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]]]⟩ ] :=
  by rfl

/-- `iso11770Protocol` is nonempty. -/
theorem iso11770Protocol_ne_nil : iso11770Protocol ≠ [] := by
  simp [iso11770Protocol]

/-- `iso11770Protocol` has exact protocol size 19 nodes across 2 steps. -/
theorem protocolSize_iso11770Protocol : protocolSize iso11770Protocol = 19 := by
  simp [iso11770Protocol, mkSignParty, mkAencParty, mkSign, mkAenc, ProtocolStep.nodeCount]

/-- Rule-1 insecure augmented modification of ISO/IEC 11770-3 (`main.tex:758-762`), appending the
session key $\mathit{SK}$ in plaintext to message 2. -/
@[expose] def iso11770AugmentedProtocol : KeyExchangeProtocol :=
  let aencTerm : KeyExchangeTerm :=
    mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]
  let signTerm : KeyExchangeTerm :=
    mkSignParty .responder
      [.atom (.id .initiator), .atom (.esk .initiator), .atom (.esk .responder), aencTerm]
  [ ⟨.sendIR, [.atom (.esk .initiator)]⟩,
    ⟨.sendRI, [.atom (.id .initiator), .atom (.esk .initiator),
      .atom (.esk .responder), aencTerm, signTerm, .atom (.sessionKey .responder)]⟩ ]

/-- Explicit step list of `iso11770AugmentedProtocol`. -/
theorem iso11770AugmentedProtocol_eq :
    iso11770AugmentedProtocol =
      [ ⟨.sendIR, [.atom (.esk .initiator)]⟩,
        ⟨.sendRI, [.atom (.id .initiator), .atom (.esk .initiator),
          .atom (.esk .responder),
          mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)],
          mkSignParty .responder [.atom (.id .initiator), .atom (.esk .initiator),
            .atom (.esk .responder),
            mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]],
          .atom (.sessionKey .responder)]⟩ ] := by rfl

/-- The 2-round automatically generated protocol in the worked Example (`main.tex:670-673`):
1. $I \to R : \mathrm{aenc}(\mathit{ID}_R, \mathit{pk}_R),
   \mathrm{hash}(\mathrm{senc}(\mathit{esk}_I, K)), \mathit{esk}_I$
2. $R \to I : \mathrm{hash}(\mathit{esk}_I), \mathit{ID}_I$. -/
@[expose] def exampleGeneratedProtocol : KeyExchangeProtocol :=
  [ ⟨.sendIR, [
      mkAenc [.atom (.id .responder)] (.atom (.pk .responder)),
      .app .hash [mkSenc [.atom (.esk .initiator)] (.atom .presharedKey)],
      .atom (.esk .initiator)
    ]⟩,
    ⟨.sendRI, [
      .app .hash [.atom (.esk .initiator)],
      .atom (.id .initiator)
    ]⟩ ]

/-- Explicit step list of `exampleGeneratedProtocol`. -/
theorem exampleGeneratedProtocol_eq :
    exampleGeneratedProtocol =
      [ ⟨.sendIR, [
          mkAenc [.atom (.id .responder)] (.atom (.pk .responder)),
          .app .hash [mkSenc [.atom (.esk .initiator)] (.atom .presharedKey)],
          .atom (.esk .initiator)
        ]⟩,
        ⟨.sendRI, [
          .app .hash [.atom (.esk .initiator)],
          .atom (.id .initiator)
        ]⟩ ] := by rfl

/-- The establishment-type extension of the worked Example (`main.tex:680-685`), appending
$\mathrm{acceptI}(\mathrm{hash}(\mathit{esk}_I, \mathit{pk}_R))$ and
$\mathrm{acceptR}(\mathrm{hash}(\mathit{esk}_I, \mathit{pk}_R))$. -/
@[expose] def exampleKeyEstProtocol : KeyExchangeProtocol :=
  let sk : KeyExchangeTerm :=
    .app .hash [.atom (.esk .initiator), .atom (.pk .responder)]
  exampleGeneratedProtocol ++ [⟨.acceptI, [sk]⟩, ⟨.acceptR, [sk]⟩]

/-- Explicit decomposition of `exampleKeyEstProtocol`. -/
theorem exampleKeyEstProtocol_eq :
    exampleKeyEstProtocol =
      exampleGeneratedProtocol ++
        [⟨.acceptI, [.app .hash [.atom (.esk .initiator), .atom (.pk .responder)]]⟩,
         ⟨.acceptR, [.app .hash [.atom (.esk .initiator), .atom (.pk .responder)]]⟩] := by rfl

/-- First protocol of the Section 4.3 order-sensitivity example (`main.tex:775`):
$I \to R : \mathrm{sign}_I(\mathrm{aenc}_R(\mathit{ID}_I, \mathit{SK}))$. -/
@[expose] def signThenEncryptProtocol : KeyExchangeProtocol :=
  [⟨.sendIR, [mkSignParty .initiator
      [mkAencParty .responder [.atom (.id .initiator), .atom (.sessionKey .initiator)]]]⟩]

/-- Explicit step list of `signThenEncryptProtocol`. -/
theorem signThenEncryptProtocol_eq :
    signThenEncryptProtocol =
      [⟨.sendIR, [mkSignParty .initiator
        [mkAencParty .responder [.atom (.id .initiator), .atom (.sessionKey .initiator)]]]⟩] := by
  rfl

/-- Second protocol of the Section 4.3 order-sensitivity example (`main.tex:779`):
$I \to R : \mathrm{aenc}_R(\mathrm{sign}_I(\mathit{ID}_I, \mathit{SK}))$. -/
@[expose] def encryptThenSignProtocol : KeyExchangeProtocol :=
  [⟨.sendIR, [mkAencParty .responder
      [mkSignParty .initiator [.atom (.id .initiator), .atom (.sessionKey .initiator)]]]⟩]

/-- Explicit step list of `encryptThenSignProtocol`. -/
theorem encryptThenSignProtocol_eq :
    encryptThenSignProtocol =
      [⟨.sendIR, [mkAencParty .responder
        [mkSignParty .initiator [.atom (.id .initiator), .atom (.sessionKey .initiator)]]]⟩] := by
  rfl

end

end Papers.arxiv_2304_13249
