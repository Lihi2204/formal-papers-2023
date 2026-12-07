module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

/-!
# Propositional Logics, Frame Semantics, and Algebraic Constraint Calculi

Formalization of propositional alphabets, general sequent calculi, frame semantics, running
modal logic $K$ examples, and algebraic constraint calculi from Gheorghiu and Pym,
*Defining Logical Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v3`).

## Main declarations

- Propositional syntax and logics: `PropAlphabet`, `PropAlphabet.IsStandard`, `PropExpr`,
  `PropContext`, `PropSequent`, `PropLogic`.
- General sequent calculi: `SeqRule`, `SeqRule.IsAxiom`, `SeqCalculus`, `SeqTree`,
  `IsSeqDerivation`, `IsSeqProof`, `isSeqProof_iff_isSeqDerivation_and_leaves_axiom`,
  `SeqProves`, `SeqCalculus.IsSoundFor`, `SeqCalculus.IsCompleteFor`, `SeqCalculus.Characterizes`.
- Frame semantics: `FrameType`, `TypeFrame`, `PreModel`, `SatisfactionRel`, `FrameSemantics`,
  `FrameSemantics.Valid`, `SeqCalculus.IsSoundForSemantics`, `SeqCalculus.IsCompleteForSemantics`.
- Running modal logic $K$: `BasicModalOp`, `BasicModalCtor`, `basicModalAlphabet`,
  `ModalAndRightRule`, `modalKSatRel`, `modalKSemantics`, `modalAndRightRule_admissible`,
  `twoWorldModel`.
- Constraint calculi: `IsCoherentInterpretations`, `LabelledContext`, `EnrichedSequent`,
  `ConstraintRule`, `ConstraintCalculus`, `ReductionTree`, `IsConstraintReduction`,
  `ReductionTree.IsCoherent`, `Ergo`, `ConstraintProves`, `ConstraintCalculus.IsSoundFor`,
  `ConstraintCalculus.IsCompleteFor`, `ConstraintCalculus.IsFaithfulTo`,
  `ConstraintCalculus.IsAdequateFor`, `ConstraintCalculus.IsFaithfulTo.isSoundFor`,
  `ConstraintCalculus.IsAdequateFor.isCompleteFor`, and rule-wise criteria.

## Source correspondence

- `main.tex`: `PropAlphabet`, `PropAlphabet.IsStandard`, `PropExpr`,
  `PropContext`, `PropSequent`, `PropLogic`.
- `main.tex`: `BasicModalOp`,
  `BasicModalCtor`, `basicModalAlphabet`, `modalAnd`, `modalOr`, `modalNeg`, `modalBox`,
  `modalImp`, `modalEmpty`, `modalComma`, `modalSemi`, `ModalAndRightRule`,
  `modalAndRightRule_admissible`, `basicModalToyCalculus`.
- `main.tex`: `FrameType`, `TypeFrame`, `PreModel`, `SatisfactionRel`,
  `FrameSemantics`, `FrameSemantics.Valid`, `SeqCalculus.IsSoundForSemantics`,
  `SeqCalculus.IsCompleteForSemantics`, `modalKSatRel`, `modalKSemantics`, `twoWorldModel`.
- `main.tex`: `IsCoherentInterpretations`, `LabelledContext`, `EnrichedSequent`,
  `ConstraintRule`, `ConstraintCalculus`, `ReductionTree`, `IsConstraintReduction`,
  `ReductionTree.sideConditions`, `ReductionTree.IsCoherent`, `Ergo`, `ConstraintProves`,
  `ConstraintCalculus.IsSoundFor`, `ConstraintCalculus.IsCompleteFor`,
  `ConstraintCalculus.IsFaithfulTo`, `ConstraintCalculus.IsAdequateFor`,
  `ConstraintCalculus.IsFaithfulTo.isSoundFor`, `ConstraintCalculus.IsAdequateFor.isCompleteFor`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'

/-! ### Propositional Alphabets, Expressions, Contexts, Sequents, and Logics -/

/-- A propositional alphabet specifying atomic propositions, operators with fixed arities, and
data constructors with fixed arities. -/
structure PropAlphabet : Type (max u v w + 1) where
  /-- Type of atomic propositions. -/
  Atoms : Type u
  /-- Type of logical operators (connectives and modalities). -/
  Ops : Type v
  /-- Arity assignment for operators. -/
  opArity : Ops → ℕ
  /-- Type of context/data constructors. -/
  Ctors : Type w
  /-- Arity assignment for data constructors. -/
  ctorArity : Ctors → ℕ

/-- Standard countability/finiteness conditions on a propositional alphabet: countable atoms and
finitely many operators and data constructors. -/
class PropAlphabet.IsStandard (P : PropAlphabet.{u, v, w}) : Prop where
  /-- The atomic propositions are countable. -/
  countable_atoms : Countable P.Atoms
  /-- There are finitely many operators. -/
  finite_ops : Finite P.Ops
  /-- There are finitely many data constructors. -/
  finite_ctors : Finite P.Ctors

/-- Countable atoms extracted from `PropAlphabet.IsStandard`. -/
instance {P : PropAlphabet.{u, v, w}} [h : P.IsStandard] : Countable P.Atoms := h.countable_atoms

/-- Finite operators extracted from `PropAlphabet.IsStandard`. -/
instance {P : PropAlphabet.{u, v, w}} [h : P.IsStandard] : Finite P.Ops := h.finite_ops

/-- Finite data constructors extracted from `PropAlphabet.IsStandard`. -/
instance {P : PropAlphabet.{u, v, w}} [h : P.IsStandard] : Finite P.Ctors := h.finite_ctors

/-- Propositional formulae generated over a propositional alphabet `P`. -/
inductive PropExpr (P : PropAlphabet.{u, v, w}) : Type (max u v) where
  /-- An atomic proposition. -/
  | atom (p : P.Atoms) : PropExpr P
  /-- An operator applied to an arity-indexed tuple of subformulae. -/
  | op (o : P.Ops) (args : Fin (P.opArity o) → PropExpr P) : PropExpr P

/-- Contexts (propositional data) generated over `P` by closing formulae under data
constructors. -/
inductive PropContext (P : PropAlphabet.{u, v, w}) : Type (max u v w) where
  /-- Inclusion of a propositional formula as atomic context data. -/
  | form (φ : PropExpr P) : PropContext P
  /-- A data constructor applied to an arity-indexed tuple of subcontexts. -/
  | ctor (c : P.Ctors) (args : Fin (P.ctorArity c) → PropContext P) : PropContext P

/-- A propositional sequent over `P` is a pair `(Γ, Δ)` of contexts. -/
abbrev PropSequent (P : PropAlphabet.{u, v, w}) : Type (max u v w) := PropContext P × PropContext P

/-- A propositional logic over `P` is a consequence predicate on `P`-sequents. -/
abbrev PropLogic (P : PropAlphabet.{u, v, w}) : Type (max u v w) := PropSequent P → Prop

/-! ### General Sequent Calculi, Trees, Derivations, and Proofs -/

/-- A sequent rule over `S` relates a conclusion sequent to a list of premise sequents. -/
abbrev SeqRule (S : Type u) : Type u := S → List S → Prop

/-- A sequent rule is an axiom when it admits at least one nullary instance (zero premises). -/
def SeqRule.IsAxiom {S : Type u} (r : SeqRule S) : Prop := ∃ s, r s []

/-- A general sequent calculus over `S` consists of a set of rules containing at least one axiom. -/
@[ext]
structure SeqCalculus (S : Type u) : Type u where
  /-- The set of inference rules of the calculus. -/
  rules : Set (SeqRule S)
  /-- Every sequent calculus contains at least one axiom rule. -/
  hasAxiom : ∃ r ∈ rules, r.IsAxiom

/-- Finite rose trees of nodes labeled by `S`, representing derivations and proofs. -/
inductive SeqTree (S : Type u) : Type u where
  /-- A node labeled by `root` with ordered immediate subtrees `children`. -/
  | node (root : S) (children : List (SeqTree S)) : SeqTree S

namespace SeqTree

/-- The root label of a `SeqTree`. -/
def root {S : Type u} : SeqTree S → S | .node r _ => r

/-- The immediate child subtrees of a `SeqTree`. -/
def children {S : Type u} : SeqTree S → List (SeqTree S) | .node _ cs => cs

@[simp] theorem root_node {S : Type u} (r : S) (cs : List (SeqTree S)) :
    (SeqTree.node r cs).root = r := rfl

@[simp] theorem children_node {S : Type u} (r : S) (cs : List (SeqTree S)) :
    (SeqTree.node r cs).children = cs := rfl

/-- Custom induction principle on `SeqTree S` giving the hypothesis for every immediate child. -/
theorem induction {S : Type u} {P : SeqTree S → Prop}
    (hnode : ∀ r cs, (∀ c ∈ cs, P c) → P (.node r cs)) : ∀ t, P t :=
  SeqTree.rec (motive_2 := fun cs => ∀ c ∈ cs, P c) (fun r cs ih => hnode r cs ih)
    (fun _ hc => absurd hc List.not_mem_nil)
    (fun _ _ ihc ihcs c hc => (List.mem_cons.mp hc).elim (· ▸ ihc) (ihcs c))

mutual
  /-- Pointwise relabeling of every node in a `SeqTree`. -/
  def map {S : Type u} {S' : Type v} (f : S → S') : SeqTree S → SeqTree S'
    | .node r cs => .node (f r) (mapAux f cs)

  /-- Auxiliary list-traversal helper for `SeqTree.map`. -/
  def mapAux {S : Type u} {S' : Type v} (f : S → S') : List (SeqTree S) → List (SeqTree S')
    | [] => []
    | c :: cs => c.map f :: mapAux f cs
end

private theorem mapAux_eq {S : Type u} {S' : Type v} (f : S → S') (cs : List (SeqTree S)) :
    mapAux f cs = cs.map (SeqTree.map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => change c.map f :: mapAux f cs = _; rw [ih]; rfl

@[simp] theorem map_node {S : Type u} {S' : Type v} (f : S → S') (r : S) (cs : List (SeqTree S)) :
    (SeqTree.node r cs).map f = .node (f r) (cs.map (SeqTree.map f)) := by
  change SeqTree.node (f r) (mapAux f cs) = _; rw [mapAux_eq]

@[simp] theorem root_map {S : Type u} {S' : Type v} (f : S → S') (t : SeqTree S) :
    (t.map f).root = f t.root := by cases t; rfl

@[simp] theorem map_id {S : Type u} (t : SeqTree S) : t.map id = t := by
  induction t using SeqTree.induction with
  | hnode r cs ih =>
      simp only [map_node, id_eq, SeqTree.node.injEq, true_and]
      exact (List.map_congr_left fun c hc => ih c hc).trans (List.map_id cs)

/-- Functoriality of `SeqTree.map` with respect to function composition. -/
theorem map_comp {S : Type u} {S' : Type v} {S'' : Type w}
    (f : S → S') (g : S' → S'') (t : SeqTree S) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t using SeqTree.induction with
  | hnode r cs ih =>
      simp only [map_node, Function.comp_apply, SeqTree.node.injEq, true_and, List.map_map]
      exact List.map_congr_left fun c hc => ih c hc

mutual
  /-- The list of leaf labels of a `SeqTree`. -/
  def leaves {S : Type u} : SeqTree S → List S
    | .node r [] => [r]
    | .node _ (c :: cs) => leavesAux (c :: cs)

  /-- Auxiliary list-traversal helper for `SeqTree.leaves`. -/
  def leavesAux {S : Type u} : List (SeqTree S) → List S
    | [] => []
    | c :: cs => c.leaves ++ leavesAux cs
end

private theorem leavesAux_eq {S : Type u} (cs : List (SeqTree S)) :
    leavesAux cs = cs.flatMap SeqTree.leaves := by
  induction cs with
  | nil => rfl
  | cons c cs ih => change c.leaves ++ leavesAux cs = _; rw [ih]; rfl

@[simp] theorem leaves_node_nil {S : Type u} (r : S) : (SeqTree.node r []).leaves = [r] := rfl

@[simp] theorem leaves_node_cons {S : Type u} (r : S) (c : SeqTree S) (cs : List (SeqTree S)) :
    (SeqTree.node r (c :: cs)).leaves = (c :: cs).flatMap SeqTree.leaves := leavesAux_eq (c :: cs)

end SeqTree

/-- Inductive predicate characterizing `L`-derivations: single-node trees or rule applications
extending sub-derivations. -/
inductive IsSeqDerivation {S : Type u} (L : SeqCalculus S) : SeqTree S → Prop where
  /-- Any single node `s` forms a base derivation. -/
  | leaf (s : S) : IsSeqDerivation L (.node s [])
  /-- Applying a rule `r ∈ L.rules` to conclusions of sub-derivations yields a derivation. -/
  | step {s : S} {ts : List (SeqTree S)} (r : SeqRule S) (hr : r ∈ L.rules)
      (happ : r s (ts.map SeqTree.root)) (hsub : ∀ t ∈ ts, IsSeqDerivation L t) :
      IsSeqDerivation L (.node s ts)

/-- Inductive predicate characterizing `L`-proofs: every node (including leaves, where `ts = []`)
is justified by a rule of `L`. -/
inductive IsSeqProof {S : Type u} (L : SeqCalculus S) : SeqTree S → Prop where
  /-- Every node `s` with children `ts` is justified by a rule `r ∈ L.rules` whose premise list
  matches the roots of `ts`, and all children are proofs. -/
  | step {s : S} {ts : List (SeqTree S)} (r : SeqRule S) (hr : r ∈ L.rules)
      (happ : r s (ts.map SeqTree.root)) (hsub : ∀ t ∈ ts, IsSeqProof L t) :
      IsSeqProof L (.node s ts)

/-- Every `L`-proof is in particular an `L`-derivation. -/
theorem IsSeqProof.isSeqDerivation {S : Type u} {L : SeqCalculus S} {t : SeqTree S}
    (hp : IsSeqProof L t) : IsSeqDerivation L t := by
  induction hp with
  | step r hr happ _ ih => exact .step r hr happ ih

/-- An `L`-tree is a proof if and only if it is an `L`-derivation whose leaves are instances of
axioms of `L`. -/
theorem isSeqProof_iff_isSeqDerivation_and_leaves_axiom {S : Type u}
    (L : SeqCalculus S) (t : SeqTree S) :
    IsSeqProof L t ↔ IsSeqDerivation L t ∧ ∀ s ∈ t.leaves, ∃ r ∈ L.rules, r s [] := by
  constructor
  · intro hp
    refine ⟨hp.isSeqDerivation, ?_⟩
    induction hp with
    | @step s ts r hr happ _ ih =>
        cases ts with
        | nil =>
            intro s' hs'
            simp only [SeqTree.leaves_node_nil, List.mem_singleton] at hs'
            exact hs' ▸ ⟨r, hr, happ⟩
        | cons c cs =>
            intro s' hs'
            simp only [SeqTree.leaves_node_cons, List.mem_flatMap] at hs'
            rcases hs' with ⟨t', ht', hs'⟩
            exact ih t' ht' s' hs'
  · rintro ⟨hd, hl⟩
    induction hd with
    | leaf s =>
        rcases hl s (by simp) with ⟨r, hr, hax⟩
        exact .step r hr hax (fun _ hc => absurd hc List.not_mem_nil)
    | @step s ts r hr happ _ ih =>
        cases ts with
        | nil => exact .step r hr happ (fun _ hc => absurd hc List.not_mem_nil)
        | cons c cs =>
            refine .step r hr happ fun t' ht' => ih t' ht' fun s' hs' =>
              hl s' (by
                simp only [SeqTree.leaves_node_cons, List.mem_flatMap]
                exact ⟨t', ht', hs'⟩)

/-- A sequent `s` is provable in `L` when there exists an `L`-proof with root `s`. -/
def SeqProves {S : Type u} (L : SeqCalculus S) (s : S) : Prop :=
  ∃ t : SeqTree S, t.root = s ∧ IsSeqProof L t

/-- `L` is sound for `logic` when every `L`-provable sequent belongs to `logic`. -/
def SeqCalculus.IsSoundFor {S : Type u} (L : SeqCalculus S) (logic : S → Prop) : Prop :=
  ∀ s, SeqProves L s → logic s

/-- `L` is complete for `logic` when every consequence of `logic` is `L`-provable. -/
def SeqCalculus.IsCompleteFor {S : Type u} (L : SeqCalculus S) (logic : S → Prop) : Prop :=
  ∀ s, logic s → SeqProves L s

/-- `L` characterizes `logic` when it is both sound and complete for `logic`. -/
def SeqCalculus.Characterizes {S : Type u} (L : SeqCalculus S) (logic : S → Prop) : Prop :=
  L.IsSoundFor logic ∧ L.IsCompleteFor logic

theorem SeqCalculus.characterizes_iff {S : Type u} (L : SeqCalculus S) (logic : S → Prop) :
    L.Characterizes logic ↔ ∀ s, SeqProves L s ↔ logic s :=
  ⟨fun ⟨hs, hc⟩ s => ⟨hs s, hc s⟩, fun h => ⟨fun s hs => (h s).mp hs, fun s hs => (h s).mpr hs⟩⟩

/-! ### Model-Theoretic Frame Semantics -/

/-- A frame type is a list of relation arities. -/
abbrev FrameType : Type := List ℕ

/-- A `τ`-frame consists of a type of possible worlds together with relations of arities `τ[i]`. -/
structure TypeFrame (τ : FrameType) : Type (u + 1) where
  /-- The underlying set (type) of possible worlds. -/
  World : Type u
  /-- The interpretation of each relation symbol of arity `τ[i]`. -/
  rel (i : Fin τ.length) : Set (Fin τ[i] → World)

/-- A `τ`-pre-model over `P` pairs a `τ`-frame with an assignment mapping atoms to world sets. -/
structure PreModel (τ : FrameType) (P : PropAlphabet.{u, v, w}) : Type (max u' u + 1) where
  /-- The underlying `τ`-frame. -/
  frame : TypeFrame.{u'} τ
  /-- Valuation of atomic propositions as sets of worlds. -/
  assign : P.Atoms → Set frame.World

/-- A `τ`-satisfaction relation for `P` assigns to each pre-model `M` and context `Γ` a set of
satisfying worlds `sat M Γ` agreeing with `M.assign` on atoms. -/
structure SatisfactionRel (τ : FrameType) (P : PropAlphabet.{u, v, w}) :
    Type (max u' u v w + 1) where
  /-- The truth set `{w | M, w ⊩ Γ}` of contexts in a pre-model `M`. -/
  sat (M : PreModel.{u, v, w, u'} τ P) : PropContext P → Set M.frame.World
  /-- Atomic satisfaction agrees with the model's assignment. -/
  sat_atom (M : PreModel.{u, v, w, u'} τ P) (w : M.frame.World) (p : P.Atoms) :
    w ∈ sat M (.form (.atom p)) ↔ w ∈ M.assign p

/-- A model-theoretic frame semantics pairs a class of `τ`-pre-models with a satisfaction
relation. -/
structure FrameSemantics (τ : FrameType) (P : PropAlphabet.{u, v, w}) :
    Type (max u' u v w + 1) where
  /-- The class of intended models. -/
  models : Set (PreModel.{u, v, w, u'} τ P)
  /-- The satisfaction relation used to interpret contexts. -/
  satRel : SatisfactionRel.{u, v, w, u'} τ P

/-- Validity of a sequent `Γ ▷ Δ` in a frame semantics `S`. -/
def FrameSemantics.Valid {τ : FrameType} {P : PropAlphabet.{u, v, w}}
    (S : FrameSemantics.{u, v, w, u'} τ P) (Γ Δ : PropContext P) : Prop :=
  ∀ M ∈ S.models, ∀ w : M.frame.World, w ∈ S.satRel.sat M Γ → w ∈ S.satRel.sat M Δ

/-- The propositional logic determined by validity in `S`. -/
def FrameSemantics.logic {τ : FrameType} {P : PropAlphabet.{u, v, w}}
    (S : FrameSemantics.{u, v, w, u'} τ P) : PropLogic P :=
  fun s => S.Valid s.1 s.2

/-- Soundness of a sequent calculus `L` with respect to a frame semantics `S`. -/
def SeqCalculus.IsSoundForSemantics {τ : FrameType} {P : PropAlphabet.{u, v, w}}
    (L : SeqCalculus (PropSequent P)) (S : FrameSemantics.{u, v, w, u'} τ P) : Prop :=
  ∀ Γ Δ, SeqProves L (Γ, Δ) → S.Valid Γ Δ

/-- Completeness of a sequent calculus `L` with respect to a frame semantics `S`. -/
def SeqCalculus.IsCompleteForSemantics {τ : FrameType} {P : PropAlphabet.{u, v, w}}
    (L : SeqCalculus (PropSequent P)) (S : FrameSemantics.{u, v, w, u'} τ P) : Prop :=
  ∀ Γ Δ, S.Valid Γ Δ → SeqProves L (Γ, Δ)

theorem SeqCalculus.isSoundForSemantics_iff_isSoundFor {τ : FrameType}
    {P : PropAlphabet.{u, v, w}} (L : SeqCalculus (PropSequent P))
    (S : FrameSemantics.{u, v, w, u'} τ P) :
    L.IsSoundForSemantics S ↔ L.IsSoundFor S.logic :=
  ⟨fun hs ⟨Γ, Δ⟩ hp => hs Γ Δ hp, fun hs Γ Δ hp => hs (Γ, Δ) hp⟩

theorem SeqCalculus.isCompleteForSemantics_iff_isCompleteFor {τ : FrameType}
    {P : PropAlphabet.{u, v, w}} (L : SeqCalculus (PropSequent P))
    (S : FrameSemantics.{u, v, w, u'} τ P) :
    L.IsCompleteForSemantics S ↔ L.IsCompleteFor S.logic :=
  ⟨fun hc ⟨Γ, Δ⟩ hv => hc Γ Δ hv, fun hc Γ Δ hv => hc (Γ, Δ) hv⟩

/-! ### Running Example: Basic Modal Logic `K` -/

/-- The logical operators `{∧, ∨, ¬, □}` of the basic modal alphabet. -/
inductive BasicModalOp : Type | and | or | neg | box deriving DecidableEq

/-- The data constructors `{∅, ,, ;}` of the basic modal alphabet. -/
inductive BasicModalCtor : Type | empty | comma | semi deriving DecidableEq

/-- Finiteness of `BasicModalOp`. -/
instance : Finite BasicModalOp :=
  Finite.of_equiv (Fin 4)
    { toFun := ![.and, .or, .neg, .box]
      invFun := fun | .and => 0 | .or => 1 | .neg => 2 | .box => 3
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Finiteness of `BasicModalCtor`. -/
instance : Finite BasicModalCtor :=
  Finite.of_equiv (Fin 3)
    { toFun := ![.empty, .comma, .semi]
      invFun := fun | .empty => 0 | .comma => 1 | .semi => 2
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The basic modal propositional alphabet over atom type `A`. -/
def basicModalAlphabet (A : Type u) : PropAlphabet.{u, 0, 0} where
  Atoms := A
  Ops := BasicModalOp
  opArity | .and | .or => 2 | .neg | .box => 1
  Ctors := BasicModalCtor
  ctorArity | .empty => 0 | .comma | .semi => 2

@[simp] theorem basicModalAlphabet_opArity_and (A : Type u) :
    (basicModalAlphabet A).opArity .and = 2 := rfl
@[simp] theorem basicModalAlphabet_opArity_or (A : Type u) :
    (basicModalAlphabet A).opArity .or = 2 := rfl
@[simp] theorem basicModalAlphabet_opArity_neg (A : Type u) :
    (basicModalAlphabet A).opArity .neg = 1 := rfl
@[simp] theorem basicModalAlphabet_opArity_box (A : Type u) :
    (basicModalAlphabet A).opArity .box = 1 := rfl
@[simp] theorem basicModalAlphabet_ctorArity_empty (A : Type u) :
    (basicModalAlphabet A).ctorArity .empty = 0 := rfl
@[simp] theorem basicModalAlphabet_ctorArity_comma (A : Type u) :
    (basicModalAlphabet A).ctorArity .comma = 2 := rfl
@[simp] theorem basicModalAlphabet_ctorArity_semi (A : Type u) :
    (basicModalAlphabet A).ctorArity .semi = 2 := rfl

/-- Standardness of `basicModalAlphabet A` whenever `A` is countable. -/
instance (A : Type u) [Countable A] : (basicModalAlphabet A).IsStandard where
  countable_atoms := ‹Countable A›
  finite_ops := inferInstanceAs (Finite BasicModalOp)
  finite_ctors := inferInstanceAs (Finite BasicModalCtor)

/-- Modal conjunction `φ ∧ ψ`. -/
def modalAnd {A : Type u} (φ ψ : PropExpr (basicModalAlphabet A)) :
    PropExpr (basicModalAlphabet A) := .op .and fun i => if i.val = 0 then φ else ψ

theorem modalAnd_def {A : Type u} (φ ψ : PropExpr (basicModalAlphabet A)) :
    modalAnd φ ψ = .op .and fun i => if i.val = 0 then φ else ψ := rfl

/-- Modal disjunction `φ ∨ ψ`. -/
def modalOr {A : Type u} (φ ψ : PropExpr (basicModalAlphabet A)) :
    PropExpr (basicModalAlphabet A) := .op .or fun i => if i.val = 0 then φ else ψ

/-- Modal negation `¬ φ`. -/
def modalNeg {A : Type u} (φ : PropExpr (basicModalAlphabet A)) :
    PropExpr (basicModalAlphabet A) := .op .neg fun _ => φ

/-- Modal necessity `□ φ`. -/
def modalBox {A : Type u} (φ : PropExpr (basicModalAlphabet A)) :
    PropExpr (basicModalAlphabet A) := .op .box fun _ => φ

/-- Material implication `φ ⊃ ψ`, abbreviating `¬ φ ∨ ψ`. -/
def modalImp {A : Type u} (φ ψ : PropExpr (basicModalAlphabet A)) :
    PropExpr (basicModalAlphabet A) := modalOr (modalNeg φ) ψ

/-- Empty modal context `∅`. -/
def modalEmpty {A : Type u} : PropContext (basicModalAlphabet A) := .ctor .empty Fin.elim0

/-- Conjunctive context pairing `Γ , Δ`. -/
def modalComma {A : Type u} (Γ Δ : PropContext (basicModalAlphabet A)) :
    PropContext (basicModalAlphabet A) := .ctor .comma fun i => if i.val = 0 then Γ else Δ

/-- Disjunctive context pairing `Γ ; Δ`. -/
def modalSemi {A : Type u} (Γ Δ : PropContext (basicModalAlphabet A)) :
    PropContext (basicModalAlphabet A) := .ctor .semi fun i => if i.val = 0 then Γ else Δ

/-- Example modal formula `p₃ ⊃ (p₁ ∧ p₂)` in `basicModalAlphabet A`. -/
def exampleModalImp {A : Type u} (p₁ p₂ p₃ : A) : PropExpr (basicModalAlphabet A) :=
  modalImp (.atom p₃) (modalAnd (.atom p₁) (.atom p₂))

/-- Example modal context `p₃ , (p₃ ⊃ (p₁ ∧ p₂))`. -/
def exampleModalContext {A : Type u} (p₁ p₂ p₃ : A) : PropContext (basicModalAlphabet A) :=
  modalComma (.form (.atom p₃)) (.form (exampleModalImp p₁ p₂ p₃))

/-- Example modal sequent `p₃ , (p₃ ⊃ (p₁ ∧ p₂)) ▷ p₁ ∧ p₂`. -/
def exampleModalSequent {A : Type u} (p₁ p₂ p₃ : A) : PropSequent (basicModalAlphabet A) :=
  (exampleModalContext p₁ p₂ p₃, .form (modalAnd (.atom p₁) (.atom p₂)))

/-- The right-conjunction rule `∧_R` over basic modal sequents:
`Γ ▷ Δ , (φ ∧ ψ)` from `Γ ▷ Δ , φ` and `Γ ▷ Δ , ψ`. -/
inductive ModalAndRightRule {A : Type u} : SeqRule (PropSequent (basicModalAlphabet A)) where
  /-- Application of `∧_R` to conclusion `Γ ▷ Δ , (φ ∧ ψ)`. -/
  | intro (Γ Δ : PropContext (basicModalAlphabet A)) (φ ψ : PropExpr (basicModalAlphabet A)) :
      ModalAndRightRule (Γ, modalComma Δ (.form (modalAnd φ ψ)))
        [(Γ, modalComma Δ (.form φ)), (Γ, modalComma Δ (.form ψ))]

/-- Reflexive context identity axiom `Γ ▷ Γ` over basic modal sequents. -/
inductive ModalIdAxiom {A : Type u} : SeqRule (PropSequent (basicModalAlphabet A)) where
  /-- Nullary axiom instance `Γ ▷ Γ`. -/
  | intro (Γ : PropContext (basicModalAlphabet A)) : ModalIdAxiom (Γ, Γ) []

/-- Concrete two-rule sequent calculus over `basicModalAlphabet` containing `Γ ▷ Γ` and `∧_R`. -/
def basicModalToyCalculus (A : Type u) : SeqCalculus (PropSequent (basicModalAlphabet A)) where
  rules := {ModalIdAxiom, ModalAndRightRule}
  hasAxiom := ⟨ModalIdAxiom, Or.inl rfl, ⟨(modalEmpty, modalEmpty), .intro modalEmpty⟩⟩

/-- Binary accessibility relation `w R u` extracted from a `[2]`-pre-model `M`. -/
def modalAcc {P : PropAlphabet.{u, v, w}} (M : PreModel.{u, v, w, u'} [2] P)
    (w u : M.frame.World) : Prop :=
  (fun i => if i.val = 0 then w else u) ∈ M.frame.rel ⟨0, by decide⟩

/-- Satisfaction of basic modal formulae at world `w` of a `[2]`-pre-model `M`. -/
def modalExprSat {A : Type u} (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A))
    (w : M.frame.World) : PropExpr (basicModalAlphabet A) → Prop
  | .atom p => w ∈ M.assign p
  | .op .and args =>
      modalExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧ modalExprSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .op .or args =>
      modalExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨ modalExprSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .op .neg args => ¬ modalExprSat M w (args ⟨0, Nat.zero_lt_one⟩)
  | .op .box args => ∀ u, modalAcc M w u → modalExprSat M u (args ⟨0, Nat.zero_lt_one⟩)

@[simp] theorem modalExprSat_atom {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World) (p : A) :
    modalExprSat M w (.atom p) ↔ w ∈ M.assign p := Iff.rfl

@[simp] theorem modalExprSat_and {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (φ ψ : PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (modalAnd φ ψ) ↔ modalExprSat M w φ ∧ modalExprSat M w ψ := Iff.rfl

@[simp] theorem modalExprSat_or {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (φ ψ : PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (modalOr φ ψ) ↔ modalExprSat M w φ ∨ modalExprSat M w ψ := Iff.rfl

@[simp] theorem modalExprSat_neg {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (φ : PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (modalNeg φ) ↔ ¬ modalExprSat M w φ := Iff.rfl

@[simp] theorem modalExprSat_box {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (φ : PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (modalBox φ) ↔ ∀ u, modalAcc M w u → modalExprSat M u φ := Iff.rfl

/-- Conjunction clause for `modalExprSat` on raw `.op .and`. -/
theorem modalExprSat_op_and {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).opArity .and) → PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (.op .and args) ↔
      modalExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧
        modalExprSat M w (args ⟨1, Nat.one_lt_two⟩) := Iff.rfl

/-- Disjunction clause for `modalExprSat` on raw `.op .or`. -/
theorem modalExprSat_op_or {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).opArity .or) → PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (.op .or args) ↔
      modalExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨
        modalExprSat M w (args ⟨1, Nat.one_lt_two⟩) := Iff.rfl

/-- Negation clause for `modalExprSat` on raw `.op .neg`. -/
theorem modalExprSat_op_neg {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).opArity .neg) → PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (.op .neg args) ↔ ¬ modalExprSat M w (args ⟨0, Nat.zero_lt_one⟩) := Iff.rfl

/-- Necessity clause for `modalExprSat` on raw `.op .box`. -/
theorem modalExprSat_op_box {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).opArity .box) → PropExpr (basicModalAlphabet A)) :
    modalExprSat M w (.op .box args) ↔
      ∀ u, modalAcc M w u → modalExprSat M u (args ⟨0, Nat.zero_lt_one⟩) := Iff.rfl

/-- Satisfaction of basic modal contexts at world `w` of a `[2]`-pre-model `M`, interpreting `,`
as conjunction, `;` as disjunction, and the unit `∅` (unspecified in Kripke clauses) as `True`. -/
def modalContextSat {A : Type u} (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A))
    (w : M.frame.World) : PropContext (basicModalAlphabet A) → Prop
  | .form φ => modalExprSat M w φ
  | .ctor .empty _ => True
  | .ctor .comma args =>
      modalContextSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧
        modalContextSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .ctor .semi args =>
      modalContextSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨
        modalContextSat M w (args ⟨1, Nat.one_lt_two⟩)

@[simp] theorem modalContextSat_form {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (φ : PropExpr (basicModalAlphabet A)) :
    modalContextSat M w (.form φ) ↔ modalExprSat M w φ := Iff.rfl

@[simp] theorem modalContextSat_empty {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World) :
    modalContextSat M w modalEmpty ↔ True := Iff.rfl

@[simp] theorem modalContextSat_comma {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (Γ Δ : PropContext (basicModalAlphabet A)) :
    modalContextSat M w (modalComma Γ Δ) ↔
      modalContextSat M w Γ ∧ modalContextSat M w Δ := Iff.rfl

@[simp] theorem modalContextSat_semi {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (Γ Δ : PropContext (basicModalAlphabet A)) :
    modalContextSat M w (modalSemi Γ Δ) ↔
      modalContextSat M w Γ ∨ modalContextSat M w Δ := Iff.rfl

/-- Empty-context clause for `modalContextSat` on raw `.ctor .empty`. -/
theorem modalContextSat_ctor_empty {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).ctorArity .empty) → PropContext (basicModalAlphabet A)) :
    modalContextSat M w (.ctor .empty args) ↔ True := Iff.rfl

/-- Comma-context clause for `modalContextSat` on raw `.ctor .comma`. -/
theorem modalContextSat_ctor_comma {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).ctorArity .comma) → PropContext (basicModalAlphabet A)) :
    modalContextSat M w (.ctor .comma args) ↔
      modalContextSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧
        modalContextSat M w (args ⟨1, Nat.one_lt_two⟩) := Iff.rfl

/-- Semicolon-context clause for `modalContextSat` on raw `.ctor .semi`. -/
theorem modalContextSat_ctor_semi {A : Type u}
    (M : PreModel.{u, 0, 0, u'} [2] (basicModalAlphabet A)) (w : M.frame.World)
    (args : Fin ((basicModalAlphabet A).ctorArity .semi) → PropContext (basicModalAlphabet A)) :
    modalContextSat M w (.ctor .semi args) ↔
      modalContextSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨
        modalContextSat M w (args ⟨1, Nat.one_lt_two⟩) := Iff.rfl

/-- The `[2]`-satisfaction relation for normal modal logic `K`. -/
def modalKSatRel (A : Type u) : SatisfactionRel.{u, 0, 0, u'} [2] (basicModalAlphabet A) where
  sat M Γ := {w | modalContextSat M w Γ}
  sat_atom _ _ _ := Iff.rfl

/-- The Kripke frame semantics for normal modal logic `K`, comprising all `[2]`-pre-models. -/
def modalKSemantics (A : Type u) : FrameSemantics.{u, 0, 0, u'} [2] (basicModalAlphabet A) where
  models := Set.univ
  satRel := modalKSatRel A

/-- The rule `ModalAndRightRule` (`∧_R`) is admissible in `modalKSemantics`. -/
theorem modalAndRightRule_admissible {A : Type u}
    {c : PropSequent (basicModalAlphabet A)} {ps : List (PropSequent (basicModalAlphabet A))}
    (hr : ModalAndRightRule c ps)
    (hprem : ∀ p ∈ ps, (modalKSemantics.{u, u'} A).Valid p.1 p.2) :
    (modalKSemantics.{u, u'} A).Valid c.1 c.2 := by
  cases hr with
  | intro Γ Δ φ ψ =>
      intro M hM w hΓ
      have h1 := hprem (Γ, modalComma Δ (.form φ)) (by simp) M hM w hΓ
      have h2 := hprem (Γ, modalComma Δ (.form ψ)) (by simp) M hM w hΓ
      simp only [modalKSemantics, modalKSatRel, Set.mem_ofPred_eq, modalContextSat_comma,
        modalContextSat_form, modalExprSat_and] at h1 h2 ⊢
      exact ⟨h1.1, ⟨h1.2, h2.2⟩⟩

/-- Soundness of `basicModalToyCalculus A` with respect to `modalKSemantics A`. -/
theorem basicModalToyCalculus_isSoundForSemantics (A : Type u) :
    (basicModalToyCalculus A).IsSoundForSemantics (modalKSemantics.{u, u'} A) := by
  have htree : ∀ t, IsSeqProof (basicModalToyCalculus A) t →
      (modalKSemantics.{u, u'} A).Valid t.root.1 t.root.2 := by
    intro t hproof
    induction hproof with
    | @step s ts r hr happ _ ih =>
        rcases hr with rfl | rfl
        · cases ts with
          | nil => cases happ with | intro Γ₀ => exact fun _ _ _ h => h
          | cons _ _ => cases happ
        · refine modalAndRightRule_admissible happ fun p hp => ?_
          rw [List.mem_map] at hp
          rcases hp with ⟨t', ht', rfl⟩
          exact ih t' ht'
  intro Γ Δ ⟨t, hroot, hproof⟩
  have h := htree t hproof
  rwa [hroot] at h

/-- Validity of `exampleModalSequent` in `modalKSemantics`: modus ponens for `modalImp`
validates `p₃ , (p₃ ⊃ (p₁ ∧ p₂)) ▷ p₁ ∧ p₂`. -/
theorem exampleModalSequent_valid {A : Type u} (p₁ p₂ p₃ : A) :
    (modalKSemantics.{u, u'} A).Valid
      (exampleModalSequent p₁ p₂ p₃).1 (exampleModalSequent p₁ p₂ p₃).2 := by
  intro M _ w hΓ
  simp only [exampleModalSequent, exampleModalContext, exampleModalImp, modalImp,
    modalKSemantics, modalKSatRel, Set.mem_ofPred_eq, modalContextSat_comma, modalContextSat_form,
    modalExprSat_or, modalExprSat_neg, modalExprSat_atom] at hΓ ⊢
  rcases hΓ with ⟨hp₃, hnp₃ | hp₁₂⟩
  · exact absurd hp₃ hnp₃
  · exact hp₁₂

/-- Two-element world type `{x, y}` for the running Kripke model example. -/
inductive TwoWorld : Type | x | y deriving DecidableEq

/-- A `[2]`-frame on `{x, y}` induced by any binary relation `R` on `TwoWorld`. -/
def twoWorldFrame (R : TwoWorld → TwoWorld → Prop) : TypeFrame [2] where
  World := TwoWorld
  rel | ⟨0, _⟩ => {f | R (f ⟨0, Nat.zero_lt_two⟩) (f ⟨1, Nat.one_lt_two⟩)}

/-- The two-world `[2]`-pre-model over `basicModalAlphabet A` determined by relation `R` and a
partition predicate `inA₁ : A → Prop`, assigning `p` to `{x}` if `inA₁ p` and `{y}` otherwise. -/
def twoWorldModel {A : Type u} (R : TwoWorld → TwoWorld → Prop) (inA₁ : A → Prop) :
    PreModel [2] (basicModalAlphabet A) where
  frame := twoWorldFrame R
  assign p := {w | (w = .x ∧ inA₁ p) ∨ (w = .y ∧ ¬ inA₁ p)}

/-- Every `twoWorldModel` belongs to `modalKSemantics.models`. -/
theorem twoWorldModel_mem_modalKSemantics {A : Type u} (R : TwoWorld → TwoWorld → Prop)
    (inA₁ : A → Prop) :
    twoWorldModel R inA₁ ∈ (modalKSemantics.{u, 0} A).models := Set.mem_univ _

/-- Atomic satisfaction characterization at worlds `x` and `y` in `twoWorldModel`. -/
theorem twoWorldModel_sat_atom {A : Type u} (R : TwoWorld → TwoWorld → Prop)
    (inA₁ : A → Prop) (p : A) :
    (.x ∈ (modalKSemantics.{u, 0} A).satRel.sat (twoWorldModel R inA₁) (.form (.atom p)) ↔
      inA₁ p) ∧
    (.y ∈ (modalKSemantics.{u, 0} A).satRel.sat (twoWorldModel R inA₁) (.form (.atom p)) ↔
      ¬ inA₁ p) := by
  change ((TwoWorld.x = .x ∧ inA₁ p) ∨ (TwoWorld.x = .y ∧ ¬ inA₁ p) ↔ inA₁ p) ∧
    ((TwoWorld.y = .x ∧ inA₁ p) ∨ (TwoWorld.y = .y ∧ ¬ inA₁ p) ↔ ¬ inA₁ p)
  constructor <;> simp

/-- Necessity satisfaction at `x` in `twoWorldModel` when `x` is not reflexive (`¬ R x x`) and
`p` holds at `y` (`¬ inA₁ p`). -/
theorem twoWorldModel_sat_box_at_x {A : Type u} (R : TwoWorld → TwoWorld → Prop)
    (inA₁ : A → Prop) (hxy : ¬ R .x .x) (p : A) (hp : ¬ inA₁ p) :
    .x ∈ (modalKSemantics.{u, 0} A).satRel.sat (twoWorldModel R inA₁)
      (.form (modalBox (.atom p))) := by
  simp only [modalKSemantics, modalKSatRel, Set.mem_ofPred_eq, modalContextSat_form,
    modalExprSat_box, modalExprSat_atom, modalAcc, twoWorldModel, twoWorldFrame]
  intro u hu
  cases u
  · exact absurd hu hxy
  · simp [hp]

/-! ### Algebraic Constraints, Coherent Interpretations, and Reductions -/

/-- A set `I` of first-order interpretations `(S, v)` of language `L` on carrier `M` is coherent
when all interpretations in `I` share the same `L`-structure (differing only on variable
assignments). -/
def IsCoherentInterpretations {L : FirstOrder.Language.{u, v}} {M : Type w} {V : Type u'}
    (I : Set (L.Structure M × (V → M))) : Prop :=
  ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁.1 = i₂.1

/-- The maximal coherent set of interpretations sharing a fixed `L`-structure `S`. -/
def coherentFiber {L : FirstOrder.Language.{u, v}} {M : Type w} (V : Type u')
    (S : L.Structure M) : Set (L.Structure M × (V → M)) := {i | i.1 = S}

/-- Every `coherentFiber` is a coherent set of interpretations. -/
theorem isCoherentInterpretations_coherentFiber {L : FirstOrder.Language.{u, v}} {M : Type w}
    (V : Type u') (S : L.Structure M) : IsCoherentInterpretations (coherentFiber V S) :=
  fun _ h₁ _ h₂ => h₁.trans h₂.symm

/-- A set of interpretations is coherent if and only if it is empty or all members share one
`L`-structure. -/
theorem isCoherentInterpretations_iff_empty_or_exists_structure
    {L : FirstOrder.Language.{u, v}} {M : Type w} {V : Type u'}
    (I : Set (L.Structure M × (V → M))) :
    IsCoherentInterpretations I ↔ I = ∅ ∨ ∃ S : L.Structure M, ∀ i ∈ I, i.1 = S := by
  constructor
  · intro hcoh
    by_cases hne : I.Nonempty
    · rcases hne with ⟨i₀, hi₀⟩
      exact Or.inr ⟨i₀.1, fun i hi => hcoh i hi i₀ hi₀⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | ⟨S, hS⟩)
    · intro i hi; exact absurd hi (Set.notMem_empty i)
    · intro i₁ h₁ i₂ h₂; exact (hS i₁ h₁).trans (hS i₂ h₂).symm

/-- Satisfaction of a first-order constraint `φ : L.Formula V` at interpretation `i = (S, v)`. -/
def evalConstraint {L : FirstOrder.Language.{u, v}} {M : Type w} {V : Type u'}
    (i : L.Structure M × (V → M)) (φ : L.Formula V) : Prop :=
  @FirstOrder.Language.Formula.Realize L M i.1 V φ i.2

@[simp] theorem evalConstraint_coherentFiber {L : FirstOrder.Language.{u, v}} {M : Type w}
    {V : Type u'} (S : L.Structure M) (v : V → M) (φ : L.Formula V) :
    evalConstraint (S, v) φ ↔ @FirstOrder.Language.Formula.Realize L M S V φ v := Iff.rfl

/-- All interpretations in a coherent set agree on every first-order sentence (closed formula). -/
theorem evalConstraint_sentence_eq {L : FirstOrder.Language.{u, v}} {M : Type w} {V : Type u'}
    {I : Set (L.Structure M × (V → M))} (hcoh : IsCoherentInterpretations I)
    {i₁ i₂ : L.Structure M × (V → M)} (h₁ : i₁ ∈ I) (h₂ : i₂ ∈ I) (σ : L.Sentence) :
    evalConstraint i₁ (FirstOrder.Language.BoundedFormula.relabel Empty.elim σ) ↔
      evalConstraint i₂ (FirstOrder.Language.BoundedFormula.relabel Empty.elim σ) := by
  have hs : i₁.1 = i₂.1 := hcoh i₁ h₁ i₂ h₂
  rcases i₁ with ⟨S₁, v₁⟩
  rcases i₂ with ⟨S₂, v₂⟩
  simp only at hs
  subst hs
  simp only [evalConstraint, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_relabel]
  rw [show (Sum.elim v₁ ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ Empty.elim) =
      (Sum.elim v₂ ((default : Fin 0 → M) ∘ Fin.castAdd 0) ∘ Empty.elim) from
    funext fun x => Empty.elim x]

/-- Labelled propositional contexts over alphabet `P` with labels from type `E`. -/
inductive LabelledContext (P : PropAlphabet.{u, v, w}) (E : Type u') :
    Type (max u v w u') where
  /-- A propositional formula annotated by a label `e : E`. -/
  | form (φ : PropExpr P) (e : E) : LabelledContext P E
  /-- A data constructor applied to labelled subcontexts and annotated by `e : E`. -/
  | ctor (c : P.Ctors) (args : Fin (P.ctorArity c) → LabelledContext P E) (e : E) :
      LabelledContext P E

namespace LabelledContext

/-- The outermost label attached to a `LabelledContext`. -/
def label {P : PropAlphabet.{u, v, w}} {E : Type u'} : LabelledContext P E → E
  | .form _ e | .ctor _ _ e => e

/-- Erases all labels from a `LabelledContext` to recover an unlabelled `PropContext`. -/
def forgetLabel {P : PropAlphabet.{u, v, w}} {E : Type u'} : LabelledContext P E → PropContext P
  | .form φ _ => .form φ
  | .ctor c args _ => .ctor c fun i => (args i).forgetLabel

/-- Applies a function `f` to every label inside a `LabelledContext`. -/
def mapLabel {P : PropAlphabet.{u, v, w}} {E : Type u'} {E' : Type*} (f : E → E') :
    LabelledContext P E → LabelledContext P E'
  | .form φ e => .form φ (f e)
  | .ctor c args e => .ctor c (fun i => (args i).mapLabel f) (f e)

@[simp] theorem label_form {P : PropAlphabet.{u, v, w}} {E : Type u'} (φ : PropExpr P) (e : E) :
    (LabelledContext.form φ e).label = e := rfl

@[simp] theorem label_ctor {P : PropAlphabet.{u, v, w}} {E : Type u'} (c : P.Ctors)
    (args : Fin (P.ctorArity c) → LabelledContext P E) (e : E) :
    (LabelledContext.ctor c args e).label = e := rfl

@[simp] theorem forgetLabel_mapLabel {P : PropAlphabet.{u, v, w}} {E : Type u'} {E' : Type*}
    (f : E → E') (δ : LabelledContext P E) : (δ.mapLabel f).forgetLabel = δ.forgetLabel := by
  induction δ with
  | form φ e => rfl
  | ctor c args e ih =>
      simp only [mapLabel, forgetLabel, PropContext.ctor.injEq, heq_eq_eq, true_and]
      exact funext ih

end LabelledContext

/-- An enriched sequent pairs two multisets of labelled contexts and algebraic constraints. -/
abbrev EnrichedSequent (P : PropAlphabet.{u, v, w}) (E C : Type*) : Type _ :=
  Multiset (LabelledContext P E ⊕ C) × Multiset (LabelledContext P E ⊕ C)

/-- A constraint rule relates a conclusion sequent `S` to a list of sequent or constraint
premises `S ⊕ C`. -/
abbrev ConstraintRule (S : Type u) (C : Type v) : Type (max u v) := S → List (S ⊕ C) → Prop

/-- A constraint calculus over `S` and `C` is a set of constraint rules (axioms optional). -/
abbrev ConstraintCalculus (S : Type u) (C : Type v) : Type (max u v) := Set (ConstraintRule S C)

/-- Sequent-rooted finite reduction trees whose premises are either subtrees or constraints. -/
inductive ReductionTree (S : Type u) (C : Type v) : Type (max u v) where
  /-- Node with root `root` and ordered premises `premises` (subtrees or constraint leaves). -/
  | node (root : S) (premises : List (ReductionTree S C ⊕ C)) : ReductionTree S C

namespace ReductionTree

/-- The root sequent of a `ReductionTree`. -/
def root {S : Type u} {C : Type v} : ReductionTree S C → S | .node s _ => s

/-- The immediate premise list (subtrees or constraint leaves) of a `ReductionTree`. -/
def premises {S : Type u} {C : Type v} : ReductionTree S C → List (ReductionTree S C ⊕ C)
  | .node _ ps => ps

@[simp] theorem root_node {S : Type u} {C : Type v} (s : S)
    (ps : List (ReductionTree S C ⊕ C)) : (ReductionTree.node s ps).root = s := rfl

@[simp] theorem premises_node {S : Type u} {C : Type v} (s : S)
    (ps : List (ReductionTree S C ⊕ C)) : (ReductionTree.node s ps).premises = ps := rfl

/-- Custom induction principle on `ReductionTree S C` giving the hypothesis for every subtree. -/
theorem induction {S : Type u} {C : Type v} {P : ReductionTree S C → Prop}
    (hnode : ∀ s ps, (∀ t, Sum.inl t ∈ ps → P t) → P (.node s ps)) : ∀ t, P t
  | .node s ps => hnode s ps fun t _ => induction hnode t
termination_by t => sizeOf t
decreasing_by
  have hmem := List.sizeOf_lt_of_mem (by assumption : Sum.inl t ∈ ps)
  simp only [Sum.inl.sizeOf_spec, ReductionTree.node.sizeOf_spec] at *
  omega

mutual
  /-- All constraint leaves appearing anywhere in a `ReductionTree`. -/
  def sideConditions {S : Type u} {C : Type v} : ReductionTree S C → List C
    | .node _ ps => sideConditionsAux ps

  /-- Auxiliary list-traversal helper for `ReductionTree.sideConditions`. -/
  def sideConditionsAux {S : Type u} {C : Type v} : List (ReductionTree S C ⊕ C) → List C
    | [] => []
    | .inl t :: ps => t.sideConditions ++ sideConditionsAux ps
    | .inr c :: ps => c :: sideConditionsAux ps
end

private theorem sideConditionsAux_eq {S : Type u} {C : Type v}
    (ps : List (ReductionTree S C ⊕ C)) :
    sideConditionsAux ps = ps.flatMap (Sum.elim sideConditions fun c => [c]) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases p with
      | inl t => change t.sideConditions ++ sideConditionsAux ps = _; rw [ih]; rfl
      | inr c => change c :: sideConditionsAux ps = _; rw [ih]; rfl

@[simp] theorem sideConditions_node {S : Type u} {C : Type v} (s : S)
    (ps : List (ReductionTree S C ⊕ C)) :
    (ReductionTree.node s ps).sideConditions =
      ps.flatMap (Sum.elim sideConditions fun c => [c]) := sideConditionsAux_eq ps

/-- Any direct constraint leaf `.inr c` in the premises belongs to `sideConditions`. -/
theorem mem_sideConditions_of_inr {S : Type u} {C : Type v} {s : S}
    {ps : List (ReductionTree S C ⊕ C)} {c : C} (hc : Sum.inr c ∈ ps) :
    c ∈ (ReductionTree.node s ps).sideConditions := by
  simp only [sideConditions_node, List.mem_flatMap]; exact ⟨.inr c, hc, by simp⟩

/-- Any side condition of a child subtree belongs to the parent's `sideConditions`. -/
theorem mem_sideConditions_of_subtree {S : Type u} {C : Type v} {s : S}
    {ps : List (ReductionTree S C ⊕ C)} {t : ReductionTree S C} (ht : Sum.inl t ∈ ps)
    {c : C} (hc : c ∈ t.sideConditions) :
    c ∈ (ReductionTree.node s ps).sideConditions := by
  simp only [sideConditions_node, List.mem_flatMap]; exact ⟨.inl t, ht, hc⟩

@[simp] theorem sideConditions_eq_nil_of_empty {S : Type u} (t : ReductionTree S Empty) :
    t.sideConditions = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro c; exact Empty.elim c

mutual
  /-- Erases all constraint leaves from a `ReductionTree` and applies `f` to every sequent node. -/
  def eraseConstraints {S : Type u} {C : Type v} {S₀ : Type w} (f : S → S₀) :
      ReductionTree S C → SeqTree S₀
    | .node s ps => .node (f s) (eraseConstraintsAux f ps)

  /-- Auxiliary list-traversal helper for `ReductionTree.eraseConstraints`. -/
  def eraseConstraintsAux {S : Type u} {C : Type v} {S₀ : Type w} (f : S → S₀) :
      List (ReductionTree S C ⊕ C) → List (SeqTree S₀)
    | [] => []
    | .inl t :: ps => t.eraseConstraints f :: eraseConstraintsAux f ps
    | .inr _ :: ps => eraseConstraintsAux f ps
end

private theorem eraseConstraintsAux_eq {S : Type u} {C : Type v} {S₀ : Type w}
    (f : S → S₀) (ps : List (ReductionTree S C ⊕ C)) :
    eraseConstraintsAux f ps =
      ps.filterMap (Sum.elim (fun t => some (t.eraseConstraints f)) (fun _ => none)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases p with
      | inl t => change t.eraseConstraints f :: eraseConstraintsAux f ps = _; rw [ih]; rfl
      | inr c => change eraseConstraintsAux f ps = _; rw [ih]; rfl

@[simp] theorem eraseConstraints_node {S : Type u} {C : Type v} {S₀ : Type w} (f : S → S₀)
    (s : S) (ps : List (ReductionTree S C ⊕ C)) :
    (ReductionTree.node s ps).eraseConstraints f =
      .node (f s)
        (ps.filterMap (Sum.elim (fun t => some (t.eraseConstraints f)) (fun _ => none))) := by
  change SeqTree.node (f s) (eraseConstraintsAux f ps) = _; rw [eraseConstraintsAux_eq]

@[simp] theorem root_eraseConstraints {S : Type u} {C : Type v} {S₀ : Type w} (f : S → S₀)
    (t : ReductionTree S C) : (t.eraseConstraints f).root = f t.root := by cases t; simp

/-- A reduction tree `t` is coherent with respect to `holds` when some interpretation `i : I`
satisfies all side conditions of `t`. -/
def IsCoherent {S : Type u} {C : Type v} {I : Type w}
    (holds : I → C → Prop) (t : ReductionTree S C) : Prop :=
  ∃ i : I, ∀ c ∈ t.sideConditions, holds i c

end ReductionTree

/-- Inductive predicate characterizing reductions in a constraint calculus `R`. -/
inductive IsConstraintReduction {S : Type u} {C : Type v}
    (R : ConstraintCalculus S C) : ReductionTree S C → Prop where
  /-- A node `s` with premises `ps` is an `R`-reduction when some rule `r ∈ R` relates `s` to the
  roots of subtree premises and constraint leaves, and all subtree premises are `R`-reductions. -/
  | node {s : S} {ps : List (ReductionTree S C ⊕ C)}
      (r : ConstraintRule S C) (hr : r ∈ R)
      (happ : r s (ps.map (Sum.map ReductionTree.root id)))
      (hsub : ∀ t, Sum.inl t ∈ ps → IsConstraintReduction R t) :
      IsConstraintReduction R (.node s ps)

/-- An ergo maps an interpretation `i : I` and an enriched sequent `S` to a target sequent `S₀`. -/
abbrev Ergo (I : Type u) (S : Type v) (S₀ : Type w) : Type (max u v w) := I → S → S₀

/-- A target sequent `s₀` is provable in `R` under `(holds, ν)` when there is an `R`-reduction
`t` and an interpretation `i` satisfying all side conditions of `t` with `ν i t.root = s₀`. -/
def ConstraintProves {I S S₀ C : Type*}
    (R : ConstraintCalculus S C) (holds : I → C → Prop) (ν : Ergo I S S₀) (s₀ : S₀) : Prop :=
  ∃ t : ReductionTree S C, IsConstraintReduction R t ∧
    ∃ i : I, (∀ c ∈ t.sideConditions, holds i c) ∧ ν i t.root = s₀

/-- Any `ConstraintProves` witness yields a coherent `R`-reduction. -/
theorem ConstraintProves.exists_coherent {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} {ν : Ergo I S S₀} {s₀ : S₀}
    (hp : ConstraintProves R holds ν s₀) :
    ∃ t : ReductionTree S C, IsConstraintReduction R t ∧ t.IsCoherent holds := by
  rcases hp with ⟨t, ht, i, hi, _⟩; exact ⟨t, ht, i, hi⟩

/-- Global soundness of a constraint calculus `R` for a target logic under `(holds, ν)`. -/
def ConstraintCalculus.IsSoundFor {I S S₀ C : Type*} (R : ConstraintCalculus S C)
    (holds : I → C → Prop) (ν : Ergo I S S₀) (logic : S₀ → Prop) : Prop :=
  ∀ s₀, ConstraintProves R holds ν s₀ → logic s₀

/-- Global completeness of a constraint calculus `R` for a target logic under `(holds, ν)`. -/
def ConstraintCalculus.IsCompleteFor {I S S₀ C : Type*} (R : ConstraintCalculus S C)
    (holds : I → C → Prop) (ν : Ergo I S S₀) (logic : S₀ → Prop) : Prop :=
  ∀ s₀, logic s₀ → ConstraintProves R holds ν s₀

/-- Faithfulness of `R` to a sequent calculus `L`: every `R`-reduction paired with a valid
interpretation erases to an `L`-proof. -/
def ConstraintCalculus.IsFaithfulTo {I S S₀ C : Type*} (R : ConstraintCalculus S C)
    (holds : I → C → Prop) (ν : Ergo I S S₀) (L : SeqCalculus S₀) : Prop :=
  ∀ t : ReductionTree S C, IsConstraintReduction R t →
    ∀ i : I, (∀ c ∈ t.sideConditions, holds i c) → IsSeqProof L (t.eraseConstraints (ν i))

/-- Adequacy of `R` for a sequent calculus `L`: every `L`-proof arises by erasing constraints from
some coherent `R`-reduction under a valid interpretation. -/
def ConstraintCalculus.IsAdequateFor {I S S₀ C : Type*} (R : ConstraintCalculus S C)
    (holds : I → C → Prop) (ν : Ergo I S S₀) (L : SeqCalculus S₀) : Prop :=
  ∀ d : SeqTree S₀, IsSeqProof L d → ∃ t : ReductionTree S C, IsConstraintReduction R t ∧
    ∃ i : I, (∀ c ∈ t.sideConditions, holds i c) ∧ t.eraseConstraints (ν i) = d

/-- Local faithfulness to a sound sequent calculus `L` implies global soundness. -/
theorem ConstraintCalculus.IsFaithfulTo.isSoundFor {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} {ν : Ergo I S S₀}
    {L : SeqCalculus S₀} {logic : S₀ → Prop}
    (hfaith : R.IsFaithfulTo holds ν L) (hsound : L.IsSoundFor logic) :
    R.IsSoundFor holds ν logic := fun s₀ ⟨t, ht, i, hi, hroot⟩ =>
  hsound s₀ ⟨t.eraseConstraints (ν i), by simp [hroot], hfaith t ht i hi⟩

/-- Local adequacy for a complete sequent calculus `L` implies global completeness. -/
theorem ConstraintCalculus.IsAdequateFor.isCompleteFor {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} {ν : Ergo I S S₀}
    {L : SeqCalculus S₀} {logic : S₀ → Prop}
    (hadeq : R.IsAdequateFor holds ν L) (hcomp : L.IsCompleteFor logic) :
    R.IsCompleteFor holds ν logic := by
  intro s₀ hs₀
  rcases hcomp s₀ hs₀ with ⟨d, hd_root, hd_proof⟩
  rcases hadeq d hd_proof with ⟨t, ht, i, hi, herase⟩
  refine ⟨t, ht, i, hi, ?_⟩
  rw [← ReductionTree.root_eraseConstraints (ν i) t, herase, hd_root]

/-- Local faithfulness to a semantically sound sequent calculus implies semantic soundness. -/
theorem ConstraintCalculus.IsFaithfulTo.isSoundForSemantics {I S C : Type*}
    {τ : FrameType} {P : PropAlphabet.{u, v, w}} {R : ConstraintCalculus S C}
    {holds : I → C → Prop} {ν : Ergo I S (PropSequent P)} {L : SeqCalculus (PropSequent P)}
    {sem : FrameSemantics.{u, v, w, u'} τ P}
    (hfaith : R.IsFaithfulTo holds ν L) (hsound : L.IsSoundForSemantics sem) :
    R.IsSoundFor holds ν sem.logic :=
  hfaith.isSoundFor ((L.isSoundForSemantics_iff_isSoundFor sem).mp hsound)

/-- Local adequacy for a semantically complete sequent calculus implies semantic completeness. -/
theorem ConstraintCalculus.IsAdequateFor.isCompleteForSemantics {I S C : Type*}
    {τ : FrameType} {P : PropAlphabet.{u, v, w}} {R : ConstraintCalculus S C}
    {holds : I → C → Prop} {ν : Ergo I S (PropSequent P)} {L : SeqCalculus (PropSequent P)}
    {sem : FrameSemantics.{u, v, w, u'} τ P}
    (hadeq : R.IsAdequateFor holds ν L) (hcomp : L.IsCompleteForSemantics sem) :
    R.IsCompleteFor holds ν sem.logic :=
  hadeq.isCompleteFor ((L.isCompleteForSemantics_iff_isCompleteFor sem).mp hcomp)

/-! ### Rule-Wise Faithfulness and Adequacy Criteria -/

private theorem map_eraseConstraints_root_eq {I S S₀ C : Type*} (ν : Ergo I S S₀)
    (i : I) (ps : List (ReductionTree S C ⊕ C)) :
    (ps.filterMap (Sum.elim (fun t => some (t.eraseConstraints (ν i)))
      (fun _ => none))).map SeqTree.root =
      (ps.map (Sum.map ReductionTree.root id)).filterMap
        (Sum.elim (fun s => some (ν i s)) (fun _ => none)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases p with
      | inl t => simp [ih]
      | inr c => simp only [List.filterMap_cons, Sum.elim_inr, List.map_cons, Sum.map_inr, id_eq,
          ih]

private theorem lift_premises_with_constraints {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} (ν : Ergo I S S₀)
    (i : I) (s : S) (l : List (S ⊕ C)) (ts : List (ReductionTree S C))
    (hfl : l.filterMap (Sum.elim some (fun _ => none)) = ts.map ReductionTree.root)
    (hcl : ∀ c, Sum.inr c ∈ l → holds i c)
    (hts : ∀ t ∈ ts, IsConstraintReduction R t ∧ ∀ c ∈ t.sideConditions, holds i c) :
    ∃ ps : List (ReductionTree S C ⊕ C), ps.map (Sum.map ReductionTree.root id) = l ∧
      ps.filterMap (Sum.elim (fun t => some (t.eraseConstraints (ν i))) (fun _ => none)) =
        ts.map (ReductionTree.eraseConstraints (ν i)) ∧
      (∀ t, Sum.inl t ∈ ps → IsConstraintReduction R t) ∧
      (∀ c ∈ (ReductionTree.node s ps).sideConditions, holds i c) := by
  induction l generalizing ts with
  | nil =>
      cases ts with
      | nil => exact ⟨[], rfl, rfl, fun _ h => absurd h List.not_mem_nil, by simp⟩
      | cons _ _ => simp at hfl
  | cons p l ihl =>
      cases p with
      | inr c =>
          simp only [List.filterMap_cons, Sum.elim_inr] at hfl
          rcases ihl ts hfl (fun c' hc' => hcl c' (by simp [hc'])) hts with
            ⟨ps, hpm, hpf, hpsub, hpsc⟩
          refine ⟨.inr c :: ps, by simp [hpm],
            by simp only [List.filterMap_cons, Sum.elim_inr, hpf], ?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with heq | hmem
            · cases heq
            · exact hpsub t hmem
          · intro c' hc'
            simp only [ReductionTree.sideConditions_node, List.flatMap_cons, Sum.elim_inr,
              List.cons_append, List.nil_append, List.mem_cons] at hc'
            exact hc'.elim (· ▸ hcl c (by simp)) fun h =>
              hpsc c' (by rw [ReductionTree.sideConditions_node]; exact h)
      | inl s' =>
          cases ts with
          | nil => simp at hfl
          | cons t' ts' =>
              simp only [List.filterMap_cons, Sum.elim_inl, List.map_cons, List.cons.injEq] at hfl
              rcases hfl with ⟨hs', hfl'⟩; subst hs'
              rcases ihl ts' hfl' (fun c' hc' => hcl c' (by simp [hc']))
                (fun t ht => hts t (by simp [ht])) with ⟨ps, hpm, hpf, hpsub, hpsc⟩
              refine ⟨.inl t' :: ps, by simp [hpm], by simp [hpf], ?_, ?_⟩
              · intro t ht
                rcases List.mem_cons.mp ht with heq | hmem
                · cases heq; exact (hts t' (by simp)).1
                · exact hpsub t hmem
              · intro c' hc'
                simp only [ReductionTree.sideConditions_node, List.flatMap_cons, Sum.elim_inl,
                  List.mem_append] at hc'
                exact hc'.elim (fun h => (hts t' (by simp)).2 c' h) fun h =>
                  hpsc c' (by rw [ReductionTree.sideConditions_node]; exact h)

private theorem lift_seqTree_list {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} {ν : Ergo I S S₀} {i : I}
    (l : List (SeqTree S₀))
    (hl : ∀ d' ∈ l, ∃ t : ReductionTree S C, IsConstraintReduction R t ∧
      (∀ c ∈ t.sideConditions, holds i c) ∧ t.eraseConstraints (ν i) = d') :
    ∃ ts : List (ReductionTree S C),
      (∀ t ∈ ts, IsConstraintReduction R t ∧ ∀ c ∈ t.sideConditions, holds i c) ∧
      ts.map (ReductionTree.eraseConstraints (ν i)) = l := by
  induction l with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons d' l' ihl =>
      rcases hl d' (by simp) with ⟨t', ht', hc', he'⟩
      rcases ihl (fun d'' hd'' => hl d'' (by simp [hd''])) with ⟨ts', hts', hmap'⟩
      exact ⟨t' :: ts', fun t ht => (List.mem_cons.mp ht).elim (· ▸ ⟨ht', hc'⟩) (hts' t),
        by simp [he', hmap']⟩

/-- General rule-wise faithfulness criterion: if every rule instance in `R` whose constraint
premises hold under `i` maps under `ν i` (after dropping constraints) to a rule instance in `L`,
then `R` is faithful to `L`. -/
theorem ConstraintCalculus.isFaithfulTo_of_ruleMap {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} {ν : Ergo I S S₀} {L : SeqCalculus S₀}
    (hmap : ∀ r ∈ R, ∀ (i : I) (s : S) (ps : List (S ⊕ C)), r s ps →
      (∀ c, Sum.inr c ∈ ps → holds i c) →
      ∃ r₀ ∈ L.rules,
        r₀ (ν i s) (ps.filterMap (Sum.elim (fun p => some (ν i p)) (fun _ => none)))) :
    R.IsFaithfulTo holds ν L := by
  intro t ht i hi
  induction ht with
  | @node s ps r hr happ _ ih =>
      have hc : ∀ c, Sum.inr c ∈ ps.map (Sum.map ReductionTree.root id) → holds i c := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨p, hp, hpc⟩
        cases p with
        | inl _ => simp at hpc
        | inr c' =>
            simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hpc
            exact hpc ▸ hi c' (ReductionTree.mem_sideConditions_of_inr hp)
      rcases hmap r hr i s (ps.map (Sum.map ReductionTree.root id)) happ hc with ⟨r₀, hr₀, hstep⟩
      simp only [ReductionTree.eraseConstraints_node]
      refine .step r₀ hr₀ (by rw [map_eraseConstraints_root_eq]; exact hstep) fun d hd => ?_
      rcases List.mem_filterMap.mp hd with ⟨p, hp, hpd⟩
      cases p with
      | inl t' =>
          simp only [Sum.elim_inl, Option.some.injEq] at hpd
          exact hpd ▸ ih t' hp fun c hm => hi c (ReductionTree.mem_sideConditions_of_subtree hp hm)
      | inr _ => simp at hpd

/-- Fixed-interpretation rule-wise adequacy criterion: if some interpretation `i : I` lifts every
rule instance of `L` with `ν i`-encoded premises to a rule instance of `R` whose constraints hold
under `i`, then `R` is adequate for `L`. -/
theorem ConstraintCalculus.isAdequateFor_of_ruleLift {I S S₀ C : Type*}
    {R : ConstraintCalculus S C} {holds : I → C → Prop} {ν : Ergo I S S₀} {L : SeqCalculus S₀}
    (hlift : ∃ i : I, ∀ r₀ ∈ L.rules, ∀ (s₀ : S₀) (ps : List S), r₀ s₀ (ps.map (ν i)) →
      ∃ r ∈ R, ∃ s : S, ∃ ps' : List (S ⊕ C), ν i s = s₀ ∧ r s ps' ∧
        ps'.filterMap (Sum.elim some (fun _ => none)) = ps ∧ (∀ c, Sum.inr c ∈ ps' → holds i c)) :
    R.IsAdequateFor holds ν L := by
  rcases hlift with ⟨i, hl⟩
  intro d hd
  suffices h : ∃ t : ReductionTree S C, IsConstraintReduction R t ∧
      (∀ c ∈ t.sideConditions, holds i c) ∧ t.eraseConstraints (ν i) = d by
    rcases h with ⟨t, ht, hc, he⟩; exact ⟨t, ht, i, hc, he⟩
  induction hd with
  | @step s₀ ds r₀ hr₀ happ _ ih =>
      rcases lift_seqTree_list ds ih with ⟨ts, hts, hts_eq⟩
      have happ' : r₀ s₀ ((ts.map ReductionTree.root).map (ν i)) := by
        have hm : (ts.map ReductionTree.root).map (ν i) = ds.map SeqTree.root := by
          rw [← hts_eq]; simp [List.map_map, Function.comp_def]
        rwa [hm]
      rcases hl r₀ hr₀ s₀ (ts.map ReductionTree.root) happ' with
        ⟨r, hr, s, ps', hs₀, hrule, hfilt, hc'⟩
      rcases lift_premises_with_constraints ν i s ps' ts hfilt hc' hts with
        ⟨ps, hpm, hpf, hpsub, hpsc⟩
      exact ⟨.node s ps, .node r hr (hpm ▸ hrule) hpsub, hpsc, by simp [hs₀, hpf, hts_eq]⟩

private theorem list_map_sum_inl_of_empty {α : Type*} (ps : List (α ⊕ Empty)) :
    ∃ as : List α, ps = as.map Sum.inl := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
      rcases p with a | e
      · rcases ih with ⟨as, rfl⟩; exact ⟨a :: as, rfl⟩
      · exact Empty.elim e

private theorem filterMap_map_inl_eq {α β : Type*} (f : α → β) (as : List α) :
    (as.map Sum.inl : List (α ⊕ Empty)).filterMap
      (Sum.elim (fun p => some (f p)) (fun _ => none)) = as.map f := by
  induction as with | nil => rfl | cons a as ih => simp [ih]

/-- Propositional encoding of a constraint-free rule `r : ConstraintRule S Empty` along `ν₀`. -/
def ConstraintRule.encode {S : Type u} {S₀ : Type v} (ν₀ : S → S₀)
    (r : ConstraintRule S Empty) : SeqRule S₀ :=
  fun s₀ ps₀ => ∃ s : S, ∃ ps : List S, r s (ps.map Sum.inl) ∧ ν₀ s = s₀ ∧ ps.map ν₀ = ps₀

/-- Propositional encoding of a constraint-free calculus `R : ConstraintCalculus S Empty` as a
sequent calculus over `S₀`, given a witness that `R` encodes at least one axiom. -/
def ConstraintCalculus.encode {S : Type u} {S₀ : Type v} (ν₀ : S → S₀)
    (R : ConstraintCalculus S Empty) (hax : ∃ r ∈ R, ∃ s, r s []) : SeqCalculus S₀ where
  rules := ConstraintRule.encode ν₀ '' R
  hasAxiom := by
    rcases hax with ⟨r, hr, s, hrs⟩
    exact ⟨r.encode ν₀, ⟨r, hr, rfl⟩, ⟨ν₀ s, s, [], hrs, rfl, rfl⟩⟩

/-- Every constraint-free calculus `R` is faithful to any sequent calculus `L` containing its
`ν₀`-encoded rules. -/
theorem ConstraintCalculus.isFaithfulTo_encode {I S S₀ : Type*} (ν₀ : S → S₀)
    {R : ConstraintCalculus S Empty} {L : SeqCalculus S₀}
    (henc : ∀ r ∈ R, r.encode ν₀ ∈ L.rules) :
    R.IsFaithfulTo (fun (_ : I) e => Empty.elim e) (fun _ => ν₀) L := by
  apply ConstraintCalculus.isFaithfulTo_of_ruleMap
  intro r hr _ s ps hrs _
  rcases list_map_sum_inl_of_empty ps with ⟨as, rfl⟩
  exact ⟨r.encode ν₀, henc r hr, s, as, hrs, rfl, (filterMap_map_inl_eq ν₀ as).symm⟩

/-- Every constraint-free calculus `R` is faithful to its own propositional encoding
`R.encode ν₀`. -/
theorem ConstraintCalculus.isFaithfulTo_self_encode {I S S₀ : Type*} (ν₀ : S → S₀)
    {R : ConstraintCalculus S Empty} (hax : ∃ r ∈ R, ∃ s, r s []) :
    R.IsFaithfulTo (fun (_ : I) e => Empty.elim e) (fun _ => ν₀) (R.encode ν₀ hax) :=
  ConstraintCalculus.isFaithfulTo_encode ν₀ fun r hr => ⟨r, hr, rfl⟩

/-- A constraint-free calculus `R` is adequate for `L` whenever each `L`-rule instance with
`ν₀`-image premises lifts to a rule instance in `R` over those exact premise sequents. -/
theorem ConstraintCalculus.isAdequateFor_encode {I S S₀ : Type*} (i₀ : I) (ν₀ : S → S₀)
    {R : ConstraintCalculus S Empty} {L : SeqCalculus S₀}
    (hlift : ∀ r₀ ∈ L.rules, ∀ (s₀ : S₀) (ps : List S),
      r₀ s₀ (ps.map ν₀) → ∃ r ∈ R, ∃ s : S, ν₀ s = s₀ ∧ r s (ps.map Sum.inl)) :
    R.IsAdequateFor (fun (_ : I) e => Empty.elim e) (fun _ => ν₀) L := by
  apply ConstraintCalculus.isAdequateFor_of_ruleLift
  refine ⟨i₀, fun r₀ hr₀ s₀ ps h => ?_⟩
  rcases hlift r₀ hr₀ s₀ ps h with ⟨r, hr, s, hs₀, hrs⟩
  exact ⟨r, hr, s, ps.map Sum.inl, hs₀, hrs, (filterMap_map_inl_eq id ps).trans (List.map_id ps),
    fun c _ => Empty.elim c⟩

/-- Combined rule-wise faithfulness and adequacy criterion for constraint-free calculi (`C = Empty`)
such as relational calculi. -/
theorem ConstraintCalculus.isFaithful_and_isAdequate_of_empty_constraints
    {I S S₀ : Type*} (i₀ : I) (ν₀ : S → S₀)
    {R : ConstraintCalculus S Empty} {L : SeqCalculus S₀}
    (henc : ∀ r ∈ R, r.encode ν₀ ∈ L.rules)
    (hlift : ∀ r₀ ∈ L.rules, ∀ (s₀ : S₀) (ps : List S),
      r₀ s₀ (ps.map ν₀) → ∃ r ∈ R, ∃ s : S, ν₀ s = s₀ ∧ r s (ps.map Sum.inl)) :
    R.IsFaithfulTo (fun (_ : I) e => Empty.elim e) (fun _ => ν₀) L ∧
    R.IsAdequateFor (fun (_ : I) e => Empty.elim e) (fun _ => ν₀) L :=
  ⟨ConstraintCalculus.isFaithfulTo_encode ν₀ henc,
    ConstraintCalculus.isAdequateFor_encode i₀ ν₀ hlift⟩

/-! ### Non-Vacuity Witnesses and Concrete Constraint Example -/

/-- A first-order language with equality and Boolean constants `false`/`true`. -/
def boolFlagLanguage : FirstOrder.Language.{0, 0} where
  Functions | 0 => Bool | _ + 1 => Empty
  Relations _ := Empty

/-- Intended Boolean structure for `boolFlagLanguage` interpreting constants as themselves. -/
instance boolFlagStructure : boolFlagLanguage.Structure Bool where
  funMap {n} f _ := match n, f with | 0, b => b | _ + 1, e => Empty.elim e
  RelMap {_} r _ := Empty.elim r

/-- Example enriched modal sequent over `boolFlagLanguage`:
`p · x , (q ; r) · y ▷ (p ∧ q) · x`. -/
def exampleEnrichedSequent :
    EnrichedSequent (basicModalAlphabet String)
      (boolFlagLanguage.Term String) (boolFlagLanguage.Formula String) :=
  ( {Sum.inl (.form (.atom "p") (.var "x")),
     Sum.inl (.ctor .semi
       (fun i => if i.val = 0 then .form (.atom "q") (.var "y") else .form (.atom "r") (.var "y"))
       (.var "y"))},
    {Sum.inl (.form (modalAnd (.atom "p") (.atom "q")) (.var "x"))} )

/-- Verification of `LabelledContext.label` and `LabelledContext.forgetLabel` on
`exampleEnrichedSequent`. -/
theorem exampleEnrichedSequent_label_and_forget :
    let δ : LabelledContext (basicModalAlphabet String) (boolFlagLanguage.Term String) :=
      .form (modalAnd (.atom "p") (.atom "q")) (.var "x")
    Sum.inl δ ∈ exampleEnrichedSequent.2 ∧ δ.label = (.var "x") ∧
      (δ.mapLabel (fun _ => ())).forgetLabel = .form (modalAnd (.atom "p") (.atom "q")) :=
  ⟨by simp [exampleEnrichedSequent], rfl, rfl⟩

/-- Constrained sequent rule over `PropSequent (basicModalAlphabet A) × Bool` emitting Boolean
equality constraints `x = b` at axiom leaves. -/
inductive ToyConstrainedRule (A : Type u) :
    ConstraintRule (PropSequent (basicModalAlphabet A) × Bool) (boolFlagLanguage.Formula Unit)
  /-- Axiom leaf emitting the equality side condition `x = b`. -/
  | ax (Γ : PropContext (basicModalAlphabet A)) (b : Bool) :
      ToyConstrainedRule A ((Γ, Γ), b)
        [.inr ((FirstOrder.Language.Term.var ()).equal
          (FirstOrder.Language.Constants.term (b : boolFlagLanguage.Constants)))]
  /-- Conjunction introduction allowing branch flags `b₁` and `b₂`. -/
  | andR (Γ Δ : PropContext (basicModalAlphabet A))
      (φ ψ : PropExpr (basicModalAlphabet A)) (b b₁ b₂ : Bool) :
      ToyConstrainedRule A ((Γ, modalComma Δ (.form (modalAnd φ ψ))), b)
        [.inl ((Γ, modalComma Δ (.form φ)), b₁), .inl ((Γ, modalComma Δ (.form ψ)), b₂)]

private theorem boolFlag_eval_eq (v : Unit → Bool) (b : Bool) :
    evalConstraint (boolFlagStructure, v)
      ((FirstOrder.Language.Term.var ()).equal
        (FirstOrder.Language.Constants.term (b : boolFlagLanguage.Constants))) ↔ v () = b := by
  simp only [evalConstraint, FirstOrder.Language.Formula.realize_equal,
    FirstOrder.Language.Term.realize_var]
  rfl

/-- Concrete constraint calculus with Boolean equality side conditions demonstrating faithfulness
and adequacy to `basicModalToyCalculus`, semantic soundness for `modalKSemantics`, a coherent
provable sequent, and an incoherent reduction. -/
theorem concrete_constraintCalculus_faithful_adequate_sound (A : Type u) [Nonempty A] :
    let R : ConstraintCalculus (PropSequent (basicModalAlphabet A) × Bool)
        (boolFlagLanguage.Formula Unit) := {ToyConstrainedRule A}
    let holds : (Unit → Bool) → boolFlagLanguage.Formula Unit → Prop :=
      fun v c => evalConstraint (boolFlagStructure, v) c
    let ν : Ergo (Unit → Bool) (PropSequent (basicModalAlphabet A) × Bool)
        (PropSequent (basicModalAlphabet A)) := fun _ s => s.1
    R.IsFaithfulTo holds ν (basicModalToyCalculus A) ∧
    R.IsAdequateFor holds ν (basicModalToyCalculus A) ∧
    R.IsSoundFor holds ν (modalKSemantics A).logic ∧
    (∃ p₀ : A,
      ConstraintProves R holds ν
        (modalComma modalEmpty (.form (.atom p₀)),
          modalComma modalEmpty (.form (modalAnd (.atom p₀) (.atom p₀))))) ∧
    (∃ t : ReductionTree (PropSequent (basicModalAlphabet A) × Bool)
        (boolFlagLanguage.Formula Unit), IsConstraintReduction R t ∧ ¬ t.IsCoherent holds) := by
  intro R holds ν
  have hfaith : R.IsFaithfulTo holds ν (basicModalToyCalculus A) := by
    apply ConstraintCalculus.isFaithfulTo_of_ruleMap
    intro r hr i ⟨s₀, b⟩ ps hrs _
    rcases hr with rfl
    cases hrs with
    | ax Γ _ => exact ⟨ModalIdAxiom, Or.inl rfl, .intro Γ⟩
    | andR Γ Δ φ ψ _ _ _ => exact ⟨ModalAndRightRule, Or.inr rfl, .intro Γ Δ φ ψ⟩
  have hadeq : R.IsAdequateFor holds ν (basicModalToyCalculus A) := by
    apply ConstraintCalculus.isAdequateFor_of_ruleLift
    refine ⟨fun _ => true, fun r₀ hr₀ s₀ ps hstep => ?_⟩
    rcases hr₀ with rfl | rfl
    · cases ps with
      | nil =>
          cases hstep with
          | intro Γ =>
              refine ⟨ToyConstrainedRule A, Set.mem_singleton _, ((Γ, Γ), true), _, rfl,
                .ax Γ true, rfl, fun c hc => ?_⟩
              simp only [List.mem_singleton, Sum.inr.injEq] at hc; subst hc
              exact (boolFlag_eval_eq (fun _ => true) true).mpr rfl
      | cons _ _ => cases hstep
    · rcases ps with _ | ⟨⟨s₁, b₁⟩, _ | ⟨⟨s₂, b₂⟩, _ | _⟩⟩
      · cases hstep
      · cases hstep
      · cases hstep with
        | intro Γ Δ φ ψ =>
            exact ⟨ToyConstrainedRule A, Set.mem_singleton _,
              ((Γ, modalComma Δ (.form (modalAnd φ ψ))), true),
              [.inl ((Γ, modalComma Δ (.form φ)), b₁), .inl ((Γ, modalComma Δ (.form ψ)), b₂)],
              rfl, .andR Γ Δ φ ψ true b₁ b₂, rfl, fun c hc => by simp at hc⟩
      · cases hstep
  obtain ⟨p₀⟩ := ‹Nonempty A›
  let Γ : PropContext (basicModalAlphabet A) := modalComma modalEmpty (.form (.atom p₀))
  let mkEq : Bool → boolFlagLanguage.Formula Unit := fun b =>
    (FirstOrder.Language.Term.var ()).equal
      (FirstOrder.Language.Constants.term (b : boolFlagLanguage.Constants))
  let tGood : ReductionTree (PropSequent (basicModalAlphabet A) × Bool)
      (boolFlagLanguage.Formula Unit) :=
    .node ((Γ, modalComma modalEmpty (.form (modalAnd (.atom p₀) (.atom p₀)))), true)
      [.inl (.node ((Γ, Γ), true) [.inr (mkEq true)]),
       .inl (.node ((Γ, Γ), true) [.inr (mkEq true)])]
  let tBad : ReductionTree (PropSequent (basicModalAlphabet A) × Bool)
      (boolFlagLanguage.Formula Unit) :=
    .node ((Γ, modalComma modalEmpty (.form (modalAnd (.atom p₀) (.atom p₀)))), true)
      [.inl (.node ((Γ, Γ), true) [.inr (mkEq true)]),
       .inl (.node ((Γ, Γ), false) [.inr (mkEq false)])]
  refine ⟨hfaith, hadeq, hfaith.isSoundForSemantics (basicModalToyCalculus_isSoundForSemantics A),
    ⟨p₀, tGood, ?_, fun _ => true, fun c hc => ?_, rfl⟩, ⟨tBad, ?_, ?_⟩⟩
  · refine .node (ToyConstrainedRule A) (Set.mem_singleton _)
      (.andR Γ modalEmpty (.atom p₀) (.atom p₀) true true true) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at ht
    rcases ht with rfl | rfl <;>
      exact .node (ToyConstrainedRule A) (Set.mem_singleton _) (.ax Γ true)
        (fun _ h => by simp at h)
  · simp only [tGood, ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
      Sum.elim_inl, Sum.elim_inr, List.append_nil, List.mem_append, List.mem_singleton,
      or_self] at hc
    subst hc
    exact (boolFlag_eval_eq (fun _ => true) true).mpr rfl
  · refine .node (ToyConstrainedRule A) (Set.mem_singleton _)
      (.andR Γ modalEmpty (.atom p₀) (.atom p₀) true true false) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at ht
    rcases ht with rfl | rfl
    · exact .node (ToyConstrainedRule A) (Set.mem_singleton _) (.ax Γ true)
        (fun _ h => by simp at h)
    · exact .node (ToyConstrainedRule A) (Set.mem_singleton _) (.ax Γ false)
        (fun _ h => by simp at h)
  · rintro ⟨i, hi⟩
    have h1 := (boolFlag_eval_eq i true).mp (hi (mkEq true) (by simp [tBad]))
    have h2 := (boolFlag_eval_eq i false).mp (hi (mkEq false) (by simp [tBad]))
    have htf : (true : Bool) = false := h1.symm.trans h2
    cases htf

end Papers.arxiv_2301_02125
