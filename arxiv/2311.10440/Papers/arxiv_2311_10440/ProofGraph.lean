module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Oswald, Brandon Rozek, "Parallel
   Verification of Natural Deduction Proof Graphs", arXiv:2311.10440,
   https://arxiv.org/abs/2311.10440, DOI: https://doi.org/10.4204/EPTCS.396.4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10440.NaturalDeduction
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.PartialOrder

/-!
# Directed Acyclic Hypergraphs, Proof Graphs, and Topological Layering

Formalizes Sections 2.2 and 3 (up to Equation (1)) of Oswald and Rozek (`arXiv:2311.10440`,
`main.tex:232-371`):
- General directed hypergraphs `(V, E)` with `E ⊆ P(V) × P(V)` (`GeneralHypergraph`) and
  single-conclusion natural deduction proof graphs (`ProofGraph`, `main.tex:245-266`).
- Equivalence between well-foundedness of the parent relation and absence of directed cycles
  (`isAcyclic_iff_hasNoCycle`, `main.tex:252-254`).
- Decidable syntactic step checks (`syntaxValid`), assumption-constraint checks
  (`assumptionValid`, `evalStep`), and exact factorization
  `stepValid = syntaxValid && assumptionValid` (`main.tex:314-343, 662-666, 709-713`).
- Equation (1) topological layering (`ProofGraph.layer`, `main.tex:362-370`), strict parent-layer
  monotonicity (`layer_lt_of_mem_parents`), layer independence (`main.tex:488-490`), computable
  `layerMap` partitioning (`main.tex:383`), and the induced topological partial ordering
  (`LayerLe`, `main.tex:352-358`).
-/

namespace Papers.arxiv_2311_10440

@[expose] public section

/-- A general finite directed hypergraph `(V, E)` where edges connect subsets of vertices to
subsets of vertices, `E ⊆ P(V) × P(V)` (`main.tex:255`). -/
structure GeneralHypergraph (V : Type*) [DecidableEq V] where
  /-- Finite set of vertices `V`. -/
  vertices : Finset V
  /-- Finite set of directed hyperedges `(tail, head) ∈ P(V) × P(V)`. -/
  edges : Finset (Finset V × Finset V)
  /-- Every hyperedge tail and head is contained in `vertices`. -/
  edges_subset : ∀ e ∈ edges, e.1 ⊆ vertices ∧ e.2 ⊆ vertices

/-- Directed adjacency relation induced by a general hypergraph: `u → v` iff some hyperedge has
`u ∈ tail` and `v ∈ head`. -/
def GeneralHypergraph.Adj {V : Type*} [DecidableEq V]
    (H : GeneralHypergraph V) (u v : V) : Prop :=
  ∃ e ∈ H.edges, u ∈ e.1 ∧ v ∈ e.2

/-- A general directed hypergraph is acyclic when no vertex can reach itself along a nonempty
directed hyperpath (`main.tex:252-255`). -/
def GeneralHypergraph.IsAcyclic {V : Type*} [DecidableEq V]
    (H : GeneralHypergraph V) : Prop :=
  ∀ v, ¬ Relation.TransGen H.Adj v v

/-- Hypergraphical natural deduction proof graph (`main.tex:257-266, 336-343`). Each node in
`nodeList` stores only its target formula `formula n`, incoming rule justification `just n`, and
parent step nodes `parents n`; assumption sets `Γ` are not stored on nodes and must be computed
during verification (`main.tex:260-265`). -/
structure ProofGraph (α V : Type*) where
  /-- Duplicate-free list of step node identifiers in the proof graph (`p.nodes`). -/
  nodeList : List V
  /-- Node identifiers in `nodeList` are pairwise distinct. -/
  nodeList_nodup : nodeList.Nodup
  /-- Propositional formula `φ` labelling each node (`main.tex:263`). -/
  formula : V → Formula α
  /-- Inference rule justification `just(n)` on the incoming hyperedge of node `n`
  (`main.tex:339-342`). -/
  just : V → NDRule
  /-- Incoming parent nodes of node `n` (`main.tex:370`). -/
  parents : V → List V
  /-- Parent closure: every parent of a node in `nodeList` belongs to `nodeList`. -/
  parents_mem : ∀ n ∈ nodeList, ∀ m ∈ parents n, m ∈ nodeList
  /-- Nodes outside `nodeList` carry no incoming hyperedges. -/
  parents_outside : ∀ n, n ∉ nodeList → parents n = []

namespace ProofGraph

variable {α V : Type*}

/-- Finite vertex set `V` of the proof graph (`main.tex:258`). -/
def nodes [DecidableEq V] (p : ProofGraph α V) : Finset V :=
  p.nodeList.toFinset

@[simp]
theorem mem_nodes_iff [DecidableEq V] (p : ProofGraph α V) (n : V) :
    n ∈ p.nodes ↔ n ∈ p.nodeList :=
  List.mem_toFinset

theorem card_nodes [DecidableEq V] (p : ProofGraph α V) :
    p.nodes.card = p.nodeList.length :=
  List.toFinset_card_of_nodup p.nodeList_nodup

/-- Finite parent set `P(n) ⊆ V` of node `n` (`main.tex:370`). -/
def parentSet [DecidableEq V] (p : ProofGraph α V) (n : V) : Finset V :=
  (p.parents n).toFinset

theorem mem_parentSet_iff [DecidableEq V] (p : ProofGraph α V) (m n : V) :
    m ∈ p.parentSet n ↔ m ∈ p.parents n :=
  List.mem_toFinset

theorem parentSet_subset_nodes [DecidableEq V] (p : ProofGraph α V) {n : V} (hn : n ∈ p.nodes) :
    p.parentSet n ⊆ p.nodes := by
  intro m hm
  exact List.mem_toFinset.mpr
    (p.parents_mem n (List.mem_toFinset.mp hn) m (List.mem_toFinset.mp hm))

/-- Single-conclusion directed hyperedge set `E ⊆ P(V) × V` (`main.tex:258`, Footnote 2),
consisting of `(P(n), n)` for all nodes `n ∈ p.nodes` with nonempty parent set. -/
def hyperedges [DecidableEq V] (p : ProofGraph α V) : Finset (Finset V × V) :=
  (p.nodes.filter (fun n => (p.parentSet n).Nonempty)).image (fun n => (p.parentSet n, n))

/-- Conversion of a `ProofGraph` into a `GeneralHypergraph` with singleton conclusions `{n}`
(`main.tex:257-258`, Footnote 2). -/
def toGeneralHypergraph [DecidableEq V] (p : ProofGraph α V) : GeneralHypergraph V where
  vertices := p.nodes
  edges := p.hyperedges.image (fun e => (e.1, {e.2}))
  edges_subset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨P, n⟩, he', rfl⟩
    rcases Finset.mem_image.mp he' with ⟨n', hn', hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hnMem : n' ∈ p.nodes := (Finset.mem_filter.mp hn').1
    exact ⟨p.parentSet_subset_nodes hnMem, Finset.singleton_subset_iff.mpr hnMem⟩

/-- Directed parent-to-child dependency relation `m → n` (`m` is a parent of `n`). -/
def EdgeRel (p : ProofGraph α V) (m n : V) : Prop :=
  m ∈ p.parents n

theorem EdgeRel_def (p : ProofGraph α V) (m n : V) :
    p.EdgeRel m n ↔ m ∈ p.parents n :=
  Iff.rfl

theorem mem_nodeList_of_edgeRel (p : ProofGraph α V) {m n : V} (hmn : p.EdgeRel m n) :
    m ∈ p.nodeList ∧ n ∈ p.nodeList := by
  unfold EdgeRel at hmn
  have hn : n ∈ p.nodeList := by
    by_contra hnOut
    rw [p.parents_outside n hnOut] at hmn
    cases hmn
  exact ⟨p.parents_mem n hn m hmn, hn⟩

/-- Absence of nonempty directed cycles (`main.tex:252-254`). -/
def HasNoCycle (p : ProofGraph α V) : Prop :=
  ∀ v, ¬ Relation.TransGen p.EdgeRel v v

/-- Well-founded acyclicity predicate enabling structural/topological recursion over `p`. -/
def IsAcyclic (p : ProofGraph α V) : Prop :=
  WellFounded p.EdgeRel

/-- Equivalence between well-foundedness (`IsAcyclic`) and cycle-freeness (`HasNoCycle`) on any
finite proof graph (`main.tex:252-254`). -/
theorem isAcyclic_iff_hasNoCycle (p : ProofGraph α V) :
    p.IsAcyclic ↔ p.HasNoCycle := by
  classical
  constructor
  · intro hWf v hCyc
    exact (WellFounded.irrefl hWf.transGen).irrefl v hCyc
  · intro hNoCyc
    let anc : V → Finset V := fun v =>
      p.nodes.filter (fun u => Relation.TransGen p.EdgeRel u v)
    have hSub : Subrelation p.EdgeRel (InvImage (· < ·) (fun v => (anc v).card)) := by
      intro m n hmn
      have hmNodes : m ∈ p.nodes :=
        List.mem_toFinset.mpr (p.mem_nodeList_of_edgeRel hmn).1
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro u hu
        have huF := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨huF.1, Relation.TransGen.tail huF.2 hmn⟩
      · intro hEq
        have hmInN : m ∈ anc n :=
          Finset.mem_filter.mpr ⟨hmNodes, Relation.TransGen.single hmn⟩
        rw [← hEq] at hmInN
        exact hNoCyc m (Finset.mem_filter.mp hmInN).2
    exact Subrelation.wf hSub (InvImage.wf _ wellFounded_lt)

/-! ### Syntactic Checks, Assumption Checks, and Step Evaluation (`main.tex:314-343`) -/

section StepChecks

variable [DecidableEq α]

/-- Helper testing whether `d` is a disjunction and `c₁, c₂` both equal `target`. -/
def disjElimSyntaxTriple (target d c₁ c₂ : Formula α) : Bool :=
  match d with
  | .disj _ _ => c₁ == target && c₂ == target
  | _ => false

private theorem disjElimSyntaxTriple_swap (target d c₁ c₂ : Formula α) :
    disjElimSyntaxTriple target d c₂ c₁ = disjElimSyntaxTriple target d c₁ c₂ := by
  cases d <;> simp [disjElimSyntaxTriple, Bool.and_comm]

/-- Purely syntactic step validity (`verifySyntax` / `syntaxVerify`, `main.tex:316, 642, 739`):
checks whether `target` and `parentFormulas` syntactically match inference rule `r`, without
inspecting any assumption sets (`main.tex:662-666`). -/
def syntaxValid (r : NDRule) (target : Formula α) (parentFormulas : List (Formula α)) : Bool :=
  match r with
  | .assume => parentFormulas.isEmpty
  | .conjIntro =>
      match target, parentFormulas with
      | .conj φ ψ, [f₁, f₂] => (f₁ == φ && f₂ == ψ) || (f₁ == ψ && f₂ == φ)
      | _, _ => false
  | .conjElimLeft =>
      match parentFormulas with
      | [.conj φ _] => φ == target
      | _ => false
  | .conjElimRight =>
      match parentFormulas with
      | [.conj _ ψ] => ψ == target
      | _ => false
  | .disjIntroLeft =>
      match target, parentFormulas with
      | .disj _ φ, [f] => f == φ
      | _, _ => false
  | .disjIntroRight =>
      match target, parentFormulas with
      | .disj φ _, [f] => f == φ
      | _, _ => false
  | .disjElim =>
      match parentFormulas with
      | [f₀, f₁, f₂] =>
          disjElimSyntaxTriple target f₀ f₁ f₂ ||
            disjElimSyntaxTriple target f₁ f₀ f₂ ||
            disjElimSyntaxTriple target f₂ f₀ f₁
      | _ => false
  | .impIntro =>
      match target, parentFormulas with
      | .imp _ ψ, [f] => f == ψ
      | _, _ => false
  | .impElim =>
      match parentFormulas with
      | [f₁, f₂] =>
          (match f₂ with | .imp φ ψ => f₁ == φ && ψ == target | _ => false) ||
          (match f₁ with | .imp φ ψ => f₂ == φ && ψ == target | _ => false)
      | _ => false
  | .negIntro =>
      match target, parentFormulas with
      | .neg _, [f₁, f₂] => (f₂ == .neg f₁) || (f₁ == .neg f₂)
      | _, _ => false
  | .negElim =>
      match parentFormulas with
      | [f₁, f₂] => (f₂ == .neg f₁) || (f₁ == .neg f₂)
      | _ => false
  | .iffIntro =>
      match target, parentFormulas with
      | .iff φ ψ, [f₁, f₂] => (f₁ == ψ && f₂ == φ) || (f₁ == φ && f₂ == ψ)
      | _, _ => false
  | .iffElimLeft =>
      match parentFormulas with
      | [f₁, f₂] =>
          (match f₂ with | .iff φ ψ => f₁ == φ && ψ == target | _ => false) ||
          (match f₁ with | .iff φ ψ => f₂ == φ && ψ == target | _ => false)
      | _ => false
  | .iffElimRight =>
      match parentFormulas with
      | [f₁, f₂] =>
          (match f₂ with | .iff φ ψ => f₁ == ψ && φ == target | _ => false) ||
          (match f₁ with | .iff φ ψ => f₂ == ψ && φ == target | _ => false)
      | _ => false

/-- Helper evaluating a single candidate ordering `(d, c₁, c₂)` of the 3 parents in `∨E`
(`main.tex:319-331`). -/
def evalDisjElimTriple (target : Formula α)
    (d c₁ c₂ : Formula α × Finset (Formula α)) : Option (Finset (Formula α)) :=
  match d.1 with
  | .disj ψ φ =>
      if c₁.1 == target && c₂.1 == target && decide (ψ ∈ c₁.2) && decide (φ ∈ c₂.2) then
        some (d.2 ∪ c₁.2.erase ψ ∪ c₂.2.erase φ)
      else
        none
  | _ => none

theorem evalDisjElimTriple_def (target : Formula α)
    (d c₁ c₂ : Formula α × Finset (Formula α)) :
    evalDisjElimTriple target d c₁ c₂ =
      match d.1 with
      | .disj ψ φ =>
          if c₁.1 == target && c₂.1 == target && decide (ψ ∈ c₁.2) && decide (φ ∈ c₂.2) then
            some (d.2 ∪ c₁.2.erase ψ ∪ c₂.2.erase φ)
          else
            none
      | _ => none :=
  rfl

/-- Combined step evaluation (`is_valid` + assumption-set update, `main.tex:389-392`): returns
`some Γ_n` when both the syntactic transformation and assumption constraints hold, and `none`
otherwise. -/
def evalStep (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) : Option (Finset (Formula α)) :=
  match r with
  | .assume =>
      match ruleInfo with
      | [] => some {target}
      | _ => none
  | .conjIntro =>
      match target, ruleInfo with
      | .conj φ ψ, [(f₁, A₁), (f₂, A₂)] =>
          if (f₁ == φ && f₂ == ψ) || (f₁ == ψ && f₂ == φ) then
            some (A₁ ∪ A₂)
          else
            none
      | _, _ => none
  | .conjElimLeft =>
      match ruleInfo with
      | [(.conj φ _, A)] => if φ == target then some A else none
      | _ => none
  | .conjElimRight =>
      match ruleInfo with
      | [(.conj _ ψ, A)] => if ψ == target then some A else none
      | _ => none
  | .disjIntroLeft =>
      match target, ruleInfo with
      | .disj _ φ, [(f, A)] => if f == φ then some A else none
      | _, _ => none
  | .disjIntroRight =>
      match target, ruleInfo with
      | .disj φ _, [(f, A)] => if f == φ then some A else none
      | _, _ => none
  | .disjElim =>
      match ruleInfo with
      | [r₀, r₁, r₂] =>
          (evalDisjElimTriple target r₀ r₁ r₂).or
            ((evalDisjElimTriple target r₀ r₂ r₁).or
              ((evalDisjElimTriple target r₁ r₀ r₂).or
                ((evalDisjElimTriple target r₁ r₂ r₀).or
                  ((evalDisjElimTriple target r₂ r₀ r₁).or
                    (evalDisjElimTriple target r₂ r₁ r₀)))))
      | _ => none
  | .impIntro =>
      match target, ruleInfo with
      | .imp φ ψ, [(f, A)] =>
          if f == ψ && decide (φ ∈ A) then some (A.erase φ) else none
      | _, _ => none
  | .impElim =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .imp φ ψ => f₁ == φ && ψ == target | _ => false
          let ok₂ := match f₁ with | .imp φ ψ => f₂ == φ && ψ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ∪ A₂) else none
      | _ => none
  | .negIntro =>
      match target, ruleInfo with
      | .neg φ, [(f₁, A₁), (f₂, A₂)] =>
          if ((f₂ == .neg f₁) || (f₁ == .neg f₂)) && decide (φ ∈ A₁ ∪ A₂) then
            some ((A₁ ∪ A₂).erase φ)
          else
            none
      | _, _ => none
  | .negElim =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          if ((f₂ == .neg f₁) || (f₁ == .neg f₂)) && decide (Formula.neg target ∈ A₁ ∪ A₂) then
            some ((A₁ ∪ A₂).erase (.neg target))
          else
            none
      | _ => none
  | .iffIntro =>
      match target, ruleInfo with
      | .iff φ ψ, [(f₁, A₁), (f₂, A₂)] =>
          if f₁ == ψ && f₂ == φ && decide (φ ∈ A₁) && decide (ψ ∈ A₂) then
            some (A₁.erase φ ∪ A₂.erase ψ)
          else if f₁ == φ && f₂ == ψ && decide (φ ∈ A₂) && decide (ψ ∈ A₁) then
            some (A₂.erase φ ∪ A₁.erase ψ)
          else
            none
      | _, _ => none
  | .iffElimLeft =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .iff φ ψ => f₁ == φ && ψ == target | _ => false
          let ok₂ := match f₁ with | .iff φ ψ => f₂ == φ && ψ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ∪ A₂) else none
      | _ => none
  | .iffElimRight =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .iff φ ψ => f₁ == ψ && φ == target | _ => false
          let ok₂ := match f₁ with | .iff φ ψ => f₂ == ψ && φ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ∪ A₂) else none
      | _ => none

@[simp]
theorem evalStep_assume (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .assume target ruleInfo =
      match ruleInfo with | [] => some {target} | _ => none := rfl

@[simp]
theorem evalStep_conjIntro (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .conjIntro target ruleInfo =
      match target, ruleInfo with
      | .conj φ ψ, [(f₁, A₁), (f₂, A₂)] =>
          if (f₁ == φ && f₂ == ψ) || (f₁ == ψ && f₂ == φ) then some (A₁ ∪ A₂) else none
      | _, _ => none := rfl

@[simp]
theorem evalStep_conjElimLeft (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .conjElimLeft target ruleInfo =
      match ruleInfo with
      | [(.conj φ _, A)] => if φ == target then some A else none
      | _ => none := rfl

@[simp]
theorem evalStep_conjElimRight (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .conjElimRight target ruleInfo =
      match ruleInfo with
      | [(.conj _ ψ, A)] => if ψ == target then some A else none
      | _ => none := rfl

@[simp]
theorem evalStep_disjIntroLeft (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .disjIntroLeft target ruleInfo =
      match target, ruleInfo with
      | .disj _ φ, [(f, A)] => if f == φ then some A else none
      | _, _ => none := rfl

@[simp]
theorem evalStep_disjIntroRight (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .disjIntroRight target ruleInfo =
      match target, ruleInfo with
      | .disj φ _, [(f, A)] => if f == φ then some A else none
      | _, _ => none := rfl

@[simp]
theorem evalStep_disjElim (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .disjElim target ruleInfo =
      match ruleInfo with
      | [r₀, r₁, r₂] =>
          (evalDisjElimTriple target r₀ r₁ r₂).or
            ((evalDisjElimTriple target r₀ r₂ r₁).or
              ((evalDisjElimTriple target r₁ r₀ r₂).or
                ((evalDisjElimTriple target r₁ r₂ r₀).or
                  ((evalDisjElimTriple target r₂ r₀ r₁).or
                    (evalDisjElimTriple target r₂ r₁ r₀)))))
      | _ => none := rfl

@[simp]
theorem evalStep_impIntro (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .impIntro target ruleInfo =
      match target, ruleInfo with
      | .imp φ ψ, [(f, A)] =>
          if f == ψ && decide (φ ∈ A) then some (A.erase φ) else none
      | _, _ => none := rfl

@[simp]
theorem evalStep_impElim (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .impElim target ruleInfo =
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .imp φ ψ => f₁ == φ && ψ == target | _ => false
          let ok₂ := match f₁ with | .imp φ ψ => f₂ == φ && ψ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ∪ A₂) else none
      | _ => none := rfl

@[simp]
theorem evalStep_negIntro (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .negIntro target ruleInfo =
      match target, ruleInfo with
      | .neg φ, [(f₁, A₁), (f₂, A₂)] =>
          if ((f₂ == .neg f₁) || (f₁ == .neg f₂)) && decide (φ ∈ A₁ ∪ A₂) then
            some ((A₁ ∪ A₂).erase φ)
          else
            none
      | _, _ => none := rfl

@[simp]
theorem evalStep_negElim (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .negElim target ruleInfo =
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          if ((f₂ == .neg f₁) || (f₁ == .neg f₂)) && decide (Formula.neg target ∈ A₁ ∪ A₂) then
            some ((A₁ ∪ A₂).erase (.neg target))
          else
            none
      | _ => none := rfl

@[simp]
theorem evalStep_iffIntro (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .iffIntro target ruleInfo =
      match target, ruleInfo with
      | .iff φ ψ, [(f₁, A₁), (f₂, A₂)] =>
          if f₁ == ψ && f₂ == φ && decide (φ ∈ A₁) && decide (ψ ∈ A₂) then
            some (A₁.erase φ ∪ A₂.erase ψ)
          else if f₁ == φ && f₂ == ψ && decide (φ ∈ A₂) && decide (ψ ∈ A₁) then
            some (A₂.erase φ ∪ A₁.erase ψ)
          else
            none
      | _, _ => none := rfl

@[simp]
theorem evalStep_iffElimLeft (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .iffElimLeft target ruleInfo =
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .iff φ ψ => f₁ == φ && ψ == target | _ => false
          let ok₂ := match f₁ with | .iff φ ψ => f₂ == φ && ψ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ∪ A₂) else none
      | _ => none := rfl

@[simp]
theorem evalStep_iffElimRight (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    evalStep .iffElimRight target ruleInfo =
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .iff φ ψ => f₁ == ψ && φ == target | _ => false
          let ok₂ := match f₁ with | .iff φ ψ => f₂ == ψ && φ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ∪ A₂) else none
      | _ => none := rfl

/-- Full Boolean step validity (`is_valid`, `main.tex:389, 587`). -/
def stepValid (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) : Bool :=
  (evalStep r target ruleInfo).isSome

theorem stepValid_def (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    stepValid r target ruleInfo = (evalStep r target ruleInfo).isSome :=
  rfl

/-- Assumption-constraint check (`verifyAssumptions`, `main.tex:758`) run in Phase 2 of
Algorithm 4 after `syntaxValid` has succeeded. -/
def assumptionValid (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) : Bool :=
  stepValid r target ruleInfo

/-- Deterministic assumption-set update (`Update assumptions(n)`, `main.tex:392, 589, 760`). -/
def nextAssumptions (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) : Finset (Formula α) :=
  (evalStep r target ruleInfo).getD ∅

theorem nextAssumptions_def (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × Finset (Formula α))) :
    nextAssumptions r target ruleInfo = (evalStep r target ruleInfo).getD ∅ :=
  rfl

private theorem option_or_isSome {β : Type*} (a b : Option β) :
    (a.or b).isSome = (a.isSome || b.isSome) := by
  cases a <;> rfl

private theorem triple_syntax_aux {target : Formula α}
    {d c₁ c₂ : Formula α × Finset (Formula α)}
    (h : (evalDisjElimTriple target d c₁ c₂).isSome = true) :
    disjElimSyntaxTriple target d.1 c₁.1 c₂.1 = true := by
  rcases d with ⟨fd, Ad⟩
  cases fd with
  | disj ψ φ =>
      simp only [evalDisjElimTriple] at h
      split_ifs at h with hc
      · simp only [Bool.and_eq_true] at hc
        simp [disjElimSyntaxTriple, hc.1.1]
      · cases h
  | _ =>
      simp [evalDisjElimTriple] at h

/-- Every valid step passes the purely syntactic check (`stepValid → syntaxValid`). -/
theorem syntaxValid_of_stepValid {r : NDRule} {target : Formula α}
    {ruleInfo : List (Formula α × Finset (Formula α))}
    (h : stepValid r target ruleInfo = true) :
    syntaxValid r target (ruleInfo.map Prod.fst) = true := by
  unfold stepValid evalStep at h
  cases r with
  | assume =>
      cases ruleInfo with
      | nil => rfl
      | cons _ _ => simp at h
  | conjIntro =>
      cases target with
      | conj φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · simp at h
          · simp at h
          · simp only at h
            split_ifs at h with hc
            · exact hc
            · cases h
          · simp at h
      | _ => simp at h
  | conjElimLeft =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
      · simp at h
      · cases f₁ with
        | conj φ ψ =>
            simp only at h
            split_ifs at h with hc
            · exact hc
            · cases h
        | _ => simp at h
      · simp at h
  | conjElimRight =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
      · simp at h
      · cases f₁ with
        | conj φ ψ =>
            simp only at h
            split_ifs at h with hc
            · exact hc
            · cases h
        | _ => simp at h
      · simp at h
  | disjIntroLeft =>
      cases target with
      | disj ψ φ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
          · simp at h
          · simp only at h
            split_ifs at h with hc
            · exact hc
            · cases h
          · simp at h
      | _ => simp at h
  | disjIntroRight =>
      cases target with
      | disj φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
          · simp at h
          · simp only at h
            split_ifs at h with hc
            · exact hc
            · cases h
          · simp at h
      | _ => simp at h
  | disjElim =>
      rcases ruleInfo with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, _ | _⟩⟩⟩
      · simp at h
      · simp at h
      · simp at h
      · simp only [option_or_isSome, Bool.or_eq_true] at h
        simp only [List.map_cons, List.map_nil, syntaxValid, Bool.or_eq_true]
        rcases h with h | h | h | h | h | h
        · exact Or.inl (Or.inl (triple_syntax_aux h))
        · rw [← disjElimSyntaxTriple_swap target r₀.1 r₁.1 r₂.1]
          exact Or.inl (Or.inl (triple_syntax_aux h))
        · exact Or.inl (Or.inr (triple_syntax_aux h))
        · rw [← disjElimSyntaxTriple_swap target r₁.1 r₀.1 r₂.1]
          exact Or.inl (Or.inr (triple_syntax_aux h))
        · exact Or.inr (triple_syntax_aux h)
        · rw [← disjElimSyntaxTriple_swap target r₂.1 r₀.1 r₁.1]
          exact Or.inr (triple_syntax_aux h)
      · simp at h
  | impIntro =>
      cases target with
      | imp φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
          · simp at h
          · simp only at h
            split_ifs at h with hc
            · simp only [Bool.and_eq_true] at hc
              exact hc.1
            · cases h
          · simp at h
      | _ => simp at h
  | impElim =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp at h
      · simp at h
      · simp only at h
        split_ifs at h with hc
        · exact hc
        · cases h
      · simp at h
  | negIntro =>
      cases target with
      | neg φ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · simp at h
          · simp at h
          · simp only at h
            split_ifs at h with hc
            · simp only [Bool.and_eq_true] at hc
              exact hc.1
            · cases h
          · simp at h
      | _ => simp at h
  | negElim =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp at h
      · simp at h
      · simp only at h
        split_ifs at h with hc
        · simp only [Bool.and_eq_true] at hc
          exact hc.1
        · cases h
      · simp at h
  | iffIntro =>
      cases target with
      | iff φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · simp at h
          · simp at h
          · simp only at h
            split_ifs at h with hc₁ hc₂
            · simp only [Bool.and_eq_true] at hc₁
              simp [syntaxValid, hc₁.1.1]
            · simp only [Bool.and_eq_true] at hc₂
              simp [syntaxValid, hc₂.1.1]
            · cases h
          · simp at h
      | _ => simp at h
  | iffElimLeft =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp at h
      · simp at h
      · simp only at h
        split_ifs at h with hc
        · exact hc
        · cases h
      · simp at h
  | iffElimRight =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp at h
      · simp at h
      · simp only at h
        split_ifs at h with hc
        · exact hc
        · cases h
      · simp at h

/-- Exact factorization of full step verification into syntactic verification followed by
assumption verification (`main.tex:314-318, 712-715, 738-761`). -/
theorem stepValid_eq_syntaxValid_and_assumptionValid
    (r : NDRule) (target : Formula α) (ruleInfo : List (Formula α × Finset (Formula α))) :
    stepValid r target ruleInfo =
      (syntaxValid r target (ruleInfo.map Prod.fst) && assumptionValid r target ruleInfo) := by
  cases h : stepValid r target ruleInfo
  · simp [assumptionValid, h]
  · simp [assumptionValid, h, syntaxValid_of_stepValid h]

/-- Local soundness of any validated hypergraph step: if every parent `(f_m, A_m)` in `ruleInfo`
is derivable in `\ND` (`NDDerivable A_m f_m`) and `evalStep r target ruleInfo = some Γ`, then
`NDDerivable Γ target`. -/
theorem ndDerivable_of_evalStep_eq_some {r : NDRule} {target : Formula α}
    {ruleInfo : List (Formula α × Finset (Formula α))} {Γ : Finset (Formula α)}
    (hEval : evalStep r target ruleInfo = some Γ)
    (hParents : ∀ x ∈ ruleInfo, NDDerivable x.2 x.1) :
    NDDerivable Γ target := by
  cases r with
  | assume =>
      cases ruleInfo with
      | nil =>
          simp only [evalStep, Option.some.injEq] at hEval
          subst hEval
          exact ⟨NDProof.assume target⟩
      | cons _ _ =>
          simp [evalStep] at hEval
  | conjIntro =>
      cases target with
      | conj φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · simp [evalStep] at hEval
          · simp [evalStep] at hEval
          · simp only [evalStep] at hEval
            split_ifs at hEval with hCond
            simp only [Option.some.injEq] at hEval
            subst hEval
            rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
            rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨NDProof.conjIntro d₁ d₂⟩
            · rw [Finset.union_comm]
              exact ⟨NDProof.conjIntro d₂ d₁⟩
          · simp [evalStep] at hEval
      | _ =>
          simp [evalStep] at hEval
  | conjElimLeft =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
      · simp [evalStep] at hEval
      · cases f₁ with
        | conj φ ψ =>
            simp only [evalStep, beq_iff_eq] at hEval
            split_ifs at hEval with hEq
            simp only [Option.some.injEq] at hEval
            subst hEq
            subst hEval
            rcases hParents (.conj φ ψ, A₁) (List.mem_cons_self ..) with ⟨d⟩
            exact ⟨NDProof.conjElimLeft d⟩
        | _ =>
            simp [evalStep] at hEval
      · simp [evalStep] at hEval
  | conjElimRight =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
      · simp [evalStep] at hEval
      · cases f₁ with
        | conj φ ψ =>
            simp only [evalStep, beq_iff_eq] at hEval
            split_ifs at hEval with hEq
            simp only [Option.some.injEq] at hEval
            subst hEq
            subst hEval
            rcases hParents (.conj φ ψ, A₁) (List.mem_cons_self ..) with ⟨d⟩
            exact ⟨NDProof.conjElimRight d⟩
        | _ =>
            simp [evalStep] at hEval
      · simp [evalStep] at hEval
  | disjIntroLeft =>
      cases target with
      | disj ψ φ =>
          rcases ruleInfo with _ | ⟨⟨f, A⟩, _ | _⟩
          · simp [evalStep] at hEval
          · simp only [evalStep, beq_iff_eq] at hEval
            split_ifs at hEval with hEq
            simp only [Option.some.injEq] at hEval
            subst hEq
            subst hEval
            rcases hParents (f, A) (List.mem_cons_self ..) with ⟨d⟩
            exact ⟨NDProof.disjIntroLeft ψ d⟩
          · simp [evalStep] at hEval
      | _ =>
          simp [evalStep] at hEval
  | disjIntroRight =>
      cases target with
      | disj φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f, A⟩, _ | _⟩
          · simp [evalStep] at hEval
          · simp only [evalStep, beq_iff_eq] at hEval
            split_ifs at hEval with hEq
            simp only [Option.some.injEq] at hEval
            subst hEq
            subst hEval
            rcases hParents (f, A) (List.mem_cons_self ..) with ⟨d⟩
            exact ⟨NDProof.disjIntroRight ψ d⟩
          · simp [evalStep] at hEval
      | _ =>
          simp [evalStep] at hEval
  | disjElim =>
      rcases ruleInfo with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, _ | _⟩⟩⟩
      · simp [evalStep] at hEval
      · simp [evalStep] at hEval
      · simp [evalStep] at hEval
      · have hTriple : ∀ (d c₁ c₂ : Formula α × Finset (Formula α)),
            NDDerivable d.2 d.1 → NDDerivable c₁.2 c₁.1 → NDDerivable c₂.2 c₂.1 →
            evalDisjElimTriple target d c₁ c₂ = some Γ → NDDerivable Γ target := by
          rintro ⟨fd, Ad⟩ ⟨f₁, A₁⟩ ⟨f₂, A₂⟩ ⟨dd⟩ ⟨dc₁⟩ ⟨dc₂⟩ hT
          cases fd with
          | disj ψ φ =>
              simp only [evalDisjElimTriple, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hT
              split_ifs at hT with hc
              simp only [Option.some.injEq] at hT
              rcases hc with ⟨⟨⟨rfl, rfl⟩, hψ⟩, hφ⟩
              subst hT
              exact ⟨NDProof.disjElim dd dc₁ dc₂ hψ hφ⟩
          | _ =>
              simp [evalDisjElimTriple] at hT
        have hp₀ := hParents r₀ (List.mem_cons_self ..)
        have hp₁ := hParents r₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hp₂ := hParents r₂
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simp only [evalStep] at hEval
        cases h012 : evalDisjElimTriple target r₀ r₁ r₂
        · rw [h012, Option.none_or] at hEval
          cases h021 : evalDisjElimTriple target r₀ r₂ r₁
          · rw [h021, Option.none_or] at hEval
            cases h102 : evalDisjElimTriple target r₁ r₀ r₂
            · rw [h102, Option.none_or] at hEval
              cases h120 : evalDisjElimTriple target r₁ r₂ r₀
              · rw [h120, Option.none_or] at hEval
                cases h201 : evalDisjElimTriple target r₂ r₀ r₁
                · rw [h201, Option.none_or] at hEval
                  exact hTriple r₂ r₁ r₀ hp₂ hp₁ hp₀ hEval
                · rw [h201, Option.some_or] at hEval
                  exact hTriple r₂ r₀ r₁ hp₂ hp₀ hp₁ (h201.trans hEval)
              · rw [h120, Option.some_or] at hEval
                exact hTriple r₁ r₂ r₀ hp₁ hp₂ hp₀ (h120.trans hEval)
            · rw [h102, Option.some_or] at hEval
              exact hTriple r₁ r₀ r₂ hp₁ hp₀ hp₂ (h102.trans hEval)
          · rw [h021, Option.some_or] at hEval
            exact hTriple r₀ r₂ r₁ hp₀ hp₂ hp₁ (h021.trans hEval)
        · rw [h012, Option.some_or] at hEval
          exact hTriple r₀ r₁ r₂ hp₀ hp₁ hp₂ (h012.trans hEval)
      · simp [evalStep] at hEval
  | impIntro =>
      cases target with
      | imp φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f, A⟩, _ | _⟩
          · simp [evalStep] at hEval
          · simp only [evalStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEval
            split_ifs at hEval with hc
            simp only [Option.some.injEq] at hEval
            rcases hc with ⟨hEq, hφA⟩
            subst hEq
            subst hEval
            rcases hParents (f, A) (List.mem_cons_self ..) with ⟨d⟩
            exact ⟨NDProof.impIntro d hφA⟩
          · simp [evalStep] at hEval
      | _ =>
          simp [evalStep] at hEval
  | impElim =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp [evalStep] at hEval
      · simp [evalStep] at hEval
      · rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
        rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
        simp only [evalStep] at hEval
        split_ifs at hEval with hc
        simp only [Option.some.injEq] at hEval
        subst hEval
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc₁ | hc₂
        · cases f₂ with
          | imp φ ψ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc₁
              rcases hc₁ with ⟨rfl, rfl⟩
              exact ⟨NDProof.impElim d₁ d₂⟩
          | _ => cases hc₁
        · cases f₁ with
          | imp φ ψ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc₂
              rcases hc₂ with ⟨rfl, rfl⟩
              rw [Finset.union_comm]
              exact ⟨NDProof.impElim d₂ d₁⟩
          | _ => cases hc₂
      · simp [evalStep] at hEval
  | negIntro =>
      cases target with
      | neg φ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · simp [evalStep] at hEval
          · simp [evalStep] at hEval
          · rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
            rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
            simp only [evalStep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hEval
            split_ifs at hEval with hc
            simp only [Option.some.injEq] at hEval
            subst hEval
            rcases hc with ⟨rfl | rfl, hφ⟩
            · exact ⟨NDProof.negIntro d₁ d₂ hφ⟩
            · rw [Finset.union_comm]
              exact ⟨NDProof.negIntro d₂ d₁ (by simpa [Finset.union_comm] using hφ)⟩
          · simp [evalStep] at hEval
      | _ =>
          simp [evalStep] at hEval
  | negElim =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp [evalStep] at hEval
      · simp [evalStep] at hEval
      · rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
        rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
        simp only [evalStep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hEval
        split_ifs at hEval with hc
        simp only [Option.some.injEq] at hEval
        subst hEval
        rcases hc with ⟨rfl | rfl, hnφ⟩
        · exact ⟨NDProof.negElim d₁ d₂ hnφ⟩
        · rw [Finset.union_comm]
          exact ⟨NDProof.negElim d₂ d₁ (by simpa [Finset.union_comm] using hnφ)⟩
      · simp [evalStep] at hEval
  | iffIntro =>
      cases target with
      | iff φ ψ =>
          rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · simp [evalStep] at hEval
          · simp [evalStep] at hEval
          · rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
            rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
            simp only [evalStep] at hEval
            split_ifs at hEval with hc₁ hc₂
            · simp only [Option.some.injEq] at hEval
              subst hEval
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc₁
              rcases hc₁ with ⟨⟨⟨rfl, rfl⟩, hφ₁⟩, hψ₂⟩
              exact ⟨NDProof.iffIntro d₁ d₂ hφ₁ hψ₂⟩
            · simp only [Option.some.injEq] at hEval
              subst hEval
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc₂
              rcases hc₂ with ⟨⟨⟨rfl, rfl⟩, hφ₂⟩, hψ₁⟩
              exact ⟨NDProof.iffIntro d₂ d₁ hφ₂ hψ₁⟩
          · simp [evalStep] at hEval
      | _ =>
          simp [evalStep] at hEval
  | iffElimLeft =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp [evalStep] at hEval
      · simp [evalStep] at hEval
      · rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
        rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
        simp only [evalStep] at hEval
        split_ifs at hEval with hc
        simp only [Option.some.injEq] at hEval
        subst hEval
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc₁ | hc₂
        · cases f₂ with
          | iff φ ψ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc₁
              rcases hc₁ with ⟨rfl, rfl⟩
              exact ⟨NDProof.iffElimLeft d₁ d₂⟩
          | _ => cases hc₁
        · cases f₁ with
          | iff φ ψ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc₂
              rcases hc₂ with ⟨rfl, rfl⟩
              rw [Finset.union_comm]
              exact ⟨NDProof.iffElimLeft d₂ d₁⟩
          | _ => cases hc₂
      · simp [evalStep] at hEval
  | iffElimRight =>
      rcases ruleInfo with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · simp [evalStep] at hEval
      · simp [evalStep] at hEval
      · rcases hParents (f₁, A₁) (List.mem_cons_self ..) with ⟨d₁⟩
        rcases hParents (f₂, A₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨d₂⟩
        simp only [evalStep] at hEval
        split_ifs at hEval with hc
        simp only [Option.some.injEq] at hEval
        subst hEval
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc₁ | hc₂
        · cases f₂ with
          | iff φ ψ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc₁
              rcases hc₁ with ⟨rfl, rfl⟩
              exact ⟨NDProof.iffElimRight d₁ d₂⟩
          | _ => cases hc₁
        · cases f₁ with
          | iff φ ψ =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc₂
              rcases hc₂ with ⟨rfl, rfl⟩
              rw [Finset.union_comm]
              exact ⟨NDProof.iffElimRight d₂ d₁⟩
          | _ => cases hc₂
      · simp [evalStep] at hEval

end StepChecks

/-! ### Equation (1) Topological Layering & Topological Partial Ordering (`main.tex:350-371`) -/

section Layering

/-- Maximum of a finite list of natural numbers (`0` on the empty list). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

@[simp]
theorem listMax_nil : listMax [] = 0 := rfl

@[simp]
theorem listMax_cons (x : ℕ) (xs : List ℕ) : listMax (x :: xs) = max x (listMax xs) := rfl

theorem le_listMax_of_mem {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left x (listMax ys)
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right y (listMax ys))

theorem listMax_map_eq_sup {β : Type*} [DecidableEq β] (l : List β) (f : β → ℕ) :
    listMax (l.map f) = l.toFinset.sup f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp [List.map_cons, listMax_cons, List.toFinset_cons, Finset.sup_insert, ih]

/-- Local recursion step for Equation (1) (`main.tex:364-369`). -/
def layerStep (p : ProofGraph α V) (u : V) (rec : ∀ y, p.EdgeRel y u → ℕ) : ℕ :=
  if p.just u == .assume then
    0
  else
    1 + listMax ((p.parents u).attach.map (fun m => rec m.1 m.2))

/-- Equation (1) (`main.tex:362-370`): inductive layer assignment `L(n)` on an acyclic proof graph.
`L(n) = 0` if `n` is an assumption (`just(n) = A`), and `1 + max_{m ∈ P(n)} L(m)` otherwise. -/
def layer (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (n : V) : ℕ :=
  WellFounded.fix hAcyc (layerStep p) n

/-- List-form unfolding equation for `ProofGraph.layer`. -/
theorem layer_eq_listMax (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (n : V) :
    p.layer hAcyc n =
      if p.just n == .assume then
        0
      else
        1 + listMax ((p.parents n).map (p.layer hAcyc)) := by
  have hFix : WellFounded.fix hAcyc (layerStep p) n =
      layerStep p n (fun y _ => WellFounded.fix hAcyc (layerStep p) y) :=
    WellFounded.fix_eq hAcyc (layerStep p) n
  change p.layer hAcyc n = _
  unfold layer
  rw [hFix]
  unfold layerStep
  split_ifs with hAssm
  · rfl
  · congr 2
    simp

/-- Finset-form unfolding equation for `ProofGraph.layer` on `n : V`, matching
Equation (1) (`1 + max_{m ∈ P(n)} L(m)`, `main.tex:364-369`). -/
theorem layer_eq [DecidableEq V] (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (n : V) :
    p.layer hAcyc n =
      if p.just n == .assume then
        0
      else
        1 + (p.parentSet n).sup (p.layer hAcyc) := by
  rw [p.layer_eq_listMax hAcyc n, listMax_map_eq_sup]
  rfl

/-- Every assumption node lies on Layer `0` (`main.tex:366, 449`). -/
@[simp]
theorem layer_of_assume (p : ProofGraph α V) (hAcyc : p.IsAcyclic) {n : V}
    (hAssm : p.just n = .assume) :
    p.layer hAcyc n = 0 := by
  rw [p.layer_eq_listMax hAcyc n]
  simp [hAssm]

/-- Strict parent-before-child layer inequality (`main.tex:449-451`): for every non-assumption
node `n` and every parent `m ∈ p.parents n`, `L(m) < L(n)`. -/
theorem layer_lt_of_mem_parents (p : ProofGraph α V) (hAcyc : p.IsAcyclic) {m n : V}
    (hNotAssm : p.just n ≠ .assume) (hm : m ∈ p.parents n) :
    p.layer hAcyc m < p.layer hAcyc n := by
  rw [p.layer_eq_listMax hAcyc n]
  have hBeq : (p.just n == .assume) = false := beq_false_of_ne hNotAssm
  rw [hBeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hle : p.layer hAcyc m ≤ listMax ((p.parents n).map (p.layer hAcyc)) :=
    le_listMax_of_mem (List.mem_map_of_mem hm)
  omega

/-- Intra-layer independence (`main.tex:488-490`): when assumption nodes have no parents, no node
on layer `k` can be a parent of another node on the same layer `k`. -/
theorem not_mem_parents_of_same_layer (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = [])
    {m n : V} (hn : n ∈ p.nodeList) (hSame : p.layer hAcyc m = p.layer hAcyc n) :
    m ∉ p.parents n := by
  intro hm
  by_cases hAssm : p.just n = .assume
  · rw [hAssmArity n hn hAssm] at hm
    cases hm
  · have hlt := p.layer_lt_of_mem_parents hAcyc hAssm hm
    omega

/-- Topological partial ordering `u ≼ v` induced by `layer` (`main.tex:352-357`): `u = v` or
`u` appears in a strictly earlier layer than `v`. -/
def LayerLe (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (u v : V) : Prop :=
  u = v ∨ p.layer hAcyc u < p.layer hAcyc v

theorem layerLe_refl (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (u : V) :
    p.LayerLe hAcyc u u :=
  Or.inl rfl

theorem layerLe_trans (p : ProofGraph α V) (hAcyc : p.IsAcyclic) {u v w : V}
    (huv : p.LayerLe hAcyc u v) (hvw : p.LayerLe hAcyc v w) :
    p.LayerLe hAcyc u w := by
  rcases huv with rfl | hlt₁
  · exact hvw
  · rcases hvw with rfl | hlt₂
    · exact Or.inr hlt₁
    · exact Or.inr (Nat.lt_trans hlt₁ hlt₂)

theorem layerLe_antisymm (p : ProofGraph α V) (hAcyc : p.IsAcyclic) {u v : V}
    (huv : p.LayerLe hAcyc u v) (hvu : p.LayerLe hAcyc v u) :
    u = v := by
  rcases huv with rfl | hlt₁
  · rfl
  · rcases hvu with rfl | hlt₂
    · rfl
    · omega

/-- Every incoming parent appears before its target node in the topological partial order
`LayerLe` whenever assumption nodes have 0 parents (`main.tex:353-355`). -/
theorem layerLe_of_mem_parents (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = [])
    {m n : V} (hn : n ∈ p.nodeList) (hm : m ∈ p.parents n) :
    p.LayerLe hAcyc m n := by
  have hNotAssm : p.just n ≠ .assume := by
    intro hA
    rw [hAssmArity n hn hA] at hm
    cases hm
  exact Or.inr (p.layer_lt_of_mem_parents hAcyc hNotAssm hm)

/-- Computable duplicate-free list of nodes on layer `k` (`layerNodes`, `main.tex:383-385`). -/
def layerNodesList (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (k : ℕ) : List V :=
  p.nodeList.filter (fun n => p.layer hAcyc n == k)

theorem layerNodesList_def (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (k : ℕ) :
    p.layerNodesList hAcyc k = p.nodeList.filter (fun n => p.layer hAcyc n == k) :=
  rfl

/-- Finite set of nodes in `p.nodes` belonging to layer `k`. -/
def nodesAtLayer [DecidableEq V] (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (k : ℕ) : Finset V :=
  (p.layerNodesList hAcyc k).toFinset

@[simp]
theorem mem_layerNodesList_iff (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (k : ℕ) (n : V) :
    n ∈ p.layerNodesList hAcyc k ↔ n ∈ p.nodeList ∧ p.layer hAcyc n = k := by
  simp [layerNodesList]

@[simp]
theorem mem_nodesAtLayer_iff [DecidableEq V] (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (k : ℕ) (n : V) :
    n ∈ p.nodesAtLayer hAcyc k ↔ n ∈ p.nodeList ∧ p.layer hAcyc n = k := by
  simp [nodesAtLayer]

theorem layerNodesList_nodup (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (k : ℕ) :
    (p.layerNodesList hAcyc k).Nodup :=
  p.nodeList_nodup.filter _

/-- Number of layers `numLayers` needed to cover `p.nodeList` (`0` if `p.nodeList = []`, else
`1 + max_{n ∈ p.nodeList} L(n)`). -/
def numLayers (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : ℕ :=
  if p.nodeList.isEmpty then 0 else 1 + listMax (p.nodeList.map (p.layer hAcyc))

theorem numLayers_def (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    p.numLayers hAcyc =
      if p.nodeList.isEmpty then 0 else 1 + listMax (p.nodeList.map (p.layer hAcyc)) :=
  rfl

theorem layer_lt_numLayers (p : ProofGraph α V) (hAcyc : p.IsAcyclic) {n : V}
    (hn : n ∈ p.nodeList) :
    p.layer hAcyc n < p.numLayers hAcyc := by
  unfold numLayers
  have hne : p.nodeList.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hn)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hle : p.layer hAcyc n ≤ listMax (p.nodeList.map (p.layer hAcyc)) :=
    le_listMax_of_mem (List.mem_map_of_mem hn)
  omega

/-- Computable `layerMap` partitioning `p.nodeList` into ordered layers `0, 1, ..., numLayers - 1`
(`main.tex:383, 578, 623, 748`). -/
def layerMap (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : List (List V) :=
  (List.range (p.numLayers hAcyc)).map (p.layerNodesList hAcyc)

theorem layerMap_def (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    p.layerMap hAcyc = (List.range (p.numLayers hAcyc)).map (p.layerNodesList hAcyc) :=
  rfl

end Layering

end ProofGraph

end

end Papers.arxiv_2311_10440
