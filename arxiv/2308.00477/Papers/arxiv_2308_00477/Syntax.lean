module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Syntax and Semantics of Two-Level Chromatic Hypergraph Logic `2CH`

This module formalizes the general syntax and semantics of `2CH` in Section 2 of Éric Goubault,
Roman Kniazev, and Jérémy Ledent, *A many-sorted epistemic logic for chromatic hypergraphs*
(`arXiv:2308.00477v1`), on canonical `Mathlib` carriers under standard Lean axioms:
1. **Syntax of `2CH` (Section 2.1)**: mutual inductive types `AgentFormula` and `WorldFormula`,
   derived propositional connectives, dual universal modalities `AgentFormula.boxWorld`
   ($\mathsf{K}_a$) and `WorldFormula.forallAgent` ($\mathsf{A}_a$), and presence formula
   `WorldFormula.alive`.
2. **Chromatic hypergraphs and semantics of `2CH` (Section 2.2)**: `ChromaticHypergraph`,
   `IsAlive`, `IsDead`, `MemView`, `TotalVertex`, `edgeVertices`, `toHypergraph`,
   `ChromaticHypergraphModel`, mutual satisfaction relations `satisfiesAgent` ($\models_a$) and
   `satisfiesWorld` ($\models_e$), model validity, and global validity.
3. **Safe and unsafe knowledge (Section 2.4)**: `WorldFormula.safeKnowledge`
   ($K_a^{\mathrm{safe}} \Phi := \mathsf{E}_a \mathsf{K}_a \Phi$) and `WorldFormula.unsafeKnowledge`
   ($K_a^{\mathrm{unsafe}} \Phi := \mathsf{A}_a \mathsf{K}_a \Phi$), dead-agent behavior, and
   alive-agent equivalence.

## Main declarations
- `Papers.arxiv_2308_00477.AgentFormula`, `WorldFormula`
- `Papers.arxiv_2308_00477.ChromaticHypergraph`, `ChromaticHypergraphModel`
- `Papers.arxiv_2308_00477.ChromaticHypergraphModel.satisfiesAgent`,
  `ChromaticHypergraphModel.satisfiesWorld`
- `Papers.arxiv_2308_00477.WorldFormula.safeKnowledge`, `WorldFormula.unsafeKnowledge`

## Source correspondence
- Section 2.1, Definition 5 ↔ `AgentFormula`, `WorldFormula`, `AgentFormula.boxWorld`,
  `WorldFormula.forallAgent`
- Section 2.2, Definition 6 (`arxiv.tex:461–469`) ↔ `ChromaticHypergraph`
- Section 2.2, Definition 9 (`arxiv.tex:526–528`) ↔ `ChromaticHypergraphModel`,
  `ChromaticHypergraphModel.satisfiesAgent`, `ChromaticHypergraphModel.satisfiesWorld`
- Section 2.4 (`arxiv.tex:604–618`) ↔ `WorldFormula.safeKnowledge`,
  `WorldFormula.unsafeKnowledge`,
  `ChromaticHypergraphModel.not_satisfiesWorld_safeKnowledge_of_isDead`,
  `ChromaticHypergraphModel.satisfiesWorld_unsafeKnowledge_of_isDead`,
  `ChromaticHypergraphModel.satisfiesWorld_safeKnowledge_iff_unsafeKnowledge_of_isAlive`

## Formalization Notes
- Definition 5 (`arxiv.tex:414–437`) omits primitive $\bot$/$\top$ from the base grammar and
  Example 10 (`arxiv.tex:568`) notes that $\mathrm{AP}_\ast \neq \varnothing$ is assumed when
  defining $\top := p \lor \neg p$; however, `ax_nonemptiness` (`arxiv.tex:670`) uses $\top$ and
  Corollary 26 (`arxiv.tex:890–892`) takes $\mathrm{AP}_a = \varnothing$. We include primitive
  `.bot` in `AgentFormula` and `WorldFormula` (with `top := .neg .bot`) so `alive a` and
  `ax_nonemptiness` remain well-formed even when `Ap a` or `ApE` is empty, while remaining
  equivalent to $p \land \neg p$ whenever atomic proposition types are nonempty
  (`satisfiesAgent_bot_iff_var_conj_neg`, `satisfiesWorld_bot_iff_var_conj_neg`).
-/

public section

namespace Papers.arxiv_2308_00477

universe u v w₁ w₂

/-! ### Section 2.1: Syntax of Two-Level Chromatic Hypergraph Logic `2CH` -/

mutual
/-- Agent formulas of sort `a ∈ A` in the two-level chromatic hypergraph logic `2CH`. -/
inductive AgentFormula (A : Type u) (Ap : A → Type w₁) (ApE : Type w₂) :
    A → Type (max u w₁ w₂) where
  | var {a : A} (p : Ap a) : AgentFormula A Ap ApE a
  | bot {a : A} : AgentFormula A Ap ApE a
  | neg {a : A} (φ : AgentFormula A Ap ApE a) : AgentFormula A Ap ApE a
  | conj {a : A} (φ ψ : AgentFormula A Ap ApE a) : AgentFormula A Ap ApE a
  | diaWorld (a : A) (Φ : WorldFormula A Ap ApE) : AgentFormula A Ap ApE a

/-- World (environment) formulas in the two-level chromatic hypergraph logic `2CH`. -/
inductive WorldFormula (A : Type u) (Ap : A → Type w₁) (ApE : Type w₂) :
    Type (max u w₁ w₂) where
  | var (p : ApE) : WorldFormula A Ap ApE
  | bot : WorldFormula A Ap ApE
  | neg (Φ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE
  | conj (Φ Ψ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE
  | existsAgent (a : A) (φ : AgentFormula A Ap ApE a) : WorldFormula A Ap ApE
end

namespace AgentFormula

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}

/-- Truth constant $\mathsf{true} := \neg \bot$ for agent formulas of sort `a`. -/
def top : AgentFormula A Ap ApE a := .neg .bot

/-- Disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$ for agent formulas. -/
def disj (φ ψ : AgentFormula A Ap ApE a) : AgentFormula A Ap ApE a := .neg (.conj φ.neg ψ.neg)

/-- Implication $\varphi \Rightarrow \psi := \neg(\varphi \land \neg \psi)$ for agent formulas. -/
def imp (φ ψ : AgentFormula A Ap ApE a) : AgentFormula A Ap ApE a := .neg (.conj φ ψ.neg)

/-- Bi-implication $\varphi \Leftrightarrow \psi$ for agent formulas. -/
def biImp (φ ψ : AgentFormula A Ap ApE a) : AgentFormula A Ap ApE a :=
  .conj (φ.imp ψ) (ψ.imp φ)

/-- Finite conjunction of a list of agent formulas of sort `a`. -/
def conjList : List (AgentFormula A Ap ApE a) → AgentFormula A Ap ApE a
  | [] => .top
  | φ :: φs => .conj φ (conjList φs)

/-- Finite disjunction of a list of agent formulas of sort `a`. -/
def disjList : List (AgentFormula A Ap ApE a) → AgentFormula A Ap ApE a
  | [] => .bot
  | φ :: φs => .disj φ (disjList φs)

/-- The universal world modality $\mathsf{K}_a \Phi := \neg \widehat{\mathsf{K}}_a \neg \Phi$. -/
def boxWorld (a : A) (Φ : WorldFormula A Ap ApE) : AgentFormula A Ap ApE a :=
  (AgentFormula.diaWorld a Φ.neg).neg

lemma top_def : (top : AgentFormula A Ap ApE a) = .neg .bot := top.eq_def
lemma disj_def (φ ψ : AgentFormula A Ap ApE a) :
    φ.disj ψ = .neg (.conj φ.neg ψ.neg) := disj.eq_def φ ψ
lemma imp_def (φ ψ : AgentFormula A Ap ApE a) :
    φ.imp ψ = .neg (.conj φ ψ.neg) := imp.eq_def φ ψ
lemma biImp_def (φ ψ : AgentFormula A Ap ApE a) :
    φ.biImp ψ = .conj (φ.imp ψ) (ψ.imp φ) := biImp.eq_def φ ψ

@[simp, grind =] theorem conjList_nil : (conjList [] : AgentFormula A Ap ApE a) = .top :=
  conjList.eq_1
@[simp, grind =] theorem conjList_cons (φ : AgentFormula A Ap ApE a)
    (φs : List (AgentFormula A Ap ApE a)) :
    conjList (φ :: φs) = .conj φ (conjList φs) := conjList.eq_2 φ φs

@[simp, grind =] theorem disjList_nil : (disjList [] : AgentFormula A Ap ApE a) = .bot :=
  disjList.eq_1
@[simp, grind =] theorem disjList_cons (φ : AgentFormula A Ap ApE a)
    (φs : List (AgentFormula A Ap ApE a)) :
    disjList (φ :: φs) = .disj φ (disjList φs) := disjList.eq_2 φ φs

lemma boxWorld_def (a : A) (Φ : WorldFormula A Ap ApE) :
    boxWorld a Φ = (AgentFormula.diaWorld a Φ.neg).neg := boxWorld.eq_def a Φ

end AgentFormula

namespace WorldFormula

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Truth constant $\mathsf{true} := \neg \bot$ for world formulas. -/
def top : WorldFormula A Ap ApE := .neg .bot

/-- Disjunction $\Phi \lor \Psi := \neg(\neg \Phi \land \neg \Psi)$ for world formulas. -/
def disj (Φ Ψ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE := .neg (.conj Φ.neg Ψ.neg)

/-- Implication $\Phi \Rightarrow \Psi := \neg(\Phi \land \neg \Psi)$ for world formulas. -/
def imp (Φ Ψ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE := .neg (.conj Φ Ψ.neg)

/-- Bi-implication $\Phi \Leftrightarrow \Psi$ for world formulas. -/
def biImp (Φ Ψ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE := .conj (Φ.imp Ψ) (Ψ.imp Φ)

/-- Finite conjunction of a list of world formulas. -/
def conjList : List (WorldFormula A Ap ApE) → WorldFormula A Ap ApE
  | [] => .top
  | Φ :: Φs => .conj Φ (conjList Φs)

/-- Finite disjunction of a list of world formulas. -/
def disjList : List (WorldFormula A Ap ApE) → WorldFormula A Ap ApE
  | [] => .bot
  | Φ :: Φs => .disj Φ (disjList Φs)

/-- The universal agent modality $\mathsf{A}_a \varphi_a := \neg \mathsf{E}_a \neg \varphi_a$. -/
def forallAgent (a : A) (φ : AgentFormula A Ap ApE a) : WorldFormula A Ap ApE :=
  (WorldFormula.existsAgent a φ.neg).neg

/-- World formula expressing that agent $a$ is alive: $\mathsf{alive}(a) := \mathsf{E}_a \top$. -/
def alive (a : A) : WorldFormula A Ap ApE := WorldFormula.existsAgent a AgentFormula.top

/-- Safe knowledge on worlds: $K_a^{\mathrm{safe}} \Phi := \mathsf{E}_a \mathsf{K}_a \Phi$. -/
def safeKnowledge (a : A) (Φ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE :=
  .existsAgent a (.boxWorld a Φ)

/-- Unsafe knowledge on worlds: $K_a^{\mathrm{unsafe}} \Phi := \mathsf{A}_a \mathsf{K}_a \Phi$. -/
def unsafeKnowledge (a : A) (Φ : WorldFormula A Ap ApE) : WorldFormula A Ap ApE :=
  .forallAgent a (.boxWorld a Φ)

lemma top_def : (top : WorldFormula A Ap ApE) = .neg .bot := top.eq_def
lemma disj_def (Φ Ψ : WorldFormula A Ap ApE) :
    Φ.disj Ψ = .neg (.conj Φ.neg Ψ.neg) := disj.eq_def Φ Ψ
lemma imp_def (Φ Ψ : WorldFormula A Ap ApE) :
    Φ.imp Ψ = .neg (.conj Φ Ψ.neg) := imp.eq_def Φ Ψ
lemma biImp_def (Φ Ψ : WorldFormula A Ap ApE) :
    Φ.biImp Ψ = .conj (Φ.imp Ψ) (Ψ.imp Φ) := biImp.eq_def Φ Ψ

@[simp, grind =] theorem conjList_nil : (conjList [] : WorldFormula A Ap ApE) = .top :=
  conjList.eq_1
@[simp, grind =] theorem conjList_cons (Φ : WorldFormula A Ap ApE)
    (Φs : List (WorldFormula A Ap ApE)) :
    conjList (Φ :: Φs) = .conj Φ (conjList Φs) := conjList.eq_2 Φ Φs

@[simp, grind =] theorem disjList_nil : (disjList [] : WorldFormula A Ap ApE) = .bot :=
  disjList.eq_1
@[simp, grind =] theorem disjList_cons (Φ : WorldFormula A Ap ApE)
    (Φs : List (WorldFormula A Ap ApE)) :
    disjList (Φ :: Φs) = .disj Φ (disjList Φs) := disjList.eq_2 Φ Φs

lemma forallAgent_def (a : A) (φ : AgentFormula A Ap ApE a) :
    forallAgent a φ = (WorldFormula.existsAgent a φ.neg).neg := forallAgent.eq_def a φ

lemma alive_def (a : A) :
    (alive a : WorldFormula A Ap ApE) = WorldFormula.existsAgent a AgentFormula.top :=
  alive.eq_def a

lemma safeKnowledge_def (a : A) (Φ : WorldFormula A Ap ApE) :
    safeKnowledge a Φ = .existsAgent a (.boxWorld a Φ) := safeKnowledge.eq_def a Φ

lemma unsafeKnowledge_def (a : A) (Φ : WorldFormula A Ap ApE) :
    unsafeKnowledge a Φ = .forallAgent a (.boxWorld a Φ) := unsafeKnowledge.eq_def a Φ

end WorldFormula

/-! ### Section 2.2: Chromatic Hypergraphs, Models, and Satisfaction -/

/-- A chromatic hypergraph over agent type `A` consists of a type `Edge` of hyperedges (worlds),
a family `View a` of views (vertices of color `a`) for each agent `a : A`, and a surjective
partial projection `proj a : Edge → Option (View a)` such that every hyperedge has at least one
alive agent. -/
structure ChromaticHypergraph (A : Type u) : Type (max u (v + 1)) where
  /-- The type of hyperedges (worlds). -/
  Edge : Type v
  /-- For each agent `a`, the type of views (vertices of color `a`). -/
  View : A → Type v
  /-- Partial projection assigning to each hyperedge `e` the optional view of agent `a`. -/
  proj : ∀ a : A, Edge → Option (View a)
  /-- Surjectivity: every view of agent `a` belongs to at least one hyperedge. -/
  proj_surj : ∀ (a : A) (v : View a), ∃ e : Edge, proj a e = some v
  /-- Non-emptiness: every hyperedge has at least one alive agent. -/
  exists_proj_isSome : ∀ e : Edge, ∃ a : A, (proj a e).isSome

namespace ChromaticHypergraph

variable {A : Type u} (H : ChromaticHypergraph.{u, v} A)

/-- Agent `a` is alive in world `e` when `proj a e` is defined. -/
def IsAlive (a : A) (e : H.Edge) : Prop := (H.proj a e).isSome

/-- Agent `a` is dead in world `e` when `proj a e = none`. -/
def IsDead (a : A) (e : H.Edge) : Prop := H.proj a e = none

/-- View `v : H.View a` belongs to hyperedge `e` ($v \in_a e$) when `proj a e = some v`. -/
def MemView (a : A) (v : H.View a) (e : H.Edge) : Prop := H.proj a e = some v

@[simp, grind =] theorem isAlive_iff (a : A) (e : H.Edge) :
    H.IsAlive a e ↔ (H.proj a e).isSome := Iff.rfl

@[simp, grind =] theorem isDead_iff (a : A) (e : H.Edge) :
    H.IsDead a e ↔ H.proj a e = none := Iff.rfl

@[simp, grind =] theorem memView_iff (a : A) (v : H.View a) (e : H.Edge) :
    H.MemView a v e ↔ H.proj a e = some v := Iff.rfl

theorem isAlive_iff_exists_memView (a : A) (e : H.Edge) :
    H.IsAlive a e ↔ ∃ v : H.View a, H.MemView a v e := by
  simp only [IsAlive, MemView, Option.isSome_iff_exists]

/-- An agent is not dead in world `e` if and only if it is alive in `e`. -/
theorem not_isDead_iff_isAlive (a : A) (e : H.Edge) :
    ¬ H.IsDead a e ↔ H.IsAlive a e := by
  simp only [IsDead, IsAlive, ← Option.ne_none_iff_isSome]

/-- An agent is not alive in world `e` if and only if it is dead in `e`. -/
theorem not_isAlive_iff_isDead (a : A) (e : H.Edge) :
    ¬ H.IsAlive a e ↔ H.IsDead a e := by
  rw [← not_isDead_iff_isAlive, not_not]

/-- Every hyperedge contains at least one alive agent. -/
theorem exists_isAlive (e : H.Edge) : ∃ a : A, H.IsAlive a e := H.exists_proj_isSome e

/-- Every view of agent `a` belongs to at least one hyperedge. -/
theorem exists_memView (a : A) (v : H.View a) : ∃ e : H.Edge, H.MemView a v e := H.proj_surj a v

/-- The total set of vertices $V = \bigsqcup_{a \in A} V_a$ of a chromatic hypergraph. -/
abbrev TotalVertex : Type (max u v) := Σ a : A, H.View a

/-- The set of colored vertices $P(e) \subseteq V$ belonging to a hyperedge $e$. -/
def edgeVertices (e : H.Edge) : Set H.TotalVertex := {x | H.proj x.1 e = some x.2}

@[simp, grind =] theorem mem_edgeVertices_iff (e : H.Edge) (x : H.TotalVertex) :
    x ∈ H.edgeVertices e ↔ H.proj x.1 e = some x.2 := Iff.rfl

/-- Every hyperedge of a chromatic hypergraph has a nonempty set of vertices. -/
theorem edgeVertices_nonempty (e : H.Edge) : (H.edgeVertices e).Nonempty := by
  rcases H.exists_proj_isSome e with ⟨a, ha⟩
  rcases Option.isSome_iff_exists.1 ha with ⟨v, hv⟩
  exact ⟨⟨a, v⟩, hv⟩

/-- The underlying `Mathlib` hypergraph on `TotalVertex` with edge set
`Set.range H.edgeVertices`. -/
def toHypergraph : Hypergraph H.TotalVertex where
  vertexSet := Set.univ
  edgeSet := Set.range H.edgeVertices
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp, grind =] theorem toHypergraph_vertexSet : H.toHypergraph.vertexSet = Set.univ := by
  rw [toHypergraph.eq_def]
@[simp, grind =] theorem toHypergraph_edgeSet :
    H.toHypergraph.edgeSet = Set.range H.edgeVertices := by
  rw [toHypergraph.eq_def]

end ChromaticHypergraph

/-- A chromatic hypergraph model $(H, \{\ell_a\}_{a \in A}, \ell_e)$ extends a chromatic hypergraph
with atomic valuations on views for each agent sort and on hyperedges for the environment sort. -/
structure ChromaticHypergraphModel (A : Type u) (Ap : A → Type w₁) (ApE : Type w₂) :
    Type (max u (v + 1) w₁ w₂) extends ChromaticHypergraph.{u, v} A where
  /-- Valuation assigning to each atomic proposition of agent `a` a set of `a`-views. -/
  valAgent : ∀ a : A, Ap a → Set (View a)
  /-- Valuation assigning to each environment atomic proposition a set of hyperedges. -/
  valWorld : ApE → Set Edge

namespace ChromaticHypergraphModel

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
  (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE)

mutual
/-- Satisfaction of an agent formula `φ` of sort `a` at view `v : M.View a`
($M, v \models_a \varphi$). -/
def satisfiesAgent : {a : A} → M.View a → AgentFormula A Ap ApE a → Prop
  | a, v, .var p => v ∈ M.valAgent a p
  | _, _, .bot => False
  | _, v, .neg φ => ¬ satisfiesAgent v φ
  | _, v, .conj φ ψ => satisfiesAgent v φ ∧ satisfiesAgent v ψ
  | a, v, .diaWorld _ Φ => ∃ e : M.Edge, M.proj a e = some v ∧ satisfiesWorld e Φ

/-- Satisfaction of a world formula `Φ` at hyperedge `e : M.Edge` ($M, e \models_e \Phi$). -/
def satisfiesWorld : M.Edge → WorldFormula A Ap ApE → Prop
  | e, .var p => e ∈ M.valWorld p
  | _, .bot => False
  | e, .neg Φ => ¬ satisfiesWorld e Φ
  | e, .conj Φ Ψ => satisfiesWorld e Φ ∧ satisfiesWorld e Ψ
  | e, .existsAgent a φ => ∃ v : M.View a, M.proj a e = some v ∧ satisfiesAgent v φ
end

@[simp, grind =] theorem satisfiesAgent_var {a : A} (v : M.View a) (p : Ap a) :
    M.satisfiesAgent v (.var p) ↔ v ∈ M.valAgent a p := by rw [satisfiesAgent]

@[simp, grind =] theorem satisfiesAgent_bot {a : A} (v : M.View a) :
    M.satisfiesAgent v (.bot : AgentFormula A Ap ApE a) ↔ False := by rw [satisfiesAgent]

@[simp, grind =] theorem satisfiesAgent_neg {a : A} (v : M.View a) (φ : AgentFormula A Ap ApE a) :
    M.satisfiesAgent v (.neg φ) ↔ ¬ M.satisfiesAgent v φ := by rw [satisfiesAgent]

@[simp, grind =] theorem satisfiesAgent_conj {a : A} (v : M.View a)
    (φ ψ : AgentFormula A Ap ApE a) :
    M.satisfiesAgent v (.conj φ ψ) ↔ M.satisfiesAgent v φ ∧ M.satisfiesAgent v ψ := by
  rw [satisfiesAgent]

@[simp, grind =] theorem satisfiesAgent_diaWorld (a : A) (v : M.View a)
    (Φ : WorldFormula A Ap ApE) :
    M.satisfiesAgent v (.diaWorld a Φ) ↔
      ∃ e : M.Edge, M.proj a e = some v ∧ M.satisfiesWorld e Φ := by rw [satisfiesAgent]

@[simp, grind =] theorem satisfiesAgent_top {a : A} (v : M.View a) :
    M.satisfiesAgent v (.top : AgentFormula A Ap ApE a) ↔ True := by
  simp [AgentFormula.top_def]

@[simp, grind =] theorem satisfiesAgent_disj {a : A} (v : M.View a)
    (φ ψ : AgentFormula A Ap ApE a) :
    M.satisfiesAgent v (.disj φ ψ) ↔ M.satisfiesAgent v φ ∨ M.satisfiesAgent v ψ := by
  simp only [AgentFormula.disj_def, satisfiesAgent_neg, satisfiesAgent_conj]; tauto

@[simp, grind =] theorem satisfiesAgent_imp {a : A} (v : M.View a)
    (φ ψ : AgentFormula A Ap ApE a) :
    M.satisfiesAgent v (.imp φ ψ) ↔ (M.satisfiesAgent v φ → M.satisfiesAgent v ψ) := by
  simp only [AgentFormula.imp_def, satisfiesAgent_neg, satisfiesAgent_conj]; tauto

@[simp, grind =] theorem satisfiesAgent_biImp {a : A} (v : M.View a)
    (φ ψ : AgentFormula A Ap ApE a) :
    M.satisfiesAgent v (.biImp φ ψ) ↔ (M.satisfiesAgent v φ ↔ M.satisfiesAgent v ψ) := by
  simp only [AgentFormula.biImp_def, satisfiesAgent_conj, satisfiesAgent_imp]; tauto

@[simp, grind =] theorem satisfiesAgent_conjList {a : A} (v : M.View a)
    (φs : List (AgentFormula A Ap ApE a)) :
    M.satisfiesAgent v (AgentFormula.conjList φs) ↔ ∀ φ ∈ φs, M.satisfiesAgent v φ := by
  induction φs <;> simp [*]

@[simp, grind =] theorem satisfiesAgent_disjList {a : A} (v : M.View a)
    (φs : List (AgentFormula A Ap ApE a)) :
    M.satisfiesAgent v (AgentFormula.disjList φs) ↔ ∃ φ ∈ φs, M.satisfiesAgent v φ := by
  induction φs <;> simp [*]

@[simp, grind =] theorem satisfiesWorld_var (e : M.Edge) (p : ApE) :
    M.satisfiesWorld e (.var p) ↔ e ∈ M.valWorld p := by rw [satisfiesWorld]

@[simp, grind =] theorem satisfiesWorld_bot (e : M.Edge) :
    M.satisfiesWorld e (.bot : WorldFormula A Ap ApE) ↔ False := by rw [satisfiesWorld]

@[simp, grind =] theorem satisfiesWorld_neg (e : M.Edge) (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.neg Φ) ↔ ¬ M.satisfiesWorld e Φ := by rw [satisfiesWorld]

@[simp, grind =] theorem satisfiesWorld_conj (e : M.Edge) (Φ Ψ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.conj Φ Ψ) ↔ M.satisfiesWorld e Φ ∧ M.satisfiesWorld e Ψ := by
  rw [satisfiesWorld]

@[simp, grind =] theorem satisfiesWorld_existsAgent (e : M.Edge) (a : A)
    (φ : AgentFormula A Ap ApE a) :
    M.satisfiesWorld e (.existsAgent a φ) ↔
      ∃ v : M.View a, M.proj a e = some v ∧ M.satisfiesAgent v φ := by rw [satisfiesWorld]

@[simp, grind =] theorem satisfiesAgent_boxWorld (a : A) (v : M.View a)
    (Φ : WorldFormula A Ap ApE) :
    M.satisfiesAgent v (.boxWorld a Φ) ↔
      ∀ e : M.Edge, M.proj a e = some v → M.satisfiesWorld e Φ := by
  simp only [AgentFormula.boxWorld_def, satisfiesAgent_neg, satisfiesAgent_diaWorld,
    satisfiesWorld_neg]
  push Not
  rfl

@[simp, grind =] theorem satisfiesWorld_top (e : M.Edge) :
    M.satisfiesWorld e (.top : WorldFormula A Ap ApE) ↔ True := by simp [WorldFormula.top_def]

/-- Whenever `Ap a` is inhabited by `p`, primitive `.bot` is semantically equivalent to
$p \land \neg p$. -/
theorem satisfiesAgent_bot_iff_var_conj_neg {a : A} (v : M.View a) (p : Ap a) :
    M.satisfiesAgent v (.bot : AgentFormula A Ap ApE a) ↔
      M.satisfiesAgent v (.conj (.var p) (.neg (.var p))) := by
  simp

/-- Whenever `Ap a` is inhabited by `p`, `.top` is semantically equivalent to $p \lor \neg p$. -/
theorem satisfiesAgent_top_iff_var_disj_neg {a : A} (v : M.View a) (p : Ap a) :
    M.satisfiesAgent v (.top : AgentFormula A Ap ApE a) ↔
      M.satisfiesAgent v (.disj (.var p) (.neg (.var p))) := by
  simp [em]

@[simp, grind =] theorem satisfiesWorld_disj (e : M.Edge) (Φ Ψ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.disj Φ Ψ) ↔ M.satisfiesWorld e Φ ∨ M.satisfiesWorld e Ψ := by
  simp only [WorldFormula.disj_def, satisfiesWorld_neg, satisfiesWorld_conj]; tauto

@[simp, grind =] theorem satisfiesWorld_imp (e : M.Edge) (Φ Ψ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.imp Φ Ψ) ↔ (M.satisfiesWorld e Φ → M.satisfiesWorld e Ψ) := by
  simp only [WorldFormula.imp_def, satisfiesWorld_neg, satisfiesWorld_conj]; tauto

@[simp, grind =] theorem satisfiesWorld_biImp (e : M.Edge) (Φ Ψ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.biImp Φ Ψ) ↔ (M.satisfiesWorld e Φ ↔ M.satisfiesWorld e Ψ) := by
  simp only [WorldFormula.biImp_def, satisfiesWorld_conj, satisfiesWorld_imp]; tauto

/-- Whenever `ApE` is inhabited by `p`, primitive `.bot` is semantically equivalent to
$p \land \neg p$. -/
theorem satisfiesWorld_bot_iff_var_conj_neg (e : M.Edge) (p : ApE) :
    M.satisfiesWorld e (.bot : WorldFormula A Ap ApE) ↔
      M.satisfiesWorld e (.conj (.var p) (.neg (.var p))) := by
  simp

/-- Whenever `ApE` is inhabited by `p`, `.top` is semantically equivalent to $p \lor \neg p$. -/
theorem satisfiesWorld_top_iff_var_disj_neg (e : M.Edge) (p : ApE) :
    M.satisfiesWorld e (.top : WorldFormula A Ap ApE) ↔
      M.satisfiesWorld e (.disj (.var p) (.neg (.var p))) := by
  simp [em]

@[simp, grind =] theorem satisfiesWorld_conjList (e : M.Edge)
    (Φs : List (WorldFormula A Ap ApE)) :
    M.satisfiesWorld e (WorldFormula.conjList Φs) ↔ ∀ Φ ∈ Φs, M.satisfiesWorld e Φ := by
  induction Φs <;> simp [*]

@[simp, grind =] theorem satisfiesWorld_disjList (e : M.Edge)
    (Φs : List (WorldFormula A Ap ApE)) :
    M.satisfiesWorld e (WorldFormula.disjList Φs) ↔ ∃ Φ ∈ Φs, M.satisfiesWorld e Φ := by
  induction Φs <;> simp [*]

@[simp, grind =] theorem satisfiesWorld_forallAgent (e : M.Edge) (a : A)
    (φ : AgentFormula A Ap ApE a) :
    M.satisfiesWorld e (.forallAgent a φ) ↔
      ∀ v : M.View a, M.proj a e = some v → M.satisfiesAgent v φ := by
  simp only [WorldFormula.forallAgent_def, satisfiesWorld_neg, satisfiesWorld_existsAgent,
    satisfiesAgent_neg]
  push Not
  rfl

/-- The world formula $\mathsf{alive}(a) = \mathsf{E}_a \mathsf{true}$ holds at world $e$ iff
agent $a$ is alive in $e$ ($\mathrm{pr}_a(e)$ is defined). -/
@[simp, grind =] theorem satisfiesWorld_alive_iff (e : M.Edge) (a : A) :
    M.satisfiesWorld e (.alive a) ↔ (M.proj a e).isSome := by
  simp only [WorldFormula.alive_def, satisfiesWorld_existsAgent, satisfiesAgent_top, and_true,
    Option.isSome_iff_exists]

/-- When agent `a` is dead in world `e`, $\mathsf{E}_a \varphi$ is false at `e`. -/
theorem not_satisfiesWorld_existsAgent_of_isDead {e : M.Edge} {a : A}
    (h : M.proj a e = none) (φ : AgentFormula A Ap ApE a) :
    ¬ M.satisfiesWorld e (.existsAgent a φ) := by
  rw [satisfiesWorld_existsAgent]
  rintro ⟨_, hv, _⟩
  rw [h] at hv
  cases hv

/-- When agent `a` is dead in world `e`, $\mathsf{A}_a \varphi$ is vacuously true at `e`. -/
theorem satisfiesWorld_forallAgent_of_isDead {e : M.Edge} {a : A}
    (h : M.proj a e = none) (φ : AgentFormula A Ap ApE a) :
    M.satisfiesWorld e (.forallAgent a φ) := by
  rw [satisfiesWorld_forallAgent]
  intro _ hv
  rw [h] at hv
  cases hv

/-- Model validity of an agent formula `φ` in `M`: `φ` holds at all views of sort `a` in `M`. -/
def ValidAgentInModel {a : A} (φ : AgentFormula A Ap ApE a) : Prop :=
  ∀ v : M.View a, M.satisfiesAgent v φ

/-- Model validity of a world formula `Φ` in `M`: `Φ` holds at all hyperedges of `M`. -/
def ValidWorldInModel (Φ : WorldFormula A Ap ApE) : Prop :=
  ∀ e : M.Edge, M.satisfiesWorld e Φ

@[simp, grind =] theorem validAgentInModel_iff {a : A} (φ : AgentFormula A Ap ApE a) :
    M.ValidAgentInModel φ ↔ ∀ v : M.View a, M.satisfiesAgent v φ := Iff.rfl

@[simp, grind =] theorem validWorldInModel_iff (Φ : WorldFormula A Ap ApE) :
    M.ValidWorldInModel Φ ↔ ∀ e : M.Edge, M.satisfiesWorld e Φ := Iff.rfl

end ChromaticHypergraphModel

/-- Global semantic validity of an agent formula `φ` across all chromatic hypergraph models. -/
def ValidAgent {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (φ : AgentFormula A Ap ApE a) : Prop :=
  ∀ M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE, M.ValidAgentInModel φ

/-- Global semantic validity of a world formula `Φ` across all chromatic hypergraph models. -/
def ValidWorld {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (Φ : WorldFormula A Ap ApE) : Prop :=
  ∀ M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE, M.ValidWorldInModel Φ

@[simp, grind =] theorem validAgent_iff {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂} {a : A}
    (φ : AgentFormula A Ap ApE a) :
    ValidAgent.{u, v, w₁, w₂} φ ↔
      ∀ (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (v : M.View a),
        M.satisfiesAgent v φ := Iff.rfl

@[simp, grind =] theorem validWorld_iff {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (Φ : WorldFormula A Ap ApE) :
    ValidWorld.{u, v, w₁, w₂} Φ ↔
      ∀ (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (e : M.Edge),
        M.satisfiesWorld e Φ := Iff.rfl

/-! ### Section 2.4: Safe and Unsafe Knowledge -/

namespace ChromaticHypergraphModel

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
  (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE)

/-- Semantic characterization of safe knowledge $K_a^{\mathrm{safe}} \Phi :=
\mathsf{E}_a \mathsf{K}_a \Phi$ at a world $e$. -/
@[simp, grind =] theorem satisfiesWorld_safeKnowledge_iff (e : M.Edge) (a : A)
    (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.safeKnowledge a Φ) ↔
      ∃ v : M.View a, M.proj a e = some v ∧
        ∀ e' : M.Edge, M.proj a e' = some v → M.satisfiesWorld e' Φ := by
  simp [WorldFormula.safeKnowledge_def]

/-- Semantic characterization of unsafe knowledge $K_a^{\mathrm{unsafe}} \Phi :=
\mathsf{A}_a \mathsf{K}_a \Phi$ at a world $e$. -/
@[simp, grind =] theorem satisfiesWorld_unsafeKnowledge_iff (e : M.Edge) (a : A)
    (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.unsafeKnowledge a Φ) ↔
      ∀ v : M.View a, M.proj a e = some v →
        ∀ e' : M.Edge, M.proj a e' = some v → M.satisfiesWorld e' Φ := by
  simp [WorldFormula.unsafeKnowledge_def]

/-- Under safe knowledge, dead agents know nothing ($\mathrm{pr}_a(e) = \mathrm{none} \implies
M, e \not\models_e K_a^{\mathrm{safe}} \Phi$). -/
theorem not_satisfiesWorld_safeKnowledge_of_isDead {e : M.Edge} {a : A}
    (h : M.proj a e = none) (Φ : WorldFormula A Ap ApE) :
    ¬ M.satisfiesWorld e (.safeKnowledge a Φ) := by
  rw [satisfiesWorld_safeKnowledge_iff]
  rintro ⟨v, hv, _⟩
  rw [h] at hv
  cases hv

/-- Under unsafe knowledge, dead agents know everything ($\mathrm{pr}_a(e) = \mathrm{none} \implies
M, e \models_e K_a^{\mathrm{unsafe}} \Phi$). -/
theorem satisfiesWorld_unsafeKnowledge_of_isDead {e : M.Edge} {a : A}
    (h : M.proj a e = none) (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.unsafeKnowledge a Φ) := by
  rw [satisfiesWorld_unsafeKnowledge_iff]
  intro v hv
  rw [h] at hv
  cases hv

/-- Safe knowledge always implies unsafe knowledge at any world $e$. -/
theorem satisfiesWorld_safeKnowledge_imp_unsafeKnowledge (e : M.Edge) (a : A)
    (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.safeKnowledge a Φ) → M.satisfiesWorld e (.unsafeKnowledge a Φ) := by
  rw [satisfiesWorld_safeKnowledge_iff, satisfiesWorld_unsafeKnowledge_iff]
  rintro ⟨v, hv, hΦ⟩ v' hv'
  exact (Option.some.inj (hv'.symm.trans hv)) ▸ hΦ

/-- When agent $a$ is alive in world $e$, safe knowledge and unsafe knowledge coincide:
$M, e \models_e K_a^{\mathrm{safe}} \Phi \iff M, e \models_e K_a^{\mathrm{unsafe}} \Phi$. -/
theorem satisfiesWorld_safeKnowledge_iff_unsafeKnowledge_of_isAlive {e : M.Edge} {a : A}
    (h : (M.proj a e).isSome) (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.safeKnowledge a Φ) ↔ M.satisfiesWorld e (.unsafeKnowledge a Φ) := by
  refine ⟨M.satisfiesWorld_safeKnowledge_imp_unsafeKnowledge e a Φ, ?_⟩
  rw [satisfiesWorld_unsafeKnowledge_iff, satisfiesWorld_safeKnowledge_iff]
  rcases Option.isSome_iff_exists.1 h with ⟨v, hv⟩
  exact fun hAll => ⟨v, hv, hAll v hv⟩

/-- Safe knowledge is equivalent to the conjunction of $\mathsf{alive}(a)$ and unsafe
knowledge. -/
theorem satisfiesWorld_safeKnowledge_iff_alive_and_unsafeKnowledge (e : M.Edge) (a : A)
    (Φ : WorldFormula A Ap ApE) :
    M.satisfiesWorld e (.safeKnowledge a Φ) ↔
      M.satisfiesWorld e (.alive a) ∧ M.satisfiesWorld e (.unsafeKnowledge a Φ) := by
  rw [satisfiesWorld_alive_iff]
  by_cases h : (M.proj a e).isSome = true
  · simp only [h, true_and]
    exact M.satisfiesWorld_safeKnowledge_iff_unsafeKnowledge_of_isAlive h Φ
  · have hnone : M.proj a e = none := Option.not_isSome_iff_eq_none.1 h
    exact ⟨fun hs => False.elim (M.not_satisfiesWorld_safeKnowledge_of_isDead hnone Φ hs),
      fun ⟨halive, _⟩ => False.elim (h halive)⟩

end ChromaticHypergraphModel

end Papers.arxiv_2308_00477
