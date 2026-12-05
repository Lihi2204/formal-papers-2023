module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax

/-!
# First-Order Logic Programming and Nominal Unification Constraints

Formalization of Section 7 (, lines 2175–2394) of Alexander V. Gheorghiu and
David J. Pym, *Defining Logical Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v1`),
covering the Basic Logic Programming language (`BLP`), its operational sequent calculus `LB`, and
the unification constraint system `LB ⊕ U` with nominal labels and unconditional faithfulness.
Fresh-nominal adequacy/completeness (`LBUDeriv.adequate`, `LBUDeriv.complete_of_isOneShot`) live
in `LogicProgrammingAdequacy`, and the Unseen University examples, boundary counterexamples, and
disjunctive-matching erratum live in `LogicProgrammingExamples`.

## Main declarations

- **Syntax & substitution (`BLP`)**: `LPAtom`, `LPAtom.Similar`, `GoalFormula`, `DefClause`,
  `LPProgram`, `LPQuery`, `LPAtom.subst`, `GoalFormula.subst`, `DefClause.subst`, `LPProgram.subst`,
  `LPAtom.relabel`, `GoalFormula.relabel`, `DefClause.relabel`, `LPProgram.relabel`.
- **Sequent calculus `LB`**: `LPRule`, `LPTree`, `LBDeriv`, `LBDeriv.cast`, `LBProves`,
  `LBDeriv.toTree`, `IsLBProof`, `LBDeriv.isLBProof`, `isLBProof_iff_exists_lbDeriv`.
- **Unification & `LB ⊕ U`**: `unifEvalTerm`, `unifEvalAtom`, `unifEvalGoal`, `unifEvalClause`,
  `unifEvalProg`, `unifEvalQuery`, `TermHasNoNominals`, `LPAtom.HasNoNominals`,
  `GoalFormula.HasNoNominals`, `DefClause.HasNoNominals`, `nominalSubst`, `FreshNominalFor`,
  `TermHasNoObjVars`, `LPAtom.HasNoObjVars`, `GoalFormula.HasNoObjVars`, `DefClause.HasNoObjVars`,
  `AtomUnifyEq`, `atomUnifyEq_iff_unifEvalAtom_eq`, `axConstraint`, `LBUDeriv`, `LBUDeriv.cast`,
  `LBUDeriv.Satisfies`, `LBUDeriv.toTree`, `LBUDeriv.evalTree`, `IsPureEnrichedQuery`,
  `LBUDeriv.eval_pure`, `LBUDeriv.eval_pure_toTree`, `LBUDeriv.faithful_pure`,
  `isPureEnrichedQuery_relabel_inl`, `LBUDeriv.faithful`.

## Source correspondence

- Section 7.1: Definitions 7.1–7.3, Figure 15.
- Section 7.2: Definitions 7.5–7.6, Figure 17,
  Faithfulness part of Proposition 7.7 (`LBUDeriv.faithful`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

open FirstOrder FirstOrder.Language

universe u v w w' w'' z

/-! ### Hereditary Harrop Syntax and Substitutions -/

/-- A first-order atomic formula over language `L` and variable type `V`. -/
structure LPAtom (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Arity of the relation symbol. -/ {arity : ℕ}
  /-- Relation symbol. -/ rel : L.Relations arity
  /-- Argument term tuple. -/ args : Fin arity → L.Term V

private lemma term_subst_var {L : FirstOrder.Language.{u, v}} {V : Type w} (t : L.Term V) :
    t.subst Term.var = t := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst]; congr 1; exact funext ih

private lemma term_subst_subst {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'}
    {U : Type w''} (t : L.Term V) (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
    (t.subst θ₁).subst θ₂ = t.subst (fun v ↦ (θ₁ v).subst θ₂) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst]; congr 1; exact funext ih

/-- Relabeling a first-order term coincides with variable substitution. -/
theorem term_relabel_eq_subst {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'}
    (g : V → W) (t : L.Term V) : t.relabel g = t.subst (Term.var ∘ g) := by
  induction t with
  | var _ => rfl | func _ _ ih => simp only [Term.relabel, Term.subst]; congr 1; exact funext ih

namespace LPAtom

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'} {U : Type w''}

/-- Extensionality characterization for first-order atoms. -/
theorem ext_iff {A B : LPAtom L V} :
    A = B ↔ ∃ h : A.arity = B.arity, h ▸ A.rel = B.rel ∧
      ∀ i : Fin A.arity, A.args i = B.args (Fin.cast h i) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, fun _ ↦ rfl⟩
  · cases A with | mk r₁ ts₁ => cases B with | mk r₂ ts₂ =>
      rintro ⟨h, hr, hts⟩; dsimp only at h hr hts; subst h; simp only at hr; subst hr
      congr 1; exact funext hts

/-- Injectivity lemma for `LPAtom.mk` at a fixed arity. -/
@[grind =] theorem mk_eq_mk_iff {n : ℕ} {r₁ r₂ : L.Relations n} {ts₁ ts₂ : Fin n → L.Term V} :
    LPAtom.mk r₁ ts₁ = LPAtom.mk r₂ ts₂ ↔ r₁ = r₂ ∧ ts₁ = ts₂ := by
  constructor
  · intro h; rcases ext_iff.mp h with ⟨_, hr, hts⟩; exact ⟨hr, funext hts⟩
  · rintro ⟨rfl, rfl⟩; rfl

instance instDecidableEq [DecidableEq V] [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] : DecidableEq (LPAtom L V)
  | @LPAtom.mk _ _ m r₁ ts₁, @LPAtom.mk _ _ n r₂ ts₂ =>
    if h : m = n then
      decidable_of_iff (h ▸ r₁ = r₂ ∧ ∀ i : Fin m, ts₁ i = ts₂ (Fin.cast h i)) <| by
        subst h; simp [funext_iff]
    else .isFalse <| fun heq ↦ h (ext_iff.mp heq).1

/-- Two atoms are similar when they have the same arity and relation symbol. -/
def Similar (A B : LPAtom L V) : Prop := ∃ h : A.arity = B.arity, h ▸ A.rel = B.rel

@[simp] theorem similar_refl (A : LPAtom L V) : A.Similar A := ⟨rfl, rfl⟩

/-- Substitutes every variable in an atom using `θ : V → L.Term W`. -/
def subst (A : LPAtom L V) (θ : V → L.Term W) : LPAtom L W := ⟨A.rel, fun i ↦ (A.args i).subst θ⟩

/-- Relabels the variables of an atom along `g : V → W`. -/
def relabel (g : V → W) (A : LPAtom L V) : LPAtom L W := A.subst (Term.var ∘ g)

@[simp, grind =] theorem subst_var (A : LPAtom L V) : A.subst Term.var = A := by
  cases A; simp only [subst, mk_eq_mk_iff, true_and]; exact funext fun _ ↦ term_subst_var _
@[simp, grind =] theorem subst_subst (A : LPAtom L V) (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
    (A.subst θ₁).subst θ₂ = A.subst (fun v ↦ (θ₁ v).subst θ₂) := by
  cases A; simp only [subst, mk_eq_mk_iff, true_and]; exact funext fun _ ↦ term_subst_subst _ _ _
@[simp] theorem relabel_args (g : V → W) (A : LPAtom L V) (i : Fin A.arity) :
    (A.relabel g).args i = (A.args i).relabel g := by simp [relabel, subst, term_relabel_eq_subst]

theorem subst_def (A : LPAtom L V) (θ : V → L.Term W) :
    A.subst θ = ⟨A.rel, fun i ↦ (A.args i).subst θ⟩ := rfl
theorem subst_mk {n : ℕ} (r : L.Relations n) (ts : Fin n → L.Term V) (θ : V → L.Term W) :
    (LPAtom.mk r ts).subst θ = ⟨r, fun i ↦ (ts i).subst θ⟩ := rfl
theorem relabel_def (g : V → W) (A : LPAtom L V) : A.relabel g = A.subst (Term.var ∘ g) := rfl
theorem relabel_mk {n : ℕ} (r : L.Relations n) (ts : Fin n → L.Term V) (g : V → W) :
    (LPAtom.mk r ts).relabel g = ⟨r, fun i ↦ (ts i).subst (Term.var ∘ g)⟩ := rfl

end LPAtom

mutual
  /-- Goal formulas of the hereditary Harrop fragment `BLP`. -/
  inductive GoalFormula (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u v w)
    | atom : LPAtom L V → GoalFormula L V
    | imp : DefClause L V → GoalFormula L V → GoalFormula L V
    | and : GoalFormula L V → GoalFormula L V → GoalFormula L V
    | or : GoalFormula L V → GoalFormula L V → GoalFormula L V

  /-- Definite clauses of the hereditary Harrop fragment `BLP`. -/
  inductive DefClause (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u v w)
    | atom : LPAtom L V → DefClause L V
    | imp : GoalFormula L V → LPAtom L V → DefClause L V
    | and : DefClause L V → DefClause L V → DefClause L V
end

/-- A logic program is a list of definite clauses. -/
abbrev LPProgram (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u v w) :=
  List (DefClause L V)
/-- A query is a pair `(P, G)` consisting of a program `P` and a goal formula `G`. -/
abbrev LPQuery (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u v w) :=
  LPProgram L V × GoalFormula L V

section Substitution

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'} {U : Type w''}

mutual
  /-- Applies a variable substitution `θ : V → L.Term W` to a goal formula. -/
  @[simp] def GoalFormula.subst : GoalFormula L V → (V → L.Term W) → GoalFormula L W
    | .atom A, θ => .atom (A.subst θ) | .imp D G, θ => .imp (D.subst θ) (G.subst θ)
    | .and G₀ G₁, θ => .and (G₀.subst θ) (G₁.subst θ)
    | .or G₀ G₁, θ => .or (G₀.subst θ) (G₁.subst θ)
  /-- Applies a variable substitution `θ : V → L.Term W` to a definite clause. -/
  @[simp] def DefClause.subst : DefClause L V → (V → L.Term W) → DefClause L W
    | .atom A, θ => .atom (A.subst θ) | .imp G A, θ => .imp (G.subst θ) (A.subst θ)
    | .and D₀ D₁, θ => .and (D₀.subst θ) (D₁.subst θ)
end

/-- Applies a variable substitution `θ : V → L.Term W` pointwise to a program. -/
def LPProgram.subst (P : LPProgram L V) (θ : V → L.Term W) : LPProgram L W := P.map (·.subst θ)
/-- Relabels free variables of a goal formula along `g : V → W`. -/
def GoalFormula.relabel (g : V → W) (G : GoalFormula L V) : GoalFormula L W :=
  G.subst (Term.var ∘ g)
/-- Relabels free variables of a definite clause along `g : V → W`. -/
def DefClause.relabel (g : V → W) (D : DefClause L V) : DefClause L W := D.subst (Term.var ∘ g)
/-- Relabels free variables pointwise across a program along `g : V → W`. -/
def LPProgram.relabel (g : V → W) (P : LPProgram L V) : LPProgram L W := P.subst (Term.var ∘ g)

theorem LPProgram.subst_def (P : LPProgram L V) (θ : V → L.Term W) :
    LPProgram.subst P θ = P.map (·.subst θ) := rfl
theorem GoalFormula.relabel_def (g : V → W) (G : GoalFormula L V) :
    G.relabel g = G.subst (Term.var ∘ g) := rfl
theorem GoalFormula.relabel_atom (g : V → W) (A : LPAtom L V) :
    (GoalFormula.atom A).relabel g = .atom (A.relabel g) := rfl
theorem GoalFormula.relabel_imp (g : V → W) (D : DefClause L V) (G : GoalFormula L V) :
    (GoalFormula.imp D G).relabel g = .imp (D.relabel g) (G.relabel g) := rfl
theorem GoalFormula.relabel_and (g : V → W) (G₀ G₁ : GoalFormula L V) :
    (GoalFormula.and G₀ G₁).relabel g = .and (G₀.relabel g) (G₁.relabel g) := rfl
theorem GoalFormula.relabel_or (g : V → W) (G₀ G₁ : GoalFormula L V) :
    (GoalFormula.or G₀ G₁).relabel g = .or (G₀.relabel g) (G₁.relabel g) := rfl
theorem DefClause.relabel_def (g : V → W) (D : DefClause L V) :
    D.relabel g = D.subst (Term.var ∘ g) := rfl
theorem DefClause.relabel_atom (g : V → W) (A : LPAtom L V) :
    (DefClause.atom A).relabel g = .atom (A.relabel g) := rfl
theorem DefClause.relabel_imp (g : V → W) (G : GoalFormula L V) (A : LPAtom L V) :
    (DefClause.imp G A).relabel g = .imp (G.relabel g) (A.relabel g) := rfl
theorem DefClause.relabel_and (g : V → W) (D₀ D₁ : DefClause L V) :
    (DefClause.and D₀ D₁).relabel g = .and (D₀.relabel g) (D₁.relabel g) := rfl
theorem LPProgram.relabel_def (g : V → W) (P : LPProgram L V) :
    LPProgram.relabel g P = LPProgram.subst P (Term.var ∘ g) := rfl
theorem LPProgram.relabel_nil (g : V → W) : LPProgram.relabel g ([] : LPProgram L V) = [] := rfl
theorem LPProgram.relabel_cons (g : V → W) (D : DefClause L V) (P : LPProgram L V) :
    LPProgram.relabel g (D :: P) = D.relabel g :: LPProgram.relabel g P := rfl

@[simp] theorem LPProgram.subst_nil (θ : V → L.Term W) :
    LPProgram.subst ([] : LPProgram L V) θ = [] := rfl
@[simp] theorem LPProgram.subst_cons (D : DefClause L V) (P : LPProgram L V) (θ : V → L.Term W) :
    LPProgram.subst (D :: P) θ = D.subst θ :: LPProgram.subst P θ := rfl
theorem LPProgram.mem_subst_of_mem {D : DefClause L V} {P : LPProgram L V}
    (h : D ∈ P) (θ : V → L.Term W) : D.subst θ ∈ LPProgram.subst P θ := List.mem_map_of_mem h

mutual
  private lemma goalFormula_subst_var : ∀ (G : GoalFormula L V), G.subst Term.var = G
    | .atom _ => by simp | .imp D G => by simp [defClause_subst_var D, goalFormula_subst_var G]
    | .and G₀ G₁ | .or G₀ G₁ => by simp [goalFormula_subst_var G₀, goalFormula_subst_var G₁]
  private lemma defClause_subst_var : ∀ (D : DefClause L V), D.subst Term.var = D
    | .atom _ => by simp | .imp G _ => by simp [goalFormula_subst_var G]
    | .and D₀ D₁ => by simp [defClause_subst_var D₀, defClause_subst_var D₁]
end

@[simp, grind =] theorem GoalFormula.subst_var (G : GoalFormula L V) : G.subst Term.var = G :=
  goalFormula_subst_var G
@[simp, grind =] theorem DefClause.subst_var (D : DefClause L V) : D.subst Term.var = D :=
  defClause_subst_var D
@[simp, grind =] theorem LPProgram.subst_var (P : LPProgram L V) :
    LPProgram.subst P Term.var = P := by induction P <;> simp [*]

mutual
  private lemma goalFormula_subst_subst (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
      ∀ (G : GoalFormula L V), (G.subst θ₁).subst θ₂ = G.subst (fun v ↦ (θ₁ v).subst θ₂)
    | .atom _ => by simp
    | .imp D G => by simp [defClause_subst_subst θ₁ θ₂ D, goalFormula_subst_subst θ₁ θ₂ G]
    | .and G₀ G₁ | .or G₀ G₁ => by
      simp [goalFormula_subst_subst θ₁ θ₂ G₀, goalFormula_subst_subst θ₁ θ₂ G₁]
  private lemma defClause_subst_subst (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
      ∀ (D : DefClause L V), (D.subst θ₁).subst θ₂ = D.subst (fun v ↦ (θ₁ v).subst θ₂)
    | .atom _ => by simp | .imp G _ => by simp [goalFormula_subst_subst θ₁ θ₂ G]
    | .and D₀ D₁ => by simp [defClause_subst_subst θ₁ θ₂ D₀, defClause_subst_subst θ₁ θ₂ D₁]
end

@[simp, grind =] theorem GoalFormula.subst_subst (G : GoalFormula L V)
    (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
    (G.subst θ₁).subst θ₂ = G.subst (fun v ↦ (θ₁ v).subst θ₂) :=
  goalFormula_subst_subst θ₁ θ₂ G
@[simp, grind =] theorem DefClause.subst_subst (D : DefClause L V)
    (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
    (D.subst θ₁).subst θ₂ = D.subst (fun v ↦ (θ₁ v).subst θ₂) :=
  defClause_subst_subst θ₁ θ₂ D
@[simp, grind =] theorem LPProgram.subst_subst (P : LPProgram L V)
    (θ₁ : V → L.Term W) (θ₂ : W → L.Term U) :
    LPProgram.subst (LPProgram.subst P θ₁) θ₂ = LPProgram.subst P (fun v ↦ (θ₁ v).subst θ₂) := by
  induction P with | nil => rfl | cons _ _ ih => simp [ih]

end Substitution

/-! ### Sequent Calculus `LB` and Derivation Trees -/

/-- Rule labels for derivations in `LB` and constraint reductions in `LB ⊕ U`. -/
inductive LPRule : Type
  | impR | andR | orR0 | orR1 | ax | impL | andL | allL | exR deriving DecidableEq

/-- Unindexed tree of queries annotated by inference rules. -/
inductive LPTree (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u v w)
  | node (rule : LPRule) (sequent : LPQuery L V) (children : List (LPTree L V)) : LPTree L V

namespace LPTree

/-- Extracts the root sequent of a proof tree. -/
def root {L : FirstOrder.Language.{u, v}} {V : Type w} : LPTree L V → LPQuery L V
  | .node _ q _ => q

/-- Applies a query map pointwise across all nodes of a tree. -/
def map {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'}
    (f : LPQuery L V → LPQuery L W) : LPTree L V → LPTree L W
  | .node r q cs => .node r (f q) (cs.map (LPTree.map f))

@[simp] theorem root_node {L : FirstOrder.Language.{u, v}} {V : Type w}
    (r : LPRule) (q : LPQuery L V) (cs : List (LPTree L V)) : (LPTree.node r q cs).root = q := rfl
@[simp] theorem map_node {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'}
    (f : LPQuery L V → LPQuery L W) (r : LPRule) (q : LPQuery L V) (cs : List (LPTree L V)) :
    (LPTree.node r q cs).map f = .node r (f q) (cs.map (LPTree.map f)) := by rw [LPTree.map]
@[simp] theorem root_map {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type w'}
    (f : LPQuery L V → LPQuery L W) (t : LPTree L V) : (t.map f).root = f t.root := by cases t; simp

end LPTree

/-- Explicit derivation trees of the sequent calculus `LB`. -/
inductive LBDeriv {L : FirstOrder.Language.{u, v}} {V : Type w} :
    LPProgram L V → GoalFormula L V → Type (max u v w)
  | impR {P D G} : LBDeriv (D :: P) G → LBDeriv P (.imp D G)
  | andR {P G₀ G₁} : LBDeriv P G₀ → LBDeriv P G₁ → LBDeriv P (.and G₀ G₁)
  | orR0 {P G₀ G₁} : LBDeriv P G₀ → LBDeriv P (.or G₀ G₁)
  | orR1 {P G₀ G₁} : LBDeriv P G₁ → LBDeriv P (.or G₀ G₁)
  | ax {P A} : DefClause.atom A ∈ P → LBDeriv P (.atom A)
  | impL {P G A} : DefClause.imp G A ∈ P → LBDeriv P G → LBDeriv P (.atom A)
  | andL {P D₀ D₁ A} :
      DefClause.and D₀ D₁ ∈ P → LBDeriv (D₀ :: D₁ :: P) (.atom A) → LBDeriv P (.atom A)
  | allL {P D A} (θ : V → L.Term V) :
      D ∈ P → LBDeriv (D.subst θ :: P) (.atom A) → LBDeriv P (.atom A)
  | exR {P G} (θ : V → L.Term V) : LBDeriv P (G.subst θ) → LBDeriv P G

/-- Casts the indices of an `LB` derivation along equalities. -/
def LBDeriv.cast {L : FirstOrder.Language.{u, v}} {V : Type w} {P₁ P₂ : LPProgram L V}
    {G₁ G₂ : GoalFormula L V} (hP : P₁ = P₂) (hG : G₁ = G₂) (d : LBDeriv P₁ G₁) :
    LBDeriv P₂ G₂ := hP ▸ hG ▸ d

/-- Provability of a query `P ▷ G` in the sequent calculus `LB`. -/
def LBProves {L : FirstOrder.Language.{u, v}} {V : Type w}
    (P : LPProgram L V) (G : GoalFormula L V) : Prop := Nonempty (LBDeriv P G)

/-- Erases an `LB`-derivation to its underlying sequent tree. -/
def LBDeriv.toTree {L : FirstOrder.Language.{u, v}} {V : Type w} :
    ∀ {P : LPProgram L V} {G : GoalFormula L V}, LBDeriv P G → LPTree L V
  | P, _, .impR (D := D) (G := G) d => .node .impR (P, .imp D G) [d.toTree]
  | P, _, .andR (G₀ := G₀) (G₁ := G₁) d₀ d₁ => .node .andR (P, .and G₀ G₁) [d₀.toTree, d₁.toTree]
  | P, _, .orR0 (G₀ := G₀) (G₁ := G₁) d => .node .orR0 (P, .or G₀ G₁) [d.toTree]
  | P, _, .orR1 (G₀ := G₀) (G₁ := G₁) d => .node .orR1 (P, .or G₀ G₁) [d.toTree]
  | P, _, .ax (A := A) _ => .node .ax (P, .atom A) []
  | P, _, .impL (A := A) _ d => .node .impL (P, .atom A) [d.toTree]
  | P, _, .andL (A := A) _ d => .node .andL (P, .atom A) [d.toTree]
  | P, _, .allL (A := A) _ _ d => .node .allL (P, .atom A) [d.toTree]
  | P, G, .exR _ d => .node .exR (P, G) [d.toTree]

@[simp] theorem LBDeriv.toTree_root {L : FirstOrder.Language.{u, v}} {V : Type w} :
    ∀ {P : LPProgram L V} {G : GoalFormula L V} (d : LBDeriv P G), d.toTree.root = (P, G)
  | _, _, .impR _ | _, _, .andR _ _ | _, _, .orR0 _ | _, _, .orR1 _
  | _, _, .ax _ | _, _, .impL _ _ | _, _, .andL _ _ | _, _, .allL _ _ _ | _, _, .exR _ _ => rfl
@[simp] theorem LBDeriv.toTree_cast {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P₁ P₂ : LPProgram L V} {G₁ G₂ : GoalFormula L V} (hP : P₁ = P₂) (hG : G₁ = G₂)
    (d : LBDeriv P₁ G₁) : (d.cast hP hG).toTree = d.toTree := by subst hP hG; rfl

theorem LBDeriv.toTree_impR {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {D : DefClause L V} {G : GoalFormula L V} (d : LBDeriv (D :: P) G) :
    (LBDeriv.impR d).toTree = .node .impR (P, .imp D G) [d.toTree] := rfl
theorem LBDeriv.toTree_andR {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {G₀ G₁ : GoalFormula L V} (d₀ : LBDeriv P G₀) (d₁ : LBDeriv P G₁) :
    (LBDeriv.andR d₀ d₁).toTree = .node .andR (P, .and G₀ G₁) [d₀.toTree, d₁.toTree] := rfl
theorem LBDeriv.toTree_orR0 {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {G₀ G₁ : GoalFormula L V} (d : LBDeriv P G₀) :
    (LBDeriv.orR0 (G₁ := G₁) d).toTree = .node .orR0 (P, .or G₀ G₁) [d.toTree] := rfl
theorem LBDeriv.toTree_orR1 {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {G₀ G₁ : GoalFormula L V} (d : LBDeriv P G₁) :
    (LBDeriv.orR1 (G₀ := G₀) d).toTree = .node .orR1 (P, .or G₀ G₁) [d.toTree] := rfl
theorem LBDeriv.toTree_ax {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {A : LPAtom L V} (h : DefClause.atom A ∈ P) :
    (LBDeriv.ax h).toTree = .node .ax (P, .atom A) [] := rfl
theorem LBDeriv.toTree_impL {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {G : GoalFormula L V} {A : LPAtom L V} (h : DefClause.imp G A ∈ P) (d : LBDeriv P G) :
    (LBDeriv.impL h d).toTree = .node .impL (P, .atom A) [d.toTree] := rfl
theorem LBDeriv.toTree_andL {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {D₀ D₁ : DefClause L V} {A : LPAtom L V} (h : DefClause.and D₀ D₁ ∈ P)
    (d : LBDeriv (D₀ :: D₁ :: P) (.atom A)) :
    (LBDeriv.andL h d).toTree = .node .andL (P, .atom A) [d.toTree] := rfl
theorem LBDeriv.toTree_allL {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {D : DefClause L V} {A : LPAtom L V} (θ : V → L.Term V) (h : D ∈ P)
    (d : LBDeriv (D.subst θ :: P) (.atom A)) :
    (LBDeriv.allL θ h d).toTree = .node .allL (P, .atom A) [d.toTree] := rfl
theorem LBDeriv.toTree_exR {L : FirstOrder.Language.{u, v}} {V : Type w} {P : LPProgram L V}
    {G : GoalFormula L V} (θ : V → L.Term V) (d : LBDeriv P (G.subst θ)) :
    (LBDeriv.exR θ d).toTree = .node .exR (P, G) [d.toTree] := rfl

/-- Predicate characterizing valid `LB` proof trees among arbitrary `LPTree`s. -/
inductive IsLBProof {L : FirstOrder.Language.{u, v}} {V : Type w} : LPTree L V → Prop
  | impR {P D G c} : c.root = (D :: P, G) → IsLBProof c → IsLBProof (.node .impR (P, .imp D G) [c])
  | andR {P G₀ G₁ c₀ c₁} : c₀.root = (P, G₀) → c₁.root = (P, G₁) →
      IsLBProof c₀ → IsLBProof c₁ → IsLBProof (.node .andR (P, .and G₀ G₁) [c₀, c₁])
  | orR0 {P G₀ G₁ c} :
      c.root = (P, G₀) → IsLBProof c → IsLBProof (.node .orR0 (P, .or G₀ G₁) [c])
  | orR1 {P G₀ G₁ c} :
      c.root = (P, G₁) → IsLBProof c → IsLBProof (.node .orR1 (P, .or G₀ G₁) [c])
  | ax {P A} : DefClause.atom A ∈ P → IsLBProof (.node .ax (P, .atom A) [])
  | impL {P G A c} : DefClause.imp G A ∈ P →
      c.root = (P, G) → IsLBProof c → IsLBProof (.node .impL (P, .atom A) [c])
  | andL {P D₀ D₁ A c} : DefClause.and D₀ D₁ ∈ P →
      c.root = (D₀ :: D₁ :: P, .atom A) → IsLBProof c → IsLBProof (.node .andL (P, .atom A) [c])
  | allL {P D A} (θ : V → L.Term V) {c} :
      D ∈ P → c.root = (D.subst θ :: P, .atom A) → IsLBProof c →
      IsLBProof (.node .allL (P, .atom A) [c])
  | exR {P G} (θ : V → L.Term V) {c} :
      c.root = (P, G.subst θ) → IsLBProof c → IsLBProof (.node .exR (P, G) [c])

/-- Every `LBDeriv` erases to a valid `LB` proof tree. -/
theorem LBDeriv.isLBProof {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : LPProgram L V} {G : GoalFormula L V} (d : LBDeriv P G) : IsLBProof d.toTree := by
  induction d with
  | impR _ ih => exact .impR (LBDeriv.toTree_root _) ih
  | andR _ _ ih₀ ih₁ => exact .andR (LBDeriv.toTree_root _) (LBDeriv.toTree_root _) ih₀ ih₁
  | orR0 _ ih => exact .orR0 (LBDeriv.toTree_root _) ih
  | orR1 _ ih => exact .orR1 (LBDeriv.toTree_root _) ih
  | ax h => exact .ax h
  | impL h _ ih => exact .impL h (LBDeriv.toTree_root _) ih
  | andL h _ ih => exact .andL h (LBDeriv.toTree_root _) ih
  | allL θ h _ ih => exact .allL θ h (LBDeriv.toTree_root _) ih
  | exR θ _ ih => exact .exR θ (LBDeriv.toTree_root _) ih

private lemma lbDeriv_cast_root {L : FirstOrder.Language.{u, v}} {V : Type w}
    {c : LPTree L V} {P' : LPProgram L V} {G' : GoalFormula L V}
    (d : LBDeriv c.root.1 c.root.2) (hc : c.root = (P', G')) :
    ∃ d' : LBDeriv P' G', d'.toTree = d.toTree := by
  cases c with
  | node _ _ _ =>
    dsimp only [LPTree.root] at d hc; obtain ⟨h1, h2⟩ := Prod.mk.inj hc
    exact ⟨d.cast h1 h2, LBDeriv.toTree_cast h1 h2 d⟩

private lemma isLBProof_to_lbDeriv {L : FirstOrder.Language.{u, v}} {V : Type w}
    {T : LPTree L V} (h : IsLBProof T) : ∃ D : LBDeriv T.root.1 T.root.2, D.toTree = T := by
  induction h with
  | impR hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.impR d', by simp [LBDeriv.toTree, hd', hd]⟩
  | andR hc₀ hc₁ _ _ ih₀ ih₁ =>
    obtain ⟨d₀, hd₀⟩ := ih₀; obtain ⟨d₁, hd₁⟩ := ih₁
    obtain ⟨d₀', hd₀'⟩ := lbDeriv_cast_root d₀ hc₀; obtain ⟨d₁', hd₁'⟩ := lbDeriv_cast_root d₁ hc₁
    exact ⟨.andR d₀' d₁', by simp [LBDeriv.toTree, hd₀', hd₁', hd₀, hd₁]⟩
  | orR0 hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.orR0 d', by simp [LBDeriv.toTree, hd', hd]⟩
  | orR1 hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.orR1 d', by simp [LBDeriv.toTree, hd', hd]⟩
  | ax hmem => exact ⟨.ax hmem, rfl⟩
  | impL hmem hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.impL hmem d', by simp [LBDeriv.toTree, hd', hd]⟩
  | andL hmem hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.andL hmem d', by simp [LBDeriv.toTree, hd', hd]⟩
  | allL θ hmem hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.allL θ hmem d', by simp [LBDeriv.toTree, hd', hd]⟩
  | exR θ hc _ ih =>
    obtain ⟨d, hd⟩ := ih; obtain ⟨d', hd'⟩ := lbDeriv_cast_root d hc
    exact ⟨.exR θ d', by simp [LBDeriv.toTree, hd', hd]⟩

/-- An unindexed tree is a valid `LB` proof tree if and only if it is the erasure of some
`LBDeriv`. -/
theorem isLBProof_iff_exists_lbDeriv {L : FirstOrder.Language.{u, v}} {V : Type w}
    (T : LPTree L V) :
    IsLBProof T ↔ ∃ (P : LPProgram L V) (G : GoalFormula L V) (D : LBDeriv P G), D.toTree = T := by
  constructor
  · intro h; rcases isLBProof_to_lbDeriv h with ⟨d, hd⟩; exact ⟨T.root.1, T.root.2, d, hd⟩
  · rintro ⟨_, _, d, rfl⟩; exact d.isLBProof


/-! ### Unification Algebra, Valuations, and Nominal-Free Formulas -/

section Unification

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}

/-- Valuation `σ_I` on enriched terms `L.Term (V ⊕ N)`, interpreting nominals by `I`. -/
def unifEvalTerm (I : N → L.Term V) (t : L.Term (V ⊕ N)) : L.Term V :=
  t.subst (Sum.elim Term.var I)
/-- Valuation `σ_I` on enriched atoms. -/
def unifEvalAtom (I : N → L.Term V) (A : LPAtom L (V ⊕ N)) : LPAtom L V :=
  A.subst (Sum.elim Term.var I)
/-- Valuation `σ_I` on enriched goal formulas. -/
def unifEvalGoal (I : N → L.Term V) (G : GoalFormula L (V ⊕ N)) : GoalFormula L V :=
  G.subst (Sum.elim Term.var I)
/-- Valuation `σ_I` on enriched definite clauses. -/
def unifEvalClause (I : N → L.Term V) (D : DefClause L (V ⊕ N)) : DefClause L V :=
  D.subst (Sum.elim Term.var I)
/-- Valuation `σ_I` on enriched programs. -/
def unifEvalProg (I : N → L.Term V) (P : LPProgram L (V ⊕ N)) : LPProgram L V :=
  LPProgram.subst P (Sum.elim Term.var I)
/-- Valuation `σ_I` on enriched queries. -/
def unifEvalQuery (I : N → L.Term V) (q : LPQuery L (V ⊕ N)) : LPQuery L V :=
  (unifEvalProg I q.1, unifEvalGoal I q.2)

theorem unifEvalTerm_def (I : N → L.Term V) (t : L.Term (V ⊕ N)) :
    unifEvalTerm I t = t.subst (Sum.elim Term.var I) := rfl
theorem unifEvalAtom_def (I : N → L.Term V) (A : LPAtom L (V ⊕ N)) :
    unifEvalAtom I A = A.subst (Sum.elim Term.var I) := rfl
theorem unifEvalAtom_mk (I : N → L.Term V) {n : ℕ} (r : L.Relations n)
    (ts : Fin n → L.Term (V ⊕ N)) :
    unifEvalAtom I (LPAtom.mk r ts) = ⟨r, fun i ↦ unifEvalTerm I (ts i)⟩ := rfl
theorem unifEvalClause_def (I : N → L.Term V) (D : DefClause L (V ⊕ N)) :
    unifEvalClause I D = D.subst (Sum.elim Term.var I) := rfl
theorem unifEvalProg_def (I : N → L.Term V) (P : LPProgram L (V ⊕ N)) :
    unifEvalProg I P = LPProgram.subst P (Sum.elim Term.var I) := rfl
theorem unifEvalQuery_def (I : N → L.Term V) (q : LPQuery L (V ⊕ N)) :
    unifEvalQuery I q = (unifEvalProg I q.1, unifEvalGoal I q.2) := rfl
theorem unifEvalQuery_mk (I : N → L.Term V) (P : LPProgram L (V ⊕ N)) (G : GoalFormula L (V ⊕ N)) :
    unifEvalQuery I (P, G) = (unifEvalProg I P, unifEvalGoal I G) := rfl

@[simp] theorem unifEvalTerm_var_inl (I : N → L.Term V) (v : V) :
    unifEvalTerm I (.var (.inl v)) = .var v := rfl
@[simp] theorem unifEvalTerm_var_inr (I : N → L.Term V) (n : N) :
    unifEvalTerm I (.var (.inr n)) = I n := rfl
@[simp] theorem unifEvalTerm_func (I : N → L.Term V) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term (V ⊕ N)) :
    unifEvalTerm I (.func f ts) = .func f (fun i ↦ unifEvalTerm I (ts i)) := rfl
@[simp] theorem unifEvalGoal_atom (I : N → L.Term V) (A : LPAtom L (V ⊕ N)) :
    unifEvalGoal I (.atom A) = .atom (unifEvalAtom I A) := rfl
@[simp] theorem unifEvalGoal_imp (I : N → L.Term V) (D : DefClause L (V ⊕ N))
    (G : GoalFormula L (V ⊕ N)) :
    unifEvalGoal I (.imp D G) = .imp (unifEvalClause I D) (unifEvalGoal I G) := rfl
@[simp] theorem unifEvalGoal_and (I : N → L.Term V) (G₀ G₁ : GoalFormula L (V ⊕ N)) :
    unifEvalGoal I (.and G₀ G₁) = .and (unifEvalGoal I G₀) (unifEvalGoal I G₁) := rfl
@[simp] theorem unifEvalGoal_or (I : N → L.Term V) (G₀ G₁ : GoalFormula L (V ⊕ N)) :
    unifEvalGoal I (.or G₀ G₁) = .or (unifEvalGoal I G₀) (unifEvalGoal I G₁) := rfl
@[simp] theorem unifEvalClause_atom (I : N → L.Term V) (A : LPAtom L (V ⊕ N)) :
    unifEvalClause I (.atom A) = .atom (unifEvalAtom I A) := rfl
@[simp] theorem unifEvalClause_imp (I : N → L.Term V) (G : GoalFormula L (V ⊕ N))
    (A : LPAtom L (V ⊕ N)) :
    unifEvalClause I (.imp G A) = .imp (unifEvalGoal I G) (unifEvalAtom I A) := rfl
@[simp] theorem unifEvalClause_and (I : N → L.Term V) (D₀ D₁ : DefClause L (V ⊕ N)) :
    unifEvalClause I (.and D₀ D₁) = .and (unifEvalClause I D₀) (unifEvalClause I D₁) := rfl
@[simp] theorem unifEvalProg_nil (I : N → L.Term V) :
    unifEvalProg I ([] : LPProgram L (V ⊕ N)) = [] := rfl
@[simp] theorem unifEvalProg_cons (I : N → L.Term V) (D : DefClause L (V ⊕ N))
    (P : LPProgram L (V ⊕ N)) :
    unifEvalProg I (D :: P) = unifEvalClause I D :: unifEvalProg I P := rfl
@[simp] theorem unifEvalTerm_relabel_inl (I : N → L.Term V) (t : L.Term V) :
    unifEvalTerm I (t.relabel Sum.inl) = t := by
  simp only [unifEvalTerm, term_relabel_eq_subst, term_subst_subst]; exact term_subst_var t
@[simp] theorem unifEvalAtom_subst_inl (I : N → L.Term V) (A : LPAtom L V) :
    unifEvalAtom I (A.subst (Term.var ∘ Sum.inl)) = A := by simp [unifEvalAtom]
@[simp] theorem unifEvalAtom_relabel_inl (I : N → L.Term V) (A : LPAtom L V) :
    unifEvalAtom I (A.relabel Sum.inl) = A := unifEvalAtom_subst_inl I A
@[simp] theorem unifEvalGoal_subst_inl (I : N → L.Term V) (G : GoalFormula L V) :
    unifEvalGoal I (G.subst (Term.var ∘ Sum.inl)) = G := by simp [unifEvalGoal]
@[simp] theorem unifEvalGoal_relabel_inl (I : N → L.Term V) (G : GoalFormula L V) :
    unifEvalGoal I (G.relabel Sum.inl) = G := unifEvalGoal_subst_inl I G
@[simp] theorem unifEvalClause_subst_inl (I : N → L.Term V) (D : DefClause L V) :
    unifEvalClause I (D.subst (Term.var ∘ Sum.inl)) = D := by simp [unifEvalClause]
@[simp] theorem unifEvalClause_relabel_inl (I : N → L.Term V) (D : DefClause L V) :
    unifEvalClause I (D.relabel Sum.inl) = D := unifEvalClause_subst_inl I D
@[simp] theorem unifEvalProg_subst_inl (I : N → L.Term V) (P : LPProgram L V) :
    unifEvalProg I (LPProgram.subst P (Term.var ∘ Sum.inl)) = P := by
  induction P <;> simp [unifEvalProg] at *
@[simp] theorem unifEvalProg_relabel_inl (I : N → L.Term V) (P : LPProgram L V) :
    unifEvalProg I (LPProgram.relabel Sum.inl P) = P := unifEvalProg_subst_inl I P
theorem mem_unifEvalProg_of_mem {I : N → L.Term V} {D : DefClause L (V ⊕ N)}
    {P : LPProgram L (V ⊕ N)} (h : D ∈ P) :
    unifEvalClause I D ∈ unifEvalProg I P := LPProgram.mem_subst_of_mem h _
/-- Predicate asserting that an enriched term contains no nominal labels `Sum.inr`. -/
def TermHasNoNominals : L.Term (V ⊕ N) → Prop
  | .var (.inl _) => True | .var (.inr _) => False | .func _ ts => ∀ i, TermHasNoNominals (ts i)
/-- Predicate asserting that an enriched atom contains no nominal labels. -/
def LPAtom.HasNoNominals (A : LPAtom L (V ⊕ N)) : Prop :=
  ∀ i : Fin A.arity, TermHasNoNominals (A.args i)

mutual
  /-- Predicate asserting that an enriched goal formula contains no nominal labels. -/
  def GoalFormula.HasNoNominals : GoalFormula L (V ⊕ N) → Prop
    | .atom A => A.HasNoNominals | .imp D G => D.HasNoNominals ∧ G.HasNoNominals
    | .and G₀ G₁ => G₀.HasNoNominals ∧ G₁.HasNoNominals
    | .or G₀ G₁ => G₀.HasNoNominals ∧ G₁.HasNoNominals

  /-- Predicate asserting that an enriched definite clause contains no nominal labels. -/
  def DefClause.HasNoNominals : DefClause L (V ⊕ N) → Prop
    | .atom A => A.HasNoNominals | .imp G A => G.HasNoNominals ∧ A.HasNoNominals
    | .and D₀ D₁ => D₀.HasNoNominals ∧ D₁.HasNoNominals
end

lemma termHasNoNominals_relabel_inl :
    ∀ (t : L.Term V), TermHasNoNominals (N := N) (t.relabel Sum.inl)
  | .var _ => trivial | .func _ ts => fun i ↦ termHasNoNominals_relabel_inl (ts i)

lemma atomHasNoNominals_relabel_inl (A : LPAtom L V) :
    (A.relabel (Sum.inl : V → V ⊕ N)).HasNoNominals := by
  cases A; intro i; dsimp only [LPAtom.relabel, LPAtom.subst]
  rw [← term_relabel_eq_subst]; exact termHasNoNominals_relabel_inl _

mutual
  /-- Relabeling along `Sum.inl` produces a nominal-free goal formula. -/
  theorem goalFormula_hasNoNominals_relabel_inl :
      ∀ (G : GoalFormula L V), (G.relabel (Sum.inl : V → V ⊕ N)).HasNoNominals
    | .atom A => atomHasNoNominals_relabel_inl A
    | .imp D G => ⟨defClause_hasNoNominals_relabel_inl D, goalFormula_hasNoNominals_relabel_inl G⟩
    | .and G₀ G₁ | .or G₀ G₁ =>
      ⟨goalFormula_hasNoNominals_relabel_inl G₀, goalFormula_hasNoNominals_relabel_inl G₁⟩

  /-- Relabeling along `Sum.inl` produces a nominal-free definite clause. -/
  theorem defClause_hasNoNominals_relabel_inl :
      ∀ (D : DefClause L V), (D.relabel (Sum.inl : V → V ⊕ N)).HasNoNominals
    | .atom A => atomHasNoNominals_relabel_inl A
    | .imp G A => ⟨goalFormula_hasNoNominals_relabel_inl G, atomHasNoNominals_relabel_inl A⟩
    | .and D₀ D₁ => ⟨defClause_hasNoNominals_relabel_inl D₀, defClause_hasNoNominals_relabel_inl D₁⟩
end

/-- Evaluating a substituted nominal-free term commutes with `σ_I` on object variables. -/
theorem unifEvalTerm_subst_of_hasNoNominals (I : N → L.Term V)
    (θ : V ⊕ N → L.Term (V ⊕ N)) {t : L.Term (V ⊕ N)} (ht : TermHasNoNominals t) :
    unifEvalTerm I (t.subst θ) =
      (unifEvalTerm I t).subst (fun v ↦ unifEvalTerm I (θ (.inl v))) := by
  induction t with
  | var x => cases x with | inl _ => rfl | inr _ => exact False.elim ht
  | func _ _ ih => simp only [Term.subst, unifEvalTerm]; congr 1; funext i; exact ih i (ht i)

/-- Evaluating a substituted nominal-free atom commutes with `σ_I` on object variables. -/
theorem unifEvalAtom_subst_of_hasNoNominals (I : N → L.Term V)
    (θ : V ⊕ N → L.Term (V ⊕ N)) {A : LPAtom L (V ⊕ N)} (hA : A.HasNoNominals) :
    unifEvalAtom I (A.subst θ) =
      (unifEvalAtom I A).subst (fun v ↦ unifEvalTerm I (θ (.inl v))) := by
  cases A; simp only [unifEvalAtom, LPAtom.subst, LPAtom.mk_eq_mk_iff, true_and]
  exact funext fun i ↦ unifEvalTerm_subst_of_hasNoNominals I θ (hA i)

mutual
  private lemma unifEvalGoal_subst_of_hasNoNominals_aux (I : N → L.Term V)
      (θ : V ⊕ N → L.Term (V ⊕ N)) : ∀ {G : GoalFormula L (V ⊕ N)}, G.HasNoNominals →
        unifEvalGoal I (G.subst θ) =
          (unifEvalGoal I G).subst (fun v ↦ unifEvalTerm I (θ (.inl v)))
    | .atom A, hA => by simp [unifEvalAtom_subst_of_hasNoNominals I θ hA]
    | .imp D G, ⟨hD, hG⟩ => by simp [unifEvalClause_subst_of_hasNoNominals_aux I θ hD,
        unifEvalGoal_subst_of_hasNoNominals_aux I θ hG]
    | .and G₀ G₁, ⟨h₀, h₁⟩ | .or G₀ G₁, ⟨h₀, h₁⟩ => by
      simp [unifEvalGoal_subst_of_hasNoNominals_aux I θ h₀,
        unifEvalGoal_subst_of_hasNoNominals_aux I θ h₁]

  private lemma unifEvalClause_subst_of_hasNoNominals_aux (I : N → L.Term V)
      (θ : V ⊕ N → L.Term (V ⊕ N)) : ∀ {D : DefClause L (V ⊕ N)}, D.HasNoNominals →
        unifEvalClause I (D.subst θ) =
          (unifEvalClause I D).subst (fun v ↦ unifEvalTerm I (θ (.inl v)))
    | .atom A, hA => by simp [unifEvalAtom_subst_of_hasNoNominals I θ hA]
    | .imp G A, ⟨hG, hA⟩ => by
      simp [unifEvalGoal_subst_of_hasNoNominals_aux I θ hG,
        unifEvalAtom_subst_of_hasNoNominals I θ hA]
    | .and D₀ D₁, ⟨h₀, h₁⟩ => by simp [unifEvalClause_subst_of_hasNoNominals_aux I θ h₀,
        unifEvalClause_subst_of_hasNoNominals_aux I θ h₁]
end

/-- Evaluating a substituted nominal-free goal commutes with `σ_I` on object variables. -/
theorem unifEvalGoal_subst_of_hasNoNominals (I : N → L.Term V)
    (θ : V ⊕ N → L.Term (V ⊕ N)) {G : GoalFormula L (V ⊕ N)} (hG : G.HasNoNominals) :
    unifEvalGoal I (G.subst θ) =
      (unifEvalGoal I G).subst (fun v ↦ unifEvalTerm I (θ (.inl v))) :=
  unifEvalGoal_subst_of_hasNoNominals_aux I θ hG

/-- Evaluating a substituted nominal-free clause commutes with `σ_I` on object variables. -/
theorem unifEvalClause_subst_of_hasNoNominals (I : N → L.Term V)
    (θ : V ⊕ N → L.Term (V ⊕ N)) {D : DefClause L (V ⊕ N)} (hD : D.HasNoNominals) :
    unifEvalClause I (D.subst θ) =
      (unifEvalClause I D).subst (fun v ↦ unifEvalTerm I (θ (.inl v))) :=
  unifEvalClause_subst_of_hasNoNominals_aux I θ hD

/-- Set of object variables `Sum.inl v` occurring in an enriched term. -/
def termObjVars : L.Term (V ⊕ N) → Set V
  | .var (.inl v) => {v}
  | .var (.inr _) => ∅
  | .func _ ts => ⋃ i, termObjVars (ts i)

/-- Set of nominal labels `Sum.inr n` occurring in an enriched term. -/
def termNominals : L.Term (V ⊕ N) → Set N
  | .var (.inl _) => ∅
  | .var (.inr n) => {n}
  | .func _ ts => ⋃ i, termNominals (ts i)

/-- Set of object variables occurring in an enriched atom. -/
def atomObjVars (A : LPAtom L (V ⊕ N)) : Set V := ⋃ i : Fin A.arity, termObjVars (A.args i)
/-- Set of nominal labels occurring in an enriched atom. -/
def atomNominals (A : LPAtom L (V ⊕ N)) : Set N := ⋃ i : Fin A.arity, termNominals (A.args i)

theorem termObjVars_var_inl (v : V) :
    termObjVars (Term.var (.inl v) : L.Term (V ⊕ N)) = {v} := rfl
theorem termObjVars_var_inr (n : N) :
    termObjVars (Term.var (.inr n) : L.Term (V ⊕ N)) = ∅ := rfl
theorem termObjVars_func {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term (V ⊕ N)) :
    termObjVars (.func f ts) = ⋃ i, termObjVars (ts i) := rfl
theorem termNominals_var_inl (v : V) :
    termNominals (Term.var (.inl v) : L.Term (V ⊕ N)) = ∅ := rfl
theorem termNominals_var_inr (n : N) :
    termNominals (Term.var (.inr n) : L.Term (V ⊕ N)) = {n} := rfl
theorem termNominals_func {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term (V ⊕ N)) :
    termNominals (.func f ts) = ⋃ i, termNominals (ts i) := rfl
theorem atomObjVars_def (A : LPAtom L (V ⊕ N)) :
    atomObjVars A = ⋃ i : Fin A.arity, termObjVars (A.args i) := rfl
theorem atomNominals_def (A : LPAtom L (V ⊕ N)) :
    atomNominals A = ⋃ i : Fin A.arity, termNominals (A.args i) := rfl

mutual
  /-- Set of object variables occurring in an enriched goal formula. -/
  def goalObjVars : GoalFormula L (V ⊕ N) → Set V
    | .atom A => atomObjVars A
    | .imp D G => clauseObjVars D ∪ goalObjVars G
    | .and G₀ G₁ | .or G₀ G₁ => goalObjVars G₀ ∪ goalObjVars G₁
  /-- Set of object variables occurring in an enriched definite clause. -/
  def clauseObjVars : DefClause L (V ⊕ N) → Set V
    | .atom A => atomObjVars A
    | .imp G A => goalObjVars G ∪ atomObjVars A
    | .and D₀ D₁ => clauseObjVars D₀ ∪ clauseObjVars D₁
end

mutual
  /-- Set of nominal labels occurring in an enriched goal formula. -/
  def goalNominals : GoalFormula L (V ⊕ N) → Set N
    | .atom A => atomNominals A
    | .imp D G => clauseNominals D ∪ goalNominals G
    | .and G₀ G₁ | .or G₀ G₁ => goalNominals G₀ ∪ goalNominals G₁
  /-- Set of nominal labels occurring in an enriched definite clause. -/
  def clauseNominals : DefClause L (V ⊕ N) → Set N
    | .atom A => atomNominals A
    | .imp G A => goalNominals G ∪ atomNominals A
    | .and D₀ D₁ => clauseNominals D₀ ∪ clauseNominals D₁
end

/-- Set of object variables occurring in an enriched program. -/
def progObjVars : LPProgram L (V ⊕ N) → Set V
  | [] => ∅ | D :: P => clauseObjVars D ∪ progObjVars P
/-- Set of nominal labels occurring in an enriched program. -/
def progNominals : LPProgram L (V ⊕ N) → Set N
  | [] => ∅ | D :: P => clauseNominals D ∪ progNominals P
/-- Set of nominal labels occurring in an enriched query. -/
def queryNominals (q : LPQuery L (V ⊕ N)) : Set N := progNominals q.1 ∪ goalNominals q.2

theorem progNominals_nil : progNominals ([] : LPProgram L (V ⊕ N)) = ∅ := rfl
theorem progNominals_cons (D : DefClause L (V ⊕ N)) (P : LPProgram L (V ⊕ N)) :
    progNominals (D :: P) = clauseNominals D ∪ progNominals P := rfl
theorem queryNominals_def (q : LPQuery L (V ⊕ N)) :
    queryNominals q = progNominals q.1 ∪ goalNominals q.2 := rfl
theorem queryNominals_mk (P : LPProgram L (V ⊕ N)) (G : GoalFormula L (V ⊕ N)) :
    queryNominals (P, G) = progNominals P ∪ goalNominals G := rfl

@[simp] theorem mem_progNominals_iff {P : LPProgram L (V ⊕ N)} {n : N} :
    n ∈ progNominals P ↔ ∃ D ∈ P, n ∈ clauseNominals D := by
  induction P with
  | nil => simp [progNominals]
  | cons D' P ih =>
    simp only [progNominals, Set.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨D'', hmem, hn⟩)
      · exact ⟨D', Or.inl rfl, h⟩
      · exact ⟨D'', Or.inr hmem, hn⟩
    · rintro ⟨D'', rfl | hmem, hn⟩
      · exact Or.inl hn
      · exact Or.inr ⟨D'', hmem, hn⟩

/-- Pure nominal substitution `ρ` replacing object variables `v` by nominal labels `ρ v` while
fixing existing nominal labels. -/
def nominalSubst (ρ : V → N) : V ⊕ N → L.Term (V ⊕ N) :=
  Sum.elim (fun v ↦ .var (.inr (ρ v))) (fun n ↦ .var (.inr n))

theorem nominalSubst_def (ρ : V → N) :
    nominalSubst (L := L) ρ = Sum.elim (fun v ↦ .var (.inr (ρ v))) (fun n ↦ .var (.inr n)) :=
  rfl
theorem nominalSubst_inl (ρ : V → N) (v : V) :
    nominalSubst (L := L) ρ (.inl v) = .var (.inr (ρ v)) := rfl
theorem nominalSubst_inr (ρ : V → N) (n : N) :
    nominalSubst (L := L) ρ (.inr n) = .var (.inr n) := rfl

/-- Freshness and injectivity side-condition for nominal substitutions in `LB ⊕ U`: every object
variable in `vars` maps injectively to a nominal outside `used`. -/
def FreshNominalFor (vars : Set V) (used : Set N) (ρ : V → N) : Prop :=
  Set.InjOn ρ vars ∧ ∀ v ∈ vars, ρ v ∉ used

theorem FreshNominalFor.mono {vars₁ vars₂ : Set V} {used₁ used₂ : Set N} {ρ : V → N}
    (hv : vars₁ ⊆ vars₂) (hu : used₁ ⊆ used₂) (h : FreshNominalFor vars₂ used₂ ρ) :
    FreshNominalFor vars₁ used₁ ρ :=
  ⟨h.1.mono hv, fun v hv₁ hmem ↦ h.2 v (hv hv₁) (hu hmem)⟩

/-- Predicate asserting that an enriched term contains no object variables `Sum.inl`. -/
def TermHasNoObjVars : L.Term (V ⊕ N) → Prop
  | .var (.inl _) => False | .var (.inr _) => True | .func _ ts => ∀ i, TermHasNoObjVars (ts i)
/-- Predicate asserting that an enriched atom contains no object variables. -/
def LPAtom.HasNoObjVars (A : LPAtom L (V ⊕ N)) : Prop :=
  ∀ i : Fin A.arity, TermHasNoObjVars (A.args i)

mutual
  /-- Predicate asserting that an enriched goal formula contains no object variables. -/
  def GoalFormula.HasNoObjVars : GoalFormula L (V ⊕ N) → Prop
    | .atom A => A.HasNoObjVars | .imp D G => D.HasNoObjVars ∧ G.HasNoObjVars
    | .and G₀ G₁ | .or G₀ G₁ => G₀.HasNoObjVars ∧ G₁.HasNoObjVars
  /-- Predicate asserting that an enriched definite clause contains no object variables. -/
  def DefClause.HasNoObjVars : DefClause L (V ⊕ N) → Prop
    | .atom A => A.HasNoObjVars | .imp G A => G.HasNoObjVars ∧ A.HasNoObjVars
    | .and D₀ D₁ => D₀.HasNoObjVars ∧ D₁.HasNoObjVars
end

lemma termHasNoObjVars_nominalSubst (ρ : V → N) :
    ∀ (t : L.Term (V ⊕ N)), TermHasNoObjVars (t.subst (nominalSubst ρ))
  | .var (.inl _) | .var (.inr _) => trivial
  | .func _ ts => fun i ↦ termHasNoObjVars_nominalSubst ρ (ts i)
lemma atomHasNoObjVars_nominalSubst (ρ : V → N) (A : LPAtom L (V ⊕ N)) :
    (A.subst (nominalSubst ρ)).HasNoObjVars := fun i ↦ termHasNoObjVars_nominalSubst ρ (A.args i)

mutual
  /-- Applying `nominalSubst ρ` eliminates all object variables from a goal formula. -/
  theorem goalFormula_hasNoObjVars_nominalSubst (ρ : V → N) :
      ∀ (G : GoalFormula L (V ⊕ N)), (G.subst (nominalSubst ρ)).HasNoObjVars
    | .atom A => atomHasNoObjVars_nominalSubst ρ A
    | .imp D G =>
      ⟨defClause_hasNoObjVars_nominalSubst ρ D, goalFormula_hasNoObjVars_nominalSubst ρ G⟩
    | .and G₀ G₁ | .or G₀ G₁ =>
      ⟨goalFormula_hasNoObjVars_nominalSubst ρ G₀, goalFormula_hasNoObjVars_nominalSubst ρ G₁⟩
  /-- Applying `nominalSubst ρ` eliminates all object variables from a definite clause. -/
  theorem defClause_hasNoObjVars_nominalSubst (ρ : V → N) :
      ∀ (D : DefClause L (V ⊕ N)), (D.subst (nominalSubst ρ)).HasNoObjVars
    | .atom A => atomHasNoObjVars_nominalSubst ρ A
    | .imp G A => ⟨goalFormula_hasNoObjVars_nominalSubst ρ G, atomHasNoObjVars_nominalSubst ρ A⟩
    | .and D₀ D₁ =>
      ⟨defClause_hasNoObjVars_nominalSubst ρ D₀, defClause_hasNoObjVars_nominalSubst ρ D₁⟩
end

lemma unifEvalTerm_subst_of_hasNoObjVars (I : N → L.Term V) (θ : V ⊕ N → L.Term (V ⊕ N))
    {t : L.Term (V ⊕ N)} (ht : TermHasNoObjVars t) : unifEvalTerm I (t.subst θ) =
      unifEvalTerm I (t.subst (fun | .inl v => .var (.inl v) | .inr n => θ (.inr n))) := by
  induction t with
  | var x => cases x with | inl _ => exact False.elim ht | inr _ => rfl
  | func _ _ ih => simp only [Term.subst, unifEvalTerm]; congr 1; funext i; exact ih i (ht i)

lemma unifEvalTerm_nominalSubst_of_hasNoObjVars (I : N → L.Term V) (ρ : V → N)
    {t : L.Term (V ⊕ N)} (ht : TermHasNoObjVars t) :
    unifEvalTerm I (t.subst (nominalSubst ρ)) = (unifEvalTerm I t).subst Term.var := by
  rw [unifEvalTerm_subst_of_hasNoObjVars I (nominalSubst ρ) ht, term_subst_var]; congr 1
  induction t with
  | var x => cases x with | inl _ => exact False.elim ht | inr _ => rfl
  | func _ _ ih => simp only [Term.subst]; congr 1; funext i; exact ih i (ht i)

lemma unifEvalAtom_nominalSubst_of_hasNoObjVars (I : N → L.Term V) (ρ : V → N)
    {A : LPAtom L (V ⊕ N)} (hA : A.HasNoObjVars) :
    unifEvalAtom I (A.subst (nominalSubst ρ)) = (unifEvalAtom I A).subst Term.var := by
  cases A; simp only [unifEvalAtom, LPAtom.subst, LPAtom.mk_eq_mk_iff, true_and]
  exact funext fun i ↦ unifEvalTerm_nominalSubst_of_hasNoObjVars I ρ (hA i)

mutual
  private lemma unifEvalGoal_nominalSubst_of_hasNoObjVars_aux (I : N → L.Term V) (ρ : V → N) :
      ∀ {G : GoalFormula L (V ⊕ N)}, G.HasNoObjVars →
        unifEvalGoal I (G.subst (nominalSubst ρ)) = (unifEvalGoal I G).subst Term.var
    | .atom A, hA => by simp [unifEvalAtom_nominalSubst_of_hasNoObjVars I ρ hA]
    | .imp D G, ⟨hD, hG⟩ => by simp [unifEvalClause_nominalSubst_of_hasNoObjVars_aux I ρ hD,
        unifEvalGoal_nominalSubst_of_hasNoObjVars_aux I ρ hG]
    | .and G₀ G₁, ⟨h₀, h₁⟩ | .or G₀ G₁, ⟨h₀, h₁⟩ => by
      simp [unifEvalGoal_nominalSubst_of_hasNoObjVars_aux I ρ h₀,
        unifEvalGoal_nominalSubst_of_hasNoObjVars_aux I ρ h₁]
  private lemma unifEvalClause_nominalSubst_of_hasNoObjVars_aux (I : N → L.Term V) (ρ : V → N) :
      ∀ {D : DefClause L (V ⊕ N)}, D.HasNoObjVars →
        unifEvalClause I (D.subst (nominalSubst ρ)) = (unifEvalClause I D).subst Term.var
    | .atom A, hA => by simp [unifEvalAtom_nominalSubst_of_hasNoObjVars I ρ hA]
    | .imp G A, ⟨hG, hA⟩ => by simp [unifEvalGoal_nominalSubst_of_hasNoObjVars_aux I ρ hG,
        unifEvalAtom_nominalSubst_of_hasNoObjVars I ρ hA]
    | .and D₀ D₁, ⟨h₀, h₁⟩ => by simp [unifEvalClause_nominalSubst_of_hasNoObjVars_aux I ρ h₀,
        unifEvalClause_nominalSubst_of_hasNoObjVars_aux I ρ h₁]
end

/-- A pure enriched formula (`HasNoNominals ∨ HasNoObjVars`) transforms commutatively under
`nominalSubst ρ` followed by `σ_I`. -/
theorem unifEvalGoal_nominalSubst_of_pure (I : N → L.Term V) (ρ : V → N)
    {G : GoalFormula L (V ⊕ N)} (hG : G.HasNoNominals ∨ G.HasNoObjVars) :
    ∃ θ : V → L.Term V, unifEvalGoal I (G.subst (nominalSubst ρ)) = (unifEvalGoal I G).subst θ :=
  hG.elim
    (fun h ↦ ⟨fun v ↦ I (ρ v), unifEvalGoal_subst_of_hasNoNominals I (nominalSubst ρ) h⟩)
    (fun h ↦ ⟨Term.var, unifEvalGoal_nominalSubst_of_hasNoObjVars_aux I ρ h⟩)

/-- A pure enriched clause (`HasNoNominals ∨ HasNoObjVars`) transforms commutatively under
`nominalSubst ρ` followed by `σ_I`. -/
theorem unifEvalClause_nominalSubst_of_pure (I : N → L.Term V) (ρ : V → N)
    {D : DefClause L (V ⊕ N)} (hD : D.HasNoNominals ∨ D.HasNoObjVars) :
    ∃ θ : V → L.Term V,
      unifEvalClause I (D.subst (nominalSubst ρ)) = (unifEvalClause I D).subst θ :=
  hD.elim
    (fun h ↦ ⟨fun v ↦ I (ρ v), unifEvalClause_subst_of_hasNoNominals I (nominalSubst ρ) h⟩)
    (fun h ↦ ⟨Term.var, unifEvalClause_nominalSubst_of_hasNoObjVars_aux I ρ h⟩)

/-! ### Atom Unification Constraints and Disjunctive-Matching Erratum -/

/-- Repaired conjunctive atom-unification side condition `A ≡ B` under nominal interpretation `I`:
the two atoms have the same arity and relation symbol and agree on every argument position. -/
def AtomUnifyEq (A B : LPAtom L (V ⊕ N)) (I : N → L.Term V) : Prop :=
  ∃ h : A.arity = B.arity, h ▸ A.rel = B.rel ∧
    ∀ i : Fin A.arity, unifEvalTerm I (A.args i) = unifEvalTerm I (B.args (Fin.cast h i))


/-- Conjunctive unification holds if and only if the evaluated atoms are equal. -/
theorem atomUnifyEq_iff_unifEvalAtom_eq (A B : LPAtom L (V ⊕ N)) (I : N → L.Term V) :
    AtomUnifyEq A B I ↔ unifEvalAtom I A = unifEvalAtom I B := by
  cases A; cases B; simp only [AtomUnifyEq, unifEvalAtom, LPAtom.subst, LPAtom.ext_iff]; rfl

/-- Repaired axiom side condition `⅋_{A ∈ P s.t. A ~ B} (A ≡ B)`. -/
def axConstraint (P : LPProgram L (V ⊕ N)) (B : LPAtom L (V ⊕ N)) (I : N → L.Term V) : Prop :=
  match P with
  | [] => False
  | .atom A :: rest => (A.Similar B ∧ AtomUnifyEq A B I) ∨ axConstraint rest B I
  | _ :: rest => axConstraint rest B I

/-- Equivalently, `axConstraint P B I` holds when some atomic clause in `P` unifies with `B`. -/
@[simp] theorem axConstraint_iff (P : LPProgram L (V ⊕ N)) (B : LPAtom L (V ⊕ N))
    (I : N → L.Term V) :
    axConstraint P B I ↔ ∃ A, DefClause.atom A ∈ P ∧ AtomUnifyEq A B I := by
  induction P with
  | nil => simp [axConstraint]
  | cons D rest ih =>
    cases D with
    | atom A =>
      simp only [axConstraint, ih, List.mem_cons, DefClause.atom.injEq]
      constructor
      · rintro (⟨_, hEq⟩ | ⟨A', hmem, hEq⟩)
        · exact ⟨A, Or.inl rfl, hEq⟩
        · exact ⟨A', Or.inr hmem, hEq⟩
      · rintro ⟨A', rfl | hmem, hEq⟩
        · exact Or.inl ⟨⟨hEq.1, hEq.2.1⟩, hEq⟩
        · exact Or.inr ⟨A', hmem, hEq⟩
    | imp _ _ | and _ _ => simp [axConstraint, ih]


end Unification

/-! ### Constraint Calculus `LB ⊕ U` and Proposition 7.7 -/

/-- Reduction trees in the constraint system `LB ⊕ U` using nominal variables `V ⊕ N`, where
quantifier steps introduce fresh nominal labels `ρ : V → N` for object variables. -/
inductive LBUDeriv {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z} :
    LPProgram L (V ⊕ N) → GoalFormula L (V ⊕ N) → Type (max u v w z)
  | impR {P D G} : LBUDeriv (D :: P) G → LBUDeriv P (.imp D G)
  | andR {P G₀ G₁} : LBUDeriv P G₀ → LBUDeriv P G₁ → LBUDeriv P (.and G₀ G₁)
  | orR0 {P G₀ G₁} : LBUDeriv P G₀ → LBUDeriv P (.or G₀ G₁)
  | orR1 {P G₀ G₁} : LBUDeriv P G₁ → LBUDeriv P (.or G₀ G₁)
  | ax {P B} : LBUDeriv P (.atom B)
  | impL {P G A B} : DefClause.imp G A ∈ P → LBUDeriv P G → LBUDeriv P (.atom B)
  | andL {P D₀ D₁ A} :
      DefClause.and D₀ D₁ ∈ P → LBUDeriv (D₀ :: D₁ :: P) (.atom A) → LBUDeriv P (.atom A)
  | allL {P D A} (ρ : V → N) :
      D ∈ P → FreshNominalFor (clauseObjVars D) (queryNominals (P, .atom A)) ρ →
      LBUDeriv (D.subst (nominalSubst ρ) :: P) (.atom A) → LBUDeriv P (.atom A)
  | exR {P G} (ρ : V → N) :
      FreshNominalFor (goalObjVars G) (queryNominals (P, G)) ρ →
      LBUDeriv P (G.subst (nominalSubst ρ)) → LBUDeriv P G

section FaithfulnessAdequacy

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}

/-- Casts the indices of an `LB ⊕ U` reduction along equalities. -/
def LBUDeriv.cast {P₁ P₂ : LPProgram L (V ⊕ N)} {G₁ G₂ : GoalFormula L (V ⊕ N)}
    (hP : P₁ = P₂) (hG : G₁ = G₂) (R : LBUDeriv P₁ G₁) : LBUDeriv P₂ G₂ := hP ▸ hG ▸ R

/-- Conjunction of all unification side conditions generated by a reduction `R` under `I`. -/
def LBUDeriv.Satisfies (I : N → L.Term V) :
    ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}, LBUDeriv P G → Prop
  | _, _, .impR d => d.Satisfies I
  | _, _, .andR d₀ d₁ => d₀.Satisfies I ∧ d₁.Satisfies I
  | _, _, .orR0 d => d.Satisfies I | _, _, .orR1 d => d.Satisfies I
  | P, _, .ax (B := B) => axConstraint P B I
  | _, _, .impL (A := A) (B := B) _ d => d.Satisfies I ∧ AtomUnifyEq A B I
  | _, _, .andL _ d => d.Satisfies I | _, _, .allL _ _ _ d => d.Satisfies I
  | _, _, .exR _ _ d => d.Satisfies I

@[simp] theorem LBUDeriv.satisfies_impR {P : LPProgram L (V ⊕ N)} {D : DefClause L (V ⊕ N)}
    {G : GoalFormula L (V ⊕ N)} (d : LBUDeriv (D :: P) G) (I : N → L.Term V) :
    (LBUDeriv.impR d).Satisfies I ↔ d.Satisfies I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_andR_iff {P : LPProgram L (V ⊕ N)}
    {G₀ G₁ : GoalFormula L (V ⊕ N)} (d₀ : LBUDeriv P G₀) (d₁ : LBUDeriv P G₁)
    (I : N → L.Term V) :
    (LBUDeriv.andR d₀ d₁).Satisfies I ↔ d₀.Satisfies I ∧ d₁.Satisfies I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_orR0 {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (d : LBUDeriv P G₀) (I : N → L.Term V) :
    (LBUDeriv.orR0 (G₁ := G₁) d).Satisfies I ↔ d.Satisfies I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_orR1 {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (d : LBUDeriv P G₁) (I : N → L.Term V) :
    (LBUDeriv.orR1 (G₀ := G₀) d).Satisfies I ↔ d.Satisfies I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_ax {P : LPProgram L (V ⊕ N)} {B : LPAtom L (V ⊕ N)}
    (I : N → L.Term V) :
    (LBUDeriv.ax (P := P) (B := B)).Satisfies I ↔ axConstraint P B I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_impL_iff {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    {A B : LPAtom L (V ⊕ N)} (hmem : DefClause.imp G A ∈ P) (d : LBUDeriv P G)
    (I : N → L.Term V) :
    (LBUDeriv.impL (B := B) hmem d).Satisfies I ↔ d.Satisfies I ∧ AtomUnifyEq A B I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_andL {P : LPProgram L (V ⊕ N)} {D₀ D₁ : DefClause L (V ⊕ N)}
    {A : LPAtom L (V ⊕ N)} (hmem : DefClause.and D₀ D₁ ∈ P)
    (d : LBUDeriv (D₀ :: D₁ :: P) (.atom A)) (I : N → L.Term V) :
    (LBUDeriv.andL hmem d).Satisfies I ↔ d.Satisfies I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_allL {P : LPProgram L (V ⊕ N)} {D : DefClause L (V ⊕ N)}
    {A : LPAtom L (V ⊕ N)} (ρ : V → N) (hmem : D ∈ P)
    (hf : FreshNominalFor (clauseObjVars D) (queryNominals (P, .atom A)) ρ)
    (d : LBUDeriv (D.subst (nominalSubst ρ) :: P) (.atom A)) (I : N → L.Term V) :
    (LBUDeriv.allL ρ hmem hf d).Satisfies I ↔ d.Satisfies I := Iff.rfl
@[simp] theorem LBUDeriv.satisfies_exR {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    (ρ : V → N) (hf : FreshNominalFor (goalObjVars G) (queryNominals (P, G)) ρ)
    (d : LBUDeriv P (G.subst (nominalSubst ρ))) (I : N → L.Term V) :
    (LBUDeriv.exR ρ hf d).Satisfies I ↔ d.Satisfies I := Iff.rfl

/-- Erases an `LB ⊕ U` reduction to its underlying tree of enriched sequents. -/
def LBUDeriv.toTree :
    ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}, LBUDeriv P G → LPTree L (V ⊕ N)
  | P, _, .impR (D := D) (G := G) d => .node .impR (P, .imp D G) [d.toTree]
  | P, _, .andR (G₀ := G₀) (G₁ := G₁) d₀ d₁ => .node .andR (P, .and G₀ G₁) [d₀.toTree, d₁.toTree]
  | P, _, .orR0 (G₀ := G₀) (G₁ := G₁) d => .node .orR0 (P, .or G₀ G₁) [d.toTree]
  | P, _, .orR1 (G₀ := G₀) (G₁ := G₁) d => .node .orR1 (P, .or G₀ G₁) [d.toTree]
  | P, _, .ax (B := B) => .node .ax (P, .atom B) []
  | P, _, .impL (B := B) _ d => .node .impL (P, .atom B) [d.toTree]
  | P, _, .andL (A := A) _ d => .node .andL (P, .atom A) [d.toTree]
  | P, _, .allL (A := A) _ _ _ d => .node .allL (P, .atom A) [d.toTree]
  | P, G, .exR _ _ d => .node .exR (P, G) [d.toTree]

@[simp] theorem LBUDeriv.toTree_root {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    (R : LBUDeriv P G) : R.toTree.root = (P, G) := by cases R <;> rfl
@[simp] theorem LBUDeriv.toTree_impR {P : LPProgram L (V ⊕ N)} {D : DefClause L (V ⊕ N)}
    {G : GoalFormula L (V ⊕ N)} (d : LBUDeriv (D :: P) G) :
    (LBUDeriv.impR d).toTree = .node .impR (P, .imp D G) [d.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_andR {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (d₀ : LBUDeriv P G₀) (d₁ : LBUDeriv P G₁) :
    (LBUDeriv.andR d₀ d₁).toTree = .node .andR (P, .and G₀ G₁) [d₀.toTree, d₁.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_orR0 {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (d : LBUDeriv P G₀) :
    (LBUDeriv.orR0 (G₁ := G₁) d).toTree = .node .orR0 (P, .or G₀ G₁) [d.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_orR1 {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (d : LBUDeriv P G₁) :
    (LBUDeriv.orR1 (G₀ := G₀) d).toTree = .node .orR1 (P, .or G₀ G₁) [d.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_ax {P : LPProgram L (V ⊕ N)} {B : LPAtom L (V ⊕ N)} :
    (LBUDeriv.ax (P := P) (B := B)).toTree = .node .ax (P, .atom B) [] := rfl
@[simp] theorem LBUDeriv.toTree_impL {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    {A B : LPAtom L (V ⊕ N)} (hmem : DefClause.imp G A ∈ P) (d : LBUDeriv P G) :
    (LBUDeriv.impL (B := B) hmem d).toTree = .node .impL (P, .atom B) [d.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_andL {P : LPProgram L (V ⊕ N)} {D₀ D₁ : DefClause L (V ⊕ N)}
    {A : LPAtom L (V ⊕ N)} (hmem : DefClause.and D₀ D₁ ∈ P)
    (d : LBUDeriv (D₀ :: D₁ :: P) (.atom A)) :
    (LBUDeriv.andL hmem d).toTree = .node .andL (P, .atom A) [d.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_allL {P : LPProgram L (V ⊕ N)} {D : DefClause L (V ⊕ N)}
    {A : LPAtom L (V ⊕ N)} (ρ : V → N) (hmem : D ∈ P)
    (hf : FreshNominalFor (clauseObjVars D) (queryNominals (P, .atom A)) ρ)
    (d : LBUDeriv (D.subst (nominalSubst ρ) :: P) (.atom A)) :
    (LBUDeriv.allL ρ hmem hf d).toTree = .node .allL (P, .atom A) [d.toTree] := rfl
@[simp] theorem LBUDeriv.toTree_exR {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    (ρ : V → N) (hf : FreshNominalFor (goalObjVars G) (queryNominals (P, G)) ρ)
    (d : LBUDeriv P (G.subst (nominalSubst ρ))) :
    (LBUDeriv.exR ρ hf d).toTree = .node .exR (P, G) [d.toTree] := rfl

/-- Evaluates an `LB ⊕ U` reduction tree pointwise under `σ_I` after deleting constraints. -/
def LBUDeriv.evalTree (I : N → L.Term V) {P : LPProgram L (V ⊕ N)}
    {G : GoalFormula L (V ⊕ N)} (R : LBUDeriv P G) : LPTree L V := R.toTree.map (unifEvalQuery I)

theorem LBUDeriv.evalTree_def (I : N → L.Term V) {P : LPProgram L (V ⊕ N)}
    {G : GoalFormula L (V ⊕ N)} (R : LBUDeriv P G) :
    R.evalTree I = R.toTree.map (unifEvalQuery I) := rfl

@[simp] theorem LBUDeriv.satisfies_cast {P₁ P₂ : LPProgram L (V ⊕ N)}
    {G₁ G₂ : GoalFormula L (V ⊕ N)} (hP : P₁ = P₂) (hG : G₁ = G₂)
    (R : LBUDeriv P₁ G₁) (I : N → L.Term V) :
    (R.cast hP hG).Satisfies I ↔ R.Satisfies I := by subst hP hG; rfl
@[simp] theorem LBUDeriv.evalTree_cast {P₁ P₂ : LPProgram L (V ⊕ N)}
    {G₁ G₂ : GoalFormula L (V ⊕ N)} (hP : P₁ = P₂) (hG : G₁ = G₂)
    (R : LBUDeriv P₁ G₁) (I : N → L.Term V) :
    (R.cast hP hG).evalTree I = R.evalTree I := by subst hP hG; rfl
/-- Extracts both conjuncts from a conjunction reduction's constraint satisfaction. -/
theorem LBUDeriv.satisfies_andR {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    {d₀ : LBUDeriv P G₀} {d₁ : LBUDeriv P G₁} {I : N → L.Term V}
    (h : (LBUDeriv.andR d₀ d₁).Satisfies I) : d₀.Satisfies I ∧ d₁.Satisfies I := h
/-- Extracts premise satisfaction and head unification from a backchaining reduction. -/
theorem LBUDeriv.satisfies_impL {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    {A B : LPAtom L (V ⊕ N)} {hmem : DefClause.imp G A ∈ P} {d : LBUDeriv P G}
    {I : N → L.Term V} (h : (LBUDeriv.impL (B := B) hmem d).Satisfies I) :
    d.Satisfies I ∧ AtomUnifyEq A B I := h

/-- Purity predicate: every formula in the query has either no nominals or no object variables. -/
def IsPureEnrichedQuery (P : LPProgram L (V ⊕ N)) (G : GoalFormula L (V ⊕ N)) : Prop :=
  (∀ D ∈ P, D.HasNoNominals ∨ D.HasNoObjVars) ∧ (G.HasNoNominals ∨ G.HasNoObjVars)

lemma isPure_impR {P : LPProgram L (V ⊕ N)} {D : DefClause L (V ⊕ N)}
    {G : GoalFormula L (V ⊕ N)} (h : IsPureEnrichedQuery P (.imp D G)) :
    IsPureEnrichedQuery (D :: P) G := by
  have hD : D.HasNoNominals ∨ D.HasNoObjVars := h.2.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1)
  have hG : G.HasNoNominals ∨ G.HasNoObjVars := h.2.elim (fun x ↦ Or.inl x.2) (fun x ↦ Or.inr x.2)
  exact ⟨fun D' hmem ↦ (List.mem_cons.mp hmem).elim (fun e ↦ e ▸ hD) (h.1 _), hG⟩

lemma isPure_andR {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (h : IsPureEnrichedQuery P (.and G₀ G₁)) :
    IsPureEnrichedQuery P G₀ ∧ IsPureEnrichedQuery P G₁ :=
  ⟨⟨h.1, h.2.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1)⟩,
    ⟨h.1, h.2.elim (fun x ↦ Or.inl x.2) (fun x ↦ Or.inr x.2)⟩⟩

lemma isPure_orR {P : LPProgram L (V ⊕ N)} {G₀ G₁ : GoalFormula L (V ⊕ N)}
    (h : IsPureEnrichedQuery P (.or G₀ G₁)) :
    IsPureEnrichedQuery P G₀ ∧ IsPureEnrichedQuery P G₁ :=
  ⟨⟨h.1, h.2.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1)⟩,
    ⟨h.1, h.2.elim (fun x ↦ Or.inl x.2) (fun x ↦ Or.inr x.2)⟩⟩

lemma isPure_impL {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    {A B : LPAtom L (V ⊕ N)} (hmem : DefClause.imp G A ∈ P)
    (h : IsPureEnrichedQuery P (.atom B)) : IsPureEnrichedQuery P G :=
  ⟨h.1, (h.1 _ hmem).elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1)⟩

lemma isPure_andL {P : LPProgram L (V ⊕ N)} {D₀ D₁ : DefClause L (V ⊕ N)}
    {A : LPAtom L (V ⊕ N)} (hmem : DefClause.and D₀ D₁ ∈ P)
    (h : IsPureEnrichedQuery P (.atom A)) : IsPureEnrichedQuery (D₀ :: D₁ :: P) (.atom A) := by
  have h0 : D₀.HasNoNominals ∨ D₀.HasNoObjVars :=
    (h.1 _ hmem).elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1)
  have h1 : D₁.HasNoNominals ∨ D₁.HasNoObjVars :=
    (h.1 _ hmem).elim (fun x ↦ Or.inl x.2) (fun x ↦ Or.inr x.2)
  refine ⟨fun D' hm ↦ ?_, h.2⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h0
  · exact (List.mem_cons.mp hm).elim (fun e ↦ e ▸ h1) (h.1 _)

lemma isPure_allL {P : LPProgram L (V ⊕ N)} {D : DefClause L (V ⊕ N)}
    {A : LPAtom L (V ⊕ N)} (ρ : V → N) (h : IsPureEnrichedQuery P (.atom A)) :
    IsPureEnrichedQuery (D.subst (nominalSubst ρ) :: P) (.atom A) :=
  ⟨fun _ hm ↦ (List.mem_cons.mp hm).elim
    (fun e ↦ e ▸ Or.inr (defClause_hasNoObjVars_nominalSubst ρ D)) (h.1 _), h.2⟩

lemma isPure_exR {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)} (ρ : V → N)
    (h : IsPureEnrichedQuery P G) : IsPureEnrichedQuery P (G.subst (nominalSubst ρ)) :=
  ⟨h.1, Or.inr (goalFormula_hasNoObjVars_nominalSubst ρ G)⟩

/-- Evaluates a coherent pure-query `LB ⊕ U` reduction to an `LB` derivation tree. -/
noncomputable def LBUDeriv.eval_pure (I : N → L.Term V) :
    ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)} (R : LBUDeriv P G),
      IsPureEnrichedQuery P G → R.Satisfies I → LBDeriv (unifEvalProg I P) (unifEvalGoal I G)
  | _, _, .impR d, hp, h => .impR (d.eval_pure I (isPure_impR hp) h)
  | _, _, .andR d₀ d₁, hp, h =>
    .andR (d₀.eval_pure I (isPure_andR hp).1 (LBUDeriv.satisfies_andR h).1)
      (d₁.eval_pure I (isPure_andR hp).2 (LBUDeriv.satisfies_andR h).2)
  | _, _, .orR0 d, hp, h => .orR0 (d.eval_pure I (isPure_orR hp).1 h)
  | _, _, .orR1 d, hp, h => .orR1 (d.eval_pure I (isPure_orR hp).2 h)
  | P, _, .ax (B := B), _, h =>
    .ax (by
      simp only [LBUDeriv.Satisfies, axConstraint_iff] at h
      rcases h with ⟨A, hmem, hEq⟩
      have hAtom := (atomUnifyEq_iff_unifEvalAtom_eq A B I).mp hEq
      dsimp only [unifEvalAtom] at hAtom; rw [← hAtom]; exact mem_unifEvalProg_of_mem hmem)
  | _, _, .impL (A := A) (B := B) hmem d, hp, h =>
    .impL (by
        have hAtom := (atomUnifyEq_iff_unifEvalAtom_eq A B I).mp (LBUDeriv.satisfies_impL h).2
        dsimp only [unifEvalAtom] at hAtom; rw [← hAtom]; exact mem_unifEvalProg_of_mem hmem)
      (d.eval_pure I (isPure_impL hmem hp) (LBUDeriv.satisfies_impL h).1)
  | _, _, .andL hmem d, hp, h =>
    .andL (mem_unifEvalProg_of_mem hmem) (d.eval_pure I (isPure_andL hmem hp) h)
  | _, _, .allL (D := D) ρ hmem _ d, hp, h =>
    .allL (Classical.choose (unifEvalClause_nominalSubst_of_pure I ρ (hp.1 D hmem)))
      (mem_unifEvalProg_of_mem hmem)
      ((d.eval_pure I (isPure_allL ρ hp) h).cast
        (by
          rw [unifEvalProg_cons]
          exact congrArg (· :: unifEvalProg I _)
            (Classical.choose_spec (unifEvalClause_nominalSubst_of_pure I ρ (hp.1 D hmem))))
        rfl)
  | _, _, .exR (G := G) ρ _ d, hp, h =>
    .exR (Classical.choose (unifEvalGoal_nominalSubst_of_pure I ρ hp.2))
      ((d.eval_pure I (isPure_exR ρ hp) h).cast rfl
        (Classical.choose_spec (unifEvalGoal_nominalSubst_of_pure I ρ hp.2)))

private lemma evalTree_step₁ (I : N → L.Term V) (r : LPRule) (P : LPProgram L (V ⊕ N))
    (G : GoalFormula L (V ⊕ N)) {c : LPTree L V} {d : LPTree L (V ⊕ N)}
    (h : c = d.map (unifEvalQuery I)) :
    LPTree.node r (unifEvalProg I P, unifEvalGoal I G) [c] =
      (LPTree.node r (P, G) [d]).map (unifEvalQuery I) := by simp [unifEvalQuery, h]

/-- Evaluating a coherent pure-query `LB ⊕ U` reduction preserves the proof-tree structure. -/
theorem LBUDeriv.eval_pure_toTree (I : N → L.Term V) :
    ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)} (R : LBUDeriv P G)
      (hp : IsPureEnrichedQuery P G) (h : R.Satisfies I),
      (R.eval_pure I hp h).toTree = R.evalTree I
  | _, _, .impR (D := D) (G := G) d, hp, h =>
    evalTree_step₁ I .impR _ (.imp D G) (LBUDeriv.eval_pure_toTree I d (isPure_impR hp) h)
  | _, _, .andR d₀ d₁, hp, h => by
    have ih₀ := LBUDeriv.eval_pure_toTree I d₀ (isPure_andR hp).1 (LBUDeriv.satisfies_andR h).1
    have ih₁ := LBUDeriv.eval_pure_toTree I d₁ (isPure_andR hp).2 (LBUDeriv.satisfies_andR h).2
    simp only [LBUDeriv.eval_pure, LBDeriv.toTree, LBUDeriv.evalTree, LBUDeriv.toTree,
      LPTree.map_node, List.map_cons, List.map_nil, unifEvalQuery, unifEvalGoal_and]
    congr 1; exact congrArg₂ (fun a b ↦ [a, b]) ih₀ ih₁
  | _, _, .orR0 (G₀ := G₀) (G₁ := G₁) d, hp, h =>
    evalTree_step₁ I .orR0 _ (.or G₀ G₁) (LBUDeriv.eval_pure_toTree I d (isPure_orR hp).1 h)
  | _, _, .orR1 (G₀ := G₀) (G₁ := G₁) d, hp, h =>
    evalTree_step₁ I .orR1 _ (.or G₀ G₁) (LBUDeriv.eval_pure_toTree I d (isPure_orR hp).2 h)
  | _, _, .ax, _, _ => by
    simp only [LBUDeriv.eval_pure, LBDeriv.toTree, LBUDeriv.evalTree, LBUDeriv.toTree,
      LPTree.map_node, List.map_nil, unifEvalQuery, unifEvalGoal_atom, unifEvalAtom]
  | _, _, .impL (B := B) hmem d, hp, h =>
    evalTree_step₁ I .impL _ (.atom B)
      (LBUDeriv.eval_pure_toTree I d (isPure_impL hmem hp) (LBUDeriv.satisfies_impL h).1)
  | _, _, .andL (A := A) hmem d, hp, h =>
    evalTree_step₁ I .andL _ (.atom A) (LBUDeriv.eval_pure_toTree I d (isPure_andL hmem hp) h)
  | _, _, .allL (A := A) ρ _ _ d, hp, h =>
    evalTree_step₁ I .allL _ (.atom A)
      ((LBDeriv.toTree_cast _ _ _).trans (LBUDeriv.eval_pure_toTree I d (isPure_allL ρ hp) h))
  | _, G, .exR ρ _ d, hp, h =>
    evalTree_step₁ I .exR _ G
      ((LBDeriv.toTree_cast _ _ _).trans (LBUDeriv.eval_pure_toTree I d (isPure_exR ρ hp) h))

/-- Faithfulness of `LB ⊕ U` for any pure enriched query. -/
theorem LBUDeriv.faithful_pure (I : N → L.Term V) {P : LPProgram L (V ⊕ N)}
    {G : GoalFormula L (V ⊕ N)} (R : LBUDeriv P G) (hp : IsPureEnrichedQuery P G)
    (h : R.Satisfies I) :
    IsLBProof (R.evalTree I) ∧ LBProves (unifEvalProg I P) (unifEvalGoal I G) := by
  refine ⟨?_, ⟨R.eval_pure I hp h⟩⟩
  rw [← R.eval_pure_toTree I hp h]; exact (R.eval_pure I hp h).isLBProof

/-- Every BLP query lifted along `Sum.inl` is a pure enriched query. -/
theorem isPureEnrichedQuery_relabel_inl (P₀ : LPProgram L V) (G₀ : GoalFormula L V) :
    IsPureEnrichedQuery (LPProgram.relabel (Sum.inl : V → V ⊕ N) P₀) (G₀.relabel Sum.inl) :=
  ⟨fun _ hmem ↦ by
    obtain ⟨D₀, _, rfl⟩ := List.mem_map.mp hmem
    exact Or.inl (defClause_hasNoNominals_relabel_inl D₀),
    Or.inl (goalFormula_hasNoNominals_relabel_inl G₀)⟩

/-- Unconditional faithfulness of `LB ⊕ U` with respect to `LB`: every coherent reduction of a
BLP query evaluates under `σ_I` to a valid `LB` proof tree and derivation. -/
theorem LBUDeriv.faithful (I : N → L.Term V) {P₀ : LPProgram L V} {G₀ : GoalFormula L V}
    (R : LBUDeriv (LPProgram.relabel (Sum.inl : V → V ⊕ N) P₀) (G₀.relabel Sum.inl))
    (h : R.Satisfies I) : IsLBProof (R.evalTree I) ∧ LBProves P₀ G₀ := by
  have hPure := LBUDeriv.faithful_pure I R (isPureEnrichedQuery_relabel_inl P₀ G₀) h
  simpa only [unifEvalProg_relabel_inl, unifEvalGoal_relabel_inl] using hPure


theorem mem_relabel_inl {D : DefClause L V} {P : LPProgram L V} (h : D ∈ P) :
    D.relabel (Sum.inl : V → V ⊕ N) ∈ LPProgram.relabel Sum.inl P :=
  LPProgram.mem_subst_of_mem h _

end FaithfulnessAdequacy

private lemma termNominals_relabel_inl {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z} :
    ∀ (t : L.Term V), ∀ n ∈ termNominals (N := N) (t.relabel Sum.inl), False
  | .var _, _, h => h
  | .func _ ts, n, h => by
    simp only [Term.relabel, termNominals, Set.mem_iUnion] at h
    rcases h with ⟨i, hi⟩; exact termNominals_relabel_inl (ts i) n hi

private lemma atomNominals_relabel_inl {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (A : LPAtom L V) (n : N) (h : n ∈ atomNominals (A.relabel (Sum.inl : V → V ⊕ N))) :
    False := by
  cases A
  simp only [LPAtom.relabel, LPAtom.subst, atomNominals, Set.mem_iUnion] at h
  rcases h with ⟨i, hi⟩
  rw [← term_relabel_eq_subst] at hi
  exact termNominals_relabel_inl _ n hi

mutual
  /-- Relabeling a goal formula along `Sum.inl` introduces no nominal labels. -/
  theorem goalNominals_relabel_inl {L : FirstOrder.Language.{u, v}} {V : Type w}
      {N : Type z} :
      ∀ (G : GoalFormula L V) (n : N), n ∈ goalNominals (G.relabel (Sum.inl : V → V ⊕ N)) → False
    | .atom A, n, h => atomNominals_relabel_inl A n h
    | .imp D G, n, h => h.elim (clauseNominals_relabel_inl D n) (goalNominals_relabel_inl G n)
    | .and G₀ G₁, n, h | .or G₀ G₁, n, h =>
      h.elim (goalNominals_relabel_inl G₀ n) (goalNominals_relabel_inl G₁ n)
  /-- Relabeling a definite clause along `Sum.inl` introduces no nominal labels. -/
  theorem clauseNominals_relabel_inl {L : FirstOrder.Language.{u, v}} {V : Type w}
      {N : Type z} :
      ∀ (D : DefClause L V) (n : N),
        n ∈ clauseNominals (D.relabel (Sum.inl : V → V ⊕ N)) → False
    | .atom A, n, h => atomNominals_relabel_inl A n h
    | .imp G A, n, h => h.elim (goalNominals_relabel_inl G n) (atomNominals_relabel_inl A n)
    | .and D₀ D₁, n, h => h.elim (clauseNominals_relabel_inl D₀ n) (clauseNominals_relabel_inl D₁ n)
end

/-- Relabeling a program along `Sum.inl` introduces no nominal labels. -/
theorem progNominals_relabel_inl {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {P : LPProgram L V} {n : N}
    (h : n ∈ progNominals (LPProgram.relabel (Sum.inl : V → V ⊕ N) P)) : False := by
  rw [mem_progNominals_iff] at h; rcases h with ⟨_, hm, hn⟩
  obtain ⟨D₀, _, rfl⟩ := List.mem_map.mp hm; exact clauseNominals_relabel_inl D₀ n hn


end Papers.arxiv_2301_02125
