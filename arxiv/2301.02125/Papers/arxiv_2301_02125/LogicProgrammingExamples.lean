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

public import Papers.arxiv_2301_02125.LogicProgrammingAdequacy
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Prod

/-!
# Unseen University Examples, Boundary Counterexamples, and Disjunctive Erratum

Formalization of the Unseen University course-selection database, boundary counterexamples for
`LB ⊕ U` adequacy and completeness, and the disjunctive atom-matching erratum from Section 7 of
Alexander V. Gheorghiu and David J. Pym, *Defining Logical Systems via Algebraic Constraints on
Proofs* (`arXiv:2301.02125v1`).

## Main declarations

- **Unseen University (`ex:student`, Fig. 16)**: `UUCourse`, `UUUnaryRel`, `UUTernaryRel`, `uuRel`,
  `uuLang`, `UUVar`, `uuConst`, `uuR`, `uuG`, `uuB`, `uuS`, `IsRed`, `IsGreen`, `IsBlue`, `uuED`,
  `uuID`, `uuProgram`, `uuExampleGroundDeriv`, `uuExampleQueryDeriv`, `uuProgram_select_iff`,
  `uuCourse_triple_card`, `uuValid_triple_card`, `uuProvable_triple_card`,
  `uuGroundSelectDeriv_isOneShot`, `uuExampleDeriv_isOneShot`.
- **Boundary counterexamples**: `UUNominal`, `lbuDeriv_mixed_root_not_faithful`,
  `lbuDeriv_chained_exR_not_tree_adequate`, `uuNonOneShotClause`, `uuNonOneShotProgram`,
  `uuNonOneShotGoal`, `uuNonOneShotDeriv`, `lbuDeriv_non_oneShot_incomplete`.
- **Erratum & nominal trace (Example 7.8)**: `AtomUnifyDisj`, `axConstraintDisj`, `LBUDerivDisj`,
  `atomUnifyDisj_zero_arity_false`, `atomUnifyDisj_not_eq_example`,
  `not_faithful_disjunctive_unify`, `uuProgramEnriched`, `uuQueryEnriched`, `uuLBUTrace`,
  `uuLBUTrace_satisfies_iff`, `uuLBUTrace_satisfies_courses`, `uuSampleInterp`,
  `uuLBUTrace_satisfies_sample`, `uuLBUTrace_evalTree_sample`.

## Source correspondence & errata

- Section 7.1: Example 7.4, Fig. 16.
- Section 7.2: line 2324 (`AtomUnifyDisj`), Prop 7.7, Example 7.8.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Unseen University Course Selection Example -/

/-- The nine informatics course constants of Unseen University. -/
inductive UUCourse : Type | al | pr | gr | lo | ca | au | da | co | ai deriving DecidableEq

/-- Equivalence between `UUCourse` and `Fin 9`. -/
def uuCourseEquivFin : UUCourse ≃ Fin 9 where
  toFun
    | .al => 0 | .pr => 1 | .gr => 2 | .lo => 3 | .ca => 4
    | .au => 5 | .da => 6 | .co => 7 | .ai => 8
  invFun
    | 0 => .al | 1 => .pr | 2 => .gr | 3 => .lo | 4 => .ca
    | 5 => .au | 6 => .da | 7 => .co | 8 => .ai
  left_inv c := by cases c <;> rfl
  right_inv := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

instance : Fintype UUCourse := Fintype.ofEquiv (Fin 9) uuCourseEquivFin.symm

@[simp] theorem card_uuCourse : Fintype.card UUCourse = 9 := Fintype.card_congr uuCourseEquivFin

/-- Unary term-colour predicates `R`, `G`, `B` in the Unseen University language. -/
inductive UUUnaryRel : Type | r | g | b deriving DecidableEq
/-- Ternary valid-selection predicate `S` in the Unseen University language. -/
inductive UUTernaryRel : Type | s deriving DecidableEq

/-- Relation symbols indexed by arity for the Unseen University language. -/
def uuRel : ℕ → Type | 1 => UUUnaryRel | 3 => UUTernaryRel | _ => Empty

instance (n : ℕ) : DecidableEq (uuRel n) := by
  match n with
  | 1 => exact inferInstanceAs (DecidableEq UUUnaryRel)
  | 3 => exact inferInstanceAs (DecidableEq UUTernaryRel)
  | 0 | 2 | _ + 4 => exact inferInstanceAs (DecidableEq Empty)

/-- The first-order language of the Unseen University course selection problem. -/
def uuLang : FirstOrder.Language.{0, 0} where
  Functions | 0 => UUCourse | _ + 1 => Empty
  Relations := uuRel

/-- The three object variables `x`, `y`, `z` used in the intensional clause and query. -/
inductive UUVar : Type | x | y | z deriving DecidableEq

/-- Embeds a course constant as a term in `uuLang`. -/
def uuConst {V : Type*} (c : UUCourse) : uuLang.Term V := Constants.term c
/-- Atomic formula `R(t)` in `uuLang`. -/
def uuR {V : Type*} (t : uuLang.Term V) : LPAtom uuLang V :=
  LPAtom.mk (arity := 1) UUUnaryRel.r ![t]
/-- Atomic formula `G(t)` in `uuLang`. -/
def uuG {V : Type*} (t : uuLang.Term V) : LPAtom uuLang V :=
  LPAtom.mk (arity := 1) UUUnaryRel.g ![t]
/-- Atomic formula `B(t)` in `uuLang`. -/
def uuB {V : Type*} (t : uuLang.Term V) : LPAtom uuLang V :=
  LPAtom.mk (arity := 1) UUUnaryRel.b ![t]
/-- Atomic formula `S(t₁, t₂, t₃)` in `uuLang`. -/
def uuS {V : Type*} (t₁ t₂ t₃ : uuLang.Term V) : LPAtom uuLang V :=
  LPAtom.mk (arity := 3) UUTernaryRel.s ![t₁, t₂, t₃]

private lemma fin1_funext {α : Type*} (f g : Fin 1 → α) (h : f 0 = g 0) : f = g := by
  funext i; rw [Fin.eq_zero i]; exact h

private lemma fin3_funext {α : Type*} (f g : Fin 3 → α)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext ⟨i, hi⟩; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> assumption

/-- Substitutes terms in `uuConst`. -/
@[simp] theorem uuConst_subst {V W : Type*} (c : UUCourse) (θ : V → uuLang.Term W) :
    (uuConst c).subst θ = uuConst c := by
  simp only [uuConst, Constants.term, Term.subst]; congr 1; exact Subsingleton.elim _ _
/-- Substitutes variables inside `R(t)`. -/
@[simp] theorem uuR_subst {V W : Type*} (t : uuLang.Term V) (θ : V → uuLang.Term W) :
    (uuR t).subst θ = uuR (t.subst θ) := by
  rw [uuR, uuR, LPAtom.subst_def]; congr 1; exact fin1_funext _ _ rfl
/-- Substitutes variables inside `G(t)`. -/
@[simp] theorem uuG_subst {V W : Type*} (t : uuLang.Term V) (θ : V → uuLang.Term W) :
    (uuG t).subst θ = uuG (t.subst θ) := by
  rw [uuG, uuG, LPAtom.subst_def]; congr 1; exact fin1_funext _ _ rfl
/-- Substitutes variables inside `B(t)`. -/
@[simp] theorem uuB_subst {V W : Type*} (t : uuLang.Term V) (θ : V → uuLang.Term W) :
    (uuB t).subst θ = uuB (t.subst θ) := by
  rw [uuB, uuB, LPAtom.subst_def]; congr 1; exact fin1_funext _ _ rfl
/-- Substitutes variables inside `S(t₁, t₂, t₃)`. -/
@[simp] theorem uuS_subst {V W : Type*} (t₁ t₂ t₃ : uuLang.Term V) (θ : V → uuLang.Term W) :
    (uuS t₁ t₂ t₃).subst θ = uuS (t₁.subst θ) (t₂.subst θ) (t₃.subst θ) := by
  rw [uuS, uuS, LPAtom.subst_def]; congr 1; exact fin3_funext _ _ rfl rfl rfl

private lemma termObjVars_uuConst {V N : Type*} (c : UUCourse) :
    termObjVars (uuConst (V := V ⊕ N) c) = ∅ := by
  let f : uuLang.Functions 0 := c
  have h : uuConst (V := V ⊕ N) c = Term.func f default := rfl
  rw [h, termObjVars_func]; simp

private lemma termNominals_uuConst {V N : Type*} (c : UUCourse) :
    termNominals (uuConst (V := V ⊕ N) c) = ∅ := by
  let f : uuLang.Functions 0 := c
  have h : uuConst (V := V ⊕ N) c = Term.func f default := rfl
  rw [h, termNominals_func]; simp

/-- Red-term course predicate (`Al`, `Pr`, `Gr`). -/
def IsRed : UUCourse → Prop | .al | .pr | .gr => True | _ => False
/-- Green-term course predicate (`Lo`, `Ca`, `Au`). -/
def IsGreen : UUCourse → Prop | .lo | .ca | .au => True | _ => False
/-- Blue-term course predicate (`Da`, `Co`, `AI`). -/
def IsBlue : UUCourse → Prop | .da | .co | .ai => True | _ => False

instance (c : UUCourse) : Decidable (IsRed c) := by
  cases c <;> first | exact isTrue trivial | exact isFalse id
instance (c : UUCourse) : Decidable (IsGreen c) := by
  cases c <;> first | exact isTrue trivial | exact isFalse id
instance (c : UUCourse) : Decidable (IsBlue c) := by
  cases c <;> first | exact isTrue trivial | exact isFalse id

/-- The extensional database `ED` listing the available courses in each term. -/
def uuED : LPProgram uuLang UUVar :=
  [ .atom (uuR (uuConst .al)), .atom (uuR (uuConst .pr)), .atom (uuR (uuConst .gr)),
    .atom (uuG (uuConst .lo)), .atom (uuG (uuConst .ca)), .atom (uuG (uuConst .au)),
    .atom (uuB (uuConst .da)), .atom (uuB (uuConst .co)), .atom (uuB (uuConst .ai)) ]

/-- The intensional clause `ID := (R(x) ∧ G(y)) ∧ B(z) → S(x, y, z)`. -/
def uuID : DefClause uuLang UUVar :=
  .imp (.and (.and (.atom (uuR (.var .x))) (.atom (uuG (.var .y)))) (.atom (uuB (.var .z))))
    (uuS (.var .x) (.var .y) (.var .z))

/-- The combined Unseen University logic program `P := ED ++ [ID]`. -/
def uuProgram : LPProgram uuLang UUVar := uuED ++ [uuID]

/-- Ground selection substitution mapping `x ↦ c₁`, `y ↦ c₂`, `z ↦ c₃`. -/
def uuSelectSubst (c₁ c₂ c₃ : UUCourse) : UUVar → uuLang.Term UUVar
  | .x => uuConst c₁ | .y => uuConst c₂ | .z => uuConst c₃

/-- Substitution expansion of `uuID` under `uuSelectSubst`. -/
theorem uuID_subst_eq (c₁ c₂ c₃ : UUCourse) :
    uuID.subst (uuSelectSubst c₁ c₂ c₃) =
      .imp (.and (.and (.atom (uuR (uuConst c₁))) (.atom (uuG (uuConst c₂))))
        (.atom (uuB (uuConst c₃)))) (uuS (uuConst c₁) (uuConst c₂) (uuConst c₃)) := by
  simp [uuID, uuSelectSubst]

/-- Explicit `LB` derivation of `uuProgram ▷ S(c₁, c₂, c₃)` from colour memberships. -/
def uuGroundSelectDeriv {c₁ c₂ c₃ : UUCourse}
    (h₁ : IsRed c₁) (h₂ : IsGreen c₂) (h₃ : IsBlue c₃) :
    LBDeriv uuProgram (.atom (uuS (uuConst c₁) (uuConst c₂) (uuConst c₃))) :=
  .allL (D := uuID) (uuSelectSubst c₁ c₂ c₃) (by simp [uuProgram, uuED]) <|
    .impL (by rw [uuID_subst_eq]; exact List.mem_cons_self) <|
      .andR
        (.andR
          (.ax (A := uuR (uuConst c₁)) (by
            refine List.mem_cons_of_mem _ ?_; cases c₁ <;> simp_all [IsRed, uuProgram, uuED]))
          (.ax (A := uuG (uuConst c₂)) (by
            refine List.mem_cons_of_mem _ ?_; cases c₂ <;> simp_all [IsGreen, uuProgram, uuED])))
        (.ax (A := uuB (uuConst c₃)) (by
          refine List.mem_cons_of_mem _ ?_; cases c₃ <;> simp_all [IsBlue, uuProgram, uuED]))

/-- Explicit `LB` derivation witnessing `uuProgram ▷ S(Al, Lo, AI)`. -/
def uuExampleGroundDeriv :
    LBDeriv uuProgram (.atom (uuS (uuConst .al) (uuConst .lo) (uuConst .ai))) :=
  uuGroundSelectDeriv trivial trivial trivial

/-- Explicit `LB` derivation witnessing `uuProgram ▷ S(x, y, z)` via `(Al, Lo, AI)`. -/
def uuExampleQueryDeriv : LBDeriv uuProgram (.atom (uuS (.var .x) (.var .y) (.var .z))) :=
  .exR (uuSelectSubst .al .lo .ai) (uuExampleGroundDeriv.cast rfl (by simp [uuSelectSubst]))

private def uuArgHolds (p : UUCourse → Prop) : uuLang.Term UUVar → Prop
  | .var _ => True | .func (l := 0) c _ => p c | .func (l := _ + 1) f _ => Empty.elim f

private lemma uuArgHolds_of_subst {p : UUCourse → Prop} (θ : UUVar → uuLang.Term UUVar) :
    ∀ {t : uuLang.Term UUVar}, uuArgHolds p (t.subst θ) → uuArgHolds p t
  | .var _, _ => trivial | .func (l := 0) _ _, h => h | .func (l := _ + 1) f _, _ => Empty.elim f

private def uuAtomTrueAux : ∀ (n : ℕ), uuLang.Relations n → (Fin n → uuLang.Term UUVar) → Prop
  | 1, .r, ts => uuArgHolds IsRed (ts 0) | 1, .g, ts => uuArgHolds IsGreen (ts 0)
  | 1, .b, ts => uuArgHolds IsBlue (ts 0)
  | 3, .s, ts => uuArgHolds IsRed (ts 0) ∧ uuArgHolds IsGreen (ts 1) ∧ uuArgHolds IsBlue (ts 2)
  | 0, r, _ | 2, r, _ | _ + 4, r, _ => Empty.elim r

private def uuAtomTrue (A : LPAtom uuLang UUVar) : Prop := uuAtomTrueAux A.arity A.rel A.args

private def isUUClauseAtom : ∀ (n : ℕ), uuLang.Relations n → (Fin n → uuLang.Term UUVar) → Prop
  | 1, .r, ts => ∃ c, ts 0 = uuConst c ∧ IsRed c
  | 1, .g, ts => ∃ c, ts 0 = uuConst c ∧ IsGreen c
  | 1, .b, ts => ∃ c, ts 0 = uuConst c ∧ IsBlue c
  | 3, .s, _ => False | 0, r, _ | 2, r, _ | _ + 4, r, _ => Empty.elim r

private def isUUClause : DefClause uuLang UUVar → Prop
  | .atom A => isUUClauseAtom A.arity A.rel A.args
  | .imp G A => ∃ t₁ t₂ t₃,
      G = .and (.and (.atom (uuR t₁)) (.atom (uuG t₂))) (.atom (uuB t₃)) ∧ A = uuS t₁ t₂ t₃
  | .and _ _ => False

private def uuGoalTrue : GoalFormula uuLang UUVar → Prop
  | .atom A => uuAtomTrue A | .imp D G => isUUClause D → uuGoalTrue G
  | .and G₀ G₁ => uuGoalTrue G₀ ∧ uuGoalTrue G₁ | .or G₀ G₁ => uuGoalTrue G₀ ∨ uuGoalTrue G₁

private lemma uuAtomTrue_of_subst (θ : UUVar → uuLang.Term UUVar) (A : LPAtom uuLang UUVar) :
    uuAtomTrue (A.subst θ) → uuAtomTrue A := by
  cases A with
  | @mk n r ts =>
    match n, r with
    | 1, .r | 1, .g | 1, .b => exact uuArgHolds_of_subst θ
    | 3, .s =>
      rintro ⟨h₁, h₂, h₃⟩
      exact ⟨uuArgHolds_of_subst θ h₁, uuArgHolds_of_subst θ h₂, uuArgHolds_of_subst θ h₃⟩
    | 0, r | 2, r | _ + 4, r => exact Empty.elim r

private lemma isUUClause_subst (θ : UUVar → uuLang.Term UUVar) :
    ∀ {D : DefClause uuLang UUVar}, isUUClause D → isUUClause (D.subst θ)
  | .atom A, h => by
    cases A with
    | @mk n r ts =>
      match n, r with
      | 1, .r | 1, .g | 1, .b =>
        rcases h with ⟨c, hc, hcol⟩; refine ⟨c, ?_, hcol⟩
        dsimp only [LPAtom.subst]; dsimp only at hc; rw [hc, uuConst_subst]
      | 3, .s => exact False.elim h
      | 0, r | 2, r | _ + 4, r => exact Empty.elim r
  | .imp _ _, ⟨t₁, t₂, t₃, rfl, rfl⟩ => ⟨t₁.subst θ, t₂.subst θ, t₃.subst θ, by simp, by simp⟩
  | .and _ _, h => False.elim h

private lemma uuGoalTrue_of_subst (θ : UUVar → uuLang.Term UUVar) :
    ∀ {G : GoalFormula uuLang UUVar}, uuGoalTrue (G.subst θ) → uuGoalTrue G
  | .atom A, h => uuAtomTrue_of_subst θ A h
  | .imp _ _, h => fun hD ↦ uuGoalTrue_of_subst θ (h (isUUClause_subst θ hD))
  | .and _ _, ⟨h₀, h₁⟩ => ⟨uuGoalTrue_of_subst θ h₀, uuGoalTrue_of_subst θ h₁⟩
  | .or _ _, Or.inl h₀ => Or.inl (uuGoalTrue_of_subst θ h₀)
  | .or _ _, Or.inr h₁ => Or.inr (uuGoalTrue_of_subst θ h₁)

private lemma uuAtomTrue_of_clause_atom {A : LPAtom uuLang UUVar}
    (h : isUUClause (.atom A)) : uuAtomTrue A := by
  cases A with
  | @mk n r ts =>
    match n, r with
    | 1, .r | 1, .g | 1, .b =>
      rcases h with ⟨c, hc, hcol⟩; dsimp only at hc
      simp only [uuAtomTrue, uuAtomTrueAux, hc, uuConst, Constants.term, uuArgHolds]; exact hcol
    | 3, .s => exact False.elim h
    | 0, r | 2, r | _ + 4, r => exact Empty.elim r

private lemma uuGoalTrue_of_lbDeriv {P : LPProgram uuLang UUVar} {G : GoalFormula uuLang UUVar}
    (d : LBDeriv P G) (hP : ∀ D ∈ P, isUUClause D) : uuGoalTrue G := by
  induction d with
  | impR _ ih =>
    intro hD; refine ih fun D' hmem ↦ ?_
    exact (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hD) (fun h ↦ hP _ h)
  | andR _ _ ih₀ ih₁ => exact ⟨ih₀ hP, ih₁ hP⟩
  | orR0 _ ih => exact Or.inl (ih hP)
  | orR1 _ ih => exact Or.inr (ih hP)
  | ax hmem => exact uuAtomTrue_of_clause_atom (hP _ hmem)
  | impL hmem _ ih =>
    rcases hP _ hmem with ⟨t₁, t₂, t₃, rfl, rfl⟩
    rcases ih hP with ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  | andL hmem _ => exact False.elim (hP _ hmem)
  | allL θ hmem _ ih =>
    refine ih fun D' hmem' ↦ ?_
    rcases List.mem_cons.mp hmem' with rfl | hmem'
    · exact isUUClause_subst θ (hP _ hmem)
    · exact hP _ hmem'
  | exR θ _ ih => exact uuGoalTrue_of_subst θ (ih hP)

private lemma isUUClause_uuProgram : ∀ D ∈ uuProgram, isUUClause D := by
  intro D hD
  simp only [uuProgram, uuED, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
    first | exact ⟨_, rfl, trivial⟩ | exact ⟨.var .x, .var .y, .var .z, rfl, rfl⟩

/-- Exact characterization of provable ground course-selection triples for `uuProgram`. -/
theorem uuProgram_select_iff (c₁ c₂ c₃ : UUCourse) :
    LBProves uuProgram (.atom (uuS (uuConst c₁) (uuConst c₂) (uuConst c₃))) ↔
      IsRed c₁ ∧ IsGreen c₂ ∧ IsBlue c₃ := by
  constructor
  · rintro ⟨d⟩; exact uuGoalTrue_of_lbDeriv d isUUClause_uuProgram
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨uuGroundSelectDeriv h₁ h₂ h₃⟩

/-- There are `9^3 = 729` total course triples `(c₁, c₂, c₃)`. -/
theorem uuCourse_triple_card : Fintype.card (UUCourse × UUCourse × UUCourse) = 729 := by simp

/-- Exactly `27` of the `729` course triples satisfy the colour selection conditions. -/
theorem uuValid_triple_card :
    (Finset.univ.filter fun c : UUCourse × UUCourse × UUCourse ↦
      IsRed c.1 ∧ IsGreen c.2.1 ∧ IsBlue c.2.2).card = 27 := by
  have hProd :
      Finset.univ.filter (fun c : UUCourse × UUCourse × UUCourse ↦
        IsRed c.1 ∧ IsGreen c.2.1 ∧ IsBlue c.2.2) =
      (Finset.univ.filter IsRed) ×ˢ
        ((Finset.univ.filter IsGreen) ×ˢ (Finset.univ.filter IsBlue)) := by
    ext ⟨c₁, c₂, c₃⟩; simp [Finset.mem_product]
  have hR : (Finset.univ.filter IsRed).card = 3 := by decide
  have hG : (Finset.univ.filter IsGreen).card = 3 := by decide
  have hB : (Finset.univ.filter IsBlue).card = 3 := by decide
  rw [hProd, Finset.card_product, Finset.card_product, hR, hG, hB]

/-- Exactly `27` course triples `(c₁, c₂, c₃)` are provable selections from `uuProgram`. -/
theorem uuProvable_triple_card :
    Nat.card {c : UUCourse × UUCourse × UUCourse //
      LBProves uuProgram (.atom (uuS (uuConst c.1) (uuConst c.2.1) (uuConst c.2.2)))} = 27 := by
  classical
  have hEq := Nat.card_congr (Equiv.subtypeEquivRight fun c : UUCourse × UUCourse × UUCourse ↦
    uuProgram_select_iff c.1 c.2.1 c.2.2)
  rw [hEq, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact uuValid_triple_card


/-- Nominal label alphabet `{n₁, n₂, n₃, m₁, m₂, m₃}` for the Unseen University constraint trace. -/
inductive UUNominal : Type | n1 | n2 | n3 | m1 | m2 | m3 deriving DecidableEq

/-- Boundary counterexample: if `LB ⊕ U` starts from an artificially pre-mixed sequent combining
an existing nominal `n₁` and an object variable `x` in the same atom, evaluating under `I` can fail
to preserve the `LB` proof-tree condition on `exR` (`G.subst θ`). -/
theorem lbuDeriv_mixed_root_not_faithful :
    ∃ (P : LPProgram uuLang (UUVar ⊕ UUNominal)) (G : GoalFormula uuLang (UUVar ⊕ UUNominal))
      (R : LBUDeriv P G) (I : UUNominal → uuLang.Term UUVar),
      R.Satisfies I ∧ ¬ IsLBProof (R.evalTree I) := by
  let P : LPProgram uuLang (UUVar ⊕ UUNominal) :=
    [.atom (uuS (.var (.inr .n1)) (uuConst .al) (uuConst .al))]
  let G : GoalFormula uuLang (UUVar ⊕ UUNominal) :=
    .atom (uuS (.var (.inr .n1)) (.var (.inl .x)) (uuConst .al))
  let ρ : UUVar → UUNominal := fun _ ↦ .m1
  have hFresh : FreshNominalFor (goalObjVars G) (queryNominals (P, G)) ρ := by
    refine ⟨fun a ha b hb _ ↦ ?_, fun v _ hv ↦ ?_⟩
    · simp only [G, goalObjVars, atomObjVars_def, uuS, Set.mem_iUnion] at ha hb
      rcases ha with ⟨⟨i, hi'⟩, hi⟩; rcases hb with ⟨⟨j, hj'⟩, hj⟩
      have hx : ∀ c (k : Fin 3), c ∈ termObjVars ((uuS (.var (.inr .n1)) (.var (.inl .x))
          (uuConst .al) : LPAtom uuLang (UUVar ⊕ UUNominal)).args k) → c = .x := fun c k hk ↦ by
        rcases k with ⟨k, hk'⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · simp [uuS, termObjVars_var_inr] at hk
        · simpa [uuS, termObjVars_var_inl] using hk
        · simp [uuS, termObjVars_uuConst] at hk
      rw [hx a ⟨i, hi'⟩ hi, hx b ⟨j, hj'⟩ hj]
    · simp only [queryNominals_mk, progNominals_cons, progNominals_nil, goalNominals,
        atomNominals_def, clauseNominals, uuS, Set.mem_union, Set.mem_iUnion,
        Set.mem_empty_iff_false, or_false, P, G, ρ] at hv
      rcases hv with ⟨⟨i, hi'⟩, hi⟩ | ⟨⟨i, hi'⟩, hi⟩
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [termNominals_var_inr, termNominals_uuConst] at hi
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [termNominals_var_inl, termNominals_var_inr, termNominals_uuConst] at hi
  let R : LBUDeriv P G := .exR ρ hFresh .ax
  let I : UUNominal → uuLang.Term UUVar
    | .n1 => .var .x | _ => uuConst .al
  have hSat : R.Satisfies I := by
    dsimp only [R]
    erw [LBUDeriv.satisfies_exR, LBUDeriv.satisfies_ax]
    rw [axConstraint_iff]; dsimp only [P, G, ρ]
    refine ⟨_, List.mem_cons_self, (atomUnifyEq_iff_unifEvalAtom_eq _ _ _).mpr ?_⟩
    simp only [unifEvalAtom_def, LPAtom.subst_def, uuS]
    congr 1
    refine fin3_funext _ _ ?_ ?_ ?_
    · simp [nominalSubst_inr]
    · simp [nominalSubst_inl, uuConst_subst, I]
    · simp [uuConst_subst]
  refine ⟨P, G, R, I, hSat, fun hProof ↦ ?_⟩
  dsimp only [R] at hProof
  erw [LBUDeriv.evalTree_def, LBUDeriv.toTree_exR] at hProof
  rw [LPTree.map_node] at hProof
  cases hProof with
  | exR θ hc _ =>
    have hc1 := congrArg (fun q ↦ q.2) hc
    erw [LBUDeriv.toTree_ax] at hc1
    simp only [LPTree.root_map, LPTree.root_node, unifEvalQuery_mk, unifEvalGoal_atom,
      unifEvalAtom_def, GoalFormula.subst, LPAtom.subst_def, G, P, ρ] at hc1
    injection hc1 with hAt
    simp only [uuS] at hAt
    rcases LPAtom.ext_iff.mp hAt with ⟨_, _, hArgs⟩
    have h0 : (I .n1).subst θ = I .n1 := by
      simpa [nominalSubst_inr] using (hArgs 0).symm
    have h1 : (Term.var .x : uuLang.Term UUVar).subst θ = uuConst .al := by
      simpa [nominalSubst_inl, I] using (hArgs 1).symm
    simp only [I, Term.subst] at h0 h1; rw [h0] at h1; cases h1

/-- Boundary counterexample: an `LB` derivation that chains two `exR` substitutions directly on a
formula cannot match the exact proof tree of any `LB ⊕ U` reduction starting from the lifted BLP
query, since the first `exR` removes all object variables. -/
theorem lbuDeriv_chained_exR_not_tree_adequate :
    let P₀ : LPProgram uuLang UUVar := [.atom (uuR (uuConst .al))]
    let G₀ : GoalFormula uuLang UUVar := .atom (uuR (.var .x))
    let D : LBDeriv P₀ G₀ :=
      .exR (fun _ ↦ .var .y) (.exR (fun _ ↦ uuConst .al)
        (.ax (by simp [P₀, uuR_subst])))
    ¬ ∃ (N : Type) (R : LBUDeriv (LPProgram.relabel (Sum.inl : UUVar → UUVar ⊕ N) P₀)
        (G₀.relabel Sum.inl)) (I : N → uuLang.Term UUVar),
      R.Satisfies I ∧ R.evalTree I = D.toTree := by
  intro P₀ G₀ D ⟨N, R, I, _, hTree⟩
  cases R with
  | exR ρ₁ _ R₁ =>
    cases R₁ with
    | exR ρ₂ _ R₂ =>
      dsimp only [D] at hTree
      erw [LBUDeriv.evalTree_def, LBUDeriv.toTree_exR, LBUDeriv.toTree_exR, LBDeriv.toTree_exR,
        LBDeriv.toTree_exR, LBDeriv.toTree_ax] at hTree
      simp only [LPTree.map_node, List.map_cons, List.map_nil, LPTree.node.injEq,
        List.cons.injEq, and_true] at hTree
      rcases hTree with ⟨_, _, h1⟩; rcases h1 with ⟨_, hEq1, h2⟩
      have hEq2 := congrArg (fun t : LPTree uuLang UUVar ↦ t.root.2) h2
      simp only [LPTree.root_map, LBUDeriv.toTree_root, unifEvalQuery_mk] at hEq2
      simp only [G₀, LPTree.root_node] at hEq2
      simp only [uuR_subst] at hEq2
      have he1 : unifEvalGoal I ((G₀.relabel Sum.inl).subst (nominalSubst ρ₁)) =
          .atom (uuR (.var .y)) := by simpa [unifEvalQuery_mk, G₀] using hEq1
      have he2 : unifEvalGoal I (((G₀.relabel Sum.inl).subst (nominalSubst ρ₁)).subst
          (nominalSubst ρ₂)) = .atom (uuR (uuConst .al)) := hEq2
      have hConst : ((G₀.relabel (Sum.inl : UUVar → UUVar ⊕ N)).subst (nominalSubst ρ₁)).subst
          (nominalSubst ρ₂) = (G₀.relabel Sum.inl).subst (nominalSubst ρ₁) := by
        simp [G₀, GoalFormula.relabel_def, nominalSubst_inl, nominalSubst_inr, uuR_subst]
      rw [hConst, he1] at he2; simp only [GoalFormula.atom.injEq, uuR] at he2
      rcases LPAtom.ext_iff.mp he2 with ⟨_, _, hArgs⟩
      have h0 := hArgs 0
      simp [uuConst, Constants.term] at h0
    | _ =>
      dsimp only [D] at hTree
      erw [LBUDeriv.evalTree_def, LBUDeriv.toTree_exR, LBDeriv.toTree_exR, LBDeriv.toTree_exR,
        LBDeriv.toTree_ax] at hTree
      first
      | erw [LBUDeriv.toTree_ax] at hTree
      | erw [LBUDeriv.toTree_impL] at hTree
      | erw [LBUDeriv.toTree_andL] at hTree
      | erw [LBUDeriv.toTree_allL] at hTree
      simp at hTree
  | _ =>
    dsimp only [D] at hTree
    erw [LBUDeriv.evalTree_def, LBDeriv.toTree_exR, LBDeriv.toTree_exR, LBDeriv.toTree_ax]
      at hTree
    first
    | erw [LBUDeriv.toTree_ax] at hTree
    | erw [LBUDeriv.toTree_impL] at hTree
    | erw [LBUDeriv.toTree_andL] at hTree
    | erw [LBUDeriv.toTree_allL] at hTree
    simp at hTree

section OneShotExamples

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

private def uuGroundSelectOneShotAux (bg : Bool) {c₁ c₂ c₃ : UUCourse}
    (h₁ : IsRed c₁) (h₂ : IsGreen c₂) (h₃ : IsBlue c₃) :
    LBDeriv.IsOneShotAux (uuProgram.map (·, true))
      (.atom (uuS (uuConst c₁) (uuConst c₂) (uuConst c₃))) bg :=
  .allL (D := uuID) (uuSelectSubst c₁ c₂ c₃) (by simp [uuProgram, uuED])
    (.impL (by rw [← uuID_subst_eq c₁ c₂ c₃]; exact List.mem_cons_self)
      (.andR (.andR
        (.ax (b := true) (by
          refine List.mem_cons_of_mem _ ?_
          cases c₁ <;> first | exact False.elim h₁ | (simp [uuProgram, uuED])))
        (.ax (b := true) (by
          refine List.mem_cons_of_mem _ ?_
          cases c₂ <;> first | exact False.elim h₂ | (simp [uuProgram, uuED]))))
        (.ax (b := true) (by
          refine List.mem_cons_of_mem _ ?_
          cases c₃ <;> first | exact False.elim h₃ | (simp [uuProgram, uuED])))))

private lemma lbDeriv_cast_allL {P₁ P₂ : LPProgram L V} {D : DefClause L V} {A : LPAtom L V}
    (hP : P₁ = P₂) (θ : V → L.Term V) (hmem : D ∈ P₁)
    (d : LBDeriv (D.subst θ :: P₁) (.atom A)) :
    (LBDeriv.allL θ hmem d).cast hP rfl =
      LBDeriv.allL θ (hP ▸ hmem) (d.cast (congrArg (D.subst θ :: ·) hP) rfl) := by
  subst hP; rfl

private lemma lbDeriv_cast_impL {P₁ P₂ : LPProgram L V} {G : GoalFormula L V} {A : LPAtom L V}
    (hP : P₁ = P₂) (hmem : DefClause.imp G A ∈ P₁) (d : LBDeriv P₁ G) :
    (LBDeriv.impL hmem d).cast hP rfl = LBDeriv.impL (hP ▸ hmem) (d.cast hP rfl) := by
  subst hP; rfl

private lemma lbDeriv_cast_andR {P₁ P₂ : LPProgram L V} {G₀ G₁ : GoalFormula L V}
    (hP : P₁ = P₂) (d₀ : LBDeriv P₁ G₀) (d₁ : LBDeriv P₁ G₁) :
    (LBDeriv.andR d₀ d₁).cast hP rfl = LBDeriv.andR (d₀.cast hP rfl) (d₁.cast hP rfl) := by
  subst hP; rfl

private lemma lbDeriv_cast_ax {P₁ P₂ : LPProgram L V} {A : LPAtom L V}
    (hP : P₁ = P₂) (hmem : DefClause.atom A ∈ P₁) :
    (LBDeriv.ax hmem).cast hP rfl = LBDeriv.ax (hP ▸ hmem) := by
  subst hP; rfl

private lemma lbDeriv_cast_exR {P₁ P₂ : LPProgram L V} {G : GoalFormula L V} (hP : P₁ = P₂)
    (θ : V → L.Term V) (d : LBDeriv P₁ (G.subst θ)) :
    (LBDeriv.exR θ d).cast hP rfl = LBDeriv.exR θ (d.cast hP rfl) := by subst hP; rfl

private lemma lbDeriv_cast_comm {P₁ P₂ : LPProgram L V} {G₁ G₂ : GoalFormula L V}
    (hP : P₁ = P₂) (hG : G₁ = G₂) (d : LBDeriv P₁ G₁) :
    (d.cast rfl hG).cast hP rfl = (d.cast hP rfl).cast rfl hG := by subst hP hG; rfl

private lemma isOneShotAux_erase_eqRec {P : List (DefClause L V × Bool)}
    {G₁ G₂ : GoalFormula L V} {bg : Bool} (hG : G₁ = G₂) (d : LBDeriv.IsOneShotAux P G₁ bg) :
    (hG ▸ d).erase = d.erase.cast rfl hG := by subst hG; rfl

private lemma uuGroundSelectOneShotAux_erase_cast (bg : Bool) {c₁ c₂ c₃ : UUCourse}
    (h₁ : IsRed c₁) (h₂ : IsGreen c₂) (h₃ : IsBlue c₃) :
    (uuGroundSelectOneShotAux bg h₁ h₂ h₃).erase.cast (by simp [Function.comp_def]) rfl =
      uuGroundSelectDeriv h₁ h₂ h₃ := by
  dsimp only [uuGroundSelectOneShotAux]
  rw [LBDeriv.IsOneShotAux.erase_allL, LBDeriv.IsOneShotAux.erase_impL,
    LBDeriv.IsOneShotAux.erase_andR, LBDeriv.IsOneShotAux.erase_andR,
    LBDeriv.IsOneShotAux.erase_ax, LBDeriv.IsOneShotAux.erase_ax,
    LBDeriv.IsOneShotAux.erase_ax]
  rw [lbDeriv_cast_allL, lbDeriv_cast_impL, lbDeriv_cast_andR, lbDeriv_cast_andR,
    lbDeriv_cast_ax, lbDeriv_cast_ax, lbDeriv_cast_ax]
  rfl

/-- The Unseen University ground derivation `uuGroundSelectDeriv` is one-shot. -/
theorem uuGroundSelectDeriv_isOneShot {c₁ c₂ c₃ : UUCourse}
    (h₁ : IsRed c₁) (h₂ : IsGreen c₂) (h₃ : IsBlue c₃) :
    (uuGroundSelectDeriv h₁ h₂ h₃).IsOneShot :=
  ⟨uuGroundSelectOneShotAux true h₁ h₂ h₃, uuGroundSelectOneShotAux_erase_cast true h₁ h₂ h₃⟩

/-- Both worked Unseen University `LB` derivations `uuExampleGroundDeriv` and `uuExampleQueryDeriv`
are one-shot. -/
theorem uuExampleDeriv_isOneShot :
    uuExampleGroundDeriv.IsOneShot ∧ uuExampleQueryDeriv.IsOneShot := by
  have h1 : IsRed .al := trivial
  have h2 : IsGreen .lo := trivial
  have h3 : IsBlue .ai := trivial
  refine ⟨uuGroundSelectDeriv_isOneShot h1 h2 h3, ?_⟩
  let d := uuGroundSelectOneShotAux false h1 h2 h3
  have hSub : (GoalFormula.atom (uuS (.var .x) (.var .y) (.var .z))).subst
      (uuSelectSubst .al .lo .ai) =
      .atom (uuS (uuConst .al) (uuConst .lo) (uuConst .ai)) := by simp [uuSelectSubst]
  refine ⟨.exR (uuSelectSubst .al .lo .ai) (hSub.symm ▸ d), ?_⟩
  rw [LBDeriv.IsOneShotAux.erase_exR, lbDeriv_cast_exR (by simp [Function.comp_def]),
    isOneShotAux_erase_eqRec, lbDeriv_cast_comm]
  dsimp only [d]
  rw [uuGroundSelectOneShotAux_erase_cast false h1 h2 h3]
  rfl


end OneShotExamples

/-- Clause `(R(x) ∧ G(x)) → B(y)` separating general `LB` from single-shot unification in
`LB ⊕ U`. -/
def uuNonOneShotClause : DefClause uuLang UUVar :=
  .imp (.and (.atom (uuR (.var .x))) (.atom (uuG (.var .x)))) (uuB (.var .y))

/-- Minimal BLP program demonstrating non-one-shot completeness failure. -/
def uuNonOneShotProgram : LPProgram uuLang UUVar :=
  [uuNonOneShotClause, .atom (uuR (uuConst .al)), .atom (uuG (uuConst .lo))]

/-- Atomic goal `B(Da)` derivable in `LB` from `uuNonOneShotProgram` via non-one-shot `allL`. -/
def uuNonOneShotGoal : GoalFormula uuLang UUVar := .atom (uuB (uuConst .da))

/-- Explicit `LB` derivation of `uuNonOneShotProgram ▷ B(Da)` instantiating `y ↦ Da` while
leaving `x` free across the conjunctive body for independent `exR` instantiations `Al`, `Lo`. -/
def uuNonOneShotDeriv : LBDeriv uuNonOneShotProgram uuNonOneShotGoal :=
  let θ : UUVar → uuLang.Term UUVar | .x => .var .x | .y => uuConst .da | .z => .var .z
  .allL (D := uuNonOneShotClause) θ (by simp [uuNonOneShotProgram]) <|
    .impL (G := .and (.atom (uuR (.var .x))) (.atom (uuG (.var .x)))) (A := uuB (uuConst .da))
      (by simp [uuNonOneShotClause, θ]) <|
      .andR
        (.exR (fun _ ↦ uuConst .al) (.ax (by simp [uuNonOneShotProgram, uuR_subst])))
        (.exR (fun _ ↦ uuConst .lo) (.ax (by simp [uuNonOneShotProgram, uuG_subst])))

private inductive ValidCounterClause {N : Type z} : DefClause uuLang (UUVar ⊕ N) → Prop
  | factR : ValidCounterClause (.atom (uuR (uuConst .al)))
  | factG : ValidCounterClause (.atom (uuG (uuConst .lo)))
  | orig : ValidCounterClause (uuNonOneShotClause.relabel Sum.inl)
  | inst (m n : N) : ValidCounterClause
      (.imp (.and (.atom (uuR (.var (.inr m)))) (.atom (uuG (.var (.inr m)))))
        (uuB (.var (.inr n))))

private lemma validCounterClause_subst {N : Type z} (ρ : UUVar → N)
    {D : DefClause uuLang (UUVar ⊕ N)} (h : ValidCounterClause D) :
    ValidCounterClause (D.subst (nominalSubst ρ)) := by
  cases h with
  | factR => simp only [DefClause.subst, uuR_subst, uuConst_subst]; exact .factR
  | factG => simp only [DefClause.subst, uuG_subst, uuConst_subst]; exact .factG
  | orig =>
    simpa [uuNonOneShotClause, DefClause.relabel_def, nominalSubst_inl] using .inst (ρ .x) (ρ .y)
  | inst m n =>
    simp only [DefClause.subst, GoalFormula.subst, uuR_subst, uuG_subst, uuB_subst,
      nominalSubst_inr, Term.subst]
    exact .inst m n

@[reducible] private def CounterGoalInvariant {N : Type z} (I : N → uuLang.Term UUVar)
    (G : GoalFormula uuLang (UUVar ⊕ N)) : Prop :=
  (G = .atom (uuB (uuConst .da)) → False) ∧
  (∀ m : N, G = .and (.atom (uuR (.var (.inr m)))) (.atom (uuG (.var (.inr m)))) → False) ∧
  (∀ m : N, G = .atom (uuR (.var (.inr m))) → I m = uuConst .al) ∧
  (∀ m : N, G = .atom (uuG (.var (.inr m))) → I m = uuConst .lo)

private lemma lbuDeriv_counterGoal {N : Type z} {I : N → uuLang.Term UUVar} :
    ∀ {P : LPProgram uuLang (UUVar ⊕ N)} {G : GoalFormula uuLang (UUVar ⊕ N)}
      (R : LBUDeriv P G), (∀ D ∈ P, ValidCounterClause D) → R.Satisfies I →
      CounterGoalInvariant I G
  | _, _, .impR _, _, _ => ⟨fun h ↦ (by cases h), fun _ h ↦ (by cases h),
      fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | _, _, .orR0 _, _, _ | _, _, .orR1 _, _, _ => ⟨fun h ↦ (by cases h), fun _ h ↦ (by cases h),
      fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | _, _, .andR d₀ d₁, hP, hSat => by
    rcases hSat with ⟨h₀, h₁⟩
    have ih₀ := lbuDeriv_counterGoal d₀ hP h₀
    have ih₁ := lbuDeriv_counterGoal d₁ hP h₁
    refine ⟨fun h ↦ (by cases h), fun m hm ↦ ?_, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
    injection hm with e₀ e₁
    have hAl := ih₀.2.2.1 m e₀
    have hLo := ih₁.2.2.2 m e₁
    rw [hAl] at hLo; cases hLo
  | _, _, .ax (B := B), hP, hSat => by
    simp only [LBUDeriv.satisfies_ax, axConstraint_iff,
      atomUnifyEq_iff_unifEvalAtom_eq] at hSat
    rcases hSat with ⟨A, hmem, hEq⟩
    have hVC := hP _ hmem
    refine ⟨fun hB ↦ ?_, fun _ h ↦ (by cases h), fun m hB ↦ ?_, fun m hB ↦ ?_⟩
    · injection hB with hAt; subst hAt
      cases hVC with
      | factR =>
        rcases LPAtom.ext_iff.mp hEq with ⟨hAr, hRel, _⟩; cases hAr; cases hRel
      | factG =>
        rcases LPAtom.ext_iff.mp hEq with ⟨hAr, hRel, _⟩; cases hAr; cases hRel
    · injection hB with hAt; subst hAt
      cases hVC with
      | factR =>
        simp only [uuR, unifEvalAtom_def, LPAtom.subst_def] at hEq
        rcases LPAtom.ext_iff.mp hEq with ⟨_, _, hArgs⟩
        have h0 := (hArgs 0).symm
        simpa [Term.subst, uuConst_subst] using h0
      | factG =>
        rcases LPAtom.ext_iff.mp hEq with ⟨hAr, hRel, _⟩; cases hAr; cases hRel
    · injection hB with hAt; subst hAt
      cases hVC with
      | factR =>
        rcases LPAtom.ext_iff.mp hEq with ⟨hAr, hRel, _⟩; cases hAr; cases hRel
      | factG =>
        simp only [uuG, unifEvalAtom_def, LPAtom.subst_def] at hEq
        rcases LPAtom.ext_iff.mp hEq with ⟨_, _, hArgs⟩
        have h0 := (hArgs 0).symm
        simpa [Term.subst, uuConst_subst] using h0
  | _, _, .impL (G := G_c) (A := A_c) (B := B) hmem d, hP, hSat => by
    rcases hSat with ⟨hd, hEq⟩
    rw [atomUnifyEq_iff_unifEvalAtom_eq] at hEq
    have ih := lbuDeriv_counterGoal d hP hd
    have hVC := hP _ hmem
    cases hVC with
    | inst m n => exact False.elim (ih.2.1 m rfl)
    | orig =>
      refine ⟨fun hB ↦ ?_, fun _ h ↦ (by cases h), fun m hB ↦ ?_, fun m hB ↦ ?_⟩
      · injection hB with hAt; subst hAt
        rw [unifEvalAtom_def, unifEvalAtom_def] at hEq
        simp only [uuB_subst, uuConst_subst, Term.subst, Function.comp_apply,
          Sum.elim_inl] at hEq
        simp only [uuB] at hEq
        rcases LPAtom.ext_iff.mp hEq with ⟨_, _, hArgs⟩
        have h0 : Term.var UUVar.y = uuConst UUCourse.da := hArgs 0
        cases h0
      · injection hB with hAt; subst hAt
        rcases LPAtom.ext_iff.mp hEq with ⟨hAr, hRel, _⟩; cases hAr; cases hRel
      · injection hB with hAt; subst hAt
        rcases LPAtom.ext_iff.mp hEq with ⟨hAr, hRel, _⟩; cases hAr; cases hRel
  | _, _, .andL hmem _, hP, _ => by cases hP _ hmem
  | _, _, .allL ρ hmem _ d, hP, hSat => by
    refine lbuDeriv_counterGoal d (fun D' hm ↦ ?_) hSat
    rcases List.mem_cons.mp hm with rfl | hm
    · exact validCounterClause_subst ρ (hP _ hmem)
    · exact hP _ hm
  | _, _, .exR ρ _ d, hP, hSat => by
    have ih := lbuDeriv_counterGoal d hP hSat
    refine ⟨fun hG ↦ ih.1 (by simp [hG, uuB_subst, uuConst_subst]),
      fun m hG ↦ ih.2.1 m (by simp [hG, uuR_subst, uuG_subst, nominalSubst_inr]),
      fun m hG ↦ ih.2.2.1 m (by simp [hG, uuR_subst, nominalSubst_inr]),
      fun m hG ↦ ih.2.2.2 m (by simp [hG, uuG_subst, nominalSubst_inr])⟩

/-- Completeness counterexample showing that unrestricted `LB` is strictly stronger than
single-shot nominal unification in `LB ⊕ U`: `uuNonOneShotProgram ▷ B(Da)` is provable in `LB`,
yet has no coherent `LB ⊕ U` reduction. -/
theorem lbuDeriv_non_oneShot_incomplete :
    LBProves uuNonOneShotProgram uuNonOneShotGoal ∧
      ∀ {N : Type z}
        (R : LBUDeriv
          (LPProgram.relabel (Sum.inl : UUVar → UUVar ⊕ N) uuNonOneShotProgram)
          (uuNonOneShotGoal.relabel Sum.inl))
        (I : N → uuLang.Term UUVar), ¬ R.Satisfies I := by
  refine ⟨⟨uuNonOneShotDeriv⟩, fun {N} R I hSat ↦ ?_⟩
  have hP : ∀ D ∈ LPProgram.relabel (Sum.inl : UUVar → UUVar ⊕ N) uuNonOneShotProgram,
      ValidCounterClause D := by
    intro D hD
    simp only [uuNonOneShotProgram, LPProgram.relabel_def, LPProgram.subst_def, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl
    · exact .orig
    · simp only [DefClause.subst, uuR_subst, uuConst_subst]; exact .factR
    · simp only [DefClause.subst, uuG_subst, uuConst_subst]; exact .factG
  have hInv := lbuDeriv_counterGoal R hP hSat
  exact hInv.1 (by simp [uuNonOneShotGoal, GoalFormula.relabel_def, uuB_subst, uuConst_subst])


section DisjunctiveErratum

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}

/-- Disjunctive atom-matching condition requiring identical arity and relation symbol together
with agreement of evaluated arguments on at least one argument position. -/
def AtomUnifyDisj (A B : LPAtom L (V ⊕ N)) (I : N → L.Term V) : Prop :=
  ∃ h : A.arity = B.arity, h ▸ A.rel = B.rel ∧
    ∃ i : Fin A.arity, unifEvalTerm I (A.args i) = unifEvalTerm I (B.args (Fin.cast h i))


/-- Disjunctive axiom side condition over atomic program clauses using `AtomUnifyDisj`. -/
def axConstraintDisj (P : LPProgram L (V ⊕ N)) (B : LPAtom L (V ⊕ N)) (I : N → L.Term V) : Prop :=
  match P with
  | [] => False
  | .atom A :: rest => (A.Similar B ∧ AtomUnifyDisj A B I) ∨ axConstraintDisj rest B I
  | _ :: rest => axConstraintDisj rest B I

end DisjunctiveErratum

/-! ### Disjunctive-Matching Erratum and Example 7.8 -/

/-- Variant of `LB ⊕ U` reduction trees evaluated against the disjunctive atom-matching condition
`AtomUnifyDisj`. -/
inductive LBUDerivDisj {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z} :
    LPProgram L (V ⊕ N) → GoalFormula L (V ⊕ N) → Type (max u v w z)
  | impR {P D G} : LBUDerivDisj (D :: P) G → LBUDerivDisj P (.imp D G)
  | andR {P G₀ G₁} : LBUDerivDisj P G₀ → LBUDerivDisj P G₁ → LBUDerivDisj P (.and G₀ G₁)
  | orR0 {P G₀ G₁} : LBUDerivDisj P G₀ → LBUDerivDisj P (.or G₀ G₁)
  | orR1 {P G₀ G₁} : LBUDerivDisj P G₁ → LBUDerivDisj P (.or G₀ G₁)
  | ax {P B} : LBUDerivDisj P (.atom B)
  | impL {P G A B} : DefClause.imp G A ∈ P → LBUDerivDisj P G → LBUDerivDisj P (.atom B)
  | andL {P D₀ D₁ A} :
      DefClause.and D₀ D₁ ∈ P → LBUDerivDisj (D₀ :: D₁ :: P) (.atom A) → LBUDerivDisj P (.atom A)
  | allL {P D A} (ρ : V → N) :
      D ∈ P → FreshNominalFor (clauseObjVars D) (queryNominals (P, .atom A)) ρ →
      LBUDerivDisj (D.subst (nominalSubst ρ) :: P) (.atom A) → LBUDerivDisj P (.atom A)
  | exR {P G} (ρ : V → N) :
      FreshNominalFor (goalObjVars G) (queryNominals (P, G)) ρ →
      LBUDerivDisj P (G.subst (nominalSubst ρ)) → LBUDerivDisj P G

/-- Constraint satisfaction for `LBUDerivDisj` using `axConstraintDisj` and `AtomUnifyDisj`. -/
@[simp] def LBUDerivDisj.Satisfies {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (I : N → L.Term V) :
    ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}, LBUDerivDisj P G → Prop
  | _, _, .impR d => d.Satisfies I | _, _, .andR d₀ d₁ => d₀.Satisfies I ∧ d₁.Satisfies I
  | _, _, .orR0 d => d.Satisfies I | _, _, .orR1 d => d.Satisfies I
  | P, _, .ax (B := B) => axConstraintDisj P B I
  | _, _, .impL (A := A) (B := B) _ d => d.Satisfies I ∧ AtomUnifyDisj A B I
  | _, _, .andL _ d => d.Satisfies I | _, _, .allL _ _ _ d => d.Satisfies I
  | _, _, .exR _ _ d => d.Satisfies I

/-- Proof-tree erasure for `LBUDerivDisj`. -/
@[simp] def LBUDerivDisj.toTree {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z} :
    ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}, LBUDerivDisj P G → LPTree L (V ⊕ N)
  | P, _, .impR (D := D) (G := G) d => .node .impR (P, .imp D G) [d.toTree]
  | P, _, .andR (G₀ := G₀) (G₁ := G₁) d₀ d₁ => .node .andR (P, .and G₀ G₁) [d₀.toTree, d₁.toTree]
  | P, _, .orR0 (G₀ := G₀) (G₁ := G₁) d => .node .orR0 (P, .or G₀ G₁) [d.toTree]
  | P, _, .orR1 (G₀ := G₀) (G₁ := G₁) d => .node .orR1 (P, .or G₀ G₁) [d.toTree]
  | P, _, .ax (B := B) => .node .ax (P, .atom B) []
  | P, _, .impL (B := B) _ d => .node .impL (P, .atom B) [d.toTree]
  | P, _, .andL (A := A) _ d => .node .andL (P, .atom A) [d.toTree]
  | P, _, .allL (A := A) _ _ _ d => .node .allL (P, .atom A) [d.toTree]
  | P, G, .exR _ _ d => .node .exR (P, G) [d.toTree]

@[simp] theorem LBUDerivDisj.toTree_root {L : FirstOrder.Language.{u, v}} {V : Type w}
    {N : Type z} : ∀ {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
      (R : LBUDerivDisj P G), R.toTree.root = (P, G)
  | _, _, .impR _ | _, _, .andR _ _ | _, _, .orR0 _ | _, _, .orR1 _
  | _, _, .ax | _, _, .impL _ _ | _, _, .andL _ _ | _, _, .allL _ _ _ _ | _, _, .exR _ _ _ => rfl

/-- Pointwise `σ_I`-evaluation of an `LBUDerivDisj` tree. -/
def LBUDerivDisj.evalTree {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (I : N → L.Term V) {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    (R : LBUDerivDisj P G) : LPTree L V := R.toTree.map (unifEvalQuery I)

/-- The enriched Unseen University program `P` over `UUVar ⊕ UUNominal`. -/
def uuProgramEnriched : LPProgram uuLang (UUVar ⊕ UUNominal) := LPProgram.relabel Sum.inl uuProgram
/-- The enriched initial query goal `S(x, y, z)` over `UUVar ⊕ UUNominal`. -/
def uuQueryEnriched : GoalFormula uuLang (UUVar ⊕ UUNominal) :=
  (GoalFormula.atom (uuS (.var .x) (.var .y) (.var .z))).relabel Sum.inl
/-- Existential nominal map `x ↦ m₁, y ↦ m₂, z ↦ m₃`. -/
def uuNominalMapM : UUVar → UUNominal | .x => .m1 | .y => .m2 | .z => .m3
/-- Universal nominal map `x ↦ n₁, y ↦ n₂, z ↦ n₃`. -/
def uuNominalMapN : UUVar → UUNominal | .x => .n1 | .y => .n2 | .z => .n3

/-- Instantiation of `uuQueryEnriched` under `nominalSubst uuNominalMapM`. -/
theorem uuQueryEnriched_subst_m : uuQueryEnriched.subst (nominalSubst uuNominalMapM) =
    .atom (uuS (.var (.inr .m1)) (.var (.inr .m2)) (.var (.inr .m3))) := by
  simp [uuQueryEnriched, GoalFormula.relabel_def, nominalSubst_inl, uuNominalMapM]
/-- Instantiation of enriched `uuID` under `nominalSubst uuNominalMapN`. -/
theorem uuID_enriched_subst_n :
    (uuID.relabel (Sum.inl : UUVar → UUVar ⊕ UUNominal)).subst (nominalSubst uuNominalMapN) =
      .imp (.and (.and (.atom (uuR (.var (.inr .n1)))) (.atom (uuG (.var (.inr .n2)))))
        (.atom (uuB (.var (.inr .n3)))))
        (uuS (.var (.inr .n1)) (.var (.inr .n2)) (.var (.inr .n3))) := by
  simp [uuID, DefClause.relabel_def, nominalSubst_inl, uuNominalMapN]
/-- On 0-ary atoms, the empty disjunction `AtomUnifyDisj` is `False`, whereas `AtomUnifyEq` is
always satisfied for identical relations. -/
theorem atomUnifyDisj_zero_arity_false {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (r : L.Relations 0) (I : N → L.Term V) :
    ¬ AtomUnifyDisj (LPAtom.mk (arity := 0) r Fin.elim0) (LPAtom.mk (arity := 0) r Fin.elim0) I ∧
      AtomUnifyEq (LPAtom.mk (arity := 0) r Fin.elim0) (LPAtom.mk (arity := 0) r Fin.elim0) I :=
  ⟨fun ⟨_, _, i, _⟩ ↦ Fin.elim0 i, ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩⟩

/-- Concrete counterexample on `uuLang` showing `AtomUnifyDisj` holds even when the evaluated
atoms are unequal (`S(Al, Lo, AI) ≠ S(Al, Al, Al)`). -/
theorem atomUnifyDisj_not_eq_example :
    ∃ (A B : LPAtom uuLang (UUVar ⊕ UUNominal)) (I : UUNominal → uuLang.Term UUVar),
      AtomUnifyDisj A B I ∧ unifEvalAtom I A ≠ unifEvalAtom I B := by
  let A : LPAtom uuLang (UUVar ⊕ UUNominal) :=
    uuS (.var (.inr .n1)) (.var (.inr .n2)) (.var (.inr .n3))
  let B : LPAtom uuLang (UUVar ⊕ UUNominal) := uuS (uuConst .al) (uuConst .al) (uuConst .al)
  let I : UUNominal → uuLang.Term UUVar
    | .n1 | .m1 => uuConst .al | .n2 | .m2 => uuConst .lo | .n3 | .m3 => uuConst .ai
  refine ⟨A, B, I,
    ⟨rfl, rfl, (0 : Fin 3), by simp [A, B, I, uuS, unifEvalTerm_def, uuConst_subst]⟩, ?_⟩
  intro hEq; rcases LPAtom.ext_iff.mp hEq with ⟨_, _, hargs⟩
  have h1 := hargs (1 : Fin 3)
  have h1' : uuConst (V := UUVar) .lo = uuConst .al := by
    simpa [A, B, I, unifEvalAtom_def, LPAtom.subst_def, uuConst_subst, uuS] using h1
  have h2 : UUCourse.lo = .al := congrArg (fun | .func (l := 0) c _ => c | _ => .al) h1'
  cases h2

lemma uu_fresh_nom_m :
    FreshNominalFor (goalObjVars uuQueryEnriched)
      (queryNominals (uuProgramEnriched, uuQueryEnriched)) uuNominalMapM :=
  ⟨fun a _ b _ h ↦ by cases a <;> cases b <;> cases h <;> rfl,
   fun _ _ hv ↦ hv.elim progNominals_relabel_inl (goalNominals_relabel_inl _ _)⟩

lemma uu_fresh_nom_n :
    FreshNominalFor (clauseObjVars (uuID.relabel (Sum.inl : UUVar → UUVar ⊕ UUNominal)))
      (queryNominals (uuProgramEnriched,
        .atom (uuS (.var (.inr .m1)) (.var (.inr .m2)) (.var (.inr .m3))))) uuNominalMapN := by
  refine ⟨fun a _ b _ h ↦ by cases a <;> cases b <;> cases h <;> rfl, fun v _ hv ↦ ?_⟩
  rcases hv with h | h
  · exact progNominals_relabel_inl h
  · simp only [goalNominals, atomNominals_def, uuS, Set.mem_iUnion] at h
    rcases h with ⟨⟨i, hi'⟩, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      · simp [termNominals_var_inr] at hi
        cases v <;> simp [uuNominalMapN] at hi

/-- Counterexample refuting faithfulness of `LB ⊕ U` under coordinatewise disjunctive atom
matching: `uuProgram ▷ S(Al, Al, Al)` has a coherent `LBUDerivDisj` reduction even though
`S(Al, Al, Al)` has no `LB` proof. -/
theorem not_faithful_disjunctive_unify :
    ∃ (P : LPProgram uuLang (UUVar ⊕ UUNominal)) (G : GoalFormula uuLang (UUVar ⊕ UUNominal))
      (R : LBUDerivDisj P G) (I : UUNominal → uuLang.Term UUVar),
      R.Satisfies I ∧ ¬ IsLBProof (R.evalTree I) ∧
        ¬ LBProves (unifEvalProg I P) (unifEvalGoal I G) := by
  let Bgoal : GoalFormula uuLang (UUVar ⊕ UUNominal) :=
    .atom (uuS (uuConst .al) (uuConst .al) (uuConst .al))
  let I : UUNominal → uuLang.Term UUVar
    | .n1 | .m1 => uuConst .al | .n2 | .m2 => uuConst .lo | .n3 | .m3 => uuConst .ai
  have hFresh : FreshNominalFor
      (clauseObjVars (uuID.relabel (Sum.inl : UUVar → UUVar ⊕ UUNominal)))
      (queryNominals (uuProgramEnriched, Bgoal)) uuNominalMapN := by
    refine ⟨fun a _ b _ h ↦ by cases a <;> cases b <;> cases h <;> rfl, fun v _ hv ↦ ?_⟩
    rcases hv with h | h
    · exact progNominals_relabel_inl h
    · simp only [Bgoal, goalNominals, atomNominals_def, uuS, Set.mem_iUnion] at h
      rcases h with ⟨⟨i, hi'⟩, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [termNominals_uuConst] at hi
  let R : LBUDerivDisj uuProgramEnriched Bgoal :=
    .allL uuNominalMapN (mem_relabel_inl (by simp [uuProgram, uuED])) hFresh <|
      .impL (by rw [uuID_enriched_subst_n]; exact List.mem_cons_self) <|
        .andR (.andR .ax .ax) .ax
  have hSat : R.Satisfies I := by
    simp only [R]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩,
      ⟨rfl, rfl, (0 : Fin 3), by simp [uuS, I, unifEvalTerm_def, uuConst_subst]⟩⟩
    · exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, (0 : Fin 1),
        by simp [uuR, LPAtom.subst_def, unifEvalTerm_def, uuConst_subst, I]⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, (0 : Fin 1),
        by simp [uuG, LPAtom.subst_def, unifEvalTerm_def, uuConst_subst, I]⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩,
        ⟨rfl, rfl, (0 : Fin 1),
          by simp [uuB, LPAtom.subst_def, unifEvalTerm_def, uuConst_subst, I]⟩⟩))))))))
  have hNotProves : ¬ LBProves (unifEvalProg I uuProgramEnriched) (unifEvalGoal I Bgoal) := by
    have hP : unifEvalProg I uuProgramEnriched = uuProgram := unifEvalProg_relabel_inl I uuProgram
    have hG : unifEvalGoal I Bgoal = .atom (uuS (uuConst .al) (uuConst .al) (uuConst .al)) := by
      simp [Bgoal, unifEvalAtom_def]
    rw [hP, hG, uuProgram_select_iff]; rintro ⟨_, hGreen, _⟩; exact hGreen
  have hNotProof : ¬ IsLBProof (R.evalTree I) := by
    intro hProof; rw [isLBProof_iff_exists_lbDeriv] at hProof
    rcases hProof with ⟨P', G', d, hd⟩
    have hr := congrArg LPTree.root hd
    simp only [LBUDerivDisj.evalTree, LPTree.root_map, LBUDerivDisj.toTree_root,
      LBDeriv.toTree_root, unifEvalQuery_mk] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr; exact hNotProves ⟨d⟩
  exact ⟨uuProgramEnriched, Bgoal, R, I, hSat, hNotProof, hNotProves⟩

/-- The explicit nominal constraint trace for `uuProgram ▷ ∃ x y z, S(x, y, z)`. -/
def uuLBUTrace : LBUDeriv uuProgramEnriched uuQueryEnriched :=
  .exR uuNominalMapM uu_fresh_nom_m <|
    LBUDeriv.cast rfl uuQueryEnriched_subst_m.symm <|
      .allL (D := uuID.relabel Sum.inl) uuNominalMapN
        (mem_relabel_inl (by simp [uuProgram, uuED])) uu_fresh_nom_n
        (.impL (G := .and (.and (.atom (uuR (.var (.inr .n1)))) (.atom (uuG (.var (.inr .n2)))))
            (.atom (uuB (.var (.inr .n3)))))
          (A := uuS (.var (.inr .n1)) (.var (.inr .n2)) (.var (.inr .n3)))
          (by rw [uuID_enriched_subst_n]; exact List.mem_cons_self) (.andR (.andR .ax .ax) .ax))

private lemma uuUnary_unify_iff (r₁ r₂ : UUUnaryRel)
    (a b : uuLang.Term (UUVar ⊕ UUNominal)) (I : UUNominal → uuLang.Term UUVar) :
    AtomUnifyEq (LPAtom.mk (arity := 1) r₁ ![a]) (LPAtom.mk (arity := 1) r₂ ![b]) I ↔
      r₁ = r₂ ∧ unifEvalTerm I a = unifEvalTerm I b := by
  rw [atomUnifyEq_iff_unifEvalAtom_eq, unifEvalAtom_def, unifEvalAtom_def,
    LPAtom.subst_def, LPAtom.subst_def]; constructor
  · intro h; have hr : r₁ = r₂ := by rcases LPAtom.ext_iff.mp h with ⟨_, hr, _⟩; exact hr
    subst hr; rcases LPAtom.ext_iff.mp h with ⟨_, _, hargs⟩; exact ⟨rfl, hargs 0⟩
  · rintro ⟨rfl, hts⟩; congr 1; exact fin1_funext _ _ hts

private lemma uuS_unify_iff (I : UUNominal → uuLang.Term UUVar) :
    AtomUnifyEq (uuS (.var (.inr .n1)) (.var (.inr .n2)) (.var (.inr .n3)))
      (uuS (.var (.inr .m1)) (.var (.inr .m2)) (.var (.inr .m3))) I ↔
      I .n1 = I .m1 ∧ I .n2 = I .m2 ∧ I .n3 = I .m3 := by
  rw [atomUnifyEq_iff_unifEvalAtom_eq, unifEvalAtom_def, unifEvalAtom_def,
    LPAtom.subst_def, LPAtom.subst_def]; dsimp only [uuS]; constructor
  · intro h; rcases LPAtom.ext_iff.mp h with ⟨_, _, hargs⟩; exact ⟨hargs 0, hargs 1, hargs 2⟩
  · rintro ⟨h1, h2, h3⟩; congr 1; exact fin3_funext _ _ h1 h2 h3

private lemma uu_mem_enriched_iff (D : DefClause uuLang (UUVar ⊕ UUNominal)) :
    D ∈ (uuID.relabel Sum.inl).subst (nominalSubst uuNominalMapN) :: uuProgramEnriched ↔
      D = (uuID.relabel Sum.inl).subst (nominalSubst uuNominalMapN) ∨
      D = .atom (uuR (uuConst .al)) ∨ D = .atom (uuR (uuConst .pr)) ∨
      D = .atom (uuR (uuConst .gr)) ∨ D = .atom (uuG (uuConst .lo)) ∨
      D = .atom (uuG (uuConst .ca)) ∨ D = .atom (uuG (uuConst .au)) ∨
      D = .atom (uuB (uuConst .da)) ∨ D = .atom (uuB (uuConst .co)) ∨
      D = .atom (uuB (uuConst .ai)) ∨ D = uuID.relabel Sum.inl := by
  simp only [uuProgramEnriched, uuProgram, uuED, LPProgram.relabel_def, LPProgram.subst_def,
    DefClause.relabel_def, List.map_append, List.map_cons, List.map_nil, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false, DefClause.subst, uuR_subst, uuG_subst,
    uuB_subst, uuConst_subst, or_assoc]

private lemma uuUnary_ax_iff (I : UUNominal → uuLang.Term UUVar) (relU : UUUnaryRel)
    (n : UUNominal) :
    axConstraint ((uuID.relabel Sum.inl).subst (nominalSubst uuNominalMapN) :: uuProgramEnriched)
      (LPAtom.mk (arity := 1) relU ![.var (.inr n)]) I ↔
      match relU with
      | .r => I n = uuConst .al ∨ I n = uuConst .pr ∨ I n = uuConst .gr
      | .g => I n = uuConst .lo ∨ I n = uuConst .ca ∨ I n = uuConst .au
      | .b => I n = uuConst .da ∨ I n = uuConst .co ∨ I n = uuConst .ai := by
  have hu : ∀ (r' : UUUnaryRel) (c : UUCourse),
      AtomUnifyEq (LPAtom.mk (arity := 1) r' ![uuConst c])
        (LPAtom.mk (arity := 1) relU ![.var (.inr n)]) I ↔ r' = relU ∧ I n = uuConst c :=
    fun r' c ↦ by
      simpa [unifEvalTerm_def, uuConst_subst, eq_comm] using
        uuUnary_unify_iff r' relU (uuConst c) (.var (.inr n)) I
  rw [axConstraint_iff]; constructor
  · rintro ⟨A, hmem, hEq⟩; rw [uu_mem_enriched_iff] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h
    · rw [uuID_enriched_subst_n] at h; cases h
    · cases h; rcases (hu .r .al).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inl he
    · cases h; rcases (hu .r .pr).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inr (Or.inl he)
    · cases h; rcases (hu .r .gr).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inr (Or.inr he)
    · cases h; rcases (hu .g .lo).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inl he
    · cases h; rcases (hu .g .ca).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inr (Or.inl he)
    · cases h; rcases (hu .g .au).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inr (Or.inr he)
    · cases h; rcases (hu .b .da).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inl he
    · cases h; rcases (hu .b .co).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inr (Or.inl he)
    · cases h; rcases (hu .b .ai).mp hEq with ⟨hr, he⟩; cases hr; exact Or.inr (Or.inr he)
    · simp [uuID, DefClause.relabel_def] at h
  · cases relU <;> rintro (he | he | he) <;>
      exact ⟨_, by rw [uu_mem_enriched_iff]; simp [uuR, uuG, uuB], (hu _ _).mpr ⟨rfl, he⟩⟩

/-- Exact characterization of all nominal interpretations satisfying `uuLBUTrace`. -/
theorem uuLBUTrace_satisfies_iff (I : UUNominal → uuLang.Term UUVar) :
    uuLBUTrace.Satisfies I ↔
      (I .n1 = uuConst .al ∨ I .n1 = uuConst .pr ∨ I .n1 = uuConst .gr) ∧
      (I .n2 = uuConst .lo ∨ I .n2 = uuConst .ca ∨ I .n2 = uuConst .au) ∧
      (I .n3 = uuConst .da ∨ I .n3 = uuConst .co ∨ I .n3 = uuConst .ai) ∧
      I .n1 = I .m1 ∧ I .n2 = I .m2 ∧ I .n3 = I .m3 := by
  dsimp only [uuLBUTrace]
  erw [LBUDeriv.satisfies_exR, LBUDeriv.satisfies_cast, LBUDeriv.satisfies_allL,
    LBUDeriv.satisfies_impL_iff, LBUDeriv.satisfies_andR_iff, LBUDeriv.satisfies_andR_iff,
    LBUDeriv.satisfies_ax, LBUDeriv.satisfies_ax, LBUDeriv.satisfies_ax]
  dsimp only [uuR, uuG, uuB]
  rw [uuUnary_ax_iff I .r .n1, uuUnary_ax_iff I .g .n2, uuUnary_ax_iff I .b .n3, uuS_unify_iff]
  tauto

/-- Course-valued specialization of `uuLBUTrace_satisfies_iff`. -/
theorem uuLBUTrace_satisfies_courses (f : UUNominal → UUCourse) :
    uuLBUTrace.Satisfies (fun n ↦ uuConst (f n)) ↔
      IsRed (f .n1) ∧ IsGreen (f .n2) ∧ IsBlue (f .n3) ∧
        f .n1 = f .m1 ∧ f .n2 = f .m2 ∧ f .n3 = f .m3 := by
  have hc : ∀ c₁ c₂ : UUCourse, uuConst (V := UUVar) c₁ = uuConst c₂ ↔ c₁ = c₂ :=
    fun _ _ ↦ ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ rfl⟩
  have hr : ∀ c : UUCourse, IsRed c ↔ c = .al ∨ c = .pr ∨ c = .gr :=
    fun c ↦ by cases c <;> simp [IsRed]
  have hg : ∀ c : UUCourse, IsGreen c ↔ c = .lo ∨ c = .ca ∨ c = .au :=
    fun c ↦ by cases c <;> simp [IsGreen]
  have hb : ∀ c : UUCourse, IsBlue c ↔ c = .da ∨ c = .co ∨ c = .ai :=
    fun c ↦ by cases c <;> simp [IsBlue]
  rw [uuLBUTrace_satisfies_iff]; simp only [hc]; rw [hr, hg, hb]

/-- Sample nominal interpretation mapping `n₁ = m₁ ↦ Al`, `n₂ = m₂ ↦ Lo`, `n₃ = m₃ ↦ AI`. -/
def uuSampleInterp : UUNominal → uuLang.Term UUVar
  | .n1 | .m1 => uuConst .al | .n2 | .m2 => uuConst .lo | .n3 | .m3 => uuConst .ai

/-- The sample interpretation satisfies `uuLBUTrace`. -/
theorem uuLBUTrace_satisfies_sample : uuLBUTrace.Satisfies uuSampleInterp := by
  rw [uuLBUTrace_satisfies_iff]
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩

/-- Evaluating `uuLBUTrace` under `uuSampleInterp` reproduces `uuExampleQueryDeriv.toTree`. -/
theorem uuLBUTrace_evalTree_sample :
    uuLBUTrace.evalTree uuSampleInterp = uuExampleQueryDeriv.toTree := by
  dsimp only [uuLBUTrace, uuExampleQueryDeriv]
  erw [LBUDeriv.evalTree_def, LBUDeriv.toTree_exR, LPTree.map_node, List.map_cons,
    List.map_nil, LBDeriv.toTree_exR]
  rw [← LBUDeriv.evalTree_def, LBUDeriv.evalTree_cast, LBDeriv.toTree_cast]
  dsimp only [uuExampleGroundDeriv, uuGroundSelectDeriv]
  erw [LBUDeriv.evalTree_def, LBUDeriv.toTree_allL, LBUDeriv.toTree_impL,
    LBUDeriv.toTree_andR, LBUDeriv.toTree_andR, LBUDeriv.toTree_ax, LBUDeriv.toTree_ax,
    LBUDeriv.toTree_ax, LBDeriv.toTree_allL, LBDeriv.toTree_impL, LBDeriv.toTree_andR,
    LBDeriv.toTree_andR, LBDeriv.toTree_ax, LBDeriv.toTree_ax, LBDeriv.toTree_ax]
  simp [unifEvalQuery_mk, unifEvalAtom_def, uuProgramEnriched, uuQueryEnriched, uuID,
    uuSelectSubst, nominalSubst_inl, uuNominalMapN, uuSampleInterp, DefClause.relabel_def]

end Papers.arxiv_2301_02125
