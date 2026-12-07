module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391v1, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.SetTheory.ZFC.Basic

import Mathlib.Tactic.Linarith

/-!
# Mizar Core Syntax, Negation Desugaring, and Semantics

This module formalizes the core Mizar syntax, internal normalization invariants, de Bruijn level
convention, typing reification, and Tarskian soft-type semantics described in Sections 2 and 3.1 of
Mario Carneiro, *Reimplementing Mizar in Rust* (`arXiv:2304.08391v1`, `main.tex:271`,
`main.tex:274-334`).

## Main definitions

- `Papers.arxiv_2304_08391.Term`, `MizarType`, `Attr`, `Formula`: the mutual core grammar
  (`main.tex:277-307`).
- `Papers.arxiv_2304_08391.mkNeg`, `mkConj`, `mkImp`, `mkOr`, `mkIff`, `mkExists`, `normalize`:
  internal negation desugaring, double-negation cancellation, and conjunction flattening
  (`main.tex:271`, `main.tex:315-316`).
- `Papers.arxiv_2304_08391.levelIndexEquiv`: bijection between de Bruijn levels and de Bruijn
  indices at depth `d` (`main.tex:325`).
- `Papers.arxiv_2304_08391.CoreModel`, `evalTerm`, `evalType`, `evalAttr`, `evalFormula`:
  universe-polymorphic soft-type semantics over a carrier `U`, together with a concrete
  non-degenerate `ZFSet` model witness `zfCoreModel`.

## Main results

- `Papers.arxiv_2304_08391.isNormalized_normalize` and `evalFormula_normalize`: normalization
  establishes Mizar's double-negation-free, flat-conjunction invariant while preserving truth.
- `Papers.arxiv_2304_08391.mkOr_eq_mkImp_mkNeg`: `P ∨ Q` and `¬P → Q` normalize to identical
  syntax (`main.tex:271`).
- `Papers.arxiv_2304_08391.evalFormula_qual_cons_attr`: `(t : χ τ) ↔ (t is χ) ∧ (t : τ)`
  (`main.tex:318`).
- `Papers.arxiv_2304_08391.evalTerm_choice_spec`: nonempty types justify `the τ`
  (`main.tex:311`).
-/

public section

namespace Papers.arxiv_2304_08391

universe u

/-- Identifier roles for variables in Mizar core syntax (`main.tex:282`, `main.tex:322-328`):
locus variables (`a`), bound de Bruijn levels (`b`), constants (`c`), inference constants (`d`),
and equalizer equivalence classes (`e`). -/
public inductive VarKind : Type
  | locus
  | bound
  | const
  | infConst
  | equivClass
  deriving DecidableEq, Repr

/-- Functor symbol kinds in Mizar core syntax (`main.tex:284`, `main.tex:329-332`):
scheme functors (`F`), aggregate structure constructors (`G`), regular functors (`K`),
and structure selectors (`U`). -/
public inductive FunctorKind : Type
  | scheme
  | aggregate
  | regular
  | selector
  deriving DecidableEq, Repr

/-- Predicate symbol kinds in Mizar core syntax (`main.tex:301`, `main.tex:329-330`):
scheme predicates (`P`) and regular predicates (`R`). -/
public inductive PredKind : Type
  | scheme
  | regular
  deriving DecidableEq, Repr

/-- Base type constructor kinds in Mizar core syntax (`main.tex:288-289`, `main.tex:311`):
modes (`T_M`) and structure types (`T_G`). -/
public inductive BaseTypeKind : Type
  | mode
  | structType
  deriving DecidableEq, Repr

mutual
  /-- Mizar core terms (`main.tex:282-287`): variables, numerals, functors, private functors
  with stored expansion, indefinite description `the τ`, and Fraenkel set comprehensions. -/
  public inductive Term : Type
    | var (kind : VarKind) (id : ℕ) : Term
    | numeral (n : ℕ) : Term
    | functor (kind : FunctorKind) (id : ℕ) (args : List Term) : Term
    | privFunctor (id : ℕ) (args : List Term) (body : Term) : Term
    | choice (ty : MizarType) : Term
    | fraenkel (body : Term) (binders : List MizarType) (guard : Formula) : Term

  /-- Mizar core types (`main.tex:288-289`): a cluster of attributes applied to a mode or
  structure base type. -/
  public inductive MizarType : Type
    | mk (attrs : List Attr) (kind : BaseTypeKind) (id : ℕ) (args : List Term) : MizarType

  /-- Mizar attributes (`main.tex:290`): signed attribute `±V(t₁, ..., tₙ)`. -/
  public inductive Attr : Type
    | mk (positive : Bool) (id : ℕ) (args : List Term) : Attr

  /-- Mizar core formulas (`main.tex:296-304`): truth, negation, `n`-ary conjunction,
  flex-conjunction, universal quantification, predicates, private predicates with stored
  expansion, attribute qualification `t is χ`, and type qualification `t : τ`. -/
  public inductive Formula : Type
    | top : Formula
    | neg (body : Formula) : Formula
    | conj (conjuncts : List Formula) : Formula
    | flexConj (lower : Term) (upper : Term) (body : Formula) : Formula
    | forall_ (dom : MizarType) (body : Formula) : Formula
    | pred (kind : PredKind) (id : ℕ) (args : List Term) : Formula
    | privPred (id : ℕ) (args : List Term) (body : Formula) : Formula
    | isAttr (term : Term) (attr : Attr) : Formula
    | qual (term : Term) (ty : MizarType) : Formula
end

/-- Prepend a single attribute `χ` to a Mizar type `τ`, forming `χ τ` (`main.tex:318`). -/
@[expose]
public def MizarType.consAttr (χ : Attr) : MizarType → MizarType
  | .mk attrs kind id args => .mk (χ :: attrs) kind id args

/-- Construct a negation while eagerly cancelling double negations (`main.tex:271`,
`main.tex:315`). -/
@[expose]
public def mkNeg : Formula → Formula
  | .neg φ => φ
  | φ => .neg φ

/-- Flatten nested conjunctions one level deep (`main.tex:316`). -/
@[expose]
public def flattenConjList : List Formula → List Formula
  | [] => []
  | .conj cs :: rest => cs ++ flattenConjList rest
  | φ :: rest => φ :: flattenConjList rest

/-- Construct an `n`-ary conjunction with flattened child conjunctions (`main.tex:316`). -/
@[expose]
public def mkConj (fs : List Formula) : Formula :=
  .conj (flattenConjList fs)

/-- Desugared implication `P → Q := ¬(P ∧ ¬Q)` (`main.tex:271`). -/
@[expose]
public def mkImp (P Q : Formula) : Formula :=
  mkNeg (mkConj [P, mkNeg Q])

/-- Desugared disjunction `P ∨ Q := ¬(¬P ∧ ¬Q)` (`main.tex:271`). -/
@[expose]
public def mkOr (P Q : Formula) : Formula :=
  mkNeg (mkConj [mkNeg P, mkNeg Q])

/-- Desugared biconditional `P ↔ Q := ¬(P ∧ ¬Q) ∧ ¬(Q ∧ ¬P)` (`main.tex:271`). -/
@[expose]
public def mkIff (P Q : Formula) : Formula :=
  mkConj [mkImp P Q, mkImp Q P]

/-- Desugared existential quantifier `∃ b : τ, φ := ¬∀ b : τ, ¬φ` (`main.tex:271`). -/
@[expose]
public def mkExists (τ : MizarType) (φ : Formula) : Formula :=
  mkNeg (.forall_ τ (mkNeg φ))

/-- Check that a formula is not itself a conjunction. -/
@[expose]
public def Formula.isNonConj : Formula → Prop
  | .conj _ => False
  | _ => True

/-- Check that a formula is not itself a negation. -/
@[expose]
public def Formula.isNonNeg : Formula → Prop
  | .neg _ => False
  | _ => True

/-- Inductive predicate asserting Mizar's internal formula invariants (`main.tex:315-316`):
no double negations (`¬¬φ`) and no nested `conj` directly inside `conj`. -/
public inductive IsNormalized : Formula → Prop
  | top : IsNormalized .top
  | neg {φ : Formula} : φ.isNonNeg → IsNormalized φ → IsNormalized (.neg φ)
  | conj {cs : List Formula} :
      (∀ φ ∈ cs, φ.isNonConj) → (∀ φ ∈ cs, IsNormalized φ) → IsNormalized (.conj cs)
  | flexConj {l u : Term} {φ : Formula} : IsNormalized φ → IsNormalized (.flexConj l u φ)
  | forall_ {τ : MizarType} {φ : Formula} : IsNormalized φ → IsNormalized (.forall_ τ φ)
  | pred {k : PredKind} {id : ℕ} {args : List Term} : IsNormalized (.pred k id args)
  | privPred {id : ℕ} {args : List Term} {φ : Formula} :
      IsNormalized φ → IsNormalized (.privPred id args φ)
  | isAttr {t : Term} {χ : Attr} : IsNormalized (.isAttr t χ)
  | qual {t : Term} {τ : MizarType} : IsNormalized (.qual t τ)

/-- Recursively normalize a formula to enforce Mizar's double-negation-free and
flattened-conjunction invariants (`main.tex:315-316`). -/
public def normalize : Formula → Formula
  | .top => .top
  | .neg φ => mkNeg (normalize φ)
  | .conj cs => mkConj (normalizeList cs)
  | .flexConj l u φ => .flexConj l u (normalize φ)
  | .forall_ τ φ => .forall_ τ (normalize φ)
  | .pred k id args => .pred k id args
  | .privPred id args φ => .privPred id args (normalize φ)
  | .isAttr t χ => .isAttr t χ
  | .qual t τ => .qual t τ
where
  /-- Normalize each formula in a list. -/
  normalizeList : List Formula → List Formula
    | [] => []
    | φ :: rest => normalize φ :: normalizeList rest

/-- Equation lemma for `mkNeg` on an already-negated formula. -/
@[simp]
public theorem mkNeg_neg (φ : Formula) : mkNeg (.neg φ) = φ := rfl

/-- Equation lemma for `mkNeg` on a predicate formula. -/
@[simp]
public theorem mkNeg_pred (k : PredKind) (id : ℕ) (args : List Term) :
    mkNeg (.pred k id args) = .neg (.pred k id args) := rfl

/-- Equation lemma for `mkNeg` on a conjunction formula. -/
@[simp]
public theorem mkNeg_conj (cs : List Formula) :
    mkNeg (.conj cs) = .neg (.conj cs) := rfl

/-- Equation lemma for `flattenConjList` on an empty list. -/
@[simp]
public theorem flattenConjList_nil : flattenConjList [] = [] := rfl

/-- Equation lemma for `flattenConjList` on a leading predicate formula. -/
@[simp]
public theorem flattenConjList_cons_pred (k : PredKind) (id : ℕ) (args : List Term)
    (rest : List Formula) :
    flattenConjList (.pred k id args :: rest) = .pred k id args :: flattenConjList rest := rfl

/-- Equation lemma for `flattenConjList` on a leading negated formula. -/
@[simp]
public theorem flattenConjList_cons_neg (φ : Formula) (rest : List Formula) :
    flattenConjList (.neg φ :: rest) = .neg φ :: flattenConjList rest := rfl

/-- Equation lemma for `flattenConjList` on a leading conjunction formula. -/
@[simp]
public theorem flattenConjList_cons_conj (sub rest : List Formula) :
    flattenConjList (.conj sub :: rest) = sub ++ flattenConjList rest := rfl

/-- Equation lemma for `mkConj` on a pair of predicates. -/
public theorem mkConj_pair_pred (k₁ k₂ : PredKind) (id₁ id₂ : ℕ) (args₁ args₂ : List Term) :
    mkConj [.pred k₁ id₁ args₁, .pred k₂ id₂ args₂] =
      .conj [.pred k₁ id₁ args₁, .pred k₂ id₂ args₂] := rfl

/-- Equation lemma for `mkImp` on a predicate implying a negated predicate. -/
public theorem mkImp_pred_neg_pred (k₁ k₂ : PredKind) (id₁ id₂ : ℕ) (args₁ args₂ : List Term) :
    mkImp (.pred k₁ id₁ args₁) (.neg (.pred k₂ id₂ args₂)) =
      .neg (.conj [.pred k₁ id₁ args₁, .pred k₂ id₂ args₂]) := rfl

/-- Applying `mkNeg` twice to a normalized formula returns the original formula
(`main.tex:315`). -/
public theorem mkNeg_involutive {φ : Formula} (h : IsNormalized φ) : mkNeg (mkNeg φ) = φ := by
  cases h with
  | @neg ψ hnn _ =>
    cases ψ with
    | neg _ => exact False.elim hnn
    | top | conj _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _ | isAttr _ _
      | qual _ _ => rfl
  | top | conj _ _ | flexConj _ | forall_ _ | pred | privPred _ | isAttr | qual => rfl

/-- `mkNeg` preserves `IsNormalized`. -/
public theorem isNormalized_mkNeg {φ : Formula} (h : IsNormalized φ) :
    IsNormalized (mkNeg φ) := by
  cases h with
  | neg _ hsub => exact hsub
  | top => exact .neg trivial .top
  | conj hnc hcs => exact .neg trivial (.conj hnc hcs)
  | flexConj hsub => exact .neg trivial (.flexConj hsub)
  | forall_ hsub => exact .neg trivial (.forall_ hsub)
  | pred => exact .neg trivial .pred
  | privPred hsub => exact .neg trivial (.privPred hsub)
  | isAttr => exact .neg trivial .isAttr
  | qual => exact .neg trivial .qual

private theorem isNormalized_flattenConjList {cs : List Formula}
    (h : ∀ φ ∈ cs, IsNormalized φ) :
    (∀ ψ ∈ flattenConjList cs, ψ.isNonConj) ∧
      (∀ ψ ∈ flattenConjList cs, IsNormalized ψ) := by
  induction cs with
  | nil =>
    constructor <;> (intro ψ hψ; simp [flattenConjList] at hψ)
  | cons φ rest ih =>
    have hφ : IsNormalized φ := h φ (List.mem_cons_self ..)
    have hrest : ∀ χ ∈ rest, IsNormalized χ := fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ)
    obtain ⟨ih1, ih2⟩ := ih hrest
    cases φ with
    | conj sub =>
      cases hφ with
      | conj hnc hsub =>
        constructor
        · intro ψ hψ
          simp only [flattenConjList, List.mem_append] at hψ
          rcases hψ with hm | htail
          · exact hnc ψ hm
          · exact ih1 ψ htail
        · intro ψ hψ
          simp only [flattenConjList, List.mem_append] at hψ
          rcases hψ with hm | htail
          · exact hsub ψ hm
          · exact ih2 ψ htail
    | top | neg _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _ | isAttr _ _
      | qual _ _ =>
      constructor
      · intro ψ hψ
        simp only [flattenConjList, List.mem_cons] at hψ
        rcases hψ with rfl | htail
        · trivial
        · exact ih1 ψ htail
      · intro ψ hψ
        simp only [flattenConjList, List.mem_cons] at hψ
        rcases hψ with rfl | htail
        · exact hφ
        · exact ih2 ψ htail

/-- `mkConj` preserves `IsNormalized` when all conjuncts are normalized. -/
public theorem isNormalized_mkConj {cs : List Formula} (h : ∀ φ ∈ cs, IsNormalized φ) :
    IsNormalized (mkConj cs) :=
  let ⟨h1, h2⟩ := isNormalized_flattenConjList h
  .conj h1 h2

/-- Every normalized formula satisfies `IsNormalized` (`main.tex:315-316`). -/
public theorem isNormalized_normalize (φ : Formula) : IsNormalized (normalize φ) := by
  match φ with
  | .top =>
    simp only [normalize]
    exact .top
  | .neg ψ =>
    simp only [normalize]
    exact isNormalized_mkNeg (isNormalized_normalize ψ)
  | .conj cs =>
    simp only [normalize]
    exact isNormalized_mkConj (isNormalized_normalizeList cs)
  | .flexConj _ _ ψ =>
    simp only [normalize]
    exact .flexConj (isNormalized_normalize ψ)
  | .forall_ _ ψ =>
    simp only [normalize]
    exact .forall_ (isNormalized_normalize ψ)
  | .pred _ _ _ =>
    simp only [normalize]
    exact .pred
  | .privPred _ _ ψ =>
    simp only [normalize]
    exact .privPred (isNormalized_normalize ψ)
  | .isAttr _ _ =>
    simp only [normalize]
    exact .isAttr
  | .qual _ _ =>
    simp only [normalize]
    exact .qual
where
  isNormalized_normalizeList : (cs : List Formula) →
      ∀ ψ ∈ normalize.normalizeList cs, IsNormalized ψ
    | [], _, hψ => by simp [normalize.normalizeList] at hψ
    | φ :: rest, ψ, hψ => by
      simp only [normalize.normalizeList, List.mem_cons] at hψ
      rcases hψ with rfl | htail
      · exact isNormalized_normalize φ
      · exact isNormalized_normalizeList rest ψ htail

/-- Under Mizar's negation desugaring, `P ∨ Q` and `¬P → Q` coincide syntactically
(`main.tex:271`). -/
public theorem mkOr_eq_mkImp_mkNeg (P Q : Formula) : mkOr P Q = mkImp (mkNeg P) Q := rfl

/-- Conversely, `P → Q` equals `¬P ∨ Q` syntactically whenever `P` is normalized
(`main.tex:271`). -/
public theorem mkImp_eq_mkOr_mkNeg {P : Formula} (hP : IsNormalized P) (Q : Formula) :
    mkImp P Q = mkOr (mkNeg P) Q := by
  simp only [mkImp, mkOr, mkNeg_involutive hP]

/-! ### De Bruijn levels vs. de Bruijn indices (`main.tex:325`) -/

/-- Convert a de Bruijn level (numbered outside-in, `0` outermost) at binding depth `d`
to the corresponding de Bruijn index (numbered inside-out, `0` innermost) (`main.tex:325`). -/
@[expose]
public def levelToIndex (d : ℕ) (lvl : Fin d) : Fin d :=
  ⟨d - 1 - lvl.val, by omega⟩

/-- The involutive bijection between de Bruijn levels and de Bruijn indices at depth `d`
(`main.tex:325`). -/
@[expose]
public def levelIndexEquiv (d : ℕ) : Fin d ≃ Fin d where
  toFun := levelToIndex d
  invFun := levelToIndex d
  left_inv lvl := by
    ext
    simp only [levelToIndex]
    omega
  right_inv idx := by
    ext
    simp only [levelToIndex]
    omega

/-- Evaluating a de Bruijn level in an outside-in list equals evaluating the corresponding
de Bruijn index in the reversed inside-out stack (`main.tex:325`). -/
public theorem getElem_reverse_levelToIndex {α : Type*} (env : List α) (lvl : Fin env.length) :
    env.reverse[(levelToIndex env.length lvl).val]'(by
      rw [List.length_reverse]
      exact (levelToIndex env.length lvl).isLt) = env[lvl.val]'lvl.isLt := by
  rw [List.getElem_reverse]
  congr 1
  simp only [levelToIndex]
  omega

/-! ### Soft-type Tarskian semantics for Mizar core syntax -/

/-- A Tarskian model of Mizar's core syntax over a carrier universe `U`, interpreting numerals,
arithmetic order (for flex-conjunctions), functors, predicates, attributes, base modes/structures,
and Fraenkel set comprehension (`main.tex:274-334`). -/
public structure CoreModel (U : Type*) where
  /-- Default fallback value for out-of-range lookups. -/
  defaultVal : U
  /-- Embedding of numerals `ℕ` into the universe `U`. -/
  ofNat : ℕ → U
  /-- Order relation `≤` used to interpret flex-conjunction bounds (`main.tex:319`). -/
  leNat : Set (U × U)
  /-- Interpretation of functor symbols `{F, G, K, U}`. -/
  funInterp : FunctorKind → ℕ → List U → U
  /-- Interpretation of predicate symbols `{P, R}`. -/
  predInterp : PredKind → ℕ → Set (List U)
  /-- Interpretation of positive attribute symbols `V(t₁, ..., tₙ)`. -/
  attrInterp : ℕ → List U → Set U
  /-- Interpretation of base modes `T_M` and structure types `T_G`. -/
  baseTypeInterp : BaseTypeKind → ℕ → List U → Set U
  /-- Set-formation operator interpreting Fraenkel terms `{t | bᵢ : τᵢ | φ}` (`main.tex:309`). -/
  fraenkelOp : (U → Prop) → U

/-- Valuation environments for the five Mizar variable namespaces (`main.tex:322-328`).
Bound variables (`b`) are stored outside-in by de Bruijn level. -/
public structure Env (U : Type*) where
  /-- Locus variable valuation (`a`). -/
  locus : ℕ → U
  /-- Bound variable stack stored in de Bruijn level order (`b`, outside-in). -/
  bound : List U
  /-- Local/Skolem constant valuation (`c`). -/
  const : ℕ → U
  /-- Inference constant valuation (`d`). -/
  infConst : ℕ → U
  /-- Equivalence class valuation (`e`). -/
  equivClass : ℕ → U

/-- Append a newly bound variable at the next de Bruijn level (`main.tex:325`). -/
@[expose]
public def Env.pushBound {U : Type*} (ρ : Env U) (x : U) : Env U :=
  { ρ with bound := ρ.bound ++ [x] }

/-- Look up a variable by kind and index in an environment. -/
@[expose]
public def Env.lookup {U : Type*} (M : CoreModel U) (ρ : Env U) : VarKind → ℕ → U
  | .locus, i => ρ.locus i
  | .bound, i => ρ.bound.getD i M.defaultVal
  | .const, i => ρ.const i
  | .infConst, i => ρ.infConst i
  | .equivClass, i => ρ.equivClass i

/-- Looking up a locus variable returns `ρ.locus i`. -/
@[simp]
public theorem Env.lookup_locus {U : Type*} (M : CoreModel U) (ρ : Env U) (i : ℕ) :
    ρ.lookup M .locus i = ρ.locus i := rfl

/-- Looking up a bound variable returns `ρ.bound.getD i M.defaultVal`. -/
@[simp]
public theorem Env.lookup_bound {U : Type*} (M : CoreModel U) (ρ : Env U) (i : ℕ) :
    ρ.lookup M .bound i = ρ.bound.getD i M.defaultVal := rfl

/-- Looking up a local constant returns `ρ.const i`. -/
@[simp]
public theorem Env.lookup_const {U : Type*} (M : CoreModel U) (ρ : Env U) (i : ℕ) :
    ρ.lookup M .const i = ρ.const i := rfl

/-- Looking up an inference constant returns `ρ.infConst i`. -/
@[simp]
public theorem Env.lookup_infConst {U : Type*} (M : CoreModel U) (ρ : Env U) (i : ℕ) :
    ρ.lookup M .infConst i = ρ.infConst i := rfl

/-- Looking up an equivalence class returns `ρ.equivClass i`. -/
@[simp]
public theorem Env.lookup_equivClass {U : Type*} (M : CoreModel U) (ρ : Env U) (i : ℕ) :
    ρ.lookup M .equivClass i = ρ.equivClass i := rfl

/-- Pushing a bound variable onto an environment with empty bound stack yields a singleton stack. -/
public theorem Env.pushBound_nil {U : Type*} (l c ic ec : ℕ → U) (x : U) :
    ({ locus := l, bound := [], const := c, infConst := ic, equivClass := ec } :
      Env U).pushBound x =
      { locus := l, bound := [x], const := c, infConst := ic, equivClass := ec } := rfl

/-- Looking up the newly pushed de Bruijn level returns the pushed value. -/
public theorem Env.lookup_pushBound_length {U : Type*} (M : CoreModel U) (ρ : Env U) (x : U) :
    (ρ.pushBound x).lookup M .bound ρ.bound.length = x :=
  show (ρ.pushBound x).lookup M .bound ρ.bound.length = x from by
    simp [Env.pushBound, Env.lookup, List.getD_eq_getElem?_getD]

/-- Looking up an older de Bruijn level `i < ρ.bound.length` is unchanged by `pushBound`. -/
public theorem Env.lookup_pushBound_lt {U : Type*} (M : CoreModel U) (ρ : Env U) (x : U)
    {i : ℕ} (hi : i < ρ.bound.length) :
    (ρ.pushBound x).lookup M .bound i = ρ.lookup M .bound i :=
  show (ρ.pushBound x).lookup M .bound i = ρ.lookup M .bound i from by
    simp [Env.pushBound, Env.lookup, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Indefinite description choice operator (`the τ`, `main.tex:311`): selects a witness satisfying
`P` whenever `P` is nonempty, and falls back to `M.defaultVal` otherwise. -/
public noncomputable def chooseOfType {U : Type*} (M : CoreModel U) (P : U → Prop) : U := by
  classical
  exact if h : ∃ x, P x then Classical.choose h else M.defaultVal

/-- Whenever a type predicate `P` is nonempty, `chooseOfType M P` satisfies `P` (`main.tex:311`). -/
public theorem chooseOfType_spec {U : Type*} (M : CoreModel U) {P : U → Prop}
    (hne : ∃ x, P x) : P (chooseOfType M P) :=
  show P (chooseOfType M P) from by
    classical
    simp only [chooseOfType, hne, ↓reduceDIte]
    exact Classical.choose_spec hne

mutual
  private noncomputable def evalTermAux {U : Type u} (M : CoreModel U) (ρ : Env U) : Term → U
    | .var k i => ρ.lookup M k i
    | .numeral n => M.ofNat n
    | .functor k id args => M.funInterp k id (evalTermsAux M ρ args)
    | .privFunctor _ _ body => evalTermAux M ρ body
    | .choice τ => chooseOfType M (fun x ↦ (evalTypeAux M ρ τ x).down)
    | .fraenkel body binders guard =>
      M.fraenkelOp (fun y ↦ (evalFraenkelMemAux M ρ body binders guard y).down)
  termination_by t => sizeOf t

  private noncomputable def evalTermsAux {U : Type u} (M : CoreModel U) (ρ : Env U) :
      List Term → List U
    | [] => []
    | t :: ts => evalTermAux M ρ t :: evalTermsAux M ρ ts
  termination_by ts => sizeOf ts

  private noncomputable def evalFraenkelMemAux {U : Type u} (M : CoreModel U) (ρ : Env U)
      (body : Term) : List MizarType → Formula → U → ULift.{u} Prop
    | [], guard, y => ULift.up ((evalFormulaAux M ρ guard).down ∧ evalTermAux M ρ body = y)
    | τ :: rest, guard, y =>
      ULift.up (∃ x : U, (evalTypeAux M ρ τ x).down ∧
        (evalFraenkelMemAux M (ρ.pushBound x) body rest guard y).down)
  termination_by binders guard _ => sizeOf body + sizeOf binders + sizeOf guard

  private noncomputable def evalAttrAux {U : Type u} (M : CoreModel U) (ρ : Env U) :
      Attr → U → ULift.{u} Prop
    | .mk true id args, x => ULift.up (x ∈ M.attrInterp id (evalTermsAux M ρ args))
    | .mk false id args, x => ULift.up (x ∉ M.attrInterp id (evalTermsAux M ρ args))
  termination_by χ _ => sizeOf χ

  private noncomputable def evalAttrsAux {U : Type u} (M : CoreModel U) (ρ : Env U) :
      List Attr → U → ULift.{u} Prop
    | [], _ => ULift.up True
    | χ :: χs, x => ULift.up ((evalAttrAux M ρ χ x).down ∧ (evalAttrsAux M ρ χs x).down)
  termination_by χs _ => sizeOf χs

  private noncomputable def evalTypeAux {U : Type u} (M : CoreModel U) (ρ : Env U) :
      MizarType → U → ULift.{u} Prop
    | .mk attrs kind id args, x =>
      ULift.up ((evalAttrsAux M ρ attrs x).down ∧
        x ∈ M.baseTypeInterp kind id (evalTermsAux M ρ args))
  termination_by τ _ => sizeOf τ

  private noncomputable def evalFormulaAux {U : Type u} (M : CoreModel U) (ρ : Env U) :
      Formula → ULift.{u} Prop
    | .top => ULift.up True
    | .neg φ => ULift.up (¬ (evalFormulaAux M ρ φ).down)
    | .conj cs => evalFormulasAux M ρ cs
    | .flexConj l u φ =>
      ULift.up (∀ n : ℕ, (evalTermAux M ρ l, M.ofNat n) ∈ M.leNat ∧
        (M.ofNat n, evalTermAux M ρ u) ∈ M.leNat →
        (evalFormulaAux M (ρ.pushBound (M.ofNat n)) φ).down)
    | .forall_ τ φ =>
      ULift.up (∀ x : U, (evalTypeAux M ρ τ x).down → (evalFormulaAux M (ρ.pushBound x) φ).down)
    | .pred k id args => ULift.up (evalTermsAux M ρ args ∈ M.predInterp k id)
    | .privPred _ _ body => evalFormulaAux M ρ body
    | .isAttr t χ => evalAttrAux M ρ χ (evalTermAux M ρ t)
    | .qual t τ => evalTypeAux M ρ τ (evalTermAux M ρ t)
  termination_by φ => sizeOf φ

  private noncomputable def evalFormulasAux {U : Type u} (M : CoreModel U) (ρ : Env U) :
      List Formula → ULift.{u} Prop
    | [] => ULift.up True
    | φ :: rest => ULift.up ((evalFormulaAux M ρ φ).down ∧ (evalFormulasAux M ρ rest).down)
  termination_by cs => sizeOf cs
end

/-- Evaluate a core Mizar term in model `M` under environment `ρ`. -/
public noncomputable def evalTerm {U : Type u} (M : CoreModel U) (ρ : Env U) (t : Term) : U :=
  evalTermAux M ρ t

/-- Evaluate a list of core Mizar terms. -/
public noncomputable def evalTerms {U : Type u} (M : CoreModel U) (ρ : Env U)
    (ts : List Term) : List U :=
  evalTermsAux M ρ ts

/-- Evaluate the membership predicate for a Fraenkel comprehension `{t | bᵢ : τᵢ | φ}`. -/
public noncomputable def evalFraenkelMem {U : Type u} (M : CoreModel U) (ρ : Env U)
    (body : Term) (binders : List MizarType) (guard : Formula) (y : U) : Prop :=
  (evalFraenkelMemAux M ρ body binders guard y).down

/-- Evaluate a signed attribute `±V(t₁, ..., tₙ)` as a predicate on `U`. -/
public noncomputable def evalAttr {U : Type u} (M : CoreModel U) (ρ : Env U)
    (χ : Attr) (x : U) : Prop :=
  (evalAttrAux M ρ χ x).down

/-- Evaluate a list of attributes as their conjunction on `x`. -/
public noncomputable def evalAttrs {U : Type u} (M : CoreModel U) (ρ : Env U)
    (χs : List Attr) (x : U) : Prop :=
  (evalAttrsAux M ρ χs x).down

/-- Evaluate a Mizar type `χ⃗ T(t⃗)` as a predicate on `U` (`main.tex:288-289`, `main.tex:318`). -/
public noncomputable def evalType {U : Type u} (M : CoreModel U) (ρ : Env U)
    (τ : MizarType) (x : U) : Prop :=
  (evalTypeAux M ρ τ x).down

/-- Evaluate a core Mizar formula in model `M` under environment `ρ`. -/
public noncomputable def evalFormula {U : Type u} (M : CoreModel U) (ρ : Env U)
    (φ : Formula) : Prop :=
  (evalFormulaAux M ρ φ).down

/-- Evaluate a conjunction list of formulas. -/
public noncomputable def evalFormulas {U : Type u} (M : CoreModel U) (ρ : Env U)
    (cs : List Formula) : Prop :=
  (evalFormulasAux M ρ cs).down

/-! ### Constructor equation lemmas for the semantic evaluators -/

/-- Evaluation of a variable term. -/
@[simp]
public theorem evalTerm_var {U : Type u} (M : CoreModel U) (ρ : Env U) (k : VarKind) (i : ℕ) :
    evalTerm M ρ (.var k i) = ρ.lookup M k i :=
  show evalTerm M ρ (.var k i) = ρ.lookup M k i from by simp [evalTerm, evalTermAux]

/-- Evaluation of a numeral term. -/
@[simp]
public theorem evalTerm_numeral {U : Type u} (M : CoreModel U) (ρ : Env U) (n : ℕ) :
    evalTerm M ρ (.numeral n) = M.ofNat n :=
  show evalTerm M ρ (.numeral n) = M.ofNat n from by simp [evalTerm, evalTermAux]

/-- Evaluation of a functor application term. -/
@[simp]
public theorem evalTerm_functor {U : Type u} (M : CoreModel U) (ρ : Env U)
    (k : FunctorKind) (id : ℕ) (args : List Term) :
    evalTerm M ρ (.functor k id args) = M.funInterp k id (evalTerms M ρ args) :=
  show evalTerm M ρ (.functor k id args) = M.funInterp k id (evalTerms M ρ args) from by
    simp [evalTerm, evalTerms, evalTermAux]

/-- Evaluation of a private functor term. -/
@[simp]
public theorem evalTerm_privFunctor {U : Type u} (M : CoreModel U) (ρ : Env U)
    (id : ℕ) (args : List Term) (body : Term) :
    evalTerm M ρ (.privFunctor id args body) = evalTerm M ρ body :=
  show evalTerm M ρ (.privFunctor id args body) = evalTerm M ρ body from by
    simp [evalTerm, evalTermAux]

/-- Evaluation of an indefinite description `the τ`. -/
@[simp]
public theorem evalTerm_choice {U : Type u} (M : CoreModel U) (ρ : Env U) (τ : MizarType) :
    evalTerm M ρ (.choice τ) = chooseOfType M (evalType M ρ τ) :=
  show evalTerm M ρ (.choice τ) = chooseOfType M (evalType M ρ τ) from by
    simp only [evalTerm, evalTermAux]; rfl

/-- Evaluation of a Fraenkel comprehension `{t | bᵢ : τᵢ | φ}`. -/
@[simp]
public theorem evalTerm_fraenkel {U : Type u} (M : CoreModel U) (ρ : Env U)
    (body : Term) (binders : List MizarType) (guard : Formula) :
    evalTerm M ρ (.fraenkel body binders guard) =
      M.fraenkelOp (fun y ↦ evalFraenkelMem M ρ body binders guard y) :=
  show evalTerm M ρ (.fraenkel body binders guard) =
      M.fraenkelOp (fun y ↦ evalFraenkelMem M ρ body binders guard y) from by
    simp only [evalTerm, evalTermAux]; rfl

/-- Base case of `evalFraenkelMem` with empty binder list. -/
@[simp]
public theorem evalFraenkelMem_nil {U : Type u} (M : CoreModel U) (ρ : Env U)
    (body : Term) (guard : Formula) (y : U) :
    evalFraenkelMem M ρ body [] guard y ↔ evalFormula M ρ guard ∧ evalTerm M ρ body = y :=
  show evalFraenkelMem M ρ body [] guard y ↔
      evalFormula M ρ guard ∧ evalTerm M ρ body = y from by
    simp only [evalFraenkelMem, evalFraenkelMemAux]; rfl

/-- Cons case of `evalFraenkelMem` peeling one binder `b : τ`. -/
@[simp]
public theorem evalFraenkelMem_cons {U : Type u} (M : CoreModel U) (ρ : Env U)
    (body : Term) (τ : MizarType) (rest : List MizarType) (guard : Formula) (y : U) :
    evalFraenkelMem M ρ body (τ :: rest) guard y ↔
      ∃ x : U, evalType M ρ τ x ∧ evalFraenkelMem M (ρ.pushBound x) body rest guard y :=
  show evalFraenkelMem M ρ body (τ :: rest) guard y ↔
      ∃ x : U, evalType M ρ τ x ∧ evalFraenkelMem M (ρ.pushBound x) body rest guard y from by
    simp only [evalFraenkelMem, evalFraenkelMemAux]; rfl

/-- Evaluation of an empty term list. -/
@[simp]
public theorem evalTerms_nil {U : Type u} (M : CoreModel U) (ρ : Env U) :
    evalTerms M ρ [] = [] :=
  show evalTerms M ρ [] = [] from by simp [evalTerms, evalTermsAux]

/-- Evaluation of a cons term list. -/
@[simp]
public theorem evalTerms_cons {U : Type u} (M : CoreModel U) (ρ : Env U)
    (t : Term) (ts : List Term) :
    evalTerms M ρ (t :: ts) = evalTerm M ρ t :: evalTerms M ρ ts :=
  show evalTerms M ρ (t :: ts) = evalTerm M ρ t :: evalTerms M ρ ts from by
    simp [evalTerms, evalTerm, evalTermsAux]

/-- Evaluation of a positive attribute. -/
@[simp]
public theorem evalAttr_pos {U : Type u} (M : CoreModel U) (ρ : Env U)
    (id : ℕ) (args : List Term) (x : U) :
    evalAttr M ρ (.mk true id args) x ↔ x ∈ M.attrInterp id (evalTerms M ρ args) :=
  show evalAttr M ρ (.mk true id args) x ↔ x ∈ M.attrInterp id (evalTerms M ρ args) from by
    simp [evalAttr, evalTerms, evalAttrAux]

/-- Evaluation of a negative attribute. -/
@[simp]
public theorem evalAttr_neg {U : Type u} (M : CoreModel U) (ρ : Env U)
    (id : ℕ) (args : List Term) (x : U) :
    evalAttr M ρ (.mk false id args) x ↔ x ∉ M.attrInterp id (evalTerms M ρ args) :=
  show evalAttr M ρ (.mk false id args) x ↔ x ∉ M.attrInterp id (evalTerms M ρ args) from by
    simp [evalAttr, evalTerms, evalAttrAux]

/-- Evaluation of an empty attribute cluster. -/
@[simp]
public theorem evalAttrs_nil {U : Type u} (M : CoreModel U) (ρ : Env U) (x : U) :
    evalAttrs M ρ [] x ↔ True :=
  show evalAttrs M ρ [] x ↔ True from by simp [evalAttrs, evalAttrsAux]

/-- Evaluation of a cons attribute cluster. -/
@[simp]
public theorem evalAttrs_cons {U : Type u} (M : CoreModel U) (ρ : Env U)
    (χ : Attr) (χs : List Attr) (x : U) :
    evalAttrs M ρ (χ :: χs) x ↔ evalAttr M ρ χ x ∧ evalAttrs M ρ χs x :=
  show evalAttrs M ρ (χ :: χs) x ↔ evalAttr M ρ χ x ∧ evalAttrs M ρ χs x from by
    simp [evalAttrs, evalAttr, evalAttrsAux]

/-- Evaluation of a Mizar type `χ⃗ T(t⃗)`. -/
@[simp]
public theorem evalType_mk {U : Type u} (M : CoreModel U) (ρ : Env U)
    (attrs : List Attr) (kind : BaseTypeKind) (id : ℕ) (args : List Term) (x : U) :
    evalType M ρ (.mk attrs kind id args) x ↔
      evalAttrs M ρ attrs x ∧ x ∈ M.baseTypeInterp kind id (evalTerms M ρ args) :=
  show evalType M ρ (.mk attrs kind id args) x ↔
      evalAttrs M ρ attrs x ∧ x ∈ M.baseTypeInterp kind id (evalTerms M ρ args) from by
    simp [evalType, evalAttrs, evalTerms, evalTypeAux]

/-- Evaluation of `⊤`. -/
@[simp]
public theorem evalFormula_top {U : Type u} (M : CoreModel U) (ρ : Env U) :
    evalFormula M ρ .top ↔ True :=
  show evalFormula M ρ .top ↔ True from by simp [evalFormula, evalFormulaAux]

/-- Evaluation of negation `¬φ`. -/
@[simp]
public theorem evalFormula_neg {U : Type u} (M : CoreModel U) (ρ : Env U) (φ : Formula) :
    evalFormula M ρ (.neg φ) ↔ ¬ evalFormula M ρ φ :=
  show evalFormula M ρ (.neg φ) ↔ ¬ evalFormula M ρ φ from by simp [evalFormula, evalFormulaAux]

/-- Evaluation of `n`-ary conjunction `⋀ cs`. -/
@[simp]
public theorem evalFormula_conj {U : Type u} (M : CoreModel U) (ρ : Env U) (cs : List Formula) :
    evalFormula M ρ (.conj cs) ↔ evalFormulas M ρ cs :=
  show evalFormula M ρ (.conj cs) ↔ evalFormulas M ρ cs from by
    simp [evalFormula, evalFormulas, evalFormulaAux]

/-- Evaluation of flex-conjunction `⋀_{i=l}^u φ`. -/
@[simp]
public theorem evalFormula_flexConj {U : Type u} (M : CoreModel U) (ρ : Env U)
    (l u : Term) (φ : Formula) :
    evalFormula M ρ (.flexConj l u φ) ↔
      ∀ n : ℕ, (evalTerm M ρ l, M.ofNat n) ∈ M.leNat ∧
        (M.ofNat n, evalTerm M ρ u) ∈ M.leNat →
        evalFormula M (ρ.pushBound (M.ofNat n)) φ :=
  show evalFormula M ρ (.flexConj l u φ) ↔
      ∀ n : ℕ, (evalTerm M ρ l, M.ofNat n) ∈ M.leNat ∧
        (M.ofNat n, evalTerm M ρ u) ∈ M.leNat →
        evalFormula M (ρ.pushBound (M.ofNat n)) φ from by
    simp [evalFormula, evalTerm, evalFormulaAux]

/-- Evaluation of universal quantification `∀ b : τ, φ`. -/
@[simp]
public theorem evalFormula_forall {U : Type u} (M : CoreModel U) (ρ : Env U)
    (τ : MizarType) (φ : Formula) :
    evalFormula M ρ (.forall_ τ φ) ↔
      ∀ x : U, evalType M ρ τ x → evalFormula M (ρ.pushBound x) φ :=
  show evalFormula M ρ (.forall_ τ φ) ↔
      ∀ x : U, evalType M ρ τ x → evalFormula M (ρ.pushBound x) φ from by
    simp [evalFormula, evalType, evalFormulaAux]

/-- Evaluation of a predicate application. -/
@[simp]
public theorem evalFormula_pred {U : Type u} (M : CoreModel U) (ρ : Env U)
    (k : PredKind) (id : ℕ) (args : List Term) :
    evalFormula M ρ (.pred k id args) ↔ evalTerms M ρ args ∈ M.predInterp k id :=
  show evalFormula M ρ (.pred k id args) ↔ evalTerms M ρ args ∈ M.predInterp k id from by
    simp [evalFormula, evalTerms, evalFormulaAux]

/-- Evaluation of a private predicate application. -/
@[simp]
public theorem evalFormula_privPred {U : Type u} (M : CoreModel U) (ρ : Env U)
    (id : ℕ) (args : List Term) (body : Formula) :
    evalFormula M ρ (.privPred id args body) ↔ evalFormula M ρ body :=
  show evalFormula M ρ (.privPred id args body) ↔ evalFormula M ρ body from by
    simp [evalFormula, evalFormulaAux]

/-- Evaluation of an attribute assertion `t is χ`. -/
@[simp]
public theorem evalFormula_isAttr {U : Type u} (M : CoreModel U) (ρ : Env U)
    (t : Term) (χ : Attr) :
    evalFormula M ρ (.isAttr t χ) ↔ evalAttr M ρ χ (evalTerm M ρ t) :=
  show evalFormula M ρ (.isAttr t χ) ↔ evalAttr M ρ χ (evalTerm M ρ t) from by
    simp [evalFormula, evalAttr, evalTerm, evalFormulaAux]

/-- Evaluation of a typing assertion `t : τ`. -/
@[simp]
public theorem evalFormula_qual {U : Type u} (M : CoreModel U) (ρ : Env U)
    (t : Term) (τ : MizarType) :
    evalFormula M ρ (.qual t τ) ↔ evalType M ρ τ (evalTerm M ρ t) :=
  show evalFormula M ρ (.qual t τ) ↔ evalType M ρ τ (evalTerm M ρ t) from by
    simp [evalFormula, evalType, evalTerm, evalFormulaAux]

/-- Evaluation of an empty formula list. -/
@[simp]
public theorem evalFormulas_nil {U : Type u} (M : CoreModel U) (ρ : Env U) :
    evalFormulas M ρ [] ↔ True :=
  show evalFormulas M ρ [] ↔ True from by simp [evalFormulas, evalFormulasAux]

/-- Evaluation of a cons formula list. -/
@[simp]
public theorem evalFormulas_cons {U : Type u} (M : CoreModel U) (ρ : Env U)
    (φ : Formula) (rest : List Formula) :
    evalFormulas M ρ (φ :: rest) ↔ evalFormula M ρ φ ∧ evalFormulas M ρ rest :=
  show evalFormulas M ρ (φ :: rest) ↔ evalFormula M ρ φ ∧ evalFormulas M ρ rest from by
    simp [evalFormulas, evalFormula, evalFormulasAux]

/-! ### Semantic soundness of normalization, desugaring, typing, and choice -/

/-- `evalFormulas` holds iff every formula in the list holds. -/
public theorem evalFormulas_iff_forall {U : Type u} (M : CoreModel U) (ρ : Env U)
    (cs : List Formula) :
    evalFormulas M ρ cs ↔ ∀ φ ∈ cs, evalFormula M ρ φ := by
  induction cs with
  | nil => simp [evalFormulas_nil M]
  | cons φ rest ih => simp [evalFormulas_cons M, ih]

/-- `evalFormulas` distributes over list append. -/
public theorem evalFormulas_append {U : Type u} (M : CoreModel U) (ρ : Env U)
    (cs₁ cs₂ : List Formula) :
    evalFormulas M ρ (cs₁ ++ cs₂) ↔ evalFormulas M ρ cs₁ ∧ evalFormulas M ρ cs₂ := by
  induction cs₁ with
  | nil => simp [evalFormulas_nil M]
  | cons φ rest ih => simp [evalFormulas_cons M, ih, and_assoc]

/-- `evalAttrs` holds iff every attribute in the cluster holds. -/
public theorem evalAttrs_iff_forall {U : Type u} (M : CoreModel U) (ρ : Env U)
    (χs : List Attr) (x : U) :
    evalAttrs M ρ χs x ↔ ∀ χ ∈ χs, evalAttr M ρ χ x := by
  induction χs with
  | nil => simp [evalAttrs_nil M]
  | cons χ rest ih => simp [evalAttrs_cons M, ih]

/-- `mkNeg` semantically negates any formula (`main.tex:315`). -/
public theorem evalFormula_mkNeg {U : Type u} (M : CoreModel U) (ρ : Env U) (φ : Formula) :
    evalFormula M ρ (mkNeg φ) ↔ ¬ evalFormula M ρ φ := by
  cases φ with
  | neg ψ => simp [mkNeg, evalFormula_neg M]
  | top | conj _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _ | isAttr _ _
    | qual _ _ => simp [mkNeg, evalFormula_neg M]

/-- Flattening nested conjunctions preserves semantics (`main.tex:316`). -/
public theorem evalFormulas_flattenConjList {U : Type u} (M : CoreModel U) (ρ : Env U)
    (cs : List Formula) :
    evalFormulas M ρ (flattenConjList cs) ↔ evalFormulas M ρ cs := by
  induction cs with
  | nil => simp [flattenConjList, evalFormulas_nil M]
  | cons φ rest ih =>
    cases φ with
    | conj sub =>
      simp [flattenConjList, evalFormulas_append M, evalFormulas_cons M, evalFormula_conj M, ih]
    | top | neg _ | flexConj _ _ _ | forall_ _ _ | pred _ _ _ | privPred _ _ _ | isAttr _ _
      | qual _ _ => simp [flattenConjList, evalFormulas_cons M, ih]

/-- `mkConj` evaluates to the conjunction of its conjuncts (`main.tex:316`). -/
public theorem evalFormula_mkConj {U : Type u} (M : CoreModel U) (ρ : Env U) (cs : List Formula) :
    evalFormula M ρ (mkConj cs) ↔ ∀ φ ∈ cs, evalFormula M ρ φ := by
  rw [mkConj, evalFormula_conj M, evalFormulas_flattenConjList M, evalFormulas_iff_forall M]

/-- Full normalization preserves truth in every model (`main.tex:271`, `main.tex:315-316`). -/
public theorem evalFormula_normalize {U : Type u} (M : CoreModel U) (ρ : Env U) (φ : Formula) :
    evalFormula M ρ (normalize φ) ↔ evalFormula M ρ φ := by
  match φ with
  | .top => simp [normalize]
  | .neg ψ =>
    simp only [normalize, evalFormula_mkNeg, evalFormula_neg]
    exact not_congr (evalFormula_normalize M ρ ψ)
  | .conj cs =>
    simp only [normalize, evalFormula_mkConj, evalFormula_conj, evalFormulas_iff_forall]
    exact evalFormula_normalizeList M ρ cs
  | .flexConj l u ψ =>
    simp only [normalize, evalFormula_flexConj]
    constructor <;> intro h n hn
    · exact (evalFormula_normalize M (ρ.pushBound (M.ofNat n)) ψ).mp (h n hn)
    · exact (evalFormula_normalize M (ρ.pushBound (M.ofNat n)) ψ).mpr (h n hn)
  | .forall_ τ ψ =>
    simp only [normalize, evalFormula_forall]
    constructor <;> intro h x hx
    · exact (evalFormula_normalize M (ρ.pushBound x) ψ).mp (h x hx)
    · exact (evalFormula_normalize M (ρ.pushBound x) ψ).mpr (h x hx)
  | .pred _ _ _ => simp [normalize]
  | .privPred _ _ ψ =>
    simp only [normalize, evalFormula_privPred]
    exact evalFormula_normalize M ρ ψ
  | .isAttr _ _ => simp [normalize]
  | .qual _ _ => simp [normalize]
where
  evalFormula_normalizeList {U : Type u} (M : CoreModel U) (ρ : Env U) :
      (cs : List Formula) →
        ((∀ ψ ∈ normalize.normalizeList cs, evalFormula M ρ ψ) ↔
          (∀ ψ ∈ cs, evalFormula M ρ ψ))
    | [] => by simp [normalize.normalizeList]
    | φ :: rest => by
      simp only [normalize.normalizeList, List.mem_cons, forall_eq_or_imp]
      exact and_congr (evalFormula_normalize M ρ φ) (evalFormula_normalizeList M ρ rest)

/-- Implication desugaring `P → Q := ¬(P ∧ ¬Q)` is semantically exact (`main.tex:271`). -/
public theorem evalFormula_mkImp {U : Type u} (M : CoreModel U) (ρ : Env U) (P Q : Formula) :
    evalFormula M ρ (mkImp P Q) ↔ (evalFormula M ρ P → evalFormula M ρ Q) := by
  rw [mkImp, evalFormula_mkNeg M, evalFormula_mkConj M]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    evalFormula_mkNeg]
  tauto

/-- Disjunction desugaring `P ∨ Q := ¬(¬P ∧ ¬Q)` is semantically exact (`main.tex:271`). -/
public theorem evalFormula_mkOr {U : Type u} (M : CoreModel U) (ρ : Env U) (P Q : Formula) :
    evalFormula M ρ (mkOr P Q) ↔ (evalFormula M ρ P ∨ evalFormula M ρ Q) := by
  rw [mkOr, evalFormula_mkNeg M, evalFormula_mkConj M]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    evalFormula_mkNeg]
  tauto

/-- Biconditional desugaring `P ↔ Q := (P → Q) ∧ (Q → P)` is semantically exact
(`main.tex:271`). -/
public theorem evalFormula_mkIff {U : Type u} (M : CoreModel U) (ρ : Env U) (P Q : Formula) :
    evalFormula M ρ (mkIff P Q) ↔ (evalFormula M ρ P ↔ evalFormula M ρ Q) := by
  rw [mkIff, evalFormula_mkConj M]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    evalFormula_mkImp]
  tauto

/-- Existential desugaring `∃ b : τ, φ := ¬∀ b : τ, ¬φ` is semantically exact (`main.tex:271`). -/
public theorem evalFormula_mkExists {U : Type u} (M : CoreModel U) (ρ : Env U)
    (τ : MizarType) (φ : Formula) :
    evalFormula M ρ (mkExists τ φ) ↔
      ∃ x : U, evalType M ρ τ x ∧ evalFormula M (ρ.pushBound x) φ := by
  rw [mkExists, evalFormula_mkNeg M, evalFormula_forall M]
  simp only [evalFormula_mkNeg, not_forall, not_not, exists_prop]

/-- Typing-attribute decomposition `(t : χ τ) ↔ (t is χ) ∧ (t : τ)` (`main.tex:318`). -/
public theorem evalFormula_qual_cons_attr {U : Type u} (M : CoreModel U) (ρ : Env U)
    (t : Term) (χ : Attr) (τ : MizarType) :
    evalFormula M ρ (.qual t (τ.consAttr χ)) ↔
      evalFormula M ρ (.isAttr t χ) ∧ evalFormula M ρ (.qual t τ) := by
  cases τ with
  | mk attrs kind id args =>
    simp only [MizarType.consAttr, evalFormula_qual M, evalFormula_isAttr M, evalType_mk M,
      evalAttrs_cons]
    tauto

/-- Indefinite description soundness (`main.tex:311`): whenever `τ` has a nonempty denotation,
`the τ` has type `τ`. -/
public theorem evalTerm_choice_spec {U : Type u} (M : CoreModel U) (ρ : Env U)
    (τ : MizarType) (hne : ∃ x : U, evalType M ρ τ x) :
    evalType M ρ τ (evalTerm M ρ (.choice τ)) := by
  rw [evalTerm_choice]
  exact chooseOfType_spec M hne

/-! ### Concrete non-degenerate `ZFSet` model witness -/

/-- Von Neumann embedding of natural numbers into `ZFSet`, sending `n` to `{0, ..., n - 1}`. -/
public def natToZFSet : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natToZFSet n) (natToZFSet n)

/-- Every von Neumann natural is strictly contained in its successor. -/
public theorem natToZFSet_mem_succ (n : ℕ) : natToZFSet n ∈ natToZFSet (n + 1) := by
  simp [natToZFSet]

/-- Von Neumann naturals are transitive: `m < n` implies `natToZFSet m ∈ natToZFSet n`. -/
public theorem natToZFSet_mem_of_lt {m n : ℕ} (h : m < n) :
    natToZFSet m ∈ natToZFSet n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [natToZFSet, ZFSet.mem_insert_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

/-- The von Neumann embedding `natToZFSet` is injective. -/
public theorem natToZFSet_injective : Function.Injective natToZFSet := by
  intro m n h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : natToZFSet m ∈ natToZFSet n := natToZFSet_mem_of_lt hlt
    rw [h] at hmem
    exact ZFSet.mem_irrefl _ hmem
  · have hmem : natToZFSet n ∈ natToZFSet m := natToZFSet_mem_of_lt hgt
    rw [← h] at hmem
    exact ZFSet.mem_irrefl _ hmem

/-- Replace scheme functor and predicate interpretations in a `CoreModel` (`main.tex:330`). -/
public def CoreModel.withScheme {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) : CoreModel U where
  defaultVal := M.defaultVal
  ofNat := M.ofNat
  leNat := M.leNat
  funInterp := fun k id args ↦ match k with | .scheme => σF id args | _ => M.funInterp k id args
  predInterp := fun k id ↦ match k with | .scheme => σP id | _ => M.predInterp k id
  attrInterp := M.attrInterp
  baseTypeInterp := M.baseTypeInterp
  fraenkelOp := M.fraenkelOp

/-- `withScheme` preserves `defaultVal`. -/
@[simp]
public theorem CoreModel.withScheme_defaultVal {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    (M.withScheme σF σP).defaultVal = M.defaultVal := by rfl

/-- `withScheme` preserves `ofNat`. -/
@[simp]
public theorem CoreModel.withScheme_ofNat {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    (M.withScheme σF σP).ofNat = M.ofNat := by rfl

/-- `withScheme` preserves `leNat`. -/
@[simp]
public theorem CoreModel.withScheme_leNat {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    (M.withScheme σF σP).leNat = M.leNat := by rfl

/-- `withScheme` updates scheme functor interpretations. -/
@[simp]
public theorem CoreModel.withScheme_funInterp_scheme {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) (id : ℕ) (args : List U) :
    (M.withScheme σF σP).funInterp .scheme id args = σF id args := by rfl

/-- `withScheme` preserves regular functor interpretations. -/
@[simp]
public theorem CoreModel.withScheme_funInterp_regular {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) (id : ℕ) (args : List U) :
    (M.withScheme σF σP).funInterp .regular id args = M.funInterp .regular id args := by rfl

/-- `withScheme` preserves aggregate functor interpretations. -/
@[simp]
public theorem CoreModel.withScheme_funInterp_aggregate {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) (id : ℕ) (args : List U) :
    (M.withScheme σF σP).funInterp .aggregate id args = M.funInterp .aggregate id args := by rfl

/-- `withScheme` preserves selector functor interpretations. -/
@[simp]
public theorem CoreModel.withScheme_funInterp_selector {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) (id : ℕ) (args : List U) :
    (M.withScheme σF σP).funInterp .selector id args = M.funInterp .selector id args := by rfl

/-- `withScheme` updates scheme predicate interpretations. -/
@[simp]
public theorem CoreModel.withScheme_predInterp_scheme {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) (id : ℕ) :
    (M.withScheme σF σP).predInterp .scheme id = σP id := by rfl

/-- `withScheme` preserves regular predicate interpretations. -/
@[simp]
public theorem CoreModel.withScheme_predInterp_regular {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) (id : ℕ) :
    (M.withScheme σF σP).predInterp .regular id = M.predInterp .regular id := by rfl

/-- `withScheme` preserves `attrInterp`. -/
@[simp]
public theorem CoreModel.withScheme_attrInterp {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    (M.withScheme σF σP).attrInterp = M.attrInterp := by rfl

/-- `withScheme` preserves `baseTypeInterp`. -/
@[simp]
public theorem CoreModel.withScheme_baseTypeInterp {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    (M.withScheme σF σP).baseTypeInterp = M.baseTypeInterp := by rfl

/-- `withScheme` preserves `fraenkelOp`. -/
@[simp]
public theorem CoreModel.withScheme_fraenkelOp {U : Type u} (M : CoreModel U)
    (σF : ℕ → List U → U) (σP : ℕ → Set (List U)) :
    (M.withScheme σF σP).fraenkelOp = M.fraenkelOp := by rfl

/-- Replacing scheme interpretations with `M`'s own returns `M`. -/
@[simp]
public theorem CoreModel.withScheme_self {U : Type u} (M : CoreModel U) :
    M.withScheme (M.funInterp .scheme) (M.predInterp .scheme) = M := by
  cases M
  simp only [CoreModel.withScheme, CoreModel.mk.injEq, true_and, and_true]
  constructor <;> (funext k; cases k <;> rfl)

/-- A concrete non-degenerate `CoreModel ZFSet.{0}` interpreting:
- numerals via von Neumann naturals `natToZFSet`,
- `leNat` via subset inclusion (`⊆`),
- predicate `0` as equality (`=`), predicate `1` as membership (`∈`), predicate `2` as `⊆`,
- attribute `0` as `empty` (`x = ∅`), attribute `1` as `natural` (`∃ n, x = natToZFSet n`),
- mode `0` as `object`/`set` (`True`), mode `1` as `Nat` (`∃ n, x = natToZFSet n`). -/
public noncomputable def zfCoreModel : CoreModel ZFSet.{0} where
  defaultVal := ∅
  ofNat := natToZFSet
  leNat := { p | p.1 ⊆ p.2 }
  funInterp := fun _ id args ↦
    match id, args with
    | 0, [x, y] => x ∪ y
    | 1, [x, y] => x ∩ y
    | 2, [x] => x.powerset
    | _, _ => ∅
  predInterp := fun _ id ↦
    { args |
      match id, args with
      | 0, [x, y] => x = y
      | 1, [x, y] => x ∈ y
      | 2, [x, y] => x ⊆ y
      | _, _ => False }
  attrInterp := fun id _ ↦
    { x |
      match id with
      | 0 => x = ∅
      | 1 => ∃ n : ℕ, x = natToZFSet n
      | _ => False }
  baseTypeInterp := fun _ id _ ↦
    { x |
      match id with
      | 0 => True
      | 1 => ∃ n : ℕ, x = natToZFSet n
      | _ => False }
  fraenkelOp := fun _ ↦ ∅

/-- Equality predicate `0` in `zfCoreModel` evaluates to set equality. -/
@[simp]
public theorem zfCoreModel_predInterp_zero (k : PredKind) (x y : ZFSet.{0}) :
    [x, y] ∈ zfCoreModel.predInterp k 0 ↔ x = y := Iff.rfl

/-- Empty evaluation environment on `ZFSet.{0}`. -/
public def zfEmptyEnv : Env ZFSet.{0} where
  locus := fun _ ↦ ∅
  bound := []
  const := fun _ ↦ ∅
  infConst := fun _ ↦ ∅
  equivClass := fun _ ↦ ∅

/-- Non-vacuity witness on `zfCoreModel`: `natToZFSet 1` is non-empty and natural,
satisfies the typing qualification, and `the (non empty Nat)` is a genuine nonzero von Neumann
natural. -/
public theorem zfCoreModel_nonvacuity :
    let nonEmptyAttr : Attr := .mk false 0 []
    let natMode : MizarType := .mk [] .mode 1 []
    let nonEmptyNat : MizarType := natMode.consAttr nonEmptyAttr
    evalFormula zfCoreModel zfEmptyEnv (.qual (.numeral 1) nonEmptyNat) ∧
      evalType zfCoreModel zfEmptyEnv nonEmptyNat
        (evalTerm zfCoreModel zfEmptyEnv (.choice nonEmptyNat)) ∧
      evalTerm zfCoreModel zfEmptyEnv (.choice nonEmptyNat) ≠ ∅ := by
  intro nonEmptyAttr natMode nonEmptyNat
  have h1 : evalType zfCoreModel zfEmptyEnv nonEmptyNat (natToZFSet 1) := by
    simp only [nonEmptyNat, natMode, nonEmptyAttr, MizarType.consAttr, evalType_mk,
      evalAttrs_cons, evalAttrs_nil, evalAttr_neg, zfCoreModel, Set.mem_ofPred_eq, and_true]
    refine ⟨?_, ⟨1, rfl⟩⟩
    intro heq
    have hmem : natToZFSet 0 ∈ natToZFSet 1 := natToZFSet_mem_succ 0
    rw [heq] at hmem
    exact ZFSet.notMem_empty _ hmem
  have hchoice : evalType zfCoreModel zfEmptyEnv nonEmptyNat
      (evalTerm zfCoreModel zfEmptyEnv (.choice nonEmptyNat)) :=
    evalTerm_choice_spec zfCoreModel zfEmptyEnv nonEmptyNat ⟨natToZFSet 1, h1⟩
  refine ⟨?_, hchoice, ?_⟩
  · simpa only [evalFormula_qual, evalTerm_numeral, zfCoreModel] using h1
  · simp only [nonEmptyNat, natMode, nonEmptyAttr, MizarType.consAttr, evalType_mk,
      evalAttrs_cons, evalAttrs_nil, evalAttr_neg, zfCoreModel, Set.mem_ofPred_eq,
      and_true] at hchoice
    exact hchoice.1

end Papers.arxiv_2304_08391
