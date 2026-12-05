module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terru Stübinger, Lars Hupel, "Extending
   Isabelle/HOL's Code Generator with support for the Go programming language",
   arXiv:2310.02704, https://arxiv.org/abs/2310.02704, DOI:
   https://doi.org/10.1007/978-3-031-71177-0_1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic

/-!
# The Target Fragment of Functional Go

Formalizes the syntax, static typing fragment, and deterministic big-step operational semantics of
the functional subset of Go from Section 3, Section 4, and Appendix A of Terru Stübinger and Lars
Hupel, *Extending Isabelle/HOL's Code Generator with support for the Go programming language*
(`arXiv:2310.02704`).

## Main definitions

- `GoTy`, `GoConstraint`, `GoTypeLit`, `GoFunHead`, `GoExpr`, `GoStmt`, `GoDecl`, `GoProg`:
  abstract syntax of Functional Go matching Appendix A and Section 4.
- `GoStmt.ifDepth`, `GoStmt.AlwaysReturns`: syntactic nesting depth and return-termination
  predicate.
- `GoExprHasType`: static Go expression typing relation (capturing struct vs. interface separation).
- `GoVal`, `GoOutcome`, `GoVal.eqVal`: Go runtime values (with dynamic interface tags and Go-spec
  interface equality) and statement execution outcomes (`ret`, `fallthrough`, `panicked`).
- `GoExprEval`, `GoExprListEval`, `GoStmtEval`: big-step operational semantics of Functional Go.
- `evalGoExprFuel`, `evalGoStmtFuel`: computable fuel-bounded evaluator for concrete verification.

## Main results

- `goEval_deterministic`: determinism of Functional Go expression and statement evaluation.
- `evalGoFuel_sound`: soundness of the computable Go evaluator with respect to `GoExprEval` and
  `GoStmtEval`.
- `alwaysReturns_no_fallthrough`: any syntactically return-guaranteed statement never falls through.
- `ifSeq_equiv_ifElse_of_noFallthrough`: Section 3.4 semantic equivalence between
  `if (e) { s₁ }; s₂` and `if (e) { s₁ } else { s₂ }` whenever `s₁` cannot fall through.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Functional Go Syntax (Appendix A & Section 3–4) -/

/-- Interface constraint in Functional Go; only `any` is used (`main.tex:204, 911`). -/
inductive GoConstraint where
  /-- The unconstrained empty interface constraint `any`. -/
  | any
  deriving Repr, DecidableEq, Inhabited

/-- Types in Functional Go (`main.tex:903-906`, plus `func`, `bool`, and `any` from §3–4). -/
inductive GoTy where
  /-- Type parameter `α`. -/
  | tvar (name : String)
  /-- Structure type `t_S[τ̄]`. -/
  | tstruct (name : String) (args : List GoTy)
  /-- Interface type `t_I[τ̄]`. -/
  | tiface (name : String) (args : List GoTy)
  /-- Function type `func(τ̄) (γ̄)`. -/
  | tfunc (paramTys : List GoTy) (retTys : List GoTy)
  /-- Built-in boolean type `bool` (`main.tex:263, 328`). -/
  | tbool
  /-- Built-in empty interface alias `any` (`main.tex:243`). -/
  | tany
  deriving Repr, Inhabited

/-- Decidable equality on `GoTy`. -/
@[expose]
def GoTy.decEq : (a b : GoTy) → Decidable (a = b)
  | .tvar x, .tvar y =>
      if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .tstruct n1 a1, .tstruct n2 a2 =>
      if hn : n1 = n2 then
        match decEqList a1 a2 with
        | isTrue ha => isTrue (by rw [hn, ha])
        | isFalse ha => isFalse (by intro h'; cases h'; exact ha rfl)
      else isFalse (by intro h'; cases h'; exact hn rfl)
  | .tiface n1 a1, .tiface n2 a2 =>
      if hn : n1 = n2 then
        match decEqList a1 a2 with
        | isTrue ha => isTrue (by rw [hn, ha])
        | isFalse ha => isFalse (by intro h'; cases h'; exact ha rfl)
      else isFalse (by intro h'; cases h'; exact hn rfl)
  | .tfunc p1 r1, .tfunc p2 r2 =>
      match decEqList p1 p2, decEqList r1 r2 with
      | isTrue hp, isTrue hr => isTrue (by rw [hp, hr])
      | isFalse hp, _ => isFalse (by intro h'; cases h'; exact hp rfl)
      | _, isFalse hr => isFalse (by intro h'; cases h'; exact hr rfl)
  | .tbool, .tbool => isTrue rfl
  | .tany, .tany => isTrue rfl
  | .tvar _, .tstruct _ _ | .tvar _, .tiface _ _ | .tvar _, .tfunc _ _
  | .tvar _, .tbool | .tvar _, .tany
  | .tstruct _ _, .tvar _ | .tstruct _ _, .tiface _ _ | .tstruct _ _, .tfunc _ _
  | .tstruct _ _, .tbool | .tstruct _ _, .tany
  | .tiface _ _, .tvar _ | .tiface _ _, .tstruct _ _ | .tiface _ _, .tfunc _ _
  | .tiface _ _, .tbool | .tiface _ _, .tany
  | .tfunc _ _, .tvar _ | .tfunc _ _, .tstruct _ _ | .tfunc _ _, .tiface _ _
  | .tfunc _ _, .tbool | .tfunc _ _, .tany
  | .tbool, .tvar _ | .tbool, .tstruct _ _ | .tbool, .tiface _ _
  | .tbool, .tfunc _ _ | .tbool, .tany
  | .tany, .tvar _ | .tany, .tstruct _ _ | .tany, .tiface _ _
  | .tany, .tfunc _ _ | .tany, .tbool => isFalse (by intro h; cases h)
where
  /-- Decidable equality on lists of Go types. -/
  decEqList : (a b : List GoTy) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match decEq x y, decEqList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
        | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

instance : DecidableEq GoTy := GoTy.decEq

/-- Substitutes type variables in a Go type using `θ`. -/
@[expose]
def GoTy.subst (θ : List (String × GoTy)) : GoTy → GoTy
  | .tvar name => (θ.lookup name).getD (.tvar name)
  | .tstruct name args => .tstruct name (substList θ args)
  | .tiface name args => .tiface name (substList θ args)
  | .tfunc ps rs => .tfunc (substList θ ps) (substList θ rs)
  | .tbool => .tbool
  | .tany => .tany
where
  /-- Pointwise type-variable substitution on lists of Go types. -/
  substList (θ : List (String × GoTy)) : List GoTy → List GoTy
    | [] => []
    | t :: ts => t.subst θ :: substList θ ts

/-- Type literals in Functional Go: `struct { Ā τ̄ }` and `interface{}` (`main.tex:908-910`). -/
inductive GoTypeLit where
  /-- Structure type literal `struct { A₁ τ₁; ...; Aₖ τₖ }`. -/
  | structLit (fields : List (String × GoTy))
  /-- Empty interface type literal `interface{}`. -/
  | ifaceLit
  deriving Repr, DecidableEq, Inhabited

/-- Function head `F ::= (x̄ τ̄) (γ̄)` (`main.tex:907`). -/
@[ext]
structure GoFunHead where
  /-- Named typed parameters `(x₁ τ₁, ..., xₘ τₘ)`. -/
  params : List (String × GoTy)
  /-- Multiple return types `(γ₁, ..., γᵣ)`. -/
  retTys : List GoTy
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- Expressions in Functional Go (`main.tex:915-922`, plus §4 closure calls, `==`, `&&`). -/
  inductive GoExpr where
    /-- Variable `x`. -/
    | var (name : String)
    /-- Top-level function call `f[τ̄](ē)`. -/
    | funcCall (name : String) (tyArgs : List GoTy) (args : List GoExpr)
    /-- Structure literal `t_S[τ̄]{ē}`. -/
    | structLit (name : String) (tyArgs : List GoTy) (fields : List GoExpr)
    /-- Function abstraction `func F { s }`. -/
    | funcLit (head : GoFunHead) (body : GoStmt)
    /-- Field selection `e.A`. -/
    | fieldSel (target : GoExpr) (field : String)
    /-- Interface upcast / type conversion `τ_I(e)`. -/
    | typeConv (ifaceName : String) (tyArgs : List GoTy) (inner : GoExpr)
    /-- Null pointer / zero interface value `nil`. -/
    | nilVal
    /-- Calling a function-valued expression `e(e₁, ..., eₖ)` (closures & dictionary methods). -/
    | callExpr (fn : GoExpr) (args : List GoExpr)
    /-- Built-in boolean literal `true` / `false`. -/
    | boolLit (b : Bool)
    /-- Equality comparison `e₁ == e₂` (used for nullary constructor checks, `main.tex:586`). -/
    | eq (lhs rhs : GoExpr)
    /-- Short-circuit boolean conjunction `e₁ && e₂` (`main.tex:588`). -/
    | and (lhs rhs : GoExpr)
    deriving Repr, BEq, Inhabited

  /-- Statements in Functional Go (`main.tex:923-927`, plus §4 destructors, blocks, `panic`). -/
  inductive GoStmt where
    /-- Return statement `return e₁, ..., eᵣ;`. -/
    | ret (exprs : List GoExpr)
    /-- Variable declaration `x := e; s`. -/
    | varDecl (name : String) (rhs : GoExpr) (next : GoStmt)
    /-- Multi-return function/destructor unpacking `x₁, ..., xₖ := f[τ̄](ē); s` (`_` discards). -/
    | multiCallDecl (names : List String) (fnName : String) (tyArgs : List GoTy)
        (args : List GoExpr) (next : GoStmt)
    /-- Sequential if-statement `if (e) { s₁ }; s₂` (`main.tex:327, 926`). -/
    | ifSeq (cond : GoExpr) (thenBranch : GoStmt) (rest : GoStmt)
    /-- Standard if-else statement `if (e) { s₁ } else { s₂ }` (`main.tex:332`). -/
    | ifElse (cond : GoExpr) (thenBranch : GoStmt) (elseBranch : GoStmt)
    /-- Interface downcast / type assertion `x, y := e.(t_S[τ̄]); s` (`main.tex:336, 927`). -/
    | typeAssert (valVar okVar : String) (scrut : GoExpr)
        (targetStruct : String) (targetTyArgs : List GoTy) (next : GoStmt)
    /-- Lexical block sequence `{ s₁ }; s₂` (`main.tex:535, 551, 1058-1078`). -/
    | blockSeq (first : GoStmt) (rest : GoStmt)
    /-- Runtime abort `panic(msg);` (`main.tex:526, 535, 614`). -/
    | panic (msg : String)
    /-- Empty statement falling through to the enclosing continuation. -/
    | skip
    deriving Repr, BEq, Inhabited
end

/-- Top-level declarations in Functional Go (`main.tex:912-914`). -/
inductive GoDecl where
  /-- Type declaration `type t[ᾱ any] T`. -/
  | typeDecl (name : String) (tyParams : List (String × GoConstraint)) (lit : GoTypeLit)
  /-- Function declaration `func f[ᾱ any] F { s }`. -/
  | funcDecl (name : String) (tyParams : List (String × GoConstraint))
      (head : GoFunHead) (body : GoStmt)
  deriving Repr, BEq, Inhabited

/-- A Functional Go program is a list of top-level declarations (`main.tex:215`). -/
abbrev GoProg := List GoDecl

/-! ### Go Program Lookups, Type Substitution, and Syntactic Metrics -/

/-- Looks up a top-level `struct` type declaration by name, returning `(tyParams, fields)`. -/
@[expose]
def GoProg.lookupStruct (P : GoProg) (name : String) :
    Option (List String × List (String × GoTy)) :=
  P.findSome? fun d ↦
    match d with
    | .typeDecl n tps (.structLit fields) =>
        if n == name then some (tps.map Prod.fst, fields) else none
    | _ => none

/-- Looks up a top-level `interface{}` type declaration by name, returning its type parameters. -/
@[expose]
def GoProg.lookupIface (P : GoProg) (name : String) : Option (List String) :=
  P.findSome? fun d ↦
    match d with
    | .typeDecl n tps .ifaceLit => if n == name then some (tps.map Prod.fst) else none
    | _ => none

/-- Looks up a top-level function declaration by name, returning `(tyParams, head, body)`. -/
@[expose]
def GoProg.lookupFunc (P : GoProg) (name : String) :
    Option (List String × GoFunHead × GoStmt) :=
  P.findSome? fun d ↦
    match d with
    | .funcDecl n tps head body =>
        if n == name then some (tps.map Prod.fst, head, body) else none
    | _ => none

/-- Substitutes type variables across a Go function head. -/
@[expose]
def GoFunHead.substTy (θ : List (String × GoTy)) (h : GoFunHead) : GoFunHead :=
  { params := h.params.map (fun p ↦ (p.1, p.2.subst θ))
    retTys := GoTy.subst.substList θ h.retTys }

mutual
  /-- Substitutes type variables in a Go expression (used when instantiating generic functions). -/
  @[expose]
  def GoExpr.substTy (θ : List (String × GoTy)) : GoExpr → GoExpr
    | .var x => .var x
    | .funcCall f τs args => .funcCall f (GoTy.subst.substList θ τs) (substTyExprList θ args)
    | .structLit s τs fs => .structLit s (GoTy.subst.substList θ τs) (substTyExprList θ fs)
    | .funcLit h b => .funcLit (h.substTy θ) (b.substTy θ)
    | .fieldSel e f => .fieldSel (e.substTy θ) f
    | .typeConv i τs e => .typeConv i (GoTy.subst.substList θ τs) (e.substTy θ)
    | .nilVal => .nilVal
    | .callExpr fn args => .callExpr (fn.substTy θ) (substTyExprList θ args)
    | .boolLit b => .boolLit b
    | .eq e1 e2 => .eq (e1.substTy θ) (e2.substTy θ)
    | .and e1 e2 => .and (e1.substTy θ) (e2.substTy θ)

  /-- Substitutes type variables across a list of Go expressions. -/
  @[expose]
  def substTyExprList (θ : List (String × GoTy)) : List GoExpr → List GoExpr
    | [] => []
    | e :: es => e.substTy θ :: substTyExprList θ es

  /-- Substitutes type variables in a Go statement. -/
  @[expose]
  def GoStmt.substTy (θ : List (String × GoTy)) : GoStmt → GoStmt
    | .ret es => .ret (substTyExprList θ es)
    | .varDecl x e s => .varDecl x (e.substTy θ) (s.substTy θ)
    | .multiCallDecl xs f τs args s =>
        .multiCallDecl xs f (GoTy.subst.substList θ τs) (substTyExprList θ args) (s.substTy θ)
    | .ifSeq c t r => .ifSeq (c.substTy θ) (t.substTy θ) (r.substTy θ)
    | .ifElse c t e => .ifElse (c.substTy θ) (t.substTy θ) (e.substTy θ)
    | .typeAssert q m e s τs n =>
        .typeAssert q m (e.substTy θ) s (GoTy.subst.substList θ τs) (n.substTy θ)
    | .blockSeq s1 s2 => .blockSeq (s1.substTy θ) (s2.substTy θ)
    | .panic msg => .panic msg
    | .skip => .skip
end

/-- Maximum nesting depth of `if` statements inside a Go statement (`§4.3, main.tex:571-588`). -/
@[expose]
def GoStmt.ifDepth : GoStmt → ℕ
  | .ret _ => 0
  | .varDecl _ _ s => s.ifDepth
  | .multiCallDecl _ _ _ _ s => s.ifDepth
  | .ifSeq _ t r => max (1 + t.ifDepth) r.ifDepth
  | .ifElse _ t e => 1 + max t.ifDepth e.ifDepth
  | .typeAssert _ _ _ _ _ s => s.ifDepth
  | .blockSeq s1 s2 => max s1.ifDepth s2.ifDepth
  | .panic _ => 0
  | .skip => 0

/-- Syntactic return/panic termination predicate (`main.tex:313-314`): every control-flow path
in `s` ends in `return` or `panic`, never falling through via `skip`. -/
inductive GoStmt.AlwaysReturns : GoStmt → Prop where
  /-- `return ē;` always returns. -/
  | ret (es : List GoExpr) : GoStmt.AlwaysReturns (.ret es)
  /-- `panic(msg);` never falls through. -/
  | panic (msg : String) : GoStmt.AlwaysReturns (.panic msg)
  /-- `x := e; s` always returns if `s` does. -/
  | varDecl (x : String) (e : GoExpr) {s : GoStmt} :
      GoStmt.AlwaysReturns s → GoStmt.AlwaysReturns (.varDecl x e s)
  /-- Multi-return binding always returns if its continuation does. -/
  | multiCallDecl (xs : List String) (f : String) (τs : List GoTy) (args : List GoExpr)
      {s : GoStmt} :
      GoStmt.AlwaysReturns s → GoStmt.AlwaysReturns (.multiCallDecl xs f τs args s)
  /-- Type assertion always returns if its continuation does. -/
  | typeAssert (q m : String) (e : GoExpr) (s : String) (τs : List GoTy) {next : GoStmt} :
      GoStmt.AlwaysReturns next → GoStmt.AlwaysReturns (.typeAssert q m e s τs next)
  /-- `if (c) { t }; r` always returns if `r` always returns. -/
  | ifSeq (c : GoExpr) (t : GoStmt) {r : GoStmt} :
      GoStmt.AlwaysReturns r → GoStmt.AlwaysReturns (.ifSeq c t r)
  /-- `if (c) { t } else { e }` always returns if both branches do. -/
  | ifElse (c : GoExpr) {t e : GoStmt} :
      GoStmt.AlwaysReturns t → GoStmt.AlwaysReturns e → GoStmt.AlwaysReturns (.ifElse c t e)
  /-- `{ s₁ }; s₂` always returns if either `s₁` or `s₂` always returns. -/
  | blockSeqLeft {s1 : GoStmt} (s2 : GoStmt) :
      GoStmt.AlwaysReturns s1 → GoStmt.AlwaysReturns (.blockSeq s1 s2)
  /-- `{ s₁ }; s₂` always returns if `s₂` always returns. -/
  | blockSeqRight (s1 : GoStmt) {s2 : GoStmt} :
      GoStmt.AlwaysReturns s2 → GoStmt.AlwaysReturns (.blockSeq s1 s2)

/-! ### Static Typing Fragment of Functional Go -/

/-- Static Go expression typing judgment `GoExprHasType P Γ e τ` (enforcing exact parameter-type
matching on function/destructor calls, i.e., a value of interface type `tiface` is NOT assignable
to a parameter expecting a concrete `tstruct` type without a type assertion!). -/
inductive GoExprHasType (P : GoProg) (Γ : List (String × GoTy)) : GoExpr → GoTy → Prop where
  /-- Variable lookup in typing context `Γ`. -/
  | var {x τ} :
      Γ.lookup x = some τ →
      GoExprHasType P Γ (.var x) τ
  /-- Boolean literal has type `bool`. -/
  | boolLit (b : Bool) :
      GoExprHasType P Γ (.boolLit b) .tbool
  /-- Structure literal `t_S[τ̄]{ē}` checks field types against the declared struct. -/
  | structLit {s τs es tps fields} :
      P.lookupStruct s = some (tps, fields) →
      τs.length = tps.length →
      es.length = fields.length →
      (∀ i (hi : i < es.length) (hf : i < fields.length),
        GoExprHasType P Γ es[i] ((fields[i].2).subst (tps.zip τs))) →
      GoExprHasType P Γ (.structLit s τs es) (.tstruct s τs)
  /-- Field selection `e.A` requires `e` to have struct type `t_S[τ̄]` declaring field `A`. -/
  | fieldSel {e s τs tps fields A τf} :
      GoExprHasType P Γ e (.tstruct s τs) →
      P.lookupStruct s = some (tps, fields) →
      fields.lookup A = some τf →
      GoExprHasType P Γ (.fieldSel e A) (τf.subst (tps.zip τs))
  /-- Interface upcast `t_I[τ̄](e)` wraps any well-typed expression into an empty interface. -/
  | typeConv {i τs tps e τe} :
      P.lookupIface i = some tps →
      τs.length = tps.length →
      GoExprHasType P Γ e τe →
      GoExprHasType P Γ (.typeConv i τs e) (.tiface i τs)
  /-- Top-level single-return function call checks exact argument types against the function
  head (no implicit downcast from interface to struct!). -/
  | funcCallSingle {f τs args tps head body retTy} :
      P.lookupFunc f = some (tps, head, body) →
      τs.length = tps.length →
      head.retTys = [retTy] →
      args.length = head.params.length →
      (∀ i (hi : i < args.length) (hp : i < head.params.length),
        GoExprHasType P Γ args[i] ((head.params[i].2).subst (tps.zip τs))) →
      GoExprHasType P Γ (.funcCall f τs args) (retTy.subst (tps.zip τs))

/-- Static Go statement well-typedness for multi-return destructor calls (`A₁,...,Aₖ := f_dest(e)`),
requiring exact argument type match against `f_dest`'s declared parameter type. -/
@[expose]
def GoMultiCallWellTyped (P : GoProg) (Γ : List (String × GoTy))
    (fnName : String) (tyArgs : List GoTy) (args : List GoExpr) : Prop :=
  ∃ tps head body,
    P.lookupFunc fnName = some (tps, head, body) ∧
    tyArgs.length = tps.length ∧
    args.length = head.params.length ∧
    ∀ i (hi : i < args.length) (hp : i < head.params.length),
      GoExprHasType P Γ args[i] ((head.params[i].2).subst (tps.zip tyArgs))

/-! ### Functional Go Runtime Values and Big-Step Semantics -/

/-- Runtime values in Functional Go (`§3.2–3.4`). -/
inductive GoVal where
  /-- Structure value `t_S[τ̄]{v₁, ..., vₖ}`. -/
  | vStruct (name : String) (tyArgs : List GoTy) (fields : List GoVal)
  /-- Interface value of type `t_I[ᾱ]` wrapping a struct value `dynStruct[dynTyArgs]{fields}`
  whose dynamic type is retained at runtime (`main.tex:298-302`). -/
  | vIface (ifaceName : String) (ifaceTyArgs : List GoTy)
      (dynStruct : String) (dynTyArgs : List GoTy) (fields : List GoVal)
  /-- Lexical function closure `func(params) retTys { body }` with captured environment. -/
  | vClosure (params : List (String × GoTy)) (retTys : List GoTy) (body : GoStmt)
      (env : List (String × GoVal))
  /-- Built-in boolean value. -/
  | vBool (b : Bool)
  /-- Go's `nil` interface value (`main.tex:341, 467`). -/
  | vNil
  deriving Repr, Inhabited

/-- Runtime local environment in Functional Go. -/
abbrev GoEnv := List (String × GoVal)

/-- Statement execution outcome in Functional Go. -/
inductive GoOutcome where
  /-- Function returned one or more values via `return ē;`. -/
  | ret (vals : List GoVal)
  /-- Statement reached end of block without returning (falls through to following statement). -/
  | fallthrough
  /-- Runtime panic `panic(msg)`. -/
  | panicked (msg : String)
  deriving Repr, Inhabited

/-- Binds variable `x` to `v` unless `x = "_"` (Go blank identifier, `main.tex:619-620`). -/
@[expose]
def goBindVar (x : String) (v : GoVal) (ρ : GoEnv) : GoEnv :=
  if x == "_" then ρ else (x, v) :: ρ

/-- Binds a list of variable names to values left-to-right (skipping `"_"`), so later bindings
sit closer to the head of the environment. -/
@[expose]
def goBindVars : List String → List GoVal → GoEnv → GoEnv
  | [], _, ρ => ρ
  | _, [], ρ => ρ
  | x :: xs, v :: vs, ρ => goBindVars xs vs (goBindVar x v ρ)

/-- Go specification value equality (`==`): two interface values are equal iff they have
identical dynamic types and equal dynamic values (returning `some false` immediately on distinct
dynamic types without inspecting potentially uncomparable closure fields!). -/
@[expose]
def GoVal.eqVal : GoVal → GoVal → Option Bool
  | .vBool a, .vBool b => some (a == b)
  | .vNil, .vNil => some true
  | .vNil, .vIface _ _ _ _ _ => some false
  | .vIface _ _ _ _ _, .vNil => some false
  | .vStruct n1 τ1 fs1, .vStruct n2 τ2 fs2 =>
      if n1 == n2 && τ1 == τ2 then eqValList fs1 fs2 else some false
  | .vIface _ _ c1 τ1 fs1, .vIface _ _ c2 τ2 fs2 =>
      if c1 == c2 && τ1 == τ2 then eqValList fs1 fs2 else some false
  | _, _ => none
where
  /-- Pointwise Go structural equality `==` on lists of struct field values. -/
  eqValList : List GoVal → List GoVal → Option Bool
    | [], [] => some true
    | a :: as, b :: bs =>
        (a.eqVal b).bind fun r1 ↦
          if r1 then eqValList as bs else some false
    | _, _ => some false

/-- Looks up the zero-based index of field name `A` in a struct's field declaration list. -/
@[expose]
def fieldIndex (fields : List (String × GoTy)) (A : String) : Option ℕ :=
  fields.findIdx? (fun p ↦ p.1 == A)

mutual
  /-- Big-step expression evaluation `GoExprEval P ρ e v` in Functional Go. -/
  inductive GoExprEval (P : GoProg) : GoEnv → GoExpr → GoVal → Prop where
    /-- Variable lookup. -/
    | var {ρ x v} :
        ρ.lookup x = some v →
        GoExprEval P ρ (.var x) v
    /-- Boolean literal. -/
    | boolLit {ρ b} :
        GoExprEval P ρ (.boolLit b) (.vBool b)
    /-- Null value `nil`. -/
    | nilVal {ρ} :
        GoExprEval P ρ .nilVal .vNil
    /-- Structure literal `t_S[τ̄]{ē}` evaluates its field expressions left-to-right. -/
    | structLit {ρ name τs es vs} :
        GoExprListEval P ρ es vs →
        GoExprEval P ρ (.structLit name τs es) (.vStruct name τs vs)
    /-- Function abstraction evaluates to a lexical closure capturing `ρ`. -/
    | funcLit {ρ head body} :
        GoExprEval P ρ (.funcLit head body) (.vClosure head.params head.retTys body ρ)
    /-- Field selection `e.A` projects field `A` from a struct value using `P.lookupStruct`. -/
    | fieldSel {ρ e s τs vs tps fields A idx v} :
        GoExprEval P ρ e (.vStruct s τs vs) →
        P.lookupStruct s = some (tps, fields) →
        fieldIndex fields A = some idx →
        vs[idx]? = some v →
        GoExprEval P ρ (.fieldSel e A) v
    /-- Interface upcast `t_I[τ̄](e)` wraps a struct value while preserving its dynamic type. -/
    | typeConvStruct {ρ iface τs e s sτs vs} :
        GoExprEval P ρ e (.vStruct s sτs vs) →
        GoExprEval P ρ (.typeConv iface τs e) (.vIface iface τs s sτs vs)
    /-- Interface upcast `t_I[τ̄](e)` re-wraps an existing interface value keeping its dynamic
    type. -/
    | typeConvIface {ρ iface τs e i0 i0τs s sτs vs} :
        GoExprEval P ρ e (.vIface i0 i0τs s sτs vs) →
        GoExprEval P ρ (.typeConv iface τs e) (.vIface iface τs s sτs vs)
    /-- Interface upcast of `nil` yields `nil`. -/
    | typeConvNil {ρ iface τs e} :
        GoExprEval P ρ e .vNil →
        GoExprEval P ρ (.typeConv iface τs e) .vNil
    /-- Single-return top-level function call `f[τ̄](args)`. -/
    | funcCall {ρ f τs args tps head body vs v} :
        P.lookupFunc f = some (tps, head, body) →
        GoExprListEval P ρ args vs →
        vs.length = head.params.length →
        GoStmtEval P (goBindVars (head.params.map Prod.fst) vs [])
          (body.substTy (tps.zip τs)) (.ret [v]) →
        GoExprEval P ρ (.funcCall f τs args) v
    /-- Calling a closure expression `e(args)` returning a single value. -/
    | callExpr {ρ fn args params retTys body ρClo vs v} :
        GoExprEval P ρ fn (.vClosure params retTys body ρClo) →
        GoExprListEval P ρ args vs →
        vs.length = params.length →
        GoStmtEval P (goBindVars (params.map Prod.fst) vs ρClo) body (.ret [v]) →
        GoExprEval P ρ (.callExpr fn args) v
    /-- Value equality `e₁ == e₂`. -/
    | eq {ρ e₁ e₂ v₁ v₂ b} :
        GoExprEval P ρ e₁ v₁ →
        GoExprEval P ρ e₂ v₂ →
        v₁.eqVal v₂ = some b →
        GoExprEval P ρ (.eq e₁ e₂) (.vBool b)
    /-- Short-circuit boolean conjunction: left operand `false` yields `false` immediately. -/
    | andFalse {ρ e₁ e₂} :
        GoExprEval P ρ e₁ (.vBool false) →
        GoExprEval P ρ (.and e₁ e₂) (.vBool false)
    /-- Short-circuit boolean conjunction: left operand `true` evaluates right operand. -/
    | andTrue {ρ e₁ e₂ b} :
        GoExprEval P ρ e₁ (.vBool true) →
        GoExprEval P ρ e₂ (.vBool b) →
        GoExprEval P ρ (.and e₁ e₂) (.vBool b)

  /-- Left-to-right evaluation of a list of Go expressions. -/
  inductive GoExprListEval (P : GoProg) : GoEnv → List GoExpr → List GoVal → Prop where
    /-- Empty list evaluates to `[]`. -/
    | nil {ρ} : GoExprListEval P ρ [] []
    /-- Evaluates head then tail. -/
    | cons {ρ e es v vs} :
        GoExprEval P ρ e v →
        GoExprListEval P ρ es vs →
        GoExprListEval P ρ (e :: es) (v :: vs)

  /-- Big-step statement evaluation `GoStmtEval P ρ s out` in Functional Go. -/
  inductive GoStmtEval (P : GoProg) : GoEnv → GoStmt → GoOutcome → Prop where
    /-- `return e₁, ..., eᵣ;`. -/
    | ret {ρ es vs} :
        GoExprListEval P ρ es vs →
        GoStmtEval P ρ (.ret es) (.ret vs)
    /-- `x := e; s`. -/
    | varDecl {ρ x rhs next v out} :
        GoExprEval P ρ rhs v →
        GoStmtEval P (goBindVar x v ρ) next out →
        GoStmtEval P ρ (.varDecl x rhs next) out
    /-- `x₁, ..., xₖ := f[τ̄](args); next` returning multiple values into `next`. -/
    | multiCallDecl {ρ names f τs args next tps head body avs rvs out} :
        P.lookupFunc f = some (tps, head, body) →
        GoExprListEval P ρ args avs →
        avs.length = head.params.length →
        GoStmtEval P (goBindVars (head.params.map Prod.fst) avs [])
          (body.substTy (tps.zip τs)) (.ret rvs) →
        rvs.length = names.length →
        GoStmtEval P (goBindVars names rvs ρ) next out →
        GoStmtEval P ρ (.multiCallDecl names f τs args next) out
    /-- `if (c) { t }; r` when `c` is `true` and `t` returns early. -/
    | ifSeqTrueRet {ρ c t r vs} :
        GoExprEval P ρ c (.vBool true) →
        GoStmtEval P ρ t (.ret vs) →
        GoStmtEval P ρ (.ifSeq c t r) (.ret vs)
    /-- `if (c) { t }; r` when `c` is `true` and `t` panics. -/
    | ifSeqTruePanic {ρ c t r msg} :
        GoExprEval P ρ c (.vBool true) →
        GoStmtEval P ρ t (.panicked msg) →
        GoStmtEval P ρ (.ifSeq c t r) (.panicked msg)
    /-- `if (c) { t }; r` when `c` is `true` and `t` falls through to `r`. -/
    | ifSeqTrueFall {ρ c t r out} :
        GoExprEval P ρ c (.vBool true) →
        GoStmtEval P ρ t .fallthrough →
        GoStmtEval P ρ r out →
        GoStmtEval P ρ (.ifSeq c t r) out
    /-- `if (c) { t }; r` when `c` is `false` proceeds directly to `r`. -/
    | ifSeqFalse {ρ c t r out} :
        GoExprEval P ρ c (.vBool false) →
        GoStmtEval P ρ r out →
        GoStmtEval P ρ (.ifSeq c t r) out
    /-- `if (c) { t } else { e }` when `c` is `true`. -/
    | ifElseTrue {ρ c t e out} :
        GoExprEval P ρ c (.vBool true) →
        GoStmtEval P ρ t out →
        GoStmtEval P ρ (.ifElse c t e) out
    /-- `if (c) { t } else { e }` when `c` is `false`. -/
    | ifElseFalse {ρ c t e out} :
        GoExprEval P ρ c (.vBool false) →
        GoStmtEval P ρ e out →
        GoStmtEval P ρ (.ifElse c t e) out
    /-- Successful interface downcast `q, m := e.(s[τ̄]); next` (`main.tex:336-342`). -/
    | typeAssertMatch {ρ q m scrut s τs next iface iτs fields out} :
        GoExprEval P ρ scrut (.vIface iface iτs s τs fields) →
        GoStmtEval P (goBindVar m (.vBool true) (goBindVar q (.vStruct s τs fields) ρ)) next out →
        GoStmtEval P ρ (.typeAssert q m scrut s τs next) out
    /-- Failed interface downcast binds `q := nil`, `m := false` (`main.tex:340-341`). -/
    | typeAssertFail {ρ q m scrut s τs next v out} :
        GoExprEval P ρ scrut v →
        (∀ iface iτs fields, v ≠ .vIface iface iτs s τs fields) →
        GoStmtEval P (goBindVar m (.vBool false) (goBindVar q .vNil ρ)) next out →
        GoStmtEval P ρ (.typeAssert q m scrut s τs next) out
    /-- Scoped block `{ s₁ }; s₂` where `s₁` returns early. -/
    | blockSeqRet {ρ s1 s2 vs} :
        GoStmtEval P ρ s1 (.ret vs) →
        GoStmtEval P ρ (.blockSeq s1 s2) (.ret vs)
    /-- Scoped block `{ s₁ }; s₂` where `s₁` panics. -/
    | blockSeqPanic {ρ s1 s2 msg} :
        GoStmtEval P ρ s1 (.panicked msg) →
        GoStmtEval P ρ (.blockSeq s1 s2) (.panicked msg)
    /-- Scoped block `{ s₁ }; s₂` where `s₁` falls through, restoring outer `ρ` for `s₂`. -/
    | blockSeqFall {ρ s1 s2 out} :
        GoStmtEval P ρ s1 .fallthrough →
        GoStmtEval P ρ s2 out →
        GoStmtEval P ρ (.blockSeq s1 s2) out
    /-- `panic(msg);`. -/
    | panic {ρ msg} :
        GoStmtEval P ρ (.panic msg) (.panicked msg)
    /-- Empty statement falls through. -/
    | skip {ρ} :
        GoStmtEval P ρ .skip .fallthrough
end

/-! ### Determinism of Functional Go Semantics -/

mutual
  /-- `GoExprEval` is deterministic. -/
  theorem goExprEval_deterministic {P : GoProg} {ρ : GoEnv} {e : GoExpr} {v₁ : GoVal}
      (h₁ : GoExprEval P ρ e v₁) : ∀ {v₂ : GoVal}, GoExprEval P ρ e v₂ → v₁ = v₂ := by
    match h₁ with
    | .var hlk =>
        intro _ h₂; cases h₂ with | var hlk₂ => exact Option.some.inj (hlk.symm.trans hlk₂)
    | .boolLit => intro _ h₂; cases h₂; rfl
    | .nilVal => intro _ h₂; cases h₂; rfl
    | .structLit hvs =>
        intro _ h₂; cases h₂ with | structLit hvs₂ => rw [goExprListEval_deterministic hvs hvs₂]
    | .funcLit => intro _ h₂; cases h₂; rfl
    | .fieldSel he hs hf hi =>
        intro _ h₂
        cases h₂ with
        | fieldSel he₂ hs₂ hf₂ hi₂ =>
            have hv := goExprEval_deterministic he he₂; cases hv
            rw [hs] at hs₂; cases hs₂
            rw [hf] at hf₂; cases hf₂
            exact Option.some.inj (hi.symm.trans hi₂)
    | .typeConvStruct he =>
        intro _ h₂
        cases h₂ with
        | typeConvStruct he₂ => have hv := goExprEval_deterministic he he₂; cases hv; rfl
        | typeConvIface he₂ => have hv := goExprEval_deterministic he he₂; cases hv
        | typeConvNil he₂ => have hv := goExprEval_deterministic he he₂; cases hv
    | .typeConvIface he =>
        intro _ h₂
        cases h₂ with
        | typeConvStruct he₂ => have hv := goExprEval_deterministic he he₂; cases hv
        | typeConvIface he₂ => have hv := goExprEval_deterministic he he₂; cases hv; rfl
        | typeConvNil he₂ => have hv := goExprEval_deterministic he he₂; cases hv
    | .typeConvNil he =>
        intro _ h₂
        cases h₂ with
        | typeConvStruct he₂ => have hv := goExprEval_deterministic he he₂; cases hv
        | typeConvIface he₂ => have hv := goExprEval_deterministic he he₂; cases hv
        | typeConvNil _ => rfl
    | .funcCall hf hvs _ hb =>
        intro _ h₂
        cases h₂ with
        | funcCall hf₂ hvs₂ _ hb₂ =>
            rw [hf] at hf₂; cases hf₂
            have hEq := goExprListEval_deterministic hvs hvs₂; subst hEq
            have ho := goStmtEval_deterministic hb hb₂; cases ho; rfl
    | .callExpr hfn hvs _ hb =>
        intro _ h₂
        cases h₂ with
        | callExpr hfn₂ hvs₂ _ hb₂ =>
            have hclo := goExprEval_deterministic hfn hfn₂; cases hclo
            have hEq := goExprListEval_deterministic hvs hvs₂; subst hEq
            have ho := goStmtEval_deterministic hb hb₂; cases ho; rfl
    | .eq h1 h2 heq =>
        intro _ h₂
        cases h₂ with
        | eq h1₂ h2₂ heq₂ =>
            have hv1 := goExprEval_deterministic h1 h1₂; subst hv1
            have hv2 := goExprEval_deterministic h2 h2₂; subst hv2
            rw [heq] at heq₂; cases heq₂; rfl
    | .andFalse h1 =>
        intro _ h₂
        cases h₂ with
        | andFalse _ => rfl
        | andTrue h1₂ _ => have hv := goExprEval_deterministic h1 h1₂; cases hv
    | .andTrue h1 h2 =>
        intro _ h₂
        cases h₂ with
        | andFalse h1₂ => have hv := goExprEval_deterministic h1 h1₂; cases hv
        | andTrue _ h2₂ => exact goExprEval_deterministic h2 h2₂
  termination_by structural h₁

  /-- `GoExprListEval` is deterministic. -/
  theorem goExprListEval_deterministic {P : GoProg} {ρ : GoEnv} {es : List GoExpr}
      {vs₁ : List GoVal} (h₁ : GoExprListEval P ρ es vs₁) :
      ∀ {vs₂ : List GoVal}, GoExprListEval P ρ es vs₂ → vs₁ = vs₂ := by
    match h₁ with
    | .nil => intro _ h₂; cases h₂; rfl
    | .cons h1 h2 =>
        intro _ h₂
        cases h₂ with
        | cons h1₂ h2₂ =>
            rw [goExprEval_deterministic h1 h1₂, goExprListEval_deterministic h2 h2₂]
  termination_by structural h₁

  /-- `GoStmtEval` is deterministic. -/
  theorem goStmtEval_deterministic {P : GoProg} {ρ : GoEnv} {s : GoStmt} {o₁ : GoOutcome}
      (h₁ : GoStmtEval P ρ s o₁) : ∀ {o₂ : GoOutcome}, GoStmtEval P ρ s o₂ → o₁ = o₂ := by
    match h₁ with
    | .ret hvs =>
        intro _ h₂; cases h₂ with | ret hvs₂ => rw [goExprListEval_deterministic hvs hvs₂]
    | .varDecl hr hn =>
        intro _ h₂
        cases h₂ with
        | varDecl hr₂ hn₂ =>
            have hv := goExprEval_deterministic hr hr₂; subst hv
            exact goStmtEval_deterministic hn hn₂
    | .multiCallDecl hf havs _ hb _ hn =>
        intro _ h₂
        cases h₂ with
        | multiCallDecl hf₂ havs₂ _ hb₂ _ hn₂ =>
            rw [hf] at hf₂; cases hf₂
            have hEq := goExprListEval_deterministic havs havs₂; subst hEq
            have ho := goStmtEval_deterministic hb hb₂; cases ho
            exact goStmtEval_deterministic hn hn₂
    | .ifSeqTrueRet hc ht =>
        intro _ h₂
        cases h₂ with
        | ifSeqTrueRet _ ht₂ => exact goStmtEval_deterministic ht ht₂
        | ifSeqTruePanic _ ht₂ => have ho := goStmtEval_deterministic ht ht₂; cases ho
        | ifSeqTrueFall _ ht₂ _ => have ho := goStmtEval_deterministic ht ht₂; cases ho
        | ifSeqFalse hc₂ _ => have hv := goExprEval_deterministic hc hc₂; cases hv
    | .ifSeqTruePanic hc ht =>
        intro _ h₂
        cases h₂ with
        | ifSeqTrueRet _ ht₂ => have ho := goStmtEval_deterministic ht ht₂; cases ho
        | ifSeqTruePanic _ ht₂ => exact goStmtEval_deterministic ht ht₂
        | ifSeqTrueFall _ ht₂ _ => have ho := goStmtEval_deterministic ht ht₂; cases ho
        | ifSeqFalse hc₂ _ => have hv := goExprEval_deterministic hc hc₂; cases hv
    | .ifSeqTrueFall hc ht hr =>
        intro _ h₂
        cases h₂ with
        | ifSeqTrueRet _ ht₂ => have ho := goStmtEval_deterministic ht ht₂; cases ho
        | ifSeqTruePanic _ ht₂ => have ho := goStmtEval_deterministic ht ht₂; cases ho
        | ifSeqTrueFall _ _ hr₂ => exact goStmtEval_deterministic hr hr₂
        | ifSeqFalse hc₂ _ => have hv := goExprEval_deterministic hc hc₂; cases hv
    | .ifSeqFalse hc hr =>
        intro _ h₂
        cases h₂ with
        | ifSeqTrueRet hc₂ _ | ifSeqTruePanic hc₂ _ | ifSeqTrueFall hc₂ _ _ =>
            have hv := goExprEval_deterministic hc hc₂; cases hv
        | ifSeqFalse _ hr₂ => exact goStmtEval_deterministic hr hr₂
    | .ifElseTrue hc ht =>
        intro _ h₂
        cases h₂ with
        | ifElseTrue _ ht₂ => exact goStmtEval_deterministic ht ht₂
        | ifElseFalse hc₂ _ => have hv := goExprEval_deterministic hc hc₂; cases hv
    | .ifElseFalse hc he =>
        intro _ h₂
        cases h₂ with
        | ifElseTrue hc₂ _ => have hv := goExprEval_deterministic hc hc₂; cases hv
        | ifElseFalse _ he₂ => exact goStmtEval_deterministic he he₂
    | .typeAssertMatch hs hn =>
        intro _ h₂
        cases h₂ with
        | typeAssertMatch hs₂ hn₂ =>
            have hv := goExprEval_deterministic hs hs₂; cases hv
            exact goStmtEval_deterministic hn hn₂
        | typeAssertFail hs₂ hneq _ =>
            have hv := goExprEval_deterministic hs hs₂
            exact False.elim (hneq _ _ _ hv.symm)
    | .typeAssertFail hs hneq hn =>
        intro _ h₂
        cases h₂ with
        | typeAssertMatch hs₂ _ =>
            have hv := goExprEval_deterministic hs hs₂
            exact False.elim (hneq _ _ _ hv)
        | typeAssertFail _ _ hn₂ => exact goStmtEval_deterministic hn hn₂
    | .blockSeqRet h1 =>
        intro _ h₂
        cases h₂ with
        | blockSeqRet h1₂ => exact goStmtEval_deterministic h1 h1₂
        | blockSeqPanic h1₂ => have ho := goStmtEval_deterministic h1 h1₂; cases ho
        | blockSeqFall h1₂ _ => have ho := goStmtEval_deterministic h1 h1₂; cases ho
    | .blockSeqPanic h1 =>
        intro _ h₂
        cases h₂ with
        | blockSeqRet h1₂ => have ho := goStmtEval_deterministic h1 h1₂; cases ho
        | blockSeqPanic h1₂ => exact goStmtEval_deterministic h1 h1₂
        | blockSeqFall h1₂ _ => have ho := goStmtEval_deterministic h1 h1₂; cases ho
    | .blockSeqFall h1 h2 =>
        intro _ h₂
        cases h₂ with
        | blockSeqRet h1₂ => have ho := goStmtEval_deterministic h1 h1₂; cases ho
        | blockSeqPanic h1₂ => have ho := goStmtEval_deterministic h1 h1₂; cases ho
        | blockSeqFall _ h2₂ => exact goStmtEval_deterministic h2 h2₂
    | .panic => intro _ h₂; cases h₂; rfl
    | .skip => intro _ h₂; cases h₂; rfl
  termination_by structural h₁
end

/-! ### Section 3.4: Early-Return `if`-Statement Equivalence (`main.tex:327-334`) -/

/-- Any statement satisfying `AlwaysReturns` never evaluates to `.fallthrough`. -/
theorem alwaysReturns_no_fallthrough {P : GoProg} {s : GoStmt} (hret : s.AlwaysReturns) :
    ∀ {ρ}, ¬ GoStmtEval P ρ s .fallthrough := by
  induction hret with
  | ret _ => intro ρ h; cases h
  | panic _ => intro ρ h; cases h
  | varDecl _ _ _ ih => intro ρ h; cases h with | varDecl _ hn => exact ih hn
  | multiCallDecl _ _ _ _ _ ih =>
      intro ρ h; cases h with | multiCallDecl _ _ _ _ _ hn => exact ih hn
  | typeAssert _ _ _ _ _ _ ih =>
      intro ρ h
      cases h with
      | typeAssertMatch _ hn => exact ih hn
      | typeAssertFail _ _ hn => exact ih hn
  | ifSeq _ _ _ ih =>
      intro ρ h
      cases h with
      | ifSeqTrueFall _ _ hr => exact ih hr
      | ifSeqFalse _ hr => exact ih hr
  | ifElse _ _ _ iht ihe =>
      intro ρ h
      cases h with
      | ifElseTrue _ ht => exact iht ht
      | ifElseFalse _ he => exact ihe he
  | blockSeqLeft _ _ ih =>
      intro ρ h
      cases h with
      | blockSeqFall h1 _ => exact ih h1
  | blockSeqRight _ _ ih =>
      intro ρ h
      cases h with
      | blockSeqFall _ h2 => exact ih h2

/-- **Section 3.4 Early-Return `if` Equivalence (`main.tex:327-334`)**:
When `s₁` never falls through (as guaranteed when every statement ends in `return` or `panic`,
`alwaysReturns_no_fallthrough`), `if (e) { s₁ }; s₂` and `if (e) { s₁ } else { s₂ }` have
identical operational semantics. -/
theorem ifSeq_equiv_ifElse_of_noFallthrough {P : GoProg} {ρ : GoEnv} {c : GoExpr}
    {s₁ s₂ : GoStmt} (hnf : ¬ GoStmtEval P ρ s₁ .fallthrough) (out : GoOutcome) :
    GoStmtEval P ρ (.ifSeq c s₁ s₂) out ↔ GoStmtEval P ρ (.ifElse c s₁ s₂) out := by
  constructor
  · intro h
    cases h with
    | ifSeqTrueRet hc ht => exact .ifElseTrue hc ht
    | ifSeqTruePanic hc ht => exact .ifElseTrue hc ht
    | ifSeqTrueFall _ ht _ => exact False.elim (hnf ht)
    | ifSeqFalse hc hr => exact .ifElseFalse hc hr
  · intro h
    cases h with
    | ifElseTrue hc ht =>
        cases out with
        | ret vs => exact .ifSeqTrueRet hc ht
        | panicked msg => exact .ifSeqTruePanic hc ht
        | fallthrough => exact False.elim (hnf ht)
    | ifElseFalse hc he => exact .ifSeqFalse hc he

/-- Corollary of `ifSeq_equiv_ifElse_of_noFallthrough` under the syntactic `AlwaysReturns`
condition from Section 3.4 (`main.tex:313-314, 329-334`). -/
theorem ifSeq_equiv_ifElse_of_alwaysReturns {P : GoProg} {ρ : GoEnv} {c : GoExpr}
    {s₁ s₂ : GoStmt} (hret : s₁.AlwaysReturns) (out : GoOutcome) :
    GoStmtEval P ρ (.ifSeq c s₁ s₂) out ↔ GoStmtEval P ρ (.ifElse c s₁ s₂) out :=
  ifSeq_equiv_ifElse_of_noFallthrough (alwaysReturns_no_fallthrough hret) out

/-! ### Computable Fuel-Bounded Functional Go Evaluator -/

mutual
  /-- Fuel-bounded computable expression evaluator for Functional Go. -/
  @[expose]
  def evalGoExprFuel (fuel : ℕ) (P : GoProg) (ρ : GoEnv) (e : GoExpr) : Option GoVal :=
    match fuel with
    | 0 => none
    | n + 1 =>
        match e with
        | .var x => ρ.lookup x
        | .boolLit b => some (.vBool b)
        | .nilVal => some .vNil
        | .structLit name τs es =>
            (evalGoExprListFuel n P ρ es).map (.vStruct name τs)
        | .funcLit head body => some (.vClosure head.params head.retTys body ρ)
        | .fieldSel target A =>
            match evalGoExprFuel n P ρ target with
            | some (.vStruct s _ vs) =>
                match P.lookupStruct s with
                | some (_, fields) =>
                    match fieldIndex fields A with
                    | some idx => vs[idx]?
                    | none => none
                | none => none
            | _ => none
        | .typeConv iface τs inner =>
            match evalGoExprFuel n P ρ inner with
            | some (.vStruct s sτs vs) => some (.vIface iface τs s sτs vs)
            | some (.vIface _ _ s sτs vs) => some (.vIface iface τs s sτs vs)
            | some .vNil => some .vNil
            | _ => none
        | .funcCall f τs args =>
            match P.lookupFunc f with
            | none => none
            | some (tps, head, body) =>
                match evalGoExprListFuel n P ρ args with
                | none => none
                | some vs =>
                    if vs.length = head.params.length then
                      match evalGoStmtFuel n P (goBindVars (head.params.map Prod.fst) vs [])
                          (body.substTy (tps.zip τs)) with
                      | some (.ret [v]) => some v
                      | _ => none
                    else none
        | .callExpr fn args =>
            match evalGoExprFuel n P ρ fn with
            | some (.vClosure params _ body ρClo) =>
                match evalGoExprListFuel n P ρ args with
                | none => none
                | some vs =>
                    if vs.length = params.length then
                      match evalGoStmtFuel n P (goBindVars (params.map Prod.fst) vs ρClo) body with
                      | some (.ret [v]) => some v
                      | _ => none
                    else none
            | _ => none
        | .eq e₁ e₂ =>
            match evalGoExprFuel n P ρ e₁, evalGoExprFuel n P ρ e₂ with
            | some v₁, some v₂ => (v₁.eqVal v₂).map .vBool
            | _, _ => none
        | .and e₁ e₂ =>
            match evalGoExprFuel n P ρ e₁ with
            | some (.vBool false) => some (.vBool false)
            | some (.vBool true) =>
                match evalGoExprFuel n P ρ e₂ with
                | some (.vBool b) => some (.vBool b)
                | _ => none
            | _ => none

  /-- Fuel-bounded computable expression-list evaluator for Functional Go. -/
  @[expose]
  def evalGoExprListFuel (fuel : ℕ) (P : GoProg) (ρ : GoEnv) :
      List GoExpr → Option (List GoVal)
    | [] => some []
    | e :: es =>
        match fuel with
        | 0 => none
        | n + 1 =>
            match evalGoExprFuel n P ρ e, evalGoExprListFuel n P ρ es with
            | some v, some vs => some (v :: vs)
            | _, _ => none

  /-- Fuel-bounded computable statement evaluator for Functional Go. -/
  @[expose]
  def evalGoStmtFuel (fuel : ℕ) (P : GoProg) (ρ : GoEnv) (s : GoStmt) : Option GoOutcome :=
    match fuel with
    | 0 => none
    | n + 1 =>
        match s with
        | .ret es => (evalGoExprListFuel n P ρ es).map .ret
        | .varDecl x rhs next =>
            match evalGoExprFuel n P ρ rhs with
            | none => none
            | some v => evalGoStmtFuel n P (goBindVar x v ρ) next
        | .multiCallDecl names f τs args next =>
            match P.lookupFunc f with
            | none => none
            | some (tps, head, body) =>
                match evalGoExprListFuel n P ρ args with
                | none => none
                | some avs =>
                    if avs.length = head.params.length then
                      match evalGoStmtFuel n P (goBindVars (head.params.map Prod.fst) avs [])
                          (body.substTy (tps.zip τs)) with
                      | some (.ret rvs) =>
                          if rvs.length = names.length then
                            evalGoStmtFuel n P (goBindVars names rvs ρ) next
                          else none
                      | _ => none
                    else none
        | .ifSeq c t r =>
            match evalGoExprFuel n P ρ c with
            | some (.vBool true) =>
                match evalGoStmtFuel n P ρ t with
                | some (.ret vs) => some (.ret vs)
                | some (.panicked msg) => some (.panicked msg)
                | some .fallthrough => evalGoStmtFuel n P ρ r
                | none => none
            | some (.vBool false) => evalGoStmtFuel n P ρ r
            | _ => none
        | .ifElse c t e =>
            match evalGoExprFuel n P ρ c with
            | some (.vBool true) => evalGoStmtFuel n P ρ t
            | some (.vBool false) => evalGoStmtFuel n P ρ e
            | _ => none
        | .typeAssert q m scrut s τs next =>
            match evalGoExprFuel n P ρ scrut with
            | none => none
            | some v =>
                match v with
                | .vIface _ _ s' τs' fields =>
                    if s' = s ∧ τs' = τs then
                      evalGoStmtFuel n P
                        (goBindVar m (.vBool true) (goBindVar q (.vStruct s τs fields) ρ)) next
                    else
                      evalGoStmtFuel n P (goBindVar m (.vBool false) (goBindVar q .vNil ρ)) next
                | _ =>
                    evalGoStmtFuel n P (goBindVar m (.vBool false) (goBindVar q .vNil ρ)) next
        | .blockSeq s1 s2 =>
            match evalGoStmtFuel n P ρ s1 with
            | some (.ret vs) => some (.ret vs)
            | some (.panicked msg) => some (.panicked msg)
            | some .fallthrough => evalGoStmtFuel n P ρ s2
            | none => none
        | .panic msg => some (.panicked msg)
        | .skip => some .fallthrough
end

/-- Soundness of the fuel-bounded Functional Go evaluator with respect to `GoExprEval`,
`GoExprListEval`, and `GoStmtEval`. -/
theorem evalGoFuel_sound_all (fuel : ℕ) (P : GoProg) :
    (∀ ρ e v, evalGoExprFuel fuel P ρ e = some v → GoExprEval P ρ e v) ∧
    (∀ ρ es vs, evalGoExprListFuel fuel P ρ es = some vs → GoExprListEval P ρ es vs) ∧
    (∀ ρ s out, evalGoStmtFuel fuel P ρ s = some out → GoStmtEval P ρ s out) := by
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ h; simp [evalGoExprFuel] at h
      · intro ρ es vs h
        cases es with
        | nil => simp only [evalGoExprListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons _ _ => simp [evalGoExprListFuel] at h
      · intro _ _ _ h; simp [evalGoStmtFuel] at h
  | succ n ih =>
      obtain ⟨ihE, ihEL, ihS⟩ := ih
      have hE : ∀ ρ e v, evalGoExprFuel (n + 1) P ρ e = some v → GoExprEval P ρ e v := by
        intro ρ e v h
        cases e with
        | var x => simp only [evalGoExprFuel] at h; exact .var h
        | boolLit b => simp only [evalGoExprFuel, Option.some.injEq] at h; subst h; exact .boolLit
        | nilVal => simp only [evalGoExprFuel, Option.some.injEq] at h; subst h; exact .nilVal
        | structLit name τs es =>
            simp only [evalGoExprFuel, Option.map_eq_some_iff] at h
            rcases h with ⟨vs, hvs, rfl⟩
            exact .structLit (ihEL _ _ _ hvs)
        | funcLit head body =>
            simp only [evalGoExprFuel, Option.some.injEq] at h; subst h; exact .funcLit
        | fieldSel target A =>
            simp only [evalGoExprFuel] at h
            cases ht : evalGoExprFuel n P ρ target with
            | none => simp [ht] at h
            | some tv =>
                cases tv with
                | vStruct s τs vs =>
                    simp only [ht] at h
                    cases hs : P.lookupStruct s with
                    | none => simp [hs] at h
                    | some pair =>
                        rcases pair with ⟨tps, fields⟩
                        simp only [hs] at h
                        cases hi : fieldIndex fields A with
                        | none => simp [hi] at h
                        | some idx =>
                            simp only [hi] at h
                            exact .fieldSel (ihE _ _ _ ht) hs hi h
                | _ => simp [ht] at h
        | typeConv iface τs inner =>
            simp only [evalGoExprFuel] at h
            cases hi : evalGoExprFuel n P ρ inner with
            | none => simp [hi] at h
            | some iv =>
                cases iv with
                | vStruct s sτs vs =>
                    simp only [hi, Option.some.injEq] at h; subst h
                    exact .typeConvStruct (ihE _ _ _ hi)
                | vIface i0 i0τs s sτs vs =>
                    simp only [hi, Option.some.injEq] at h; subst h
                    exact .typeConvIface (ihE _ _ _ hi)
                | vNil =>
                    simp only [hi, Option.some.injEq] at h; subst h
                    exact .typeConvNil (ihE _ _ _ hi)
                | _ => simp [hi] at h
        | funcCall f τs args =>
            simp only [evalGoExprFuel] at h
            cases hf : P.lookupFunc f with
            | none => simp [hf] at h
            | some entry =>
                rcases entry with ⟨tps, head, body⟩
                simp only [hf] at h
                cases hvs : evalGoExprListFuel n P ρ args with
                | none => simp [hvs] at h
                | some vs =>
                    simp only [hvs] at h
                    by_cases hlen : vs.length = head.params.length
                    · simp only [hlen, ↓reduceIte] at h
                      cases hb : evalGoStmtFuel n P (goBindVars (head.params.map Prod.fst) vs [])
                          (body.substTy (tps.zip τs)) with
                      | none => simp [hb] at h
                      | some out =>
                          cases out with
                          | ret rvs =>
                              cases rvs with
                              | nil => simp [hb] at h
                              | cons rv rrest =>
                                  cases rrest with
                                  | nil =>
                                      simp only [hb, Option.some.injEq] at h; subst h
                                      exact .funcCall hf (ihEL _ _ _ hvs) hlen (ihS _ _ _ hb)
                                  | cons _ _ => simp [hb] at h
                          | _ => simp [hb] at h
                    · simp [hlen] at h
        | callExpr fn args =>
            simp only [evalGoExprFuel] at h
            cases hfn : evalGoExprFuel n P ρ fn with
            | none => simp [hfn] at h
            | some fv =>
                cases fv with
                | vClosure params retTys body ρClo =>
                    simp only [hfn] at h
                    cases hvs : evalGoExprListFuel n P ρ args with
                    | none => simp [hvs] at h
                    | some vs =>
                        simp only [hvs] at h
                        by_cases hlen : vs.length = params.length
                        · simp only [hlen, ↓reduceIte] at h
                          cases hb : evalGoStmtFuel n P
                              (goBindVars (params.map Prod.fst) vs ρClo) body with
                          | none => simp [hb] at h
                          | some out =>
                              cases out with
                              | ret rvs =>
                                  cases rvs with
                                  | nil => simp [hb] at h
                                  | cons rv rrest =>
                                      cases rrest with
                                      | nil =>
                                          simp only [hb, Option.some.injEq] at h; subst h
                                          exact .callExpr (ihE _ _ _ hfn) (ihEL _ _ _ hvs)
                                            hlen (ihS _ _ _ hb)
                                      | cons _ _ => simp [hb] at h
                              | _ => simp [hb] at h
                        · simp [hlen] at h
                | _ => simp [hfn] at h
        | eq e₁ e₂ =>
            simp only [evalGoExprFuel] at h
            cases h1 : evalGoExprFuel n P ρ e₁ with
            | none => simp [h1] at h
            | some v₁ =>
                cases h2 : evalGoExprFuel n P ρ e₂ with
                | none => simp [h1, h2] at h
                | some v₂ =>
                    simp only [h1, h2, Option.map_eq_some_iff] at h
                    rcases h with ⟨b, heq, rfl⟩
                    exact .eq (ihE _ _ _ h1) (ihE _ _ _ h2) heq
        | and e₁ e₂ =>
            simp only [evalGoExprFuel] at h
            cases h1 : evalGoExprFuel n P ρ e₁ with
            | none => simp [h1] at h
            | some v₁ =>
                cases v₁ with
                | vBool b1 =>
                    cases b1 with
                    | false =>
                        simp only [h1, Option.some.injEq] at h; subst h
                        exact .andFalse (ihE _ _ _ h1)
                    | true =>
                        simp only [h1] at h
                        cases h2 : evalGoExprFuel n P ρ e₂ with
                        | none => simp [h2] at h
                        | some v₂ =>
                            cases v₂ with
                            | vBool b2 =>
                                simp only [h2, Option.some.injEq] at h; subst h
                                exact .andTrue (ihE _ _ _ h1) (ihE _ _ _ h2)
                            | _ => simp [h2] at h
                | _ => simp [h1] at h
      have hEL : ∀ ρ es vs, evalGoExprListFuel (n + 1) P ρ es = some vs →
          GoExprListEval P ρ es vs := by
        intro ρ es vs h
        cases es with
        | nil => simp only [evalGoExprListFuel, Option.some.injEq] at h; subst h; exact .nil
        | cons e es =>
            simp only [evalGoExprListFuel] at h
            cases he : evalGoExprFuel n P ρ e with
            | none => simp [he] at h
            | some v =>
                cases hes : evalGoExprListFuel n P ρ es with
                | none => simp [he, hes] at h
                | some vs' =>
                    simp only [he, hes, Option.some.injEq] at h; subst h
                    exact .cons (ihE _ _ _ he) (ihEL _ _ _ hes)
      have hS : ∀ ρ s out, evalGoStmtFuel (n + 1) P ρ s = some out → GoStmtEval P ρ s out := by
        intro ρ s out h
        cases s with
        | ret es =>
            simp only [evalGoStmtFuel, Option.map_eq_some_iff] at h
            rcases h with ⟨vs, hvs, rfl⟩
            exact .ret (ihEL _ _ _ hvs)
        | varDecl x rhs next =>
            simp only [evalGoStmtFuel] at h
            cases hr : evalGoExprFuel n P ρ rhs with
            | none => simp [hr] at h
            | some v =>
                simp only [hr] at h
                exact .varDecl (ihE _ _ _ hr) (ihS _ _ _ h)
        | multiCallDecl names f τs args next =>
            simp only [evalGoStmtFuel] at h
            cases hf : P.lookupFunc f with
            | none => simp [hf] at h
            | some entry =>
                rcases entry with ⟨tps, head, body⟩
                simp only [hf] at h
                cases havs : evalGoExprListFuel n P ρ args with
                | none => simp [havs] at h
                | some avs =>
                    simp only [havs] at h
                    by_cases hlen : avs.length = head.params.length
                    · simp only [hlen, ↓reduceIte] at h
                      cases hb : evalGoStmtFuel n P (goBindVars (head.params.map Prod.fst) avs [])
                          (body.substTy (tps.zip τs)) with
                      | none => simp [hb] at h
                      | some bo =>
                          cases bo with
                          | ret rvs =>
                              simp only [hb] at h
                              by_cases hrlen : rvs.length = names.length
                              · simp only [hrlen, ↓reduceIte] at h
                                exact .multiCallDecl hf (ihEL _ _ _ havs) hlen (ihS _ _ _ hb)
                                  hrlen (ihS _ _ _ h)
                              · simp [hrlen] at h
                          | _ => simp [hb] at h
                    · simp [hlen] at h
        | ifSeq c t r =>
            simp only [evalGoStmtFuel] at h
            cases hc : evalGoExprFuel n P ρ c with
            | none => simp [hc] at h
            | some cv =>
                cases cv with
                | vBool b =>
                    cases b with
                    | false =>
                        simp only [hc] at h
                        exact .ifSeqFalse (ihE _ _ _ hc) (ihS _ _ _ h)
                    | true =>
                        simp only [hc] at h
                        cases ht : evalGoStmtFuel n P ρ t with
                        | none => simp [ht] at h
                        | some tout =>
                            cases tout with
                            | ret vs =>
                                simp only [ht, Option.some.injEq] at h; subst h
                                exact .ifSeqTrueRet (ihE _ _ _ hc) (ihS _ _ _ ht)
                            | panicked msg =>
                                simp only [ht, Option.some.injEq] at h; subst h
                                exact .ifSeqTruePanic (ihE _ _ _ hc) (ihS _ _ _ ht)
                            | fallthrough =>
                                simp only [ht] at h
                                exact .ifSeqTrueFall (ihE _ _ _ hc) (ihS _ _ _ ht) (ihS _ _ _ h)
                | _ => simp [hc] at h
        | ifElse c t e =>
            simp only [evalGoStmtFuel] at h
            cases hc : evalGoExprFuel n P ρ c with
            | none => simp [hc] at h
            | some cv =>
                cases cv with
                | vBool b =>
                    cases b with
                    | true => simp only [hc] at h; exact .ifElseTrue (ihE _ _ _ hc) (ihS _ _ _ h)
                    | false => simp only [hc] at h; exact .ifElseFalse (ihE _ _ _ hc) (ihS _ _ _ h)
                | _ => simp [hc] at h
        | typeAssert q m scrut s τs next =>
            simp only [evalGoStmtFuel] at h
            cases hs : evalGoExprFuel n P ρ scrut with
            | none => simp [hs] at h
            | some sv =>
                cases sv with
                | vIface iface iτs s' τs' fields =>
                    simp only [hs] at h
                    by_cases hmatch : s' = s ∧ τs' = τs
                    · rcases hmatch with ⟨rfl, rfl⟩
                      simp only [and_self, ↓reduceIte] at h
                      exact .typeAssertMatch (ihE _ _ _ hs) (ihS _ _ _ h)
                    · simp only [hmatch, ↓reduceIte] at h
                      refine .typeAssertFail (ihE _ _ _ hs) ?_ (ihS _ _ _ h)
                      intro _ _ _ heq
                      cases heq
                      exact hmatch ⟨rfl, rfl⟩
                | _ =>
                    simp only [hs] at h
                    refine .typeAssertFail (ihE _ _ _ hs) ?_ (ihS _ _ _ h)
                    intro _ _ _ heq
                    cases heq
        | blockSeq s1 s2 =>
            simp only [evalGoStmtFuel] at h
            cases h1 : evalGoStmtFuel n P ρ s1 with
            | none => simp [h1] at h
            | some o1 =>
                cases o1 with
                | ret vs =>
                    simp only [h1, Option.some.injEq] at h; subst h
                    exact .blockSeqRet (ihS _ _ _ h1)
                | panicked msg =>
                    simp only [h1, Option.some.injEq] at h; subst h
                    exact .blockSeqPanic (ihS _ _ _ h1)
                | fallthrough =>
                    simp only [h1] at h
                    exact .blockSeqFall (ihS _ _ _ h1) (ihS _ _ _ h)
        | panic msg => simp only [evalGoStmtFuel, Option.some.injEq] at h; subst h; exact .panic
        | skip => simp only [evalGoStmtFuel, Option.some.injEq] at h; subst h; exact .skip
      exact ⟨hE, hEL, hS⟩

/-- Soundness of `evalGoExprFuel` wrt `GoExprEval`. -/
theorem evalGoExprFuel_sound {fuel : ℕ} {P : GoProg} {ρ : GoEnv} {e : GoExpr} {v : GoVal}
    (h : evalGoExprFuel fuel P ρ e = some v) : GoExprEval P ρ e v :=
  (evalGoFuel_sound_all fuel P).1 ρ e v h

/-- Soundness of `evalGoStmtFuel` wrt `GoStmtEval`. -/
theorem evalGoStmtFuel_sound {fuel : ℕ} {P : GoProg} {ρ : GoEnv} {s : GoStmt} {out : GoOutcome}
    (h : evalGoStmtFuel fuel P ρ s = some out) : GoStmtEval P ρ s out :=
  (evalGoFuel_sound_all fuel P).2.2 ρ s out h

/-! ### Semantic API Lemmas -/

/-- `GoTy.subst` on a type variable looks it up in `θ`. -/
@[simp]
theorem GoTy.subst_tvar (θ : List (String × GoTy)) (name : String) :
    (GoTy.tvar name).subst θ = (θ.lookup name).getD (.tvar name) := rfl

/-- `GoTy.subst` on a struct type substitutes pointwise in its type arguments. -/
@[simp]
theorem GoTy.subst_tstruct (θ : List (String × GoTy)) (name : String) (args : List GoTy) :
    (GoTy.tstruct name args).subst θ = .tstruct name (GoTy.subst.substList θ args) := rfl

/-- `GoTy.subst` on an interface type substitutes pointwise in its type arguments. -/
@[simp]
theorem GoTy.subst_tiface (θ : List (String × GoTy)) (name : String) (args : List GoTy) :
    (GoTy.tiface name args).subst θ = .tiface name (GoTy.subst.substList θ args) := rfl

/-- `GoFunHead.substTy` applies `GoTy.subst` to parameter and return types. -/
@[simp]
theorem GoFunHead.substTy_mk (θ : List (String × GoTy)) (ps : List (String × GoTy))
    (rs : List GoTy) :
    GoFunHead.substTy θ ⟨ps, rs⟩ =
      ⟨ps.map (fun p ↦ (p.1, p.2.subst θ)), GoTy.subst.substList θ rs⟩ := rfl

/-- `GoStmt.ifDepth` of a `return` statement is `0`. -/
@[simp]
theorem GoStmt.ifDepth_ret (es : List GoExpr) : (GoStmt.ret es).ifDepth = 0 := rfl

/-- `GoStmt.ifDepth` of `skip` is `0`. -/
@[simp]
theorem GoStmt.ifDepth_skip : GoStmt.skip.ifDepth = 0 := rfl

/-- `GoStmt.ifDepth` of a sequential `if` adds `1` to the inner branch depth. -/
@[simp]
theorem GoStmt.ifDepth_ifSeq (c : GoExpr) (s1 s2 : GoStmt) :
    (GoStmt.ifSeq c s1 s2).ifDepth = max (1 + s1.ifDepth) s2.ifDepth := rfl

/-- `GoStmt.ifDepth` passes through a type assertion. -/
@[simp]
theorem GoStmt.ifDepth_typeAssert (q m : String) (e : GoExpr) (c : String) (τs : List GoTy)
    (k : GoStmt) : (GoStmt.typeAssert q m e c τs k).ifDepth = k.ifDepth := rfl

/-- `GoStmt.ifDepth` passes through a multi-return variable binding. -/
@[simp]
theorem GoStmt.ifDepth_multiCallDecl (xs : List String) (f : String) (τs : List GoTy)
    (args : List GoExpr) (k : GoStmt) :
    (GoStmt.multiCallDecl xs f τs args k).ifDepth = k.ifDepth := rfl

/-- `goBindVar` ignores the Go blank identifier `"_"`. -/
@[simp]
theorem goBindVar_blank (v : GoVal) (ρ : GoEnv) : goBindVar "_" v ρ = ρ := rfl

/-- `goBindVar` prepends `(x, v)` whenever `x ≠ "_"`. -/
theorem goBindVar_of_ne_blank {x : String} (hx : x ≠ "_") (v : GoVal) (ρ : GoEnv) :
    goBindVar x v ρ = (x, v) :: ρ := by
  have hbe : (x == "_") = false := beq_false_of_ne hx
  simp [goBindVar, hbe]

/-- `goBindVars` with an empty variable list leaves the environment unchanged. -/
@[simp]
theorem goBindVars_nil (vs : List GoVal) (ρ : GoEnv) : goBindVars [] vs ρ = ρ := rfl

/-- `goBindVars` with an empty value list leaves the environment unchanged. -/
@[simp]
theorem goBindVars_nil_right (xs : List String) (ρ : GoEnv) : goBindVars xs [] ρ = ρ := by
  cases xs <;> rfl

/-- `goBindVars` binds the head variable before recursing on the tail. -/
@[simp]
theorem goBindVars_cons (x : String) (xs : List String) (v : GoVal) (vs : List GoVal)
    (ρ : GoEnv) : goBindVars (x :: xs) (v :: vs) ρ = goBindVars xs vs (goBindVar x v ρ) := rfl

/-- `GoProg.lookupStruct` matches a struct type declaration with the same name. -/
@[simp]
theorem GoProg.lookupStruct_cons_match (n : String) (tps : List (String × GoConstraint))
    (fields : List (String × GoTy)) (ds : GoProg) :
    GoProg.lookupStruct (.typeDecl n tps (.structLit fields) :: ds) n =
      some (tps.map Prod.fst, fields) := by
  simp [GoProg.lookupStruct]

/-- `GoProg.lookupStruct` skips a struct declaration with a different name. -/
theorem GoProg.lookupStruct_cons_struct_ne {m n : String} (hmn : m ≠ n)
    (tps : List (String × GoConstraint)) (fields : List (String × GoTy)) (ds : GoProg) :
    GoProg.lookupStruct (.typeDecl m tps (.structLit fields) :: ds) n = ds.lookupStruct n := by
  simp [GoProg.lookupStruct, hmn]

/-- `GoProg.lookupStruct` skips an interface declaration. -/
@[simp]
theorem GoProg.lookupStruct_cons_iface (m : String) (tps : List (String × GoConstraint))
    (ds : GoProg) (n : String) :
    GoProg.lookupStruct (.typeDecl m tps .ifaceLit :: ds) n = ds.lookupStruct n := rfl

/-- `GoProg.lookupStruct` skips a function declaration. -/
@[simp]
theorem GoProg.lookupStruct_cons_func (m : String) (tps : List (String × GoConstraint))
    (h : GoFunHead) (b : GoStmt) (ds : GoProg) (n : String) :
    GoProg.lookupStruct (.funcDecl m tps h b :: ds) n = ds.lookupStruct n := rfl

/-- `GoProg.lookupFunc` matches a function declaration with the same name. -/
@[simp]
theorem GoProg.lookupFunc_cons_match (n : String) (tps : List (String × GoConstraint))
    (head : GoFunHead) (body : GoStmt) (ds : GoProg) :
    GoProg.lookupFunc (.funcDecl n tps head body :: ds) n =
      some (tps.map Prod.fst, head, body) := by
  simp [GoProg.lookupFunc]

/-- `GoProg.lookupFunc` skips a function declaration with a different name. -/
theorem GoProg.lookupFunc_cons_ne {m n : String} (hmn : m ≠ n)
    (tps : List (String × GoConstraint)) (head : GoFunHead) (body : GoStmt) (ds : GoProg) :
    GoProg.lookupFunc (.funcDecl m tps head body :: ds) n = ds.lookupFunc n := by
  simp [GoProg.lookupFunc, hmn]

/-- `GoProg.lookupFunc` skips a type declaration. -/
@[simp]
theorem GoProg.lookupFunc_cons_typeDecl (m : String) (tps : List (String × GoConstraint))
    (lit : GoTypeLit) (ds : GoProg) (n : String) :
    GoProg.lookupFunc (.typeDecl m tps lit :: ds) n = ds.lookupFunc n := rfl

/-- Go equality `vNil == vIface ...` evaluates to `some false`. -/
@[simp]
theorem GoVal.eqVal_vNil_vIface (i c : String) (iτ cτ : List GoTy) (fs : List GoVal) :
    GoVal.vNil.eqVal (.vIface i iτ c cτ fs) = some false := rfl

/-- Go equality between two interface values checks constructor, type args, and field list. -/
@[simp]
theorem GoVal.eqVal_vIface_vIface (i1 c1 i2 c2 : String) (iτ1 cτ1 iτ2 cτ2 : List GoTy)
    (fs1 fs2 : List GoVal) :
    (GoVal.vIface i1 iτ1 c1 cτ1 fs1).eqVal (.vIface i2 iτ2 c2 cτ2 fs2) =
      if c1 == c2 && cτ1 == cτ2 then GoVal.eqVal.eqValList fs1 fs2 else some false := rfl

/-- `fieldIndex` locates field `i` directly when all field names in `fields` are pairwise
distinct. -/
theorem fieldIndex_of_getElem_nodup {fields : List (String × GoTy)} {i : ℕ}
    (hnodup : (fields.map Prod.fst).Nodup) (hi : i < fields.length) :
    fieldIndex fields fields[i].1 = some i := by
  induction fields generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnot, hnodup_tl⟩
      cases i with
      | zero => simp [fieldIndex, List.findIdx?_cons]
      | succ j =>
          have hj : j < tl.length := by simp at hi; omega
          have hne : hd.1 ≠ tl[j].1 := by
            intro heq
            apply hnot
            rw [heq]
            exact List.mem_map.mpr ⟨tl[j], List.getElem_mem hj, rfl⟩
          have hbe : (hd.1 == tl[j].1) = false := beq_false_of_ne hne
          have hstep := ih hnodup_tl hj
          unfold fieldIndex at hstep ⊢
          simp only [List.getElem_cons_succ, List.findIdx?_cons, hbe, Bool.false_eq_true,
            ↓reduceIte, hstep, Option.map_some]

end

end Papers.arxiv_2310_02704
