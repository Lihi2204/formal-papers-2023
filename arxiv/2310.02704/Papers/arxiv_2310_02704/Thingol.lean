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

public import Mathlib.Data.List.Nodup

/-!
# The Intermediate Language Thingol

Formalizes the abstract syntax, fresh identifier allocation, pattern matching, and call-by-value
big-step operational semantics of Thingol from Section 2 and Section 4 of Terru Stübinger and
Lars Hupel, *Extending Isabelle/HOL's Code
Generator with support for the Go programming language* (`arXiv:2310.02704`).

## Main definitions

- `freshVar`, `freshVars`, `genFieldNames`: computable collision-free fresh variable and struct
  field name generators.
- `ThingolTy`, `ThingolPat`, `DictExpr`, `ThingolTerm`: types, nested constructor patterns,
  resolved type-class dictionary expressions, and terms of Thingol.
- `DatatypeDecl`, `ClassDecl`, `InstanceDecl`, `FunDecl`, `ThingolProg`: top-level Thingol
  declarations (algebraic datatypes, Haskell98 type classes with superclasses, ground and
  constrained instances, multi-clause functions, and top-level constants).
- `ThingolVal`, `matchPat`, `findMatchingBranch`, `findMatchingClause`: runtime values and
  pattern matching.
- `ThingolEval`, `ThingolApplyList`, `ThingolListEval`, `DictEval`, `DictListEval`: call-by-value
  big-step operational semantics of Thingol with polymorphic type instantiation and dictionary
  resolution.
- `evalThingolFuel`: computable fuel-bounded Thingol evaluator for concrete worked examples.

## Main results

- `freshVar_notMem`, `freshVar_injective`, `nodup_freshVars`, `nodup_genFieldNames`: freshness
  and pairwise distinctness guarantees for generated identifiers and struct field names.
- `ThingolTy.mkArrows_splitArrows`, `ThingolTerm.mkApps_splitApp`: type and application
  decomposition round-trips.
- `lookup_envErase`, `lookup_envEraseList`, `lookup_append`: association-list environment laws.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Computable Fresh Identifier Generation -/

/-- Computes the maximum string length across a list of identifiers. -/
@[expose]
def maxNameLen (xs : List String) : ℕ :=
  xs.foldl (fun acc s ↦ max acc s.length) 0

/-- Every string in `xs` has length at most `maxNameLen xs`. -/
theorem length_le_maxNameLen {xs : List String} {s : String} (h : s ∈ xs) :
    s.length ≤ maxNameLen xs := by
  have aux : ∀ (l : List String) (acc : ℕ),
      acc ≤ l.foldl (fun a x ↦ max a x.length) acc ∧
      ∀ x ∈ l, x.length ≤ l.foldl (fun a x ↦ max a x.length) acc := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨Nat.le_refl _, fun _ hx ↦ nomatch hx⟩
    | cons hd tl ih =>
      intro acc
      obtain ⟨hacc, htl⟩ := ih (max acc hd.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hacc, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) hacc
      · exact htl x hmem
  exact (aux xs 0).2 s h

/-- Generates a fresh identifier strictly longer than `base`, uniquely determined by `idx`. -/
@[expose]
def freshVar (base idx : ℕ) : String :=
  String.ofList (List.replicate (base + 1) '_' ++ List.replicate idx 'a')

/-- The length of `freshVar base idx` is `base + 1 + idx`. -/
@[simp]
theorem length_freshVar (base idx : ℕ) : (freshVar base idx).length = base + 1 + idx := by
  simp [freshVar]

/-- The length of `freshVar base idx` is strictly greater than `base`. -/
theorem base_lt_length_freshVar (base idx : ℕ) : base < (freshVar base idx).length := by
  rw [length_freshVar]
  omega

/-- Any `freshVar base idx` avoids every string of length at most `base`. -/
theorem freshVar_notMem {xs : List String} {base idx : ℕ} (hbase : maxNameLen xs ≤ base) :
    freshVar base idx ∉ xs := by
  intro hmem
  have h1 := length_le_maxNameLen hmem
  have h2 := base_lt_length_freshVar base idx
  omega

/-- For fixed `base`, `freshVar base` is injective in its index argument. -/
theorem freshVar_injective (base : ℕ) : Function.Injective (freshVar base) := by
  intro i j h
  have hlen := congrArg String.length h
  simp only [length_freshVar] at hlen
  omega

/-- Generates `n` pairwise distinct fresh identifiers starting at index `start`. -/
@[expose]
def freshVars (base start n : ℕ) : List String :=
  (List.range n).map (fun i ↦ freshVar base (start + i))

/-- `freshVars base start n` has length `n`. -/
@[simp]
theorem length_freshVars (base start n : ℕ) : (freshVars base start n).length = n := by
  simp [freshVars]

/-- All identifiers returned by `freshVars` are pairwise distinct. -/
theorem nodup_freshVars (base start n : ℕ) : (freshVars base start n).Nodup := by
  unfold freshVars
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h
  have hinj := freshVar_injective base h
  omega

/-- Every identifier returned by `freshVars` avoids any list whose strings have length `≤ base`. -/
theorem freshVars_notMem {xs : List String} {base start n : ℕ} (hbase : maxNameLen xs ≤ base)
    {x : String} (hx : x ∈ freshVars base start n) : x ∉ xs := by
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact freshVar_notMem hbase

/-- Generates Go-style distinct synthetic field names `A`, `Aa`, `Aaa`, ... (`§4.2`). -/
@[expose]
def genFieldNames (n : ℕ) : List String :=
  (List.range n).map (fun i ↦ String.ofList ('A' :: List.replicate i 'a'))

/-- `genFieldNames n` has length `n`. -/
@[simp]
theorem length_genFieldNames (n : ℕ) : (genFieldNames n).length = n := by
  simp [genFieldNames]

/-- All generated struct field names for a constructor are pairwise distinct (`§4.2`). -/
theorem nodup_genFieldNames (n : ℕ) : (genFieldNames n).Nodup := by
  unfold genFieldNames
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h
  have hlen := congrArg String.length h
  simp only [String.length_ofList, List.length_cons, List.length_replicate,
    Nat.add_right_cancel_iff] at hlen
  exact hlen

/-! ### Thingol Types, Declarations, Patterns, and Terms -/

/-- Types in Thingol: type variables, datatype constructor applications, and function arrows. -/
inductive ThingolTy where
  /-- Type variable `α`. -/
  | tvar (name : String)
  /-- Type constructor application `κ[τ₁, ..., τₖ]`. -/
  | tcon (name : String) (args : List ThingolTy)
  /-- Function arrow `τ₁ ⇒ τ₂`. -/
  | arrow (dom cod : ThingolTy)
  deriving Repr, Inhabited

/-- Structural equality on `ThingolTy` is decidable. -/
@[expose]
def ThingolTy.decEq : (a b : ThingolTy) → Decidable (a = b)
  | .tvar x, .tvar y =>
      if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .tcon n1 a1, .tcon n2 a2 =>
      if hn : n1 = n2 then
        match decEqList a1 a2 with
        | isTrue ha => isTrue (by rw [hn, ha])
        | isFalse ha => isFalse (by intro h'; cases h'; exact ha rfl)
      else isFalse (by intro h'; cases h'; exact hn rfl)
  | .arrow d1 c1, .arrow d2 c2 =>
      match decEq d1 d2, decEq c1 c2 with
      | isTrue hd, isTrue hc => isTrue (by rw [hd, hc])
      | isFalse hd, _ => isFalse (by intro h'; cases h'; exact hd rfl)
      | _, isFalse hc => isFalse (by intro h'; cases h'; exact hc rfl)
  | .tvar _, .tcon _ _ | .tvar _, .arrow _ _ | .tcon _ _, .tvar _ | .tcon _ _, .arrow _ _
  | .arrow _ _, .tvar _ | .arrow _ _, .tcon _ _ => isFalse (by intro h; cases h)
where
  /-- Decidable equality on lists of Thingol types. -/
  decEqList : (a b : List ThingolTy) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match decEq x y, decEqList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
        | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

instance : DecidableEq ThingolTy := ThingolTy.decEq

/-- Decomposes a curried function type `τ₁ ⇒ ... ⇒ τₘ ⇒ γ` into `([τ₁, ..., τₘ], γ)`. -/
@[expose]
def ThingolTy.splitArrows : ThingolTy → List ThingolTy × ThingolTy
  | .arrow dom cod =>
      let (args, ret) := cod.splitArrows
      (dom :: args, ret)
  | ty => ([], ty)

/-- Reconstructs a curried function type from argument types and return type. -/
@[expose]
def ThingolTy.mkArrows (args : List ThingolTy) (ret : ThingolTy) : ThingolTy :=
  args.foldr .arrow ret

/-- Round-trip property of `mkArrows` and `splitArrows`. -/
@[simp]
theorem ThingolTy.mkArrows_splitArrows : ∀ τ : ThingolTy,
    ThingolTy.mkArrows τ.splitArrows.1 τ.splitArrows.2 = τ
  | .tvar _ => rfl
  | .tcon _ _ => rfl
  | .arrow d c => by
      have ih := ThingolTy.mkArrows_splitArrows c
      simpa [ThingolTy.splitArrows, ThingolTy.mkArrows] using congrArg (ThingolTy.arrow d) ih

/-- Checks whether type variable `α` occurs anywhere in a Thingol type. -/
@[expose]
def ThingolTy.containsVar (α : String) : ThingolTy → Bool
  | .tvar name => name == α
  | .tcon _ args => containsVarList α args
  | .arrow dom cod => dom.containsVar α || cod.containsVar α
where
  /-- Checks whether type variable `α` occurs in any type of the list. -/
  containsVarList (α : String) : List ThingolTy → Bool
    | [] => false
    | t :: ts => t.containsVar α || containsVarList α ts

/-- Substitutes type variables in a Thingol type using association list `θ`. -/
@[expose]
def ThingolTy.subst (θ : List (String × ThingolTy)) : ThingolTy → ThingolTy
  | .tvar name => (θ.lookup name).getD (.tvar name)
  | .tcon name args => .tcon name (substList θ args)
  | .arrow dom cod => .arrow (dom.subst θ) (cod.subst θ)
where
  /-- Pointwise type-variable substitution on lists of Thingol types. -/
  substList (θ : List (String × ThingolTy)) : List ThingolTy → List ThingolTy
    | [] => []
    | t :: ts => t.subst θ :: substList θ ts

/-- Constructor declaration `f τ₁ ... τₖ` inside a Thingol datatype (`§4.2`). -/
@[ext]
structure CtorDecl where
  /-- Constructor name `f`. -/
  name : String
  /-- Argument types `τ₁, ..., τₖ`. -/
  argTys : List ThingolTy
  deriving Repr, DecidableEq

/-- Datatype declaration `datatype κ[ᾱ] = c₁ τ̄₁ | ... | cₘ τ̄ₘ` (`§2, §4.2`). -/
@[ext]
structure DatatypeDecl where
  /-- Datatype constructor name `κ`. -/
  name : String
  /-- Type parameter names `ᾱ`. -/
  tyParams : List String
  /-- Constructors of `κ`. -/
  ctors : List CtorDecl
  deriving Repr, DecidableEq

/-- Returns `true` iff a datatype has exactly one constructor (`main.tex:440-441`). -/
@[expose]
def DatatypeDecl.isSingleCtor (d : DatatypeDecl) : Bool :=
  d.ctors.length == 1

/-- Method signature declared inside a Thingol Haskell98 type class (`§2, §4.5`). -/
@[ext]
structure MethodSig where
  /-- Method name. -/
  name : String
  /-- Full Thingol type signature of the method. -/
  ty : ThingolTy
  /-- Uncurried arity in the generated Go dictionary struct (`0` for nullary constants). -/
  arity : ℕ
  deriving Repr, DecidableEq

/-- Haskell98 type class declaration `class C ⊆ [S₁, ..., Sₚ] where ...` (`§2, §4.5`). -/
@[ext]
structure ClassDecl where
  /-- Class name `C`. -/
  name : String
  /-- Single type variable parameter `α`. -/
  tyParam : String
  /-- Direct superclass names. -/
  supers : List String
  /-- Declared class methods. -/
  methods : List MethodSig
  deriving Repr, DecidableEq

/-- Patterns in Thingol case expressions and function clauses (`§4.3, main.tex:510-512`). -/
inductive ThingolPat where
  /-- Variable pattern `x`. -/
  | pvar (name : String)
  /-- Fully-saturated constructor pattern `f[τ̄] p₁ ... pₖ`. -/
  | pcon (ctor : String) (tyArgs : List ThingolTy) (subpats : List ThingolPat)
  deriving Repr, Inhabited

/-- Structural equality on `ThingolPat` is decidable. -/
@[expose]
def ThingolPat.decEq : (a b : ThingolPat) → Decidable (a = b)
  | .pvar x, .pvar y =>
      if h : x = y then isTrue (by rw [h]) else isFalse (by intro h'; cases h'; exact h rfl)
  | .pcon c1 t1 ps1, .pcon c2 t2 ps2 =>
      if hc : c1 = c2 then
        if ht : t1 = t2 then
          match decEqList ps1 ps2 with
          | isTrue hps => isTrue (by rw [hc, ht, hps])
          | isFalse hps => isFalse (by intro h'; cases h'; exact hps rfl)
        else isFalse (by intro h'; cases h'; exact ht rfl)
      else isFalse (by intro h'; cases h'; exact hc rfl)
  | .pvar _, .pcon _ _ _ | .pcon _ _ _, .pvar _ => isFalse (by intro h; cases h)
where
  /-- Decidable equality on lists of Thingol patterns. -/
  decEqList : (a b : List ThingolPat) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match decEq x y, decEqList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
        | isFalse hx, _ => isFalse (by intro h'; cases h'; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h'; cases h'; exact hxs rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

instance : DecidableEq ThingolPat := ThingolPat.decEq

/-- All variable names bound by a pattern, left-to-right. -/
@[expose]
def ThingolPat.vars : ThingolPat → List String
  | .pvar x => [x]
  | .pcon _ _ ps => varsList ps
where
  /-- Collects bound variable names across a list of patterns, left-to-right. -/
  varsList : List ThingolPat → List String
    | [] => []
    | p :: ps => p.vars ++ varsList ps

/-- A pattern is linear if every bound variable appears at most once. -/
def ThingolPat.IsLinear (p : ThingolPat) : Prop :=
  p.vars.Nodup

/-- Substitutes type variables inside a pattern's constructor type arguments. -/
@[expose]
def ThingolPat.substTy (θ : List (String × ThingolTy)) : ThingolPat → ThingolPat
  | .pvar x => .pvar x
  | .pcon c τs ps => .pcon c (ThingolTy.subst.substList θ τs) (substTyList θ ps)
where
  /-- Pointwise type-variable substitution across a list of patterns. -/
  substTyList (θ : List (String × ThingolTy)) : List ThingolPat → List ThingolPat
    | [] => []
    | p :: ps => p.substTy θ :: substTyList θ ps

/-- Counts the total number of constructor nodes in a pattern. -/
@[expose]
def ThingolPat.numCtors : ThingolPat → ℕ
  | .pvar _ => 0
  | .pcon _ _ ps => 1 + numCtorsList ps
where
  /-- Sums constructor node counts across a list of patterns. -/
  numCtorsList : List ThingolPat → ℕ
    | [] => 0
    | p :: ps => p.numCtors + numCtorsList ps

/-- Counts constructor nodes belonging to multi-constructor datatypes (`isSingle c = false`). -/
@[expose]
def ThingolPat.numMultiCtors (isSingle : String → Bool) : ThingolPat → ℕ
  | .pvar _ => 0
  | .pcon c _ ps => (if isSingle c then 0 else 1) + numMultiCtorsList isSingle ps
where
  /-- Sums multi-constructor node counts across a list of patterns. -/
  numMultiCtorsList (isSingle : String → Bool) : List ThingolPat → ℕ
    | [] => 0
    | p :: ps => p.numMultiCtors isSingle + numMultiCtorsList isSingle ps

/-- A resolved type-class dictionary expression in Thingol (`§4.5, main.tex:708-725`). -/
inductive DictExpr where
  /-- Dictionary parameter variable bound by an enclosing constrained function or instance. -/
  | dVar (name : String)
  /-- Superclass dictionary projection from class `cls` to superclass `superCls`. -/
  | dSuper (cls superCls : String) (inner : DictExpr)
  /-- Instance dictionary expression `instName[τ̄](d₁, ..., dᵣ)`. -/
  | dInst (instName : String) (tyArgs : List ThingolTy) (subDicts : List DictExpr)
  deriving Repr, BEq, Inhabited

/-- Substitutes type variables in a dictionary expression. -/
@[expose]
def DictExpr.substTy (θ : List (String × ThingolTy)) : DictExpr → DictExpr
  | .dVar x => .dVar x
  | .dSuper c s d => .dSuper c s (d.substTy θ)
  | .dInst i τs ds => .dInst i (ThingolTy.subst.substList θ τs) (substTyList θ ds)
where
  /-- Pointwise type-variable substitution on lists of dictionary expressions. -/
  substTyList (θ : List (String × ThingolTy)) : List DictExpr → List DictExpr
    | [] => []
    | d :: ds => d.substTy θ :: substTyList θ ds

/-- Free dictionary variable names in a dictionary expression. -/
@[expose]
def DictExpr.freeVars : DictExpr → List String
  | .dVar x => [x]
  | .dSuper _ _ d => d.freeVars
  | .dInst _ _ ds => freeVarsList ds
where
  /-- Collects free dictionary variable names across a list of dictionary expressions. -/
  freeVarsList : List DictExpr → List String
    | [] => []
    | d :: ds => d.freeVars ++ freeVarsList ds

/-- Terms of Thingol (`§2, §4.1, §4.3, §4.5`). -/
inductive ThingolTerm where
  /-- Local variable `x`. -/
  | var (name : String)
  /-- Top-level function or constant reference `f[τ̄](d̄)` with resolved dictionary arguments. -/
  | const (name : String) (tyArgs : List ThingolTy) (dicts : List DictExpr)
  /-- Data type constructor reference `c[τ̄]`. -/
  | con (name : String) (tyArgs : List ThingolTy)
  /-- Type-class method selection `m` on class `cls` with resolved dictionary `dict`. -/
  | classOp (cls method : String) (dict : DictExpr)
  /-- Typed lambda abstraction `λ (x :: τ). (body :: γ)` (`main.tex:378`). -/
  | lam (param : String) (paramTy retTy : ThingolTy) (body : ThingolTerm)
  /-- Curried application `fn arg`. -/
  | app (fn arg : ThingolTerm)
  /-- Case expression `case scrut :: scrutTy of branches` returning `retTy` (`main.tex:535`). -/
  | case_ (scrut : ThingolTerm) (scrutTy retTy : ThingolTy)
      (branches : List (ThingolPat × ThingolTerm))
  deriving Repr, BEq, Inhabited

/-- Decomposes a curried application `((h a₁) a₂) ... aₙ` into `(h, [a₁, ..., aₙ])` (`§4.1`). -/
@[expose]
def ThingolTerm.splitApp : ThingolTerm → ThingolTerm × List ThingolTerm
  | .app fn arg =>
      let (head, args) := fn.splitApp
      (head, args ++ [arg])
  | t => (t, [])

/-- Applies a head term to a list of arguments in left-associated curried form. -/
@[expose]
def ThingolTerm.mkApps (fn : ThingolTerm) (args : List ThingolTerm) : ThingolTerm :=
  args.foldl .app fn

/-- Reapplying `mkApps` to `splitApp t` recovers `t`. -/
@[simp]
theorem ThingolTerm.mkApps_splitApp : ∀ t : ThingolTerm,
    ThingolTerm.mkApps t.splitApp.1 t.splitApp.2 = t
  | .app fn arg => by
      have ih := ThingolTerm.mkApps_splitApp fn
      simp only [ThingolTerm.splitApp, ThingolTerm.mkApps, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact congrArg (fun x ↦ ThingolTerm.app x arg) ih
  | .var _ | .const _ _ _ | .con _ _ | .classOp _ _ _ | .lam _ _ _ _ | .case_ _ _ _ _ => rfl

/-- `mkApps` distributes over list append. -/
theorem ThingolTerm.mkApps_append (fn : ThingolTerm) (xs ys : List ThingolTerm) :
    ThingolTerm.mkApps fn (xs ++ ys) = ThingolTerm.mkApps (ThingolTerm.mkApps fn xs) ys := by
  simp [ThingolTerm.mkApps, List.foldl_append]

/-- Substitutes type variables in a Thingol term. -/
@[expose]
def ThingolTerm.substTy (θ : List (String × ThingolTy)) : ThingolTerm → ThingolTerm
  | .var x => .var x
  | .const f τs ds =>
      .const f (ThingolTy.subst.substList θ τs) (DictExpr.substTy.substTyList θ ds)
  | .con c τs => .con c (ThingolTy.subst.substList θ τs)
  | .classOp cls m d => .classOp cls m (d.substTy θ)
  | .lam x τ γ b => .lam x (τ.subst θ) (γ.subst θ) (b.substTy θ)
  | .app f a => .app (f.substTy θ) (a.substTy θ)
  | .case_ s τ γ brs => .case_ (s.substTy θ) (τ.subst θ) (γ.subst θ) (substTyBranches θ brs)
where
  /-- Pointwise type-variable substitution on case-expression branches. -/
  substTyBranches (θ : List (String × ThingolTy)) :
      List (ThingolPat × ThingolTerm) → List (ThingolPat × ThingolTerm)
    | [] => []
    | (p, b) :: rest => (p.substTy θ, b.substTy θ) :: substTyBranches θ rest

/-- Collects all free variable names (value and dictionary) occurring in a Thingol term. -/
@[expose]
def ThingolTerm.freeVars : ThingolTerm → List String
  | .var x => [x]
  | .const _ _ ds => DictExpr.freeVars.freeVarsList ds
  | .con _ _ => []
  | .classOp _ _ d => d.freeVars
  | .lam x _ _ b => b.freeVars.filter (· != x)
  | .app f a => f.freeVars ++ a.freeVars
  | .case_ s _ _ brs => s.freeVars ++ freeVarsBranches brs
where
  /-- Collects free variables across case-expression branches, filtering pattern-bound names. -/
  freeVarsBranches : List (ThingolPat × ThingolTerm) → List String
    | [] => []
    | (p, b) :: rest =>
        b.freeVars.filter (fun x ↦ !p.vars.contains x) ++ freeVarsBranches rest

/-- Collects all identifier names (free or bound) appearing in a Thingol term. -/
@[expose]
def ThingolTerm.allVars : ThingolTerm → List String
  | .var x => [x]
  | .const _ _ ds => DictExpr.freeVars.freeVarsList ds
  | .con _ _ => []
  | .classOp _ _ d => d.freeVars
  | .lam x _ _ b => x :: b.allVars
  | .app f a => f.allVars ++ a.allVars
  | .case_ s _ _ brs => s.allVars ++ allVarsBranches brs
where
  /-- Collects all identifier names (pattern-bound and body) across case branches. -/
  allVarsBranches : List (ThingolPat × ThingolTerm) → List String
    | [] => []
    | (p, b) :: rest => p.vars ++ b.allVars ++ allVarsBranches rest

/-- One defining equation `f p₁ ... pₘ = rhs` of a top-level Thingol function (`§4.4`). -/
@[ext]
structure FunClause where
  /-- Parameter patterns `p₁, ..., pₘ` (empty for top-level constants). -/
  pats : List ThingolPat
  /-- Right-hand side term. -/
  rhs : ThingolTerm
  deriving Repr, BEq

/-- Top-level function or constant declaration in Thingol (`§2, §4.4`). -/
@[ext]
structure FunDecl where
  /-- Function or constant name. -/
  name : String
  /-- Type parameters `ᾱ`. -/
  tyParams : List String
  /-- Resolved dictionary parameters `(dictVar, clsName, tyVar)`. -/
  dictParams : List (String × String × String)
  /-- Value parameter types `[τ₁, ..., τₘ]` (empty for top-level constants). -/
  paramTys : List ThingolTy
  /-- Return type `γ`. -/
  retTy : ThingolTy
  /-- Defining equations/clauses. -/
  clauses : List FunClause
  deriving Repr, BEq

/-- Method implementation inside a Thingol type-class instance (`§4.5`). -/
@[ext]
structure MethodImpl where
  /-- Method name matching `ClassDecl.methods`. -/
  name : String
  /-- Uncurried value parameters (empty for nullary methods like `Zero`). -/
  params : List (String × ThingolTy)
  /-- Return type. -/
  retTy : ThingolTy
  /-- Method body term. -/
  body : ThingolTerm
  deriving Repr, BEq

/-- Type-class instance declaration (ground or constrained) in Thingol (`§2, §4.5`). -/
@[ext]
structure InstanceDecl where
  /-- Generated instance identifier (e.g., `"Nat_monoid"`, `"List_semigroup"`). -/
  instName : String
  /-- Implemented class name. -/
  clsName : String
  /-- Polymorphic type parameters of the instance. -/
  tyParams : List String
  /-- Dictionary parameters for constrained instances `(dictVar, clsName, tyVar)`. -/
  dictParams : List (String × String × String)
  /-- Target type `κ[ᾱ]` of the instance. -/
  targetTy : ThingolTy
  /-- Superclass dictionary expressions paired with superclass names. -/
  superDicts : List (String × DictExpr)
  /-- Implementations of all class methods. -/
  methods : List MethodImpl
  deriving Repr, BEq

/-- A complete Thingol program consisting of datatypes, classes, instances, and functions (`§2`). -/
@[ext]
structure ThingolProg where
  /-- Declared algebraic datatypes. -/
  datatypes : List DatatypeDecl
  /-- Declared Haskell98 type classes. -/
  classes : List ClassDecl
  /-- Declared type-class instances. -/
  instances : List InstanceDecl
  /-- Declared top-level functions and constants. -/
  funs : List FunDecl
  deriving Repr, BEq

/-! ### Program Lookup Helpers and η-Expansion -/

/-- Looks up a datatype declaration by name. -/
@[expose]
def ThingolProg.lookupDatatype (P : ThingolProg) (name : String) : Option DatatypeDecl :=
  P.datatypes.find? (fun d ↦ d.name == name)

/-- Looks up a constructor together with its owning datatype declaration. -/
@[expose]
def ThingolProg.lookupCtor (P : ThingolProg) (ctor : String) :
    Option (DatatypeDecl × CtorDecl) :=
  P.datatypes.findSome? fun dt ↦
    (dt.ctors.find? (fun c ↦ c.name == ctor)).map (fun c ↦ (dt, c))

/-- Returns `true` iff `ctor` belongs to a single-constructor datatype (`main.tex:440-441`). -/
@[expose]
def ThingolProg.isSingleCtor (P : ThingolProg) (ctor : String) : Bool :=
  match P.lookupCtor ctor with
  | some (dt, _) => dt.isSingleCtor
  | none => false

/-- Looks up a type class declaration by name. -/
@[expose]
def ThingolProg.lookupClass (P : ThingolProg) (name : String) : Option ClassDecl :=
  P.classes.find? (fun c ↦ c.name == name)

/-- Looks up a method signature inside a declared type class. -/
@[expose]
def ThingolProg.lookupMethodSig (P : ThingolProg) (cls method : String) : Option MethodSig :=
  (P.lookupClass cls).bind (fun c ↦ c.methods.find? (fun m ↦ m.name == method))

/-- Looks up a type-class instance declaration by instance name. -/
@[expose]
def ThingolProg.lookupInstance (P : ThingolProg) (instName : String) : Option InstanceDecl :=
  P.instances.find? (fun i ↦ i.instName == instName)

/-- Looks up a top-level function or constant declaration by name. -/
@[expose]
def ThingolProg.lookupFun (P : ThingolProg) (name : String) : Option FunDecl :=
  P.funs.find? (fun f ↦ f.name == name)

/-- Computes the η-expanded lambda wrapper for an unsaturated head application (`§4.1`,
`main.tex:398`). Given `head` applied to `args` with `n < m` and remaining parameter types
`remTys`, wraps `mkApps head (args ++ [var y₁, ..., var yₖ])` in fresh nested lambdas. -/
@[expose]
def etaWrap (base : ℕ) (head : ThingolTerm) (args : List ThingolTerm)
    (remTys : List ThingolTy) (retTy : ThingolTy) : ThingolTerm :=
  let ys := freshVars base 0 remTys.length
  let fullApp := ThingolTerm.mkApps head (args ++ ys.map ThingolTerm.var)
  go fullApp retTy (ys.zip remTys)
where
  /-- Wraps `fullApp` in nested Thingol lambdas for the remaining typed parameters. -/
  go (fullApp : ThingolTerm) (retTy : ThingolTy) : List (String × ThingolTy) → ThingolTerm
    | [] => fullApp
    | (y, ty) :: rest =>
        .lam y ty (ThingolTy.mkArrows (rest.map Prod.snd) retTy) (go fullApp retTy rest)

/-! ### Runtime Values, Environment Operations, Substitution, and Pattern Matching -/

/-- Runtime values in Thingol call-by-value big-step evaluation. -/
inductive ThingolVal where
  /-- Data type constructor value `c[τ̄](v₁, ..., vₖ)`. -/
  | conVal (ctor : String) (tyArgs : List ThingolTy) (args : List ThingolVal)
  /-- Function closure `⟨λ (x :: τ). (body :: γ), ρ⟩`. -/
  | clos (param : String) (paramTy retTy : ThingolTy) (body : ThingolTerm)
      (env : List (String × ThingolVal))
  /-- Type-class dictionary value originating from instance `instName[τ̄](subDicts)`. -/
  | dictVal (instName cls : String) (tyArgs : List ThingolTy)
      (subDicts : List ThingolVal)
      (supers : List (String × ThingolVal))
      (methods : List (String × List (String × ThingolTy) × ThingolTy × ThingolTerm ×
        List (String × ThingolVal)))
  deriving Repr, Inhabited

/-- Evaluation environment mapping variable and dictionary names to Thingol values. -/
abbrev ThingolEnv := List (String × ThingolVal)

/-- Erases all bindings for key `x` from an association-list environment. -/
@[expose]
def envErase {α : Type*} (ρ : List (String × α)) (x : String) : List (String × α) :=
  ρ.filter (fun p ↦ p.1 != x)

/-- Erases all bindings whose key appears in `xs`. -/
@[expose]
def envEraseList {α : Type*} (ρ : List (String × α)) (xs : List String) : List (String × α) :=
  ρ.filter (fun p ↦ !xs.contains p.1)

/-- Lookup in `envErase ρ x` returns `none` at `x` and agrees with `ρ` elsewhere. -/
theorem lookup_envErase {α : Type*} (ρ : List (String × α)) (x y : String) :
    (envErase ρ x).lookup y = if y = x then none else ρ.lookup y := by
  induction ρ with
  | nil => simp [envErase]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hkx : k = x
      · subst hkx
        have hstep : envErase ((k, v) :: tl) k = envErase tl k := by
          simp [envErase]
        rw [hstep, ih]
        by_cases hyk : y = k
        · subst hyk; simp
        · have hbe : (y == k) = false := beq_false_of_ne hyk
          simp [List.lookup, hyk, hbe]
      · have hne : (k != x) = true := bne_iff_ne.mpr hkx
        have hstep : envErase ((k, v) :: tl) x = (k, v) :: envErase tl x := by
          simp [envErase, hne]
        rw [hstep]
        by_cases hyk : y = k
        · subst hyk
          have hyx : y ≠ x := hkx
          simp [List.lookup, hyx]
        · have hbe : (y == k) = false := beq_false_of_ne hyk
          simp only [List.lookup, hbe]
          exact ih

/-- Lookup in `envEraseList ρ xs` returns `none` for keys in `xs` and agrees with `ρ` elsewhere. -/
theorem lookup_envEraseList {α : Type*} (ρ : List (String × α)) (xs : List String) (y : String) :
    (envEraseList ρ xs).lookup y = if y ∈ xs then none else ρ.lookup y := by
  induction ρ with
  | nil => simp [envEraseList]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hkx : k ∈ xs
      · have hstep : envEraseList ((k, v) :: tl) xs = envEraseList tl xs := by
          simp [envEraseList, hkx]
        rw [hstep, ih]
        by_cases hyk : y = k
        · subst hyk; simp [hkx]
        · have hbe : (y == k) = false := beq_false_of_ne hyk
          simp [List.lookup, hbe]
      · have hstep : envEraseList ((k, v) :: tl) xs = (k, v) :: envEraseList tl xs := by
          simp [envEraseList, hkx]
        rw [hstep]
        by_cases hyk : y = k
        · subst hyk
          simp [List.lookup, hkx]
        · have hbe : (y == k) = false := beq_false_of_ne hyk
          simp only [List.lookup, hbe]
          exact ih

/-- Lookup in `ρ₁ ++ ρ₂` checks `ρ₁` first and falls back to `ρ₂`. -/
theorem lookup_append {α : Type*} (ρ₁ ρ₂ : List (String × α)) (x : String) :
    (ρ₁ ++ ρ₂).lookup x = (ρ₁.lookup x).or (ρ₂.lookup x) := by
  induction ρ₁ with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      by_cases hxk : x = k
      · subst hxk; simp [List.lookup]
      · have hbe : (x == k) = false := beq_false_of_ne hxk
        simp [List.lookup, hbe, ih]

/-- First-order data value predicate (built solely from datatype constructors). -/
inductive ThingolVal.IsDataVal : ThingolVal → Prop where
  /-- A constructor applied to first-order data values is a data value. -/
  | conVal (c : String) (τs : List ThingolTy) (vs : List ThingolVal)
      (hvs : ∀ v ∈ vs, v.IsDataVal) : ThingolVal.IsDataVal (.conVal c τs vs)

/-- Pattern matching of a Thingol pattern against a Thingol value, returning bound variables
in right-to-left prepend order (head = rightmost binding, matching sequential `:=`). -/
@[expose]
def matchPat : ThingolPat → ThingolVal → Option ThingolEnv
  | .pvar x, v => some [(x, v)]
  | .pcon c τs pats, .conVal c' τs' vals =>
      if c == c' && τs == τs' && pats.length == vals.length then
        matchPats pats vals
      else
        none
  | .pcon _ _ _, _ => none
where
  /-- Pointwise pattern matching on lists of Thingol patterns and values. -/
  matchPats : List ThingolPat → List ThingolVal → Option ThingolEnv
    | [], [] => some []
    | p :: ps, v :: vs =>
        (matchPat p v).bind fun b1 ↦
          (matchPats ps vs).map fun b2 ↦ b2 ++ b1
    | _, _ => none

/-- Selects the first matching branch `(p, rhs)` in a case expression together with its
pattern-match bindings. -/
@[expose]
def findMatchingBranch (branches : List (ThingolPat × ThingolTerm)) (v : ThingolVal) :
    Option (ThingolEnv × ThingolTerm) :=
  match branches with
  | [] => none
  | (p, b) :: rest =>
      match matchPat p v with
      | some σ => some (σ, b)
      | none => findMatchingBranch rest v

/-- Selects the first matching clause of a multi-clause top-level function after type
substitution `θ`. -/
@[expose]
def findMatchingClause (θ : List (String × ThingolTy)) (clauses : List FunClause)
    (vs : List ThingolVal) : Option (ThingolEnv × ThingolTerm) :=
  match clauses with
  | [] => none
  | cl :: rest =>
      match matchPat.matchPats (ThingolPat.substTy.substTyList θ cl.pats) vs with
      | some σ => some (σ, cl.rhs.substTy θ)
      | none => findMatchingClause θ rest vs

/-- Simultaneous substitution of dictionary variables in a `DictExpr`. -/
@[expose]
def DictExpr.substDict (dσ : List (String × DictExpr)) : DictExpr → DictExpr
  | .dVar x => (dσ.lookup x).getD (.dVar x)
  | .dSuper c s d => .dSuper c s (d.substDict dσ)
  | .dInst i τs ds => .dInst i τs (substDictList dσ ds)
where
  /-- Pointwise dictionary-variable substitution on lists of dictionary expressions. -/
  substDictList (dσ : List (String × DictExpr)) : List DictExpr → List DictExpr
    | [] => []
    | d :: ds => d.substDict dσ :: substDictList dσ ds

/-- Simultaneous substitution of value and dictionary variables in a `ThingolTerm`, respecting
lexical shadowing in `lam` and `case_` patterns. -/
@[expose]
def ThingolTerm.subst (σ : List (String × ThingolTerm)) (dσ : List (String × DictExpr)) :
    ThingolTerm → ThingolTerm
  | .var x => (σ.lookup x).getD (.var x)
  | .const f τs ds => .const f τs (DictExpr.substDict.substDictList dσ ds)
  | .con c τs => .con c τs
  | .classOp cls m d => .classOp cls m (d.substDict dσ)
  | .lam x τ γ b => .lam x τ γ (b.subst (envErase σ x) (envErase dσ x))
  | .app f a => .app (f.subst σ dσ) (a.subst σ dσ)
  | .case_ s τ γ brs => .case_ (s.subst σ dσ) τ γ (substBranches σ dσ brs)
where
  /-- Simultaneous term and dictionary substitution across case-expression branches. -/
  substBranches (σ : List (String × ThingolTerm)) (dσ : List (String × DictExpr)) :
      List (ThingolPat × ThingolTerm) → List (ThingolPat × ThingolTerm)
    | [] => []
    | (p, b) :: rest =>
        (p, b.subst (envEraseList σ p.vars) (envEraseList dσ p.vars)) :: substBranches σ dσ rest

mutual
  /-- Reconstructs the canonical `DictExpr` of a runtime `dictVal`. -/
  @[expose]
  def ThingolVal.toDictExpr : ThingolVal → Option DictExpr
    | .dictVal instName _ τs subDicts _ _ =>
        (ThingolVal.toDictExprList subDicts).map (DictExpr.dInst instName τs)
    | _ => none

  /-- Reconstructs canonical `DictExpr`s across a list of values. -/
  @[expose]
  def ThingolVal.toDictExprList : List ThingolVal → Option (List DictExpr)
    | [] => some []
    | v :: vs =>
        (v.toDictExpr).bind fun d ↦
          (ThingolVal.toDictExprList vs).map (d :: ·)

  /-- Converts a runtime `ThingolVal` to a syntactic `ThingolTerm`. -/
  @[expose]
  def ThingolVal.toTerm : ThingolVal → ThingolTerm
    | .conVal c τs vs => ThingolTerm.mkApps (.con c τs) (ThingolVal.toTermList vs)
    | .clos x τ γ body ρ =>
        .lam x τ γ (body.subst (envErase (envToTermSubst ρ) x) (envErase (envToDictSubst ρ) x))
    | .dictVal instName _ τs subDicts _ _ =>
        .const instName τs ((ThingolVal.toDictExprList subDicts).getD [])

  /-- Converts a list of runtime values to syntactic terms. -/
  @[expose]
  def ThingolVal.toTermList : List ThingolVal → List ThingolTerm
    | [] => []
    | v :: vs => v.toTerm :: ThingolVal.toTermList vs

  /-- Converts a Thingol environment to a term substitution list. -/
  @[expose]
  def envToTermSubst : ThingolEnv → List (String × ThingolTerm)
    | [] => []
    | (k, v) :: rest => (k, v.toTerm) :: envToTermSubst rest

  /-- Converts dictionary entries in a Thingol environment to a dictionary substitution list. -/
  @[expose]
  def envToDictSubst : ThingolEnv → List (String × DictExpr)
    | [] => []
    | (k, v) :: rest =>
        match v.toDictExpr with
        | some d => (k, d) :: envToDictSubst rest
        | none => envToDictSubst rest
end

/-! ### Call-by-Value Big-Step Operational Semantics of Thingol -/

mutual
  /-- Big-step evaluation `ThingolEval P ρ t v`: term `t` evaluates in environment `ρ` under
  program `P` to value `v`. -/
  inductive ThingolEval (P : ThingolProg) : ThingolEnv → ThingolTerm → ThingolVal → Prop where
    /-- Local variable lookup. -/
    | var {ρ x v} :
        ρ.lookup x = some v →
        ThingolEval P ρ (.var x) v
    /-- Lambda abstraction produces a lexical closure. -/
    | lam {ρ x τ γ body} :
        ThingolEval P ρ (.lam x τ γ body) (.clos x τ γ body ρ)
    /-- Saturated (`n = m`) or over-saturated (`n > m`) top-level function/constant call. -/
    | constApp {ρ t f τs ds args fd dvs vs σ rhs vFun v} :
        t.splitApp = (.const f τs ds, args) →
        P.lookupFun f = some fd →
        fd.paramTys.length ≤ args.length →
        DictListEval P ρ ds dvs →
        dvs.length = fd.dictParams.length →
        ThingolListEval P ρ (args.take fd.paramTys.length) vs →
        findMatchingClause (fd.tyParams.zip τs) fd.clauses vs = some (σ, rhs) →
        ThingolEval P (σ ++ (fd.dictParams.map Prod.fst).zip dvs) rhs vFun →
        ThingolApplyList P ρ vFun (args.drop fd.paramTys.length) v →
        ThingolEval P ρ t v
    /-- Unsaturated top-level function application (`n < m`) via η-expansion (`main.tex:398`). -/
    | constUnsat {ρ t f τs ds args fd v} :
        t.splitApp = (.const f τs ds, args) →
        P.lookupFun f = some fd →
        args.length < fd.paramTys.length →
        ThingolEval P ρ
          (etaWrap (maxNameLen t.allVars) (.const f τs ds) args
            ((ThingolTy.subst.substList (fd.tyParams.zip τs) fd.paramTys).drop args.length)
            (fd.retTy.subst (fd.tyParams.zip τs))) v →
        ThingolEval P ρ t v
    /-- Saturated datatype constructor application (`n = m`). -/
    | conApp {ρ t c τs args dt cd vs} :
        t.splitApp = (.con c τs, args) →
        P.lookupCtor c = some (dt, cd) →
        args.length = cd.argTys.length →
        ThingolListEval P ρ args vs →
        ThingolEval P ρ t (.conVal c τs vs)
    /-- Unsaturated datatype constructor application (`n < m`) via η-expansion. -/
    | conUnsat {ρ t c τs args dt cd v} :
        t.splitApp = (.con c τs, args) →
        P.lookupCtor c = some (dt, cd) →
        args.length < cd.argTys.length →
        ThingolEval P ρ
          (etaWrap (maxNameLen t.allVars) (.con c τs) args
            ((ThingolTy.subst.substList (dt.tyParams.zip τs) cd.argTys).drop args.length)
            (.tcon dt.name τs)) v →
        ThingolEval P ρ t v
    /-- Saturated or over-saturated class method invocation (`n ≥ arity`). -/
    | classOpApp {ρ t cls m d args ms instName tyArgs subDicts supers methods
        params retTy body mEnv vs vRes v} :
        t.splitApp = (.classOp cls m d, args) →
        P.lookupMethodSig cls m = some ms →
        ms.arity ≤ args.length →
        DictEval P ρ d (.dictVal instName cls tyArgs subDicts supers methods) →
        methods.lookup m = some (params, retTy, body, mEnv) →
        params.length = ms.arity →
        ThingolListEval P ρ (args.take ms.arity) vs →
        ThingolEval P ((params.map Prod.fst).zip vs ++ mEnv) body vRes →
        ThingolApplyList P ρ vRes (args.drop ms.arity) v →
        ThingolEval P ρ t v
    /-- Unsaturated class method invocation (`n < arity`) via η-expansion. -/
    | classOpUnsat {ρ t cls m d args ms v} :
        t.splitApp = (.classOp cls m d, args) →
        P.lookupMethodSig cls m = some ms →
        args.length < ms.arity →
        ThingolEval P ρ
          (etaWrap (maxNameLen t.allVars) (.classOp cls m d) args
            ((ms.ty.splitArrows.1.take ms.arity).drop args.length)
            (ThingolTy.mkArrows (ms.ty.splitArrows.1.drop ms.arity) ms.ty.splitArrows.2)) v →
        ThingolEval P ρ t v
    /-- General curried lambda application `t₁ t₂`. -/
    | lamApp {ρ t₁ t₂ x τ γ body ρClo v₂ v} :
        (match (ThingolTerm.app t₁ t₂).splitApp.1 with
         | .const _ _ _ | .con _ _ | .classOp _ _ _ => False
         | _ => True) →
        ThingolEval P ρ t₁ (.clos x τ γ body ρClo) →
        ThingolEval P ρ t₂ v₂ →
        ThingolEval P ((x, v₂) :: ρClo) body v →
        ThingolEval P ρ (.app t₁ t₂) v
    /-- Case expression evaluation. -/
    | case_ {ρ scrut τ γ branches vs σ body v} :
        ThingolEval P ρ scrut vs →
        findMatchingBranch branches vs = some (σ, body) →
        ThingolEval P (σ ++ ρ) body v →
        ThingolEval P ρ (.case_ scrut τ γ branches) v

  /-- Curried application of a function value to zero or more residual argument terms. -/
  inductive ThingolApplyList (P : ThingolProg) :
      ThingolEnv → ThingolVal → List ThingolTerm → ThingolVal → Prop where
    /-- Zero residual arguments leaves the value unchanged. -/
    | nil {ρ v} : ThingolApplyList P ρ v [] v
    /-- Applies a closure to the next argument term and continues with the rest. -/
    | cons {ρ x τ γ body ρClo a rest va vMid v} :
        ThingolEval P ρ a va →
        ThingolEval P ((x, va) :: ρClo) body vMid →
        ThingolApplyList P ρ vMid rest v →
        ThingolApplyList P ρ (.clos x τ γ body ρClo) (a :: rest) v

  /-- Left-to-right evaluation of a list of Thingol terms. -/
  inductive ThingolListEval (P : ThingolProg) :
      ThingolEnv → List ThingolTerm → List ThingolVal → Prop where
    /-- Empty list evaluates to `[]`. -/
    | nil {ρ} : ThingolListEval P ρ [] []
    /-- Evaluates head then tail. -/
    | cons {ρ t ts v vs} :
        ThingolEval P ρ t v →
        ThingolListEval P ρ ts vs →
        ThingolListEval P ρ (t :: ts) (v :: vs)

  /-- Evaluation of resolved type-class dictionary expressions (`§4.5`). -/
  inductive DictEval (P : ThingolProg) : ThingolEnv → DictExpr → ThingolVal → Prop where
    /-- Dictionary parameter variable lookup. -/
    | dVar {ρ x v} :
        ρ.lookup x = some v →
        DictEval P ρ (.dVar x) v
    /-- Superclass projection extracts the embedded superclass dictionary. -/
    | dSuper {ρ cls superCls inner instName tyArgs subDicts supers methods sv} :
        DictEval P ρ inner (.dictVal instName cls tyArgs subDicts supers methods) →
        supers.lookup superCls = some sv →
        DictEval P ρ (.dSuper cls superCls inner) sv
    /-- Instance dictionary construction. -/
    | dInst {ρ instName τs subDicts inst subVals superVals} :
        P.lookupInstance instName = some inst →
        DictListEval P ρ subDicts subVals →
        subVals.length = inst.dictParams.length →
        DictListEval P ((inst.dictParams.map Prod.fst).zip subVals)
          (inst.superDicts.map fun p ↦ p.2.substTy (inst.tyParams.zip τs)) superVals →
        DictEval P ρ (.dInst instName τs subDicts)
          (.dictVal instName inst.clsName τs subVals
            ((inst.superDicts.map Prod.fst).zip superVals)
            (inst.methods.map fun mi ↦
              (mi.name,
               mi.params.map (fun p ↦ (p.1, p.2.subst (inst.tyParams.zip τs))),
               mi.retTy.subst (inst.tyParams.zip τs),
               mi.body.substTy (inst.tyParams.zip τs),
               (inst.dictParams.map Prod.fst).zip subVals)))

  /-- Left-to-right evaluation of a list of dictionary expressions. -/
  inductive DictListEval (P : ThingolProg) :
      ThingolEnv → List DictExpr → List ThingolVal → Prop where
    /-- Empty list evaluates to `[]`. -/
    | nil {ρ} : DictListEval P ρ [] []
    /-- Evaluates head then tail. -/
    | cons {ρ d ds v vs} :
        DictEval P ρ d v →
        DictListEval P ρ ds vs →
        DictListEval P ρ (d :: ds) (v :: vs)
end

/-! ### Computable Fuel-Bounded Thingol Evaluator -/

mutual
  /-- Fuel-bounded computable Thingol evaluator for concrete worked examples. -/
  @[expose]
  def evalThingolFuel (fuel : ℕ) (P : ThingolProg) (ρ : ThingolEnv) (t : ThingolTerm) :
      Option ThingolVal :=
    match fuel with
    | 0 => none
    | n + 1 =>
        match t.splitApp with
        | (.const f τs ds, args) =>
            match P.lookupFun f with
            | none => none
            | some fd =>
                if fd.paramTys.length ≤ args.length then
                  match evalDictListFuel n P ρ ds with
                  | none => none
                  | some dvs =>
                      if dvs.length = fd.dictParams.length then
                        match evalThingolListFuel n P ρ (args.take fd.paramTys.length) with
                        | none => none
                        | some vs =>
                            match findMatchingClause (fd.tyParams.zip τs) fd.clauses vs with
                            | none => none
                            | some (σ, rhs) =>
                                match evalThingolFuel n P
                                    (σ ++ (fd.dictParams.map Prod.fst).zip dvs) rhs with
                                | none => none
                                | some vFun =>
                                    evalApplyListFuel n P ρ vFun (args.drop fd.paramTys.length)
                      else none
                else
                  let θ := fd.tyParams.zip τs
                  let remTys := (ThingolTy.subst.substList θ fd.paramTys).drop args.length
                  evalThingolFuel n P ρ
                    (etaWrap (maxNameLen t.allVars) (.const f τs ds) args remTys (fd.retTy.subst θ))
        | (.con c τs, args) =>
            match P.lookupCtor c with
            | none => none
            | some (dt, cd) =>
                if args.length = cd.argTys.length then
                  (evalThingolListFuel n P ρ args).map (.conVal c τs)
                else if args.length < cd.argTys.length then
                  let θ := dt.tyParams.zip τs
                  let remTys := (ThingolTy.subst.substList θ cd.argTys).drop args.length
                  evalThingolFuel n P ρ
                    (etaWrap (maxNameLen t.allVars) (.con c τs) args remTys (.tcon dt.name τs))
                else none
        | (.classOp cls m d, args) =>
            match P.lookupMethodSig cls m with
            | none => none
            | some ms =>
                if ms.arity ≤ args.length then
                  match evalDictFuel n P ρ d with
                  | some (.dictVal _ cls' _ _ _ methods) =>
                      if cls' = cls then
                        match methods.lookup m with
                        | some (params, _, body, mEnv) =>
                            if params.length = ms.arity then
                              match evalThingolListFuel n P ρ (args.take ms.arity) with
                              | none => none
                              | some vs =>
                                  match evalThingolFuel n P
                                      ((params.map Prod.fst).zip vs ++ mEnv) body with
                                  | none => none
                                  | some vRes =>
                                      evalApplyListFuel n P ρ vRes (args.drop ms.arity)
                            else none
                        | none => none
                      else none
                  | _ => none
                else
                  let (allArgs, ret) := ms.ty.splitArrows
                  evalThingolFuel n P ρ
                    (etaWrap (maxNameLen t.allVars) (.classOp cls m d) args
                      ((allArgs.take ms.arity).drop args.length)
                      (ThingolTy.mkArrows (allArgs.drop ms.arity) ret))
        | _ =>
            match t with
            | .var x => ρ.lookup x
            | .lam x τ γ body => some (.clos x τ γ body ρ)
            | .app t₁ t₂ =>
                match evalThingolFuel n P ρ t₁, evalThingolFuel n P ρ t₂ with
                | some (.clos x _ _ body ρClo), some v₂ =>
                    evalThingolFuel n P ((x, v₂) :: ρClo) body
                | _, _ => none
            | .case_ scrut _ _ branches =>
                match evalThingolFuel n P ρ scrut with
                | none => none
                | some vs =>
                    match findMatchingBranch branches vs with
                    | none => none
                    | some (σ, body) => evalThingolFuel n P (σ ++ ρ) body
            | _ => none

  /-- Fuel-bounded curried application evaluator. -/
  @[expose]
  def evalApplyListFuel (fuel : ℕ) (P : ThingolProg) (ρ : ThingolEnv) (vf : ThingolVal) :
      List ThingolTerm → Option ThingolVal
    | [] => some vf
    | a :: rest =>
        match fuel, vf with
        | n + 1, .clos x _ _ body ρClo =>
            match evalThingolFuel n P ρ a with
            | none => none
            | some va =>
                match evalThingolFuel n P ((x, va) :: ρClo) body with
                | none => none
                | some vMid => evalApplyListFuel n P ρ vMid rest
        | _, _ => none

  /-- Fuel-bounded list-of-terms evaluator. -/
  @[expose]
  def evalThingolListFuel (fuel : ℕ) (P : ThingolProg) (ρ : ThingolEnv) :
      List ThingolTerm → Option (List ThingolVal)
    | [] => some []
    | t :: ts =>
        match fuel with
        | 0 => none
        | n + 1 =>
            match evalThingolFuel n P ρ t, evalThingolListFuel n P ρ ts with
            | some v, some vs => some (v :: vs)
            | _, _ => none

  /-- Fuel-bounded dictionary expression evaluator. -/
  @[expose]
  def evalDictFuel (fuel : ℕ) (P : ThingolProg) (ρ : ThingolEnv) (d : DictExpr) :
      Option ThingolVal :=
    match fuel with
    | 0 => none
    | n + 1 =>
        match d with
        | .dVar x => ρ.lookup x
        | .dSuper cls superCls inner =>
            match evalDictFuel n P ρ inner with
            | some (.dictVal _ cls' _ _ supers _) =>
                if cls' = cls then supers.lookup superCls else none
            | _ => none
        | .dInst instName τs subDicts =>
            match P.lookupInstance instName with
            | none => none
            | some inst =>
                match evalDictListFuel n P ρ subDicts with
                | none => none
                | some subVals =>
                    if subVals.length = inst.dictParams.length then
                      let θ := inst.tyParams.zip τs
                      let dictEnv := (inst.dictParams.map Prod.fst).zip subVals
                      match evalDictListFuel n P dictEnv
                          (inst.superDicts.map fun p ↦ p.2.substTy θ) with
                      | none => none
                      | some superVals =>
                          some (.dictVal instName inst.clsName τs subVals
                            ((inst.superDicts.map Prod.fst).zip superVals)
                            (inst.methods.map fun mi ↦
                              (mi.name,
                               mi.params.map (fun p ↦ (p.1, p.2.subst θ)),
                               mi.retTy.subst θ,
                               mi.body.substTy θ,
                               dictEnv)))
                    else none

  /-- Fuel-bounded list-of-dictionaries evaluator. -/
  @[expose]
  def evalDictListFuel (fuel : ℕ) (P : ThingolProg) (ρ : ThingolEnv) :
      List DictExpr → Option (List ThingolVal)
    | [] => some []
    | d :: ds =>
        match fuel with
        | 0 => none
        | n + 1 =>
            match evalDictFuel n P ρ d, evalDictListFuel n P ρ ds with
            | some v, some vs => some (v :: vs)
            | _, _ => none
end

/-! ### Semantic API Lemmas -/

/-- `genFieldNames n` produces `"A"` followed by `i` copies of `'a'` at index `i`. -/
theorem getElem_genFieldNames (n i : ℕ) (hi : i < (genFieldNames n).length) :
    (genFieldNames n)[i] = String.ofList ('A' :: List.replicate i 'a') := by
  simp [genFieldNames]

/-- `genFieldNames n` maps `List.range n` to `"A" ++ replicate i 'a'`. -/
theorem genFieldNames_eq_map_range (n : ℕ) :
    genFieldNames n =
      (List.range n).map (fun i ↦ String.ofList ('A' :: List.replicate i 'a')) := by
  simp [genFieldNames]

/-- `ThingolTy.splitArrows` on a type variable returns `([], .tvar α)`. -/
@[simp]
theorem ThingolTy.splitArrows_tvar (α : String) :
    (ThingolTy.tvar α).splitArrows = ([], .tvar α) := rfl

/-- `ThingolTy.splitArrows` on a type constructor returns `([], .tcon κ args)`. -/
@[simp]
theorem ThingolTy.splitArrows_tcon (κ : String) (args : List ThingolTy) :
    (ThingolTy.tcon κ args).splitArrows = ([], .tcon κ args) := rfl

/-- `ThingolTy.splitArrows` on an arrow prepends the domain to the codomain's argument list. -/
@[simp]
theorem ThingolTy.splitArrows_arrow (dom cod : ThingolTy) :
    (ThingolTy.arrow dom cod).splitArrows = (dom :: cod.splitArrows.1, cod.splitArrows.2) := rfl

/-- A datatype with a single constructor satisfies `isSingleCtor = true`. -/
@[simp]
theorem DatatypeDecl.isSingleCtor_singleton (name : String) (tyParams : List String)
    (cd : CtorDecl) :
    ({ name := name, tyParams := tyParams, ctors := [cd] } : DatatypeDecl).isSingleCtor =
      true := rfl

/-- A datatype with at least two constructors satisfies `isSingleCtor = false`. -/
@[simp]
theorem DatatypeDecl.isSingleCtor_cons_cons (name : String) (tyParams : List String)
    (c₁ c₂ : CtorDecl) (rest : List CtorDecl) :
    DatatypeDecl.isSingleCtor
      { name := name, tyParams := tyParams, ctors := c₁ :: c₂ :: rest } = false := rfl

/-- Variables bound by a variable pattern. -/
@[simp]
theorem ThingolPat.vars_pvar (x : String) : (ThingolPat.pvar x).vars = [x] := rfl

/-- Variables bound by a constructor pattern. -/
@[simp]
theorem ThingolPat.vars_pcon (c : String) (τs : List ThingolTy) (ps : List ThingolPat) :
    (ThingolPat.pcon c τs ps).vars = ThingolPat.vars.varsList ps := rfl

/-- Variables bound by an empty pattern list. -/
@[simp]
theorem ThingolPat.varsList_nil : ThingolPat.vars.varsList [] = [] := rfl

/-- Variables bound by a cons pattern list. -/
@[simp]
theorem ThingolPat.varsList_cons (p : ThingolPat) (ps : List ThingolPat) :
    ThingolPat.vars.varsList (p :: ps) = p.vars ++ ThingolPat.vars.varsList ps := rfl

/-- Multi-constructor count of a variable pattern is `0`. -/
@[simp]
theorem ThingolPat.numMultiCtors_pvar (f : String → Bool) (x : String) :
    ThingolPat.numMultiCtors f (.pvar x) = 0 := rfl

/-- Multi-constructor count of a constructor pattern. -/
@[simp]
theorem ThingolPat.numMultiCtors_pcon (f : String → Bool) (c : String) (τs : List ThingolTy)
    (ps : List ThingolPat) :
    ThingolPat.numMultiCtors f (.pcon c τs ps) =
      (if f c then 0 else 1) + ThingolPat.numMultiCtors.numMultiCtorsList f ps := rfl

/-- `ThingolTerm.splitApp` on a variable. -/
@[simp]
theorem ThingolTerm.splitApp_var (x : String) : (ThingolTerm.var x).splitApp = (.var x, []) := rfl

/-- `ThingolTerm.splitApp` on a top-level constant reference. -/
@[simp]
theorem ThingolTerm.splitApp_const (f : String) (τs : List ThingolTy) (ds : List DictExpr) :
    (ThingolTerm.const f τs ds).splitApp = (.const f τs ds, []) := rfl

/-- `ThingolTerm.splitApp` on a datatype constructor reference. -/
@[simp]
theorem ThingolTerm.splitApp_con (c : String) (τs : List ThingolTy) :
    (ThingolTerm.con c τs).splitApp = (.con c τs, []) := rfl

/-- `ThingolTerm.splitApp` on a type-class operation reference. -/
@[simp]
theorem ThingolTerm.splitApp_classOp (cls m : String) (d : DictExpr) :
    (ThingolTerm.classOp cls m d).splitApp = (.classOp cls m d, []) := rfl

/-- `ThingolTerm.splitApp` on a lambda abstraction. -/
@[simp]
theorem ThingolTerm.splitApp_lam (x : String) (τ γ : ThingolTy) (b : ThingolTerm) :
    (ThingolTerm.lam x τ γ b).splitApp = (.lam x τ γ b, []) := rfl

/-- `ThingolTerm.splitApp` on a case expression. -/
@[simp]
theorem ThingolTerm.splitApp_case_ (s : ThingolTerm) (τ γ : ThingolTy)
    (brs : List (ThingolPat × ThingolTerm)) :
    (ThingolTerm.case_ s τ γ brs).splitApp = (.case_ s τ γ brs, []) := rfl

/-- `ThingolTerm.splitApp` on an application appends the argument to the spine. -/
@[simp]
theorem ThingolTerm.splitApp_app (f a : ThingolTerm) :
    (ThingolTerm.app f a).splitApp = (f.splitApp.1, f.splitApp.2 ++ [a]) := rfl

/-- `ThingolTerm.mkApps` with no arguments returns the head term. -/
@[simp]
theorem ThingolTerm.mkApps_nil (f : ThingolTerm) : ThingolTerm.mkApps f [] = f := rfl

/-- `ThingolTerm.mkApps` peels off the first argument into an application. -/
@[simp]
theorem ThingolTerm.mkApps_cons (f a : ThingolTerm) (as : List ThingolTerm) :
    ThingolTerm.mkApps f (a :: as) = ThingolTerm.mkApps (.app f a) as := rfl

/-- Term substitution leaves a datatype constructor unchanged. -/
@[simp]
theorem ThingolTerm.subst_con (σ : List (String × ThingolTerm)) (dσ : List (String × DictExpr))
    (c : String) (τs : List ThingolTy) :
    (ThingolTerm.con c τs).subst σ dσ = .con c τs := rfl

/-- `P.isSingleCtor c` equals `dt.isSingleCtor` when `P.lookupCtor c = some (dt, cd)`. -/
theorem ThingolProg.isSingleCtor_of_lookupCtor {P : ThingolProg} {c : String}
    {dt : DatatypeDecl} {cd : CtorDecl} (h : P.lookupCtor c = some (dt, cd)) :
    P.isSingleCtor c = dt.isSingleCtor := by
  simp [ThingolProg.isSingleCtor, h]

/-- `lookupDatatype` returns an element of `P.datatypes` with matching name. -/
theorem mem_of_lookupDatatype {P : ThingolProg} {κ : String} {dt : DatatypeDecl}
    (h : P.lookupDatatype κ = some dt) : dt ∈ P.datatypes ∧ dt.name = κ := by
  unfold ThingolProg.lookupDatatype at h
  have hmem := List.mem_of_find?_eq_some h
  have hbeq := List.find?_some h
  exact ⟨hmem, beq_iff_eq.mp hbeq⟩

/-- `lookupCtor` yields a datatype and constructor belonging to `P`. -/
theorem mem_of_lookupCtor {P : ThingolProg} {c : String} {dt : DatatypeDecl} {cd : CtorDecl}
    (h : P.lookupCtor c = some (dt, cd)) :
    dt ∈ P.datatypes ∧ cd ∈ dt.ctors ∧ cd.name = c := by
  unfold ThingolProg.lookupCtor at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨l₁, dt', l₂, hsplit, hsome, _⟩
  rw [Option.map_eq_some_iff] at hsome
  rcases hsome with ⟨cd', hfind, hpair⟩
  cases hpair
  have hdt_mem : dt ∈ P.datatypes := by rw [hsplit]; simp
  have hcd_mem := List.mem_of_find?_eq_some hfind
  have hcd_eq := List.find?_some hfind
  exact ⟨hdt_mem, hcd_mem, beq_iff_eq.mp hcd_eq⟩

end

end Papers.arxiv_2310_02704
