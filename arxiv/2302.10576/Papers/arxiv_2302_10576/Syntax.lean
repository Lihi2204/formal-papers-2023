module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, "Denotational Semantics and
   a Fast Interpreter for jq", arXiv:2302.10576, https://arxiv.org/abs/2302.10576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.Context
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Finset.Max

/-!
# Syntax, Values, and Capture-Avoiding Substitution for jq

This module formalizes Section 3.1 (Syntax) and Table 2 (Capture-Avoiding Substitution) of
Michael Färber, *Denotational Semantics and a Fast Interpreter for jq* (`arXiv:2302.10576`).

## Main definitions

- `Val`, `ValResult`: JSON-subset values (`true`, `false`, integers, arrays) and value results
  (`Val` or error `⊥`).
- `CartOp`: the 11 Cartesian binary operators from Table 1 (`=`, `≠`, `<`, `≤`, `>`, `≥`, `+`,
  `-`, `*`, `/`, `%`) and their value-level semantics `CartOp.eval`.
- `Filter`: abstract syntax of jq filters (`main.tex:444-452`).
- `FilterDef`, `DefEnv`, `ClosedEnv`: filter definitions `f(x₁; ...; xₙ) := g`.
- `Subst`, `Filter.subst`, `Filter.substParams`, `Filter.renameVar`: capture-avoiding
  substitution from Table 2 (`main.tex:560-590`).
- `HeadFilterCtx`: single-hole filter contexts of the nine head-summation shapes in the main
  lemma (`main.tex:666-685`), instantiating `Cslib.HasContext Filter`.
- `IsPathExpr`: syntactic characterization of the nine path expressions in Table 4.

## Main results

- `freshVar_notMem`: deterministic fresh variable generation avoids any finite variable set.
- `Filter.freeVars_subset_allVars`: every free variable of a filter occurs in `allVars`.
-/

public section

namespace Papers.arxiv_2302_10576

/-- Variable identifiers (`$x`). -/
public abbrev VarName := String

/-- Filter identifiers (`x`). -/
public abbrev FilterName := String

/-! ### Values and Value Results (`main.tex:485-490`, `508`, `536-539`) -/

/-- A jq value in the paper's subset of JSON: booleans, integers, or arrays of values
(`main.tex:486`). -/
public inductive Val : Type where
  /-- Boolean value (`true` or `false`). -/
  | bool (b : Bool)
  /-- Integer value (`n ∈ ℤ`). -/
  | int (n : ℤ)
  /-- Array value (`[v₁, ..., vₖ]`). -/
  | arr (vs : List Val)
  deriving Repr

namespace Val

mutual
/-- Boolean equality on `Val`. -/
@[expose] public def beq : Val → Val → Bool
  | .bool b₁, .bool b₂ => b₁ == b₂
  | .int n₁, .int n₂ => n₁ == n₂
  | .arr l₁, .arr l₂ => beqList l₁ l₂
  | _, _ => false

/-- Boolean equality on `List Val`. -/
@[expose] public def beqList : List Val → List Val → Bool
  | [], [] => true
  | v₁ :: t₁, v₂ :: t₂ => beq v₁ v₂ && beqList t₁ t₂
  | _, _ => false
end

mutual
/-- Correctness of `Val.beq` against propositional equality. -/
public theorem beq_eq_true_iff : ∀ v₁ v₂ : Val, beq v₁ v₂ = true ↔ v₁ = v₂
  | .bool b₁, .bool b₂ => by simp [beq]
  | .bool _, .int _ => by simp [beq]
  | .bool _, .arr _ => by simp [beq]
  | .int _, .bool _ => by simp [beq]
  | .int n₁, .int n₂ => by simp [beq]
  | .int _, .arr _ => by simp [beq]
  | .arr _, .bool _ => by simp [beq]
  | .arr _, .int _ => by simp [beq]
  | .arr l₁, .arr l₂ => by simpa [beq] using beqList_eq_true_iff l₁ l₂

/-- List counterpart of `Val.beq_eq_true_iff`. -/
public theorem beqList_eq_true_iff : ∀ l₁ l₂ : List Val, beqList l₁ l₂ = true ↔ l₁ = l₂
  | [], [] => by simp [beqList]
  | [], _ :: _ => by simp [beqList]
  | _ :: _, [] => by simp [beqList]
  | a :: t₁, b :: t₂ => by
    simp only [beqList, Bool.and_eq_true, List.cons.injEq]
    exact and_congr (beq_eq_true_iff a b) (beqList_eq_true_iff t₁ t₂)
end

public instance : DecidableEq Val := fun v₁ v₂ ↦
  if h : beq v₁ v₂ = true then
    isTrue ((beq_eq_true_iff v₁ v₂).mp h)
  else
    isFalse (fun heq ↦ h ((beq_eq_true_iff v₁ v₂).mpr heq))

mutual
/-- Canonical total comparison on `Val` following jq (`false < true < int < arr`, with standard
integer order and lexicographic array order). -/
@[expose] public def cmp : Val → Val → Ordering
  | .bool b₁, .bool b₂ => compare b₁ b₂
  | .bool _, .int _ => .lt
  | .bool _, .arr _ => .lt
  | .int _, .bool _ => .gt
  | .int n₁, .int n₂ => compare n₁ n₂
  | .int _, .arr _ => .lt
  | .arr _, .bool _ => .gt
  | .arr _, .int _ => .gt
  | .arr l₁, .arr l₂ => cmpList l₁ l₂

/-- Lexicographic comparison on `List Val`. -/
@[expose] public def cmpList : List Val → List Val → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: t₁, b :: t₂ =>
    match cmp a b with
    | .eq => cmpList t₁ t₂
    | ord => ord
end

/-- On integers, `Val.cmp` coincides with `compare` on `ℤ`. -/
@[simp] public theorem cmp_int (a b : ℤ) : cmp (.int a) (.int b) = compare a b := rfl

/-- On booleans, `Val.cmp` coincides with `compare` on `Bool`. -/
@[simp] public theorem cmp_bool (a b : Bool) : cmp (.bool a) (.bool b) = compare a b := rfl

end Val

/-- A value result: either a value (`ok v`) or an error (`err`, denoted `⊥` in `main.tex:508`). -/
public inductive ValResult : Type where
  /-- A successfully produced value. -/
  | ok (v : Val)
  /-- The runtime error `⊥`. -/
  | err
  deriving DecidableEq, Repr

/-- Array indexing helper `v[i]` (`main.tex:536-539`): returns the 0-based `i`-th element if
`v` is an array `[v₀, ..., v_{n-1}]` and `0 ≤ i < n`, and `⊥` otherwise. -/
@[expose] public def indexVal : ValResult → ValResult → ValResult
  | .ok (.arr vs), .ok (.int i) =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then
      .ok vs[i.toNat]
    else
      .err
  | _, _ => .err

/-- Indexing an error value yields `.err`. -/
@[simp] public theorem indexVal_err_left (i : ValResult) : indexVal .err i = .err := rfl

/-- Indexing with an error index yields `.err`. -/
@[simp] public theorem indexVal_err_right (v : ValResult) : indexVal v .err = .err := by
  cases v with
  | err => rfl
  | ok v => cases v <;> rfl

/-- Indexing an array by an integer returns the 0-based element when in bounds, else `.err`. -/
@[simp] public theorem indexVal_arr_int (vs : List Val) (i : ℤ) :
    indexVal (.ok (.arr vs)) (.ok (.int i)) =
      if h : 0 ≤ i ∧ i.toNat < vs.length then .ok vs[i.toNat] else .err := rfl

/-! ### Binary Operators (`tab:binops`, `main.tex:454-477`) -/

/-- The 11 Cartesian binary operators from Table 1 (`main.tex:470-471`). -/
public inductive CartOp : Type where
  /-- Equality (`=`). -/
  | eq
  /-- Inequality (`≠`). -/
  | ne
  /-- Strict less-than (`<`). -/
  | lt
  /-- Less-than-or-equal (`≤`). -/
  | le
  /-- Strict greater-than (`>`). -/
  | gt
  /-- Greater-than-or-equal (`≥`). -/
  | ge
  /-- Addition on integers or concatenation on arrays (`+`, `main.tex:1001`). -/
  | add
  /-- Integer subtraction (`-`). -/
  | sub
  /-- Integer multiplication (`*`). -/
  | mul
  /-- Integer division (`/`), returning `.err` on division by zero. -/
  | div
  /-- Integer remainder (`%`), returning `.err` on modulo zero. -/
  | mod
  deriving DecidableEq, Repr

namespace CartOp

/-- Value-level semantics of a Cartesian operator (`main.tex:632`): strict in `.err`, with
guarded division/remainder and array concatenation for `+`. -/
@[expose] public def eval (op : CartOp) : ValResult → ValResult → ValResult
  | .err, _ => .err
  | _, .err => .err
  | .ok v₁, .ok v₂ =>
    match op with
    | .eq => .ok (.bool (decide (v₁ = v₂)))
    | .ne => .ok (.bool (decide (v₁ ≠ v₂)))
    | .lt => .ok (.bool (Val.cmp v₁ v₂ == .lt))
    | .le => .ok (.bool (Val.cmp v₁ v₂ != .gt))
    | .gt => .ok (.bool (Val.cmp v₁ v₂ == .gt))
    | .ge => .ok (.bool (Val.cmp v₁ v₂ != .lt))
    | .add =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a + b))
      | .arr xs, .arr ys => .ok (.arr (xs ++ ys))
      | _, _ => .err
    | .sub =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a - b))
      | _, _ => .err
    | .mul =>
      match v₁, v₂ with
      | .int a, .int b => .ok (.int (a * b))
      | _, _ => .err
    | .div =>
      match v₁, v₂ with
      | .int a, .int b => if b = 0 then .err else .ok (.int (a / b))
      | _, _ => .err
    | .mod =>
      match v₁, v₂ with
      | .int a, .int b => if b = 0 then .err else .ok (.int (a % b))
      | _, _ => .err

/-- Strictness of `CartOp.eval` in its left operand. -/
@[simp] public theorem eval_err_left (op : CartOp) (y : ValResult) :
    op.eval .err y = .err := rfl

/-- Strictness of `CartOp.eval` in its right operand. -/
@[simp] public theorem eval_err_right (op : CartOp) (x : ValResult) :
    op.eval x .err = .err := by
  cases x <;> rfl

/-- Evaluation of `=`. -/
@[simp] public theorem eval_eq (v₁ v₂ : Val) :
    CartOp.eq.eval (.ok v₁) (.ok v₂) = .ok (.bool (decide (v₁ = v₂))) := rfl

/-- Evaluation of `≠`. -/
@[simp] public theorem eval_ne (v₁ v₂ : Val) :
    CartOp.ne.eval (.ok v₁) (.ok v₂) = .ok (.bool (decide (v₁ ≠ v₂))) := rfl

/-- Evaluation of `<`. -/
@[simp] public theorem eval_lt (v₁ v₂ : Val) :
    CartOp.lt.eval (.ok v₁) (.ok v₂) = .ok (.bool (Val.cmp v₁ v₂ == .lt)) := rfl

/-- Evaluation of `≤`. -/
@[simp] public theorem eval_le (v₁ v₂ : Val) :
    CartOp.le.eval (.ok v₁) (.ok v₂) = .ok (.bool (Val.cmp v₁ v₂ != .gt)) := rfl

/-- Evaluation of `>`. -/
@[simp] public theorem eval_gt (v₁ v₂ : Val) :
    CartOp.gt.eval (.ok v₁) (.ok v₂) = .ok (.bool (Val.cmp v₁ v₂ == .gt)) := rfl

/-- Evaluation of `≥`. -/
@[simp] public theorem eval_ge (v₁ v₂ : Val) :
    CartOp.ge.eval (.ok v₁) (.ok v₂) = .ok (.bool (Val.cmp v₁ v₂ != .lt)) := rfl

/-- Evaluation of integer `+`. -/
@[simp] public theorem eval_add_int (a b : ℤ) :
    CartOp.add.eval (.ok (.int a)) (.ok (.int b)) = .ok (.int (a + b)) := rfl

/-- Evaluation of array concatenation `+`. -/
@[simp] public theorem eval_add_arr (xs ys : List Val) :
    CartOp.add.eval (.ok (.arr xs)) (.ok (.arr ys)) = .ok (.arr (xs ++ ys)) := rfl

/-- Evaluation of integer `-`. -/
@[simp] public theorem eval_sub_int (a b : ℤ) :
    CartOp.sub.eval (.ok (.int a)) (.ok (.int b)) = .ok (.int (a - b)) := rfl

/-- Evaluation of integer `*`. -/
@[simp] public theorem eval_mul_int (a b : ℤ) :
    CartOp.mul.eval (.ok (.int a)) (.ok (.int b)) = .ok (.int (a * b)) := rfl

/-- Evaluation of integer `/`. -/
@[simp] public theorem eval_div_int (a b : ℤ) :
    CartOp.div.eval (.ok (.int a)) (.ok (.int b)) =
      if b = 0 then .err else .ok (.int (a / b)) := rfl

/-- Evaluation of integer `%`. -/
@[simp] public theorem eval_mod_int (a b : ℤ) :
    CartOp.mod.eval (.ok (.int a)) (.ok (.int b)) =
      if b = 0 then .err else .ok (.int (a % b)) := rfl

end CartOp

/-- The two fold operators (`main.tex:451-452`). -/
public inductive FoldKind : Type where
  /-- `reduce`: returns only final accumulated value(s). -/
  | reduce
  /-- `foreach`: yields intermediate accumulated values as well. -/
  | foreach
  deriving DecidableEq, Repr

/-! ### Filter Syntax (`main.tex:444-452`, `479-483`) -/

/-- Abstract syntax of jq filters (`main.tex:445-452`). -/
public inductive Filter : Type where
  /-- Empty filter (`empty`), emitting the empty stream `⟨⟩`. -/
  | empty
  /-- Integer literal (`n ∈ ℤ`). -/
  | int (n : ℤ)
  /-- Variable reference (`$x`). -/
  | var (x : VarName)
  /-- Identity filter (`.`). -/
  | id
  /-- Array element iterator (`.[]`). -/
  | iter
  /-- Dynamic array indexing (`.[f]`). -/
  | index (f : Filter)
  /-- Array construction (`[f]`). -/
  | arr (f : Filter)
  /-- Optional error suppression (`f?`). -/
  | tryOpt (f : Filter)
  /-- Filter composition (`f | g`). -/
  | pipe (f g : Filter)
  /-- Stream concatenation (`f, g`). -/
  | comma (f g : Filter)
  /-- Update filter (`f |= g`, written `f ⊨ g` in the paper). -/
  | update (f g : Filter)
  /-- Disjunction (`f or g`). -/
  | or (f g : Filter)
  /-- Conjunction (`f and g`). -/
  | and (f g : Filter)
  /-- Cartesian binary operator (`f ∘ g`). -/
  | cart (op : CartOp) (f g : Filter)
  /-- Conditional (`if c then t else e`). -/
  | ite (cond thenF elseF : Filter)
  /-- Filter call (`x` when `args = []`, or `x(f₁; ...; fₙ)`). -/
  | call (name : FilterName) (args : List Filter)
  /-- Variable binding (`f as $x | g`). -/
  | bind (f : Filter) (x : VarName) (g : Filter)
  /-- Fold (`reduce xs as $x (init; body)` or `foreach xs as $x (init; body)`). -/
  | fold (kind : FoldKind) (xs : Filter) (x : VarName) (init body : Filter)
  deriving Repr

/-- A filter definition `f(x₁; ...; xₙ) := body` (`main.tex:479-481`). -/
public structure FilterDef : Type where
  /-- Formal 0-ary filter parameters `x₁, ..., xₙ`. -/
  params : List FilterName
  /-- Defining filter body `g`. -/
  body : Filter
  deriving Repr

/-- An environment mapping filter names to optional definitions. -/
public abbrev DefEnv := FilterName → Option FilterDef

/-- The empty filter definition environment. -/
public def emptyDefEnv : DefEnv := fun _ ↦ none

/-! ### Free Variables, All Variables, and Fresh Variable Generation -/

mutual
/-- Free `$`-variables occurring in a filter. -/
@[expose] public def Filter.freeVars : Filter → Finset VarName
  | .empty | .int _ | .id | .iter => ∅
  | .var x => {x}
  | .index f | .arr f | .tryOpt f => f.freeVars
  | .pipe f g | .comma f g | .update f g | .or f g | .and f g | .cart _ f g =>
    f.freeVars ∪ g.freeVars
  | .ite c t e => c.freeVars ∪ t.freeVars ∪ e.freeVars
  | .call _ args => freeVarsList args
  | .bind f x g => f.freeVars ∪ (g.freeVars.erase x)
  | .fold _ xs x init body => xs.freeVars ∪ init.freeVars ∪ (body.freeVars.erase x)

/-- Free `$`-variables occurring in a list of argument filters. -/
@[expose] public def Filter.freeVarsList : List Filter → Finset VarName
  | [] => ∅
  | f :: fs => f.freeVars ∪ freeVarsList fs
end

mutual
/-- All `$`-variables (free or bound) occurring in a filter. -/
@[expose] public def Filter.allVars : Filter → Finset VarName
  | .empty | .int _ | .id | .iter => ∅
  | .var x => {x}
  | .index f | .arr f | .tryOpt f => f.allVars
  | .pipe f g | .comma f g | .update f g | .or f g | .and f g | .cart _ f g =>
    f.allVars ∪ g.allVars
  | .ite c t e => c.allVars ∪ t.allVars ∪ e.allVars
  | .call _ args => allVarsList args
  | .bind f x g => insert x (f.allVars ∪ g.allVars)
  | .fold _ xs x init body => insert x (xs.allVars ∪ init.allVars ∪ body.allVars)

/-- All `$`-variables occurring in a list of argument filters. -/
@[expose] public def Filter.allVarsList : List Filter → Finset VarName
  | [] => ∅
  | f :: fs => f.allVars ∪ allVarsList fs
end

/-- `freeVars` of a variable filter `$x`. -/
@[simp] public theorem Filter.freeVars_var (x : VarName) : (Filter.var x).freeVars = {x} := rfl

/-- `allVars` of `empty`. -/
@[simp] public theorem Filter.allVars_empty : Filter.empty.allVars = ∅ := rfl

/-- `allVars` of an integer literal. -/
@[simp] public theorem Filter.allVars_int (n : ℤ) : (Filter.int n).allVars = ∅ := rfl

/-- `allVars` of a variable `$x`. -/
@[simp] public theorem Filter.allVars_var (x : VarName) : (Filter.var x).allVars = {x} := rfl

/-- `allVars` of `.`. -/
@[simp] public theorem Filter.allVars_id : Filter.id.allVars = ∅ := rfl

/-- `allVars` of `.[]`. -/
@[simp] public theorem Filter.allVars_iter : Filter.iter.allVars = ∅ := rfl

/-- `allVars` of `.[f]`. -/
@[simp] public theorem Filter.allVars_index (f : Filter) : (Filter.index f).allVars = f.allVars :=
  rfl

/-- `allVars` of `[f]`. -/
@[simp] public theorem Filter.allVars_arr (f : Filter) : (Filter.arr f).allVars = f.allVars := rfl

/-- `allVars` of `f?`. -/
@[simp] public theorem Filter.allVars_tryOpt (f : Filter) :
    (Filter.tryOpt f).allVars = f.allVars := rfl

/-- `allVars` of `f | g`. -/
@[simp] public theorem Filter.allVars_pipe (f g : Filter) :
    (Filter.pipe f g).allVars = f.allVars ∪ g.allVars := rfl

/-- `allVars` of `f, g`. -/
@[simp] public theorem Filter.allVars_comma (f g : Filter) :
    (Filter.comma f g).allVars = f.allVars ∪ g.allVars := rfl

/-- `allVars` of `f |= g`. -/
@[simp] public theorem Filter.allVars_update (f g : Filter) :
    (Filter.update f g).allVars = f.allVars ∪ g.allVars := rfl

/-- `allVars` of `f or g`. -/
@[simp] public theorem Filter.allVars_or (f g : Filter) :
    (Filter.or f g).allVars = f.allVars ∪ g.allVars := rfl

/-- `allVars` of `f and g`. -/
@[simp] public theorem Filter.allVars_and (f g : Filter) :
    (Filter.and f g).allVars = f.allVars ∪ g.allVars := rfl

/-- `allVars` of `f ∘ g`. -/
@[simp] public theorem Filter.allVars_cart (op : CartOp) (f g : Filter) :
    (Filter.cart op f g).allVars = f.allVars ∪ g.allVars := rfl

/-- `allVars` of `if c then t else e`. -/
@[simp] public theorem Filter.allVars_ite (c t e : Filter) :
    (Filter.ite c t e).allVars = c.allVars ∪ t.allVars ∪ e.allVars := rfl

/-- `allVars` of a filter call. -/
@[simp] public theorem Filter.allVars_call (name : FilterName) (args : List Filter) :
    (Filter.call name args).allVars = Filter.allVarsList args := rfl

/-- `allVars` of `f as $x | g`. -/
@[simp] public theorem Filter.allVars_bind (f : Filter) (x : VarName) (g : Filter) :
    (Filter.bind f x g).allVars = insert x (f.allVars ∪ g.allVars) := rfl

/-- `allVars` of a fold. -/
@[simp] public theorem Filter.allVars_fold (kind : FoldKind) (xs : Filter) (x : VarName)
    (init body : Filter) :
    (Filter.fold kind xs x init body).allVars =
      insert x (xs.allVars ∪ init.allVars ∪ body.allVars) := rfl

/-- `allVarsList` on `[]`. -/
@[simp] public theorem Filter.allVarsList_nil : Filter.allVarsList [] = ∅ := rfl

/-- `allVarsList` on `f :: fs`. -/
@[simp] public theorem Filter.allVarsList_cons (f : Filter) (fs : List Filter) :
    Filter.allVarsList (f :: fs) = f.allVars ∪ Filter.allVarsList fs := rfl

/-- A filter definition environment is closed if no defined body contains free `$`-variables
(`main.tex:480-481`). -/
@[expose] public def ClosedEnv (env : DefEnv) : Prop :=
  ∀ name d, env name = some d → d.body.freeVars = ∅

/-- The empty environment is closed. -/
public theorem closedEnv_empty : ClosedEnv emptyDefEnv := by
  intro _ _ h; cases h

mutual
/-- Every free variable of a filter lies in `allVars`. -/
public theorem Filter.freeVars_subset_allVars : ∀ f : Filter, f.freeVars ⊆ f.allVars
  | .empty | .int _ | .id | .iter => Finset.Subset.refl _
  | .var _ => Finset.Subset.refl _
  | .index f | .arr f | .tryOpt f => f.freeVars_subset_allVars
  | .pipe f g | .comma f g | .update f g | .or f g | .and f g | .cart _ f g =>
    Finset.union_subset_union f.freeVars_subset_allVars g.freeVars_subset_allVars
  | .ite c t e =>
    Finset.union_subset_union
      (Finset.union_subset_union c.freeVars_subset_allVars t.freeVars_subset_allVars)
      e.freeVars_subset_allVars
  | .call _ args => freeVarsList_subset_allVarsList args
  | .bind f x g => by
    intro y hy
    simp only [freeVars, Finset.mem_union, Finset.mem_erase] at hy
    simp only [allVars, Finset.mem_insert, Finset.mem_union]
    rcases hy with hf | ⟨_, hg⟩
    · exact Or.inr (Or.inl (f.freeVars_subset_allVars hf))
    · exact Or.inr (Or.inr (g.freeVars_subset_allVars hg))
  | .fold _ xs x init body => by
    intro y hy
    simp only [freeVars, Finset.mem_union, Finset.mem_erase] at hy
    simp only [allVars, Finset.mem_insert, Finset.mem_union]
    rcases hy with (hxs | hinit) | ⟨_, hbody⟩
    · exact Or.inr (Or.inl (Or.inl (xs.freeVars_subset_allVars hxs)))
    · exact Or.inr (Or.inl (Or.inr (init.freeVars_subset_allVars hinit)))
    · exact Or.inr (Or.inr (body.freeVars_subset_allVars hbody))

/-- List counterpart of `Filter.freeVars_subset_allVars`. -/
public theorem Filter.freeVarsList_subset_allVarsList :
    ∀ fs : List Filter, freeVarsList fs ⊆ allVarsList fs
  | [] => Finset.Subset.refl _
  | f :: fs =>
    Finset.union_subset_union f.freeVars_subset_allVars (freeVarsList_subset_allVarsList fs)
end

/-- Deterministic fresh variable name guaranteed not to belong to `avoid`. -/
@[expose] public def freshVar (avoid : Finset VarName) : VarName :=
  String.ofList (List.replicate (avoid.sup String.length + 1) 'x')

/-- `freshVar avoid` is never in `avoid`. -/
public theorem freshVar_notMem (avoid : Finset VarName) : freshVar avoid ∉ avoid := by
  intro hmem
  have hle : (freshVar avoid).length ≤ avoid.sup String.length :=
    Finset.le_sup (f := String.length) hmem
  have hlen : (freshVar avoid).length = avoid.sup String.length + 1 := by
    simp [freshVar]
  omega

/-! ### Capture-Avoiding Substitution (`tab:substitution`, `main.tex:541-590`) -/

/-- A substitution `σ` mapping 0-ary filter parameters to filters and variables to variables,
carrying a finite set of variables `avoid` that fresh binders must avoid (`main.tex:560-590`). -/
public structure Subst : Type where
  /-- Mapping from formal 0-ary filter parameters to replacement filters. -/
  filterMap : FilterName → Option Filter
  /-- Mapping from variable names to renamed variable names. -/
  varMap : VarName → VarName
  /-- Set of variable names that newly generated fresh binders must avoid. -/
  avoid : Finset VarName

/-- Lookup helper for associating formal parameter names with argument filters. -/
@[expose] public def lookupParam : List FilterName → List Filter → FilterName → Option Filter
  | p :: ps, a :: as, name => if name = p then some a else lookupParam ps as name
  | _, _, _ => none

mutual
/-- Capture-avoiding substitution `σ φ` implementing Table 2 (`main.tex:560-590`). Every bound
variable `$x` in `f as $x | g` and `φ xs as $x (init; body)` is replaced by a fresh `$x'`
avoiding `σ.avoid`, `g.allVars`, and `g.allVars.image σ.varMap`. -/
@[expose] public def Filter.subst (σ : Subst) : Filter → Filter
  | .empty => .empty
  | .int n => .int n
  | .var x => .var (σ.varMap x)
  | .id => .id
  | .iter => .iter
  | .index f => .index (subst σ f)
  | .arr f => .arr (subst σ f)
  | .tryOpt f => .tryOpt (subst σ f)
  | .pipe f g => .pipe (subst σ f) (subst σ g)
  | .comma f g => .comma (subst σ f) (subst σ g)
  | .update f g => .update (subst σ f) (subst σ g)
  | .or f g => .or (subst σ f) (subst σ g)
  | .and f g => .and (subst σ f) (subst σ g)
  | .cart op f g => .cart op (subst σ f) (subst σ g)
  | .ite c t e => .ite (subst σ c) (subst σ t) (subst σ e)
  | .call name args =>
    match args with
    | [] => (σ.filterMap name).getD (.call name [])
    | _ :: _ => .call name (substList σ args)
  | .bind f x g =>
    let avoid' := σ.avoid ∪ g.allVars ∪ g.allVars.image σ.varMap
    let x' := freshVar avoid'
    let σ' : Subst := ⟨σ.filterMap, Function.update σ.varMap x x', insert x' avoid'⟩
    .bind (subst σ f) x' (subst σ' g)
  | .fold kind xs x init body =>
    let avoid' := σ.avoid ∪ body.allVars ∪ body.allVars.image σ.varMap
    let x' := freshVar avoid'
    let σ' : Subst := ⟨σ.filterMap, Function.update σ.varMap x x', insert x' avoid'⟩
    .fold kind (subst σ xs) x' (subst σ init) (subst σ' body)

/-- List counterpart of `Filter.subst`. -/
@[expose] public def Filter.substList (σ : Subst) : List Filter → List Filter
  | [] => []
  | f :: fs => subst σ f :: substList σ fs
end

/-- Substitution of formal filter parameters `φ[f₁/x₁, ..., fₙ/xₙ]` (`main.tex:542-549`). -/
@[expose] public def Filter.substParams (params : List FilterName) (args : List Filter)
    (φ : Filter) : Filter :=
  φ.subst ⟨lookupParam params args, fun x ↦ x, Filter.allVarsList args ∪ φ.allVars⟩

/-- Pure variable renaming `renameVars ρ avoid φ` (with empty filter map). -/
@[expose] public def Filter.renameVars (ρ : VarName → VarName) (avoid : Finset VarName)
    (φ : Filter) : Filter :=
  φ.subst ⟨fun _ ↦ none, ρ, avoid⟩

/-- Single-variable capture-avoiding renaming `φ[$x'/$x]` (used in Table 4, `main.tex:777`). -/
@[expose] public def Filter.renameVar (x x' : VarName) (φ : Filter) : Filter :=
  φ.renameVars (Function.update (fun y ↦ y) x x') ({x, x'} ∪ φ.allVars)

mutual
/-- Naive (non-capture-avoiding) filter-parameter substitution, formalized solely to contrast
with capture-avoiding `Filter.subst` in the Example at `main.tex:551-558`. -/
@[expose] public def Filter.substNaive (fm : FilterName → Option Filter) : Filter → Filter
  | .empty => .empty
  | .int n => .int n
  | .var x => .var x
  | .id => .id
  | .iter => .iter
  | .index f => .index (substNaive fm f)
  | .arr f => .arr (substNaive fm f)
  | .tryOpt f => .tryOpt (substNaive fm f)
  | .pipe f g => .pipe (substNaive fm f) (substNaive fm g)
  | .comma f g => .comma (substNaive fm f) (substNaive fm g)
  | .update f g => .update (substNaive fm f) (substNaive fm g)
  | .or f g => .or (substNaive fm f) (substNaive fm g)
  | .and f g => .and (substNaive fm f) (substNaive fm g)
  | .cart op f g => .cart op (substNaive fm f) (substNaive fm g)
  | .ite c t e => .ite (substNaive fm c) (substNaive fm t) (substNaive fm e)
  | .call name args =>
    match args with
    | [] => (fm name).getD (.call name [])
    | _ :: _ => .call name (substNaiveList fm args)
  | .bind f x g => .bind (substNaive fm f) x (substNaive fm g)
  | .fold kind xs x init body =>
    .fold kind (substNaive fm xs) x (substNaive fm init) (substNaive fm body)

/-- List counterpart of `Filter.substNaive`. -/
@[expose] public def Filter.substNaiveList (fm : FilterName → Option Filter) :
    List Filter → List Filter
  | [] => []
  | f :: fs => substNaive fm f :: substNaiveList fm fs
end

/-- `lookupParam` returns values belonging to `args`. -/
public theorem lookupParam_mem {ps : List FilterName} {as : List Filter} {name : FilterName}
    {a : Filter} (h : lookupParam ps as name = some a) : a ∈ as := by
  induction ps generalizing as with
  | nil => cases as <;> simp [lookupParam] at h
  | cons p ps ih =>
    cases as with
    | nil => simp [lookupParam] at h
    | cons b bs =>
      simp only [lookupParam] at h
      split_ifs at h with heq
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih h)

/-- Every free variable of an element `a ∈ fs` lies in `allVarsList fs`. -/
public theorem Filter.freeVars_subset_allVarsList_of_mem {a : Filter} {fs : List Filter}
    (ha : a ∈ fs) : a.freeVars ⊆ Filter.allVarsList fs := by
  induction fs with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact Finset.Subset.trans a.freeVars_subset_allVars Finset.subset_union_left
    · exact Finset.Subset.trans (ih hmem) Finset.subset_union_right

/-- `substList` maps `subst σ` over a list. -/
public theorem Filter.substList_eq_map (σ : Subst) (fs : List Filter) :
    Filter.substList σ fs = fs.map (Filter.subst σ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Filter.substList, ih]

/-- `lookupParam` on an empty parameter list. -/
@[simp] public theorem lookupParam_nil_left (as : List Filter) (name : FilterName) :
    lookupParam [] as name = none := rfl

/-- `lookupParam` on an empty argument list. -/
@[simp] public theorem lookupParam_nil_right (ps : List FilterName) (name : FilterName) :
    lookupParam ps [] name = none := by
  cases ps <;> rfl

/-- `lookupParam` on non-empty parameter and argument lists. -/
@[simp] public theorem lookupParam_cons (p : FilterName) (ps : List FilterName) (a : Filter)
    (as : List Filter) (name : FilterName) :
    lookupParam (p :: ps) (a :: as) name =
      if name = p then some a else lookupParam ps as name := rfl

/-- `Filter.subst` on `empty`. -/
@[simp] public theorem Filter.subst_empty (σ : Subst) : Filter.empty.subst σ = .empty := rfl

/-- `Filter.subst` on an integer literal. -/
@[simp] public theorem Filter.subst_int (σ : Subst) (n : ℤ) :
    (Filter.int n).subst σ = .int n := rfl

/-- `Filter.subst` on a variable `$x`. -/
@[simp] public theorem Filter.subst_var (σ : Subst) (x : VarName) :
    (Filter.var x).subst σ = .var (σ.varMap x) := rfl

/-- `Filter.subst` on `.`. -/
@[simp] public theorem Filter.subst_id (σ : Subst) : Filter.id.subst σ = .id := rfl

/-- `Filter.subst` on `.[]`. -/
@[simp] public theorem Filter.subst_iter (σ : Subst) : Filter.iter.subst σ = .iter := rfl

/-- `Filter.subst` on `.[f]`. -/
@[simp] public theorem Filter.subst_index (σ : Subst) (f : Filter) :
    (Filter.index f).subst σ = .index (f.subst σ) := rfl

/-- `Filter.subst` on `[f]`. -/
@[simp] public theorem Filter.subst_arr (σ : Subst) (f : Filter) :
    (Filter.arr f).subst σ = .arr (f.subst σ) := rfl

/-- `Filter.subst` on `f?`. -/
@[simp] public theorem Filter.subst_tryOpt (σ : Subst) (f : Filter) :
    (Filter.tryOpt f).subst σ = .tryOpt (f.subst σ) := rfl

/-- `Filter.subst` on `f | g`. -/
@[simp] public theorem Filter.subst_pipe (σ : Subst) (f g : Filter) :
    (Filter.pipe f g).subst σ = .pipe (f.subst σ) (g.subst σ) := rfl

/-- `Filter.subst` on `f, g`. -/
@[simp] public theorem Filter.subst_comma (σ : Subst) (f g : Filter) :
    (Filter.comma f g).subst σ = .comma (f.subst σ) (g.subst σ) := rfl

/-- `Filter.subst` on `f |= g`. -/
@[simp] public theorem Filter.subst_update (σ : Subst) (f g : Filter) :
    (Filter.update f g).subst σ = .update (f.subst σ) (g.subst σ) := rfl

/-- `Filter.subst` on `f or g`. -/
@[simp] public theorem Filter.subst_or (σ : Subst) (f g : Filter) :
    (Filter.or f g).subst σ = .or (f.subst σ) (g.subst σ) := rfl

/-- `Filter.subst` on `f and g`. -/
@[simp] public theorem Filter.subst_and (σ : Subst) (f g : Filter) :
    (Filter.and f g).subst σ = .and (f.subst σ) (g.subst σ) := rfl

/-- `Filter.subst` on `f ∘ g`. -/
@[simp] public theorem Filter.subst_cart (σ : Subst) (op : CartOp) (f g : Filter) :
    (Filter.cart op f g).subst σ = .cart op (f.subst σ) (g.subst σ) := rfl

/-- `Filter.subst` on `if c then t else e`. -/
@[simp] public theorem Filter.subst_ite (σ : Subst) (c t e : Filter) :
    (Filter.ite c t e).subst σ = .ite (c.subst σ) (t.subst σ) (e.subst σ) := rfl

/-- `Filter.subst` on a 0-ary filter call. -/
@[simp] public theorem Filter.subst_call_nil (σ : Subst) (name : FilterName) :
    (Filter.call name []).subst σ = (σ.filterMap name).getD (.call name []) := rfl

/-- `Filter.subst` on a non-0-ary filter call. -/
@[simp] public theorem Filter.subst_call_cons (σ : Subst) (name : FilterName) (a : Filter)
    (as : List Filter) :
    (Filter.call name (a :: as)).subst σ = .call name (Filter.substList σ (a :: as)) := rfl

/-- `Filter.substList` on `[]`. -/
@[simp] public theorem Filter.substList_nil (σ : Subst) : Filter.substList σ [] = [] := rfl

/-- `Filter.substList` on `f :: fs`. -/
@[simp] public theorem Filter.substList_cons (σ : Subst) (f : Filter) (fs : List Filter) :
    Filter.substList σ (f :: fs) = f.subst σ :: Filter.substList σ fs := rfl

/-- `Filter.subst` on `f as $x | g`. -/
public theorem Filter.subst_bind (σ : Subst) (f : Filter) (x : VarName) (g : Filter) :
    (Filter.bind f x g).subst σ =
      let avoid' := σ.avoid ∪ g.allVars ∪ g.allVars.image σ.varMap
      let x' := freshVar avoid'
      .bind (f.subst σ) x'
        (g.subst ⟨σ.filterMap, Function.update σ.varMap x x', insert x' avoid'⟩) := rfl

/-- `Filter.subst` on a fold. -/
public theorem Filter.subst_fold (σ : Subst) (kind : FoldKind) (xs : Filter) (x : VarName)
    (init body : Filter) :
    (Filter.fold kind xs x init body).subst σ =
      let avoid' := σ.avoid ∪ body.allVars ∪ body.allVars.image σ.varMap
      let x' := freshVar avoid'
      .fold kind (xs.subst σ) x' (init.subst σ)
        (body.subst ⟨σ.filterMap, Function.update σ.varMap x x', insert x' avoid'⟩) := rfl

/-- Express `Filter.substParams` as an application of `Filter.subst`. -/
public theorem Filter.substParams_eq_subst (params : List FilterName) (args : List Filter)
    (φ : Filter) :
    φ.substParams params args =
      φ.subst ⟨lookupParam params args, fun x ↦ x, Filter.allVarsList args ∪ φ.allVars⟩ := rfl

/-- Express `Filter.renameVars` as an application of `Filter.subst`. -/
public theorem Filter.renameVars_eq_subst (ρ : VarName → VarName) (avoid : Finset VarName)
    (φ : Filter) :
    φ.renameVars ρ avoid = φ.subst ⟨fun _ ↦ none, ρ, avoid⟩ := rfl

/-- `Filter.substNaive` on an integer literal. -/
@[simp] public theorem Filter.substNaive_int (fm : FilterName → Option Filter) (n : ℤ) :
    (Filter.int n).substNaive fm = .int n := rfl

/-- `Filter.substNaive` on a 0-ary filter call. -/
@[simp] public theorem Filter.substNaive_call_nil (fm : FilterName → Option Filter)
    (name : FilterName) :
    (Filter.call name []).substNaive fm = (fm name).getD (.call name []) := rfl

/-- `Filter.substNaive` on `f as $x | g` (without binder renaming). -/
@[simp] public theorem Filter.substNaive_bind (fm : FilterName → Option Filter) (f : Filter)
    (x : VarName) (g : Filter) :
    (Filter.bind f x g).substNaive fm = .bind (f.substNaive fm) x (g.substNaive fm) := rfl

/-! ### Single-Hole Contexts for the Main Lemma (`main.tex:666-685`) and Path Expressions -/

/-- The nine single-hole filter contexts `φ(□)` whose evaluation semantics have the leading
summation shape `∑_{x ∈ f|^c_v} ...`, enumerated in the proof of the Lemma (`main.tex:671-675`). -/
public inductive HeadFilterCtx : Type where
  /-- `□ | g` -/
  | pipe (g : Filter)
  /-- `□ as $y | g` -/
  | bind (y : VarName) (g : Filter)
  /-- `□ ∘ g` -/
  | cart (op : CartOp) (g : Filter)
  /-- `□?` -/
  | tryOpt
  /-- `□ and g` -/
  | and (g : Filter)
  /-- `□ or g` -/
  | or (g : Filter)
  /-- `if □ then g else h` -/
  | ite (g h : Filter)
  /-- `.[□]` -/
  | index
  /-- `φ xs as $y (□; g)` -/
  | fold (kind : FoldKind) (xs : Filter) (y : VarName) (g : Filter)
  deriving Repr

namespace HeadFilterCtx

/-- Plug filter `f` into the hole of a `HeadFilterCtx`. -/
@[expose] public def fill : HeadFilterCtx → Filter → Filter
  | .pipe g, f => .pipe f g
  | .bind y g, f => .bind f y g
  | .cart op g, f => .cart op f g
  | .tryOpt, f => .tryOpt f
  | .and g, f => .and f g
  | .or g, f => .or f g
  | .ite g h, f => .ite f g h
  | .index, f => .index f
  | .fold kind xs y g, f => .fold kind xs y f g

/-- Free variables of the surrounding subfilters in a `HeadFilterCtx` (respecting binders in
`bind` and `fold`). A variable `$x` is capture-free for `φ(□)` iff `x ∉ φ.freeVars`. -/
@[expose] public def freeVars : HeadFilterCtx → Finset VarName
  | .pipe g => g.freeVars
  | .bind y g => g.freeVars.erase y
  | .cart _ g => g.freeVars
  | .tryOpt => ∅
  | .and g => g.freeVars
  | .or g => g.freeVars
  | .ite g h => g.freeVars ∪ h.freeVars
  | .index => ∅
  | .fold _ xs y g => xs.freeVars ∪ (g.freeVars.erase y)

/-- Plugging into `□ | g`. -/
@[simp] public theorem fill_pipe (g f : Filter) : (pipe g).fill f = .pipe f g := rfl
/-- Plugging into `□ as $y | g`. -/
@[simp] public theorem fill_bind (y : VarName) (g f : Filter) :
    (bind y g).fill f = .bind f y g := rfl
/-- Plugging into `□ ∘ g`. -/
@[simp] public theorem fill_cart (op : CartOp) (g f : Filter) :
    (cart op g).fill f = .cart op f g := rfl
/-- Plugging into `□?`. -/
@[simp] public theorem fill_tryOpt (f : Filter) : tryOpt.fill f = .tryOpt f := rfl
/-- Plugging into `□ and g`. -/
@[simp] public theorem fill_and (g f : Filter) : (and g).fill f = .and f g := rfl
/-- Plugging into `□ or g`. -/
@[simp] public theorem fill_or (g f : Filter) : (or g).fill f = .or f g := rfl
/-- Plugging into `if □ then g else h`. -/
@[simp] public theorem fill_ite (g h f : Filter) : (ite g h).fill f = .ite f g h := rfl
/-- Plugging into `.[□]`. -/
@[simp] public theorem fill_index (f : Filter) : index.fill f = .index f := rfl
/-- Plugging into `φ xs as $y (□; g)`. -/
@[simp] public theorem fill_fold (kind : FoldKind) (xs : Filter) (y : VarName) (g f : Filter) :
    (fold kind xs y g).fill f = .fold kind xs y f g := rfl

/-- Free variables of `□ | g`. -/
@[simp] public theorem freeVars_pipe (g : Filter) : (pipe g).freeVars = g.freeVars := rfl
/-- Free variables of `□ as $y | g`. -/
@[simp] public theorem freeVars_bind (y : VarName) (g : Filter) :
    (bind y g).freeVars = g.freeVars.erase y := rfl
/-- Free variables of `□ ∘ g`. -/
@[simp] public theorem freeVars_cart (op : CartOp) (g : Filter) :
    (cart op g).freeVars = g.freeVars := rfl
/-- Free variables of `□?`. -/
@[simp] public theorem freeVars_tryOpt : tryOpt.freeVars = ∅ := rfl
/-- Free variables of `□ and g`. -/
@[simp] public theorem freeVars_and (g : Filter) : (and g).freeVars = g.freeVars := rfl
/-- Free variables of `□ or g`. -/
@[simp] public theorem freeVars_or (g : Filter) : (or g).freeVars = g.freeVars := rfl
/-- Free variables of `if □ then g else h`. -/
@[simp] public theorem freeVars_ite (g h : Filter) :
    (ite g h).freeVars = g.freeVars ∪ h.freeVars := rfl
/-- Free variables of `.[□]`. -/
@[simp] public theorem freeVars_index : index.freeVars = ∅ := rfl
/-- Free variables of `φ xs as $y (□; g)`. -/
@[simp] public theorem freeVars_fold (kind : FoldKind) (xs : Filter) (y : VarName) (g : Filter) :
    (fold kind xs y g).freeVars = xs.freeVars ∪ (g.freeVars.erase y) := rfl

end HeadFilterCtx

public instance : Cslib.HasContext Filter where
  Context := HeadFilterCtx
  fill := HeadFilterCtx.fill

/-- Plugging a filter via `Cslib.HasHContext.fill` agrees with `HeadFilterCtx.fill`. -/
@[simp] public theorem HeadFilterCtx.hasHContext_fill (φ : HeadFilterCtx) (f : Filter) :
    Cslib.HasHContext.fill (α := Filter) (β := Filter) φ f = φ.fill f := rfl

/-- Syntactic predicate characterizing the nine path-expression forms accepted on the left-hand
side of updates `μ |= σ` in Table 4 (`main.tex:760-788`). -/
public inductive IsPathExpr : Filter → Prop where
  | empty : IsPathExpr .empty
  | id : IsPathExpr .id
  | pipe {f g : Filter} : IsPathExpr f → IsPathExpr g → IsPathExpr (.pipe f g)
  | comma {f g : Filter} : IsPathExpr f → IsPathExpr g → IsPathExpr (.comma f g)
  | bind {f : Filter} {x : VarName} {g : Filter} : IsPathExpr g → IsPathExpr (.bind f x g)
  | ite {c t e : Filter} : IsPathExpr t → IsPathExpr e → IsPathExpr (.ite c t e)
  | index (f : Filter) : IsPathExpr (.index f)
  | iter : IsPathExpr .iter
  | call (name : FilterName) (args : List Filter) : IsPathExpr (.call name args)

end Papers.arxiv_2302_10576
