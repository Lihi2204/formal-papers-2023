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

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2302_10576.Updates

/-!
# Formalized Examples, Standard Filters, Factorial, and Infinite Fibonacci Stream

This module formalizes all filter examples and derived standard library filters from Sections 1,
2, and 3.2 of Michael Färber, *Denotational Semantics and a Fast Interpreter for jq*
(`arXiv:2302.10576`):

## Main definitions

- `trueFilter`, `falseFilter`: Boolean filter encodings `0 = 0` and `0 ≠ 0` (`main.tex:483`).
- `addFilter`, `lengthFilter`, `avgFilter`, `cumSumFilter`: `reduce`/`foreach` standard filters
  (`main.tex:383-393`).
- `recurseDef`, `lastDef`, `stdEnv`: closed environment defining `recurse(f)` and `last(f)`
  (`main.tex:319-344`).
- `facUpdateFilter`, `facTraceFilter`, `facFilter`: Example `ex:fac` (`main.tex:324-344`).
- `fibStepFilter`, `fibFilter`: infinite Fibonacci stream generator (`main.tex:218`).
- `containsDef`, `insideDef`, `containsEnv`: Example "Variables Are Necessary"
  (`main.tex:366-372`).

## Main results

- `evalDenot_addFilter`, `evalDenot_lengthFilter`, `evalDenot_avgFilter`,
  `evalDenot_cumSumFilter`: universal correctness theorems for `add`, `length`, `add / length`,
  and cumulative sums over arbitrary lists.
- `example_fac_trace_4`, `example_fac_4`, `example_fac_correct`: exact trace on `4` and
  universal factorial correctness `∀ n : ℕ, fac(n) = ⟨n!⟩` (`ex:fac`, `main.tex:324-344`).
- `example_fib_get?`, `example_fib_infinite`: exact `k`-th output `Nat.fib k` for every `k : ℕ`
  and proof of non-termination (`¬ finished`) for `[0, 1] | recurse([.[1], add]) | .[0]`
  (`main.tex:218`).
- `example_inside`: `inside(xs)` variable-passing example (`main.tex:366-372`).
- `example_capture_avoiding_vs_naive`: `0 as $x | f($x)` with `f(g) := 1 as $x | g` evaluates
  to `⟨0⟩` under capture-avoiding substitution vs. `⟨1⟩` under naive substitution
  (`main.tex:551-558`).
- All preliminary examples from Section 2 (`main.tex:292-407`).
-/

public section

namespace Papers.arxiv_2302_10576

private theorem collectArrayLazy_eq_arr' {s : LazyStream ValResult} (vs : List Val)
    (h : s = LazyStream.ofList (vs.map ValResult.ok)) :
    collectArrayLazy s = LazyStream.singleton (.ok (.arr vs)) :=
  h ▸ collectArrayLazy_ofList_ok vs

/-! ### Boolean Encodings (`main.tex:483`) and Section 2 Preliminary Examples -/

/-- Boolean literal `true` encoded as `0 = 0` (`main.tex:483`). -/
@[expose] public def trueFilter : Filter := .cart .eq (.int 0) (.int 0)

/-- Boolean literal `false` encoded as `0 ≠ 0` (`main.tex:483`). -/
@[expose] public def falseFilter : Filter := .cart .ne (.int 0) (.int 0)

/-- `trueFilter` evaluates to `⟨true⟩` on every non-error value (`main.tex:483`). -/
@[simp] public theorem evalDenot_trueFilter (env : DefEnv) (c : Ctx) (u : Val) :
    evalDenot env trueFilter c (.ok u) = LazyStream.singleton (.ok (.bool true)) := by
  simp [trueFilter]

/-- `falseFilter` evaluates to `⟨false⟩` on every non-error value (`main.tex:483`). -/
@[simp] public theorem evalDenot_falseFilter (env : DefEnv) (c : Ctx) (u : Val) :
    evalDenot env falseFilter c (.ok u) = LazyStream.singleton (.ok (.bool false)) := by
  simp [falseFilter]

/-- Composition example (`main.tex:292`): `(1, 2, 3) | (. + 1)` yields `⟨2, 3, 4⟩`. -/
public theorem example_pipe_succ :
    evalDenot emptyDefEnv (.pipe (.comma (.int 1) (.comma (.int 2) (.int 3)))
        (.cart .add .id (.int 1))) emptyCtx (.ok (.int 0)) =
      LazyStream.ofList [.ok (.int 2), .ok (.int 3), .ok (.int 4)] := by
  simp [← LazyStream.ofList_singleton]

/-- Array mapping example (`main.tex:305`): `[.[] | (. + 1)]` on `[1, 2, 3]` yields
`⟨[2, 3, 4]⟩`. -/
public theorem example_map_array :
    evalDenot emptyDefEnv (.arr (.pipe .iter (.cart .add .id (.int 1)))) emptyCtx
        (.ok (.arr [.int 1, .int 2, .int 3])) =
      LazyStream.singleton (.ok (.arr [.int 2, .int 3, .int 4])) := by
  have h234 : collectArrayLazy (LazyStream.cons (.ok (.int 2))
      (LazyStream.cons (.ok (.int 3)) (LazyStream.singleton (.ok (.int 4))))) =
      LazyStream.singleton (.ok (.arr [.int 2, .int 3, .int 4])) :=
    collectArrayLazy_eq_arr' [.int 2, .int 3, .int 4] (by simp [← LazyStream.ofList_singleton])
  simp [h234]

/-- Dynamic indexing example (`main.tex:309`): `.[0, 2, 0]` on `[1, 2, 3]` yields `⟨1, 3, 1⟩`. -/
public theorem example_multi_index :
    evalDenot emptyDefEnv (.index (.comma (.int 0) (.comma (.int 2) (.int 0)))) emptyCtx
        (.ok (.arr [.int 1, .int 2, .int 3])) =
      LazyStream.ofList [.ok (.int 1), .ok (.int 3), .ok (.int 1)] := by
  simp [← LazyStream.ofList_singleton]

/-- Multi-branch conditional example (`main.tex:316`):
`if (. < 1, . = 1, . >= 1) then . else []` on `1` yields `⟨[], 1, 1⟩`. -/
public theorem example_ite_multi :
    let cond : Filter := .comma (.cart .lt .id (.int 1))
      (.comma (.cart .eq .id (.int 1)) (.cart .ge .id (.int 1)))
    evalDenot emptyDefEnv (.ite cond .id (.arr .empty)) emptyCtx (.ok (.int 1)) =
      LazyStream.ofList [.ok (.arr []), .ok (.int 1), .ok (.int 1)] := by
  simp [← LazyStream.ofList_singleton]

/-- Cartesian product vs. nested bindings (`main.tex:353-355`):
`(0, 2) as $x | ((1, 2) as $y | ($x + $y))` and `(0, 2) + (1, 2)` both yield `⟨1, 2, 3, 4⟩`. -/
public theorem example_cart_vs_bind :
    let fBind : Filter := .bind (.comma (.int 0) (.int 2)) "x"
      (.bind (.comma (.int 1) (.int 2)) "y" (.cart .add (.var "x") (.var "y")))
    let fCart : Filter := .cart .add (.comma (.int 0) (.int 2)) (.comma (.int 1) (.int 2))
    let expected : LazyStream ValResult :=
      LazyStream.ofList [.ok (.int 1), .ok (.int 2), .ok (.int 3), .ok (.int 4)]
    evalDenot emptyDefEnv fBind emptyCtx (.ok (.int 0)) = expected ∧
      evalDenot emptyDefEnv fCart emptyCtx (.ok (.int 0)) = expected := by
  constructor <;> simp [← LazyStream.ofList_singleton]

/-- Section 2 array update examples (`main.tex:404-407`): `.[] |= (. + 1)` yields `[2, 3, 4]` and
`.[1] |= (. + 1)` yields `[1, 3, 3]` on `[1, 2, 3]`. -/
public theorem example_prelim_updates :
    let input : Val := .arr [.int 1, .int 2, .int 3]
    evalDenot emptyDefEnv (.update .iter (.cart .add .id (.int 1))) emptyCtx (.ok input) =
        LazyStream.singleton (.ok (.arr [.int 2, .int 3, .int 4])) ∧
      evalDenot emptyDefEnv (.update (.index (.int 1)) (.cart .add .id (.int 1))) emptyCtx
          (.ok input) =
        LazyStream.singleton (.ok (.arr [.int 1, .int 3, .int 3])) := by
  constructor
  · have h234 : collectArrayLazy (LazyStream.cons (.ok (.int 2))
        (LazyStream.cons (.ok (.int 3)) (LazyStream.singleton (.ok (.int 4))))) =
        LazyStream.singleton (.ok (.arr [.int 2, .int 3, .int 4])) :=
      collectArrayLazy_eq_arr' [.int 2, .int 3, .int 4] (by simp [← LazyStream.ofList_singleton])
    simp [evalDenot_update, h234]
  · have h133 : collectArrayLazy (LazyStream.cons (.ok (.int 1))
        (LazyStream.cons (.ok (.int 3)) (LazyStream.cons (.ok (.int 3)) LazyStream.nil))) =
        LazyStream.singleton (.ok (.arr [.int 1, .int 3, .int 3])) := by
      simpa using collectArrayLazy_ofList_ok [.int 1, .int 3, .int 3]
    simp [evalDenot_update, h133]

/-! ### Standard Fold Filters (`add`, `length`, `add / length`, `foreach`; `main.tex:383-393`) -/

/-- `add := reduce .[] as $x (0; . + $x)` (`main.tex:383`). -/
@[expose] public def addFilter : Filter :=
  .fold .reduce .iter "x" (.int 0) (.cart .add .id (.var "x"))

/-- `length := reduce .[] as $x (0; . + 1)` (`main.tex:385`). -/
@[expose] public def lengthFilter : Filter :=
  .fold .reduce .iter "x" (.int 0) (.cart .add .id (.int 1))

/-- Average filter `add / length` (`main.tex:388`). -/
@[expose] public def avgFilter : Filter :=
  .cart .div addFilter lengthFilter

/-- Cumulative sum filter `foreach .[] as $x (0; . + $x)` (`main.tex:392`). -/
@[expose] public def cumSumFilter : Filter :=
  .fold .foreach .iter "x" (.int 0) (.cart .add .id (.var "x"))

private theorem evalFoldLazy_add_aux (env : DefEnv) (c : Ctx) (ns : List ℤ) (acc : ℤ) :
    evalFoldLazy .reduce (LazyStream.ofList (ns.map fun m ↦ ValResult.ok (.int m)))
      (.ok (.int acc))
      (fun a w ↦ evalDenot env (.cart .add .id (.var "x")) (Function.update c "x" w) a) =
      LazyStream.singleton (.ok (.int (acc + ns.sum))) := by
  induction ns generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, LazyStream.ofList_cons, evalFoldLazy_cons_reduce, evalDenot_cart,
      evalDenot_id, evalDenot_var, Function.update_self, LazyStream.bind_singleton,
      CartOp.eval_add_int, List.sum_cons]
    rw [ih (acc + m), Int.add_assoc]

/-- `add` computes the exact integer sum of any integer array (`main.tex:383`). -/
public theorem evalDenot_addFilter (env : DefEnv) (c : Ctx) (ns : List ℤ) :
    evalDenot env addFilter c (.ok (.arr (ns.map Val.int))) =
      LazyStream.singleton (.ok (.int ns.sum)) := by
  simp only [addFilter, evalDenot_fold, evalDenot_int, evalDenot_iter_arr,
    LazyStream.bind_singleton, List.map_map]
  have h := evalFoldLazy_add_aux env c ns 0
  simpa [Function.comp_def] using h

private theorem evalFoldLazy_length_aux (env : DefEnv) (c : Ctx) (vs : List Val) (acc : ℤ) :
    evalFoldLazy .reduce (LazyStream.ofList (vs.map ValResult.ok))
      (.ok (.int acc))
      (fun a w ↦ evalDenot env (.cart .add .id (.int 1)) (Function.update c "x" w) a) =
      LazyStream.singleton (.ok (.int (acc + (vs.length : ℤ)))) := by
  induction vs generalizing acc with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, LazyStream.ofList_cons, evalFoldLazy_cons_reduce, evalDenot_cart,
      evalDenot_id, evalDenot_int, LazyStream.bind_singleton, CartOp.eval_add_int,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih (acc + 1)]
    congr 3; omega

/-- `length` computes the exact length of any array (`main.tex:385`). -/
public theorem evalDenot_lengthFilter (env : DefEnv) (c : Ctx) (vs : List Val) :
    evalDenot env lengthFilter c (.ok (.arr vs)) =
      LazyStream.singleton (.ok (.int (vs.length : ℤ))) := by
  simp only [lengthFilter, evalDenot_fold, evalDenot_int, evalDenot_iter_arr,
    LazyStream.bind_singleton]
  have h := evalFoldLazy_length_aux env c vs 0
  simpa using h

/-- `add / length` computes the integer average of any nonempty integer array (`main.tex:388`). -/
public theorem evalDenot_avgFilter (env : DefEnv) (c : Ctx) (ns : List ℤ) (hne : ns ≠ []) :
    evalDenot env avgFilter c (.ok (.arr (ns.map Val.int))) =
      LazyStream.singleton (.ok (.int (ns.sum / (ns.length : ℤ)))) := by
  have hlen : (ns.length : ℤ) ≠ 0 := by
    intro h0
    exact hne (List.eq_nil_of_length_eq_zero (Int.ofNat_eq_zero.mp h0))
  simp only [avgFilter, evalDenot_cart, evalDenot_addFilter, evalDenot_lengthFilter,
    List.length_map, LazyStream.bind_singleton, CartOp.eval_div_int, hlen, ↓reduceIte]

private theorem evalFoldLazy_cumSum_aux (env : DefEnv) (c : Ctx) (ns : List ℤ) (acc : ℤ) :
    evalFoldLazy .foreach (LazyStream.ofList (ns.map fun m ↦ ValResult.ok (.int m)))
      (.ok (.int acc))
      (fun a w ↦ evalDenot env (.cart .add .id (.var "x")) (Function.update c "x" w) a) =
      LazyStream.ofList ((ns.scanl (· + ·) acc).map fun m ↦ ValResult.ok (.int m)) := by
  induction ns generalizing acc with
  | nil => simp [← LazyStream.ofList_singleton]
  | cons m ms ih =>
    simp only [List.map_cons, LazyStream.ofList_cons, evalFoldLazy_cons_foreach, evalDenot_cart,
      evalDenot_id, evalDenot_var, Function.update_self, LazyStream.bind_singleton,
      CartOp.eval_add_int, List.scanl_cons]
    rw [ih (acc + m)]

/-- `foreach .[] as $x (0; . + $x)` yields the prefix sums `ns.scanl (· + ·) 0` (`main.tex:392`). -/
public theorem evalDenot_cumSumFilter (env : DefEnv) (c : Ctx) (ns : List ℤ) :
    evalDenot env cumSumFilter c (.ok (.arr (ns.map Val.int))) =
      LazyStream.ofList ((ns.scanl (· + ·) 0).map fun m ↦ ValResult.ok (.int m)) := by
  simp only [cumSumFilter, evalDenot_fold, evalDenot_int, evalDenot_iter_arr,
    LazyStream.bind_singleton, List.map_map]
  have h := evalFoldLazy_cumSum_aux env c ns 0
  simpa [Function.comp_def] using h

/-! ### `recurse(f)`, `last(f)`, Factorial (`ex:fac`), and Fibonacci (`main.tex:218`, `319-344`) -/

/-- `recurse(f) := ., (f | recurse(f))` (`main.tex:319-321`). -/
@[expose] public def recurseDef : FilterDef :=
  ⟨["f"], .comma .id (.pipe (.call "f" []) (.call "recurse" [.call "f" []]))⟩

/-- `last(f) := reduce f as $x ([]; [$x]) | .[]` (`main.tex:341-343`). -/
@[expose] public def lastDef : FilterDef :=
  ⟨["f"], .pipe (.fold .reduce (.call "f" []) "x" (.arr .empty) (.arr (.var "x"))) .iter⟩

/-- Standard definition environment containing `recurse` and `last`. -/
@[expose] public def stdEnv : DefEnv :=
  fun name ↦
    if name = "recurse" then some recurseDef
    else if name = "last" then some lastDef
    else none

/-- `stdEnv` is a closed environment. -/
public theorem closedEnv_stdEnv : ClosedEnv stdEnv := by
  intro name d hd
  simp only [stdEnv] at hd
  split_ifs at hd with h1 h2
  · cases hd; decide
  · cases hd; decide

/-- Unfolding equation for `recurse(f)` (`main.tex:320-321`). -/
public theorem evalDenot_recurse (f : Filter) (c : Ctx) (u : Val) :
    evalDenot stdEnv (.call "recurse" [f]) c (.ok u) =
      LazyStream.cons (.ok u)
        ((evalDenot stdEnv f c (.ok u)).bind fun x ↦
          evalDenot stdEnv (.call "recurse" [f]) c x) := by
  rw [evalDenot_call stdEnv "recurse" [f] recurseDef (by simp [stdEnv]) rfl c u]
  simp [recurseDef, Filter.substParams_eq_subst]

private theorem evalFoldLazy_last_aux (env : DefEnv) (c : Ctx) (xs : List Val) (acc : Val) :
    evalFoldLazy .reduce (LazyStream.ofList (xs.map ValResult.ok)) (.ok acc)
      (fun a w ↦ evalDenot env (.arr (.var "x")) (Function.update c "x" w) a) =
      LazyStream.singleton (.ok (match xs.getLast? with | none => acc | some v => .arr [v])) := by
  induction xs generalizing acc with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, LazyStream.ofList_cons, evalFoldLazy_cons_reduce, evalDenot_arr,
      evalDenot_var, Function.update_self, collectArrayLazy_singleton_ok,
      LazyStream.bind_singleton]
    rw [ih (.arr [v])]
    cases rest with
    | nil => simp
    | cons w ws =>
      simp only [List.getLast?_cons_cons]
      cases hlast : (w :: ws).getLast? with
      | none => simp at hlast
      | some _ => rfl

/-- `last(f)` returns the final element of any nonempty finite stream produced by `f`
(`main.tex:341-343`). -/
public theorem evalDenot_last_of_nonempty (f : Filter) (c : Ctx) (u : Val)
    (xs : List Val) (lastVal : Val)
    (hf : evalDenot stdEnv f c (.ok u) =
      LazyStream.ofList ((xs ++ [lastVal]).map ValResult.ok)) :
    evalDenot stdEnv (.call "last" [f]) c (.ok u) = LazyStream.singleton (.ok lastVal) := by
  rw [evalDenot_call stdEnv "last" [f] lastDef (by simp [stdEnv]) rfl c u]
  have hbody : lastDef.body.substParams lastDef.params [f] =
      .pipe (.fold .reduce f (freshVar (Filter.allVarsList [f] ∪ lastDef.body.allVars ∪
          (Filter.arr (.var "x")).allVars ∪
          (Filter.arr (.var "x")).allVars.image (fun x ↦ x)))
        (.arr .empty)
        (.arr (.var (freshVar (Filter.allVarsList [f] ∪ lastDef.body.allVars ∪
          (Filter.arr (.var "x")).allVars ∪
          (Filter.arr (.var "x")).allVars.image (fun x ↦ x)))))) .iter := by
    rw [Filter.substParams_eq_subst]
    simp [lastDef, Filter.subst_fold]
  rw [hbody]
  set x' := freshVar (Filter.allVarsList [f] ∪ lastDef.body.allVars ∪
    (Filter.arr (.var "x")).allVars ∪ (Filter.arr (.var "x")).allVars.image (fun x ↦ x))
  simp only [evalDenot_pipe, evalDenot_fold, evalDenot_arr, evalDenot_empty, collectArrayLazy_nil,
    LazyStream.bind_singleton, hf]
  have hfold : evalFoldLazy .reduce (LazyStream.ofList ((xs ++ [lastVal]).map ValResult.ok))
      (.ok (.arr []))
      (fun a w ↦ evalDenot stdEnv (.arr (.var x')) (Function.update c x' w) a) =
      LazyStream.singleton (.ok (.arr [lastVal])) := by
    have hstep : (fun a w ↦ evalDenot stdEnv (.arr (.var x')) (Function.update c x' w) a) =
        (fun a w ↦ evalDenot stdEnv (.arr (.var "x")) (Function.update c "x" w) a) :=
      funext fun a ↦ funext fun w ↦ by cases a <;> simp
    rw [hstep, evalFoldLazy_last_aux]
    simp
  rw [hfold]
  simp [← LazyStream.ofList_singleton]

/-- Step filter `update` of Example `ex:fac` (`main.tex:333-334`):
`if .[0] > 1 then [.[0] - 1, .[0] * .[1]] else empty`. -/
@[expose] public def facUpdateFilter : Filter :=
  .ite (.cart .gt (.index (.int 0)) (.int 1))
    (.arr (.comma (.cart .sub (.index (.int 0)) (.int 1))
      (.cart .mul (.index (.int 0)) (.index (.int 1)))))
    .empty

/-- Trace filter `[., 1] | recurse(update)` of Example `ex:fac` (`main.tex:337`). -/
@[expose] public def facTraceFilter : Filter :=
  .pipe (.arr (.comma .id (.int 1))) (.call "recurse" [facUpdateFilter])

/-- Factorial filter `[., 1] | last(recurse(update)) | .[1]` of Example `ex:fac`
(`main.tex:341`). -/
@[expose] public def facFilter : Filter :=
  .pipe (.arr (.comma .id (.int 1)))
    (.pipe (.call "last" [.call "recurse" [facUpdateFilter]]) (.index (.int 1)))

private theorem evalDenot_facUpdate_step (n acc : ℤ) (hn : n > 1) (c : Ctx) :
    evalDenot stdEnv facUpdateFilter c (.ok (.arr [.int n, .int acc])) =
      LazyStream.singleton (.ok (.arr [.int (n - 1), .int (n * acc)])) := by
  have hcmp : Val.cmp (.int n) (.int 1) = Ordering.gt := by
    simp only [Val.cmp_int, compare, compareOfLessAndEq]
    split_ifs <;> [omega; omega; rfl]
  have harr : collectArrayLazy (LazyStream.cons (.ok (.int (n - 1)))
      (LazyStream.singleton (.ok (.int (n * acc))))) =
      LazyStream.singleton (.ok (.arr [.int (n - 1), .int (n * acc)])) :=
    collectArrayLazy_eq_arr' [.int (n - 1), .int (n * acc)]
      (by simp [← LazyStream.ofList_singleton])
  simp [facUpdateFilter, hcmp, harr]

private theorem evalDenot_facUpdate_stop (n acc : ℤ) (hn : n ≤ 1) (c : Ctx) :
    evalDenot stdEnv facUpdateFilter c (.ok (.arr [.int n, .int acc])) = LazyStream.nil := by
  have hcmp : compare n 1 ≠ Ordering.gt := by
    simp only [compare, compareOfLessAndEq]
    split_ifs <;> [simp; simp; omega]
  simp [facUpdateFilter, hcmp]

/-- Recursive trace list `[n, acc], [n - 1, n * acc], ..., [1, acc * n!]` for `facUpdateFilter`. -/
@[expose] public def facTraceList : ℕ → ℤ → List Val
  | 0, acc => [.arr [.int 0, .int acc]]
  | 1, acc => [.arr [.int 1, .int acc]]
  | k + 2, acc =>
    .arr [.int (k + 2 : ℤ), .int acc] :: facTraceList (k + 1) ((k + 2 : ℤ) * acc)

private theorem evalDenot_fac_recurse_list (n : ℕ) (acc : ℤ) (c : Ctx) :
    evalDenot stdEnv (.call "recurse" [facUpdateFilter]) c
        (.ok (.arr [.int (n : ℤ), .int acc])) =
      LazyStream.ofList ((facTraceList n acc).map ValResult.ok) := by
  induction n generalizing acc with
  | zero =>
    simp only [Nat.cast_zero]
    rw [evalDenot_recurse, evalDenot_facUpdate_stop 0 acc (by omega) c]
    simp [facTraceList]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one]
      rw [evalDenot_recurse, evalDenot_facUpdate_stop 1 acc (by omega) c]
      simp [facTraceList]
    | succ k =>
      have hgt : ((k + 2 : ℕ) : ℤ) > 1 := by omega
      rw [evalDenot_recurse, evalDenot_facUpdate_step ((k + 2 : ℕ) : ℤ) acc hgt c]
      simp only [LazyStream.bind_singleton, Nat.cast_add, Nat.cast_ofNat]
      have hsub : ((k : ℤ) + 2 - 1) = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hsub, ih ((k + 2 : ℤ) * acc)]
      have hadd : ((k : ℤ) + 1 + 1) = ((k : ℤ) + 2) := by omega
      simp [facTraceList, hadd]

private theorem facTraceList_nonempty (n : ℕ) (acc : ℤ) :
    ∃ pre : List Val, facTraceList n acc =
      pre ++ [.arr [.int (if n = 0 then 0 else 1), .int ((n.factorial : ℤ) * acc)]] := by
  induction n generalizing acc with
  | zero => exact ⟨[], by simp [facTraceList]⟩
  | succ m ih =>
    cases m with
    | zero => exact ⟨[], by simp [facTraceList]⟩
    | succ k =>
      obtain ⟨pre, hpre⟩ := ih ((k + 2 : ℤ) * acc)
      refine ⟨.arr [.int (k + 2 : ℤ), .int acc] :: pre, ?_⟩
      simp only [facTraceList, hpre, List.cons_append]
      have h1 : ¬ (k + 1 = 0) := by omega
      have h2 : ¬ (k + 1 + 1 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hmul : ((k + 1 : ℕ).factorial : ℤ) * ((k + 2 : ℤ) * acc) =
          (((k + 1 + 1 : ℕ).factorial : ℤ) * acc) := by
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [hmul]

/-- Example `ex:fac` trace on input `4` (`main.tex:336-338`):
`[., 1] | recurse(update)` yields `[4, 1], [3, 4], [2, 12], [1, 24]`. -/
public theorem example_fac_trace_4 :
    evalDenot stdEnv facTraceFilter emptyCtx (.ok (.int 4)) =
      LazyStream.ofList
        [.ok (.arr [.int 4, .int 1]), .ok (.arr [.int 3, .int 4]),
         .ok (.arr [.int 2, .int 12]), .ok (.arr [.int 1, .int 24])] := by
  have h41 : collectArrayLazy (LazyStream.cons (.ok (.int 4))
      (LazyStream.singleton (.ok (.int 1)))) =
      LazyStream.singleton (.ok (.arr [.int 4, .int 1])) :=
    collectArrayLazy_eq_arr' [.int 4, .int 1] (by simp [← LazyStream.ofList_singleton])
  simp only [facTraceFilter, evalDenot_pipe, evalDenot_arr, evalDenot_comma, evalDenot_id,
    evalDenot_int, LazyStream.singleton_append, h41, LazyStream.bind_singleton]
  have h := evalDenot_fac_recurse_list 4 1 emptyCtx
  simpa [facTraceList] using h

/-- Universal correctness of Example `ex:fac` (`main.tex:324-344`): for every `n : ℕ`,
`fac` returns `⟨n!⟩`. -/
public theorem example_fac_correct (n : ℕ) :
    evalDenot stdEnv facFilter emptyCtx (.ok (.int (n : ℤ))) =
      LazyStream.singleton (.ok (.int (n.factorial : ℤ))) := by
  have hn1 : collectArrayLazy (LazyStream.cons (.ok (.int (n : ℤ)))
      (LazyStream.singleton (.ok (.int 1)))) =
      LazyStream.singleton (.ok (.arr [.int (n : ℤ), .int 1])) :=
    collectArrayLazy_eq_arr' [.int (n : ℤ), .int 1] (by simp [← LazyStream.ofList_singleton])
  simp only [facFilter, evalDenot_pipe, evalDenot_arr, evalDenot_comma, evalDenot_id,
    evalDenot_int, LazyStream.singleton_append, hn1, LazyStream.bind_singleton]
  obtain ⟨pre, hpre⟩ := facTraceList_nonempty n 1
  have hrec := evalDenot_fac_recurse_list n 1 emptyCtx
  rw [hpre] at hrec
  rw [evalDenot_last_of_nonempty _ emptyCtx _ pre _ hrec]
  simp

/-- Example `ex:fac` concrete check on `4` (`main.tex:343`): `fac` on `4` yields `⟨24⟩`. -/
public theorem example_fac_4 :
    evalDenot stdEnv facFilter emptyCtx (.ok (.int 4)) = LazyStream.singleton (.ok (.int 24)) := by
  simpa [Nat.factorial] using example_fac_correct 4

/-- Fibonacci step filter `[.[1], add]` (`main.tex:218`). -/
@[expose] public def fibStepFilter : Filter :=
  .arr (.comma (.index (.int 1)) addFilter)

/-- Infinite Fibonacci stream `[0, 1] | recurse([.[1], add]) | .[0]` (`main.tex:218`). -/
@[expose] public def fibFilter : Filter :=
  .pipe (.arr (.comma (.int 0) (.int 1)))
    (.pipe (.call "recurse" [fibStepFilter]) (.index (.int 0)))

private theorem evalDenot_fib_unfold (a b : ℤ) (c : Ctx) :
    evalDenot stdEnv (.pipe (.call "recurse" [fibStepFilter]) (.index (.int 0))) c
        (.ok (.arr [.int a, .int b])) =
      LazyStream.cons (.ok (.int a))
        (evalDenot stdEnv (.pipe (.call "recurse" [fibStepFilter]) (.index (.int 0))) c
          (.ok (.arr [.int b, .int (a + b)]))) := by
  have hadd : evalDenot stdEnv addFilter c (.ok (.arr [.int a, .int b])) =
      LazyStream.singleton (.ok (.int (a + b))) := by
    have h := evalDenot_addFilter stdEnv c [a, b]
    simpa using h
  have hstep : evalDenot stdEnv fibStepFilter c (.ok (.arr [.int a, .int b])) =
      LazyStream.singleton (.ok (.arr [.int b, .int (a + b)])) := by
    have hba : collectArrayLazy (LazyStream.cons (.ok (.int b))
        (LazyStream.singleton (.ok (.int (a + b))))) =
        LazyStream.singleton (.ok (.arr [.int b, .int (a + b)])) :=
      collectArrayLazy_eq_arr' [.int b, .int (a + b)] (by simp [← LazyStream.ofList_singleton])
    simp [fibStepFilter, hadd, hba]
  rw [evalDenot_pipe, evalDenot_recurse, hstep, LazyStream.bind_singleton, LazyStream.bind_cons]
  simp [evalDenot_pipe]

private theorem evalDenot_fib_get?_aux (k m : ℕ) (c : Ctx) :
    (evalDenot stdEnv (.pipe (.call "recurse" [fibStepFilter]) (.index (.int 0))) c
      (.ok (.arr [.int (Nat.fib m : ℤ), .int (Nat.fib (m + 1) : ℤ)]))).get? k =
      some (.ok (.int (Nat.fib (m + k) : ℤ))) := by
  induction k generalizing m with
  | zero =>
    rw [evalDenot_fib_unfold]
    simp
  | succ k ih =>
    rw [evalDenot_fib_unfold, LazyStream.get?_cons_succ]
    have hsum : (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) = (Nat.fib (m + 2) : ℤ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    rw [hsum]
    have h := ih (m + 1)
    have hidx : m + 1 + k = m + (k + 1) := by omega
    rwa [hidx] at h

/-- Infinite Fibonacci stream correctness (`main.tex:218`): for every `k : ℕ`, the `k`-th element
of `[0, 1] | recurse([.[1], add]) | .[0]` is `Nat.fib k`. -/
public theorem example_fib_get? (k : ℕ) (u : Val) :
    (evalDenot stdEnv fibFilter emptyCtx (.ok u)).get? k =
      some (.ok (.int (Nat.fib k : ℤ))) := by
  have h01 : collectArrayLazy (LazyStream.cons (.ok (.int 0))
      (LazyStream.singleton (.ok (.int 1)))) =
      LazyStream.singleton (.ok (.arr [.int 0, .int 1])) :=
    collectArrayLazy_eq_arr' [.int 0, .int 1] (by simp [← LazyStream.ofList_singleton])
  simp only [fibFilter, evalDenot_pipe, evalDenot_arr, evalDenot_comma, evalDenot_int,
    LazyStream.singleton_append, h01, LazyStream.bind_singleton]
  have h := evalDenot_fib_get?_aux k 0 emptyCtx
  simpa [evalDenot_pipe] using h

/-- The Fibonacci stream (`main.tex:218`) is strictly infinite (`¬ finished`). -/
public theorem example_fib_infinite (u : Val) :
    ¬ (evalDenot stdEnv fibFilter emptyCtx (.ok u)).finished := by
  intro hfin
  have hnone := (LazyStream.get?_eq_none_iff_finLength_le _ hfin _).mpr (le_refl _)
  rw [example_fib_get?] at hnone
  cases hnone

/-! ### Example "Variables Are Necessary" (`main.tex:366-372`) -/

/-- Element-membership helper `contains(y) := reduce .[] as $e (false; . or ($e = y))`. -/
@[expose] public def containsDef : FilterDef :=
  ⟨["y"], .fold .reduce .iter "e" falseFilter
    (.or .id (.cart .eq (.var "e") (.call "y" [])))⟩

/-- `inside(xs) := . as $x | xs | contains($x)` (`main.tex:366-368`). -/
@[expose] public def insideDef : FilterDef :=
  ⟨["xs"], .bind .id "x" (.pipe (.call "xs" []) (.call "contains" [.var "x"]))⟩

/-- Closed environment defining `contains` and `inside` (`main.tex:366-372`). -/
@[expose] public def containsEnv : DefEnv :=
  fun name ↦
    if name = "contains" then some containsDef
    else if name = "inside" then some insideDef
    else none

/-- `containsEnv` is closed. -/
public theorem closedEnv_containsEnv : ClosedEnv containsEnv := by
  intro name d hd
  simp only [containsEnv] at hd
  split_ifs at hd with h1 h2
  · cases hd; decide
  · cases hd; decide

/-- Example "Variables Are Necessary" (`main.tex:366-372`): `2 | inside([1, 2, 3])` yields `true`
while `4 | inside([1, 2, 3])` yields `false`, using the variable `$x` to thread the outer input
across `xs` into `contains($x)`. -/
public theorem example_inside :
    let arr123 : Filter := .arr (.comma (.int 1) (.comma (.int 2) (.int 3)))
    evalDenot containsEnv (.call "inside" [arr123]) emptyCtx (.ok (.int 2)) =
        LazyStream.singleton (.ok (.bool true)) ∧
      evalDenot containsEnv (.call "inside" [arr123]) emptyCtx (.ok (.int 4)) =
        LazyStream.singleton (.ok (.bool false)) := by
  have h123 : collectArrayLazy (LazyStream.cons (.ok (.int 1))
      (LazyStream.cons (.ok (.int 2)) (LazyStream.singleton (.ok (.int 3))))) =
      LazyStream.singleton (.ok (.arr [.int 1, .int 2, .int 3])) :=
    collectArrayLazy_eq_arr' [.int 1, .int 2, .int 3] (by simp [← LazyStream.ofList_singleton])
  have hrun : ∀ n : ℤ,
      evalDenot containsEnv
        (.call "inside" [.arr (.comma (.int 1) (.comma (.int 2) (.int 3)))])
        emptyCtx (.ok (.int n)) =
        LazyStream.singleton (.ok (.bool (decide (Val.int 1 = Val.int n) ||
          decide (Val.int 2 = Val.int n) || decide (Val.int 3 = Val.int n)))) := by
    intro n
    rw [evalDenot_call containsEnv "inside" _ insideDef (by simp [containsEnv]) rfl]
    simp only [insideDef, Filter.substParams_eq_subst, Filter.subst_bind, Filter.subst_id,
      Filter.subst_pipe, Filter.subst_call_nil, Filter.subst_call_cons, Filter.substList_cons,
      Filter.substList_nil, Filter.subst_var, lookupParam_cons, ↓reduceIte, Option.getD_some,
      evalDenot_bind, evalDenot_id, LazyStream.bind_singleton, evalDenot_pipe, evalDenot_arr,
      evalDenot_comma, evalDenot_int, LazyStream.singleton_append, h123, Function.update_self]
    set x1 := freshVar (Filter.allVarsList [.arr (.comma (.int 1) (.comma (.int 2) (.int 3)))] ∪
      (Filter.id.bind "x"
        ((Filter.call "xs" []).pipe (Filter.call "contains" [.var "x"]))).allVars ∪
      ((Filter.call "xs" []).pipe (Filter.call "contains" [.var "x"])).allVars ∪
      Finset.image (fun x ↦ x)
        ((Filter.call "xs" []).pipe (Filter.call "contains" [.var "x"])).allVars)
    rw [evalDenot_call containsEnv "contains" [.var x1] containsDef (by simp [containsEnv]) rfl]
    simp only [containsDef, falseFilter, Filter.substParams_eq_subst, Filter.subst_fold,
      Filter.subst_iter, Filter.subst_cart, Filter.subst_int, Filter.subst_or, Filter.subst_id,
      Filter.subst_var, Filter.subst_call_nil, lookupParam_cons, ↓reduceIte, Option.getD_some,
      evalDenot_fold, evalDenot_cart, evalDenot_int, evalDenot_iter_arr, LazyStream.bind_singleton,
      CartOp.eval_ne, List.map_cons, List.map_nil, LazyStream.ofList_cons, LazyStream.ofList_nil,
      evalFoldLazy_cons_reduce, evalDenot_or, evalDenot_id, evalDenot_var, Function.update_self,
      iteLazy_ok]
    set avoid2 := Filter.allVarsList [.var x1] ∪
      (Filter.iter.fold .reduce "e" (.cart .ne (.int 0) (.int 0))
        (.or .id (.cart .eq (.var "e") (.call "y" [])))).allVars ∪
      (Filter.or .id (.cart .eq (.var "e") (.call "y" []))).allVars ∪
      Finset.image (fun x ↦ x) (Filter.or .id (.cart .eq (.var "e") (.call "y" []))).allVars
    have hne : x1 ≠ freshVar avoid2 := by
      intro heq
      have hmem : x1 ∈ avoid2 := by simp [avoid2]
      rw [heq] at hmem
      exact freshVar_notMem avoid2 hmem
    simp only [Function.update_of_ne hne, Function.update_self]
    by_cases h1 : Val.int 1 = Val.int n <;>
      by_cases h2 : Val.int 2 = Val.int n <;>
      by_cases h3 : Val.int 3 = Val.int n <;>
      simp [Function.update_of_ne hne, h1, h2, h3]
  constructor
  · simpa using hrun 2
  · simpa using hrun 4

/-! ### Example: Capture-Avoiding vs. Naive Substitution (`main.tex:551-558`) -/

/-- Definition `f(g) := 1 as $x | g` from the substitution example (`main.tex:551-558`). -/
@[expose] public def shadowDef : FilterDef :=
  ⟨["g"], .bind (.int 1) "x" (.call "g" [])⟩

/-- Closed environment containing `f(g) := 1 as $x | g`. -/
@[expose] public def shadowEnv : DefEnv :=
  fun name ↦ if name = "f" then some shadowDef else none

/-- `shadowEnv` binds `"f"` to `shadowDef`. -/
@[simp] public theorem shadowEnv_f : shadowEnv "f" = some shadowDef := rfl

/-- `shadowDef` has formal parameter list `["g"]`. -/
@[simp] public theorem shadowDef_params : shadowDef.params = ["g"] := rfl

/-- `shadowDef` has body `1 as $x | g`. -/
@[simp] public theorem shadowDef_body : shadowDef.body = .bind (.int 1) "x" (.call "g" []) := rfl

/-- Capture-avoiding vs. naive substitution (`main.tex:551-558`):
- Under capture-avoiding `Filter.substParams`, `0 as $x | f($x)` evaluates to `⟨0⟩`.
- Under naive `Filter.substNaive`, `0 as $x | f($x)` erroneously captures `$x` and yields `⟨1⟩`. -/
public theorem example_capture_avoiding_vs_naive :
    let expr : Filter := .bind (.int 0) "x" (.call "f" [.var "x"])
    let naiveExpanded : Filter :=
      .bind (.int 0) "x" (shadowDef.body.substNaive (lookupParam ["g"] [.var "x"]))
    evalDenot shadowEnv expr emptyCtx (.ok (.int 0)) = LazyStream.singleton (.ok (.int 0)) ∧
      evalDenot emptyDefEnv naiveExpanded emptyCtx (.ok (.int 0)) =
        LazyStream.singleton (.ok (.int 1)) := by
  constructor
  · simp only [evalDenot_bind, evalDenot_int, LazyStream.bind_singleton]
    rw [evalDenot_call shadowEnv "f" [.var "x"] shadowDef shadowEnv_f rfl]
    simp only [shadowDef_params, shadowDef_body, Filter.substParams_eq_subst, Filter.subst_bind,
      Filter.subst_int, Filter.subst_call_nil, lookupParam_cons, ↓reduceIte, Option.getD_some,
      evalDenot_bind, evalDenot_int, evalDenot_var, LazyStream.bind_singleton]
    set avoid := Filter.allVarsList [.var "x"] ∪
      (Filter.bind (.int 1) "x" (.call "g" [])).allVars ∪
      (Filter.call "g" []).allVars ∪
      (Filter.call "g" []).allVars.image (fun x ↦ x)
    have hne : "x" ≠ freshVar avoid := by
      intro heq
      have hmem : "x" ∈ avoid := by simp [avoid]
      rw [heq] at hmem
      exact freshVar_notMem avoid hmem
    rw [Function.update_of_ne hne, Function.update_self]
  · simp [shadowDef_body]

end Papers.arxiv_2302_10576
