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

public import Papers.arxiv_2302_10576.Examples

/-!
# Executable Core Interpreter, Acyclic Inlining, and De Bruijn Compilation (Section 4.2)

This module formalizes the filter representation and execution architecture of `jaq` from
Section 4.2 of Michael Färber, *Denotational Semantics and a Fast Interpreter for jq*
(`arXiv:2302.10576`):

## Main definitions

- `CoreFilter`, `evalCore`, `evalCoreUpdate`: definition-free filters and their executable
  list-based interpreter (`main.tex:922-938`).
- `inlineDefs`: fuel-bounded inlining of non-recursive filter definitions (`main.tex:925-931`).
- `DBFilter`, `lookupIdx`, `compileDB`, `evalDB`, `evalDBUpdate`: de Bruijn indexed AST and
  list-context evaluator (`main.tex:915-920`).

## Main results

- `evalDenot_coreFilter`, `evalUpdateDenot_coreFilter`: 1:1 coincidence between the executable
  interpreter `evalCore` and the denotational semantics `evalDenot` (`main.tex:933-937`).
- `evalDenot_of_inlineDefs`: soundness of acyclic definition inlining (`main.tex:929-931`),
  with concrete witness `inlineDefs_shadowEnv_witness`.
- `evalDB_compileDB`, `evalDB_compileDB_closed`: soundness of compilation from named variables
  to de Bruijn indices with list contexts (`main.tex:915-920`).
-/

public section

namespace Papers.arxiv_2302_10576

/-! ### Definition-Free Core Filters and Executable Interpreter (`main.tex:922-938`) -/

/-- Definition-free jq filter AST obtained after inlining all acyclic definitions
(`main.tex:925-931`). -/
public inductive CoreFilter : Type where
  | empty
  | int (n : ℤ)
  | var (x : VarName)
  | id
  | iter
  | index (f : CoreFilter)
  | arr (f : CoreFilter)
  | tryOpt (f : CoreFilter)
  | pipe (f g : CoreFilter)
  | comma (f g : CoreFilter)
  | update (μ σ : CoreFilter)
  | or (f g : CoreFilter)
  | and (f g : CoreFilter)
  | cart (op : CartOp) (f g : CoreFilter)
  | ite (cond t e : CoreFilter)
  | bind (f : CoreFilter) (x : VarName) (g : CoreFilter)
  | fold (kind : FoldKind) (xs : CoreFilter) (x : VarName) (init body : CoreFilter)
  deriving Repr

/-- Canonical embedding of a definition-free `CoreFilter` into `Filter`. -/
@[expose] public def CoreFilter.toFilter : CoreFilter → Filter
  | .empty => .empty
  | .int n => .int n
  | .var x => .var x
  | .id => .id
  | .iter => .iter
  | .index f => .index f.toFilter
  | .arr f => .arr f.toFilter
  | .tryOpt f => .tryOpt f.toFilter
  | .pipe f g => .pipe f.toFilter g.toFilter
  | .comma f g => .comma f.toFilter g.toFilter
  | .update μ σ => .update μ.toFilter σ.toFilter
  | .or f g => .or f.toFilter g.toFilter
  | .and f g => .and f.toFilter g.toFilter
  | .cart op f g => .cart op f.toFilter g.toFilter
  | .ite cond t e => .ite cond.toFilter t.toFilter e.toFilter
  | .bind f x g => .bind f.toFilter x g.toFilter
  | .fold kind xs x init body => .fold kind xs.toFilter x init.toFilter body.toFilter

/-- Executable list-based array collection `[s]` matching `collectArrayLazy`
(`main.tex:526-529`). -/
@[expose] public def collectArrayList : List ValResult → List ValResult
  | [] => [.ok (.arr [])]
  | .err :: _ => [.err]
  | .ok v :: rest =>
    match collectArrayList rest with
    | [.ok (.arr vs)] => [.ok (.arr (v :: vs))]
    | _ => [.err]

private theorem collectArrayList_spec (l : List ValResult) :
    (∃ vs : List Val, collectArrayList l = [.ok (.arr vs)]) ∨ collectArrayList l = [.err] := by
  induction l with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons a rest ih =>
    cases a with
    | err => exact Or.inr rfl
    | ok v =>
      rcases ih with ⟨vs, h⟩ | h
      · exact Or.inl ⟨v :: vs, by simp [collectArrayList, h]⟩
      · exact Or.inr (by simp [collectArrayList, h])

/-- `collectArrayList` always outputs a singleton list (either `[.ok (.arr vs)]` or `[.err]`). -/
public theorem collectArrayList_length (l : List ValResult) : (collectArrayList l).length = 1 := by
  rcases collectArrayList_spec l with ⟨_, h⟩ | h <;> simp [h]

private theorem collectArrayFuel_ofList_eq (l : List ValResult) :
    collectArrayFuel (PartialStream.ofList l) = PartialStream.ofList (collectArrayList l) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | err => rfl
    | ok v =>
      simp only [PartialStream.ofList_cons, collectArrayFuel_cons_ok, collectArrayList, ih]
      rcases collectArrayList_spec rest with ⟨vs, h⟩ | h <;>
        (rw [h]; rfl)

private theorem collectArrayLazy_ofList_eq (l : List ValResult) :
    collectArrayLazy (LazyStream.ofList l) = LazyStream.ofList (collectArrayList l) := by
  rw [← LazyStream.ofPartial_ofList, collectArrayLazy_ofPartial, collectArrayFuel_ofList_eq,
    LazyStream.ofPartial_ofList]

/-- Executable list-based conditional helper `ite(v, i, t, e)`. -/
@[expose] public def iteList (v : ValResult) (i : Val) (t e : List ValResult) : List ValResult :=
  match v with
  | .err => [.err]
  | .ok u => if u = i then t else e

/-- `iteList` propagates `.err`. -/
@[simp] public theorem iteList_err (i : Val) (t e : List ValResult) :
    iteList .err i t e = [.err] := rfl

/-- `iteList` on `.ok u`. -/
@[simp] public theorem iteList_ok (u i : Val) (t e : List ValResult) :
    iteList (.ok u) i t e = if u = i then t else e := rfl

private theorem iteLazy_ofList_eq (v : ValResult) (i : Val) (t e : List ValResult) :
    iteLazy v i (LazyStream.ofList t) (LazyStream.ofList e) =
      LazyStream.ofList (iteList v i t e) := by
  cases v with
  | err => simp only [iteLazy_err, iteList, LazyStream.ofList_singleton]
  | ok u => simp only [iteLazy_ok, iteList]; split_ifs <;> rfl

/-- Executable list-based single-index array update helper (`main.tex:755-758`). -/
@[expose] public def updateIndexList (upd : ValResult → List ValResult) (v idx : ValResult) :
    List ValResult :=
  match v, idx with
  | .ok (.arr vs), .ok (.int i) =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then
      collectArrayList (((vs.take i.toNat).map ValResult.ok) ++
        upd (.ok vs[i.toNat]) ++ ((vs.drop (i.toNat + 1)).map ValResult.ok))
    else [.err]
  | _, _ => [.err]

private theorem updateIndexLazy_ofList_eq (upd : ValResult → List ValResult)
    (v idx : ValResult) :
    updateIndexLazy (fun x ↦ LazyStream.ofList (upd x)) v idx =
      LazyStream.ofList (updateIndexList upd v idx) := by
  have herr_eq : ∀ a b,
      updateIndexFuel (fun x ↦ PartialStream.ofList (upd x)) a b = .singleton .err →
      updateIndexList upd a b = [.err] →
      updateIndexLazy (fun x ↦ LazyStream.ofList (upd x)) a b =
        LazyStream.ofList (updateIndexList upd a b) := by
    intro a b hf hl
    have h1 := ofPartial_updateIndexFuel (fun x ↦ PartialStream.ofList (upd x)) a b
    simp only [LazyStream.ofPartial_ofList, hf, LazyStream.ofPartial_singleton] at h1
    rw [← h1, hl, LazyStream.ofList_singleton]
  cases v with
  | err => exact herr_eq _ _ rfl rfl
  | ok w =>
    cases w with
    | bool _ => exact herr_eq _ _ rfl rfl
    | int _ => exact herr_eq _ _ rfl rfl
    | arr vs =>
      cases idx with
      | err => exact herr_eq _ _ rfl rfl
      | ok j =>
        cases j with
        | bool _ => exact herr_eq _ _ rfl rfl
        | arr _ => exact herr_eq _ _ rfl rfl
        | int i =>
          simp only [updateIndexLazy_arr_int, updateIndexList]
          split_ifs with h
          · rw [← LazyStream.ofList_append, ← LazyStream.ofList_append,
              collectArrayLazy_ofList_eq, List.append_assoc]
          · rw [LazyStream.ofList_singleton]

/-- Executable list-based fold helper `φ^c_v(xs, f)` (`main.tex:641-645`). -/
@[expose] public def evalFoldList (kind : FoldKind) :
    List ValResult → ValResult → (ValResult → ValResult → List ValResult) → List ValResult
  | _, .err, _ => [.err]
  | [], .ok u, _ => [.ok u]
  | x :: xt, .ok u, step =>
    let rest := (step (.ok u) x).flatMap fun acc' ↦ evalFoldList kind xt acc' step
    match kind with
    | .reduce => rest
    | .foreach => .ok u :: rest

private theorem evalFoldLazy_ofList_eq (kind : FoldKind) (xs : List ValResult) (acc : ValResult)
    (step : ValResult → ValResult → List ValResult) :
    evalFoldLazy kind (LazyStream.ofList xs) acc (fun a x ↦ LazyStream.ofList (step a x)) =
      LazyStream.ofList (evalFoldList kind xs acc step) := by
  induction xs generalizing acc with
  | nil =>
    cases acc <;> simp only [evalFoldList, LazyStream.ofList_nil, evalFoldLazy_err,
      evalFoldLazy_nil, LazyStream.ofList_singleton]
  | cons x xt ih =>
    cases acc with
    | err => simp only [evalFoldList, evalFoldLazy_err, LazyStream.ofList_singleton]
    | ok u =>
      cases kind with
      | reduce =>
        simp only [LazyStream.ofList_cons, evalFoldLazy_cons_reduce, evalFoldList]
        rw [LazyStream.bind_congr_fun fun a ↦ ih a, ← LazyStream.ofList_flatMap]
      | foreach =>
        simp only [LazyStream.ofList_cons, evalFoldLazy_cons_foreach, evalFoldList]
        rw [LazyStream.bind_congr_fun fun a ↦ ih a, ← LazyStream.ofList_flatMap]

mutual
/-- Executable interpreter `evalCore` for definition-free `CoreFilter`s (`main.tex:933-937`). -/
@[expose] public def evalCore : CoreFilter → Ctx → ValResult → List ValResult
  | _, _, .err => [.err]
  | .empty, _, .ok _ => []
  | .int n, _, .ok _ => [.ok (.int n)]
  | .var x, c, .ok _ => [c x]
  | .id, _, .ok u => [.ok u]
  | .iter, _, .ok (.arr vs) => vs.map ValResult.ok
  | .iter, _, .ok (.bool _) => [.err]
  | .iter, _, .ok (.int _) => [.err]
  | .index f, c, .ok u => (evalCore f c (.ok u)).map fun i ↦ indexVal (.ok u) i
  | .arr f, c, .ok u => collectArrayList (evalCore f c (.ok u))
  | .tryOpt f, c, .ok u =>
    (evalCore f c (.ok u)).flatMap fun x ↦ match x with | .err => [] | .ok w => [.ok w]
  | .pipe f g, c, .ok u => (evalCore f c (.ok u)).flatMap fun x ↦ evalCore g c x
  | .comma f g, c, .ok u => evalCore f c (.ok u) ++ evalCore g c (.ok u)
  | .update μ σ, c, .ok u => evalCoreUpdate μ (evalCore σ c) c (.ok u)
  | .or f g, c, .ok u =>
    (evalCore f c (.ok u)).flatMap fun x ↦
      iteList x (.bool true) [.ok (.bool true)] (evalCore g c (.ok u))
  | .and f g, c, .ok u =>
    (evalCore f c (.ok u)).flatMap fun x ↦
      iteList x (.bool false) [.ok (.bool false)] (evalCore g c (.ok u))
  | .cart op f g, c, .ok u =>
    (evalCore f c (.ok u)).flatMap fun x ↦
      (evalCore g c (.ok u)).map fun y ↦ op.eval x y
  | .ite cond t e, c, .ok u =>
    (evalCore cond c (.ok u)).flatMap fun x ↦
      iteList x (.bool true) (evalCore t c (.ok u)) (evalCore e c (.ok u))
  | .bind f x g, c, .ok u =>
    (evalCore f c (.ok u)).flatMap fun val ↦ evalCore g (Function.update c x val) (.ok u)
  | .fold kind xs x init body, c, .ok u =>
    (evalCore init c (.ok u)).flatMap fun i ↦
      evalFoldList kind (evalCore xs c (.ok u)) i fun acc val ↦
        evalCore body (Function.update c x val) acc

/-- Executable update interpreter for definition-free `CoreFilter`s (`main.tex:760-788`). -/
@[expose] public def evalCoreUpdate :
    CoreFilter → (ValResult → List ValResult) → Ctx → ValResult → List ValResult
  | _, _, _, .err => [.err]
  | .empty, _, _, .ok u => [.ok u]
  | .id, upd, _, .ok u => upd (.ok u)
  | .pipe f g, upd, c, .ok u => evalCoreUpdate f (evalCoreUpdate g upd c) c (.ok u)
  | .comma f g, upd, c, .ok u => (evalCoreUpdate f upd c (.ok u)).flatMap (evalCoreUpdate g upd c)
  | .bind f x g, upd, c, .ok u =>
    evalFoldList .reduce (evalCore f c (.ok u)) (.ok u) fun acc val ↦
      evalCoreUpdate g upd (Function.update c x val) acc
  | .ite cond t e, upd, c, .ok u =>
    evalFoldList .reduce (evalCore cond c (.ok u)) (.ok u) fun acc b ↦
      iteList b (.bool true) (evalCoreUpdate t upd c acc) (evalCoreUpdate e upd c acc)
  | .index f, upd, c, .ok u =>
    evalFoldList .reduce (evalCore f c (.ok u)) (.ok u) fun acc idx ↦
      updateIndexList upd acc idx
  | .iter, upd, _, .ok (.arr vs) => collectArrayList ((vs.map ValResult.ok).flatMap upd)
  | .iter, _, _, .ok (.bool _) => [.err]
  | .iter, _, _, .ok (.int _) => [.err]
  | .int _, _, _, .ok _ => [.err]
  | .var _, _, _, .ok _ => [.err]
  | .arr _, _, _, .ok _ => [.err]
  | .tryOpt _, _, _, .ok _ => [.err]
  | .update _ _, _, _, .ok _ => [.err]
  | .or _ _, _, _, .ok _ => [.err]
  | .and _ _, _, _, .ok _ => [.err]
  | .cart _ _ _, _, _, .ok _ => [.err]
  | .fold _ _ _ _ _, _, _, .ok _ => [.err]
end

/-- `evalCore` propagates `.err`. -/
@[simp] public theorem evalCore_err (f : CoreFilter) (c : Ctx) :
    evalCore f c .err = [.err] := by
  cases f <;> rfl

/-- `evalCore` on concatenation `f, g`. -/
public theorem evalCore_comma (f g : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.comma f g) c (.ok u) = evalCore f c (.ok u) ++ evalCore g c (.ok u) := rfl

/-- `evalCore` on Cartesian operator `f ∘ g`. -/
public theorem evalCore_cart (op : CartOp) (f g : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.cart op f g) c (.ok u) =
      (evalCore f c (.ok u)).flatMap fun x ↦ (evalCore g c (.ok u)).map fun y ↦ op.eval x y := rfl

/-- `evalCore` on update `μ |= σ`. -/
public theorem evalCore_update (μ σ : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.update μ σ) c (.ok u) = evalCoreUpdate μ (evalCore σ c) c (.ok u) := rfl

/-- `evalCore` on variable binding `f as $x | g`. -/
public theorem evalCore_bind (f : CoreFilter) (x : VarName) (g : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.bind f x g) c (.ok u) =
      (evalCore f c (.ok u)).flatMap fun val ↦ evalCore g (Function.update c x val) (.ok u) := rfl

/-- `evalCoreUpdate` on `empty`. -/
@[simp] public theorem evalCoreUpdate_empty (upd : ValResult → List ValResult) (c : Ctx) (u : Val) :
    evalCoreUpdate .empty upd c (.ok u) = [.ok u] := rfl

/-- `evalCoreUpdate` on `.`. -/
@[simp] public theorem evalCoreUpdate_id (upd : ValResult → List ValResult) (c : Ctx) (u : Val) :
    evalCoreUpdate .id upd c (.ok u) = upd (.ok u) := rfl

/-- `evalCoreUpdate` on `.[]` for an array input. -/
public theorem evalCoreUpdate_iter_arr (upd : ValResult → List ValResult) (c : Ctx)
    (vs : List Val) :
    evalCoreUpdate .iter upd c (.ok (.arr vs)) =
      collectArrayList ((vs.map ValResult.ok).flatMap upd) := rfl

/-- `evalCoreUpdate` on `.[]` for a boolean input. -/
@[simp] public theorem evalCoreUpdate_iter_bool (upd : ValResult → List ValResult) (c : Ctx)
    (b : Bool) :
    evalCoreUpdate .iter upd c (.ok (.bool b)) = [.err] := rfl

/-- `evalCoreUpdate` on `.[]` for an integer input. -/
@[simp] public theorem evalCoreUpdate_iter_int (upd : ValResult → List ValResult) (c : Ctx)
    (n : ℤ) :
    evalCoreUpdate .iter upd c (.ok (.int n)) = [.err] := rfl

private theorem LazyStream.ofList_map_eq_bind {α β : Type*} (l : List α) (f : α → β) :
    (LazyStream.ofList l).bind (fun a ↦ LazyStream.singleton (f a)) =
      LazyStream.ofList (l.map f) := by
  have hfn : (fun a ↦ LazyStream.singleton (f a)) = fun a ↦ LazyStream.ofList [f a] :=
    funext fun a ↦ (LazyStream.ofList_singleton (f a)).symm
  rw [hfn, ← LazyStream.ofList_flatMap]
  congr 1
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem evalUpdateDenot_nonPath_err (env : DefEnv) (μ : Filter)
    (hfuel : ∀ n (upd : ValResult → PartialStream ValResult) c u,
      evalUpdateFuel env n μ upd c (.ok u) = .singleton .err)
    (upd : ValResult → List ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env μ (fun x ↦ LazyStream.ofList (upd x)) c (.ok u) =
      LazyStream.ofList [.err] := by
  rw [LazyStream.ofList_singleton]
  have h := ωSup_evalUpdateFuel_eq env μ (fun _ x ↦ PartialStream.ofList (upd x))
    (fun _ _ _ _ ↦ le_refl _) (fun x ↦ LazyStream.ofList (upd x))
    (fun x ↦ by simp [LazyStream.ωSup_const]) c (.ok u)
  rw [← h]
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by
    simp [hfuel n]

private theorem evalDenot_and_update_coreFilter (env : DefEnv) :
    ∀ (cf : CoreFilter) (c : Ctx) (v : ValResult),
      evalDenot env cf.toFilter c v = LazyStream.ofList (evalCore cf c v) ∧
      ∀ upd : ValResult → List ValResult,
        evalUpdateDenot env cf.toFilter (fun x ↦ LazyStream.ofList (upd x)) c v =
          LazyStream.ofList (evalCoreUpdate cf upd c v)
  | _, _, .err =>
    ⟨by simp only [evalDenot_err, evalCore, LazyStream.ofList_singleton],
     fun _ ↦ by simp only [evalUpdateDenot_err, evalCoreUpdate, LazyStream.ofList_singleton]⟩
  | .empty, _, .ok _ =>
    ⟨by simp only [CoreFilter.toFilter, evalDenot_empty, evalCore, LazyStream.ofList_nil],
     fun _ ↦ by
       simp only [CoreFilter.toFilter, evalUpdateDenot_empty, evalCoreUpdate,
         LazyStream.ofList_singleton]⟩
  | .int _, c, .ok u =>
    ⟨by simp only [CoreFilter.toFilter, evalDenot_int, evalCore, LazyStream.ofList_singleton],
     fun upd ↦ evalUpdateDenot_nonPath_err env _
       (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
  | .var _, c, .ok u =>
    ⟨by simp only [CoreFilter.toFilter, evalDenot_var, evalCore, LazyStream.ofList_singleton],
     fun upd ↦ evalUpdateDenot_nonPath_err env _
       (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
  | .id, _, .ok _ =>
    ⟨by simp only [CoreFilter.toFilter, evalDenot_id, evalCore, LazyStream.ofList_singleton],
     fun _ ↦ by simp only [CoreFilter.toFilter, evalUpdateDenot_id, evalCoreUpdate]⟩
  | .iter, _, .ok u =>
    ⟨by cases u with
        | bool _ =>
          simp only [CoreFilter.toFilter, evalDenot_iter_bool, evalCore,
            LazyStream.ofList_singleton]
        | int _ =>
          simp only [CoreFilter.toFilter, evalDenot_iter_int, evalCore,
            LazyStream.ofList_singleton]
        | arr _ =>
          simp only [CoreFilter.toFilter, evalDenot_iter_arr, evalCore],
     fun upd ↦ by
       cases u with
       | bool _ =>
         simp only [CoreFilter.toFilter, evalUpdateDenot_iter_bool, evalCoreUpdate,
           LazyStream.ofList_singleton]
       | int _ =>
         simp only [CoreFilter.toFilter, evalUpdateDenot_iter_int, evalCoreUpdate,
           LazyStream.ofList_singleton]
       | arr vs =>
         simp only [CoreFilter.toFilter, evalCoreUpdate, evalUpdateDenot_iter_arr]
         rw [← LazyStream.ofList_flatMap, collectArrayLazy_ofList_eq]⟩
  | .index f, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    refine ⟨?_, fun upd ↦ ?_⟩
    · simp only [CoreFilter.toFilter, evalCore, evalDenot_index, hf,
        LazyStream.ofList_map_eq_bind]
    · simp only [CoreFilter.toFilter, evalCoreUpdate, evalUpdateDenot_index, hf]
      rw [evalFoldLazy_congr_step .reduce _ _ (fun a i ↦ updateIndexLazy_ofList_eq upd a i),
        evalFoldLazy_ofList_eq]
  | .arr f, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    exact ⟨by simp [CoreFilter.toFilter, evalCore, hf, collectArrayLazy_ofList_eq],
      fun upd ↦ evalUpdateDenot_nonPath_err env _
        (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
  | .tryOpt f, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    refine ⟨?_, fun upd ↦ evalUpdateDenot_nonPath_err env _
      (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
    simp only [CoreFilter.toFilter, evalCore, evalDenot_tryOpt, hf, LazyStream.ofList_flatMap]
    exact LazyStream.bind_congr_fun fun x ↦ by
      cases x with
      | err => exact LazyStream.ofList_nil.symm
      | ok w => exact (LazyStream.ofList_singleton (ValResult.ok w)).symm
  | .pipe f g, c, .ok u => by
    have hf := evalDenot_and_update_coreFilter env f c (.ok u)
    have hg : ∀ x, evalDenot env g.toFilter c x = LazyStream.ofList (evalCore g c x) :=
      fun x ↦ (evalDenot_and_update_coreFilter env g c x).1
    refine ⟨?_, fun upd ↦ ?_⟩
    · simp only [CoreFilter.toFilter, evalCore, evalDenot_pipe, hf.1]
      rw [LazyStream.bind_congr_fun hg, ← LazyStream.ofList_flatMap]
    · simp only [CoreFilter.toFilter, evalCoreUpdate, evalUpdateDenot_pipe]
      have hgu : evalUpdateDenot env g.toFilter (fun x ↦ LazyStream.ofList (upd x)) c =
          fun x ↦ LazyStream.ofList (evalCoreUpdate g upd c x) :=
        funext fun x ↦ (evalDenot_and_update_coreFilter env g c x).2 upd
      rw [hgu]
      exact hf.2 (evalCoreUpdate g upd c)
  | .comma f g, c, .ok u => by
    have hf := evalDenot_and_update_coreFilter env f c (.ok u)
    have hg := evalDenot_and_update_coreFilter env g c (.ok u)
    refine ⟨by simp [CoreFilter.toFilter, evalCore, hf.1, hg.1, LazyStream.ofList_append],
      fun upd ↦ ?_⟩
    simp only [CoreFilter.toFilter, evalCoreUpdate, evalUpdateDenot_comma, hf.2 upd]
    have hgu : evalUpdateDenot env g.toFilter (fun x ↦ LazyStream.ofList (upd x)) c =
        fun x ↦ LazyStream.ofList (evalCoreUpdate g upd c x) :=
      funext fun x ↦ (evalDenot_and_update_coreFilter env g c x).2 upd
    rw [hgu, ← LazyStream.ofList_flatMap]
  | .update μ σ, c, .ok u => by
    have hσ : evalDenot env σ.toFilter c = fun x ↦ LazyStream.ofList (evalCore σ c x) :=
      funext fun x ↦ (evalDenot_and_update_coreFilter env σ c x).1
    have hμ := (evalDenot_and_update_coreFilter env μ c (.ok u)).2 (evalCore σ c)
    exact ⟨by simp only [CoreFilter.toFilter, evalCore, evalDenot_update, hσ, hμ],
      fun upd ↦ evalUpdateDenot_nonPath_err env _
        (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
  | .or f g, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    have hg := (evalDenot_and_update_coreFilter env g c (.ok u)).1
    refine ⟨?_, fun upd ↦ evalUpdateDenot_nonPath_err env _
      (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
    simp only [CoreFilter.toFilter, evalCore, evalDenot_or, hf, hg]
    rw [LazyStream.bind_congr_fun fun x ↦ by
      rw [← LazyStream.ofList_singleton, iteLazy_ofList_eq], ← LazyStream.ofList_flatMap]
  | .and f g, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    have hg := (evalDenot_and_update_coreFilter env g c (.ok u)).1
    refine ⟨?_, fun upd ↦ evalUpdateDenot_nonPath_err env _
      (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
    simp only [CoreFilter.toFilter, evalCore, evalDenot_and, hf, hg]
    rw [LazyStream.bind_congr_fun fun x ↦ by
      rw [← LazyStream.ofList_singleton, iteLazy_ofList_eq], ← LazyStream.ofList_flatMap]
  | .cart op f g, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    have hg := (evalDenot_and_update_coreFilter env g c (.ok u)).1
    refine ⟨?_, fun upd ↦ evalUpdateDenot_nonPath_err env _
      (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
    simp only [CoreFilter.toFilter, evalCore, evalDenot_cart, hf, hg]
    rw [LazyStream.bind_congr_fun fun x ↦ LazyStream.ofList_map_eq_bind _ _,
      ← LazyStream.ofList_flatMap]
  | .ite cond t e, c, .ok u => by
    have hc := (evalDenot_and_update_coreFilter env cond c (.ok u)).1
    have ht := (evalDenot_and_update_coreFilter env t c (.ok u)).1
    have he := (evalDenot_and_update_coreFilter env e c (.ok u)).1
    refine ⟨?_, fun upd ↦ ?_⟩
    · simp only [CoreFilter.toFilter, evalCore, evalDenot_ite, hc, ht, he]
      rw [LazyStream.bind_congr_fun fun x ↦ iteLazy_ofList_eq x (.bool true) _ _,
        ← LazyStream.ofList_flatMap]
    · simp only [CoreFilter.toFilter, evalCoreUpdate, evalUpdateDenot_ite, hc]
      rw [evalFoldLazy_congr_step .reduce _ _ (fun acc b ↦ by
        rw [(evalDenot_and_update_coreFilter env t c acc).2 upd,
          (evalDenot_and_update_coreFilter env e c acc).2 upd,
          iteLazy_ofList_eq b (.bool true) _ _]),
        evalFoldLazy_ofList_eq]
  | .bind f x g, c, .ok u => by
    have hf := (evalDenot_and_update_coreFilter env f c (.ok u)).1
    refine ⟨?_, fun upd ↦ ?_⟩
    · simp only [CoreFilter.toFilter, evalCore, evalDenot_bind, hf]
      rw [LazyStream.bind_congr_fun fun val ↦
        (evalDenot_and_update_coreFilter env g (Function.update c x val) (.ok u)).1,
        ← LazyStream.ofList_flatMap]
    · simp only [CoreFilter.toFilter, evalCoreUpdate, evalUpdateDenot_bind, hf]
      rw [evalFoldLazy_congr_step .reduce _ _ (fun acc val ↦
        (evalDenot_and_update_coreFilter env g (Function.update c x val) acc).2 upd),
        evalFoldLazy_ofList_eq]
  | .fold kind xs x init body, c, .ok u => by
    have hxs := (evalDenot_and_update_coreFilter env xs c (.ok u)).1
    have hinit := (evalDenot_and_update_coreFilter env init c (.ok u)).1
    refine ⟨?_, fun upd ↦ evalUpdateDenot_nonPath_err env _
      (fun n _ _ _ ↦ by cases n <;> rfl) upd c u⟩
    simp only [CoreFilter.toFilter, evalCore, evalDenot_fold, hxs, hinit]
    rw [LazyStream.bind_congr_fun fun i ↦ by
      rw [evalFoldLazy_congr_step kind _ i (fun acc val ↦
        (evalDenot_and_update_coreFilter env body (Function.update c x val) acc).1),
        evalFoldLazy_ofList_eq],
      ← LazyStream.ofList_flatMap]

/-- **Interpreter Soundness and Completeness** (`main.tex:933-937`): on every definition-free
`CoreFilter`, `evalCore` coincides identically with `evalDenot` (and hence always terminates). -/
public theorem evalDenot_coreFilter (env : DefEnv) (cf : CoreFilter) (c : Ctx) (v : ValResult) :
    evalDenot env cf.toFilter c v = LazyStream.ofList (evalCore cf c v) :=
  (evalDenot_and_update_coreFilter env cf c v).1

/-- Update counterpart of `evalDenot_coreFilter`. -/
public theorem evalUpdateDenot_coreFilter (env : DefEnv) (μ : CoreFilter)
    (upd : ValResult → List ValResult) (c : Ctx) (v : ValResult) :
    evalUpdateDenot env μ.toFilter (fun x ↦ LazyStream.ofList (upd x)) c v =
      LazyStream.ofList (evalCoreUpdate μ upd c v) :=
  (evalDenot_and_update_coreFilter env μ c v).2 upd

/-! ### Acyclic Definition Inlining (`main.tex:925-931`) -/

/-- One-level definition-inlining step parameterized by a handler for recursive call expansion. -/
@[expose] public def inlineStep (env : DefEnv) (onCall : Filter → Option CoreFilter) :
    Filter → Option CoreFilter
  | .empty => some .empty
  | .int n => some (.int n)
  | .var x => some (.var x)
  | .id => some .id
  | .iter => some .iter
  | .index f => (inlineStep env onCall f).map .index
  | .arr f => (inlineStep env onCall f).map .arr
  | .tryOpt f => (inlineStep env onCall f).map .tryOpt
  | .pipe f g => do return .pipe (← inlineStep env onCall f) (← inlineStep env onCall g)
  | .comma f g => do return .comma (← inlineStep env onCall f) (← inlineStep env onCall g)
  | .update μ σ => do return .update (← inlineStep env onCall μ) (← inlineStep env onCall σ)
  | .or f g => do return .or (← inlineStep env onCall f) (← inlineStep env onCall g)
  | .and f g => do return .and (← inlineStep env onCall f) (← inlineStep env onCall g)
  | .cart op f g => do return .cart op (← inlineStep env onCall f) (← inlineStep env onCall g)
  | .ite cond t e => do
    return .ite (← inlineStep env onCall cond) (← inlineStep env onCall t)
      (← inlineStep env onCall e)
  | .bind f x g => do return .bind (← inlineStep env onCall f) x (← inlineStep env onCall g)
  | .fold kind xs x init body => do
    return .fold kind (← inlineStep env onCall xs) x (← inlineStep env onCall init)
      (← inlineStep env onCall body)
  | .call name args =>
    match env name with
    | none => none
    | some d =>
      if d.params.length = args.length then
        onCall (d.body.substParams d.params args)
      else none

/-- Fuel-bounded inlining of non-recursive filter definitions (`main.tex:925-931`), eliminating all
`.call` nodes into a single definition-free `CoreFilter`. -/
@[expose] public def inlineDefs (env : DefEnv) : ℕ → Filter → Option CoreFilter
  | 0, f => inlineStep env (fun _ ↦ none) f
  | k + 1, f => inlineStep env (inlineDefs env k) f

private theorem inlineStep_sound (env : DefEnv) (onCall : Filter → Option CoreFilter)
    (hon : ∀ f cf, onCall f = some cf →
      FilterEquiv env f cf.toFilter ∧
      ∀ upd c v, evalUpdateDenot env f upd c v = evalUpdateDenot env cf.toFilter upd c v) :
    ∀ (f : Filter) (cf : CoreFilter), inlineStep env onCall f = some cf →
      FilterEquiv env f cf.toFilter ∧
      ∀ upd c v, evalUpdateDenot env f upd c v = evalUpdateDenot env cf.toFilter upd c v
  | .empty, cf, h => by
    simp only [inlineStep, Option.some.injEq] at h; subst h
    exact ⟨FilterEquiv.refl _ _, fun _ _ _ ↦ rfl⟩
  | .int n, cf, h => by
    simp only [inlineStep, Option.some.injEq] at h; subst h
    exact ⟨FilterEquiv.refl _ _, fun _ _ _ ↦ rfl⟩
  | .var x, cf, h => by
    simp only [inlineStep, Option.some.injEq] at h; subst h
    exact ⟨FilterEquiv.refl _ _, fun _ _ _ ↦ rfl⟩
  | .id, cf, h => by
    simp only [inlineStep, Option.some.injEq] at h; subst h
    exact ⟨FilterEquiv.refl _ _, fun _ _ _ ↦ rfl⟩
  | .iter, cf, h => by
    simp only [inlineStep, Option.some.injEq] at h; subst h
    exact ⟨FilterEquiv.refl _ _, fun _ _ _ ↦ rfl⟩
  | .index f, cf, h => by
    simp only [inlineStep, Option.map_eq_some_iff] at h
    obtain ⟨cf₁, h1, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u)]
  | .arr f, cf, h => by
    simp only [inlineStep, Option.map_eq_some_iff] at h
    obtain ⟨cf₁, h1, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .tryOpt f, cf, h => by
    simp only [inlineStep, Option.map_eq_some_iff] at h
    obtain ⟨cf₁, h1, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .pipe f g, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon g cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalDenot_pipe, ih₁.1 c (.ok u)]
        exact LazyStream.bind_congr_fun fun x ↦ ih₂.1 c x
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalUpdateDenot_pipe]
        have hgu : evalUpdateDenot env g upd c = evalUpdateDenot env cf₂.toFilter upd c :=
          funext fun x ↦ ih₂.2 upd c x
        rw [hgu, ih₁.2 _ c (.ok u)]
  | .comma f g, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon g cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u), ih₂.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalUpdateDenot_comma, ih₁.2 upd c (.ok u)]
        exact LazyStream.bind_congr_fun fun x ↦ ih₂.2 upd c x
  | .update μ σ, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon μ cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon σ cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · simp only [CoreFilter.toFilter, evalDenot_update]
      have hσ : evalDenot env σ c = evalDenot env cf₂.toFilter c := funext fun x ↦ ih₂.1 c x
      rw [hσ, ih₁.2 _ c v]
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .or f g, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon g cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u), ih₂.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .and f g, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon g cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u), ih₂.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .cart op f g, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon g cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u), ih₂.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .ite cond t e, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, cf₃, h3, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon cond cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon t cf₂ h2
    have ih₃ := inlineStep_sound env onCall hon e cf₃ h3
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u => simp [CoreFilter.toFilter, ih₁.1 c (.ok u), ih₂.1 c (.ok u), ih₃.1 c (.ok u)]
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalUpdateDenot_ite, ih₁.1 c (.ok u)]
        exact evalFoldLazy_congr_step .reduce _ _ fun acc b ↦ by
          rw [ih₂.2 upd c acc, ih₃.2 upd c acc]
  | .bind f x g, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon f cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon g cf₂ h2
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalDenot_bind, ih₁.1 c (.ok u)]
        exact LazyStream.bind_congr_fun fun val ↦ ih₂.1 (Function.update c x val) (.ok u)
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalUpdateDenot_bind, ih₁.1 c (.ok u)]
        exact evalFoldLazy_congr_step .reduce _ _ fun acc val ↦
          ih₂.2 upd (Function.update c x val) acc
  | .fold kind xs x init body, cf, h => by
    simp only [inlineStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cf₁, h1, cf₂, h2, cf₃, h3, rfl⟩ := h
    have ih₁ := inlineStep_sound env onCall hon xs cf₁ h1
    have ih₂ := inlineStep_sound env onCall hon init cf₂ h2
    have ih₃ := inlineStep_sound env onCall hon body cf₃ h3
    refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
    · cases v with
      | err => simp
      | ok u =>
        simp only [CoreFilter.toFilter, evalDenot_fold, ih₁.1 c (.ok u), ih₂.1 c (.ok u)]
        refine LazyStream.bind_congr_fun fun i ↦
          evalFoldLazy_congr_step kind _ i fun acc val ↦
            ih₃.1 (Function.update c x val) acc
    · cases v with
      | err => simp
      | ok u =>
        exact evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦ by simp [CoreFilter.toFilter]
  | .call name args, cf, h => by
    simp only [inlineStep] at h
    cases hd : env name with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split_ifs at h with hlen
      obtain ⟨hev, hup⟩ := hon (d.body.substParams d.params args) cf h
      refine ⟨fun c v ↦ ?_, fun upd c v ↦ ?_⟩
      · cases v with
        | err => simp
        | ok u => rw [evalDenot_call env name args d hd hlen c u, hev c (.ok u)]
      · cases v with
        | err => simp
        | ok u => rw [evalUpdateDenot_call env name args d hd hlen upd c u, hup upd c (.ok u)]

/-- **Soundness of Acyclic Definition Inlining** (`main.tex:925-931`): whenever `inlineDefs`
succeeds with `cf`, the original filter `f` is semantically equivalent to `cf.toFilter` and
evaluates identically via `evalCore`. -/
public theorem evalDenot_of_inlineDefs (env : DefEnv) (fuel : ℕ) (f : Filter) (cf : CoreFilter)
    (h : inlineDefs env fuel f = some cf) :
    FilterEquiv env f cf.toFilter ∧
    ∀ c v, evalDenot env f c v = LazyStream.ofList (evalCore cf c v) := by
  have hall : ∀ n f cf, inlineDefs env n f = some cf →
      FilterEquiv env f cf.toFilter ∧
      ∀ upd c v, evalUpdateDenot env f upd c v = evalUpdateDenot env cf.toFilter upd c v := by
    intro n
    induction n with
    | zero =>
      exact inlineStep_sound env (fun _ ↦ none) (fun _ _ h0 ↦ by cases h0)
    | succ k ih =>
      exact inlineStep_sound env (inlineDefs env k) ih
  have heq := (hall fuel f cf h).1
  exact ⟨heq, fun c v ↦ (heq c v).trans (evalDenot_coreFilter env cf c v)⟩

/-- Non-vacuity witness for `inlineDefs`: `0 as $x | f($x)` in `shadowEnv` (`main.tex:551-558`)
inlines in 1 step to a definition-free `CoreFilter` evaluating to `[.ok (.int 0)]`. -/
public theorem inlineDefs_shadowEnv_witness :
    ∃ cf : CoreFilter,
      inlineDefs shadowEnv 1 (.bind (.int 0) "x" (.call "f" [.var "x"])) = some cf ∧
      evalCore cf emptyCtx (.ok (.int 0)) = [.ok (.int 0)] := by
  let x' := freshVar (Filter.allVarsList [.var "x"] ∪
    (Filter.bind (.int 1) "x" (.call "g" [])).allVars ∪
    (Filter.call "g" []).allVars ∪
    (Filter.call "g" []).allVars.image (fun x ↦ x))
  let cf : CoreFilter := .bind (.int 0) "x" (.bind (.int 1) x' (.var "x"))
  have hcf : inlineDefs shadowEnv 1 (.bind (.int 0) "x" (.call "f" [.var "x"])) = some cf := by
    simp only [inlineDefs, inlineStep, shadowEnv_f, shadowDef_params, shadowDef_body,
      List.length_cons, List.length_nil, ↓reduceIte, Filter.substParams_eq_subst,
      Filter.subst_bind, Filter.subst_int, Filter.subst_call_nil, lookupParam_cons,
      Option.getD_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, cf, x']
  refine ⟨cf, hcf, ?_⟩
  have h := (evalDenot_of_inlineDefs shadowEnv 1 _ cf hcf).2 emptyCtx (.ok (.int 0))
  have h0 := example_capture_avoiding_vs_naive.1
  rw [h0, ← LazyStream.ofList_singleton] at h
  exact (LazyStream.ofList_injective h).symm

/-! ### De Bruijn Indexed AST and List Context (`main.tex:915-920`) -/

/-- De Bruijn indexed filter AST matching `jaq`'s internal filter representation
(`main.tex:915-920`), where variables are natural-number indices into a list context. -/
public inductive DBFilter : Type where
  | empty
  | int (n : ℤ)
  | var (idx : ℕ)
  | id
  | iter
  | index (f : DBFilter)
  | arr (f : DBFilter)
  | tryOpt (f : DBFilter)
  | pipe (f g : DBFilter)
  | comma (f g : DBFilter)
  | update (μ σ : DBFilter)
  | or (f g : DBFilter)
  | and (f g : DBFilter)
  | cart (op : CartOp) (f g : DBFilter)
  | ite (cond t e : DBFilter)
  | bind (f g : DBFilter)
  | fold (kind : FoldKind) (xs init body : DBFilter)
  deriving Repr

/-- Look up the 0-based de Bruijn index of variable `x` in scope stack `Γ`. -/
@[expose] public def lookupIdx : List VarName → VarName → Option ℕ
  | [], _ => none
  | y :: Γ, x => if x = y then some 0 else (lookupIdx Γ x).map (· + 1)

/-- Compile a named `CoreFilter` to a de Bruijn indexed `DBFilter` under scope stack `Γ`
(`main.tex:915-920`). -/
@[expose] public def compileDB (Γ : List VarName) : CoreFilter → Option DBFilter
  | .empty => some .empty
  | .int n => some (.int n)
  | .var x => (lookupIdx Γ x).map .var
  | .id => some .id
  | .iter => some .iter
  | .index f => (compileDB Γ f).map .index
  | .arr f => (compileDB Γ f).map .arr
  | .tryOpt f => (compileDB Γ f).map .tryOpt
  | .pipe f g => do return .pipe (← compileDB Γ f) (← compileDB Γ g)
  | .comma f g => do return .comma (← compileDB Γ f) (← compileDB Γ g)
  | .update μ σ => do return .update (← compileDB Γ μ) (← compileDB Γ σ)
  | .or f g => do return .or (← compileDB Γ f) (← compileDB Γ g)
  | .and f g => do return .and (← compileDB Γ f) (← compileDB Γ g)
  | .cart op f g => do return .cart op (← compileDB Γ f) (← compileDB Γ g)
  | .ite cond t e => do return .ite (← compileDB Γ cond) (← compileDB Γ t) (← compileDB Γ e)
  | .bind f x g => do return .bind (← compileDB Γ f) (← compileDB (x :: Γ) g)
  | .fold kind xs x init body => do
    return .fold kind (← compileDB Γ xs) (← compileDB Γ init) (← compileDB (x :: Γ) body)

mutual
/-- De Bruijn interpreter evaluating `DBFilter` with a linked-list context `ctx : List ValResult`
(`main.tex:916-920`). -/
@[expose] public def evalDB : DBFilter → List ValResult → ValResult → List ValResult
  | _, _, .err => [.err]
  | .empty, _, .ok _ => []
  | .int n, _, .ok _ => [.ok (.int n)]
  | .var idx, ctx, .ok _ => [ctx.getD idx .err]
  | .id, _, .ok u => [.ok u]
  | .iter, _, .ok (.arr vs) => vs.map ValResult.ok
  | .iter, _, .ok (.bool _) => [.err]
  | .iter, _, .ok (.int _) => [.err]
  | .index f, ctx, .ok u => (evalDB f ctx (.ok u)).map fun i ↦ indexVal (.ok u) i
  | .arr f, ctx, .ok u => collectArrayList (evalDB f ctx (.ok u))
  | .tryOpt f, ctx, .ok u =>
    (evalDB f ctx (.ok u)).flatMap fun x ↦ match x with | .err => [] | .ok w => [.ok w]
  | .pipe f g, ctx, .ok u => (evalDB f ctx (.ok u)).flatMap fun x ↦ evalDB g ctx x
  | .comma f g, ctx, .ok u => evalDB f ctx (.ok u) ++ evalDB g ctx (.ok u)
  | .update μ σ, ctx, .ok u => evalDBUpdate μ (evalDB σ ctx) ctx (.ok u)
  | .or f g, ctx, .ok u =>
    (evalDB f ctx (.ok u)).flatMap fun x ↦
      iteList x (.bool true) [.ok (.bool true)] (evalDB g ctx (.ok u))
  | .and f g, ctx, .ok u =>
    (evalDB f ctx (.ok u)).flatMap fun x ↦
      iteList x (.bool false) [.ok (.bool false)] (evalDB g ctx (.ok u))
  | .cart op f g, ctx, .ok u =>
    (evalDB f ctx (.ok u)).flatMap fun x ↦
      (evalDB g ctx (.ok u)).map fun y ↦ op.eval x y
  | .ite cond t e, ctx, .ok u =>
    (evalDB cond ctx (.ok u)).flatMap fun x ↦
      iteList x (.bool true) (evalDB t ctx (.ok u)) (evalDB e ctx (.ok u))
  | .bind f g, ctx, .ok u =>
    (evalDB f ctx (.ok u)).flatMap fun val ↦ evalDB g (val :: ctx) (.ok u)
  | .fold kind xs init body, ctx, .ok u =>
    (evalDB init ctx (.ok u)).flatMap fun i ↦
      evalFoldList kind (evalDB xs ctx (.ok u)) i fun acc val ↦
        evalDB body (val :: ctx) acc

/-- Update evaluator for `DBFilter` with list context `ctx`. -/
@[expose] public def evalDBUpdate :
    DBFilter → (ValResult → List ValResult) → List ValResult → ValResult → List ValResult
  | _, _, _, .err => [.err]
  | .empty, _, _, .ok u => [.ok u]
  | .id, upd, _, .ok u => upd (.ok u)
  | .pipe f g, upd, ctx, .ok u => evalDBUpdate f (evalDBUpdate g upd ctx) ctx (.ok u)
  | .comma f g, upd, ctx, .ok u =>
    (evalDBUpdate f upd ctx (.ok u)).flatMap (evalDBUpdate g upd ctx)
  | .bind f g, upd, ctx, .ok u =>
    evalFoldList .reduce (evalDB f ctx (.ok u)) (.ok u) fun acc val ↦
      evalDBUpdate g upd (val :: ctx) acc
  | .ite cond t e, upd, ctx, .ok u =>
    evalFoldList .reduce (evalDB cond ctx (.ok u)) (.ok u) fun acc b ↦
      iteList b (.bool true) (evalDBUpdate t upd ctx acc) (evalDBUpdate e upd ctx acc)
  | .index f, upd, ctx, .ok u =>
    evalFoldList .reduce (evalDB f ctx (.ok u)) (.ok u) fun acc idx ↦
      updateIndexList upd acc idx
  | .iter, upd, _, .ok (.arr vs) => collectArrayList ((vs.map ValResult.ok).flatMap upd)
  | .iter, _, _, .ok (.bool _) => [.err]
  | .iter, _, _, .ok (.int _) => [.err]
  | .int _, _, _, .ok _ => [.err]
  | .var _, _, _, .ok _ => [.err]
  | .arr _, _, _, .ok _ => [.err]
  | .tryOpt _, _, _, .ok _ => [.err]
  | .update _ _, _, _, .ok _ => [.err]
  | .or _ _, _, _, .ok _ => [.err]
  | .and _ _, _, _, .ok _ => [.err]
  | .cart _ _ _, _, _, .ok _ => [.err]
  | .fold _ _ _ _, _, _, .ok _ => [.err]
end

/-- Correspondence between a named context `c : Ctx` and a de Bruijn list context
`ctx : List ValResult` along scope stack `Γ : List VarName`. -/
@[expose] public def CtxMatch (Γ : List VarName) (c : Ctx) (ctx : List ValResult) : Prop :=
  ∀ x i, lookupIdx Γ x = some i → ctx[i]? = some (c x)

private theorem ctxMatch_cons {Γ : List VarName} {c : Ctx} {ctx : List ValResult}
    (hm : CtxMatch Γ c ctx) (x : VarName) (val : ValResult) :
    CtxMatch (x :: Γ) (Function.update c x val) (val :: ctx) := by
  intro y i hi
  simp only [lookupIdx] at hi
  split_ifs at hi with hyx
  · cases hi; subst hyx; simp
  · simp only [Option.map_eq_some_iff] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simpa [Function.update_of_ne hyx] using hm y j hj

private theorem evalDB_and_update_compileDB :
    ∀ (cf : CoreFilter) (Γ : List VarName) (df : DBFilter),
      compileDB Γ cf = some df →
      ∀ (c : Ctx) (ctx : List ValResult), CtxMatch Γ c ctx →
      ∀ (v : ValResult),
        evalDB df ctx v = evalCore cf c v ∧
        ∀ upd, evalDBUpdate df upd ctx v = evalCoreUpdate cf upd c v
  | .empty, _, df, h, _, _, _, v => by
    simp only [compileDB, Option.some.injEq] at h; subst h
    cases v <;> exact ⟨rfl, fun _ ↦ rfl⟩
  | .int _, _, df, h, _, _, _, v => by
    simp only [compileDB, Option.some.injEq] at h; subst h
    cases v <;> exact ⟨rfl, fun _ ↦ rfl⟩
  | .var x, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.map_eq_some_iff] at h
    obtain ⟨idx, hidx, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok _ => exact ⟨by simp [evalDB, evalCore, hm x idx hidx], fun _ ↦ rfl⟩
  | .id, _, df, h, _, _, _, v => by
    simp only [compileDB, Option.some.injEq] at h; subst h
    cases v <;> exact ⟨rfl, fun _ ↦ rfl⟩
  | .iter, _, df, h, _, _, _, v => by
    simp only [compileDB, Option.some.injEq] at h; subst h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u => cases u <;> exact ⟨rfl, fun _ ↦ rfl⟩
  | .index f, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.map_eq_some_iff] at h
    obtain ⟨df₁, h1, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      exact ⟨by simp [evalDB, evalCore, hf], fun _ ↦ by simp [evalDBUpdate, evalCoreUpdate, hf]⟩
  | .arr f, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.map_eq_some_iff] at h
    obtain ⟨df₁, h1, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      exact ⟨by simp [evalDB, evalCore, hf], fun _ ↦ rfl⟩
  | .tryOpt f, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.map_eq_some_iff] at h
    obtain ⟨df₁, h1, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      exact ⟨by simp [evalDB, evalCore, hf], fun _ ↦ rfl⟩
  | .pipe f g, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)
      have hg : ∀ x, evalDB df₂ ctx x = evalCore g c x :=
        fun x ↦ (evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm x).1
      refine ⟨by simp [evalDB, evalCore, hf.1, hg], fun upd ↦ ?_⟩
      have hgu : evalDBUpdate df₂ upd ctx = evalCoreUpdate g upd c :=
        funext fun x ↦ (evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm x).2 upd
      simp only [evalDBUpdate, evalCoreUpdate, hgu, hf.2]
  | .comma f g, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)
      have hg := evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm (.ok u)
      refine ⟨by simp [evalDB, evalCore, hf.1, hg.1], fun upd ↦ ?_⟩
      have hgu : evalDBUpdate df₂ upd ctx = evalCoreUpdate g upd c :=
        funext fun x ↦ (evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm x).2 upd
      simp only [evalDBUpdate, evalCoreUpdate, hf.2, hgu]
  | .update μ σ, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hσ : evalDB df₂ ctx = evalCore σ c :=
        funext fun x ↦ (evalDB_and_update_compileDB σ Γ df₂ h2 c ctx hm x).1
      have hμ := (evalDB_and_update_compileDB μ Γ df₁ h1 c ctx hm (.ok u)).2 (evalCore σ c)
      exact ⟨by simp [evalDB, evalCore, hσ, hμ], fun _ ↦ rfl⟩
  | .or f g, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      have hg := (evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm (.ok u)).1
      exact ⟨by simp [evalDB, evalCore, hf, hg], fun _ ↦ rfl⟩
  | .and f g, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      have hg := (evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm (.ok u)).1
      exact ⟨by simp [evalDB, evalCore, hf, hg], fun _ ↦ rfl⟩
  | .cart op f g, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      have hg := (evalDB_and_update_compileDB g Γ df₂ h2 c ctx hm (.ok u)).1
      exact ⟨by simp [evalDB, evalCore, hf, hg], fun _ ↦ rfl⟩
  | .ite cond t e, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, df₃, h3, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hc := (evalDB_and_update_compileDB cond Γ df₁ h1 c ctx hm (.ok u)).1
      have ht := (evalDB_and_update_compileDB t Γ df₂ h2 c ctx hm (.ok u)).1
      have he := (evalDB_and_update_compileDB e Γ df₃ h3 c ctx hm (.ok u)).1
      refine ⟨by simp [evalDB, evalCore, hc, ht, he], fun upd ↦ ?_⟩
      have hstep : (fun acc b ↦ iteList b (.bool true)
            (evalDBUpdate df₂ upd ctx acc) (evalDBUpdate df₃ upd ctx acc)) =
          (fun acc b ↦ iteList b (.bool true)
            (evalCoreUpdate t upd c acc) (evalCoreUpdate e upd c acc)) :=
        funext fun acc ↦ funext fun b ↦ by
          rw [(evalDB_and_update_compileDB t Γ df₂ h2 c ctx hm acc).2 upd,
            (evalDB_and_update_compileDB e Γ df₃ h3 c ctx hm acc).2 upd]
      simp only [evalDBUpdate, evalCoreUpdate, hc, hstep]
  | .bind f x g, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hf := (evalDB_and_update_compileDB f Γ df₁ h1 c ctx hm (.ok u)).1
      have hg : ∀ val, evalDB df₂ (val :: ctx) (.ok u) =
          evalCore g (Function.update c x val) (.ok u) :=
        fun val ↦ (evalDB_and_update_compileDB g (x :: Γ) df₂ h2
          (Function.update c x val) (val :: ctx) (ctxMatch_cons hm x val) (.ok u)).1
      refine ⟨by simp [evalDB, evalCore, hf, hg], fun upd ↦ ?_⟩
      have hstep : (fun acc val ↦ evalDBUpdate df₂ upd (val :: ctx) acc) =
          (fun acc val ↦ evalCoreUpdate g upd (Function.update c x val) acc) :=
        funext fun acc ↦ funext fun val ↦
          (evalDB_and_update_compileDB g (x :: Γ) df₂ h2
            (Function.update c x val) (val :: ctx) (ctxMatch_cons hm x val) acc).2 upd
      simp only [evalDBUpdate, evalCoreUpdate, hf, hstep]
  | .fold kind xs x init body, Γ, df, h, c, ctx, hm, v => by
    simp only [compileDB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨df₁, h1, df₂, h2, df₃, h3, rfl⟩ := h
    cases v with
    | err => exact ⟨rfl, fun _ ↦ rfl⟩
    | ok u =>
      have hxs := (evalDB_and_update_compileDB xs Γ df₁ h1 c ctx hm (.ok u)).1
      have hinit := (evalDB_and_update_compileDB init Γ df₂ h2 c ctx hm (.ok u)).1
      have hstep : (fun acc val ↦ evalDB df₃ (val :: ctx) acc) =
          (fun acc val ↦ evalCore body (Function.update c x val) acc) :=
        funext fun acc ↦ funext fun val ↦
          (evalDB_and_update_compileDB body (x :: Γ) df₃ h3
            (Function.update c x val) (val :: ctx) (ctxMatch_cons hm x val) acc).1
      exact ⟨by simp [evalDB, evalCore, hxs, hinit, hstep], fun _ ↦ rfl⟩

/-- **De Bruijn Compilation Soundness** (`main.tex:915-920`): compiling a `CoreFilter` to de
Bruijn indices preserves evaluation identically with respect to `evalCore` and `evalDenot`. -/
public theorem evalDB_compileDB (env : DefEnv) (Γ : List VarName) (cf : CoreFilter)
    (df : DBFilter) (h : compileDB Γ cf = some df)
    (c : Ctx) (ctx : List ValResult) (hm : CtxMatch Γ c ctx) (v : ValResult) :
    evalDB df ctx v = evalCore cf c v ∧
    LazyStream.ofList (evalDB df ctx v) = evalDenot env cf.toFilter c v := by
  have heq := (evalDB_and_update_compileDB cf Γ df h c ctx hm v).1
  exact ⟨heq, by rw [heq, evalDenot_coreFilter]⟩

/-- Closed-filter specialization of `evalDB_compileDB` starting from the empty context `[]`. -/
public theorem evalDB_compileDB_closed (env : DefEnv) (cf : CoreFilter) (df : DBFilter)
    (h : compileDB [] cf = some df) (c : Ctx) (v : ValResult) :
    LazyStream.ofList (evalDB df [] v) = evalDenot env cf.toFilter c v :=
  (evalDB_compileDB env [] cf df h c [] (fun _ _ hi ↦ by simp [lookupIdx] at hi) v).2

end Papers.arxiv_2302_10576
