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

public import Papers.arxiv_2302_10576.Helpers

/-!
# Denotational Evaluation Semantics for jq

This module formalizes Section 3.2 (Table 3 evaluation semantics and filter equivalence) of
Michael Färber, *Denotational Semantics and a Fast Interpreter for jq* (`arXiv:2302.10576`).

## Main definitions

- `evalFuel`, `evalUpdateFuel`: computable fuel-indexed evaluators.
- `evalDenot`, `evalUpdateDenot`: ω-CPO denotational semantics `f|^c_v` (`tab:eval-semantics`).
- `FilterEquiv`: semantic equivalence of filters (`main.tex:517-518`).

## Main results

- `evalDenot_err`, `evalDenot_empty` .. `evalDenot_call`, `evalDenot_update`: all evaluation
  equations from Table 3 (`main.tex:592-629`).
- `ωSup_evalUpdateFuel_eq`: ω-continuity bridge for denotational update semantics.
-/

public section

namespace Papers.arxiv_2302_10576

open OmegaCompletePartialOrder

/-! ### Fuel-Indexed and Denotational Semantics (`tab:eval-semantics`, `tab:update-semantics`) -/

mutual
/-- Structural single-level evaluation given call handlers `recEval` and `recUpd`. -/
@[expose] public def evalFuelAt (env : DefEnv)
    (recEval : Filter → Ctx → ValResult → PartialStream ValResult)
    (recUpd : Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult) :
    Filter → Ctx → ValResult → PartialStream ValResult
  | _, _, .err => .singleton .err
  | .empty, _, .ok _ => .nil
  | .int n, _, .ok _ => .singleton (.ok (.int n))
  | .var x, c, .ok _ => .singleton (c x)
  | .id, _, .ok u => .singleton (.ok u)
  | .iter, _, .ok (.arr vs) => PartialStream.ofList (vs.map ValResult.ok)
  | .iter, _, .ok _ => .singleton .err
  | .index f, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind
      (fun i ↦ .singleton (indexVal (.ok u) i))
  | .arr f, c, .ok u =>
    collectArrayFuel (evalFuelAt env recEval recUpd f c (.ok u))
  | .tryOpt f, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind
      (fun x ↦ match x with | .err => .nil | .ok w => .singleton (.ok w))
  | .pipe f g, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind
      (fun x ↦ evalFuelAt env recEval recUpd g c x)
  | .comma f g, c, .ok u =>
    PartialStream.append
      (evalFuelAt env recEval recUpd f c (.ok u))
      (evalFuelAt env recEval recUpd g c (.ok u))
  | .update f g, c, .ok u =>
    evalUpdateFuelAt env recEval recUpd f
      (fun v' ↦ evalFuelAt env recEval recUpd g c v') c (.ok u)
  | .or f g, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind
      (fun x ↦ iteFuel x (.bool true) (.singleton (.ok (.bool true)))
        (evalFuelAt env recEval recUpd g c (.ok u)))
  | .and f g, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind
      (fun x ↦ iteFuel x (.bool false) (.singleton (.ok (.bool false)))
        (evalFuelAt env recEval recUpd g c (.ok u)))
  | .cart op f g, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind fun x ↦
      (evalFuelAt env recEval recUpd g c (.ok u)).bind fun y ↦
        .singleton (op.eval x y)
  | .ite cond t e, c, .ok u =>
    (evalFuelAt env recEval recUpd cond c (.ok u)).bind fun x ↦
      iteFuel x (.bool true)
        (evalFuelAt env recEval recUpd t c (.ok u))
        (evalFuelAt env recEval recUpd e c (.ok u))
  | .call name args, c, .ok u =>
    match env name with
    | some d =>
      if d.params.length = args.length then
        recEval (d.body.substParams d.params args) c (.ok u)
      else
        .singleton .err
    | none => .singleton .err
  | .bind f x g, c, .ok u =>
    (evalFuelAt env recEval recUpd f c (.ok u)).bind fun val ↦
      evalFuelAt env recEval recUpd g (Function.update c x val) (.ok u)
  | .fold kind xs x init body, c, .ok u =>
    let xsStream := evalFuelAt env recEval recUpd xs c (.ok u)
    (evalFuelAt env recEval recUpd init c (.ok u)).bind fun i ↦
      evalFoldFuel kind xsStream i fun acc val ↦
        evalFuelAt env recEval recUpd body (Function.update c x val) acc

/-- Structural single-level update evaluation implementing Table 4 (`main.tex:760-788`). -/
@[expose] public def evalUpdateFuelAt (env : DefEnv)
    (recEval : Filter → Ctx → ValResult → PartialStream ValResult)
    (recUpd : Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult) :
    Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult
  | _, _, _, .err => .singleton .err
  | .empty, _, _, .ok u => .singleton (.ok u)
  | .id, upd, _, .ok u => upd (.ok u)
  | .pipe f g, upd, c, .ok u =>
    evalUpdateFuelAt env recEval recUpd f
      (fun v' ↦ evalUpdateFuelAt env recEval recUpd g upd c v') c (.ok u)
  | .comma f g, upd, c, .ok u =>
    (evalUpdateFuelAt env recEval recUpd f upd c (.ok u)).bind
      (fun v' ↦ evalUpdateFuelAt env recEval recUpd g upd c v')
  | .bind f x g, upd, c, .ok u =>
    evalFoldFuel .reduce (evalFuelAt env recEval recUpd f c (.ok u)) (.ok u) fun acc val ↦
      evalUpdateFuelAt env recEval recUpd g upd (Function.update c x val) acc
  | .ite cond t e, upd, c, .ok u =>
    evalFoldFuel .reduce (evalFuelAt env recEval recUpd cond c (.ok u)) (.ok u) fun acc b ↦
      iteFuel b (.bool true)
        (evalUpdateFuelAt env recEval recUpd t upd c acc)
        (evalUpdateFuelAt env recEval recUpd e upd c acc)
  | .index f, upd, c, .ok u =>
    evalFoldFuel .reduce (evalFuelAt env recEval recUpd f c (.ok u)) (.ok u) fun acc idx ↦
      updateIndexFuel upd acc idx
  | .iter, upd, _, .ok (.arr vs) =>
    collectArrayFuel ((PartialStream.ofList (vs.map ValResult.ok)).bind upd)
  | .iter, _, _, .ok _ => .singleton .err
  | .call name args, upd, c, .ok u =>
    match env name with
    | some d =>
      if d.params.length = args.length then
        recUpd (d.body.substParams d.params args) upd c (.ok u)
      else
        .singleton .err
    | none => .singleton .err
  | _, _, _, .ok _ => .singleton .err
end

mutual
/-- Fuel-indexed filter evaluation. -/
@[expose] public def evalFuel (env : DefEnv) :
    ℕ → Filter → Ctx → ValResult → PartialStream ValResult
  | 0, f, c, v => evalFuelAt env (fun _ _ _ ↦ .div) (fun _ _ _ _ ↦ .div) f c v
  | n + 1, f, c, v => evalFuelAt env (evalFuel env n) (evalUpdateFuel env n) f c v

/-- Fuel-indexed update evaluation. -/
@[expose] public def evalUpdateFuel (env : DefEnv) :
    ℕ → Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult
  | 0, μ, upd, c, v => evalUpdateFuelAt env (fun _ _ _ ↦ .div) (fun _ _ _ _ ↦ .div) μ upd c v
  | n + 1, μ, upd, c, v =>
    evalUpdateFuelAt env (evalFuel env n) (evalUpdateFuel env n) μ upd c v
end

/-- `evalFuel` is strict in `.err`. -/
@[simp] public theorem evalFuel_err (env : DefEnv) (n : ℕ) (f : Filter) (c : Ctx) :
    evalFuel env n f c .err = .singleton .err := by
  cases n <;> simp [evalFuel, evalFuelAt]

/-- `evalFuel` on a variable `$x`. -/
@[simp] public theorem evalFuel_var (env : DefEnv) (n : ℕ) (x : VarName) (c : Ctx) (u : Val) :
    evalFuel env n (.var x) c (.ok u) = .singleton (c x) := by
  cases n <;> rfl

/-- `evalFuel` on a call at fuel `0`. -/
public theorem evalFuel_call_zero (env : DefEnv) (name : FilterName) (args : List Filter)
    (c : Ctx) (u : Val) :
    evalFuel env 0 (.call name args) c (.ok u) =
      match env name with
      | some d => if d.params.length = args.length then .div else .singleton .err
      | none => .singleton .err := rfl

/-- `evalFuel` on a call at fuel `n + 1`. -/
public theorem evalFuel_call_succ (env : DefEnv) (n : ℕ) (name : FilterName) (args : List Filter)
    (c : Ctx) (u : Val) :
    evalFuel env (n + 1) (.call name args) c (.ok u) =
      match env name with
      | some d =>
        if d.params.length = args.length then
          evalFuel env n (d.body.substParams d.params args) c (.ok u)
        else
          .singleton .err
      | none => .singleton .err := rfl

/-- `evalUpdateFuel` is strict in `.err`. -/
@[simp] public theorem evalUpdateFuel_err (env : DefEnv) (n : ℕ) (μ : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) :
    evalUpdateFuel env n μ upd c .err = .singleton .err := by
  cases n <;> simp [evalUpdateFuel, evalUpdateFuelAt]

/-- `evalUpdateFuel` on `empty`. -/
@[simp] public theorem evalUpdateFuel_empty (env : DefEnv) (n : ℕ)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n .empty upd c (.ok u) = .singleton (.ok u) := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `.`. -/
@[simp] public theorem evalUpdateFuel_id (env : DefEnv) (n : ℕ)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n .id upd c (.ok u) = upd (.ok u) := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f | g`. -/
public theorem evalUpdateFuel_pipe (env : DefEnv) (n : ℕ) (f g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.pipe f g) upd c (.ok u) =
      evalUpdateFuel env n f (fun v' ↦ evalUpdateFuel env n g upd c v') c (.ok u) := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f, g`. -/
public theorem evalUpdateFuel_comma (env : DefEnv) (n : ℕ) (f g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.comma f g) upd c (.ok u) =
      (evalUpdateFuel env n f upd c (.ok u)).bind (fun v' ↦ evalUpdateFuel env n g upd c v') := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f as $x | g`. -/
public theorem evalUpdateFuel_bind (env : DefEnv) (n : ℕ) (f : Filter) (x : VarName) (g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.bind f x g) upd c (.ok u) =
      evalFoldFuel .reduce (evalFuel env n f c (.ok u)) (.ok u) fun acc val ↦
        evalUpdateFuel env n g upd (Function.update c x val) acc := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `if cond then t else e`. -/
public theorem evalUpdateFuel_ite (env : DefEnv) (n : ℕ) (cond t e : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.ite cond t e) upd c (.ok u) =
      evalFoldFuel .reduce (evalFuel env n cond c (.ok u)) (.ok u) fun acc b ↦
        iteFuel b (.bool true)
          (evalUpdateFuel env n t upd c acc)
          (evalUpdateFuel env n e upd c acc) := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `.[f]`. -/
public theorem evalUpdateFuel_index (env : DefEnv) (n : ℕ) (f : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.index f) upd c (.ok u) =
      evalFoldFuel .reduce (evalFuel env n f c (.ok u)) (.ok u) fun acc idx ↦
        updateIndexFuel upd acc idx := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `.[]` for an array input. -/
public theorem evalUpdateFuel_iter_arr (env : DefEnv) (n : ℕ)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (vs : List Val) :
    evalUpdateFuel env n .iter upd c (.ok (.arr vs)) =
      collectArrayFuel ((PartialStream.ofList (vs.map ValResult.ok)).bind upd) := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `.[]` for a boolean input. -/
@[simp] public theorem evalUpdateFuel_iter_bool (env : DefEnv) (n : ℕ)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (b : Bool) :
    evalUpdateFuel env n .iter upd c (.ok (.bool b)) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `.[]` for an integer input. -/
@[simp] public theorem evalUpdateFuel_iter_int (env : DefEnv) (n : ℕ)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (k : ℤ) :
    evalUpdateFuel env n .iter upd c (.ok (.int k)) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on a call at fuel `0`. -/
public theorem evalUpdateFuel_call_zero (env : DefEnv) (name : FilterName) (args : List Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env 0 (.call name args) upd c (.ok u) =
      match env name with
      | some d => if d.params.length = args.length then .div else .singleton .err
      | none => .singleton .err := rfl

/-- `evalUpdateFuel` on a call at fuel `n + 1`. -/
public theorem evalUpdateFuel_call_succ (env : DefEnv) (n : ℕ) (name : FilterName)
    (args : List Filter) (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env (n + 1) (.call name args) upd c (.ok u) =
      match env name with
      | some d =>
        if d.params.length = args.length then
          evalUpdateFuel env n (d.body.substParams d.params args) upd c (.ok u)
        else
          .singleton .err
      | none => .singleton .err := rfl

/-- `evalUpdateFuel` on an integer literal yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_int (env : DefEnv) (n : ℕ) (k : ℤ)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.int k) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on a variable yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_var (env : DefEnv) (n : ℕ) (x : VarName)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.var x) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `[f]` yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_arr (env : DefEnv) (n : ℕ) (f : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.arr f) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f?` yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_tryOpt (env : DefEnv) (n : ℕ) (f : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.tryOpt f) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f |= g` yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_update (env : DefEnv) (n : ℕ) (f g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.update f g) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f or g` yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_or (env : DefEnv) (n : ℕ) (f g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.or f g) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f and g` yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_and (env : DefEnv) (n : ℕ) (f g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.and f g) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on `f ∘ g` yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_cart (env : DefEnv) (n : ℕ) (op : CartOp) (f g : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.cart op f g) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

/-- `evalUpdateFuel` on a fold yields `.singleton .err`. -/
@[simp] public theorem evalUpdateFuel_fold (env : DefEnv) (n : ℕ) (kind : FoldKind)
    (xs : Filter) (x : VarName) (init body : Filter)
    (upd : ValResult → PartialStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateFuel env n (.fold kind xs x init body) upd c (.ok u) = .singleton .err := by
  cases n <;> rfl

mutual
/-- Monotonicity of `evalFuelAt` in its call handlers. -/
public theorem evalFuelAt_mono (env : DefEnv)
    {e₁ e₂ : Filter → Ctx → ValResult → PartialStream ValResult}
    {u₁ u₂ : Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult}
    (he : ∀ f c v, e₁ f c v ≤ e₂ f c v)
    (hu : ∀ μ upd₁ upd₂ c v, (∀ x, upd₁ x ≤ upd₂ x) → u₁ μ upd₁ c v ≤ u₂ μ upd₂ c v) :
    ∀ (f : Filter) (c : Ctx) (v : ValResult),
      evalFuelAt env e₁ u₁ f c v ≤ evalFuelAt env e₂ u₂ f c v
  | _, _, .err => by simp [evalFuelAt]
  | .empty, _, .ok _ => le_refl _
  | .int _, _, .ok _ => le_refl _
  | .var _, _, .ok _ => le_refl _
  | .id, _, .ok _ => le_refl _
  | .iter, _, .ok (.arr _) => le_refl _
  | .iter, _, .ok (.bool _) => le_refl _
  | .iter, _, .ok (.int _) => le_refl _
  | .index f, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u)) (fun _ ↦ le_refl _)
  | .arr f, c, .ok u => collectArrayFuel_mono (evalFuelAt_mono env he hu f c (.ok u))
  | .tryOpt f, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u)) (fun _ ↦ le_refl _)
  | .pipe f g, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u))
      (fun x ↦ evalFuelAt_mono env he hu g c x)
  | .comma f g, c, .ok u =>
    PartialStream.append_mono
      (evalFuelAt_mono env he hu f c (.ok u)) (evalFuelAt_mono env he hu g c (.ok u))
  | .update f g, c, .ok u =>
    evalUpdateFuelAt_mono env he hu f _ _ (fun x ↦ evalFuelAt_mono env he hu g c x) c (.ok u)
  | .or f g, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u))
      (fun x ↦ iteFuel_mono x (.bool true) (le_refl _) (evalFuelAt_mono env he hu g c (.ok u)))
  | .and f g, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u))
      (fun x ↦ iteFuel_mono x (.bool false) (le_refl _) (evalFuelAt_mono env he hu g c (.ok u)))
  | .cart _ f g, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u)) fun _ ↦
      PartialStream.bind_mono (evalFuelAt_mono env he hu g c (.ok u)) (fun _ ↦ le_refl _)
  | .ite cond t e, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu cond c (.ok u)) fun x ↦
      iteFuel_mono x (.bool true)
        (evalFuelAt_mono env he hu t c (.ok u)) (evalFuelAt_mono env he hu e c (.ok u))
  | .call name args, c, .ok u => by
    simp only [evalFuelAt]
    cases env name with
    | none => exact le_refl _
    | some d => dsimp only; split_ifs <;> [exact he _ c (.ok u); exact le_refl _]
  | .bind f x g, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu f c (.ok u))
      (fun val ↦ evalFuelAt_mono env he hu g (Function.update c x val) (.ok u))
  | .fold kind xs x init body, c, .ok u =>
    PartialStream.bind_mono (evalFuelAt_mono env he hu init c (.ok u)) fun i ↦
      evalFoldFuel_mono kind (evalFuelAt_mono env he hu xs c (.ok u)) i fun acc val ↦
        evalFuelAt_mono env he hu body (Function.update c x val) acc

/-- Monotonicity of `evalUpdateFuelAt` in its call handlers and RHS update function. -/
public theorem evalUpdateFuelAt_mono (env : DefEnv)
    {e₁ e₂ : Filter → Ctx → ValResult → PartialStream ValResult}
    {u₁ u₂ : Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult}
    (he : ∀ f c v, e₁ f c v ≤ e₂ f c v)
    (hu : ∀ μ upd₁ upd₂ c v, (∀ x, upd₁ x ≤ upd₂ x) → u₁ μ upd₁ c v ≤ u₂ μ upd₂ c v) :
    ∀ (μ : Filter) (upd₁ upd₂ : ValResult → PartialStream ValResult)
      (_ : ∀ x, upd₁ x ≤ upd₂ x) (c : Ctx) (v : ValResult),
      evalUpdateFuelAt env e₁ u₁ μ upd₁ c v ≤ evalUpdateFuelAt env e₂ u₂ μ upd₂ c v
  | _, _, _, _, _, .err => by simp [evalUpdateFuelAt]
  | .empty, _, _, _, _, .ok _ => le_refl _
  | .id, _, _, hupd, _, .ok u => hupd (.ok u)
  | .pipe f g, upd₁, upd₂, hupd, c, .ok u =>
    evalUpdateFuelAt_mono env he hu f _ _
      (fun v' ↦ evalUpdateFuelAt_mono env he hu g upd₁ upd₂ hupd c v') c (.ok u)
  | .comma f g, upd₁, upd₂, hupd, c, .ok u =>
    PartialStream.bind_mono
      (evalUpdateFuelAt_mono env he hu f upd₁ upd₂ hupd c (.ok u))
      (fun v' ↦ evalUpdateFuelAt_mono env he hu g upd₁ upd₂ hupd c v')
  | .bind f x g, upd₁, upd₂, hupd, c, .ok u =>
    evalFoldFuel_mono .reduce (evalFuelAt_mono env he hu f c (.ok u)) (.ok u) fun acc val ↦
      evalUpdateFuelAt_mono env he hu g upd₁ upd₂ hupd (Function.update c x val) acc
  | .ite cond t e, upd₁, upd₂, hupd, c, .ok u =>
    evalFoldFuel_mono .reduce (evalFuelAt_mono env he hu cond c (.ok u)) (.ok u) fun acc b ↦
      iteFuel_mono b (.bool true)
        (evalUpdateFuelAt_mono env he hu t upd₁ upd₂ hupd c acc)
        (evalUpdateFuelAt_mono env he hu e upd₁ upd₂ hupd c acc)
  | .index f, upd₁, upd₂, hupd, c, .ok u =>
    evalFoldFuel_mono .reduce (evalFuelAt_mono env he hu f c (.ok u)) (.ok u) fun acc idx ↦
      updateIndexFuel_mono hupd acc idx
  | .iter, upd₁, upd₂, hupd, _, .ok (.arr _) =>
    collectArrayFuel_mono (PartialStream.bind_mono (le_refl _) hupd)
  | .iter, _, _, _, _, .ok (.bool _) => le_refl _
  | .iter, _, _, _, _, .ok (.int _) => le_refl _
  | .call name args, upd₁, upd₂, hupd, c, .ok u => by
    simp only [evalUpdateFuelAt]
    cases env name with
    | none => exact le_refl _
    | some d => dsimp only; split_ifs <;> [exact hu _ upd₁ upd₂ c (.ok u) hupd; exact le_refl _]
  | .int _, _, _, _, _, .ok _ => le_refl _
  | .var _, _, _, _, _, .ok _ => le_refl _
  | .arr _, _, _, _, _, .ok _ => le_refl _
  | .tryOpt _, _, _, _, _, .ok _ => le_refl _
  | .update _ _, _, _, _, _, .ok _ => le_refl _
  | .or _ _, _, _, _, _, .ok _ => le_refl _
  | .and _ _, _, _, _, _, .ok _ => le_refl _
  | .cart _ _ _, _, _, _, _, .ok _ => le_refl _
  | .fold _ _ _ _ _, _, _, _, _, .ok _ => le_refl _
end

/-- Combined monotonicity of `evalFuel` and `evalUpdateFuel` in fuel `n`. -/
public theorem evalFuel_and_update_mono (env : DefEnv) :
    ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
      (∀ f c v, evalFuel env n₁ f c v ≤ evalFuel env n₂ f c v) ∧
      (∀ μ upd₁ upd₂ c v, (∀ x, upd₁ x ≤ upd₂ x) →
        evalUpdateFuel env n₁ μ upd₁ c v ≤ evalUpdateFuel env n₂ μ upd₂ c v) := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ _
    cases n₂ with
    | zero =>
      exact ⟨fun _ _ _ ↦ le_refl _, fun μ upd₁ upd₂ c v hupd ↦
        evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) (fun _ _ _ _ _ _ ↦ le_refl _)
          μ upd₁ upd₂ hupd c v⟩
    | succ m =>
      exact ⟨fun f c v ↦
          evalFuelAt_mono env (fun _ _ _ ↦ PartialStream.div_le _)
            (fun _ _ _ _ _ _ ↦ PartialStream.div_le _) f c v,
        fun μ upd₁ upd₂ c v hupd ↦
          evalUpdateFuelAt_mono env (fun _ _ _ ↦ PartialStream.div_le _)
            (fun _ _ _ _ _ _ ↦ PartialStream.div_le _) μ upd₁ upd₂ hupd c v⟩
  | succ k ih =>
    intro n₂ hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
    obtain ⟨he, hu⟩ := ih (Nat.le_of_succ_le_succ hle)
    exact ⟨fun f c v ↦ evalFuelAt_mono env he hu f c v,
      fun μ upd₁ upd₂ c v hupd ↦ evalUpdateFuelAt_mono env he hu μ upd₁ upd₂ hupd c v⟩

/-- Monotonicity of `evalFuel` in fuel `n`. -/
public theorem evalFuel_mono (env : DefEnv) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (f : Filter) (c : Ctx) (v : ValResult) :
    evalFuel env n₁ f c v ≤ evalFuel env n₂ f c v :=
  (evalFuel_and_update_mono env h).1 f c v

/-- Monotonicity of `evalUpdateFuel` in fuel `n` and update function `upd`. -/
public theorem evalUpdateFuel_mono (env : DefEnv) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (μ : Filter) {u₁ u₂ : ValResult → PartialStream ValResult} (hu : ∀ x, u₁ x ≤ u₂ x)
    (c : Ctx) (v : ValResult) :
    evalUpdateFuel env n₁ μ u₁ c v ≤ evalUpdateFuel env n₂ μ u₂ c v :=
  (evalFuel_and_update_mono env h).2 μ u₁ u₂ c v hu

/-- Denotational semantics `f|^c_v` (`tab:eval-semantics`, `main.tex:513-518`, `592-629`),
defined as the ω-supremum of the fuel-indexed approximations. -/
public noncomputable def evalDenot (env : DefEnv) (f : Filter) (c : Ctx) (v : ValResult) :
    LazyStream ValResult :=
  ωSup (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c v))
    (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c v)))

/-- Denotational update semantics `(μ |= upd)|^c_v` (`tab:update-semantics`, `main.tex:760-788`). -/
public noncomputable def evalUpdateDenot (env : DefEnv) (μ : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (v : ValResult) :
    LazyStream ValResult :=
  ωSup (mkChain (fun n ↦ LazyStream.ofPartial
      (evalUpdateFuel env n μ (fun x ↦ LazyStream.takePrefix n (upd x)) c v))
    (fun _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env h μ (fun x ↦ LazyStream.takePrefix_mono_nat h (upd x)) c v)))

/-- Two filters `f` and `g` are semantically equivalent under `env` iff `f|^c_v = g|^c_v` for
all contexts `c` and value results `v` (`main.tex:517-518`). -/
@[expose] public def FilterEquiv (env : DefEnv) (f g : Filter) : Prop :=
  ∀ (c : Ctx) (v : ValResult), evalDenot env f c v = evalDenot env g c v

/-- Characterization of `evalDenot` as the ω-supremum of its fuel approximations. -/
public theorem evalDenot_eq_ωSup (env : DefEnv) (f : Filter) (c : Ctx) (v : ValResult) :
    evalDenot env f c v =
      ωSup (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c v))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c v))) := by rfl

/-- Pointwise agreement of fuel approximations implies equality of `evalDenot`. -/
public theorem evalDenot_eq_of_evalFuel_eq {env₁ env₂ : DefEnv} {f₁ f₂ : Filter}
    {c₁ c₂ : Ctx} {v₁ v₂ : ValResult}
    (h : ∀ n, evalFuel env₁ n f₁ c₁ v₁ = evalFuel env₂ n f₂ c₂ v₂) :
    evalDenot env₁ f₁ c₁ v₁ = evalDenot env₂ f₂ c₂ v₂ := by
  unfold evalDenot
  exact LazyStream.ωSup_congr fun n ↦ by simp [h n]

/-- Pointwise agreement of fuel update approximations implies equality of `evalUpdateDenot`. -/
public theorem evalUpdateDenot_eq_of_evalUpdateFuel_eq {env₁ env₂ : DefEnv} {μ₁ μ₂ : Filter}
    {upd₁ upd₂ : ValResult → LazyStream ValResult} {c₁ c₂ : Ctx} {v₁ v₂ : ValResult}
    (h : ∀ n, evalUpdateFuel env₁ n μ₁ (fun x ↦ LazyStream.takePrefix n (upd₁ x)) c₁ v₁ =
      evalUpdateFuel env₂ n μ₂ (fun x ↦ LazyStream.takePrefix n (upd₂ x)) c₂ v₂) :
    evalUpdateDenot env₁ μ₁ upd₁ c₁ v₁ = evalUpdateDenot env₂ μ₂ upd₂ c₂ v₂ := by
  unfold evalUpdateDenot
  exact LazyStream.ωSup_congr fun n ↦ by simp [h n]

/-- Every finite-fuel approximation lies below `evalDenot`. -/
public theorem ofPartial_evalFuel_le_evalDenot (env : DefEnv) (n : ℕ) (f : Filter) (c : Ctx)
    (v : ValResult) :
    LazyStream.ofPartial (evalFuel env n f c v) ≤ evalDenot env f c v :=
  le_ωSup (mkChain (fun k ↦ LazyStream.ofPartial (evalFuel env k f c v))
    (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c v))) n

/-- Upper bound for `evalDenot` from a uniform upper bound on all fuel approximations. -/
public theorem evalDenot_le_of_evalFuel_le {env : DefEnv} {f : Filter} {c : Ctx} {v : ValResult}
    {s : LazyStream ValResult} (h : ∀ n, LazyStream.ofPartial (evalFuel env n f c v) ≤ s) :
    evalDenot env f c v ≤ s := by
  unfold evalDenot
  rw [ωSup_le_iff]
  exact fun n ↦ h n

/-- Reflexivity of `FilterEquiv`. -/
public theorem FilterEquiv.refl (env : DefEnv) (f : Filter) : FilterEquiv env f f :=
  fun _ _ ↦ rfl

/-- Symmetry of `FilterEquiv`. -/
public theorem FilterEquiv.symm {env : DefEnv} {f g : Filter} (h : FilterEquiv env f g) :
    FilterEquiv env g f :=
  fun c v ↦ (h c v).symm

/-- Transitivity of `FilterEquiv`. -/
public theorem FilterEquiv.trans {env : DefEnv} {f g h : Filter}
    (h₁ : FilterEquiv env f g) (h₂ : FilterEquiv env g h) : FilterEquiv env f h :=
  fun c v ↦ (h₁ c v).trans (h₂ c v)

/-! ### Factored Continuity Bridge for `evalUpdateFuel` / `evalUpdateDenot` -/

private theorem evalUpdateFuelAt_ωSup_congr (env : DefEnv)
    (e : Filter → Ctx → ValResult → PartialStream ValResult)
    (ru : Filter → (ValResult → PartialStream ValResult) → Ctx → ValResult →
      PartialStream ValResult)
    (hru_mono : ∀ f u₁ u₂ c v, (∀ x, u₁ x ≤ u₂ x) → ru f u₁ c v ≤ ru f u₂ c v)
    (hru_congr : ∀ f (u u' : ℕ → ValResult → PartialStream ValResult)
      (hu : ∀ x i j, i ≤ j → u i x ≤ u j x) (hu' : ∀ x i j, i ≤ j → u' i x ≤ u' j x)
      (c : Ctx) (v : ValResult),
      (∀ x, ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u m x))
          (fun _ _ h ↦ LazyStream.ofPartial_mono (hu x _ _ h))) =
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u' m x))
          (fun _ _ h ↦ LazyStream.ofPartial_mono (hu' x _ _ h)))) →
      ωSup (mkChain (fun m ↦ LazyStream.ofPartial (ru f (u m) c v))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (hru_mono f _ _ c v (fun x ↦ hu x _ _ h)))) =
      ωSup (mkChain (fun m ↦ LazyStream.ofPartial (ru f (u' m) c v))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (hru_mono f _ _ c v (fun x ↦ hu' x _ _ h))))) :
    ∀ (μ : Filter) (u u' : ℕ → ValResult → PartialStream ValResult)
      (hu : ∀ x i j, i ≤ j → u i x ≤ u j x) (hu' : ∀ x i j, i ≤ j → u' i x ≤ u' j x)
      (c : Ctx) (v : ValResult),
      (∀ x, ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u m x))
          (fun _ _ h ↦ LazyStream.ofPartial_mono (hu x _ _ h))) =
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u' m x))
          (fun _ _ h ↦ LazyStream.ofPartial_mono (hu' x _ _ h)))) →
      ωSup (mkChain (fun m ↦ LazyStream.ofPartial (evalUpdateFuelAt env e ru μ (u m) c v))
        (fun _ _ h ↦ LazyStream.ofPartial_mono
          (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono μ _ _
            (fun x ↦ hu x _ _ h) c v))) =
      ωSup (mkChain (fun m ↦ LazyStream.ofPartial (evalUpdateFuelAt env e ru μ (u' m) c v))
        (fun _ _ h ↦ LazyStream.ofPartial_mono
          (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono μ _ _
            (fun x ↦ hu' x _ _ h) c v)))
  | _, _, _, _, _, _, .err, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .empty, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .int _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .var _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .arr _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .tryOpt _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .update _ _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .or _ _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .and _ _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .cart _ _ _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .fold _ _ _ _ _, _, _, _, _, _, .ok _, _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .id, _, _, _, _, _, .ok w, heq => heq (.ok w)
  | .iter, _, _, _, _, _, .ok (.bool _), _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .iter, _, _, _, _, _, .ok (.int _), _ => by simp [evalUpdateFuelAt, LazyStream.ωSup_const]
  | .iter, u, u', hu, hu', c, .ok (.arr vs), heq => by
    have hstep : ∀ (f : ℕ → ValResult → PartialStream ValResult)
        (hf : ∀ x i j, i ≤ j → f i x ≤ f j x),
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial
            (evalUpdateFuelAt env e ru .iter (f m) c (.ok (.arr vs))))
          (fun _ _ h ↦ LazyStream.ofPartial_mono
            (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono .iter _ _
              (fun x ↦ hf x _ _ h) c _))) =
        collectArrayLazy ((LazyStream.ofList (vs.map ValResult.ok)).bind
          (fun x ↦ ωSup (mkChain (fun m ↦ LazyStream.ofPartial (f m x))
            (fun _ _ h ↦ LazyStream.ofPartial_mono (hf x _ _ h))))) := by
      intro f hf
      have hb := LazyStream.ωSup_bind
        (mkChain (fun _ ↦ LazyStream.ofList (vs.map ValResult.ok)) (fun _ _ _ ↦ le_refl _))
        (fun m x ↦ LazyStream.ofPartial (f m x))
        (fun x _ _ h ↦ LazyStream.ofPartial_mono (hf x _ _ h))
      rw [LazyStream.ωSup_const] at hb
      rw [hb, ωSup_collectArrayLazy]
      exact LazyStream.ωSup_congr fun m ↦ by
        simp only [mkChain_apply, evalUpdateFuelAt, ← collectArrayLazy_ofPartial,
          LazyStream.ofPartial_bind, LazyStream.ofPartial_ofList]
    rw [hstep u hu, hstep u' hu']
    congr 1; exact LazyStream.bind_congr_fun heq
  | .call name args, u, u', hu, hu', c, .ok w, heq => by
    cases hdef : env name with
    | none => simp [evalUpdateFuelAt, hdef, LazyStream.ωSup_const]
    | some d =>
      by_cases hlen : d.params.length = args.length
      · have h1 : ∀ (fn : ℕ → ValResult → PartialStream ValResult)
            (hfn : ∀ x i j, i ≤ j → fn i x ≤ fn j x),
            ωSup (mkChain (fun m ↦ LazyStream.ofPartial
                (evalUpdateFuelAt env e ru (.call name args) (fn m) c (.ok w)))
              (fun _ _ h ↦ LazyStream.ofPartial_mono
                (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono (.call name args) _ _
                  (fun x ↦ hfn x _ _ h) c _))) =
            ωSup (mkChain (fun m ↦ LazyStream.ofPartial
                (ru (d.body.substParams d.params args) (fn m) c (.ok w)))
              (fun _ _ h ↦ LazyStream.ofPartial_mono
                (hru_mono _ _ _ c _ (fun x ↦ hfn x _ _ h)))) := by
          intro fn hfn
          exact LazyStream.ωSup_congr fun m ↦ by
            simp only [mkChain_apply, evalUpdateFuelAt, hdef, hlen, ↓reduceIte]
        rw [h1 u hu, h1 u' hu']
        exact hru_congr _ u u' hu hu' c (.ok w) heq
      · simp [evalUpdateFuelAt, hdef, hlen, LazyStream.ωSup_const]
  | .pipe f g, u, u', hu, hu', c, .ok w, heq =>
    evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr f
      (fun m x ↦ evalUpdateFuelAt env e ru g (u m) c x)
      (fun m x ↦ evalUpdateFuelAt env e ru g (u' m) c x)
      (fun x _ _ h ↦ evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono g _ _
        (fun y ↦ hu y _ _ h) c x)
      (fun x _ _ h ↦ evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono g _ _
        (fun y ↦ hu' y _ _ h) c x)
      c (.ok w)
      (fun x ↦ evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr g u u' hu hu' c x heq)
  | .comma f g, u, u', hu, hu', c, .ok w, heq => by
    have hstep : ∀ (fn : ℕ → ValResult → PartialStream ValResult)
        (hfn : ∀ x i j, i ≤ j → fn i x ≤ fn j x),
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial
            (evalUpdateFuelAt env e ru (.comma f g) (fn m) c (.ok w)))
          (fun _ _ h ↦ LazyStream.ofPartial_mono
            (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono (.comma f g) _ _
              (fun x ↦ hfn x _ _ h) c _))) =
        (ωSup (mkChain (fun m ↦ LazyStream.ofPartial (evalUpdateFuelAt env e ru f (fn m) c (.ok w)))
          (fun _ _ h ↦ LazyStream.ofPartial_mono
            (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono f _ _
              (fun x ↦ hfn x _ _ h) c _)))).bind
          (fun v' ↦ ωSup (mkChain (fun m ↦ LazyStream.ofPartial
              (evalUpdateFuelAt env e ru g (fn m) c v'))
            (fun _ _ h ↦ LazyStream.ofPartial_mono
              (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono g _ _
                (fun x ↦ hfn x _ _ h) c v')))) := by
      intro fn hfn
      rw [LazyStream.ωSup_bind]
      exact LazyStream.ωSup_congr fun m ↦ by
        simp only [mkChain_apply, evalUpdateFuelAt, LazyStream.ofPartial_bind]
    rw [hstep u hu, hstep u' hu',
      evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr f u u' hu hu' c (.ok w) heq]
    exact LazyStream.bind_congr_fun fun v' ↦
      evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr g u u' hu hu' c v' heq
  | .bind f x g, u, u', hu, hu', c, .ok w, heq => by
    have hstep : ∀ (fn : ℕ → ValResult → PartialStream ValResult)
        (hfn : ∀ y i j, i ≤ j → fn i y ≤ fn j y),
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial
            (evalUpdateFuelAt env e ru (.bind f x g) (fn m) c (.ok w)))
          (fun _ _ h ↦ LazyStream.ofPartial_mono
            (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono (.bind f x g) _ _
              (fun y ↦ hfn y _ _ h) c _))) =
        evalFoldLazy .reduce (LazyStream.ofPartial (evalFuelAt env e ru f c (.ok w))) (.ok w)
          (fun acc val ↦ ωSup (mkChain (fun m ↦ LazyStream.ofPartial
              (evalUpdateFuelAt env e ru g (fn m) (Function.update c x val) acc))
            (fun _ _ h ↦ LazyStream.ofPartial_mono
              (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono g _ _
                (fun y ↦ hfn y _ _ h) (Function.update c x val) acc)))) := by
      intro fn hfn
      have hf := ωSup_evalFoldLazy .reduce
        (mkChain (fun _ ↦ LazyStream.ofPartial (evalFuelAt env e ru f c (.ok w)))
          (fun _ _ _ ↦ le_refl _)) (.ok w)
        (fun m acc val ↦ LazyStream.ofPartial
          (evalUpdateFuelAt env e ru g (fn m) (Function.update c x val) acc))
        (fun acc val _ _ h ↦ LazyStream.ofPartial_mono
          (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono g _ _
            (fun y ↦ hfn y _ _ h) (Function.update c x val) acc))
      rw [LazyStream.ωSup_const] at hf
      rw [hf]
      exact LazyStream.ωSup_congr fun m ↦ by
        simp only [mkChain_apply, evalUpdateFuelAt, ofPartial_evalFoldFuel,
          evalFoldLazy_ofPartial]
    rw [hstep u hu, hstep u' hu']
    exact evalFoldLazy_congr_step _ _ _ fun acc val ↦
      evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr g u u' hu hu'
        (Function.update c x val) acc heq
  | .ite cond t e_f, u, u', hu, hu', c, .ok w, heq => by
    have hstep : ∀ (fn : ℕ → ValResult → PartialStream ValResult)
        (hfn : ∀ y i j, i ≤ j → fn i y ≤ fn j y),
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial
            (evalUpdateFuelAt env e ru (.ite cond t e_f) (fn m) c (.ok w)))
          (fun _ _ h ↦ LazyStream.ofPartial_mono
            (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono (.ite cond t e_f) _ _
              (fun y ↦ hfn y _ _ h) c _))) =
        evalFoldLazy .reduce (LazyStream.ofPartial (evalFuelAt env e ru cond c (.ok w))) (.ok w)
          (fun acc b ↦ iteLazy b (.bool true)
            (ωSup (mkChain (fun m ↦ LazyStream.ofPartial
                (evalUpdateFuelAt env e ru t (fn m) c acc))
              (fun _ _ h ↦ LazyStream.ofPartial_mono
                (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono t _ _
                  (fun y ↦ hfn y _ _ h) c acc))))
            (ωSup (mkChain (fun m ↦ LazyStream.ofPartial
                (evalUpdateFuelAt env e ru e_f (fn m) c acc))
              (fun _ _ h ↦ LazyStream.ofPartial_mono
                (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono e_f _ _
                  (fun y ↦ hfn y _ _ h) c acc))))) := by
      intro fn hfn
      have hf := ωSup_evalFoldLazy .reduce
        (mkChain (fun _ ↦ LazyStream.ofPartial (evalFuelAt env e ru cond c (.ok w)))
          (fun _ _ _ ↦ le_refl _)) (.ok w)
        (fun m acc b ↦ iteLazy b (.bool true)
          (LazyStream.ofPartial (evalUpdateFuelAt env e ru t (fn m) c acc))
          (LazyStream.ofPartial (evalUpdateFuelAt env e ru e_f (fn m) c acc)))
        (fun acc b _ _ h ↦ iteLazy_mono b (.bool true)
          (LazyStream.ofPartial_mono (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono
            t _ _ (fun y ↦ hfn y _ _ h) c acc))
          (LazyStream.ofPartial_mono (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono
            e_f _ _ (fun y ↦ hfn y _ _ h) c acc)))
      rw [LazyStream.ωSup_const] at hf
      rw [evalFoldLazy_congr_step _ _ _ fun acc b ↦ ωSup_iteLazy b (.bool true) _ _]
      simp only [mkChain_apply]
      rw [hf]
      exact LazyStream.ωSup_congr fun m ↦ by
        simp only [mkChain_apply, evalUpdateFuelAt, evalFoldLazy_ofPartial, ofPartial_evalFoldFuel]
        congr 1; funext acc b; exact ofPartial_iteFuel b (.bool true) _ _
    rw [hstep u hu, hstep u' hu']
    exact evalFoldLazy_congr_step _ _ _ fun acc b ↦ by
      rw [evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr t u u' hu hu' c acc heq,
        evalUpdateFuelAt_ωSup_congr env e ru hru_mono hru_congr e_f u u' hu hu' c acc heq]
  | .index f, u, u', hu, hu', c, .ok w, heq => by
    have hstep : ∀ (fn : ℕ → ValResult → PartialStream ValResult)
        (hfn : ∀ y i j, i ≤ j → fn i y ≤ fn j y),
        ωSup (mkChain (fun m ↦ LazyStream.ofPartial
            (evalUpdateFuelAt env e ru (.index f) (fn m) c (.ok w)))
          (fun _ _ h ↦ LazyStream.ofPartial_mono
            (evalUpdateFuelAt_mono env (fun _ _ _ ↦ le_refl _) hru_mono (.index f) _ _
              (fun y ↦ hfn y _ _ h) c _))) =
        evalFoldLazy .reduce (LazyStream.ofPartial (evalFuelAt env e ru f c (.ok w))) (.ok w)
          (fun acc idx ↦ updateIndexLazy (fun y ↦ ωSup (mkChain
              (fun m ↦ LazyStream.ofPartial (fn m y))
              (fun _ _ h ↦ LazyStream.ofPartial_mono (hfn y _ _ h)))) acc idx) := by
      intro fn hfn
      have hf := ωSup_evalFoldLazy .reduce
        (mkChain (fun _ ↦ LazyStream.ofPartial (evalFuelAt env e ru f c (.ok w)))
          (fun _ _ _ ↦ le_refl _)) (.ok w)
        (fun m acc idx ↦ updateIndexLazy (fun y ↦ LazyStream.ofPartial (fn m y)) acc idx)
        (fun acc idx _ _ h ↦ updateIndexLazy_mono
          (fun y ↦ LazyStream.ofPartial_mono (hfn y _ _ h)) acc idx)
      rw [LazyStream.ωSup_const] at hf
      rw [evalFoldLazy_congr_step _ _ _ fun acc idx ↦ ωSup_updateIndexLazy _ _ acc idx, hf]
      exact LazyStream.ωSup_congr fun m ↦ by
        simp only [mkChain_apply, evalUpdateFuelAt, evalFoldLazy_ofPartial, ofPartial_evalFoldFuel]
        congr 1; funext acc idx; exact ofPartial_updateIndexFuel (fn m) acc idx
    rw [hstep u hu, hstep u' hu']
    exact evalFoldLazy_congr_step _ _ _ fun acc idx ↦ by
      congr 1; exact funext heq

private theorem evalUpdateFuel_ωSup_congr (env : DefEnv) (n : ℕ) (μ : Filter)
    (u u' : ℕ → ValResult → PartialStream ValResult)
    (hu : ∀ x i j, i ≤ j → u i x ≤ u j x) (hu' : ∀ x i j, i ≤ j → u' i x ≤ u' j x)
    (c : Ctx) (v : ValResult)
    (heq : ∀ x, ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u m x))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (hu x _ _ h))) =
      ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u' m x))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (hu' x _ _ h)))) :
    ωSup (mkChain (fun m ↦ LazyStream.ofPartial (evalUpdateFuel env n μ (u m) c v))
      (fun _ _ h ↦ LazyStream.ofPartial_mono
        (evalUpdateFuel_mono env (le_refl n) μ (fun x ↦ hu x _ _ h) c v))) =
    ωSup (mkChain (fun m ↦ LazyStream.ofPartial (evalUpdateFuel env n μ (u' m) c v))
      (fun _ _ h ↦ LazyStream.ofPartial_mono
        (evalUpdateFuel_mono env (le_refl n) μ (fun x ↦ hu' x _ _ h) c v))) := by
  induction n generalizing μ c v u u' with
  | zero =>
    exact evalUpdateFuelAt_ωSup_congr env (fun _ _ _ ↦ .div) (fun _ _ _ _ ↦ .div)
      (fun _ _ _ _ _ _ ↦ le_refl _) (fun _ _ _ _ _ _ _ _ ↦ rfl) μ u u' hu hu' c v heq
  | succ k ih =>
    exact evalUpdateFuelAt_ωSup_congr env (evalFuel env k) (evalUpdateFuel env k)
      (fun f _ _ c' v' hupd ↦ evalUpdateFuel_mono env (le_refl k) f hupd c' v')
      (fun f a b ha hb c' v' h ↦ ih f a b ha hb c' v' h) μ u u' hu hu' c v heq

/-- Any monotone sequence of update approximations converging pointwise to `upd` yields
`evalUpdateDenot env μ upd c v` in the ω-limit. -/
public theorem ωSup_evalUpdateFuel_eq (env : DefEnv) (μ : Filter)
    (u : ℕ → ValResult → PartialStream ValResult)
    (hu : ∀ x i j, i ≤ j → u i x ≤ u j x)
    (upd : ValResult → LazyStream ValResult)
    (hlim : ∀ x, ωSup (mkChain (fun m ↦ LazyStream.ofPartial (u m x))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (hu x _ _ h))) = upd x)
    (c : Ctx) (v : ValResult) :
    ωSup (mkChain (fun n ↦ LazyStream.ofPartial (evalUpdateFuel env n μ (u n) c v))
      (fun _ _ h ↦ LazyStream.ofPartial_mono
        (evalUpdateFuel_mono env h μ (fun x ↦ hu x _ _ h) c v))) =
      evalUpdateDenot env μ upd c v := by
  have hd1 := LazyStream.ωSup_diag
    (fun n m ↦ LazyStream.ofPartial (evalUpdateFuel env n μ (u m) c v))
    (fun m _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env h μ (fun _ ↦ le_refl _) c v))
    (fun n _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env (le_refl n) μ (fun x ↦ hu x _ _ h) c v))
  have hd2 := LazyStream.ωSup_diag
    (fun n m ↦ LazyStream.ofPartial
      (evalUpdateFuel env n μ (fun x ↦ LazyStream.takePrefix m (upd x)) c v))
    (fun m _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env h μ (fun _ ↦ le_refl _) c v))
    (fun n _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env (le_refl n) μ
        (fun x ↦ LazyStream.takePrefix_mono_nat h (upd x)) c v))
  unfold evalUpdateDenot
  rw [hd1, hd2]
  exact LazyStream.ωSup_congr fun n ↦
    evalUpdateFuel_ωSup_congr env n μ u (fun m x ↦ LazyStream.takePrefix m (upd x))
      hu (fun x _ _ h ↦ LazyStream.takePrefix_mono_nat h (upd x)) c v
      (fun x ↦ by rw [hlim x, LazyStream.ωSup_takePrefix])

/-! ### Table 3 Evaluation Equations (`main.tex:515-516`, `592-629`) -/

/-- Every filter maps input error `⊥` to `⟨⊥⟩` (`main.tex:516`). -/
@[simp] public theorem evalDenot_err (env : DefEnv) (f : Filter) (c : Ctx) :
    evalDenot env f c .err = LazyStream.singleton .err := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by simp

/-- Evaluation of `empty` (`main.tex:604`). -/
@[simp] public theorem evalDenot_empty (env : DefEnv) (c : Ctx) (u : Val) :
    evalDenot env .empty c (.ok u) = LazyStream.nil := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by
    cases n <;> simp [evalFuel, evalFuelAt]

/-- Evaluation of `.` (`main.tex:605`). -/
@[simp] public theorem evalDenot_id (env : DefEnv) (c : Ctx) (u : Val) :
    evalDenot env .id c (.ok u) = LazyStream.singleton (.ok u) := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by
    cases n <;> simp [evalFuel, evalFuelAt]

/-- Evaluation of integer literal `n` (`main.tex:606-607`). -/
@[simp] public theorem evalDenot_int (env : DefEnv) (n : ℤ) (c : Ctx) (u : Val) :
    evalDenot env (.int n) c (.ok u) = LazyStream.singleton (.ok (.int n)) := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun k _ ↦ by
    cases k <;> simp [evalFuel, evalFuelAt]

/-- Evaluation of variable `$x` (`main.tex:608`). -/
@[simp] public theorem evalDenot_var (env : DefEnv) (x : VarName) (c : Ctx) (u : Val) :
    evalDenot env (.var x) c (.ok u) = LazyStream.singleton (c x) := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun k _ ↦ by simp

/-- Evaluation of array construction `[f]` (`main.tex:609`). -/
@[simp] public theorem evalDenot_arr (env : DefEnv) (f : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.arr f) c (.ok u) = collectArrayLazy (evalDenot env f c (.ok u)) := by
  unfold evalDenot
  rw [ωSup_collectArrayLazy]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp [evalFuel, evalFuelAt, collectArrayLazy_ofPartial]

/-- Evaluation of concatenation `f, g` (`main.tex:610`). -/
@[simp] public theorem evalDenot_comma (env : DefEnv) (f g : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.comma f g) c (.ok u) =
      LazyStream.append (evalDenot env f c (.ok u)) (evalDenot env g c (.ok u)) := by
  unfold evalDenot
  rw [LazyStream.ωSup_append]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp [evalFuel, evalFuelAt, LazyStream.ofPartial_append]

/-- Evaluation of composition `f | g` (`main.tex:611`). -/
@[simp] public theorem evalDenot_pipe (env : DefEnv) (f g : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.pipe f g) c (.ok u) =
      (evalDenot env f c (.ok u)).bind (fun x ↦ evalDenot env g c x) := by
  unfold evalDenot
  rw [LazyStream.ωSup_bind]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp [evalFuel, evalFuelAt, LazyStream.ofPartial_bind]

/-- Evaluation of variable binding `f as $x | g` (`main.tex:612`). -/
@[simp] public theorem evalDenot_bind (env : DefEnv) (f : Filter) (x : VarName) (g : Filter)
    (c : Ctx) (u : Val) :
    evalDenot env (.bind f x g) c (.ok u) =
      (evalDenot env f c (.ok u)).bind (fun val ↦
        evalDenot env g (Function.update c x val) (.ok u)) := by
  unfold evalDenot
  rw [LazyStream.ωSup_bind]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp [evalFuel, evalFuelAt, LazyStream.ofPartial_bind]

/-- Evaluation of Cartesian operator `f ∘ g` (`main.tex:613`). -/
@[simp] public theorem evalDenot_cart (env : DefEnv) (op : CartOp) (f g : Filter)
    (c : Ctx) (u : Val) :
    evalDenot env (.cart op f g) c (.ok u) =
      (evalDenot env f c (.ok u)).bind fun x ↦
        (evalDenot env g c (.ok u)).bind fun y ↦ LazyStream.singleton (op.eval x y) := by
  have hinner : ∀ x, (evalDenot env g c (.ok u)).bind (fun y ↦ LazyStream.singleton (op.eval x y)) =
      ωSup (mkChain (fun n ↦ (LazyStream.ofPartial (evalFuel env n g c (.ok u))).bind
        (fun y ↦ LazyStream.singleton (op.eval x y)))
        (fun _ _ h ↦ LazyStream.bind_mono (LazyStream.ofPartial_mono (evalFuel_mono env h g c _))
          (fun _ ↦ le_refl _))) := by
    intro x
    have h := LazyStream.ωSup_bind
      (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n g c (.ok u)))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h g c _)))
      (fun _ y ↦ LazyStream.singleton (op.eval x y)) (fun _ _ _ _ ↦ le_refl _)
    simpa [evalDenot, LazyStream.ωSup_const] using h
  have houter := LazyStream.ωSup_bind
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _)))
    (fun n x ↦ (LazyStream.ofPartial (evalFuel env n g c (.ok u))).bind
      (fun y ↦ LazyStream.singleton (op.eval x y)))
    (fun x _ _ h ↦ LazyStream.bind_mono (LazyStream.ofPartial_mono (evalFuel_mono env h g c _))
      (fun _ ↦ le_refl _))
  rw [LazyStream.bind_congr_fun hinner]
  unfold evalDenot
  rw [houter]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp [evalFuel, evalFuelAt, LazyStream.ofPartial_bind]

/-- Evaluation of optional error suppression `f?` (`main.tex:614`). -/
@[simp] public theorem evalDenot_tryOpt (env : DefEnv) (f : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.tryOpt f) c (.ok u) =
      (evalDenot env f c (.ok u)).bind
        (fun x ↦ match x with
          | .err => LazyStream.nil
          | .ok w => LazyStream.singleton (.ok w)) := by
  have hb := LazyStream.ωSup_bind
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _)))
    (fun _ (x : ValResult) ↦ match x with
      | .err => LazyStream.nil
      | .ok w => LazyStream.singleton (ValResult.ok w))
    (fun _ _ _ _ ↦ le_refl _)
  simp only [LazyStream.ωSup_const] at hb
  unfold evalDenot
  rw [hb]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp only [mkChain_apply, evalFuel, evalFuelAt, LazyStream.ofPartial_bind] <;>
      exact LazyStream.bind_congr_fun fun x ↦ by cases x <;> simp

/-- Shared continuity step for `evalDenot_and`, `evalDenot_or`, and `evalDenot_ite`. -/
private theorem evalDenot_ite_bind_aux (env : DefEnv) (f F : Filter) (c : Ctx) (u : Val)
    (i : Val) (pt pe : ℕ → PartialStream ValResult)
    (hpt : ∀ m n, m ≤ n → pt m ≤ pt n) (hpe : ∀ m n, m ≤ n → pe m ≤ pe n)
    (hstep : ∀ n, evalFuel env n F c (.ok u) =
      (evalFuel env n f c (.ok u)).bind fun x ↦ iteFuel x i (pt n) (pe n)) :
    evalDenot env F c (.ok u) =
      (evalDenot env f c (.ok u)).bind fun x ↦
        iteLazy x i
          (ωSup (mkChain (fun n ↦ LazyStream.ofPartial (pt n))
            (fun _ _ h ↦ LazyStream.ofPartial_mono (hpt _ _ h))))
          (ωSup (mkChain (fun n ↦ LazyStream.ofPartial (pe n))
            (fun _ _ h ↦ LazyStream.ofPartial_mono (hpe _ _ h)))) := by
  have h1 : ∀ x, iteLazy x i
      (ωSup (mkChain (fun n ↦ LazyStream.ofPartial (pt n))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (hpt _ _ h))))
      (ωSup (mkChain (fun n ↦ LazyStream.ofPartial (pe n))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (hpe _ _ h)))) =
      ωSup (mkChain (fun n ↦ iteLazy x i (LazyStream.ofPartial (pt n))
        (LazyStream.ofPartial (pe n)))
        (fun _ _ h ↦ iteLazy_mono x i (LazyStream.ofPartial_mono (hpt _ _ h))
          (LazyStream.ofPartial_mono (hpe _ _ h)))) :=
    fun x ↦ ωSup_iteLazy x i _ _
  have hb := LazyStream.ωSup_bind
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _)))
    (fun n x ↦ iteLazy x i (LazyStream.ofPartial (pt n)) (LazyStream.ofPartial (pe n)))
    (fun x _ _ h ↦ iteLazy_mono x i (LazyStream.ofPartial_mono (hpt _ _ h))
      (LazyStream.ofPartial_mono (hpe _ _ h)))
  rw [LazyStream.bind_congr_fun h1]
  unfold evalDenot
  rw [hb]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, hstep n, LazyStream.ofPartial_bind]
    exact LazyStream.bind_congr_fun fun x ↦ by simp [ofPartial_iteFuel]

/-- Evaluation of conjunction `f and g` (`main.tex:615`). -/
@[simp] public theorem evalDenot_and (env : DefEnv) (f g : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.and f g) c (.ok u) =
      (evalDenot env f c (.ok u)).bind fun x ↦
        iteLazy x (.bool false) (LazyStream.singleton (.ok (.bool false)))
          (evalDenot env g c (.ok u)) := by
  have h := evalDenot_ite_bind_aux env f (.and f g) c u (.bool false)
    (fun _ ↦ .singleton (.ok (.bool false))) (fun n ↦ evalFuel env n g c (.ok u))
    (fun _ _ _ ↦ le_refl _) (fun _ _ h ↦ evalFuel_mono env h g c _)
    (fun n ↦ by cases n <;> rfl)
  simpa only [LazyStream.ofPartial_singleton, LazyStream.ωSup_const, evalDenot] using h

/-- Evaluation of disjunction `f or g` (`main.tex:616`). -/
@[simp] public theorem evalDenot_or (env : DefEnv) (f g : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.or f g) c (.ok u) =
      (evalDenot env f c (.ok u)).bind fun x ↦
        iteLazy x (.bool true) (LazyStream.singleton (.ok (.bool true)))
          (evalDenot env g c (.ok u)) := by
  have h := evalDenot_ite_bind_aux env f (.or f g) c u (.bool true)
    (fun _ ↦ .singleton (.ok (.bool true))) (fun n ↦ evalFuel env n g c (.ok u))
    (fun _ _ _ ↦ le_refl _) (fun _ _ h ↦ evalFuel_mono env h g c _)
    (fun n ↦ by cases n <;> rfl)
  simpa only [LazyStream.ofPartial_singleton, LazyStream.ωSup_const, evalDenot] using h

/-- Evaluation of conditional `if cond then t else e` (`main.tex:617`). -/
@[simp] public theorem evalDenot_ite (env : DefEnv) (cond t e : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.ite cond t e) c (.ok u) =
      (evalDenot env cond c (.ok u)).bind fun x ↦
        iteLazy x (.bool true) (evalDenot env t c (.ok u)) (evalDenot env e c (.ok u)) :=
  evalDenot_ite_bind_aux env cond (.ite cond t e) c u (.bool true)
    (fun n ↦ evalFuel env n t c (.ok u)) (fun n ↦ evalFuel env n e c (.ok u))
    (fun _ _ h ↦ evalFuel_mono env h t c _) (fun _ _ h ↦ evalFuel_mono env h e c _)
    (fun n ↦ by cases n <;> rfl)

/-- Evaluation of array iterator `.[]` on an array (`main.tex:618`). -/
@[simp] public theorem evalDenot_iter_arr (env : DefEnv) (c : Ctx) (vs : List Val) :
    evalDenot env .iter c (.ok (.arr vs)) = LazyStream.ofList (vs.map ValResult.ok) := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by
    cases n <;> simp [evalFuel, evalFuelAt]

/-- Evaluation of array iterator `.[]` on a boolean (`main.tex:618`). -/
@[simp] public theorem evalDenot_iter_bool (env : DefEnv) (c : Ctx) (b : Bool) :
    evalDenot env .iter c (.ok (.bool b)) = LazyStream.singleton .err := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by
    cases n <;> simp [evalFuel, evalFuelAt]

/-- Evaluation of array iterator `.[]` on an integer (`main.tex:618`). -/
@[simp] public theorem evalDenot_iter_int (env : DefEnv) (c : Ctx) (n : ℤ) :
    evalDenot env .iter c (.ok (.int n)) = LazyStream.singleton .err := by
  unfold evalDenot
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun k _ ↦ by
    cases k <;> simp [evalFuel, evalFuelAt]

/-- Evaluation of dynamic indexing `.[f]` (`main.tex:619`). -/
@[simp] public theorem evalDenot_index (env : DefEnv) (f : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.index f) c (.ok u) =
      (evalDenot env f c (.ok u)).bind fun i ↦
        LazyStream.singleton (indexVal (.ok u) i) := by
  have hb := LazyStream.ωSup_bind
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _)))
    (fun _ i ↦ LazyStream.singleton (indexVal (.ok u) i))
    (fun _ _ _ _ ↦ le_refl _)
  simp only [LazyStream.ωSup_const] at hb
  unfold evalDenot
  rw [hb]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp [evalFuel, evalFuelAt, LazyStream.ofPartial_bind]

/-- Evaluation of fold `φ xs as $x (init; body)` (`main.tex:620`). -/
@[simp] public theorem evalDenot_fold (env : DefEnv) (kind : FoldKind) (xs : Filter)
    (x : VarName) (init body : Filter) (c : Ctx) (u : Val) :
    evalDenot env (.fold kind xs x init body) c (.ok u) =
      (evalDenot env init c (.ok u)).bind fun i ↦
        evalFoldLazy kind (evalDenot env xs c (.ok u)) i fun acc val ↦
          evalDenot env body (Function.update c x val) acc := by
  have h1 : ∀ i, evalFoldLazy kind (evalDenot env xs c (.ok u)) i
        (fun acc val ↦ evalDenot env body (Function.update c x val) acc) =
      ωSup (mkChain (fun n ↦ evalFoldLazy kind
          (LazyStream.ofPartial (evalFuel env n xs c (.ok u))) i
          (fun acc val ↦ LazyStream.ofPartial
            (evalFuel env n body (Function.update c x val) acc)))
        (fun _ _ h ↦ evalFoldLazy_mono kind
          (LazyStream.ofPartial_mono (evalFuel_mono env h xs c _)) i
          (fun acc val ↦ LazyStream.ofPartial_mono (evalFuel_mono env h body _ acc)))) :=
    fun i ↦ ωSup_evalFoldLazy kind _ i _ _
  have hb := LazyStream.ωSup_bind
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n init c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h init c _)))
    (fun n i ↦ evalFoldLazy kind
      (LazyStream.ofPartial (evalFuel env n xs c (.ok u))) i
      (fun acc val ↦ LazyStream.ofPartial
        (evalFuel env n body (Function.update c x val) acc)))
    (fun i _ _ h ↦ evalFoldLazy_mono kind
      (LazyStream.ofPartial_mono (evalFuel_mono env h xs c _)) i
      (fun acc val ↦ LazyStream.ofPartial_mono (evalFuel_mono env h body _ acc)))
  rw [LazyStream.bind_congr_fun h1]
  unfold evalDenot
  rw [hb]
  exact LazyStream.ωSup_congr fun n ↦ by
    cases n <;> simp only [mkChain_apply, evalFuel, evalFuelAt, LazyStream.ofPartial_bind] <;>
      exact LazyStream.bind_congr_fun fun i ↦ by
        rw [ofPartial_evalFoldFuel, evalFoldLazy_ofPartial]

/-- Evaluation of defined filter call `x(f₁; ...; fₙ)` (`main.tex:621-622`). -/
public theorem evalDenot_call (env : DefEnv) (name : FilterName) (args : List Filter)
    (d : FilterDef) (hd : env name = some d) (hlen : d.params.length = args.length)
    (c : Ctx) (u : Val) :
    evalDenot env (.call name args) c (.ok u) =
      evalDenot env (d.body.substParams d.params args) c (.ok u) := by
  rcases d with ⟨params, body⟩
  unfold evalDenot
  rw [← LazyStream.ωSup_shift]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp [evalFuel, evalFuelAt, hd, hlen]

/-- Evaluation of update filter `μ |= σ` (`main.tex:623`). -/
public theorem evalDenot_update (env : DefEnv) (μ σ : Filter) (c : Ctx) (v : ValResult) :
    evalDenot env (.update μ σ) c v = evalUpdateDenot env μ (evalDenot env σ c) c v := by
  cases v with
  | err =>
    rw [evalDenot_err]
    unfold evalUpdateDenot
    exact (LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by simp).symm
  | ok u =>
    have h := ωSup_evalUpdateFuel_eq env μ
      (fun n x ↦ evalFuel env n σ c x)
      (fun x _ _ hle ↦ evalFuel_mono env hle σ c x)
      (evalDenot env σ c) (fun _ ↦ rfl) c (.ok u)
    rw [← h]
    unfold evalDenot
    exact LazyStream.ωSup_congr fun n ↦ by cases n <;> rfl

end Papers.arxiv_2302_10576
