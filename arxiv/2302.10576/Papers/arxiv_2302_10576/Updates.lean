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

public import Papers.arxiv_2302_10576.BindElim

/-!
# Update Semantics (Table 4) and Comparison with jq's Path-Based Updates

This module formalizes Section 3.3 of Michael Färber, *Denotational Semantics and a Fast
Interpreter for jq* (`arXiv:2302.10576`):

## Main definitions

- `Path`, `evalPath`, `pathToFilter`: jq path representation `.[i₁]...[iₙ]` (`main.tex:694-698`).
- `collectPaths`, `jqUpdateAtPath`, `jqPathUpdate`: jq's two-phase path-based update model
  (`main.tex:700-748`).

## Main results

- All nine Table 4 update equations (`main.tex:760-788`), both on `evalUpdateDenot` and as
  syntactic `FilterEquiv` identities: `update_empty`, `update_id`, `update_pipe`, `update_comma`,
  `update_bind`, `update_ite`, `update_index`, `update_iter`, and `update_call`.
- Single-index update equation (`evalDenot_update_index_const`, `main.tex:755-758`).
- Exact formalization of every Section 2 and Section 3.3 update example:
  - Nested update `(.[] | .[]) |= (. + 1)` (`main.tex:705-712`).
  - Example `ex:update` (`main.tex:718-728`): `[1, 2, 2, 3]` with `.[] |= (if . = 2 then empty
    else .)` gives `[1, 3]` under Färber's semantics vs. `[1, 2, 3]` under jq's path semantics.
  - Example `ex:update-comma` (`main.tex:734-741`): `[[0]]` with `(.[], (.[] | .[])) |= g` gives
    `[[2, 2]]` under Färber's semantics vs. `[[2, 1]]` under jq's path semantics.
  - Variable-scoping isolation `0 as $x | (1 as $x | .[$x]) |= $x` (`main.tex:799-809`).
  - Multi-output updates `. |= (1, 2)` and `.[] |= (., .)` (`main.tex:422-425`).
-/

public section

namespace Papers.arxiv_2302_10576

open OmegaCompletePartialOrder

/-! ### Denotational Update Equations for `evalUpdateDenot` -/

private theorem evalUpdateDenot_eq_ωSup (env : DefEnv) (μ : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (v : ValResult) :
    evalUpdateDenot env μ upd c v =
      ωSup (mkChain (fun n ↦ LazyStream.ofPartial
          (evalUpdateFuel env n μ (fun x ↦ LazyStream.takePrefix n (upd x)) c v))
        (fun _ _ h ↦ LazyStream.ofPartial_mono
          (evalUpdateFuel_mono env h μ (fun x ↦ LazyStream.takePrefix_mono_nat h (upd x)) c v))) :=
  (ωSup_evalUpdateFuel_eq env μ (fun n x ↦ LazyStream.takePrefix n (upd x))
    (fun x _ _ h ↦ LazyStream.takePrefix_mono_nat h (upd x)) upd
    (fun x ↦ LazyStream.ωSup_takePrefix (upd x)) c v).symm

/-- `evalUpdateDenot` propagates input error `.err`. -/
@[simp] public theorem evalUpdateDenot_err (env : DefEnv) (μ : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) :
    evalUpdateDenot env μ upd c .err = LazyStream.singleton .err := by
  rw [evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by simp

/-- `evalUpdateDenot` on `empty` (`main.tex:773`). -/
@[simp] public theorem evalUpdateDenot_empty (env : DefEnv)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env .empty upd c (.ok u) = LazyStream.singleton (.ok u) := by
  rw [evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by simp

/-- `evalUpdateDenot` on `.` (`main.tex:774`). -/
@[simp] public theorem evalUpdateDenot_id (env : DefEnv)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env .id upd c (.ok u) = upd (.ok u) := by
  rw [evalUpdateDenot_eq_ωSup, ← LazyStream.ωSup_takePrefix (upd (.ok u))]
  exact LazyStream.ωSup_congr fun n ↦ by simp

/-- `evalUpdateDenot` on composition `f | g` (`main.tex:775`). -/
@[simp] public theorem evalUpdateDenot_pipe (env : DefEnv) (f g : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env (.pipe f g) upd c (.ok u) =
      evalUpdateDenot env f (evalUpdateDenot env g upd c) c (.ok u) := by
  have h := ωSup_evalUpdateFuel_eq env f
    (fun n x ↦ evalUpdateFuel env n g (fun y ↦ LazyStream.takePrefix n (upd y)) c x)
    (fun x _ _ hle ↦ evalUpdateFuel_mono env hle g
      (fun y ↦ LazyStream.takePrefix_mono_nat hle (upd y)) c x)
    (evalUpdateDenot env g upd c)
    (fun x ↦ (evalUpdateDenot_eq_ωSup env g upd c x).symm) c (.ok u)
  rw [← h, evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by rw [mkChain_apply, mkChain_apply, evalUpdateFuel_pipe]

/-- `evalUpdateDenot` on concatenation `f, g` (`main.tex:776`). -/
@[simp] public theorem evalUpdateDenot_comma (env : DefEnv) (f g : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env (.comma f g) upd c (.ok u) =
      (evalUpdateDenot env f upd c (.ok u)).bind (evalUpdateDenot env g upd c) := by
  have hbind := LazyStream.ωSup_bind
    (mkChain (fun n ↦ LazyStream.ofPartial
        (evalUpdateFuel env n f (fun x ↦ LazyStream.takePrefix n (upd x)) c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono
        (evalUpdateFuel_mono env h f (fun x ↦ LazyStream.takePrefix_mono_nat h (upd x)) c _)))
    (fun n x ↦ LazyStream.ofPartial
      (evalUpdateFuel env n g (fun y ↦ LazyStream.takePrefix n (upd y)) c x))
    (fun x _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env h g (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y)) c x))
  have hfun : (fun x ↦ ωSup (mkChain
        (fun n ↦ LazyStream.ofPartial
          (evalUpdateFuel env n g (fun y ↦ LazyStream.takePrefix n (upd y)) c x))
        (fun _ _ h ↦ LazyStream.ofPartial_mono
          (evalUpdateFuel_mono env h g
            (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y)) c x)))) =
      evalUpdateDenot env g upd c :=
    funext fun x ↦ (evalUpdateDenot_eq_ωSup env g upd c x).symm
  rw [hfun, ← evalUpdateDenot_eq_ωSup] at hbind
  rw [hbind, evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, evalUpdateFuel_comma, LazyStream.ofPartial_bind]

/-- `evalUpdateDenot` on variable binding `f as $x | g` (`main.tex:777`). -/
@[simp] public theorem evalUpdateDenot_bind (env : DefEnv) (f : Filter) (x : VarName) (g : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env (.bind f x g) upd c (.ok u) =
      evalFoldLazy .reduce (evalDenot env f c (.ok u)) (.ok u) fun acc val ↦
        evalUpdateDenot env g upd (Function.update c x val) acc := by
  have hfold := ωSup_evalFoldLazy .reduce
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _)))
    (.ok u)
    (fun n acc val ↦ LazyStream.ofPartial
      (evalUpdateFuel env n g (fun y ↦ LazyStream.takePrefix n (upd y))
        (Function.update c x val) acc))
    (fun acc val _ _ h ↦ LazyStream.ofPartial_mono
      (evalUpdateFuel_mono env h g (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y))
        (Function.update c x val) acc))
  have hf : ωSup (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _))) =
      evalDenot env f c (.ok u) :=
    (evalDenot_eq_ωSup env f c (.ok u)).symm
  have hst : (fun acc val ↦ ωSup (mkChain
        (fun n ↦ LazyStream.ofPartial
          (evalUpdateFuel env n g (fun y ↦ LazyStream.takePrefix n (upd y))
            (Function.update c x val) acc))
        (fun _ _ h ↦ LazyStream.ofPartial_mono
          (evalUpdateFuel_mono env h g (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y))
            (Function.update c x val) acc)))) =
      (fun acc val ↦ evalUpdateDenot env g upd (Function.update c x val) acc) :=
    funext fun acc ↦ funext fun val ↦
      (evalUpdateDenot_eq_ωSup env g upd (Function.update c x val) acc).symm
  rw [hf, hst] at hfold
  rw [hfold, evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, evalUpdateFuel_bind, evalFoldLazy_ofPartial, ofPartial_evalFoldFuel]

/-- `evalUpdateDenot` on conditional `if cond then t else e` (`main.tex:778`). -/
@[simp] public theorem evalUpdateDenot_ite (env : DefEnv) (cond t e : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env (.ite cond t e) upd c (.ok u) =
      evalFoldLazy .reduce (evalDenot env cond c (.ok u)) (.ok u) fun acc b ↦
        iteLazy b (.bool true) (evalUpdateDenot env t upd c acc)
          (evalUpdateDenot env e upd c acc) := by
  have hstep : ∀ acc b, iteLazy b (.bool true)
        (evalUpdateDenot env t upd c acc) (evalUpdateDenot env e upd c acc) =
      ωSup (mkChain (fun n ↦ iteLazy b (.bool true)
          (LazyStream.ofPartial
            (evalUpdateFuel env n t (fun y ↦ LazyStream.takePrefix n (upd y)) c acc))
          (LazyStream.ofPartial
            (evalUpdateFuel env n e (fun y ↦ LazyStream.takePrefix n (upd y)) c acc)))
        (fun _ _ h ↦ iteLazy_mono b (.bool true)
          (LazyStream.ofPartial_mono (evalUpdateFuel_mono env h t
            (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y)) c acc))
          (LazyStream.ofPartial_mono (evalUpdateFuel_mono env h e
            (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y)) c acc)))) := by
    intro acc b
    rw [evalUpdateDenot_eq_ωSup env t, evalUpdateDenot_eq_ωSup env e, ωSup_iteLazy]
    exact LazyStream.ωSup_congr fun n ↦ by simp
  rw [evalFoldLazy_congr_step .reduce _ _ hstep]
  have hfold := ωSup_evalFoldLazy .reduce
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n cond c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h cond c _)))
    (.ok u)
    (fun n acc b ↦ iteLazy b (.bool true)
      (LazyStream.ofPartial
        (evalUpdateFuel env n t (fun y ↦ LazyStream.takePrefix n (upd y)) c acc))
      (LazyStream.ofPartial
        (evalUpdateFuel env n e (fun y ↦ LazyStream.takePrefix n (upd y)) c acc)))
    (fun acc b _ _ h ↦ iteLazy_mono b (.bool true)
      (LazyStream.ofPartial_mono (evalUpdateFuel_mono env h t
        (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y)) c acc))
      (LazyStream.ofPartial_mono (evalUpdateFuel_mono env h e
        (fun y ↦ LazyStream.takePrefix_mono_nat h (upd y)) c acc)))
  have hcond : ωSup (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n cond c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h cond c _))) =
      evalDenot env cond c (.ok u) := (evalDenot_eq_ωSup env cond c (.ok u)).symm
  rw [hcond] at hfold
  rw [hfold, evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, evalUpdateFuel_ite, evalFoldLazy_ofPartial, ofPartial_evalFoldFuel]
    exact congrArg (evalFoldPartial .reduce _ (.ok u))
      (funext fun acc ↦ funext fun b ↦ ofPartial_iteFuel b (.bool true) _ _)

/-- `evalUpdateDenot` on dynamic indexing `.[f]` (`main.tex:779`). -/
@[simp] public theorem evalUpdateDenot_index (env : DefEnv) (f : Filter)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env (.index f) upd c (.ok u) =
      evalFoldLazy .reduce (evalDenot env f c (.ok u)) (.ok u) fun acc idx ↦
        updateIndexLazy upd acc idx := by
  have hstep : ∀ acc idx, updateIndexLazy upd acc idx =
      ωSup (mkChain (fun n ↦ updateIndexLazy
          (fun y ↦ LazyStream.ofPartial (LazyStream.takePrefix n (upd y))) acc idx)
        (fun _ _ h ↦ updateIndexLazy_mono
          (fun y ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h (upd y)))
          acc idx)) := by
    intro acc idx
    have h := ωSup_updateIndexLazy
      (fun n y ↦ LazyStream.ofPartial (LazyStream.takePrefix n (upd y)))
      (fun y _ _ h ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h (upd y))) acc idx
    have hupd : (fun y ↦ ωSup (mkChain
        (fun n ↦ LazyStream.ofPartial (LazyStream.takePrefix n (upd y)))
        (fun _ _ h ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h (upd y))))) =
        upd := funext fun y ↦ LazyStream.ωSup_takePrefix (upd y)
    rw [hupd] at h
    exact h
  rw [evalFoldLazy_congr_step .reduce _ _ hstep]
  have hfold := ωSup_evalFoldLazy .reduce
    (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _)))
    (.ok u)
    (fun n acc idx ↦ updateIndexLazy
      (fun y ↦ LazyStream.ofPartial (LazyStream.takePrefix n (upd y))) acc idx)
    (fun acc idx _ _ h ↦ updateIndexLazy_mono
      (fun y ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h (upd y))) acc idx)
  have hf : ωSup (mkChain (fun n ↦ LazyStream.ofPartial (evalFuel env n f c (.ok u)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (evalFuel_mono env h f c _))) =
      evalDenot env f c (.ok u) := (evalDenot_eq_ωSup env f c (.ok u)).symm
  rw [hf] at hfold
  rw [hfold, evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, evalUpdateFuel_index, evalFoldLazy_ofPartial, ofPartial_evalFoldFuel]
    exact congrArg (evalFoldPartial .reduce _ (.ok u))
      (funext fun acc ↦ funext fun idx ↦ ofPartial_updateIndexFuel _ acc idx)

/-- `evalUpdateDenot` on array iterator `.[]` applied to an array (`main.tex:780`). -/
@[simp] public theorem evalUpdateDenot_iter_arr (env : DefEnv)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (vs : List Val) :
    evalUpdateDenot env .iter upd c (.ok (.arr vs)) =
      collectArrayLazy ((LazyStream.ofList (vs.map ValResult.ok)).bind upd) := by
  have hb := LazyStream.ωSup_bind
    (mkChain (fun _ ↦ LazyStream.ofList (vs.map ValResult.ok)) (fun _ _ _ ↦ le_refl _))
    (fun n x ↦ LazyStream.ofPartial (LazyStream.takePrefix n (upd x)))
    (fun x _ _ h ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h (upd x)))
  have hupd : (fun x ↦ ωSup (mkChain
      (fun n ↦ LazyStream.ofPartial (LazyStream.takePrefix n (upd x)))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h (upd x))))) = upd :=
    funext fun x ↦ LazyStream.ωSup_takePrefix (upd x)
  rw [LazyStream.ωSup_const, hupd] at hb
  rw [hb, ωSup_collectArrayLazy, evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, evalUpdateFuel_iter_arr]
    rw [← LazyStream.ofPartial_ofList, ← collectArrayLazy_ofPartial, LazyStream.ofPartial_bind]

/-- `evalUpdateDenot` on array iterator `.[]` applied to a boolean (`main.tex:780`). -/
@[simp] public theorem evalUpdateDenot_iter_bool (env : DefEnv)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (b : Bool) :
    evalUpdateDenot env .iter upd c (.ok (.bool b)) = LazyStream.singleton .err := by
  rw [evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by simp

/-- `evalUpdateDenot` on array iterator `.[]` applied to an integer (`main.tex:780`). -/
@[simp] public theorem evalUpdateDenot_iter_int (env : DefEnv)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (m : ℤ) :
    evalUpdateDenot env .iter upd c (.ok (.int m)) = LazyStream.singleton .err := by
  rw [evalUpdateDenot_eq_ωSup]
  exact LazyStream.ωSup_of_eventually_eq _ _ 0 fun n _ ↦ by simp

/-- `evalUpdateDenot` on defined filter call `x(f₁; ...; fₙ)` (`main.tex:781-782`). -/
public theorem evalUpdateDenot_call (env : DefEnv) (name : FilterName) (args : List Filter)
    (d : FilterDef) (hd : env name = some d) (hlen : d.params.length = args.length)
    (upd : ValResult → LazyStream ValResult) (c : Ctx) (u : Val) :
    evalUpdateDenot env (.call name args) upd c (.ok u) =
      evalUpdateDenot env (d.body.substParams d.params args) upd c (.ok u) := by
  have h1 := ωSup_evalUpdateFuel_eq env (d.body.substParams d.params args)
    (fun n x ↦ LazyStream.takePrefix (n + 1) (upd x))
    (fun x _ _ h ↦ LazyStream.takePrefix_mono_nat (Nat.add_le_add_right h 1) (upd x))
    upd (fun x ↦ by
      conv_rhs => rw [← LazyStream.ωSup_takePrefix (upd x), ← LazyStream.ωSup_shift]
      rfl) c (.ok u)
  rw [← h1, evalUpdateDenot_eq_ωSup, ← LazyStream.ωSup_shift]
  exact LazyStream.ωSup_congr fun n ↦ by
    simp only [mkChain_apply, evalUpdateFuel_call_succ, hd, hlen, ↓reduceIte]

/-! ### Table 4 Syntactic Update Equivalences (`tab:update-semantics`, `main.tex:760-788`) -/

/-- Row 1 of Table 4 (`main.tex:773`): `empty |= σ ≡ .`. -/
public theorem update_empty (env : DefEnv) (σ : Filter) :
    FilterEquiv env (.update .empty σ) .id := by
  intro c v
  cases v <;> simp [evalDenot_update]

/-- Row 2 of Table 4 (`main.tex:774`, also `main.tex:418`): `. |= σ ≡ σ`. -/
public theorem update_id (env : DefEnv) (σ : Filter) :
    FilterEquiv env (.update .id σ) σ := by
  intro c v
  cases v <;> simp [evalDenot_update]

/-- Row 3 of Table 4 (`main.tex:775`): `(f | g) |= σ ≡ f |= (g |= σ)`. -/
public theorem update_pipe (env : DefEnv) (f g σ : Filter) :
    FilterEquiv env (.update (.pipe f g) σ) (.update f (.update g σ)) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_update, evalUpdateDenot_pipe]
    congr 1
    exact funext fun x ↦ (evalDenot_update env g σ c x).symm

/-- Single-element `reduce` fold equals a single step application. -/
@[simp] public theorem evalFoldLazy_singleton_reduce (x : ValResult) (u : Val)
    (step : ValResult → ValResult → LazyStream ValResult) :
    evalFoldLazy .reduce (LazyStream.singleton x) (.ok u) step = step (.ok u) x := by
  rw [← LazyStream.ofList_singleton, LazyStream.ofList_cons, LazyStream.ofList_nil,
    evalFoldLazy_cons_reduce]
  have hnil : (fun a ↦ evalFoldLazy .reduce LazyStream.nil a step) = LazyStream.singleton :=
    funext fun a ↦ by cases a <;> simp
  rw [hnil, LazyStream.bind_singleton_right]

private theorem collectArrayLazy_eq_arr {s : LazyStream ValResult} (vs : List Val)
    (h : s = LazyStream.ofList (vs.map ValResult.ok)) :
    collectArrayLazy s = LazyStream.singleton (.ok (.arr vs)) :=
  h ▸ collectArrayLazy_ofList_ok vs

/-- Row 4 of Table 4 (`main.tex:776`): `(f, g) |= σ ≡ (f |= σ) | (g |= σ)`. -/
public theorem update_comma (env : DefEnv) (f g σ : Filter) :
    FilterEquiv env (.update (.comma f g) σ) (.pipe (.update f σ) (.update g σ)) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_update, evalUpdateDenot_comma, evalDenot_pipe]

/-- Row 5 of Table 4 (`main.tex:777`): `(f as $x | g) |= σ ≡ reduce f as $x' (.; g[$x'/$x] |= σ)`
for any fresh variable `$x'` not free in `g` or `σ`. -/
public theorem update_bind (env : DefEnv) (hclosed : ClosedEnv env) (f g σ : Filter)
    (x x' : VarName) (hx' : x' ∉ g.freeVars ∪ σ.freeVars) :
    FilterEquiv env (.update (.bind f x g) σ)
      (.fold .reduce f x' .id (.update (g.renameVar x x') σ)) := by
  simp only [Finset.mem_union, not_or] at hx'
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_update, evalUpdateDenot_bind, evalDenot_fold, evalDenot_id,
      LazyStream.bind_singleton]
    refine evalFoldLazy_congr_step .reduce _ (.ok u) fun acc val ↦ ?_
    have hσ : evalDenot env σ (Function.update c x' val) = evalDenot env σ c :=
      funext fun y ↦ evalDenot_update_notMem hclosed σ c x' val y hx'.2
    rw [hσ, evalUpdateDenot_renameVar hclosed g x x' _ c val acc (Or.inl hx'.1)]

/-- Row 6 of Table 4 (`main.tex:778`):
`(if f then t else e) |= σ ≡ reduce f as $x' (.; if $x' then t |= σ else e |= σ)`
for any fresh variable `$x'` not free in `t`, `e`, or `σ`. -/
public theorem update_ite (env : DefEnv) (hclosed : ClosedEnv env) (f t e σ : Filter)
    (x' : VarName) (hx' : x' ∉ t.freeVars ∪ e.freeVars ∪ σ.freeVars) :
    FilterEquiv env (.update (.ite f t e) σ)
      (.fold .reduce f x' .id (.ite (.var x') (.update t σ) (.update e σ))) := by
  simp only [Finset.mem_union, not_or] at hx'
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_update, evalUpdateDenot_ite, evalDenot_fold, evalDenot_id,
      LazyStream.bind_singleton]
    refine evalFoldLazy_congr_step .reduce _ (.ok u) fun acc b ↦ ?_
    cases acc with
    | err =>
      simp only [evalUpdateDenot_err, evalDenot_err]
      cases b with
      | err => simp
      | ok w => simp only [iteLazy_ok]; split_ifs <;> rfl
    | ok w =>
      simp only [evalDenot_ite, evalDenot_var, Function.update_self, LazyStream.bind_singleton,
        evalDenot_update]
      have hσ : evalDenot env σ (Function.update c x' b) = evalDenot env σ c :=
        funext fun y ↦ evalDenot_update_notMem hclosed σ c x' b y hx'.2
      rw [hσ, evalUpdateDenot_update_notMem hclosed t _ c x' b (.ok w) hx'.1.1,
        evalUpdateDenot_update_notMem hclosed e _ c x' b (.ok w) hx'.1.2]

/-- Row 7 of Table 4 (`main.tex:779`):
`.[f] |= σ ≡ reduce f as $x' (.; .[$x'] |= σ)` for any fresh `$x'` not free in `σ`. -/
public theorem update_index (env : DefEnv) (hclosed : ClosedEnv env) (f σ : Filter)
    (x' : VarName) (hx' : x' ∉ σ.freeVars) :
    FilterEquiv env (.update (.index f) σ)
      (.fold .reduce f x' .id (.update (.index (.var x')) σ)) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_update, evalUpdateDenot_index, evalDenot_fold, evalDenot_id,
      LazyStream.bind_singleton]
    refine evalFoldLazy_congr_step .reduce _ (.ok u) fun acc idx ↦ ?_
    cases acc with
    | err => simp
    | ok w =>
      have hσ : evalDenot env σ (Function.update c x' idx) = evalDenot env σ c :=
        funext fun y ↦ evalDenot_update_notMem hclosed σ c x' idx y hx'
      simp [hσ]

/-- Row 8 of Table 4 (`main.tex:780`, also `main.tex:416`): `.[] |= σ ≡ [.[] | σ]`. -/
public theorem update_iter (env : DefEnv) (σ : Filter) :
    FilterEquiv env (.update .iter σ) (.arr (.pipe .iter σ)) := by
  have herr : collectArrayLazy (LazyStream.singleton .err) = LazyStream.singleton .err := by
    conv_lhs => rw [← LazyStream.ofList_singleton, LazyStream.ofList_cons, LazyStream.ofList_nil]
    exact collectArrayLazy_cons_err LazyStream.nil
  intro c v
  cases v with
  | err => simp
  | ok u =>
    cases u with
    | bool b => simp [evalDenot_update, herr]
    | int m => simp [evalDenot_update, herr]
    | arr vs => simp [evalDenot_update]

/-- Row 9 of Table 4 (`main.tex:781-782`):
`x(f₁; ...; fₙ) |= σ ≡ g[f₁/x₁, ..., fₙ/xₙ] |= σ` if `x(x₁; ...; xₙ) := g`. -/
public theorem update_call (env : DefEnv) (name : FilterName) (args : List Filter)
    (d : FilterDef) (hd : env name = some d) (hlen : d.params.length = args.length)
    (σ : Filter) :
    FilterEquiv env (.update (.call name args) σ)
      (.update (d.body.substParams d.params args) σ) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_update]
    exact evalUpdateDenot_call env name args d hd hlen (evalDenot env σ c) c u

/-- Single-index array update equation (`main.tex:755-758`): for a constant integer index `i`
satisfying `0 ≤ i < vs.length`, `(.[i] |= σ)|^c_[v₀,...,vₙ]` splices `σ|^c_{v_i}` between the
prefix `vs.take i` and suffix `vs.drop (i + 1)` and collects the resulting array. -/
public theorem evalDenot_update_index_const (env : DefEnv) (i : ℕ) (σ : Filter) (c : Ctx)
    (vs : List Val) (hi : i < vs.length) :
    evalDenot env (.update (.index (.int (i : ℤ))) σ) c (.ok (.arr vs)) =
      collectArrayLazy
        (LazyStream.append (LazyStream.ofList ((vs.take i).map ValResult.ok))
          (LazyStream.append (evalDenot env σ c (.ok vs[i]))
            (LazyStream.ofList ((vs.drop (i + 1)).map ValResult.ok)))) := by
  simp [evalDenot_update, hi]

/-! ### jq's Path-Based Update Semantics (`main.tex:694-748`) -/

/-- A jq path is a sequence of array indices `.[i₁]...[iₙ]` (`main.tex:694-698`). -/
public abbrev Path := List ℤ

/-- Retrieve the value at path `p` from `v`, modeling `.[i₁] | ... | .[iₙ]` (`main.tex:696-698`). -/
@[expose] public def evalPath : Val → Path → ValResult
  | v, [] => .ok v
  | v, i :: rest =>
    match indexVal (.ok v) (.ok (.int i)) with
    | .ok w => evalPath w rest
    | .err => .err

/-- Convert a path `[i₁, ..., iₙ]` to its filter `.[i₁] | ... | .[iₙ]` (`main.tex:697`). -/
@[expose] public def pathToFilter : Path → Filter
  | [] => .id
  | i :: rest => .pipe (.index (.int i)) (pathToFilter rest)

/-- `evalPath v p` agrees exactly with evaluating `pathToFilter p` on `v` (`main.tex:696-698`). -/
public theorem evalDenot_pathToFilter (env : DefEnv) (c : Ctx) (v : Val) (p : Path) :
    evalDenot env (pathToFilter p) c (.ok v) = LazyStream.singleton (evalPath v p) := by
  induction p generalizing v with
  | nil => simp [pathToFilter, evalPath]
  | cons i rest ih =>
    simp only [pathToFilter, evalPath, evalDenot_pipe, evalDenot_index, evalDenot_int,
      LazyStream.bind_singleton]
    cases h : indexVal (.ok v) (.ok (.int i)) with
    | err => simp
    | ok w => exact ih w

/-- Collect all paths returned by a path expression `μ` on initial input `v`
(`main.tex:700-703`). -/
@[expose] public def collectPaths : Filter → Val → List Path
  | .id, _ => [[]]
  | .empty, _ => []
  | .iter, .arr vs => (List.range vs.length).map fun i ↦ [(i : ℤ)]
  | .index (.int i), _ => [[i]]
  | .comma f g, v => collectPaths f v ++ collectPaths g v
  | .pipe f g, v =>
    (collectPaths f v).flatMap fun p ↦
      match evalPath v p with
      | .ok w => (collectPaths g w).map (p ++ ·)
      | .err => []
  | _, _ => []

/-- Apply a single-path update (`none` deletes the element as `empty`, `some w` replaces it) at
path `p` in `v`, matching jq's path-update behavior (`main.tex:701-741`). -/
@[expose] public def jqUpdateAtPath (upd : Val → Option Val) : Path → Val → Val
  | [], v => (upd v).getD v
  | [i], .arr vs =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then
      match upd vs[i.toNat] with
      | none => .arr (vs.take i.toNat ++ vs.drop (i.toNat + 1))
      | some w => .arr (vs.take i.toNat ++ [w] ++ vs.drop (i.toNat + 1))
    else .arr vs
  | i :: j :: rest, .arr vs =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then
      let w := jqUpdateAtPath upd (j :: rest) vs[i.toNat]
      .arr (vs.take i.toNat ++ [w] ++ vs.drop (i.toNat + 1))
    else .arr vs
  | _ :: _, v => v

/-- jq's two-phase path-based update: first collect all paths from the initial input `v`, then
sequentially update each collected path (`main.tex:700-703`, `718-748`). -/
@[expose] public def jqPathUpdate (μ : Filter) (upd : Val → Option Val) (v : Val) : Val :=
  (collectPaths μ v).foldl (fun acc p ↦ jqUpdateAtPath upd p acc) v

/-! ### Section 3.3 and Section 2 Update Examples -/

/-- Nested update example (`main.tex:705-712`): `(.[] | .[]) |= (. + 1)` on `[[1, 2], [3, 4]]`
yields `⟨[[2, 3], [4, 5]]⟩` under Färber's semantics and agrees with jq's path-based update. -/
public theorem example_nested_update :
    let μ : Filter := .pipe .iter .iter
    let σ : Filter := .cart .add .id (.int 1)
    let input : Val := .arr [.arr [.int 1, .int 2], .arr [.int 3, .int 4]]
    let expected : Val := .arr [.arr [.int 2, .int 3], .arr [.int 4, .int 5]]
    evalDenot emptyDefEnv (.update μ σ) emptyCtx (.ok input) =
        LazyStream.singleton (.ok expected) ∧
      collectPaths μ input = [[0, 0], [0, 1], [1, 0], [1, 1]] ∧
      jqPathUpdate μ (fun v ↦ match v with | .int n => some (.int (n + 1)) | _ => none) input =
        expected := by
  refine ⟨?_, ?_, ?_⟩
  · have h12 : collectArrayLazy (LazyStream.cons (.ok (.int 2))
        (LazyStream.singleton (.ok (.int 3)))) =
        LazyStream.singleton (.ok (.arr [.int 2, .int 3])) :=
      collectArrayLazy_eq_arr [.int 2, .int 3] (by simp [← LazyStream.ofList_singleton])
    have h34 : collectArrayLazy (LazyStream.cons (.ok (.int 4))
        (LazyStream.singleton (.ok (.int 5)))) =
        LazyStream.singleton (.ok (.arr [.int 4, .int 5])) :=
      collectArrayLazy_eq_arr [.int 4, .int 5] (by simp [← LazyStream.ofList_singleton])
    have hall : collectArrayLazy (LazyStream.cons (.ok (.arr [.int 2, .int 3]))
        (LazyStream.singleton (.ok (.arr [.int 4, .int 5])))) =
        LazyStream.singleton (.ok (.arr [.arr [.int 2, .int 3], .arr [.int 4, .int 5]])) :=
      collectArrayLazy_eq_arr [.arr [.int 2, .int 3], .arr [.int 4, .int 5]]
        (by simp [← LazyStream.ofList_singleton])
    simp [evalDenot_update, h12, h34, hall]
  · decide
  · decide

/-- Example `ex:update` (`main.tex:718-728`): on `[1, 2, 2, 3]`, `.[] |= (if . = 2 then empty
else .)` deletes both occurrences of `2` under Färber's denotational semantics (`[1, 3]`),
whereas jq's path-based update shifts indices after deleting the first `2` and yields
`[1, 2, 3]`. -/
public theorem example_delete_twos_comparison :
    let g : Filter := .ite (.cart .eq .id (.int 2)) .empty .id
    let input : Val := .arr [.int 1, .int 2, .int 2, .int 3]
    let farberOut : Val := .arr [.int 1, .int 3]
    let jqOut : Val := .arr [.int 1, .int 2, .int 3]
    evalDenot emptyDefEnv (.update .iter g) emptyCtx (.ok input) =
        LazyStream.singleton (.ok farberOut) ∧
      collectPaths .iter input = [[0], [1], [2], [3]] ∧
      jqPathUpdate .iter (fun v ↦ if v = .int 2 then none else some v) input = jqOut ∧
      farberOut ≠ jqOut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h13 : collectArrayLazy (LazyStream.cons (.ok (.int 1))
        (LazyStream.singleton (.ok (.int 3)))) =
        LazyStream.singleton (.ok (.arr [.int 1, .int 3])) :=
      collectArrayLazy_eq_arr [.int 1, .int 3] (by simp [← LazyStream.ofList_singleton])
    simp [evalDenot_update, h13]
  · decide
  · decide
  · decide

/-- Example `ex:update-comma` (`main.tex:734-741`): on `[[0]]`,
`(.[], (.[] | .[])) |= (if . = [0] then [1, 1] else . + 1)` yields `[[2, 2]]` under Färber's
interleaved semantics, whereas jq's path-based update builds only `[0]` and `[0, 0]` from the
initial value and yields `[[2, 1]]`. -/
public theorem example_update_comma_comparison :
    let μ : Filter := .comma .iter (.pipe .iter .iter)
    let g : Filter := .ite (.cart .eq .id (.arr (.int 0)))
      (.arr (.comma (.int 1) (.int 1))) (.cart .add .id (.int 1))
    let input : Val := .arr [.arr [.int 0]]
    let farberOut : Val := .arr [.arr [.int 2, .int 2]]
    let jqOut : Val := .arr [.arr [.int 2, .int 1]]
    evalDenot emptyDefEnv (.update μ g) emptyCtx (.ok input) =
        LazyStream.singleton (.ok farberOut) ∧
      collectPaths μ input = [[0], [0, 0]] ∧
      jqPathUpdate μ (fun v ↦
        if v = .arr [.int 0] then some (.arr [.int 1, .int 1])
        else match v with | .int n => some (.int (n + 1)) | _ => some v) input = jqOut ∧
      farberOut ≠ jqOut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h11 : collectArrayLazy (LazyStream.cons (.ok (.int 1))
        (LazyStream.singleton (.ok (.int 1)))) =
        LazyStream.singleton (.ok (.arr [.int 1, .int 1])) :=
      collectArrayLazy_eq_arr [.int 1, .int 1] (by simp [← LazyStream.ofList_singleton])
    have h22 : collectArrayLazy (LazyStream.cons (.ok (.int 2))
        (LazyStream.singleton (.ok (.int 2)))) =
        LazyStream.singleton (.ok (.arr [.int 2, .int 2])) :=
      collectArrayLazy_eq_arr [.int 2, .int 2] (by simp [← LazyStream.ofList_singleton])
    simp [evalDenot_update, h11, h22]
  · decide
  · decide
  · decide

/-- Variable-scoping isolation in updates (`main.tex:799-809`):
`0 as $x | (1 as $x | .[$x]) |= $x` on `[1, 2, 3]` replaces index `1` with `0` (the outer `$x`),
not `1` (the inner `$x`), yielding `[1, 0, 3]`. -/
public theorem example_update_var_isolation :
    let f : Filter :=
      .bind (.int 0) "x" (.update (.bind (.int 1) "x" (.index (.var "x"))) (.var "x"))
    evalDenot emptyDefEnv f emptyCtx (.ok (.arr [.int 1, .int 2, .int 3])) =
      LazyStream.singleton (.ok (.arr [.int 1, .int 0, .int 3])) := by
  have h103 : collectArrayLazy (LazyStream.cons (.ok (.int 1))
      (LazyStream.cons (.ok (.int 0)) (LazyStream.cons (.ok (.int 3)) LazyStream.nil))) =
      LazyStream.singleton (.ok (.arr [.int 1, .int 0, .int 3])) := by
    simpa using collectArrayLazy_ofList_ok [.int 1, .int 0, .int 3]
  simp [evalDenot_update, h103]

/-- Multi-output update on `.` (`main.tex:422-423`): `. |= (1, 2)` on `0` yields `⟨1, 2⟩`. -/
public theorem example_update_multi_output_id :
    evalDenot emptyDefEnv (.update .id (.comma (.int 1) (.int 2))) emptyCtx (.ok (.int 0)) =
      LazyStream.ofList [.ok (.int 1), .ok (.int 2)] := by
  simp [evalDenot_update, ← LazyStream.ofList_singleton]

/-- Multi-output update on `.[]` (`main.tex:424-425`): `.[] |= (., .)` on `[1, 2]` duplicates
each element, yielding `⟨[1, 1, 2, 2]⟩`. -/
public theorem example_update_multi_output_iter :
    evalDenot emptyDefEnv (.update .iter (.comma .id .id)) emptyCtx
        (.ok (.arr [.int 1, .int 2])) =
      LazyStream.singleton (.ok (.arr [.int 1, .int 1, .int 2, .int 2])) := by
  have h1122 : collectArrayLazy (LazyStream.cons (.ok (.int 1))
      (LazyStream.cons (.ok (.int 1)) (LazyStream.cons (.ok (.int 2))
        (LazyStream.singleton (.ok (.int 2)))))) =
      LazyStream.singleton (.ok (.arr [.int 1, .int 1, .int 2, .int 2])) :=
    collectArrayLazy_eq_arr [.int 1, .int 1, .int 2, .int 2]
      (by simp [← LazyStream.ofList_singleton])
  simp [evalDenot_update, h1122]

end Papers.arxiv_2302_10576
