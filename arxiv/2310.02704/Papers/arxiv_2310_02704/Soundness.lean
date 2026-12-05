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

public import Papers.arxiv_2310_02704.ThingolHRS
public import Papers.arxiv_2310_02704.PatternSoundness

/-!
# Dictionary, Constant, Arity-Dispatch, and Partial-Correctness Soundness (§2, §4.1, §4.4–§4.5)

Proves the operational soundness theorems for top-level constants, curried/η-expanded calls,
Haskell98 type-class dictionary construction and method projection, and Section 2 partial-only
correctness from Terru Stübinger and Lars Hupel, *Extending Isabelle/HOL's Code Generator with
support for the Go programming language* (`arXiv:2310.02704`):

- **Section 4.4 top-level constant soundness (`translateConst_nullary_sound`)**: translating
  top-level Thingol constants as nullary Go functions preserves value semantics
  (`main.tex:666-676`).
- **Section 4.1 arity-case soundness (`mkGoCurriedCalls_step`, `mkGoEtaWrap_eval_cons`)**:
  over-saturated curried applications and unsaturated η-expanded lambdas preserve evaluation
  semantics (`main.tex:395-421`).
- **Section 4.5 full dictionary & method-projection soundness (`translateDict_super_sound`,
  `translateDict_sound`, `translateClassOp_fieldSel_sound`)**: dictionary variables, superclass
  field projections (`d.S_C`), ground and constrained/polymorphic instance dictionary constructors,
  and method closure projections preserve `ValRel` (`main.tex:705-748`).
- **Section 2 HRS partial-only correctness witness (`hrs_not_total_under_go`,
  `main.tex:167-170`)**: concrete well-formed Thingol program `cbnWitnessProg` whose term reduces
  to `Zero` in Thingol's non-deterministic HRS while its Go translation diverges under Go's
  call-by-value semantics.

## Main definitions

- `SaturatedBody`: syntactic predicate characterizing Thingol terms whose head applications
  (`const`, `con`, `classOp`) are saturated (no unsaturated polymorphic head).
- `cbnWitnessProg`, `cbnWitnessTerm`: concrete Section 2 non-totality witness program and term.

## Main results

- `translateConst_nullary_sound`: §4.4 nullary constant translation preserves semantics.
- `mkGoCurriedCalls_step`, `mkGoEtaWrap_eval_cons`: §4.1 over-saturated and η-expanded soundness.
- `translateDict_super_sound`, `translateDict_sound`: §4.5 full `DictEval` soundness.
- `translateClassOp_fieldSel_sound`: §4.5 class-method field selection soundness.
- `hrs_not_total_under_go`: §2 witness of partial-only (non-total) correctness wrt HRS.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Section 4.4: Top-Level Constant Nullary Function Soundness (`main.tex:666-676`) -/

/-- **Section 4.4 Top-Level Constant Soundness (`main.tex:666-676`)**:
A Thingol top-level constant (`paramTys = []`, single equation `⟨[], rhs⟩`) translates into a
nullary Go function `func c[ᾱ](dictParams...) type(γ) { stmt(rhs) }`. Evaluating `c[τ̄](d̄)` in
Go evaluates `rhs` under the exact instantiated type and dictionary arguments, preserving value
semantics identically. -/
theorem translateConst_nullary_sound {P : ThingolProg} (hwf : WellFormedProg P)
    {f : String} {fd : FunDecl} {rhs : ThingolTerm}
    (hfun : P.lookupFun f = some fd)
    (hconst : fd.paramTys = [])
    (hclauses : fd.clauses = [⟨[], rhs⟩])
    {ρG : GoEnv} {τs : List ThingolTy} {ds : List DictExpr} {dGoVals : List GoVal} {vG : GoVal}
    (hds : GoExprListEval (translateProg P) ρG (ds.map (translateDictExpr P)) dGoVals)
    (hdlen : dGoVals.length = fd.dictParams.length)
    (hrhs : GoStmtEval (translateProg P)
      (goBindVars (fd.dictParams.map Prod.fst) dGoVals [])
      ((translateStmt P rhs).substTy (fd.tyParams.zip (τs.map (translateType P))))
      (.ret [vG])) :
    GoExprEval (translateProg P) ρG
      (translateExpr P (.const f τs ds)) vG := by
  have hfun' : P.funs.find? (fun g ↦ g.name == f) = some fd := hfun
  have hfd_mem : fd ∈ P.funs := List.mem_of_find?_eq_some hfun'
  have hfd_beq := List.find?_some hfun'
  have hfd_name : fd.name = f := beq_iff_eq.mp hfd_beq
  have hdecl_mem : translateFunDecl P fd ∈ translateProg P := mem_translateProg_of_fun hfd_mem
  rw [translateFunDecl_nullary hconst hclauses, hfd_name] at hdecl_mem
  have hlk := lookupFunc_of_mem hdecl_mem hwf.funcNamesNodup
  have hexpr : translateExpr P (.const f τs ds) =
      GoExpr.funcCall f (τs.map (translateType P)) (ds.map (translateDictExpr P)) := by
    conv_lhs => unfold translateExpr
    simp [hfun, hconst, translateExprList]
  rw [hexpr]
  refine .funcCall hlk hds ?_ ?_
  · simp [hdlen]
  · simpa [List.map_map, Function.comp_def] using hrhs

/-! ### Section 4.1: Curried Over-Saturated & η-Expanded Application Soundness -/

/-- **Section 4.1 Over-Saturated Call Soundness (`main.tex:399-413`)**:
If `fn` evaluates to a unary Go closure and `a` evaluates to `va` whose body returns `v`, then
`mkGoCurriedCalls fn [a]` evaluates to `v`. -/
theorem mkGoCurriedCalls_step {G : GoProg} {ρ : GoEnv} {fn a : GoExpr}
    {params : List (String × GoTy)} {retTys : List GoTy} {body : GoStmt} {ρClo : GoEnv}
    {va v : GoVal}
    (hfn : GoExprEval G ρ fn (.vClosure params retTys body ρClo))
    (ha : GoExprEval G ρ a va)
    (hlen : params.length = 1)
    (hbody : GoStmtEval G (goBindVars (params.map Prod.fst) [va] ρClo) body (.ret [v])) :
    GoExprEval G ρ (mkGoCurriedCalls fn [a]) v := by
  simp only [mkGoCurriedCalls_cons, mkGoCurriedCalls_nil]
  exact .callExpr hfn (.cons ha .nil) (by simp [hlen]) hbody

/-- **Section 4.1 Unsaturated η-Expansion Closure Formation (`main.tex:398`)**:
For any non-empty remaining parameter list `(y, τ) :: rest`, `mkGoEtaWrap` evaluates immediately
to a Go closure taking `(y, τ)` and returning the nested η-wrapped expression. -/
theorem mkGoEtaWrap_eval_cons {G : GoProg} {ρ : GoEnv} (retTy : GoTy) (inner : GoExpr)
    (y : String) (τ : GoTy) (rest : List (String × GoTy)) :
    GoExprEval G ρ (mkGoEtaWrap retTy inner ((y, τ) :: rest))
      (.vClosure [(y, τ)] [rest.foldr (fun p acc ↦ GoTy.tfunc [p.2] [acc]) retTy]
        (.ret [mkGoEtaWrap retTy inner rest]) ρ) :=
  .funcLit

/-! ### Type-Substitution Commutation Helpers (`substTy`) -/

/-- `GoTy.subst []` is the identity on Go types. -/
theorem goTy_subst_nil : ∀ τ : GoTy, τ.subst [] = τ
  | .tvar _ => rfl
  | .tbool => rfl
  | .tany => rfl
  | .tstruct _ args => by
      simp only [GoTy.subst, GoTy.tstruct.injEq, true_and]
      exact goTy_substList_nil args
  | .tiface _ args => by
      simp only [GoTy.subst, GoTy.tiface.injEq, true_and]
      exact goTy_substList_nil args
  | .tfunc ps rs => by
      simp only [GoTy.subst, GoTy.tfunc.injEq]
      exact ⟨goTy_substList_nil ps, goTy_substList_nil rs⟩
where
  goTy_substList_nil : ∀ l : List GoTy, GoTy.subst.substList [] l = l
    | [] => rfl
    | t :: ts => by simp [GoTy.subst.substList, goTy_subst_nil t, goTy_substList_nil ts]

/-- `GoFunHead.substTy []` is the identity. -/
theorem goFunHead_substTy_nil (h : GoFunHead) : h.substTy [] = h := by
  cases h with
  | mk params retTys =>
      simp only [GoFunHead.substTy_mk, goTy_subst_nil.goTy_substList_nil, GoFunHead.mk.injEq,
        and_true]
      induction params with
      | nil => rfl
      | cons p ps ih => simp [goTy_subst_nil]

mutual
  /-- `GoExpr.substTy []` is the identity on Go expressions. -/
  theorem goExpr_substTy_nil : ∀ e : GoExpr, e.substTy [] = e
    | .var _ => rfl
    | .funcCall _ _ args => by
        simp [GoExpr.substTy, goTy_subst_nil.goTy_substList_nil, substTyExprList_nil args]
    | .structLit _ _ fs => by
        simp [GoExpr.substTy, goTy_subst_nil.goTy_substList_nil, substTyExprList_nil fs]
    | .funcLit h b => by
        simp [GoExpr.substTy, goFunHead_substTy_nil h, goStmt_substTy_nil b]
    | .fieldSel e _ => by simp [GoExpr.substTy, goExpr_substTy_nil e]
    | .typeConv _ _ e => by
        simp [GoExpr.substTy, goTy_subst_nil.goTy_substList_nil, goExpr_substTy_nil e]
    | .nilVal => rfl
    | .callExpr fn args => by
        simp [GoExpr.substTy, goExpr_substTy_nil fn, substTyExprList_nil args]
    | .boolLit _ => rfl
    | .eq e1 e2 => by simp [GoExpr.substTy, goExpr_substTy_nil e1, goExpr_substTy_nil e2]
    | .and e1 e2 => by simp [GoExpr.substTy, goExpr_substTy_nil e1, goExpr_substTy_nil e2]

  /-- `substTyExprList []` is the identity on Go expression lists. -/
  theorem substTyExprList_nil : ∀ es : List GoExpr, substTyExprList [] es = es
    | [] => rfl
    | e :: es => by simp [substTyExprList, goExpr_substTy_nil e, substTyExprList_nil es]

  /-- `GoStmt.substTy []` is the identity on Go statements. -/
  theorem goStmt_substTy_nil : ∀ s : GoStmt, s.substTy [] = s
    | .ret es => by simp [GoStmt.substTy, substTyExprList_nil es]
    | .varDecl _ e s => by simp [GoStmt.substTy, goExpr_substTy_nil e, goStmt_substTy_nil s]
    | .multiCallDecl _ _ _ args s => by
        simp [GoStmt.substTy, goTy_subst_nil.goTy_substList_nil, substTyExprList_nil args,
          goStmt_substTy_nil s]
    | .ifSeq c t r => by
        simp [GoStmt.substTy, goExpr_substTy_nil c, goStmt_substTy_nil t, goStmt_substTy_nil r]
    | .ifElse c t e => by
        simp [GoStmt.substTy, goExpr_substTy_nil c, goStmt_substTy_nil t, goStmt_substTy_nil e]
    | .typeAssert _ _ e _ _ n => by
        simp [GoStmt.substTy, goExpr_substTy_nil e, goTy_subst_nil.goTy_substList_nil,
          goStmt_substTy_nil n]
    | .blockSeq s1 s2 => by simp [GoStmt.substTy, goStmt_substTy_nil s1, goStmt_substTy_nil s2]
    | .panic _ => rfl
    | .skip => rfl
end

/-- `ThingolTy.subst []` is the identity on Thingol types. -/
theorem thingolTy_subst_nil : ∀ τ : ThingolTy, τ.subst [] = τ
  | .tvar _ => rfl
  | .tcon _ args => by
      simp only [ThingolTy.subst, ThingolTy.tcon.injEq, true_and]
      exact thingolTy_substList_nil args
  | .arrow d c => by simp [ThingolTy.subst, thingolTy_subst_nil d, thingolTy_subst_nil c]
where
  thingolTy_substList_nil : ∀ l : List ThingolTy, ThingolTy.subst.substList [] l = l
    | [] => rfl
    | t :: ts => by
        simp [ThingolTy.subst.substList, thingolTy_subst_nil t, thingolTy_substList_nil ts]

/-- `ThingolPat.substTy []` is the identity on patterns. -/
theorem thingolPat_substTy_nil : ∀ p : ThingolPat, p.substTy [] = p
  | .pvar _ => rfl
  | .pcon _ _ ps => by
      simp only [ThingolPat.substTy, thingolTy_subst_nil.thingolTy_substList_nil,
        ThingolPat.pcon.injEq, true_and]
      exact substTyList_nil ps
where
  substTyList_nil : ∀ ps : List ThingolPat, ThingolPat.substTy.substTyList [] ps = ps
    | [] => rfl
    | p :: ps => by
        simp [ThingolPat.substTy.substTyList, thingolPat_substTy_nil p, substTyList_nil ps]

/-- `DictExpr.substTy []` is the identity on dictionary expressions. -/
theorem dictExpr_substTy_nil : ∀ d : DictExpr, d.substTy [] = d
  | .dVar _ => rfl
  | .dSuper _ _ inner => by simp [DictExpr.substTy, dictExpr_substTy_nil inner]
  | .dInst _ _ ds => by
      simp only [DictExpr.substTy, thingolTy_subst_nil.thingolTy_substList_nil,
        DictExpr.dInst.injEq, true_and]
      exact substTyList_nil ds
where
  substTyList_nil : ∀ ds : List DictExpr, DictExpr.substTy.substTyList [] ds = ds
    | [] => rfl
    | d :: ds => by simp [DictExpr.substTy.substTyList, dictExpr_substTy_nil d, substTyList_nil ds]

/-- `ThingolTerm.substTy []` is the identity on Thingol terms. -/
theorem thingolTerm_substTy_nil : ∀ t : ThingolTerm, t.substTy [] = t
  | .var _ => rfl
  | .const _ _ _ => by
      simp [ThingolTerm.substTy, thingolTy_subst_nil.thingolTy_substList_nil,
        dictExpr_substTy_nil.substTyList_nil]
  | .con _ _ => by simp [ThingolTerm.substTy, thingolTy_subst_nil.thingolTy_substList_nil]
  | .classOp _ _ d => by simp [ThingolTerm.substTy, dictExpr_substTy_nil d]
  | .lam _ _ _ b => by
      simp [ThingolTerm.substTy, thingolTy_subst_nil, thingolTerm_substTy_nil b]
  | .app f a => by simp [ThingolTerm.substTy, thingolTerm_substTy_nil f, thingolTerm_substTy_nil a]
  | .case_ s _ _ brs => by
      simp only [ThingolTerm.substTy, thingolTy_subst_nil, thingolTerm_substTy_nil s,
        ThingolTerm.case_.injEq, true_and]
      exact substTyBranches_nil brs
where
  substTyBranches_nil : ∀ brs : List (ThingolPat × ThingolTerm),
      ThingolTerm.substTy.substTyBranches [] brs = brs
    | [] => rfl
    | (p, b) :: rest => by
        simp [ThingolTerm.substTy.substTyBranches, thingolPat_substTy_nil p,
          thingolTerm_substTy_nil b, substTyBranches_nil rest]

/-- `substTyExprList` equals `List.map (GoExpr.substTy θ)`. -/
theorem substTyExprList_eq_map (θ : List (String × GoTy)) :
    ∀ es : List GoExpr, substTyExprList θ es = es.map (GoExpr.substTy θ)
  | [] => rfl
  | e :: es => by simp [substTyExprList, substTyExprList_eq_map θ es]

/-- `DictExpr.substTy.substTyList` equals `List.map (DictExpr.substTy θ)`. -/
theorem dictExpr_substTyList_eq_map (θ : List (String × ThingolTy)) :
    ∀ ds : List DictExpr, DictExpr.substTy.substTyList θ ds = ds.map (DictExpr.substTy θ)
  | [] => rfl
  | d :: ds => by simp [DictExpr.substTy.substTyList, dictExpr_substTyList_eq_map θ ds]

/-- `translateType_subst` lifted to `List.map` with `GoTy.subst.substList`. -/
theorem goTy_substList_map_translateType (P : ThingolProg) (θ : List (String × ThingolTy))
    (l : List ThingolTy) :
    GoTy.subst.substList (translateTySubst P θ) (l.map (translateType P)) =
      (ThingolTy.subst.substList θ l).map (translateType P) := by
  rw [← translateTypeList_eq_map, ← translateTypeList_eq_map]
  exact (translateTypeList_subst P θ l).symm

/-- `zip` with `map (translateType P)` equals `translateTySubst`. -/
theorem zip_map_translateType (P : ThingolProg) (αs : List String) (τs : List ThingolTy) :
    αs.zip (τs.map (translateType P)) = translateTySubst P (αs.zip τs) := by
  induction αs generalizing τs with
  | nil => simp
  | cons a as ih =>
      cases τs with
      | nil => simp
      | cons τ τs' => simp [ih]

/-- Type substitution commutes unconditionally with `translateDictExpr` (`§4.5`). -/
theorem translateDictExpr_substTy (P : ThingolProg) (θ : List (String × ThingolTy)) :
    ∀ d : DictExpr,
      (translateDictExpr P d).substTy (translateTySubst P θ) =
        translateDictExpr P (d.substTy θ)
  | .dVar _ => rfl
  | .dSuper _ _ inner => by
      simp [translateDictExpr, DictExpr.substTy, GoExpr.substTy,
        translateDictExpr_substTy P θ inner]
  | .dInst _ _ ds => by
      simp only [translateDictExpr, DictExpr.substTy, GoExpr.substTy,
        goTy_substList_map_translateType, GoExpr.funcCall.injEq, true_and]
      rw [substTyExprList_eq_map, translateDictExprList_eq_map, translateDictExprList_eq_map,
        dictExpr_substTyList_eq_map, List.map_map, List.map_map]
      exact List.map_congr_left fun d _ ↦ translateDictExpr_substTy P θ d

/-- Type substitution preserves pattern variables. -/
theorem thingolPat_vars_substTy (θ : List (String × ThingolTy)) :
    ∀ p : ThingolPat, (p.substTy θ).vars = p.vars
  | .pvar _ => rfl
  | .pcon _ _ ps => varsList_substTy ps
where
  varsList_substTy : ∀ ps : List ThingolPat,
      ThingolPat.vars.varsList (ThingolPat.substTy.substTyList θ ps) =
        ThingolPat.vars.varsList ps
    | [] => rfl
    | p :: ps => by
        simp [ThingolPat.substTy.substTyList, ThingolPat.vars.varsList,
          thingolPat_vars_substTy θ p, varsList_substTy ps]

/-- Type substitution preserves dictionary free variables. -/
theorem dictExpr_freeVars_substTy (θ : List (String × ThingolTy)) :
    ∀ d : DictExpr, (d.substTy θ).freeVars = d.freeVars
  | .dVar _ => rfl
  | .dSuper _ _ inner => dictExpr_freeVars_substTy θ inner
  | .dInst _ _ ds => freeVarsList_substTy ds
where
  freeVarsList_substTy : ∀ ds : List DictExpr,
      DictExpr.freeVars.freeVarsList (DictExpr.substTy.substTyList θ ds) =
        DictExpr.freeVars.freeVarsList ds
    | [] => rfl
    | d :: ds => by
        simp [DictExpr.substTy.substTyList, DictExpr.freeVars.freeVarsList,
          dictExpr_freeVars_substTy θ d, freeVarsList_substTy ds]

/-- Type substitution preserves `ThingolTerm.allVars`. -/
theorem thingolTerm_allVars_substTy (θ : List (String × ThingolTy)) :
    ∀ t : ThingolTerm, (t.substTy θ).allVars = t.allVars
  | .var _ => rfl
  | .const _ _ ds => dictExpr_freeVars_substTy.freeVarsList_substTy θ ds
  | .con _ _ => rfl
  | .classOp _ _ d => dictExpr_freeVars_substTy θ d
  | .lam _ _ _ b => by
      simp [ThingolTerm.substTy, ThingolTerm.allVars, thingolTerm_allVars_substTy θ b]
  | .app f a => by
      simp [ThingolTerm.substTy, ThingolTerm.allVars,
        thingolTerm_allVars_substTy θ f, thingolTerm_allVars_substTy θ a]
  | .case_ s _ _ brs => by
      simp only [ThingolTerm.substTy, ThingolTerm.allVars, thingolTerm_allVars_substTy θ s]
      rw [allVarsBranches_substTy brs]
where
  allVarsBranches_substTy : ∀ brs : List (ThingolPat × ThingolTerm),
      ThingolTerm.allVars.allVarsBranches (ThingolTerm.substTy.substTyBranches θ brs) =
        ThingolTerm.allVars.allVarsBranches brs
    | [] => rfl
    | (p, b) :: rest => by
        simp [ThingolTerm.substTy.substTyBranches, ThingolTerm.allVars.allVarsBranches,
          thingolPat_vars_substTy θ p, thingolTerm_allVars_substTy θ b,
          allVarsBranches_substTy rest]

/-- Type substitution commutes with `ThingolTerm.splitApp`. -/
theorem splitApp_substTy (θ : List (String × ThingolTy)) :
    ∀ t : ThingolTerm,
      (t.substTy θ).splitApp = (t.splitApp.1.substTy θ, t.splitApp.2.map (ThingolTerm.substTy θ))
  | .var _ => rfl
  | .const _ _ _ => rfl
  | .con _ _ => rfl
  | .classOp _ _ _ => rfl
  | .lam _ _ _ _ => rfl
  | .case_ _ _ _ _ => rfl
  | .app f a => by
      simp only [ThingolTerm.substTy, ThingolTerm.splitApp, splitApp_substTy θ f, List.map_append,
        List.map_singleton]

/-- Type substitution commutes with `mkGoCurriedCalls`. -/
theorem mkGoCurriedCalls_substTy (θG : List (String × GoTy)) (fn : GoExpr) (args : List GoExpr) :
    (mkGoCurriedCalls fn args).substTy θG =
      mkGoCurriedCalls (fn.substTy θG) (args.map (GoExpr.substTy θG)) := by
  induction args generalizing fn with
  | nil => rfl
  | cons a as ih =>
      simp only [mkGoCurriedCalls_cons, List.map_cons]
      exact ih (.callExpr fn [a])

/-- Helper: `ThingolPat.substTy.substTyList` equals `List.map (ThingolPat.substTy θ)`. -/
theorem patSubstTyList_eq_map (θ : List (String × ThingolTy)) :
    ∀ ps : List ThingolPat, ThingolPat.substTy.substTyList θ ps = ps.map (ThingolPat.substTy θ)
  | [] => rfl
  | p :: ps => by simp [ThingolPat.substTy.substTyList, patSubstTyList_eq_map θ ps]

/-- Helper: each element of `ts` has `termSize` bounded by `termListSize ts`. -/
private theorem termSize_le_termListSize {a : ThingolTerm} :
    ∀ {ts : List ThingolTerm}, a ∈ ts → termSize a ≤ termListSize ts
  | [], h => nomatch h
  | t :: ts, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · simp only [termListSize_cons]; omega
      · have ih := termSize_le_termListSize htl
        simp only [termListSize_cons]; omega

mutual
  /-- Type substitution commutes with `translatePat` (both statement and returned `nextIdx`). -/
  theorem translatePat_substTy (P : ThingolProg) (θ : List (String × ThingolTy)) (base : ℕ) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String) (bc : GoStmt),
        ((translatePat P base nextIdx scrutVar pat bc).1.substTy (translateTySubst P θ),
         (translatePat P base nextIdx scrutVar pat bc).2) =
        translatePat P base nextIdx scrutVar (pat.substTy θ) (bc.substTy (translateTySubst P θ))
    | .pvar x, _, _, _ => by
        simp [translatePat, ThingolPat.substTy, GoStmt.substTy, GoExpr.substTy]
    | .pcon c τs subpats, nextIdx, scrutVar, bc => by
        have hlen : (ThingolPat.substTy.substTyList θ subpats).length = subpats.length := by
          rw [patSubstTyList_eq_map, List.length_map]
        have hzip : ∀ start,
            (freshVars base start subpats.length).zip (ThingolPat.substTy.substTyList θ subpats) =
            ((freshVars base start subpats.length).zip subpats).map
              (fun p ↦ (p.1, p.2.substTy θ)) := by
          intro start
          rw [patSubstTyList_eq_map]
          have : ∀ (xs : List String) (ps : List ThingolPat),
              xs.zip (ps.map (ThingolPat.substTy θ)) =
                (xs.zip ps).map (fun p ↦ (p.1, p.2.substTy θ)) := by
            intro xs
            induction xs with
            | nil => intro ps; simp
            | cons x xs' ihx =>
                intro ps
                cases ps with
                | nil => simp
                | cons q qs => simp [ihx]
          exact this _ _
        conv_lhs => unfold translatePat
        conv_rhs => simp only [ThingolPat.substTy]; unfold translatePat
        by_cases hs : P.isSingleCtor c = true
        · simp only [hs, ↓reduceIte]
          cases hsub : subpats with
          | nil => simp [ThingolPat.substTy.substTyList]
          | cons p0 ps0 =>
              simp only [ThingolPat.substTy.substTyList, List.isEmpty_cons, Bool.false_eq_true,
                ↓reduceIte, GoStmt.substTy, substTyExprList, GoExpr.substTy,
                goTy_substList_map_translateType]
              have ih := translatePats_substTy P θ base (nextIdx + (p0 :: ps0).length)
                ((freshVars base nextIdx (p0 :: ps0).length).zip (p0 :: ps0)) bc
              have h1 := congrArg Prod.fst ih
              have h2 := congrArg Prod.snd ih
              dsimp only at h1 h2
              rw [show (p0.substTy θ :: ThingolPat.substTy.substTyList θ ps0) =
                    ThingolPat.substTy.substTyList θ (p0 :: ps0) from rfl,
                ← hsub, hlen, hzip nextIdx, hsub]
              simp only [Prod.mk.injEq]
              exact ⟨by rw [h1], h2⟩
        · have hsf : P.isSingleCtor c = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          cases hsub : subpats with
          | nil =>
              simp [ThingolPat.substTy.substTyList, GoStmt.substTy, GoExpr.substTy,
                goTy_substList_map_translateType]
          | cons p0 ps0 =>
              simp only [ThingolPat.substTy.substTyList, List.isEmpty_cons, Bool.false_eq_true,
                ↓reduceIte, GoStmt.substTy, substTyExprList, GoExpr.substTy,
                goTy_substList_map_translateType]
              have ih := translatePats_substTy P θ base (nextIdx + 2 + (p0 :: ps0).length)
                ((freshVars base (nextIdx + 2) (p0 :: ps0).length).zip (p0 :: ps0)) bc
              have h1 := congrArg Prod.fst ih
              have h2 := congrArg Prod.snd ih
              dsimp only at h1 h2
              rw [show (p0.substTy θ :: ThingolPat.substTy.substTyList θ ps0) =
                    ThingolPat.substTy.substTyList θ (p0 :: ps0) from rfl,
                ← hsub, hlen, hzip (nextIdx + 2), hsub]
              simp only [Prod.mk.injEq]
              exact ⟨by rw [h1], h2⟩
  termination_by pat => patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- List-level companion to `translatePat_substTy`. -/
  theorem translatePats_substTy (P : ThingolProg) (θ : List (String × ThingolTy)) (base : ℕ) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat)) (bc : GoStmt),
        ((translatePats P base nextIdx items bc).1.substTy (translateTySubst P θ),
         (translatePats P base nextIdx items bc).2) =
        translatePats P base nextIdx
          (items.map fun p ↦ (p.1, p.2.substTy θ)) (bc.substTy (translateTySubst P θ))
    | _, [], _ => by simp [translatePats]
    | nextIdx, (sv, p) :: rest, bc => by
        simp only [List.map_cons, translatePats]
        have ihRest := translatePats_substTy P θ base nextIdx rest bc
        have h1 := congrArg Prod.fst ihRest
        have h2 := congrArg Prod.snd ihRest
        dsimp only at h1 h2
        have ihPat := translatePat_substTy P θ base p
          (translatePats P base nextIdx rest bc).2 sv
          (translatePats P base nextIdx rest bc).1
        rw [ihPat, h1, h2]
  termination_by _ items _ => itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
end

/-- Syntactic predicate: every head application (`const`, `con`, `classOp`) inside `t` has at
least as many arguments as its declared Go arity (no unsaturated polymorphic heads). Holds for
standard saturated method implementations such as `Semigroup`, `Monoid`, `Eq`, and `Ord`. -/
inductive SaturatedBody (P : ThingolProg) : ThingolTerm → Prop where
  /-- Variables are saturated. -/
  | var (x : String) : SaturatedBody P (.var x)
  /-- Lambda whose body is saturated. -/
  | lam {x τ γ b} : SaturatedBody P b → SaturatedBody P (.lam x τ γ b)
  /-- Case expression whose scrutinee and all branch bodies are saturated. -/
  | case_ {s τ γ brs} :
      SaturatedBody P s →
      (∀ br ∈ brs, SaturatedBody P br.2) →
      SaturatedBody P (.case_ s τ γ brs)
  /-- Saturated or over-saturated top-level function/constant application. -/
  | constApp {t f τs ds args} :
      t.splitApp = (.const f τs ds, args) →
      (∀ fd, P.lookupFun f = some fd → fd.paramTys.length ≤ args.length) →
      (∀ a ∈ args, SaturatedBody P a) →
      SaturatedBody P t
  /-- Saturated constructor application. -/
  | conApp {t c τs args} :
      t.splitApp = (.con c τs, args) →
      (∀ dt cd, P.lookupCtor c = some (dt, cd) → cd.argTys.length ≤ args.length) →
      (∀ a ∈ args, SaturatedBody P a) →
      SaturatedBody P t
  /-- Saturated or over-saturated class method invocation. -/
  | classOpApp {t cls m d args} :
      t.splitApp = (.classOp cls m d, args) →
      (∀ ms, P.lookupMethodSig cls m = some ms → ms.arity ≤ args.length) →
      (∀ a ∈ args, SaturatedBody P a) →
      SaturatedBody P t
  /-- General non-head application (`var`/`lam`/`case_` head). -/
  | genApp {t₁ t₂} :
      (match (ThingolTerm.app t₁ t₂).splitApp.1 with
       | .const _ _ _ | .con _ _ | .classOp _ _ _ => False
       | _ => True) →
      SaturatedBody P t₁ →
      SaturatedBody P t₂ →
      SaturatedBody P (.app t₁ t₂)

mutual
  /-- Type substitution commutes with `translateExpr` on saturated Thingol terms. -/
  theorem translateExpr_substTy_of_saturated (P : ThingolProg) (θ : List (String × ThingolTy)) :
      ∀ (t : ThingolTerm), SaturatedBody P t →
        (translateExpr P t).substTy (translateTySubst P θ) =
          translateExpr P (t.substTy θ)
    | _, .var x => by
        conv_lhs => unfold translateExpr
        conv_rhs => simp only [ThingolTerm.substTy]; unfold translateExpr
        simp [ThingolTerm.splitApp, GoExpr.substTy]
    | _, .lam (x := x) (τ := τ) (γ := γ) (b := b) hb => by
        conv_lhs => unfold translateExpr
        conv_rhs => simp only [ThingolTerm.substTy]; unfold translateExpr
        simp only [ThingolTerm.splitApp, GoExpr.substTy, GoFunHead.substTy, List.map_cons,
          List.map_nil, GoTy.subst.substList, ← translateType_subst,
          translateStmt_substTy_of_saturated P θ b hb]
    | _, .case_ (s := s) (τ := τ) (γ := γ) (brs := brs) hs hbrs => by
        conv_lhs => unfold translateExpr
        conv_rhs => simp only [ThingolTerm.substTy]; unfold translateExpr
        have hstmt := translateStmt_substTy_of_saturated P θ (.case_ s τ γ brs) (.case_ hs hbrs)
        simp only [ThingolTerm.splitApp, GoExpr.substTy, GoFunHead.substTy, List.map_nil,
          GoTy.subst.substList, substTyExprList, ← translateType_subst, hstmt,
          ThingolTerm.substTy]
    | t, .constApp (f := f) (τs := τs) (ds := ds) (args := args) hsplit hge hargs => by
        have hsp := splitApp_substTy θ t
        have hsp1 : (t.substTy θ).splitApp.1 =
            .const f (ThingolTy.subst.substList θ τs) (DictExpr.substTy.substTyList θ ds) := by
          rw [hsp, hsplit]; rfl
        have hsp2 : (t.substTy θ).splitApp.2 = args.map (ThingolTerm.substTy θ) := by
          rw [hsp, hsplit]
        have h1 : t.splitApp.1 = .const f τs ds := by rw [hsplit]
        have h2 : t.splitApp.2 = args := by rw [hsplit]
        conv_lhs => unfold translateExpr
        conv_rhs => unfold translateExpr
        dsimp only
        rw [h1, h2, hsp1, hsp2]
        cases hlk : P.lookupFun f with
        | none => simp [hlk, GoExpr.substTy]
        | some fd =>
            have hnotlt : ¬ args.length < fd.paramTys.length :=
              Nat.not_lt.mpr (hge fd hlk)
            have hnotlt' : ¬ (args.map (ThingolTerm.substTy θ)).length < fd.paramTys.length := by
              simpa using hnotlt
            have hdict_eq :
                (ds.map (translateDictExpr P)).map (GoExpr.substTy (translateTySubst P θ)) =
                (DictExpr.substTy.substTyList θ ds).map (translateDictExpr P) := by
              rw [dictExpr_substTyList_eq_map, List.map_map, List.map_map]
              exact List.map_congr_left fun d _ ↦ translateDictExpr_substTy P θ d
            have hargs_eq :
                (args.map (translateExpr P)).map (GoExpr.substTy (translateTySubst P θ)) =
                (args.map (ThingolTerm.substTy θ)).map (translateExpr P) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left fun a ha ↦
                translateExpr_substTy_of_saturated P θ a (hargs a ha)
            simp only [hlk, hnotlt, hnotlt', ↓reduceIte, mkGoCurriedCalls_substTy,
              GoExpr.substTy, goTy_substList_map_translateType, substTyExprList_eq_map,
              List.map_append, translateExprList_eq_map, List.map_take, List.map_drop]
            rw [hdict_eq, hargs_eq]
    | t, .conApp (c := c) (τs := τs) (args := args) hsplit hge hargs => by
        have hsp := splitApp_substTy θ t
        have hsp1 : (t.substTy θ).splitApp.1 =
            .con c (ThingolTy.subst.substList θ τs) := by rw [hsp, hsplit]; rfl
        have hsp2 : (t.substTy θ).splitApp.2 = args.map (ThingolTerm.substTy θ) := by
          rw [hsp, hsplit]
        have h1 : t.splitApp.1 = .con c τs := by rw [hsplit]
        have h2 : t.splitApp.2 = args := by rw [hsplit]
        conv_lhs => unfold translateExpr
        conv_rhs => unfold translateExpr
        dsimp only
        rw [h1, h2, hsp1, hsp2]
        cases hlk : P.lookupCtor c with
        | none => simp [hlk, GoExpr.substTy]
        | some pair =>
            rcases pair with ⟨dt, cd⟩
            have hnotlt : ¬ args.length < cd.argTys.length :=
              Nat.not_lt.mpr (hge dt cd hlk)
            have hnotlt' : ¬ (args.map (ThingolTerm.substTy θ)).length < cd.argTys.length := by
              simpa using hnotlt
            have hargs_eq :
                (args.map (translateExpr P)).map (GoExpr.substTy (translateTySubst P θ)) =
                (args.map (ThingolTerm.substTy θ)).map (translateExpr P) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left fun a ha ↦
                translateExpr_substTy_of_saturated P θ a (hargs a ha)
            simp only [hlk, hnotlt, hnotlt', ↓reduceIte, translateExprList_eq_map]
            cases dt.isSingleCtor with
            | true =>
                simp [GoExpr.substTy, goTy_substList_map_translateType,
                  substTyExprList_eq_map, hargs_eq]
            | false =>
                simp [GoExpr.substTy, goTy_substList_map_translateType,
                  substTyExprList_eq_map, hargs_eq]
    | t, .classOpApp (cls := cls) (m := m) (d := d) (args := args) hsplit hge hargs => by
        have hsp := splitApp_substTy θ t
        have hsp1 : (t.substTy θ).splitApp.1 = .classOp cls m (d.substTy θ) := by
          rw [hsp, hsplit]; rfl
        have hsp2 : (t.substTy θ).splitApp.2 = args.map (ThingolTerm.substTy θ) := by
          rw [hsp, hsplit]
        have h1 : t.splitApp.1 = .classOp cls m d := by rw [hsplit]
        have h2 : t.splitApp.2 = args := by rw [hsplit]
        conv_lhs => unfold translateExpr
        conv_rhs => unfold translateExpr
        dsimp only
        rw [h1, h2, hsp1, hsp2]
        cases hlk : P.lookupMethodSig cls m with
        | none => simp [hlk, GoExpr.substTy]
        | some ms =>
            have hnotlt : ¬ args.length < ms.arity := Nat.not_lt.mpr (hge ms hlk)
            have hnotlt' : ¬ (args.map (ThingolTerm.substTy θ)).length < ms.arity := by
              simpa using hnotlt
            have hargs_eq :
                (args.map (translateExpr P)).map (GoExpr.substTy (translateTySubst P θ)) =
                (args.map (ThingolTerm.substTy θ)).map (translateExpr P) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left fun a ha ↦
                translateExpr_substTy_of_saturated P θ a (hargs a ha)
            simp only [hlk, hnotlt, hnotlt', ↓reduceIte, mkGoCurriedCalls_substTy,
              GoExpr.substTy, translateDictExpr_substTy, substTyExprList_eq_map,
              translateExprList_eq_map, List.map_take, List.map_drop]
            rw [hargs_eq]
    | _, .genApp (t₁ := t₁) (t₂ := t₂) hnot h1 h2 => by
        conv_lhs => unfold translateExpr
        conv_rhs => simp only [ThingolTerm.substTy]; unfold translateExpr
        dsimp only
        cases hhd : (t₁.app t₂).splitApp.1 with
        | const _ _ _ | con _ _ | classOp _ _ _ => rw [hhd] at hnot; simp at hnot
        | var _ | lam _ _ _ _ | app _ _ | case_ _ _ _ _ =>
            have hsp_app := splitApp_substTy θ (.app t₁ t₂)
            simp only [ThingolTerm.substTy] at hsp_app
            have hhd' : ((t₁.substTy θ).app (t₂.substTy θ)).splitApp.1 =
                (t₁.app t₂).splitApp.1.substTy θ := congrArg Prod.fst hsp_app
            rw [hhd', hhd]
            simp only [ThingolTerm.substTy, GoExpr.substTy, substTyExprList,
              translateExpr_substTy_of_saturated P θ t₁ h1,
              translateExpr_substTy_of_saturated P θ t₂ h2]
  termination_by t _ => (termSize t, 1)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; simp only [termSize]; omega)
      | (exact Prod.Lex.right _ (by simp [stmtRank]))
      | (apply Prod.Lex.left
         have hlt := termListSize_splitApp_lt t
         rw [h2] at hlt
         have hle := termSize_le_termListSize (by assumption)
         omega)

  /-- Type substitution commutes with `translateStmt` on saturated Thingol terms. -/
  theorem translateStmt_substTy_of_saturated (P : ThingolProg) (θ : List (String × ThingolTy)) :
      ∀ (t : ThingolTerm), SaturatedBody P t →
        (translateStmt P t).substTy (translateTySubst P θ) =
          translateStmt P (t.substTy θ)
    | .case_ s τ γ brs, hsat => by
        cases hsat with
        | case_ hs hbrs =>
            have hall : (ThingolTerm.case_ (s.substTy θ) (τ.subst θ) (γ.subst θ)
                (ThingolTerm.substTy.substTyBranches θ brs)).allVars =
                (ThingolTerm.case_ s τ γ brs).allVars :=
              thingolTerm_allVars_substTy θ (.case_ s τ γ brs)
            simp only [ThingolTerm.substTy, translateStmt, GoStmt.substTy, hall,
              translateExpr_substTy_of_saturated P θ s hs]
            rw [translateBranches_substTy_of_saturated P θ
              (maxNameLen (ThingolTerm.case_ s τ γ brs).allVars)
              (freshVar (maxNameLen (ThingolTerm.case_ s τ γ brs).allVars) 0) brs hbrs]
        | constApp hsp _ _ | conApp hsp _ _ | classOpApp hsp _ _ =>
            simp [ThingolTerm.splitApp] at hsp
    | .var x, hsat => by
        simp [ThingolTerm.substTy, translateStmt, GoStmt.substTy, substTyExprList,
          translateExpr_substTy_of_saturated P θ (.var x) hsat]
    | .const f τs ds, hsat => by
        simp [ThingolTerm.substTy, translateStmt, GoStmt.substTy, substTyExprList,
          translateExpr_substTy_of_saturated P θ (.const f τs ds) hsat]
    | .con c τs, hsat => by
        simp [ThingolTerm.substTy, translateStmt, GoStmt.substTy, substTyExprList,
          translateExpr_substTy_of_saturated P θ (.con c τs) hsat]
    | .classOp cls m d, hsat => by
        simp [ThingolTerm.substTy, translateStmt, GoStmt.substTy, substTyExprList,
          translateExpr_substTy_of_saturated P θ (.classOp cls m d) hsat]
    | .lam x τ γ b, hsat => by
        simp [ThingolTerm.substTy, translateStmt, GoStmt.substTy, substTyExprList,
          translateExpr_substTy_of_saturated P θ (.lam x τ γ b) hsat]
    | .app f a, hsat => by
        simp [ThingolTerm.substTy, translateStmt, GoStmt.substTy, substTyExprList,
          translateExpr_substTy_of_saturated P θ (.app f a) hsat]
  termination_by t _ => (termSize t, stmtRank t)
  decreasing_by
    · apply Prod.Lex.left; simp only [termSize]; omega
    · apply Prod.Lex.left; simp only [termSize]; omega
    all_goals
      exact Prod.Lex.right _ (by simp [stmtRank])

  /-- Type substitution commutes with `translateBranches` on saturated branch bodies. -/
  theorem translateBranches_substTy_of_saturated (P : ThingolProg) (θ : List (String × ThingolTy))
      (base : ℕ) (scrutVar : String) :
      ∀ (brs : List (ThingolPat × ThingolTerm)),
        (∀ br ∈ brs, SaturatedBody P br.2) →
        (translateBranches P base scrutVar brs).substTy (translateTySubst P θ) =
          translateBranches P base scrutVar (ThingolTerm.substTy.substTyBranches θ brs)
    | [], _ => by simp [ThingolTerm.substTy.substTyBranches, translateBranches, GoStmt.substTy]
    | (p, b) :: rest, hbrs => by
        simp only [ThingolTerm.substTy.substTyBranches, translateBranches, GoStmt.substTy]
        have hb := translateStmt_substTy_of_saturated P θ b (hbrs (p, b) (List.mem_cons_self ..))
        have hpat :=
          congrArg Prod.fst (translatePat_substTy P θ base p 1 scrutVar (translateStmt P b))
        dsimp only at hpat
        rw [hpat, hb, translateBranches_substTy_of_saturated P θ base scrutVar rest
          (fun br hbr ↦ hbrs br (List.mem_cons_of_mem _ hbr))]
  termination_by brs _ => (termSize.branchListSize brs, 3)
  decreasing_by
    · apply Prod.Lex.left; simp only [termSize.branchListSize]; omega
    · apply Prod.Lex.left; simp only [termSize.branchListSize]
      have hpos := termSize_pos b
      omega
end

/-! ### Section 4.5: Dictionary & Class-Method Projection Soundness (`main.tex:705-748`) -/

/-- Helper: `fieldIndex` finds the exact index `i` of superclass `cd.supers[i]` inside
`translateClassDecl P cd`. -/
theorem fieldIndex_superField {P : ThingolProg} (hwf : WellFormedProg P)
    {cd : ClassDecl} (hcd : cd ∈ P.classes) {i : ℕ} (hi : i < cd.supers.length) :
    let superFields := cd.supers.map fun s ↦
      (superFieldName s cd.name, GoTy.tstruct s [.tvar cd.tyParam])
    let methodFields := cd.methods.map fun m ↦
      let (allArgs, ret) := m.ty.splitArrows
      (m.name, GoTy.tfunc ((allArgs.take m.arity).map (translateType P))
        [translateType P (ThingolTy.mkArrows (allArgs.drop m.arity) ret)])
    fieldIndex (superFields ++ methodFields) (superFieldName cd.supers[i] cd.name) = some i := by
  intro superFields methodFields
  have hmap_fst : (superFields ++ methodFields).map Prod.fst =
      cd.supers.map (fun s ↦ superFieldName s cd.name) ++ cd.methods.map MethodSig.name := by
    simp [superFields, methodFields, List.map_map, Function.comp_def]
  have hnodup' : ((superFields ++ methodFields).map Prod.fst).Nodup := by
    rw [hmap_fst]; exact hwf.classFieldsNodup cd hcd
  have hlen_s : superFields.length = cd.supers.length := by simp [superFields]
  have hi_tot : i < (superFields ++ methodFields).length := by simp [superFields]; omega
  have hi_lhs : (superFields ++ methodFields)[i].1 = superFieldName cd.supers[i] cd.name := by
    rw [List.getElem_append_left (by omega)]
    simp [superFields]
  rw [← hi_lhs]
  exact fieldIndex_of_getElem_nodup hnodup' hi_tot

/-- Helper: `fieldIndex` finds the exact index `cd.supers.length + j` of method `cd.methods[j]`
inside `translateClassDecl P cd`. -/
theorem fieldIndex_methodField {P : ThingolProg} (hwf : WellFormedProg P)
    {cd : ClassDecl} (hcd : cd ∈ P.classes) {j : ℕ} (hj : j < cd.methods.length) :
    let superFields := cd.supers.map fun s ↦
      (superFieldName s cd.name, GoTy.tstruct s [.tvar cd.tyParam])
    let methodFields := cd.methods.map fun m ↦
      let (allArgs, ret) := m.ty.splitArrows
      (m.name, GoTy.tfunc ((allArgs.take m.arity).map (translateType P))
        [translateType P (ThingolTy.mkArrows (allArgs.drop m.arity) ret)])
    fieldIndex (superFields ++ methodFields) cd.methods[j].name = some (cd.supers.length + j) := by
  intro superFields methodFields
  have hmap_fst : (superFields ++ methodFields).map Prod.fst =
      cd.supers.map (fun s ↦ superFieldName s cd.name) ++ cd.methods.map MethodSig.name := by
    simp [superFields, methodFields, List.map_map, Function.comp_def]
  have hnodup' : ((superFields ++ methodFields).map Prod.fst).Nodup := by
    rw [hmap_fst]; exact hwf.classFieldsNodup cd hcd
  have hlen_s : superFields.length = cd.supers.length := by simp [superFields]
  have hj_tot : cd.supers.length + j < (superFields ++ methodFields).length := by
    simp [superFields, methodFields]; omega
  have hj_lhs : (superFields ++ methodFields)[cd.supers.length + j].1 = cd.methods[j].name := by
    rw [List.getElem_append_right (by omega)]
    simp [methodFields, hlen_s]
  rw [← hj_lhs]
  exact fieldIndex_of_getElem_nodup hnodup' hj_tot

/-- Helper: if `l.lookup k = some v`, then `(k, v) ∈ l`. -/
private theorem mem_of_lookup_eq_some {α : Type*} :
    ∀ {l : List (String × α)} {k : String} {v : α}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', v') :: tl, k, v, h => by
      by_cases hk : k = k'
      · subst hk
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self ..
      · have hbe : (k == k') = false := beq_false_of_ne hk
        simp only [List.lookup, hbe] at h
        exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- **Section 4.5 Superclass Dictionary Projection Soundness (`main.tex:734-746`)**:
If `inner` evaluates in Go to a dictionary struct `ValRel`-related to a Thingol dictionary value
of class `cls`, and `supers.lookup superCls = some svT`, then Go's field selection
`(translateDictExpr P inner).<superCls>_<cls>` evaluates to a Go value `svG` with
`ValRel P svT svG`. -/
theorem translateDict_super_sound {P : ThingolProg} (hwf : WellFormedProg P)
    {ρG : GoEnv} {cls superCls : String} {inner : DictExpr}
    {instName : String} {τs : List ThingolTy} {subDicts : List ThingolVal}
    {supers : List (String × ThingolVal)}
    {methods : List (String × List (String × ThingolTy) × ThingolTy × ThingolTerm × ThingolEnv)}
    {svT : ThingolVal} {dG : GoVal}
    (hinner : GoExprEval (translateProg P) ρG (translateDictExpr P inner) dG)
    (hval : ValRel P (.dictVal instName cls τs subDicts supers methods) dG)
    (hsup : supers.lookup superCls = some svT) :
    ∃ svG, ValRel P svT svG ∧
      GoExprEval (translateProg P) ρG
        (translateDictExpr P (.dSuper cls superCls inner)) svG := by
  cases hval with
  | dict hinst hcls _hclsEq hsup_names _hmeth_names hsup_rel _hmeth_rel =>
      rename_i inst cd superGoVals methodGoVals
      have hcls' : P.classes.find? (fun c ↦ c.name == cls) = some cd := hcls
      have hcd_mem : cd ∈ P.classes := List.mem_of_find?_eq_some hcls'
      have hcd_beq := List.find?_some hcls'
      have hcd_name : cd.name = cls := beq_iff_eq.mp hcd_beq
      have hdecl_mem : translateClassDecl P cd ∈ translateProg P :=
        mem_translateProg_of_class hcd_mem
      rw [translateClassDecl_eq_struct, hcd_name] at hdecl_mem
      have hlkStruct := lookupStruct_of_mem hdecl_mem hwf.typeNamesNodup
      have hmem_pair : (superCls, svT) ∈ supers := mem_of_lookup_eq_some hsup
      rcases List.mem_iff_getElem.mp hmem_pair with ⟨i, hi, hget_i⟩
      have hi_cd : i < cd.supers.length := by
        have hlen := congrArg List.length hsup_names
        simp only [List.length_map] at hlen
        omega
      have hcd_i : cd.supers[i] = superCls := by
        have h1 : (supers.map Prod.fst)[i]'(by simp [hi]) = supers[i].1 := List.getElem_map ..
        rw [hget_i] at h1
        have h2 : (supers.map Prod.fst)[i]'(by simp [hi]) = cd.supers[i] := by
          simp [hsup_names]
        exact h2.symm.trans h1
      have hfi := fieldIndex_superField hwf hcd_mem hi_cd
      rw [hcd_i, hcd_name] at hfi
      have hsv_rel := valListRel_getElem hsup_rel (i := i) (by simp [hi])
      have hsv_eq : (supers.map Prod.snd)[i]'(by simp [hi]) = svT := by
        rw [List.getElem_map, hget_i]
      rw [hsv_eq] at hsv_rel
      have hi_sg : i < superGoVals.length := by
        have := valListRel_length hsup_rel
        simp at this
        omega
      refine ⟨superGoVals[i], hsv_rel, ?_⟩
      rw [translateDictExpr_dSuper]
      refine .fieldSel hinner hlkStruct hfi ?_
      rw [List.getElem?_append_left hi_sg, List.getElem?_eq_getElem hi_sg]

/-- Helper: `MethodListRel` preserves list lengths. -/
theorem methodListRel_length {P : ThingolProg} {msT} {msG : List GoVal} :
    MethodListRel P msT msG → msT.length = msG.length
  | .nil => rfl
  | .cons _ h2 => by simp [methodListRel_length h2]

/-- Helper: `MethodListRel` relates entry `j` to its Go closure. -/
theorem methodListRel_getElem {P : ThingolProg} :
    ∀ {msT} {msG : List GoVal} (h : MethodListRel P msT msG) {j : ℕ} (hj : j < msT.length),
      ∃ ρG,
        msG[j]'(by rw [← methodListRel_length h]; exact hj) =
          .vClosure (msT[j].2.1.map fun p ↦ (p.1, translateType P p.2))
            [translateType P msT[j].2.2.1] (translateStmt P msT[j].2.2.2.1) ρG ∧
        ∀ y ∈ msT[j].2.2.2.1.freeVars, y ∉ msT[j].2.1.map Prod.fst →
          EnvRelAt P msT[j].2.2.2.2 ρG y
  | _, _, .nil, _, hj => by simp at hj
  | _, _, .cons hEnv _, 0, _ => ⟨_, rfl, hEnv⟩
  | _, _, .cons _ h2, j + 1, hj => methodListRel_getElem h2 (by simp at hj; omega)

/-- **Section 4.5 Class Method Field Projection Soundness (`main.tex:734-746`)**:
If `d` evaluates in Go to a dictionary struct `ValRel`-related to a Thingol dictionary value of
class `cls`, and `methods.lookup m = some (params, retTy, body, mEnv)`, then Go's field
selection `(translateDictExpr P d).m` evaluates to the exact corresponding Go method closure
with `EnvRelAt`-related captured dictionary environment. -/
theorem translateClassOp_fieldSel_sound {P : ThingolProg} (hwf : WellFormedProg P)
    {ρG : GoEnv} {cls m : String} {d : DictExpr}
    {instName : String} {τs : List ThingolTy} {subDicts : List ThingolVal}
    {supers : List (String × ThingolVal)}
    {methods : List (String × List (String × ThingolTy) × ThingolTy × ThingolTerm × ThingolEnv)}
    {params : List (String × ThingolTy)} {retTy : ThingolTy} {body : ThingolTerm}
    {mEnv : ThingolEnv} {dG : GoVal}
    (hd : GoExprEval (translateProg P) ρG (translateDictExpr P d) dG)
    (hval : ValRel P (.dictVal instName cls τs subDicts supers methods) dG)
    (hmeth : methods.lookup m = some (params, retTy, body, mEnv)) :
    ∃ ρClo,
      (∀ y ∈ body.freeVars, y ∉ params.map Prod.fst → EnvRelAt P mEnv ρClo y) ∧
      GoExprEval (translateProg P) ρG (.fieldSel (translateDictExpr P d) m)
        (.vClosure (params.map fun p ↦ (p.1, translateType P p.2))
          [translateType P retTy] (translateStmt P body) ρClo) := by
  cases hval with
  | dict hinst hcls _hclsEq hsup_names hmeth_names hsup_rel hmeth_rel =>
      rename_i inst cd superGoVals methodGoVals
      have hcls' : P.classes.find? (fun c ↦ c.name == cls) = some cd := hcls
      have hcd_mem : cd ∈ P.classes := List.mem_of_find?_eq_some hcls'
      have hcd_beq := List.find?_some hcls'
      have hcd_name : cd.name = cls := beq_iff_eq.mp hcd_beq
      have hdecl_mem : translateClassDecl P cd ∈ translateProg P :=
        mem_translateProg_of_class hcd_mem
      rw [translateClassDecl_eq_struct, hcd_name] at hdecl_mem
      have hlkStruct := lookupStruct_of_mem hdecl_mem hwf.typeNamesNodup
      have hmem_pair : (m, params, retTy, body, mEnv) ∈ methods :=
        mem_of_lookup_eq_some hmeth
      rcases List.mem_iff_getElem.mp hmem_pair with ⟨j, hj, hget_j⟩
      have hj_cd : j < cd.methods.length := by
        have hlen := congrArg List.length hmeth_names
        simp only [List.length_map] at hlen
        omega
      have hcd_j : cd.methods[j].name = m := by
        have h1 : (methods.map Prod.fst)[j]'(by simp [hj]) = methods[j].1 := List.getElem_map ..
        rw [hget_j] at h1
        have h2 : (methods.map Prod.fst)[j]'(by simp [hj]) = cd.methods[j].name := by
          simp [hmeth_names]
        exact h2.symm.trans h1
      have hfi := fieldIndex_methodField hwf hcd_mem hj_cd
      rw [hcd_j, hcd_name] at hfi
      have hsup_len : superGoVals.length = cd.supers.length := by
        have h1 := valListRel_length hsup_rel
        have h2 := congrArg List.length hsup_names
        simp only [List.length_map] at h1 h2
        omega
      have hj_mg : j < methodGoVals.length := by
        have := methodListRel_length hmeth_rel
        omega
      rcases methodListRel_getElem hmeth_rel hj with ⟨ρClo, hmg_eq, hclo_env⟩
      rw [hget_j] at hmg_eq hclo_env
      refine ⟨ρClo, hclo_env, ?_⟩
      refine .fieldSel hd hlkStruct hfi ?_
      rw [List.getElem?_append_right (by omega), hsup_len,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj_mg, hmg_eq]

/-- Helper: `GoExprListEval` distributes over list append. -/
theorem goExprListEval_append {G : GoProg} {ρ : GoEnv} :
    ∀ {es₁ es₂ : List GoExpr} {vs₁ vs₂ : List GoVal},
      GoExprListEval G ρ es₁ vs₁ →
      GoExprListEval G ρ es₂ vs₂ →
      GoExprListEval G ρ (es₁ ++ es₂) (vs₁ ++ vs₂)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h1 ht, h2 => .cons h1 (goExprListEval_append ht h2)

/-- Helper: `lookup` in `xs.zip vs` when `y ∉ xs` returns `none`. -/
private theorem lookup_zip_of_notMem {α : Type*} :
    ∀ {xs : List String} {vs : List α} {y : String},
      y ∉ xs → (xs.zip vs).lookup y = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, v :: vs, y, hnot => by
      have hyx : y ≠ x := fun h ↦ hnot (by simp [h])
      have hbe : (y == x) = false := beq_false_of_ne hyx
      simp only [List.zip_cons_cons, List.lookup, hbe]
      exact lookup_zip_of_notMem fun h ↦ hnot (List.mem_cons_of_mem _ h)

/-- Helper: `lookup` in `xs.zip vs` at `xs[i]` returns `some vs[i]` when `xs.Nodup`. -/
private theorem lookup_zip_getElem {α : Type*} :
    ∀ {xs : List String} {vs : List α},
      xs.Nodup → (hlen : xs.length = vs.length) →
      ∀ {i : ℕ} (hi : i < xs.length),
        (xs.zip vs).lookup xs[i] = some (vs[i]'(hlen ▸ hi))
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | x :: xs, v :: vs, _, _, 0, _ => by simp
  | x :: xs, v :: vs, hnd, hlen, i + 1, hi => by
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd_tl⟩
      have hi' : i < xs.length := by simp at hi; omega
      have hne : xs[i] ≠ x := fun heq ↦ hxnot (heq ▸ List.getElem_mem hi')
      have hbe : (xs[i] == x) = false := beq_false_of_ne hne
      simp only [List.zip_cons_cons, List.getElem_cons_succ, List.lookup, hbe]
      exact lookup_zip_getElem hnd_tl (by simp at hlen; omega) hi'

/-- Helper: binding `ValListRel`-related values to distinct non-blank names establishes
`EnvRelAt` at every identifier `y : String` unconditionally. -/
private theorem envRelAt_zip_goBindVars {P : ThingolProg} {xs : List String}
    {vsT : List ThingolVal} {vsG : List GoVal}
    (hnd : xs.Nodup) (hnb : ∀ x ∈ xs, x ≠ "_") (hlen : xs.length = vsT.length)
    (hvs : ValListRel P vsT vsG) (y : String) :
    EnvRelAt P (xs.zip vsT) (goBindVars xs vsG []) y := by
  by_cases hmem : y ∈ xs
  · rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    have hlenG : xs.length = vsG.length := hlen.trans (valListRel_length hvs)
    exact .some
      (lookup_zip_getElem hnd hlen hi)
      (lookup_goBindVars_getElem hnd hnb hlenG hi)
      (valListRel_getElem hvs (by omega))
  · exact .none
      (lookup_zip_of_notMem hmem)
      ((lookup_goBindVars_of_notMem (vs := vsG) (ρ := []) hmem).trans rfl)

/-- Helper: evaluates translated instance method closures and relates them via `MethodListRel`. -/
private theorem eval_instance_methods_rel {P : ThingolProg}
    (θ : List (String × ThingolTy)) (mEnv : ThingolEnv) (ρInst : GoEnv)
    (hEnv : ∀ y, EnvRelAt P mEnv ρInst y) :
    ∀ (ms : List MethodImpl),
      (∀ mi ∈ ms,
        (translateStmt P mi.body).substTy (translateTySubst P θ) =
          translateStmt P (mi.body.substTy θ)) →
      ∃ methodGoVals,
        GoExprListEval (translateProg P) ρInst
          ((ms.map fun mi ↦
            GoExpr.funcLit
              { params := mi.params.map (fun p ↦ (p.1, translateType P p.2))
                retTys := [translateType P mi.retTy] }
              (translateStmt P mi.body)).map
            (GoExpr.substTy (translateTySubst P θ)))
          methodGoVals ∧
        MethodListRel P
          (ms.map fun mi ↦
            (mi.name,
             mi.params.map (fun p ↦ (p.1, p.2.subst θ)),
             mi.retTy.subst θ,
             mi.body.substTy θ,
             mEnv))
          methodGoVals
  | [], _ => ⟨[], .nil, .nil⟩
  | mi :: rest, hcompat => by
      rcases eval_instance_methods_rel θ mEnv ρInst hEnv rest
          (fun m hm ↦ hcompat m (List.mem_cons_of_mem _ hm)) with
        ⟨restVals, hEvalRest, hRelRest⟩
      have hbody := hcompat mi (List.mem_cons_self ..)
      have hparams :
          (mi.params.map fun p ↦ (p.1, translateType P p.2)).map
            (fun p ↦ (p.1, p.2.subst (translateTySubst P θ))) =
          (mi.params.map fun p ↦ (p.1, p.2.subst θ)).map
            (fun p ↦ (p.1, translateType P p.2)) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p _ ↦ by
          simp only [Function.comp_def, Prod.mk.injEq, true_and]
          exact (translateType_subst P θ p.2).symm
      have hret :
          GoTy.subst.substList (translateTySubst P θ) [translateType P mi.retTy] =
            [translateType P (mi.retTy.subst θ)] := by
        simp [GoTy.subst.substList, ← translateType_subst]
      refine ⟨_ :: restVals, .cons .funcLit hEvalRest, ?_⟩
      simp only [List.map_cons, GoFunHead.substTy_mk, hparams, hret, hbody]
      exact .cons (fun y _ _ ↦ hEnv y) hRelRest

/-- Helper: `DictListEval` preserves list length. -/
private theorem dictListEval_length {P : ThingolProg} {ρT : ThingolEnv}
    {ds : List DictExpr} {vsT : List ThingolVal} :
    DictListEval P ρT ds vsT → ds.length = vsT.length
  | .nil => rfl
  | .cons _ htl => by simp [dictListEval_length htl]

mutual
  /-- **Section 4.5 Full Dictionary Expression Soundness (`main.tex:705-748`)**:
  Under `WellFormedProg P` (where every polymorphic instance has saturated method bodies), any
  terminating Thingol `DictEval P ρT d vT` in an `EnvRelAt`-related environment translates to a
  terminating Go evaluation of `translateDictExpr P d` yielding a `ValRel`-related Go dictionary
  struct `vG`. Covers dictionary variables (`dVar`), superclass projections (`dSuper`), and both
  ground and constrained/polymorphic instance constructors (`dInst`). -/
  theorem translateDict_sound {P : ThingolProg} (hwf : WellFormedProg P)
      (hinstSat : ∀ inst ∈ P.instances,
        inst.tyParams = [] ∨ ∀ mi ∈ inst.methods, SaturatedBody P mi.body)
      {ρT : ThingolEnv} {d : DictExpr} {vT : ThingolVal}
      (h : DictEval P ρT d vT) :
      ∀ {ρG : GoEnv}, (∀ y, EnvRelAt P ρT ρG y) →
        ∃ vG, ValRel P vT vG ∧ GoExprEval (translateProg P) ρG (translateDictExpr P d) vG := by
    intro ρG hEnv
    match h with
    | .dVar (x := x) hlk =>
        cases hEnv x with
        | none hT _ => rw [hlk] at hT; cases hT
        | some hT hG hV =>
            rw [hlk] at hT; cases hT
            exact ⟨_, hV, .var hG⟩
    | .dSuper hinner hsup =>
        rcases translateDict_sound hwf hinstSat hinner hEnv with ⟨dG, hrel, hdEval⟩
        exact translateDict_super_sound hwf hdEval hrel hsup
    | .dInst (instName := instName) (τs := τs) (subDicts := subDicts)
        (inst := inst) (subVals := subVals) (superVals := superVals)
        hlkInst hsubEval hsubLen hsupEval =>
        rcases translateDictList_sound hwf hinstSat hsubEval hEnv with
          ⟨subGoVals, hsubRel, hsubGoEval⟩
        have hlkInst' : P.instances.find? (fun i ↦ i.instName == instName) = some inst := hlkInst
        have hinst_mem : inst ∈ P.instances := List.mem_of_find?_eq_some hlkInst'
        have hinst_beq := List.find?_some hlkInst'
        have hinst_name : inst.instName = instName := beq_iff_eq.mp hinst_beq
        rcases hwf.instancesValid inst hinst_mem with
          ⟨cd, hlkCls, hsup_names, hmeth_names, hdp_nd, hdp_nb, _⟩
        let ρInst : GoEnv := goBindVars (inst.dictParams.map Prod.fst) subGoVals []
        have hInstEnv : ∀ y, EnvRelAt P ((inst.dictParams.map Prod.fst).zip subVals) ρInst y :=
          envRelAt_zip_goBindVars hdp_nd hdp_nb (by simp [hsubLen]) hsubRel
        rcases translateDictList_sound hwf hinstSat hsupEval hInstEnv with
          ⟨superGoVals, hsupRel, hsupGoEval⟩
        let θ := inst.tyParams.zip τs
        have hcompat : ∀ mi ∈ inst.methods,
            (translateStmt P mi.body).substTy (translateTySubst P θ) =
              translateStmt P (mi.body.substTy θ) := by
          intro mi hmi
          rcases hinstSat inst hinst_mem with hground | hsat
          · simp [θ, translateTySubst, hground, goStmt_substTy_nil, thingolTerm_substTy_nil]
          · exact translateStmt_substTy_of_saturated P θ mi.body (hsat mi hmi)
        rcases eval_instance_methods_rel θ ((inst.dictParams.map Prod.fst).zip subVals) ρInst
            hInstEnv inst.methods hcompat with
          ⟨methodGoVals, hmethGoEval, hmethRel⟩
        have hdecl_mem : translateInstanceDecl P inst ∈ translateProg P := by
          unfold translateProg
          apply List.mem_append_left; apply List.mem_append_right
          exact List.mem_map.mpr ⟨inst, hinst_mem, rfl⟩
        unfold translateInstanceDecl at hdecl_mem
        rw [hinst_name] at hdecl_mem
        have hlkFunc := lookupFunc_of_mem hdecl_mem hwf.funcNamesNodup
        have hzip_eq : (inst.tyParams.map (·, GoConstraint.any)).map Prod.fst = inst.tyParams := by
          simp [List.map_map, Function.comp_def]
        rw [hzip_eq] at hlkFunc
        have hsubGoLen : subGoVals.length =
            (inst.dictParams.map fun (dName, cls, tv) ↦
              (dName, GoTy.tstruct cls [.tvar tv])).length := by
          simp [← valListRel_length hsubRel, hsubLen]
        have hsup_exprs_eq :
            ((inst.superDicts.map fun p ↦ translateDictExpr P p.2).map
              (GoExpr.substTy (translateTySubst P θ))) =
            (inst.superDicts.map fun p ↦ p.2.substTy θ).map (translateDictExpr P) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun p _ ↦ translateDictExpr_substTy P θ p.2
        have hbodyEval :
            GoStmtEval (translateProg P) ρInst
              ((GoStmt.ret [GoExpr.structLit inst.clsName [translateType P inst.targetTy]
                (inst.superDicts.map (fun p ↦ translateDictExpr P p.2) ++
                 inst.methods.map fun mi ↦
                   GoExpr.funcLit
                     { params := mi.params.map (fun p ↦ (p.1, translateType P p.2))
                       retTys := [translateType P mi.retTy] }
                     (translateStmt P mi.body))]).substTy
                (inst.tyParams.zip (τs.map (translateType P))))
              (.ret [.vStruct inst.clsName [translateType P (inst.targetTy.subst θ)]
                (superGoVals ++ methodGoVals)]) := by
          rw [zip_map_translateType]
          simp only [GoStmt.substTy, substTyExprList, GoExpr.substTy, GoTy.subst.substList,
            ← translateType_subst, substTyExprList_eq_map, List.map_append]
          refine .ret (.cons (.structLit (goExprListEval_append ?_ hmethGoEval)) .nil)
          rw [hsup_exprs_eq]
          exact hsupGoEval
        have hsup_len_eq : inst.superDicts.length = superVals.length := by
          have := dictListEval_length hsupEval
          simpa using this
        refine ⟨.vStruct inst.clsName [translateType P (inst.targetTy.subst θ)]
          (superGoVals ++ methodGoVals), ?_, ?_⟩
        · refine .dict hlkInst hlkCls rfl ?_ ?_ ?_ hmethRel
          · rw [List.map_fst_zip (by simp [hsup_len_eq])]; exact hsup_names
          · simp [List.map_map, Function.comp_def, hmeth_names]
          · rw [List.map_snd_zip (by simp [hsup_len_eq])]; exact hsupRel
        · simp only [translateDictExpr, translateDictExprList_eq_map]
          refine .funcCall hlkFunc hsubGoEval hsubGoLen ?_
          simpa [ρInst, List.map_map, Function.comp_def] using hbodyEval
  termination_by structural h

  /-- List-level companion to `translateDict_sound`. -/
  theorem translateDictList_sound {P : ThingolProg} (hwf : WellFormedProg P)
      (hinstSat : ∀ inst ∈ P.instances,
        inst.tyParams = [] ∨ ∀ mi ∈ inst.methods, SaturatedBody P mi.body)
      {ρT : ThingolEnv} {ds : List DictExpr} {vsT : List ThingolVal}
      (h : DictListEval P ρT ds vsT) :
      ∀ {ρG : GoEnv}, (∀ y, EnvRelAt P ρT ρG y) →
        ∃ vsG, ValListRel P vsT vsG ∧
          GoExprListEval (translateProg P) ρG (ds.map (translateDictExpr P)) vsG := by
    intro ρG hEnv
    match h with
    | .nil => exact ⟨[], .nil, .nil⟩
    | .cons hd htl =>
        rcases translateDict_sound hwf hinstSat hd hEnv with ⟨vG, hvRel, hvEval⟩
        rcases translateDictList_sound hwf hinstSat htl hEnv with ⟨vsG, hvsRel, hvsEval⟩
        exact ⟨vG :: vsG, .cons hvRel hvsRel, .cons hvEval hvsEval⟩
  termination_by structural h
end

/-! ### Section 2: Partial-Only Correctness Witness (`main.tex:167-170`) -/

/-- Concrete Thingol program demonstrating why Isabelle's Code Generator targeting Go achieves
only **partial** (and not total) correctness with respect to Thingol's Higher-Order Rewrite
System (`§2, main.tex:167-170`):
- `datatype Nat = Zero | Suc Nat`
- `fun const0 :: Nat ⇒ Nat where const0 x = Zero`
- `fun loop :: Nat ⇒ Nat where loop x = loop x`
In the HRS, `const0 (loop Zero)` reduces in 1 outermost step to `Zero`, whereas Go's strict
call-by-value evaluation of `const0(loop(Nat(Zero{})))` diverges. -/
@[expose]
def cbnWitnessProg : ThingolProg :=
  { datatypes :=
      [{ name := "Nat"
         tyParams := []
         ctors := [{ name := "Zero", argTys := [] },
                   { name := "Suc", argTys := [.tcon "Nat" []] }] }]
    classes := []
    instances := []
    funs :=
      [{ name := "const0"
         tyParams := []
         dictParams := []
         paramTys := [.tcon "Nat" []]
         retTy := .tcon "Nat" []
         clauses := [{ pats := [.pvar "x"], rhs := .con "Zero" [] }] },
       { name := "loop"
         tyParams := []
         dictParams := []
         paramTys := [.tcon "Nat" []]
         retTy := .tcon "Nat" []
         clauses :=
           [{ pats := [.pvar "x"]
              rhs := .app (.const "loop" [] []) (.var "x") }] }] }

/-- The non-totality witness term `const0 (loop Zero)`. -/
@[expose]
def cbnWitnessTerm : ThingolTerm :=
  .app (.const "const0" [] []) (.app (.const "loop" [] []) (.con "Zero" []))

/-- `cbnWitnessProg` satisfies `WellFormedProg` unconditionally. -/
theorem cbnWitnessProg_wellFormed : WellFormedProg cbnWitnessProg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro cd hcd; simp [cbnWitnessProg] at hcd
  · intro inst hinst; simp [cbnWitnessProg] at hinst
  · intro fd hfd
    simp only [cbnWitnessProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl <;> simp
  -- (uses ThingolPat.vars_pvar & ThingolPat.varsList_cons)

/-- In Thingol's non-deterministic HRS, `const0 (loop Zero)` reduces in 1 call-by-name step to
`Zero` (`main.tex:167-170`). -/
theorem cbnWitnessTerm_hrs_reduces_zero :
    HrsMulti cbnWitnessProg cbnWitnessTerm (.con "Zero" []) := by
  apply hrsMulti_single
  have h := HrsStep.funRule (P := cbnWitnessProg) (f := "const0") (τs := []) (ds := [])
    (args := [.app (.const "loop" [] []) (.con "Zero" [])])
    (fd := { name := "const0", tyParams := [], dictParams := [],
             paramTys := [.tcon "Nat" []], retTy := .tcon "Nat" [],
             clauses := [{ pats := [.pvar "x"], rhs := .con "Zero" [] }] })
    (σ := [("x", .app (.const "loop" [] []) (.con "Zero" []))])
    (rhs := .con "Zero" [])
    rfl rfl rfl rfl
  simpa [cbnWitnessTerm] using h

/-- Helper: calling `loop` on any Go value in `translateProg cbnWitnessProg` diverges. -/
private theorem loop_diverges_aux :
    ∀ {ρ : GoEnv} {e : GoExpr} {v : GoVal},
      GoExprEval (translateProg cbnWitnessProg) ρ e v →
      (∀ arg, e ≠ .funcCall "loop" [] [arg]) := by
  intro ρ e v h
  exact GoExprEval.rec
    (motive_1 := fun _ e _ _ ↦ ∀ arg, e ≠ .funcCall "loop" [] [arg])
    (motive_2 := fun _ es _ _ ↦ ∀ e ∈ es, ∀ arg, e ≠ .funcCall "loop" [] [arg])
    (motive_3 := fun _ s out _ ↦
      s = .ret [.funcCall "loop" [] [.var "x"]] → ∀ v, out ≠ .ret [v])
    (fun _ _ h ↦ by cases h)
    (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h)
    (fun _ _ _ h ↦ by cases h)
    (fun _ h ↦ by cases h)
    (fun _ _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ h ↦ by cases h)
    (fun _ _ _ h ↦ by cases h)
    (fun _ _ _ h ↦ by cases h)
    (fun {ρ f τs args tps head body vs v} hlk hargs hlen hbody _ ihbody arg heq ↦ by
      cases heq
      have hlk_loop : (translateProg cbnWitnessProg).lookupFunc "loop" =
          some ([], { params := [("x", .tiface "Nat" [])], retTys := [.tiface "Nat" []] },
                .ret [.funcCall "loop" [] [.var "x"]]) := by
        have hlk_lp_fn : cbnWitnessProg.lookupFun "loop" =
            some { name := "loop", tyParams := [], dictParams := [],
                   paramTys := [.tcon "Nat" []], retTy := .tcon "Nat" [],
                   clauses := [{ pats := [.pvar "x"],
                                 rhs := .app (.const "loop" [] []) (.var "x") }] } := rfl
        have hstmt_lp : translateStmt cbnWitnessProg (.app (.const "loop" [] []) (.var "x")) =
            .ret [.funcCall "loop" [] [.var "x"]] := by
          conv_lhs => unfold translateStmt; unfold translateExpr
          simp only [ThingolTerm.splitApp_app, ThingolTerm.splitApp_const, List.nil_append,
            hlk_lp_fn, List.map_nil, List.length_cons, List.length_nil, Nat.lt_irrefl, ↓reduceIte,
            translateExprList, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, mkGoCurriedCalls_nil]
          conv_lhs => unfold translateExpr
          simp [ThingolTerm.splitApp_var]
        have hty_nat : translateType cbnWitnessProg (.tcon "Nat" []) = .tiface "Nat" [] := rfl
        have hdecl_lp : translateFunDecl cbnWitnessProg
            { name := "loop", tyParams := [], dictParams := [],
              paramTys := [.tcon "Nat" []], retTy := .tcon "Nat" [],
              clauses := [{ pats := [.pvar "x"],
                            rhs := .app (.const "loop" [] []) (.var "x") }] } =
            .funcDecl "loop" []
              { params := [("x", .tiface "Nat" [])], retTys := [.tiface "Nat" []] }
              (.ret [.funcCall "loop" [] [.var "x"]]) := by
          rw [translateFunDecl_singleton_pvar, hty_nat, hstmt_lp]
          rfl
        have hmem_lp : GoDecl.funcDecl "loop" []
              { params := [("x", .tiface "Nat" [])], retTys := [.tiface "Nat" []] }
              (.ret [.funcCall "loop" [] [.var "x"]]) ∈ translateProg cbnWitnessProg := by
          rw [← hdecl_lp]
          exact mem_translateProg_of_fun (by simp [cbnWitnessProg])
        exact lookupFunc_of_mem hmem_lp cbnWitnessProg_wellFormed.funcNamesNodup
      rw [hlk_loop] at hlk
      cases hlk
      exact ihbody rfl v rfl)
    (fun _ _ _ _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ h ↦ by cases h)
    (fun _ _ _ _ _ h ↦ by cases h)
    (fun _ he ↦ nomatch he)
    (fun _ _ ih1 ih2 e he ↦ by
      rcases List.mem_cons.mp he with rfl | htl
      · exact ih1
      · exact ih2 e htl)
    (fun _ ihList hs _ _ ↦ by
      cases hs
      exact ihList _ (List.mem_cons_self ..) _ rfl)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ _ _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ _ hs ↦ by cases hs)
    (fun _ _ hs ↦ by cases hs)
    (fun _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun hs ↦ by cases hs)
    (fun hs ↦ by cases hs)
    h

/-- **Section 2 Partial-Only Correctness Theorem (`main.tex:167-170`)**:
There exists a well-formed Thingol program (`cbnWitnessProg`) and closed term (`cbnWitnessTerm`)
that reduces to `Zero` in Thingol's Higher-Order Rewrite System (`cbnWitnessTerm_hrs_reduces_zero`),
yet whose translated Go expression diverges (admits no terminating Go evaluation). -/
theorem hrs_not_total_under_go :
    WellFormedProg cbnWitnessProg ∧
    HrsMulti cbnWitnessProg cbnWitnessTerm (.con "Zero" []) ∧
    ∀ vG, ¬ GoExprEval (translateProg cbnWitnessProg) []
      (translateExpr cbnWitnessProg cbnWitnessTerm) vG := by
  refine ⟨cbnWitnessProg_wellFormed, cbnWitnessTerm_hrs_reduces_zero, fun vG heval ↦ ?_⟩
  have htr : translateExpr cbnWitnessProg cbnWitnessTerm =
      .funcCall "const0" []
        [.funcCall "loop" [] [.typeConv "Nat" [] (.structLit "Zero" [] [])]] := by
    have hlk_z : cbnWitnessProg.lookupCtor "Zero" =
        some ({ name := "Nat", tyParams := [],
                ctors := [{ name := "Zero", argTys := [] },
                          { name := "Suc", argTys := [.tcon "Nat" []] }] },
              { name := "Zero", argTys := [] }) := rfl
    have hlk_lp : cbnWitnessProg.lookupFun "loop" =
        some { name := "loop", tyParams := [], dictParams := [],
               paramTys := [.tcon "Nat" []], retTy := .tcon "Nat" [],
               clauses := [{ pats := [.pvar "x"],
                             rhs := .app (.const "loop" [] []) (.var "x") }] } := rfl
    have hlk_c0 : cbnWitnessProg.lookupFun "const0" =
        some { name := "const0", tyParams := [], dictParams := [],
               paramTys := [.tcon "Nat" []], retTy := .tcon "Nat" [],
               clauses := [{ pats := [.pvar "x"], rhs := .con "Zero" [] }] } := rfl
    have hzero : translateExpr cbnWitnessProg (.con "Zero" []) =
        .typeConv "Nat" [] (.structLit "Zero" [] []) := by
      conv_lhs => unfold translateExpr
      simp [hlk_z, translateExprList]
    have hloop : translateExpr cbnWitnessProg (.app (.const "loop" [] []) (.con "Zero" [])) =
        .funcCall "loop" [] [.typeConv "Nat" [] (.structLit "Zero" [] [])] := by
      conv_lhs => unfold translateExpr
      simp [hlk_lp, translateExprList, hzero]
    conv_lhs => unfold translateExpr
    simp [cbnWitnessTerm, hlk_c0, translateExprList, hloop]
  rw [htr] at heval
  cases heval with
  | funcCall _ hargs _ _ =>
      cases hargs with
      | cons hloop _ =>
          exact loop_diverges_aux hloop _ rfl

end

end Papers.arxiv_2310_02704
