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

public import Papers.arxiv_2310_02704.Thingol
public import Papers.arxiv_2310_02704.GoSyntax

/-!
# Thingol-to-Go Translation Scheme

Formalizes the complete translation from Thingol programs to Functional Go from Section 4 of
Terru Stübinger and Lars Hupel, *Extending Isabelle/HOL's Code
Generator with support for the Go programming language* (`arXiv:2310.02704`).

## Main definitions

- `translateType`: type translation `type(τ)` (§4.1), mapping multi-constructor datatypes to Go
  empty interfaces and single-constructor datatypes directly to Go structs (§4.2).
- `destName`, `translateDatatype`: datatype translation generating an empty interface (iff ≥ 2
  constructors), per-constructor `struct` types with pairwise distinct field names, and synthetic
  destructor functions `f_dest` (omitted when 0 fields) (§4.2).
- `superFieldName`, `translateClassDecl`, `translateDictExpr`, `translateInstanceDecl`: Haskell98
  type-class dictionary construction with superclass embedding and ground/constrained instances
  (§4.5).
- `translatePat`, `translatePats`, `translateCase`: nested pattern-match and case-expression
  translation using interface type assertions, `f_dest(q)`, scoped blocks, and trailing
  `panic("Match failed")` (§4.3).
- `translatePatOpt`, `translatePatsOpt`, `translateCaseOpt`: nullary-constructor equality (`==`)
  and conjunction (`&&`) nesting-depth optimization (§4.3, `main.tex:584-589`).
- `translateExpr`, `translateStmt`: mutual expression (`expr(t)`) and statement (`stmt(t)`)
  translations handling lambdas, saturated/unsaturated (η-expanded)/over-saturated top-level and
  class-method applications, constructor upcasts, and `func() τ { stmt(t) }()` embeddings (§4.1).
- `translateFunDecl`, `translateProg`: multi-clause top-level function merging, nullary constant
  functions, and whole-program translation (§4.4–4.5).
- `GoInterfaceMethodCompatible`, `GoInterfaceClassCompatible`: formal Go receiver-method
  constraint used to prove the Section 4.5 interface expressibility obstruction.

## Main results

- `translateDatatype_single_no_iface`, `translateDatatype_multi_has_iface`,
  `translateCtor_nullary_no_dest`, `translateCtor_nonnullary_has_dest`: structural invariants of
  §4.2 datatype translation.
- `ifDepth_translatePat_eq`: unoptimized pattern translation has exact `if`-nesting depth equal
  to the number of multi-constructor nodes in the pattern (`main.tex:571`).
- `ifDepth_translatePatsOpt_le`: the nullary-constructor `==` / `&&` optimization never increases
  `if`-nesting depth (`main.tex:584-589`).
- `goInterface_rejects_foo`, `goInterface_rejects_bar`: formal Section 4.5 obstruction proofs
  showing `class foo` and `class bar` (`main.tex:689-702`) cannot be encoded as Go interfaces.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Naming Conventions and Section 4.1 Type Translation -/

/-- Synthetic destructor function name `f_dest` for constructor `f` (`main.tex:18, 474`). -/
@[expose]
def destName (ctor : String) : String :=
  ctor ++ "_dest"

/-- Synthetic superclass dictionary field name `S_C` inside class `C`'s dictionary struct
(`main.tex:735`). -/
@[expose]
def superFieldName (superCls cls : String) : String :=
  superCls ++ "_" ++ cls

/-- Type translation `type(τ)` from Thingol types to Functional Go types (`§4.1, §4.2`).
Single-constructor datatypes map directly to their constructor `struct` type (`main.tex:440-441`);
multi-constructor datatypes map to their empty `interface{}` type. -/
@[expose]
def translateType (P : ThingolProg) : ThingolTy → GoTy
  | .tvar α => .tvar α
  | .tcon κ τs =>
      let goArgs := translateTypeList P τs
      match P.lookupDatatype κ with
      | some dt =>
          match dt.ctors with
          | [cd] => .tstruct cd.name goArgs
          | _ => .tiface dt.name goArgs
      | none => .tiface κ goArgs
  | .arrow dom cod => .tfunc [translateType P dom] [translateType P cod]
where
  /-- Pointwise type translation on lists of Thingol types. -/
  translateTypeList (P : ThingolProg) : List ThingolTy → List GoTy
    | [] => []
    | τ :: τs => translateType P τ :: translateTypeList P τs

/-- `translateTypeList` agrees with `List.map (translateType P)`. -/
theorem translateTypeList_eq_map (P : ThingolProg) (τs : List ThingolTy) :
    translateType.translateTypeList P τs = τs.map (translateType P) := by
  induction τs with
  | nil => rfl
  | cons τ τs ih => simp [translateType.translateTypeList, ih]

/-- Translates a type-variable substitution from Thingol to Go. -/
@[expose]
def translateTySubst (P : ThingolProg) (θ : List (String × ThingolTy)) :
    List (String × GoTy) :=
  θ.map fun p ↦ (p.1, translateType P p.2)

mutual
  /-- `translateType` commutes with type-variable substitution. -/
  theorem translateType_subst (P : ThingolProg) (θ : List (String × ThingolTy)) :
      ∀ τ : ThingolTy,
        translateType P (τ.subst θ) = (translateType P τ).subst (translateTySubst P θ)
    | .tvar α => by
        simp only [ThingolTy.subst, translateType, GoTy.subst, translateTySubst]
        induction θ with
        | nil => rfl
        | cons hd tl ih =>
            rcases hd with ⟨k, v⟩
            by_cases h : α = k
            · subst h; simp [List.lookup]
            · have hbe : (α == k) = false := beq_false_of_ne h
              simp [List.lookup, hbe, ih]
    | .tcon κ args => by
        have hlist := translateTypeList_subst P θ args
        simp only [ThingolTy.subst, translateType]
        cases hdt : P.lookupDatatype κ with
        | none => simp [hlist]
        | some dt =>
            cases hct : dt.ctors with
            | nil => simp [hct, hlist]
            | cons cd rest =>
                cases rest with
                | nil => simp [hct, hlist]
                | cons _ _ => simp [hct, hlist]
    | .arrow dom cod => by
        simp only [ThingolTy.subst, translateType, GoTy.subst, GoTy.subst.substList]
        rw [translateType_subst P θ dom, translateType_subst P θ cod]

  /-- `translateTypeList` commutes with type-variable substitution. -/
  theorem translateTypeList_subst (P : ThingolProg) (θ : List (String × ThingolTy)) :
      ∀ args : List ThingolTy,
        translateType.translateTypeList P (ThingolTy.subst.substList θ args) =
        GoTy.subst.substList (translateTySubst P θ) (translateType.translateTypeList P args)
    | [] => rfl
    | a :: as => by
        simp only [ThingolTy.subst.substList, translateType.translateTypeList,
          GoTy.subst.substList]
        rw [translateType_subst P θ a, translateTypeList_subst P θ as]
end

/-! ### Section 4.2: Data Type Translation -/

/-- Translates a single constructor `cd` of datatype `dt` into its Go `struct` declaration and
(when `cd.argTys` is non-empty) its synthetic destructor function `f_dest` (`main.tex:445-489`). -/
@[expose]
def translateCtor (P : ThingolProg) (dt : DatatypeDecl) (cd : CtorDecl) : List GoDecl :=
  let tps := dt.tyParams.map (·, GoConstraint.any)
  let tvars := dt.tyParams.map GoTy.tvar
  let fieldNames := genFieldNames cd.argTys.length
  let fieldTys := cd.argTys.map (translateType P)
  let structDecl := GoDecl.typeDecl cd.name tps (.structLit (fieldNames.zip fieldTys))
  if cd.argTys.isEmpty then
    [structDecl]
  else
    let destHead : GoFunHead :=
      { params := [("p", .tstruct cd.name tvars)]
        retTys := fieldTys }
    let destBody := GoStmt.ret (fieldNames.map (GoExpr.fieldSel (.var "p")))
    [structDecl, GoDecl.funcDecl (destName cd.name) tps destHead destBody]

/-- Translates a Thingol datatype declaration `dt` into Functional Go declarations (`§4.2`):
an empty `interface{}` declaration iff `dt` does not have exactly one constructor
(`main.tex:436-441`), followed by each constructor's `struct` and optional `f_dest` function. -/
@[expose]
def translateDatatype (P : ThingolProg) (dt : DatatypeDecl) : List GoDecl :=
  let tps := dt.tyParams.map (·, GoConstraint.any)
  let ifaceDecls := if dt.isSingleCtor then [] else [GoDecl.typeDecl dt.name tps .ifaceLit]
  ifaceDecls ++ dt.ctors.flatMap (translateCtor P dt)

/-- Single-constructor datatypes generate no interface type declaration (`main.tex:440-441`). -/
theorem translateDatatype_single_no_iface (P : ThingolProg) (dt : DatatypeDecl)
    (h : dt.isSingleCtor = true) :
    ∀ name tps, GoDecl.typeDecl name tps .ifaceLit ∉ translateDatatype P dt := by
  intro name tps hmem
  simp only [translateDatatype, h, ↓reduceIte, List.nil_append, List.mem_flatMap] at hmem
  rcases hmem with ⟨cd, _, hcd⟩
  unfold translateCtor at hcd
  split at hcd <;> simp at hcd

/-- Multi-constructor datatypes (`dt.ctors.length ≠ 1`) generate an empty `interface{}` type
declaration (`main.tex:436-439`). -/
theorem translateDatatype_multi_has_iface (P : ThingolProg) (dt : DatatypeDecl)
    (h : dt.isSingleCtor = false) :
    GoDecl.typeDecl dt.name (dt.tyParams.map (·, GoConstraint.any)) .ifaceLit ∈
      translateDatatype P dt := by
  simp [translateDatatype, h]

/-- Nullary constructors (`argTys = []`) generate no destructor function (`main.tex:484`). -/
theorem translateCtor_nullary_no_dest (P : ThingolProg) (dt : DatatypeDecl) (cd : CtorDecl)
    (h : cd.argTys = []) :
    ∀ name tps head body, GoDecl.funcDecl name tps head body ∉ translateCtor P dt cd := by
  intro name tps head body hmem
  simp [translateCtor, h] at hmem

/-- Non-nullary constructors (`argTys ≠ []`) generate their synthetic `f_dest` function
(`main.tex:473-483`). -/
theorem translateCtor_nonnullary_has_dest (P : ThingolProg) (dt : DatatypeDecl) (cd : CtorDecl)
    (h : cd.argTys ≠ []) :
    ∃ tps head body, GoDecl.funcDecl (destName cd.name) tps head body ∈ translateCtor P dt cd := by
  have hne : cd.argTys.isEmpty = false := by
    cases harg : cd.argTys with
    | nil => exact absurd harg h
    | cons _ _ => rfl
  let tps := dt.tyParams.map (·, GoConstraint.any)
  let tvars := dt.tyParams.map GoTy.tvar
  let fieldNames := genFieldNames cd.argTys.length
  let fieldTys := cd.argTys.map (translateType P)
  let destHead : GoFunHead := { params := [("p", .tstruct cd.name tvars)], retTys := fieldTys }
  let destBody := GoStmt.ret (fieldNames.map (GoExpr.fieldSel (.var "p")))
  refine ⟨tps, destHead, destBody, ?_⟩
  simp [translateCtor, hne, tps, destHead, destBody, tvars, fieldNames, fieldTys]

/-! ### Section 4.5: Dictionary Construction & Go Interface Expressibility Obstruction -/

/-- Translates a Thingol `DictExpr` into a Functional Go expression (`§4.5, main.tex:715-746`). -/
@[expose]
def translateDictExpr (P : ThingolProg) : DictExpr → GoExpr
  | .dVar x => .var x
  | .dSuper cls superCls inner =>
      .fieldSel (translateDictExpr P inner) (superFieldName superCls cls)
  | .dInst instName τs subDicts =>
      .funcCall instName (τs.map (translateType P)) (translateDictExprList P subDicts)
where
  /-- Pointwise dictionary-expression translation on lists of Thingol dictionaries. -/
  translateDictExprList (P : ThingolProg) : List DictExpr → List GoExpr
    | [] => []
    | d :: ds => translateDictExpr P d :: translateDictExprList P ds

/-- `translateDictExprList` agrees with `List.map (translateDictExpr P)`. -/
theorem translateDictExprList_eq_map (P : ThingolProg) (ds : List DictExpr) :
    translateDictExpr.translateDictExprList P ds = ds.map (translateDictExpr P) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [translateDictExpr.translateDictExprList, ih]

/-- Translates a Haskell98 type class declaration into a Go dictionary `struct` type containing
embedded superclass dictionaries followed by method function fields (`§4.5`,
`main.tex:716, 730-737`). -/
@[expose]
def translateClassDecl (P : ThingolProg) (cd : ClassDecl) : GoDecl :=
  let superFields := cd.supers.map fun s ↦
    (superFieldName s cd.name, GoTy.tstruct s [.tvar cd.tyParam])
  let methodFields := cd.methods.map fun m ↦
    let (allArgs, ret) := m.ty.splitArrows
    let paramTys := (allArgs.take m.arity).map (translateType P)
    let retTy := translateType P (ThingolTy.mkArrows (allArgs.drop m.arity) ret)
    (m.name, GoTy.tfunc paramTys [retTy])
  .typeDecl cd.name [(cd.tyParam, .any)] (.structLit (superFields ++ methodFields))

/-- Formalization of Go's interface method signature constraint (`§4.5, main.tex:684-702`):
a Go interface method for type parameter `α` must take the receiver `α` directly as its zeroth
(implicit) parameter. -/
def GoInterfaceMethodCompatible (α : String) (τ : ThingolTy) : Prop :=
  match τ with
  | .arrow (.tvar β) _ => β = α
  | _ => False

/-- Even under arbitrary parameter reordering, a Go interface method must take bare `α` as at
least one of its curried argument types (cannot omit `α` from all parameters, and cannot only
mention `α` inside a compound parameter type such as `α ⇒ α`). -/
def GoInterfaceAnyParamCompatible (α : String) (τ : ThingolTy) : Prop :=
  ThingolTy.tvar α ∈ τ.splitArrows.1

/-- A Haskell98 type class is directly representable as a Go interface iff every declared method
satisfies Go's receiver-method signature rule (`main.tex:684`). -/
def GoInterfaceClassCompatible (cd : ClassDecl) : Prop :=
  ∀ m ∈ cd.methods, GoInterfaceMethodCompatible cd.tyParam m.ty

/-- The paper's counterexample class `foo` (`main.tex:690-691`): `foo :: unit ⇒ α`. -/
@[expose]
def classFooExample : ClassDecl :=
  { name := "foo"
    tyParam := "a"
    supers := []
    methods := [{ name := "foo", ty := .arrow (.tcon "unit" []) (.tvar "a"), arity := 1 }] }

/-- The paper's counterexample class `bar` (`main.tex:696-697`):
`class bar where bar :: (α ⇒ α) ⇒ unit`. -/
@[expose]
def classBarExample : ClassDecl :=
  { name := "bar"
    tyParam := "a"
    supers := []
    methods :=
      [{ name := "bar"
         ty := .arrow (.arrow (.tvar "a") (.tvar "a")) (.tcon "unit" [])
         arity := 1 }] }

/-- **Section 4.5 Obstruction (`main.tex:689-702`)**: `class foo` (`foo :: unit ⇒ α`) is NOT
representable as a Go interface (nor even with arbitrary parameter reordering), because its
parameter type does not mention `α` at all. -/
theorem goInterface_rejects_foo :
    ¬ GoInterfaceClassCompatible classFooExample ∧
    ¬ ∀ m ∈ classFooExample.methods,
        GoInterfaceAnyParamCompatible classFooExample.tyParam m.ty := by
  refine ⟨?_, ?_⟩
  · intro h
    have hm := h _ (List.mem_cons_self ..)
    exact hm
  · intro h
    have hm := h _ (List.mem_cons_self ..)
    simp [classFooExample, GoInterfaceAnyParamCompatible] at hm

/-- **Section 4.5 Obstruction (`main.tex:696-702`)**: `class bar` (`bar :: (α ⇒ α) ⇒ unit`) is
NOT representable as a Go interface (nor even with arbitrary parameter reordering), because its
sole parameter has compound type `α ⇒ α` rather than bare `α`. -/
theorem goInterface_rejects_bar :
    ¬ GoInterfaceClassCompatible classBarExample ∧
    ¬ ∀ m ∈ classBarExample.methods,
        GoInterfaceAnyParamCompatible classBarExample.tyParam m.ty := by
  refine ⟨?_, ?_⟩
  · intro h
    have hm := h _ (List.mem_cons_self ..)
    exact hm
  · intro h
    have hm := h _ (List.mem_cons_self ..)
    simp [classBarExample, GoInterfaceAnyParamCompatible] at hm

/-! ### Section 4.3: Pattern-Match Translation, Nesting Depth & Nullary Optimization -/

/-- Structural size of a pattern (strictly positive), used for well-founded recursion on
scrutinee-pattern lists independent of fresh variable name lengths. -/
@[expose]
def patSize : ThingolPat → ℕ
  | .pvar _ => 1
  | .pcon _ _ ps => 1 + patListSize ps
where
  /-- Structural size sum over a list of Thingol patterns. -/
  patListSize : List ThingolPat → ℕ
    | [] => 0
    | p :: ps => patSize p + patListSize ps + 1

/-- Sum of `patSize` across a `(scrutVar, pat)` pair list. -/
@[expose]
def itemListSize (items : List (String × ThingolPat)) : ℕ :=
  patSize.patListSize (items.map Prod.snd)

/-- Every pattern has strictly positive `patSize`. -/
theorem patSize_pos (p : ThingolPat) : 0 < patSize p := by
  cases p with
  | pvar _ => simp [patSize]
  | pcon _ _ _ => simp only [patSize]; omega

/-- Zipping `freshVars` with `ps` preserves `patListSize`. -/
theorem itemListSize_zip_freshVars (base start : ℕ) (ps : List ThingolPat) :
    itemListSize ((freshVars base start ps.length).zip ps) = patSize.patListSize ps := by
  unfold itemListSize
  rw [List.map_snd_zip (by simp)]

/-! Unoptimized single-pattern and multi-pattern translation (`§4.3, main.tex:540-575`). -/

mutual
  /-- Translates a single pattern `pat` against `scrutVar` into a fallthrough Go statement. -/
  @[expose]
  def translatePat (P : ThingolProg) (base : ℕ) (nextIdx : ℕ) (scrutVar : String)
      (pat : ThingolPat) (bodyCont : GoStmt) : GoStmt × ℕ :=
    match pat with
    | .pvar x => (.varDecl x (.var scrutVar) bodyCont, nextIdx)
    | .pcon c τs subpats =>
        let goTys := τs.map (translateType P)
        if P.isSingleCtor c then
          if subpats.isEmpty then
            (bodyCont, nextIdx)
          else
            let fieldVars := freshVars base nextIdx subpats.length
            let (inner, nextIdx') :=
              translatePats P base (nextIdx + subpats.length) (fieldVars.zip subpats) bodyCont
            (.multiCallDecl fieldVars (destName c) goTys [.var scrutVar] inner, nextIdx')
        else
          let q := freshVar base nextIdx
          let m := freshVar base (nextIdx + 1)
          if subpats.isEmpty then
            (.typeAssert q m (.var scrutVar) c goTys (.ifSeq (.var m) bodyCont .skip), nextIdx + 2)
          else
            let fieldVars := freshVars base (nextIdx + 2) subpats.length
            let (inner, nextIdx') :=
              translatePats P base (nextIdx + 2 + subpats.length) (fieldVars.zip subpats) bodyCont
            (.typeAssert q m (.var scrutVar) c goTys
              (.ifSeq (.var m)
                (.multiCallDecl fieldVars (destName c) goTys [.var q] inner)
                .skip),
             nextIdx')
  termination_by patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- Translates a sequence of `(scrutVar, pattern)` checks left-to-right into nested fallthrough
  Go statements. -/
  @[expose]
  def translatePats (P : ThingolProg) (base : ℕ) (nextIdx : ℕ)
      (items : List (String × ThingolPat)) (bodyCont : GoStmt) : GoStmt × ℕ :=
    match items with
    | [] => (bodyCont, nextIdx)
    | (sv, p) :: rest =>
        let (restStmt, nextIdx1) := translatePats P base nextIdx rest bodyCont
        translatePat P base nextIdx1 sv p restStmt
  termination_by itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
end

/-! Section 4.3 nesting-depth theorem (`main.tex:571`): unoptimized `translatePat` adds
`if`-nesting depth equal to `pat.numMultiCtors P.isSingleCtor`. -/

mutual
  /-- Exact `if`-nesting depth of `translatePat` (`§4.3, main.tex:571`). -/
  theorem ifDepth_translatePat_eq (P : ThingolProg) (base : ℕ) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String) (bodyCont : GoStmt),
        (translatePat P base nextIdx scrutVar pat bodyCont).1.ifDepth =
          pat.numMultiCtors P.isSingleCtor + bodyCont.ifDepth
    | .pvar x, nextIdx, scrutVar, bodyCont => by
        simp [translatePat, GoStmt.ifDepth, ThingolPat.numMultiCtors]
    | .pcon c τs subpats, nextIdx, scrutVar, bodyCont => by
        unfold translatePat
        by_cases hs : P.isSingleCtor c = true
        · simp only [hs, ↓reduceIte]
          cases subpats with
          | nil =>
              simp [ThingolPat.numMultiCtors, ThingolPat.numMultiCtors.numMultiCtorsList, hs]
          | cons p ps =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, GoStmt.ifDepth]
              have ih := ifDepth_translatePats_eq P base (nextIdx + (p :: ps).length)
                ((freshVars base nextIdx (p :: ps).length).zip (p :: ps)) bodyCont
              have hmap : ((freshVars base nextIdx (p :: ps).length).zip (p :: ps)).map Prod.snd =
                  p :: ps := List.map_snd_zip (by simp)
              rw [ih, hmap]
              simp [ThingolPat.numMultiCtors, hs]
        · have hsf : P.isSingleCtor c = false := Bool.eq_false_iff.mpr hs
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          cases subpats with
          | nil =>
              simp [GoStmt.ifDepth, ThingolPat.numMultiCtors,
                ThingolPat.numMultiCtors.numMultiCtorsList, hsf]
          | cons p ps =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, GoStmt.ifDepth]
              have ih := ifDepth_translatePats_eq P base (nextIdx + 2 + (p :: ps).length)
                ((freshVars base (nextIdx + 2) (p :: ps).length).zip (p :: ps)) bodyCont
              have hmap :
                  ((freshVars base (nextIdx + 2) (p :: ps).length).zip (p :: ps)).map Prod.snd =
                    p :: ps := List.map_snd_zip (by simp)
              rw [ih, hmap]
              simp only [ThingolPat.numMultiCtors, hsf, Bool.false_eq_true, ↓reduceIte]
              omega
  termination_by pat => patSize pat
  decreasing_by
    all_goals
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- Exact `if`-nesting depth of `translatePats` (`§4.3, main.tex:571`). -/
  theorem ifDepth_translatePats_eq (P : ThingolProg) (base : ℕ) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat)) (bodyCont : GoStmt),
        (translatePats P base nextIdx items bodyCont).1.ifDepth =
          ThingolPat.numMultiCtors.numMultiCtorsList P.isSingleCtor (items.map Prod.snd) +
            bodyCont.ifDepth
    | nextIdx, [], bodyCont => by
        simp [translatePats, ThingolPat.numMultiCtors.numMultiCtorsList]
    | nextIdx, (sv, p) :: rest, bodyCont => by
        simp only [translatePats, List.map_cons, ThingolPat.numMultiCtors.numMultiCtorsList]
        have h1 := ifDepth_translatePat_eq P base p
          (translatePats P base nextIdx rest bodyCont).2 sv
          (translatePats P base nextIdx rest bodyCont).1
        have h2 := ifDepth_translatePats_eq P base nextIdx rest bodyCont
        rw [h1, h2]
        omega
  termination_by _ items _ => itemListSize items
  decreasing_by
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
    · simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
end

/-- Checks whether a pattern is a nullary multi-constructor pattern `c[τ̄]` eligible for the
Section 4.3 equality optimization (`main.tex:584-589`), returning its Go equality expression
`scrutVar == κ[τ̄](c[τ̄]{})`. -/
@[expose]
def nullaryEqGuard (P : ThingolProg) (scrutVar : String) (pat : ThingolPat) : Option GoExpr :=
  match pat with
  | .pcon c τs [] =>
      match P.lookupCtor c with
      | some (dt, _) =>
          if dt.isSingleCtor then none
          else
            let goTys := τs.map (translateType P)
            some (.eq (.var scrutVar) (.typeConv dt.name goTys (.structLit c goTys [])))
      | none => none
  | _ => none

/-- Conjoins a non-empty list of Go boolean expressions using `&&` (`main.tex:588`). -/
@[expose]
def conjoinGoExprs : List GoExpr → Option GoExpr
  | [] => none
  | [e] => some e
  | e :: es => (conjoinGoExprs es).map (GoExpr.and e)

/-- Splits `(scrutVar, pat)` items into nullary equality guards and remaining patterns. -/
@[expose]
def partitionNullaryPats (P : ThingolProg) :
    List (String × ThingolPat) → List GoExpr × List (String × ThingolPat)
  | [] => ([], [])
  | (sv, p) :: rest =>
      let (guards, rem) := partitionNullaryPats P rest
      match nullaryEqGuard P sv p with
      | some g => (g :: guards, rem)
      | none => (guards, (sv, p) :: rem)

/-- Helper: partitioning preserves or reduces `itemListSize`. -/
private theorem itemListSize_partition_le (P : ThingolProg) (items : List (String × ThingolPat)) :
    itemListSize (partitionNullaryPats P items).2 ≤ itemListSize items := by
  induction items with
  | nil => simp [partitionNullaryPats, itemListSize]
  | cons hd tl ih =>
      rcases hd with ⟨sv, p⟩
      simp only [partitionNullaryPats]
      cases nullaryEqGuard P sv p with
      | none =>
          simp only [itemListSize, List.map_cons, patSize.patListSize] at ih ⊢
          omega
      | some _ =>
          simp only [itemListSize, List.map_cons, patSize.patListSize] at ih ⊢
          omega

/-! Optimized pattern translation (`§4.3, main.tex:584-589`): replaces nullary multi-constructor
type assertions with `x == κ[τ̄](c[τ̄]{})` and merges sibling nullary checks via `&&`. -/

mutual
  /-- Optimized single-pattern translation (`§4.3, main.tex:584-589`). -/
  @[expose]
  def translatePatOpt (P : ThingolProg) (base : ℕ) (nextIdx : ℕ) (scrutVar : String)
      (pat : ThingolPat) (bodyCont : GoStmt) : GoStmt × ℕ :=
    match nullaryEqGuard P scrutVar pat with
    | some guard => (.ifSeq guard bodyCont .skip, nextIdx)
    | none =>
        match pat with
        | .pvar x => (.varDecl x (.var scrutVar) bodyCont, nextIdx)
        | .pcon c τs subpats =>
            let goTys := τs.map (translateType P)
            if P.isSingleCtor c then
              if subpats.isEmpty then
                (bodyCont, nextIdx)
              else
                let fieldVars := freshVars base nextIdx subpats.length
                let (inner, nextIdx') :=
                  translatePatsOpt P base (nextIdx + subpats.length)
                    (fieldVars.zip subpats) bodyCont
                (.multiCallDecl fieldVars (destName c) goTys [.var scrutVar] inner, nextIdx')
            else
              let q := freshVar base nextIdx
              let m := freshVar base (nextIdx + 1)
              if subpats.isEmpty then
                (.typeAssert q m (.var scrutVar) c goTys (.ifSeq (.var m) bodyCont .skip),
                  nextIdx + 2)
              else
                let fieldVars := freshVars base (nextIdx + 2) subpats.length
                let (inner, nextIdx') :=
                  translatePatsOpt P base (nextIdx + 2 + subpats.length)
                    (fieldVars.zip subpats) bodyCont
                (.typeAssert q m (.var scrutVar) c goTys
                  (.ifSeq (.var m)
                    (.multiCallDecl fieldVars (destName c) goTys [.var q] inner)
                    .skip),
                 nextIdx')
  termination_by (patSize pat, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- Optimized translation of sibling sub-patterns: merges all nullary sibling equality checks
  into one `if (g₁ && ... && gᵣ)` statement before matching non-nullary sub-patterns. -/
  @[expose]
  def translatePatsOpt (P : ThingolProg) (base : ℕ) (nextIdx : ℕ)
      (items : List (String × ThingolPat)) (bodyCont : GoStmt) : GoStmt × ℕ :=
    let (remStmt, nextIdx') :=
      translatePatsOptRem P base nextIdx (partitionNullaryPats P items).2 bodyCont
    match conjoinGoExprs (partitionNullaryPats P items).1 with
    | some conj => (.ifSeq conj remStmt .skip, nextIdx')
    | none => (remStmt, nextIdx')
  termination_by (itemListSize items, 2)
  decreasing_by
    have hle := itemListSize_partition_le P items
    by_cases hlt : itemListSize (partitionNullaryPats P items).2 < itemListSize items
    · exact Prod.Lex.left _ _ hlt
    · have heq : itemListSize (partitionNullaryPats P items).2 = itemListSize items := by omega
      rw [heq]
      exact Prod.Lex.right _ (by omega)

  /-- Translates the non-nullary residual sibling patterns sequentially. -/
  @[expose]
  def translatePatsOptRem (P : ThingolProg) (base : ℕ) (nextIdx : ℕ)
      (items : List (String × ThingolPat)) (bodyCont : GoStmt) : GoStmt × ℕ :=
    match items with
    | [] => (bodyCont, nextIdx)
    | (sv, p) :: rest =>
        let (restStmt, nextIdx1) := translatePatsOptRem P base nextIdx rest bodyCont
        translatePatOpt P base nextIdx1 sv p restStmt
  termination_by (itemListSize items, 1)
  decreasing_by
    · apply Prod.Lex.left
      simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
    · apply Prod.Lex.left
      simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
end

/-- Partitioning separates nullary multi-constructor patterns (each contributing `1` to
`numMultiCtors`) from the remaining patterns. -/
private theorem numMultiCtors_partition (P : ThingolProg) (items : List (String × ThingolPat)) :
    (partitionNullaryPats P items).1.length +
      ThingolPat.numMultiCtors.numMultiCtorsList P.isSingleCtor
        ((partitionNullaryPats P items).2.map Prod.snd) =
    ThingolPat.numMultiCtors.numMultiCtorsList P.isSingleCtor (items.map Prod.snd) := by
  induction items with
  | nil => simp [partitionNullaryPats, ThingolPat.numMultiCtors.numMultiCtorsList]
  | cons hd tl ih =>
      rcases hd with ⟨sv, p⟩
      simp only [partitionNullaryPats]
      cases hg : nullaryEqGuard P sv p with
      | none =>
          simp only [List.map_cons, ThingolPat.numMultiCtors.numMultiCtorsList] at ih ⊢
          omega
      | some g =>
          cases p with
          | pvar _ => simp [nullaryEqGuard] at hg
          | pcon c τs subpats =>
              cases subpats with
              | cons _ _ => simp [nullaryEqGuard] at hg
              | nil =>
                  simp only [nullaryEqGuard] at hg
                  cases hct : P.lookupCtor c with
                  | none => simp [hct] at hg
                  | some pair =>
                      rcases pair with ⟨dt, cd⟩
                      simp only [hct] at hg
                      by_cases hs : dt.isSingleCtor = true
                      · simp [hs] at hg
                      · have hsf : dt.isSingleCtor = false := Bool.eq_false_iff.mpr hs
                        have hps : P.isSingleCtor c = false := by
                          rw [ThingolProg.isSingleCtor_of_lookupCtor hct, hsf]
                        simp only [List.length_cons, List.map_cons,
                          ThingolPat.numMultiCtors.numMultiCtorsList,
                          ThingolPat.numMultiCtors_pcon, hps, Bool.false_eq_true, ↓reduceIte]
                        omega

/-! Section 4.3 nesting-depth optimization bound (`main.tex:584-589`). -/

mutual
  /-- Depth bound for `translatePatOpt` (`§4.3, main.tex:584-589`). -/
  theorem ifDepth_translatePatOpt_le (P : ThingolProg) (base : ℕ) :
      ∀ (pat : ThingolPat) (nextIdx : ℕ) (scrutVar : String) (bodyCont : GoStmt),
        (translatePatOpt P base nextIdx scrutVar pat bodyCont).1.ifDepth ≤
          pat.numMultiCtors P.isSingleCtor + bodyCont.ifDepth
    | .pvar x, nextIdx, scrutVar, bodyCont => by
        simp [translatePatOpt, nullaryEqGuard, GoStmt.ifDepth, ThingolPat.numMultiCtors]
    | .pcon c τs subpats, nextIdx, scrutVar, bodyCont => by
        unfold translatePatOpt
        cases hg : nullaryEqGuard P scrutVar (.pcon c τs subpats) with
        | some guard =>
            cases subpats with
            | cons _ _ => simp [nullaryEqGuard] at hg
            | nil =>
                simp only [nullaryEqGuard] at hg
                cases hct : P.lookupCtor c with
                | none => simp [hct] at hg
                | some pair =>
                    rcases pair with ⟨dt, cd⟩
                    simp only [hct] at hg
                    by_cases hs : dt.isSingleCtor = true
                    · simp [hs] at hg
                    · have hsf : dt.isSingleCtor = false := Bool.eq_false_iff.mpr hs
                      have hps : P.isSingleCtor c = false := by
                        simp [ThingolProg.isSingleCtor, hct, hsf]
                      simp [GoStmt.ifDepth, ThingolPat.numMultiCtors,
                        ThingolPat.numMultiCtors.numMultiCtorsList, hps]
        | none =>
            by_cases hs : P.isSingleCtor c = true
            · simp only [hs, ↓reduceIte]
              cases subpats with
              | nil =>
                  simp [ThingolPat.numMultiCtors, ThingolPat.numMultiCtors.numMultiCtorsList, hs]
              | cons p ps =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, GoStmt.ifDepth]
                  have ih := ifDepth_translatePatsOpt_le P base (nextIdx + (p :: ps).length)
                    ((freshVars base nextIdx (p :: ps).length).zip (p :: ps)) bodyCont
                  have hmap :
                      ((freshVars base nextIdx (p :: ps).length).zip (p :: ps)).map Prod.snd =
                        p :: ps := List.map_snd_zip (by simp)
                  rw [hmap] at ih
                  simpa [ThingolPat.numMultiCtors, hs] using ih
            · have hsf : P.isSingleCtor c = false := Bool.eq_false_iff.mpr hs
              simp only [hsf, Bool.false_eq_true, ↓reduceIte]
              cases subpats with
              | nil =>
                  simp [GoStmt.ifDepth, ThingolPat.numMultiCtors,
                    ThingolPat.numMultiCtors.numMultiCtorsList, hsf]
              | cons p ps =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, GoStmt.ifDepth]
                  have ih := ifDepth_translatePatsOpt_le P base (nextIdx + 2 + (p :: ps).length)
                    ((freshVars base (nextIdx + 2) (p :: ps).length).zip (p :: ps)) bodyCont
                  have hmap :
                      ((freshVars base (nextIdx + 2) (p :: ps).length).zip (p :: ps)).map Prod.snd =
                        p :: ps := List.map_snd_zip (by simp)
                  rw [hmap] at ih
                  simp only [ThingolPat.numMultiCtors, hsf, Bool.false_eq_true, ↓reduceIte]
                  omega
  termination_by pat => (patSize pat, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left
      rw [itemListSize_zip_freshVars]
      simp only [patSize]
      omega

  /-- Depth bound for `translatePatsOpt` (`§4.3, main.tex:584-589`). -/
  theorem ifDepth_translatePatsOpt_le (P : ThingolProg) (base : ℕ) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat)) (bodyCont : GoStmt),
        (translatePatsOpt P base nextIdx items bodyCont).1.ifDepth ≤
          ThingolPat.numMultiCtors.numMultiCtorsList P.isSingleCtor (items.map Prod.snd) +
            bodyCont.ifDepth
    | nextIdx, items, bodyCont => by
        unfold translatePatsOpt
        have hpart := numMultiCtors_partition P items
        have hrem := ifDepth_translatePatsOptRem_le P base nextIdx
          (partitionNullaryPats P items).2 bodyCont
        cases hgs : (partitionNullaryPats P items).1 with
        | nil =>
            simp only [conjoinGoExprs]
            rw [hgs] at hpart
            simp only [List.length_nil, Nat.zero_add] at hpart
            omega
        | cons g gs =>
            have hconj : ∃ e, conjoinGoExprs (g :: gs) = some e := by
              clear hrem hpart hgs
              induction gs generalizing g with
              | nil => exact ⟨g, rfl⟩
              | cons g' gs' ih =>
                  rcases ih g' with ⟨e', he'⟩
                  exact ⟨.and g e', by simp [conjoinGoExprs, he']⟩
            rcases hconj with ⟨e, he⟩
            simp only [he, GoStmt.ifDepth]
            rw [hgs] at hpart
            simp only [List.length_cons] at hpart
            omega
  termination_by _ items _ => (itemListSize items, 2)
  decreasing_by
    have hle := itemListSize_partition_le P items
    by_cases hlt : itemListSize (partitionNullaryPats P items).2 < itemListSize items
    · exact Prod.Lex.left _ _ hlt
    · have heq : itemListSize (partitionNullaryPats P items).2 = itemListSize items := by omega
      rw [heq]
      exact Prod.Lex.right _ (by omega)

  /-- Depth bound for `translatePatsOptRem` (`§4.3, main.tex:584-589`). -/
  theorem ifDepth_translatePatsOptRem_le (P : ThingolProg) (base : ℕ) :
      ∀ (nextIdx : ℕ) (items : List (String × ThingolPat)) (bodyCont : GoStmt),
        (translatePatsOptRem P base nextIdx items bodyCont).1.ifDepth ≤
          ThingolPat.numMultiCtors.numMultiCtorsList P.isSingleCtor (items.map Prod.snd) +
            bodyCont.ifDepth
    | nextIdx, [], bodyCont => by
        simp [translatePatsOptRem, ThingolPat.numMultiCtors.numMultiCtorsList]
    | nextIdx, (sv, p) :: rest, bodyCont => by
        simp only [translatePatsOptRem, List.map_cons, ThingolPat.numMultiCtors.numMultiCtorsList]
        have h1 := ifDepth_translatePatOpt_le P base p
          (translatePatsOptRem P base nextIdx rest bodyCont).2 sv
          (translatePatsOptRem P base nextIdx rest bodyCont).1
        have h2 := ifDepth_translatePatsOptRem_le P base nextIdx rest bodyCont
        omega
  termination_by _ items _ => (itemListSize items, 1)
  decreasing_by
    · apply Prod.Lex.left
      simp only [itemListSize, List.map_cons, patSize.patListSize]
      omega
    · apply Prod.Lex.left
      simp only [itemListSize, List.map_cons, patSize.patListSize]
      have hpos := patSize_pos p
      omega
end

/-! ### Section 4.1 & 4.3: Mutual `translateExpr` (`expr`) and `translateStmt` (`stmt`) -/

/-- Wraps a Go expression in nested curried single-argument `func (y τ) ... { return ...; }`
abstractions for η-expansion of unsaturated calls (`main.tex:398, 741-743`). -/
@[expose]
def mkGoEtaWrap (retTy : GoTy) (inner : GoExpr) : List (String × GoTy) → GoExpr
  | [] => inner
  | (y, ty) :: rest =>
      let resTy := rest.foldr (fun p acc ↦ GoTy.tfunc [p.2] [acc]) retTy
      GoExpr.funcLit { params := [(y, ty)], retTys := [resTy] }
        (.ret [mkGoEtaWrap retTy inner rest])

/-- Applies a Go expression to residual curried arguments `e(a₁)(a₂)...(aₖ)` (`main.tex:413`). -/
@[expose]
def mkGoCurriedCalls (fn : GoExpr) (args : List GoExpr) : GoExpr :=
  args.foldl (fun acc a ↦ GoExpr.callExpr acc [a]) fn

/-- Structural size of a Thingol term (counting `app` with weight `+ 2` so `splitApp` arguments
satisfy `termListSize args < termSize t` strictly). -/
@[expose]
def termSize : ThingolTerm → ℕ
  | .var _ => 1
  | .const _ _ _ => 1
  | .con _ _ => 1
  | .classOp _ _ _ => 1
  | .lam _ _ _ b => 1 + termSize b
  | .app f a => 2 + termSize f + termSize a
  | .case_ s _ _ brs => 1 + termSize s + branchListSize brs
where
  /-- Structural size sum over a list of case-expression branches. -/
  branchListSize : List (ThingolPat × ThingolTerm) → ℕ
    | [] => 0
    | (_, b) :: rest => termSize b + branchListSize rest + 1

/-- Sum of `termSize` across a list of Thingol terms (with `+ 1` per cons). -/
@[expose]
def termListSize : List ThingolTerm → ℕ
  | [] => 0
  | t :: ts => termSize t + termListSize ts + 1

/-- Every term has strictly positive `termSize`. -/
theorem termSize_pos (t : ThingolTerm) : 0 < termSize t := by
  cases t <;> simp only [termSize] <;> omega

/-- `termListSize` on `xs ++ [y]` equals `termListSize xs + termSize y + 1`. -/
theorem termListSize_append_singleton (xs : List ThingolTerm) (y : ThingolTerm) :
    termListSize (xs ++ [y]) = termListSize xs + termSize y + 1 := by
  induction xs with
  | nil => simp [termListSize]
  | cons z zs ih => simp only [List.cons_append, termListSize, ih]; omega

/-- For any Thingol term `t`, `termListSize t.splitApp.2 < termSize t`. -/
theorem termListSize_splitApp_lt : ∀ t : ThingolTerm, termListSize t.splitApp.2 < termSize t
  | .app fn arg => by
      have ih := termListSize_splitApp_lt fn
      simp only [ThingolTerm.splitApp_app, termListSize_append_singleton, termSize]
      omega
  | .var _ | .const _ _ _ | .con _ _ | .classOp _ _ _ => by
      simp [termListSize, termSize]
  | .lam _ _ _ _ | .case_ _ _ _ _ => by
      simp only [ThingolTerm.splitApp_lam, ThingolTerm.splitApp_case_, termListSize, termSize]
      omega

/-- Returns `0` for `case_` terms and `2` for all other terms, ordering `translateExpr` (`1`)
strictly between them for well-founded mutual recursion. -/
@[expose]
def stmtRank : ThingolTerm → ℕ
  | .case_ _ _ _ _ => 0
  | _ => 2

mutual
  /-- Expression translation `expr(t)` from Thingol terms to Functional Go expressions
  (`§4.1, main.tex:358-428`). -/
  @[expose]
  def translateExpr (P : ThingolProg) (t : ThingolTerm) : GoExpr :=
    let args := t.splitApp.2
    match t.splitApp.1 with
    | .const f τs ds =>
        match P.lookupFun f with
        | some fd =>
            let goTys := τs.map (translateType P)
            let goDicts := ds.map (translateDictExpr P)
            let goArgs := translateExprList P args
            let m := fd.paramTys.length
            if args.length < m then
              let θ := fd.tyParams.zip τs
              let remTys :=
                ((ThingolTy.subst.substList θ fd.paramTys).drop args.length).map (translateType P)
              let retTy := translateType P (fd.retTy.subst θ)
              let base := maxNameLen t.allVars
              let ys := freshVars base 0 remTys.length
              let inner := GoExpr.funcCall f goTys (goDicts ++ goArgs ++ ys.map GoExpr.var)
              mkGoEtaWrap retTy inner (ys.zip remTys)
            else
              let baseCall := GoExpr.funcCall f goTys (goDicts ++ goArgs.take m)
              mkGoCurriedCalls baseCall (goArgs.drop m)
        | none => .nilVal
    | .con c τs =>
        match P.lookupCtor c with
        | some (dt, cd) =>
            let goTys := τs.map (translateType P)
            let goArgs := translateExprList P args
            let m := cd.argTys.length
            if args.length < m then
              let θ := dt.tyParams.zip τs
              let remTys :=
                ((ThingolTy.subst.substList θ cd.argTys).drop args.length).map (translateType P)
              let retTy := translateType P (.tcon dt.name τs)
              let base := maxNameLen t.allVars
              let ys := freshVars base 0 remTys.length
              let sLit := GoExpr.structLit c goTys (goArgs ++ ys.map GoExpr.var)
              let inner := if dt.isSingleCtor then sLit else .typeConv dt.name goTys sLit
              mkGoEtaWrap retTy inner (ys.zip remTys)
            else
              let sLit := GoExpr.structLit c goTys goArgs
              if dt.isSingleCtor then sLit else .typeConv dt.name goTys sLit
        | none => .nilVal
    | .classOp cls m d =>
        match P.lookupMethodSig cls m with
        | some ms =>
            let goArgs := translateExprList P args
            let recv := GoExpr.fieldSel (translateDictExpr P d) m
            if args.length < ms.arity then
              let (allArgs, ret) := ms.ty.splitArrows
              let remTys := ((allArgs.take ms.arity).drop args.length).map (translateType P)
              let retTy :=
                translateType P (ThingolTy.mkArrows (allArgs.drop ms.arity) ret)
              let base := maxNameLen t.allVars
              let ys := freshVars base 0 remTys.length
              let inner := GoExpr.callExpr recv (goArgs ++ ys.map GoExpr.var)
              mkGoEtaWrap retTy inner (ys.zip remTys)
            else
              let baseCall := GoExpr.callExpr recv (goArgs.take ms.arity)
              mkGoCurriedCalls baseCall (goArgs.drop ms.arity)
        | none => .nilVal
    | _ =>
        match t with
        | .var x => .var x
        | .lam x τ γ body =>
            .funcLit { params := [(x, translateType P τ)], retTys := [translateType P γ] }
              (translateStmt P body)
        | .app t₁ t₂ => .callExpr (translateExpr P t₁) [translateExpr P t₂]
        | .case_ scrut scrutTy retTy branches =>
            .callExpr
              (.funcLit { params := [], retTys := [translateType P retTy] }
                (translateStmt P (.case_ scrut scrutTy retTy branches)))
              []
        | _ => .nilVal
  termination_by (termSize t, 1)
  decreasing_by
    · exact Prod.Lex.left _ _ (termListSize_splitApp_lt t)
    · exact Prod.Lex.left _ _ (termListSize_splitApp_lt t)
    · exact Prod.Lex.left _ _ (termListSize_splitApp_lt t)
    · apply Prod.Lex.left
      simp only [termSize]; omega
    · apply Prod.Lex.left
      simp only [termSize]; omega
    · apply Prod.Lex.left
      simp only [termSize]; omega
    · exact Prod.Lex.right _ (by simp [stmtRank])

  /-- Translates a list of Thingol argument terms into Go expressions. -/
  @[expose]
  def translateExprList (P : ThingolProg) : List ThingolTerm → List GoExpr
    | [] => []
    | a :: as => translateExpr P a :: translateExprList P as
  termination_by ts => (termListSize ts, 0)
  decreasing_by
    · apply Prod.Lex.left
      simp only [termListSize]; omega
    · apply Prod.Lex.left
      simp only [termListSize]
      have hpos := termSize_pos a
      omega

  /-- Statement translation `stmt(t)` from Thingol terms to Functional Go statements
  (`§4.1, §4.3, main.tex:371, 535`). Case expressions compile directly to linear clause blocks
  terminated by `panic("Match failed")`; all other terms compile to `return expr(t);`. -/
  @[expose]
  def translateStmt (P : ThingolProg) (t : ThingolTerm) : GoStmt :=
    match t with
    | .case_ scrut _ _ branches =>
        let base := maxNameLen t.allVars
        let scrutVar := freshVar base 0
        .varDecl scrutVar (translateExpr P scrut)
          (translateBranches P base scrutVar branches)
    | .var x => .ret [translateExpr P (.var x)]
    | .const f τs ds => .ret [translateExpr P (.const f τs ds)]
    | .con c τs => .ret [translateExpr P (.con c τs)]
    | .classOp cls m d => .ret [translateExpr P (.classOp cls m d)]
    | .lam x τ γ b => .ret [translateExpr P (.lam x τ γ b)]
    | .app f a => .ret [translateExpr P (.app f a)]
  termination_by (termSize t, stmtRank t)
  decreasing_by
    · apply Prod.Lex.left
      simp only [termSize]; omega
    · apply Prod.Lex.left
      simp only [termSize]; omega
    all_goals
      exact Prod.Lex.right _ (by simp [stmtRank])

  /-- Translates case-expression branches into scoped sequential blocks followed by
  `panic("Match failed")` (`main.tex:535`). -/
  @[expose]
  def translateBranches (P : ThingolProg) (base : ℕ) (scrutVar : String) :
      List (ThingolPat × ThingolTerm) → GoStmt
    | [] => .panic "Match failed"
    | (p, b) :: rest =>
        let (clauseStmt, _) := translatePat P base 1 scrutVar p (translateStmt P b)
        .blockSeq clauseStmt (translateBranches P base scrutVar rest)
  termination_by brs => (termSize.branchListSize brs, 3)
  decreasing_by
    · apply Prod.Lex.left
      simp only [termSize.branchListSize]; omega
    · apply Prod.Lex.left
      simp only [termSize.branchListSize]
      have hpos := termSize_pos b
      omega
end

/-- `translateExprList` agrees with `List.map (translateExpr P)`. -/
theorem translateExprList_eq_map (P : ThingolProg) (ts : List ThingolTerm) :
    translateExprList P ts = ts.map (translateExpr P) := by
  induction ts with
  | nil => simp [translateExprList]
  | cons a as ih => simp [translateExprList, ih]

/-- Optimized case-expression statement translation (`§4.3, main.tex:584-589`) using
`translatePatOpt` for nullary constructor equality checks and `&&` merging. -/
@[expose]
def translateCaseStmtOpt (P : ThingolProg) (scrut : ThingolTerm)
    (scrutTy retTy : ThingolTy) (branches : List (ThingolPat × ThingolTerm)) : GoStmt :=
  let t := ThingolTerm.case_ scrut scrutTy retTy branches
  let base := maxNameLen t.allVars
  let scrutVar := freshVar base 0
  let clausesStmt :=
    branches.foldr
      (fun (p, b) rest ↦
        let (clauseStmt, _) := translatePatOpt P base 1 scrutVar p (translateStmt P b)
        GoStmt.blockSeq clauseStmt rest)
      (.panic "Match failed")
  .varDecl scrutVar (translateExpr P scrut) clausesStmt

/-! ### Section 4.4 & 4.5: Top-Level Functions, Constants, Instances & Whole-Program Translation -/

/-- Collects all identifier names appearing across a function declaration's dict params and
clauses. -/
@[expose]
def funDeclAllVars (fd : FunDecl) : List String :=
  fd.dictParams.map Prod.fst ++
    fd.clauses.flatMap (fun cl ↦ ThingolPat.vars.varsList cl.pats ++ cl.rhs.allVars)

/-- Chooses Go value-parameter names for a multi-clause top-level function (`§4.4,
main.tex:638-642`): reuses the first clause's variable name when every clause has a variable
pattern at position `i` (and it does not clash with earlier/dictionary parameters); otherwise
invents a fresh parameter name. -/
@[expose]
def chooseFunParamNames (fd : FunDecl) : List String :=
  loop fd (maxNameLen (funDeclAllVars fd)) 0 (fd.dictParams.map Prod.fst)
where
  /-- Picks distinct Go parameter names from position `i` onwards, avoiding `used`. -/
  loop (fd : FunDecl) (base i : ℕ) (used : List String) : List String :=
    if i < fd.paramTys.length then
      let firstVar? : Option String :=
        match fd.clauses with
        | [] => none
        | cl0 :: _ =>
            match cl0.pats[i]? with
            | some (.pvar x) =>
                if fd.clauses.all (fun cl ↦ match cl.pats[i]? with
                                            | some (.pvar _) => true
                                            | _ => false) && !used.contains x then
                  some x
                else none
            | _ => none
      let name := firstVar?.getD (freshVar base i)
      name :: loop fd base (i + 1) (name :: used)
    else []
  termination_by fd.paramTys.length - i

/-- Translates a top-level Thingol function or constant declaration (`§4.4, main.tex:622-676`)
into a single uncurried Functional Go `func` declaration. Top-level constants (`paramTys = []`)
become nullary Go functions (`main.tex:666-676`). -/
@[expose]
def translateFunDecl (P : ThingolProg) (fd : FunDecl) : GoDecl :=
  let tps := fd.tyParams.map (·, GoConstraint.any)
  let dictParams := fd.dictParams.map fun (dName, cls, tv) ↦
    (dName, GoTy.tstruct cls [.tvar tv])
  let valParamNames := chooseFunParamNames fd
  let valParams := valParamNames.zip (fd.paramTys.map (translateType P))
  let head : GoFunHead :=
    { params := dictParams ++ valParams
      retTys := [translateType P fd.retTy] }
  let base := maxNameLen (funDeclAllVars fd ++ valParamNames)
  let body :=
    match fd.clauses with
    | [⟨pats, rhs⟩] =>
        if pats == valParamNames.map ThingolPat.pvar then
          translateStmt P rhs
        else
          let (cStmt, _) := translatePats P base 0 (valParamNames.zip pats) (translateStmt P rhs)
          GoStmt.blockSeq cStmt (.panic "Match failed")
    | clauses =>
        clauses.foldr
          (fun cl rest ↦
            let (cStmt, _) :=
              translatePats P base 0 (valParamNames.zip cl.pats) (translateStmt P cl.rhs)
            GoStmt.blockSeq cStmt rest)
          (.panic "Match failed")
  .funcDecl fd.name tps head body

/-- Translates a Thingol type-class instance declaration (ground or constrained) into a Functional
Go dictionary-constructor function (`§4.5, main.tex:719-722`). -/
@[expose]
def translateInstanceDecl (P : ThingolProg) (inst : InstanceDecl) : GoDecl :=
  let tps := inst.tyParams.map (·, GoConstraint.any)
  let dictParams := inst.dictParams.map fun (dName, cls, tv) ↦
    (dName, GoTy.tstruct cls [.tvar tv])
  let targetGoTy := translateType P inst.targetTy
  let head : GoFunHead :=
    { params := dictParams
      retTys := [.tstruct inst.clsName [targetGoTy]] }
  let superExprs := inst.superDicts.map (fun p ↦ translateDictExpr P p.2)
  let methodExprs := inst.methods.map fun mi ↦
    let mHead : GoFunHead :=
      { params := mi.params.map (fun p ↦ (p.1, translateType P p.2))
        retTys := [translateType P mi.retTy] }
    GoExpr.funcLit mHead (translateStmt P mi.body)
  let retExpr := GoExpr.structLit inst.clsName [targetGoTy] (superExprs ++ methodExprs)
  .funcDecl inst.instName tps head (.ret [retExpr])

/-- Translates an entire Thingol program into a Functional Go program (`§4`): datatypes
(interfaces, structs, destructors), type-class dictionary structs, instance dictionary functions,
and top-level functions/constants. -/
@[expose]
def translateProg (P : ThingolProg) : GoProg :=
  P.datatypes.flatMap (translateDatatype P) ++
  P.classes.map (translateClassDecl P) ++
  P.instances.map (translateInstanceDecl P) ++
  P.funs.map (translateFunDecl P)

/-! ### Semantic API Lemmas -/

/-- `translateTySubst` on the empty substitution is `[]`. -/
@[simp]
theorem translateTySubst_nil (P : ThingolProg) : translateTySubst P [] = [] := rfl

/-- `translateTySubst` maps the head binding's type via `translateType P`. -/
@[simp]
theorem translateTySubst_cons (P : ThingolProg) (k : String) (v : ThingolTy)
    (θ : List (String × ThingolTy)) :
    translateTySubst P ((k, v) :: θ) = (k, translateType P v) :: translateTySubst P θ := rfl

/-- `translateDictExpr` on a superclass projection emits a struct field selection. -/
@[simp]
theorem translateDictExpr_dSuper (P : ThingolProg) (cls superCls : String) (inner : DictExpr) :
    translateDictExpr P (.dSuper cls superCls inner) =
      .fieldSel (translateDictExpr P inner) (superFieldName superCls cls) := rfl

/-- `nullaryEqGuard` returns `none` on variable patterns. -/
@[simp]
theorem nullaryEqGuard_pvar (P : ThingolProg) (sv x : String) :
    nullaryEqGuard P sv (.pvar x) = none := rfl

/-- `nullaryEqGuard` returns `none` on non-nullary constructor patterns. -/
@[simp]
theorem nullaryEqGuard_pcon_cons (P : ThingolProg) (sv c : String) (τs : List ThingolTy)
    (p : ThingolPat) (ps : List ThingolPat) :
    nullaryEqGuard P sv (.pcon c τs (p :: ps)) = none := rfl

/-- `nullaryEqGuard` returns the equality guard on a nullary multi-constructor pattern. -/
theorem nullaryEqGuard_pcon_nil_multi {P : ThingolProg} {sv c : String} {τs : List ThingolTy}
    {dt : DatatypeDecl} {cd : CtorDecl} (hct : P.lookupCtor c = some (dt, cd))
    (hmulti : dt.isSingleCtor = false) :
    nullaryEqGuard P sv (.pcon c τs []) =
      some (.eq (.var sv)
        (.typeConv dt.name (τs.map (translateType P))
          (.structLit c (τs.map (translateType P)) []))) := by
  simp [nullaryEqGuard, hct, hmulti]

/-- `conjoinGoExprs` on a two-element list forms `some (.and e₁ e₂)`. -/
@[simp]
theorem conjoinGoExprs_pair (e₁ e₂ : GoExpr) :
    conjoinGoExprs [e₁, e₂] = some (.and e₁ e₂) := rfl

/-- `mkGoCurriedCalls` with no remaining arguments returns `fn`. -/
@[simp]
theorem mkGoCurriedCalls_nil (fn : GoExpr) : mkGoCurriedCalls fn [] = fn := rfl

/-- `mkGoCurriedCalls` applies the head argument as a unary closure call. -/
@[simp]
theorem mkGoCurriedCalls_cons (fn a : GoExpr) (as : List GoExpr) :
    mkGoCurriedCalls fn (a :: as) = mkGoCurriedCalls (.callExpr fn [a]) as := rfl

/-- `termListSize` on a cons list. -/
@[simp]
theorem termListSize_cons (t : ThingolTerm) (ts : List ThingolTerm) :
    termListSize (t :: ts) = termSize t + termListSize ts + 1 := rfl

/-- Every declaration generated by `translateDatatype P dt` belongs to `translateProg P`. -/
theorem mem_translateProg_of_datatype {P : ThingolProg} {dt : DatatypeDecl} {d : GoDecl}
    (hdt : dt ∈ P.datatypes) (hd : d ∈ translateDatatype P dt) :
    d ∈ translateProg P := by
  unfold translateProg
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨dt, hdt, hd⟩

/-- Every constructor declaration generated by `translateCtor P dt cd` belongs to
`translateDatatype P dt`. -/
theorem mem_translateDatatype_of_ctor {P : ThingolProg} {dt : DatatypeDecl} {cd : CtorDecl}
    {d : GoDecl} (hcd : cd ∈ dt.ctors) (hd : d ∈ translateCtor P dt cd) :
    d ∈ translateDatatype P dt := by
  unfold translateDatatype
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨cd, hcd, hd⟩

/-- Every constructor emits its Go `struct` declaration inside `translateCtor P dt cd`. -/
theorem structDecl_mem_translateCtor (P : ThingolProg) (dt : DatatypeDecl) (cd : CtorDecl) :
    GoDecl.typeDecl cd.name (dt.tyParams.map (·, GoConstraint.any))
      (.structLit ((genFieldNames cd.argTys.length).zip (cd.argTys.map (translateType P)))) ∈
      translateCtor P dt cd := by
  unfold translateCtor
  split <;> simp

/-- Every non-nullary constructor emits its Go `f_dest` function inside `translateCtor P dt cd`. -/
theorem destDecl_mem_translateCtor {P : ThingolProg} {dt : DatatypeDecl} {cd : CtorDecl}
    (hne : cd.argTys ≠ []) :
    let tps := dt.tyParams.map (·, GoConstraint.any)
    let tvars := dt.tyParams.map GoTy.tvar
    let fieldNames := genFieldNames cd.argTys.length
    let fieldTys := cd.argTys.map (translateType P)
    GoDecl.funcDecl (destName cd.name) tps
      { params := [("p", .tstruct cd.name tvars)], retTys := fieldTys }
      (.ret (fieldNames.map (GoExpr.fieldSel (.var "p")))) ∈
      translateCtor P dt cd := by
  have hne' : cd.argTys.isEmpty = false := by
    cases h : cd.argTys with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  unfold translateCtor
  simp [hne']

/-- Every declared class's translated dictionary struct appears in `translateProg P`. -/
theorem mem_translateProg_of_class {P : ThingolProg} {cd : ClassDecl} (hcd : cd ∈ P.classes) :
    translateClassDecl P cd ∈ translateProg P := by
  unfold translateProg
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨cd, hcd, rfl⟩

/-- Explicit struct shape of `translateClassDecl P cd`. -/
theorem translateClassDecl_eq_struct (P : ThingolProg) (cd : ClassDecl) :
    translateClassDecl P cd =
      .typeDecl cd.name [(cd.tyParam, .any)]
        (.structLit
          (cd.supers.map (fun s ↦ (superFieldName s cd.name, GoTy.tstruct s [.tvar cd.tyParam])) ++
           cd.methods.map fun m ↦
             let (allArgs, ret) := m.ty.splitArrows
             (m.name, GoTy.tfunc ((allArgs.take m.arity).map (translateType P))
               [translateType P (ThingolTy.mkArrows (allArgs.drop m.arity) ret)]))) := rfl

/-- Every declared top-level function's translation appears in `translateProg P`. -/
theorem mem_translateProg_of_fun {P : ThingolProg} {fd : FunDecl} (hfd : fd ∈ P.funs) :
    translateFunDecl P fd ∈ translateProg P := by
  unfold translateProg
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨fd, hfd, rfl⟩

/-- `chooseFunParamNames` returns `[]` for nullary top-level constants (`paramTys = []`). -/
theorem chooseFunParamNames_of_nullary {fd : FunDecl} (h : fd.paramTys = []) :
    chooseFunParamNames fd = [] := by
  unfold chooseFunParamNames chooseFunParamNames.loop
  simp [h]

/-- `chooseFunParamNames` preserves the single variable parameter name `x` on a 1-parameter,
1-clause function with no dictionary parameters. -/
theorem chooseFunParamNames_singleton_pvar (name : String) (tyParams : List String)
    (argTy retTy : ThingolTy) (x : String) (rhs : ThingolTerm) :
    chooseFunParamNames
      { name := name, tyParams := tyParams, dictParams := []
        paramTys := [argTy], retTy := retTy
        clauses := [{ pats := [.pvar x], rhs := rhs }] } = [x] := by
  unfold chooseFunParamNames chooseFunParamNames.loop
  simp only [List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceIte,
    List.getElem?_cons_zero, List.all_cons, List.all_nil, List.map_nil,
    List.contains_nil, Bool.not_false, Bool.and_self]
  unfold chooseFunParamNames.loop
  simp

/-- `translateFunDecl` for a nullary single-clause constant emits a nullary Go function returning
`translateStmt P rhs`. -/
theorem translateFunDecl_nullary {P : ThingolProg} {fd : FunDecl} {rhs : ThingolTerm}
    (hconst : fd.paramTys = []) (hclauses : fd.clauses = [{ pats := [], rhs := rhs }]) :
    translateFunDecl P fd =
      .funcDecl fd.name (fd.tyParams.map (·, GoConstraint.any))
        { params := fd.dictParams.map (fun (dName, cls, tv) ↦ (dName, GoTy.tstruct cls [.tvar tv]))
          retTys := [translateType P fd.retTy] }
        (translateStmt P rhs) := by
  unfold translateFunDecl
  have hch := chooseFunParamNames_of_nullary hconst
  simp [hch, hclauses]

/-- `translateFunDecl` for a 1-parameter single-clause function matching a variable pattern `x`. -/
theorem translateFunDecl_singleton_pvar (P : ThingolProg) (name : String) (tyParams : List String)
    (argTy retTy : ThingolTy) (x : String) (rhs : ThingolTerm) :
    translateFunDecl P
      { name := name, tyParams := tyParams, dictParams := []
        paramTys := [argTy], retTy := retTy
        clauses := [{ pats := [.pvar x], rhs := rhs }] } =
      .funcDecl name (tyParams.map (·, GoConstraint.any))
        { params := [(x, translateType P argTy)], retTys := [translateType P retTy] }
        (translateStmt P rhs) := by
  unfold translateFunDecl
  rw [chooseFunParamNames_singleton_pvar]
  simp

end

end Papers.arxiv_2310_02704
