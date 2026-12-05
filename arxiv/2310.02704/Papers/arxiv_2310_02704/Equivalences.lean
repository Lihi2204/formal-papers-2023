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

public import Papers.arxiv_2310_02704.Translation

/-!
# Semantic Equivalences, Faux Sum Types, and Pattern-Match Soundness (§4.1–§4.3)

Proves the semantic equivalences and pattern-matching theorems of Sections 4.1–4.3 of Terru
Stübinger and Lars Hupel, *Extending Isabelle/HOL's Code Generator with support for the Go
programming language* (`arXiv:2310.02704`):

- **Section 4.1 (`main.tex:370-373`)**: unconditional operational equivalences
  `stmt(t) ≡ return expr(t);` and `expr(t) ≡ func() τ { stmt(t) }()`.
- **Section 4.2 (`main.tex:463-489, 529-530`)**: structural well-formedness of translated
  programs, constructor–destructor round-trip `f_dest(f{v₁,...,vₖ}) = (v₁,...,vₖ)`, and lossiness
  of Go's unconstrained empty-interface sum-type encoding (`nil` and foreign structs trigger
  `panic("Match failed")`).
- **Section 4.3 (`main.tex:501-589`)**: value simulation relation `ValRel`, exact match and
  fallthrough soundness of `translatePat` / `translatePats` / `translateBranches`, incomplete
  match panic theorem, and semantic equivalence of the nullary-constructor `==` / `&&`
  optimization (`translatePatOpt` / `translatePatsOpt` / `translateCaseStmtOpt`).

## Main definitions

- `WellFormedProg`: static well-formedness invariants of a Thingol program (unique package-level
  names, valid constructor/class/instance/function arities, non-blank user identifiers).
- `ValRel`, `ValListRel`, `EnvRel`: value and environment simulation relations between Thingol
  and Functional Go.
- `translateDataVal`: canonical translation of first-order algebraic data values to Go values.

## Main results

- `stmt_equiv_return_expr`, `expr_equiv_iife_stmt`: §4.1 expression–statement equivalences.
- `destructor_roundtrip`: §4.2 constructor–destructor round-trip theorem.
- `faux_sum_type_nil_panics`, `faux_sum_type_foreign_panics`: §4.2–§4.3 lossiness of empty
  interface sum types under external `nil` or foreign-struct inputs.
- `valRel_data_unique`: exact uniqueness of `ValRel` on first-order algebraic data values.
- `translatePat_sound_match`, `translatePat_sound_nomatch`, `translateBranches_exhausted_panics`:
  §4.3 nested pattern-matching soundness.
- `translatePatOpt_equiv_translatePat`, `translateCaseStmtOpt_equiv`: §4.3 semantic equivalence
  of nullary-constructor equality (`==`) and conjunction (`&&`) optimization.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Section 4.1: Unconditional Expression–Statement Equivalences (`main.tex:370-373`) -/

/-- **Section 4.1 Statement–Expression Equivalence (`main.tex:371`)**:
For every Thingol program `P`, Go environment `ρ`, Thingol term `t`, and Go value `v`,
`stmt(t)` returns `[v]` if and only if `return expr(t);` returns `[v]`. -/
theorem stmt_equiv_return_expr (P : ThingolProg) (ρ : GoEnv) (t : ThingolTerm) (v : GoVal) :
    GoStmtEval (translateProg P) ρ (translateStmt P t) (.ret [v]) ↔
    GoStmtEval (translateProg P) ρ (.ret [translateExpr P t]) (.ret [v]) := by
  cases t with
  | var _ | const _ _ _ | con _ _ | classOp _ _ _ | lam _ _ _ _ | app _ _ =>
      simp only [translateStmt]
  | case_ scrut scrutTy retTy branches =>
      have hexpr : translateExpr P (.case_ scrut scrutTy retTy branches) =
          .callExpr
            (.funcLit { params := [], retTys := [translateType P retTy] }
              (translateStmt P (.case_ scrut scrutTy retTy branches))) [] := by
        conv_lhs => unfold translateExpr
        simp [ThingolTerm.splitApp_case_]
      rw [hexpr]
      constructor
      · intro h
        refine .ret (.cons ?_ .nil)
        exact .callExpr .funcLit .nil rfl h
      · intro h
        cases h with
        | ret hlist =>
            cases hlist with
            | cons hcall hnil =>
                cases hnil
                cases hcall with
                | callExpr hfn hargs _ hbody =>
                    cases hfn
                    cases hargs
                    exact hbody

/-- **Section 4.1 Expression–Statement IIFE Equivalence (`main.tex:372`)**:
For every Thingol program `P`, Go environment `ρ`, Thingol term `t`, return type annotation `τ`,
and Go value `v`, `expr(t)` evaluates to `v` if and only if the immediately-invoked nullary lambda
`func() τ { stmt(t) }()` evaluates to `v`. -/
theorem expr_equiv_iife_stmt (P : ThingolProg) (ρ : GoEnv) (t : ThingolTerm) (τ : GoTy)
    (v : GoVal) :
    GoExprEval (translateProg P) ρ (translateExpr P t) v ↔
    GoExprEval (translateProg P) ρ
      (.callExpr (.funcLit { params := [], retTys := [τ] } (translateStmt P t)) []) v := by
  constructor
  · intro he
    have hret : GoStmtEval (translateProg P) ρ (.ret [translateExpr P t]) (.ret [v]) :=
      .ret (.cons he .nil)
    have hstmt := (stmt_equiv_return_expr P ρ t v).mpr hret
    exact .callExpr .funcLit .nil rfl hstmt
  · intro hiife
    cases hiife with
    | callExpr hfn hargs _ hstmt =>
        cases hfn
        cases hargs
        have hret := (stmt_equiv_return_expr P ρ t v).mp hstmt
        cases hret with
        | ret hlist =>
            cases hlist with
            | cons he hnil =>
                cases hnil
                exact he

/-! ### Go Environment Binding and Lookup Lemmas -/

/-- Lookup after `goBindVar`. -/
theorem lookup_goBindVar (x : String) (v : GoVal) (ρ : GoEnv) (y : String) :
    (goBindVar x v ρ).lookup y =
      if x = "_" then ρ.lookup y else if y = x then some v else ρ.lookup y := by
  by_cases hx : x = "_"
  · subst hx; simp
  · rw [goBindVar_of_ne_blank hx]
    simp only [hx, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · have hby : (y == x) = false := beq_false_of_ne hyx
      simp [List.lookup, hyx, hby]

/-- If `xs` contains no `"_"`, `goBindVars` prepends `(xs.zip vs).reverse` onto `ρ`. -/
theorem goBindVars_eq_reverse_zip_append (xs : List String) (vs : List GoVal) (ρ : GoEnv)
    (hnb : ∀ x ∈ xs, x ≠ "_") (hlen : xs.length = vs.length) :
    goBindVars xs vs ρ = (xs.zip vs).reverse ++ ρ := by
  induction xs generalizing vs ρ with
  | nil =>
      cases vs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hx : x ≠ "_" := hnb x (List.mem_cons_self ..)
          have hxs : ∀ y ∈ xs, y ≠ "_" := fun y hy ↦ hnb y (List.mem_cons_of_mem x hy)
          rw [goBindVars_cons, goBindVar_of_ne_blank hx, ih vs ((x, v) :: ρ) hxs hlen]
          simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]

/-- Lookup of the `i`-th variable after `goBindVars` when `xs` is duplicate-free and non-blank. -/
theorem lookup_goBindVars_getElem {xs : List String} {vs : List GoVal} {ρ : GoEnv}
    (hnodup : xs.Nodup) (hnb : ∀ x ∈ xs, x ≠ "_") (hlen : xs.length = vs.length)
    {i : ℕ} (hi : i < xs.length) :
    (goBindVars xs vs ρ).lookup xs[i] = some (vs[i]'(by omega)) := by
  induction xs generalizing vs ρ i with
  | nil => simp at hi
  | cons x xs ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hx : x ≠ "_" := hnb x (List.mem_cons_self ..)
          have hxs : ∀ y ∈ xs, y ≠ "_" := fun y hy ↦ hnb y (List.mem_cons_of_mem x hy)
          rcases List.nodup_cons.mp hnodup with ⟨hxnot, hnodup_xs⟩
          rw [goBindVars_cons, goBindVar_of_ne_blank hx]
          cases i with
          | zero =>
              simp only [List.getElem_cons_zero]
              rw [goBindVars_eq_reverse_zip_append xs vs ((x, v) :: ρ) hxs hlen, lookup_append]
              have hnot : ((xs.zip vs).reverse.lookup x) = none := by
                apply List.lookup_eq_none_iff.mpr
                intro p hp
                apply bne_iff_ne.mpr
                intro hEq
                have h1 : p ∈ xs.zip vs := List.mem_reverse.mp hp
                have hmem : p.1 ∈ (xs.zip vs).map Prod.fst := List.mem_map.mpr ⟨p, h1, rfl⟩
                rw [List.map_fst_zip (by omega)] at hmem
                exact hxnot (hEq ▸ hmem)
              rw [hnot]
              simp [List.lookup]
          | succ j =>
              simp only [List.getElem_cons_succ]
              exact ih hnodup_xs hxs hlen (by simp at hi; omega)

/-- Lookup of a variable not in `xs` is unaffected by `goBindVars xs vs ρ`. -/
theorem lookup_goBindVars_of_notMem {xs : List String} {vs : List GoVal} {ρ : GoEnv}
    {y : String} (hy : y ∉ xs) :
    (goBindVars xs vs ρ).lookup y = ρ.lookup y := by
  induction xs generalizing vs ρ with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          have hyx : y ≠ x := fun h ↦ hy (h ▸ List.mem_cons_self ..)
          have hyxs : y ∉ xs := fun h ↦ hy (List.mem_cons_of_mem x h)
          rw [goBindVars_cons, ih hyxs, lookup_goBindVar]
          by_cases h : x = "_"
          · simp [h]
          · simp [h, hyx]

/-- `fieldIndex` on `genFieldNames n` zipped with `fieldTys` returns `some i` at `i < n`. -/
theorem fieldIndex_genFieldNames (n : ℕ) (tys : List GoTy) (hlen : n = tys.length)
    {i : ℕ} (hi : i < n) :
    fieldIndex ((genFieldNames n).zip tys) ((genFieldNames n)[i]'(by simp [hi])) = some i := by
  have hnodup : (((genFieldNames n).zip tys).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by simp [hlen])]
    exact nodup_genFieldNames n
  have hi_zip : i < ((genFieldNames n).zip tys).length := by simp [hlen]; omega
  have hfst : ((genFieldNames n).zip tys)[i].1 = (genFieldNames n)[i]'(by simp [hi]) := by
    simp [List.getElem_zip]
  rw [← hfst]
  exact fieldIndex_of_getElem_nodup hnodup hi_zip

/-! ### Program Well-Formedness & Translated Go Declaration Lookup Lemmas -/

/-- Static well-formedness of a Thingol program ensuring Go package-level declaration uniqueness
(`main.tex:214-215`), non-blank user identifiers, and alignment of datatypes, classes, instances,
and multi-clause functions. -/
structure WellFormedProg (P : ThingolProg) : Prop where
  /-- All generated Go type declaration names (multi-ctor interfaces, ctor structs, class
  dictionary structs) are pairwise distinct. -/
  typeNamesNodup :
    ((translateProg P).filterMap fun d ↦
      match d with
      | .typeDecl n _ _ => some n
      | _ => none).Nodup
  /-- All generated Go function declaration names (destructors, instance functions, top-level
  functions) are pairwise distinct. -/
  funcNamesNodup :
    ((translateProg P).filterMap fun d ↦
      match d with
      | .funcDecl n _ _ _ => some n
      | _ => none).Nodup
  /-- All datatype constructor names across `P` are pairwise distinct. -/
  ctorNamesNodup :
    (P.datatypes.flatMap fun dt ↦ dt.ctors.map CtorDecl.name).Nodup
  /-- Every class in `P` has pairwise distinct superclass field names and method names,
  disjoint from each other. -/
  classFieldsNodup :
    ∀ cd ∈ P.classes,
      (cd.supers.map (fun s ↦ superFieldName s cd.name) ++
        cd.methods.map MethodSig.name).Nodup
  /-- Every instance in `P` implements a declared class with matching superclasses and methods
  in order, and non-blank distinct dictionary/method parameters. -/
  instancesValid :
    ∀ inst ∈ P.instances,
      ∃ cd, P.lookupClass inst.clsName = some cd ∧
        inst.superDicts.map Prod.fst = cd.supers ∧
        inst.methods.map MethodImpl.name = cd.methods.map MethodSig.name ∧
        (inst.dictParams.map Prod.fst).Nodup ∧
        (∀ x ∈ inst.dictParams.map Prod.fst, x ≠ "_") ∧
        ∀ mi ∈ inst.methods,
          (mi.params.map Prod.fst).Nodup ∧
          (∀ x ∈ mi.params.map Prod.fst, x ≠ "_") ∧
          ∃ ms, cd.methods.find? (fun m ↦ m.name == mi.name) = some ms ∧
            mi.params.length = ms.arity
  /-- Every top-level function has non-blank distinct dictionary parameters and matching clause
  arities. -/
  funsValid :
    ∀ fd ∈ P.funs,
      (fd.dictParams.map Prod.fst).Nodup ∧
      (∀ x ∈ fd.dictParams.map Prod.fst, x ≠ "_") ∧
      ∀ cl ∈ fd.clauses, cl.pats.length = fd.paramTys.length ∧
        ∀ x ∈ ThingolPat.vars.varsList cl.pats, x ≠ "_"

/-- Helper: if a `typeDecl n tps (.structLit fields)` appears in `G` and all type declaration
names in `G` are pairwise distinct, `G.lookupStruct n = some (tps.map Prod.fst, fields)`. -/
theorem lookupStruct_of_mem {G : GoProg} {n : String} {tps : List (String × GoConstraint)}
    {fields : List (String × GoTy)}
    (hmem : GoDecl.typeDecl n tps (.structLit fields) ∈ G)
    (hnodup : (G.filterMap fun d ↦
      match d with | .typeDecl name _ _ => some name | _ => none).Nodup) :
    G.lookupStruct n = some (tps.map Prod.fst, fields) := by
  induction G with
  | nil => nomatch hmem
  | cons d ds ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact GoProg.lookupStruct_cons_match ..
      · cases d with
        | funcDecl _ _ _ _ =>
            simp only [List.filterMap_cons] at hnodup
            simpa only [GoProg.lookupStruct_cons_func] using ih htl hnodup
        | typeDecl m mtps mlit =>
            simp only [List.filterMap_cons] at hnodup
            rcases List.nodup_cons.mp hnodup with ⟨hmnot, hnodup_ds⟩
            have hmn : m ≠ n := by
              intro heq; subst heq
              apply hmnot
              exact List.mem_filterMap.mpr ⟨_, htl, rfl⟩
            cases mlit with
            | ifaceLit => simpa only [GoProg.lookupStruct_cons_iface] using ih htl hnodup_ds
            | structLit _ =>
                rw [GoProg.lookupStruct_cons_struct_ne hmn]
                exact ih htl hnodup_ds

/-- Helper: if a `funcDecl n tps head body` appears in `G` and all function declaration names
in `G` are pairwise distinct, `G.lookupFunc n = some (tps.map Prod.fst, head, body)`. -/
theorem lookupFunc_of_mem {G : GoProg} {n : String} {tps : List (String × GoConstraint)}
    {head : GoFunHead} {body : GoStmt}
    (hmem : GoDecl.funcDecl n tps head body ∈ G)
    (hnodup : (G.filterMap fun d ↦
      match d with | .funcDecl name _ _ _ => some name | _ => none).Nodup) :
    G.lookupFunc n = some (tps.map Prod.fst, head, body) := by
  induction G with
  | nil => nomatch hmem
  | cons d ds ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact GoProg.lookupFunc_cons_match ..
      · cases d with
        | typeDecl _ _ _ =>
            simp only [List.filterMap_cons] at hnodup
            simpa only [GoProg.lookupFunc_cons_typeDecl] using ih htl hnodup
        | funcDecl m mtps mhead mbody =>
            simp only [List.filterMap_cons] at hnodup
            rcases List.nodup_cons.mp hnodup with ⟨hmnot, hnodup_ds⟩
            have hmn : m ≠ n := by
              intro heq; subst heq
              apply hmnot
              exact List.mem_filterMap.mpr ⟨_, htl, rfl⟩
            rw [GoProg.lookupFunc_cons_ne hmn]
            exact ih htl hnodup_ds

/-! ### Section 4.2: Constructor–Destructor Round-Trip & Faux Sum-Type Lossiness -/

/-- **Section 4.2 Destructor–Constructor Round-Trip Theorem (`main.tex:473-489`)**:
For any well-formed Thingol program `P`, non-nullary constructor `c` with `k > 0` fields, and any
Go values `vs` of length `k`, calling the generated destructor `c_dest[τ̄](c[τ̄]{vs})` evaluates to
`.ret vs` (unpacking the exact struct fields in order). -/
theorem destructor_roundtrip {P : ThingolProg} (hwf : WellFormedProg P)
    {c : String} {dt : DatatypeDecl} {cd : CtorDecl}
    (hct : P.lookupCtor c = some (dt, cd))
    (hne : cd.argTys ≠ [])
    (τs : List GoTy) (vs : List GoVal) (hlen : vs.length = cd.argTys.length) :
    ∃ tps head body,
      (translateProg P).lookupFunc (destName c) = some (tps, head, body) ∧
      head.params.length = 1 ∧
      GoStmtEval (translateProg P)
        (goBindVars (head.params.map Prod.fst) [.vStruct c τs vs] [])
        (body.substTy (tps.zip τs))
        (.ret vs) := by
  obtain ⟨hdt_mem, hcd_mem, hcd_name⟩ := mem_of_lookupCtor hct
  subst hcd_name
  let tps := dt.tyParams.map (·, GoConstraint.any)
  let tvars := dt.tyParams.map GoTy.tvar
  let fieldNames := genFieldNames cd.argTys.length
  let fieldTys := cd.argTys.map (translateType P)
  let destHead : GoFunHead := { params := [("p", .tstruct cd.name tvars)], retTys := fieldTys }
  let destBody := GoStmt.ret (fieldNames.map (GoExpr.fieldSel (.var "p")))
  have hstruct_mem : GoDecl.typeDecl cd.name tps (.structLit (fieldNames.zip fieldTys)) ∈
      translateProg P :=
    mem_translateProg_of_datatype hdt_mem
      (mem_translateDatatype_of_ctor hcd_mem (structDecl_mem_translateCtor P dt cd))
  have hdest_mem : GoDecl.funcDecl (destName cd.name) tps destHead destBody ∈
      translateProg P :=
    mem_translateProg_of_datatype hdt_mem
      (mem_translateDatatype_of_ctor hcd_mem (destDecl_mem_translateCtor hne))
  have hlookupStruct := lookupStruct_of_mem hstruct_mem hwf.typeNamesNodup
  have hlookupDest := lookupFunc_of_mem hdest_mem hwf.funcNamesNodup
  refine ⟨tps.map Prod.fst, destHead, destBody, hlookupDest, rfl, ?_⟩
  have hsubst_body : destBody.substTy ((tps.map Prod.fst).zip τs) = destBody := by
    have hmap : ∀ xs : List String,
        substTyExprList ((tps.map Prod.fst).zip τs) (xs.map (GoExpr.fieldSel (.var "p"))) =
          xs.map (GoExpr.fieldSel (.var "p")) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as iha => simp [substTyExprList, GoExpr.substTy, iha]
    simp [destBody, GoStmt.substTy, hmap]
  rw [hsubst_body]
  have hbind : goBindVars (destHead.params.map Prod.fst) [.vStruct cd.name τs vs] [] =
      [("p", .vStruct cd.name τs vs)] := by
    simp only [destHead, List.map_cons, List.map_nil, goBindVars_cons,
      goBindVar_of_ne_blank (by decide : "p" ≠ "_"), goBindVars_nil]
  rw [hbind]
  apply GoStmtEval.ret
  have heval_fields : ∀ (k : ℕ) (hk : k ≤ cd.argTys.length),
      GoExprListEval (translateProg P) [("p", .vStruct cd.name τs vs)]
        ((List.range' k (cd.argTys.length - k)).map fun i ↦
          GoExpr.fieldSel (.var "p") (String.ofList ('A' :: List.replicate i 'a')))
        (vs.drop k) := by
    intro k hk
    have hrem : ∃ d, cd.argTys.length - k = d := ⟨_, rfl⟩
    rcases hrem with ⟨d, hd⟩
    rw [hd]
    induction d generalizing k with
    | zero =>
        have hkeq : k = vs.length := by omega
        rw [hkeq, List.drop_length]
        exact .nil
    | succ d ih =>
        have hklt : k < cd.argTys.length := by omega
        have hkvs : k < vs.length := by omega
        rw [List.range'_succ, List.map_cons, List.drop_eq_getElem_cons hkvs]
        refine .cons ?_ ?_
        · have hfn_k : (genFieldNames cd.argTys.length)[k]'(by simp [hklt]) =
              String.ofList ('A' :: List.replicate k 'a') :=
            getElem_genFieldNames cd.argTys.length k (by simp [hklt])
          have hfi := fieldIndex_genFieldNames cd.argTys.length fieldTys
            (by simp [fieldTys]) hklt
          rw [hfn_k] at hfi
          exact .fieldSel (.var rfl) hlookupStruct hfi (List.getElem?_eq_getElem hkvs)
        · exact ih (k + 1) (by omega) (by omega)
  have h0 := heval_fields 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, List.drop_zero] at h0
  have hrange : List.range' 0 cd.argTys.length = List.range cd.argTys.length :=
    List.range_eq_range'.symm
  rw [hrange] at h0
  simpa only [fieldNames, genFieldNames_eq_map_range, List.map_map, Function.comp_def] using h0

/-- **Section 4.2 & 4.3 Faux Sum-Type Lossiness — `nil` Witness (`main.tex:465-469, 529-530`)**:
Because Go's empty interface (`interface{}` / `any`) is unconstrained, an external Go caller can
supply `nil` as the scrutinee of a translated exhaustive case expression over multi-constructor
patterns; every clause's type assertion fails and execution hits `panic("Match failed")`. -/
theorem faux_sum_type_nil_panics (P : ThingolProg) (base : ℕ) (scrutVar : String)
    (branches : List (ThingolPat × ThingolTerm))
    (hctors : ∀ p ∈ branches.map Prod.fst,
      ∃ c τs ps, p = .pcon c τs ps ∧ P.isSingleCtor c = false)
    {ρ : GoEnv} (hscrut : ρ.lookup scrutVar = some .vNil) :
    GoStmtEval (translateProg P) ρ (translateBranches P base scrutVar branches)
      (.panicked "Match failed") := by
  induction branches with
  | nil => rw [translateBranches]; exact .panic
  | cons hd tl ih =>
      rcases hd with ⟨p, b⟩
      rcases hctors p (List.mem_cons_self ..) with ⟨c, τs, ps, rfl, hmulti⟩
      have htl : ∀ q ∈ tl.map Prod.fst,
          ∃ c τs ps, q = .pcon c τs ps ∧ P.isSingleCtor c = false :=
        fun q hq ↦ hctors q (List.mem_cons_of_mem _ hq)
      simp only [translateBranches]
      refine .blockSeqFall ?_ (ih htl)
      unfold translatePat
      simp only [hmulti, Bool.false_eq_true, ↓reduceIte]
      have hq_ne_m : freshVar base 1 ≠ freshVar base 2 := by
        intro h; exact absurd (freshVar_injective base h) (by omega)
      have hm_ne_blank : freshVar base 2 ≠ "_" := by
        intro h
        have hlen := base_lt_length_freshVar base 2
        rw [h] at hlen
        have h1 : ("_").length = 1 := rfl
        have h2 := length_freshVar base 2
        rw [h, h1] at h2
        omega
      cases ps with
      | nil =>
          refine .typeAssertFail (.var hscrut) (fun _ _ _ h ↦ by cases h) ?_
          refine .ifSeqFalse (.var ?_) .skip
          rw [lookup_goBindVar]
          simp [hm_ne_blank]
      | cons p1 ps1 =>
          refine .typeAssertFail (.var hscrut) (fun _ _ _ h ↦ by cases h) ?_
          refine .ifSeqFalse (.var ?_) .skip
          rw [lookup_goBindVar]
          simp [hm_ne_blank]

/-- **Section 4.2 & 4.3 Faux Sum-Type Lossiness — Foreign Struct Witness (`main.tex:465-469`)**:
Supplying a Go interface value wrapping a foreign struct `foreignStruct` distinct from every
matched constructor causes the translated case expression to abort with `panic("Match failed")`. -/
theorem faux_sum_type_foreign_panics (P : ThingolProg) (base : ℕ) (scrutVar : String)
    (branches : List (ThingolPat × ThingolTerm))
    (ifaceName foreignStruct : String) (iτs fτs : List GoTy) (ffields : List GoVal)
    (hctors : ∀ p ∈ branches.map Prod.fst,
      ∃ c τs ps, p = .pcon c τs ps ∧ P.isSingleCtor c = false ∧ c ≠ foreignStruct)
    {ρ : GoEnv}
    (hscrut : ρ.lookup scrutVar = some (.vIface ifaceName iτs foreignStruct fτs ffields)) :
    GoStmtEval (translateProg P) ρ (translateBranches P base scrutVar branches)
      (.panicked "Match failed") := by
  induction branches with
  | nil => rw [translateBranches]; exact .panic
  | cons hd tl ih =>
      rcases hd with ⟨p, b⟩
      rcases hctors p (List.mem_cons_self ..) with ⟨c, τs, ps, rfl, hmulti, hne⟩
      have htl : ∀ q ∈ tl.map Prod.fst,
          ∃ c τs ps, q = .pcon c τs ps ∧ P.isSingleCtor c = false ∧ c ≠ foreignStruct :=
        fun q hq ↦ hctors q (List.mem_cons_of_mem _ hq)
      simp only [translateBranches]
      refine .blockSeqFall ?_ (ih htl)
      unfold translatePat
      simp only [hmulti, Bool.false_eq_true, ↓reduceIte]
      have hm_ne_blank : freshVar base 2 ≠ "_" := by
        intro h
        have h1 : ("_").length = 1 := rfl
        have h2 := length_freshVar base 2
        rw [h, h1] at h2
        omega
      cases ps with
      | nil =>
          refine .typeAssertFail (.var hscrut) (fun _ _ _ h ↦ by cases h; exact hne rfl) ?_
          refine .ifSeqFalse (.var ?_) .skip
          rw [lookup_goBindVar]
          simp [hm_ne_blank]
      | cons p1 ps1 =>
          refine .typeAssertFail (.var hscrut) (fun _ _ _ h ↦ by cases h; exact hne rfl) ?_
          refine .ifSeqFalse (.var ?_) .skip
          rw [lookup_goBindVar]
          simp [hm_ne_blank]

/-! ### Value Simulation Relation `ValRel` & Canonical Data Value Translation -/

/-- Canonical translation of a first-order algebraic data value in Thingol to its Functional Go
representation (interface-wrapped for multi-constructor datatypes, bare struct for
single-constructor datatypes). -/
@[expose]
def translateDataVal (P : ThingolProg) : ThingolVal → GoVal
  | .conVal c τs vs =>
      let goTys := τs.map (translateType P)
      let goVs := translateDataValList P vs
      match P.lookupCtor c with
      | some (dt, _) =>
          if dt.isSingleCtor then .vStruct c goTys goVs
          else .vIface dt.name goTys c goTys goVs
      | none => .vStruct c goTys goVs
  | _ => .vNil
where
  /-- Pointwise data-value translation on a list of Thingol constructor argument values. -/
  translateDataValList (P : ThingolProg) : List ThingolVal → List GoVal
    | [] => []
    | v :: vs => translateDataVal P v :: translateDataValList P vs

/-- Well-formedness of a runtime Go value as a representative of Thingol datatype constructors:
every nullary multi-constructor interface value carries an empty field list `[]` (ensuring
Go's `x == κ(c{})` equality optimization behaves identically to type assertion `x.(c)`). -/
inductive GoValWellFormed (P : ThingolProg) : GoVal → Prop where
  /-- Struct value whose fields are well-formed. -/
  | vStruct {s τs fields} :
      (∀ f ∈ fields, GoValWellFormed P f) →
      GoValWellFormed P (.vStruct s τs fields)
  /-- Interface value wrapping a constructor struct whose field count matches its declaration. -/
  | vIface {iface iτs c cτs fields dt cd} :
      P.lookupCtor c = some (dt, cd) →
      dt.isSingleCtor = false →
      fields.length = cd.argTys.length →
      (∀ f ∈ fields, GoValWellFormed P f) →
      GoValWellFormed P (.vIface iface iτs c cτs fields)
  /-- Closure value. -/
  | vClosure {params retTys body env} : GoValWellFormed P (.vClosure params retTys body env)
  /-- Boolean value. -/
  | vBool {b} : GoValWellFormed P (.vBool b)
  /-- `nil` interface value. -/
  | vNil : GoValWellFormed P .vNil

mutual
  /-- Value simulation relation `ValRel P vT vG` between Thingol runtime values and Functional Go
  runtime values. -/
  inductive ValRel (P : ThingolProg) : ThingolVal → GoVal → Prop where
    /-- Multi-constructor datatype value `c[τs](vs)` relates to interface value
    `dt[type(τs)](c[type(τs)]{vgs})`. -/
    | conMulti {c τs vs vgs dt cd} :
        P.lookupCtor c = some (dt, cd) →
        dt.isSingleCtor = false →
        vs.length = cd.argTys.length →
        ValListRel P vs vgs →
        ValRel P (.conVal c τs vs)
          (.vIface dt.name (τs.map (translateType P)) c (τs.map (translateType P)) vgs)
    /-- Single-constructor datatype value `c[τs](vs)` relates directly to Go struct value
    `c[type(τs)]{vgs}` (`main.tex:440-441`). -/
    | conSingle {c τs vs vgs dt cd} :
        P.lookupCtor c = some (dt, cd) →
        dt.isSingleCtor = true →
        vs.length = cd.argTys.length →
        ValListRel P vs vgs →
        ValRel P (.conVal c τs vs) (.vStruct c (τs.map (translateType P)) vgs)
    /-- Lexical function closure. -/
    | clos {x τ γ body ρT ρG} :
        (∀ y ∈ body.freeVars, y ≠ x → EnvRelAt P ρT ρG y) →
        ValRel P (.clos x τ γ body ρT)
          (.vClosure [(x, translateType P τ)] [translateType P γ] (translateStmt P body) ρG)
    /-- Type-class dictionary value relates to Go dictionary struct `cls[type(targetTy)]`
    whose fields are the superclass dictionaries followed by method closures (`§4.5`). -/
    | dict {instName cls τs subDicts supers methods inst cd superGoVals methodGoVals} :
        P.lookupInstance instName = some inst →
        P.lookupClass cls = some cd →
        inst.clsName = cls →
        supers.map Prod.fst = cd.supers →
        methods.map Prod.fst = cd.methods.map MethodSig.name →
        ValListRel P (supers.map Prod.snd) superGoVals →
        MethodListRel P methods methodGoVals →
        ValRel P (.dictVal instName cls τs subDicts supers methods)
          (.vStruct cls [translateType P (inst.targetTy.subst (inst.tyParams.zip τs))]
            (superGoVals ++ methodGoVals))

  /-- Pointwise value simulation across lists of Thingol and Go values. -/
  inductive ValListRel (P : ThingolProg) : List ThingolVal → List GoVal → Prop where
    /-- Empty lists are related. -/
    | nil : ValListRel P [] []
    /-- Head and tail are related. -/
    | cons {vT vG vsT vsG} :
        ValRel P vT vG →
        ValListRel P vsT vsG →
        ValListRel P (vT :: vsT) (vG :: vsG)

  /-- Pointwise simulation between Thingol instance method entries and Go dictionary closure
  field values. -/
  inductive MethodListRel (P : ThingolProg) :
      List (String × List (String × ThingolTy) × ThingolTy × ThingolTerm × ThingolEnv) →
      List GoVal → Prop where
    /-- Empty method lists are related. -/
    | nil : MethodListRel P [] []
    /-- Method entry relates to its translated Go closure. -/
    | cons {mName params retTy body mEnv ρG restT restG} :
        (∀ y ∈ body.freeVars, y ∉ params.map Prod.fst → EnvRelAt P mEnv ρG y) →
        MethodListRel P restT restG →
        MethodListRel P ((mName, params, retTy, body, mEnv) :: restT)
          (.vClosure (params.map fun p ↦ (p.1, translateType P p.2))
            [translateType P retTy] (translateStmt P body) ρG :: restG)

  /-- Environment relation at a single identifier `y`: either both environments omit `y`, or both
  bind `y` to `ValRel`-related values. -/
  inductive EnvRelAt (P : ThingolProg) : ThingolEnv → GoEnv → String → Prop where
    /-- Neither environment binds `y`. -/
    | none {ρT ρG y} : ρT.lookup y = none → ρG.lookup y = none → EnvRelAt P ρT ρG y
    /-- Both environments bind `y` to `ValRel`-related values. -/
    | some {ρT ρG y vT vG} :
        ρT.lookup y = some vT →
        ρG.lookup y = some vG →
        ValRel P vT vG →
        EnvRelAt P ρT ρG y
end

/-- Environment simulation restricted to a list of variable names `vars`. -/
@[expose]
def EnvRel (P : ThingolProg) (vars : List String) (ρT : ThingolEnv) (ρG : GoEnv) : Prop :=
  ∀ y ∈ vars, EnvRelAt P ρT ρG y

/-- `ValListRel` preserves list lengths. -/
theorem valListRel_length {P : ThingolProg} {vsT : List ThingolVal} {vsG : List GoVal} :
    ValListRel P vsT vsG → vsT.length = vsG.length
  | .nil => rfl
  | .cons _ h2 => by simp [valListRel_length h2]

/-- Helper for `valRel_data_unique` across value lists. -/
private theorem valListRel_data_unique_aux {P : ThingolProg}
    {as : List ThingolVal} {bs : List GoVal}
    (hih : ∀ v ∈ as, ∀ g, ValRel P v g → g = translateDataVal P v) :
    ValListRel P as bs → bs = translateDataVal.translateDataValList P as
  | .nil => rfl
  | .cons h1 h2 => by
      simp only [translateDataVal.translateDataValList]
      rw [hih _ (List.mem_cons_self ..) _ h1,
        valListRel_data_unique_aux (fun w hw ↦ hih w (List.mem_cons_of_mem _ hw)) h2]

/-- Every `ValRel`-related first-order algebraic data value maps uniquely to `translateDataVal`. -/
theorem valRel_data_unique {P : ThingolProg} {vT : ThingolVal} {vG : GoVal}
    (hdata : vT.IsDataVal) (hrel : ValRel P vT vG) :
    vG = translateDataVal P vT := by
  induction hdata generalizing vG with
  | conVal c τs vs _ ih =>
      cases hrel with
      | conMulti hct hmulti _ hvs =>
          simp only [translateDataVal, hct, hmulti, Bool.false_eq_true, ↓reduceIte]
          rw [valListRel_data_unique_aux ih hvs]
      | conSingle hct hsingle _ hvs =>
          simp only [translateDataVal, hct, hsingle, ↓reduceIte]
          rw [valListRel_data_unique_aux ih hvs]

/-- Every `ValRel`-related value satisfies `GoValWellFormed`. -/
theorem valRel_wellFormed {P : ThingolProg} {vT : ThingolVal} {vG : GoVal}
    (h : ValRel P vT vG) : GoValWellFormed P vG :=
  ValRel.rec
    (motive_1 := fun _ vG _ ↦ GoValWellFormed P vG)
    (motive_2 := fun _ vsG _ ↦ ∀ g ∈ vsG, GoValWellFormed P g)
    (motive_3 := fun _ msG _ ↦ ∀ g ∈ msG, GoValWellFormed P g)
    (motive_4 := fun _ _ _ _ ↦ True)
    (fun hct hmulti hlen hvs ih ↦ .vIface hct hmulti ((valListRel_length hvs).symm.trans hlen) ih)
    (fun _ _ _ _ ih ↦ .vStruct ih)
    (fun _ _ ↦ .vClosure)
    (fun _ _ _ _ _ _ _ ihsup ihmeth ↦ .vStruct fun f hf ↦ by
      rcases List.mem_append.mp hf with hs | hm
      · exact ihsup f hs
      · exact ihmeth f hm)
    (fun _ hg ↦ nomatch hg)
    (fun _ _ ih1 ih2 g hg ↦ by
      rcases List.mem_cons.mp hg with rfl | htl
      · exact ih1
      · exact ih2 g htl)
    (fun _ hg ↦ nomatch hg)
    (fun _ _ _ ih2 g hg ↦ by
      rcases List.mem_cons.mp hg with rfl | htl
      · exact .vClosure
      · exact ih2 g htl)
    (fun _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial)
    h

/-! ### Conjunction Guard Evaluation & Section 4.3 Nullary Optimization Equivalence -/

/-- A conjoined list of Go boolean expressions `g₁ && ... && gᵣ` evaluates to `true` iff every
individual guard `gᵢ` evaluates to `true` (`main.tex:588`). -/
theorem conjoinGoExprs_eval_true {G : GoProg} {ρ : GoEnv} :
    ∀ {gs : List GoExpr} {e : GoExpr},
      conjoinGoExprs gs = some e →
      (GoExprEval G ρ e (.vBool true) ↔ ∀ g ∈ gs, GoExprEval G ρ g (.vBool true))
  | [], _, h => by simp [conjoinGoExprs] at h
  | [g], e, h => by
      simp only [conjoinGoExprs, Option.some.injEq] at h
      subst h
      simp
  | g₁ :: g₂ :: rest, e, h => by
      simp only [conjoinGoExprs, Option.map_eq_some_iff] at h
      rcases h with ⟨e', he', rfl⟩
      have ih := conjoinGoExprs_eval_true (G := G) (ρ := ρ) he'
      constructor
      · intro hand g hg
        cases hand with
        | andTrue h1 h2 =>
            rcases List.mem_cons.mp hg with rfl | htl
            · exact h1
            · exact ih.mp h2 g htl
      · intro hall
        exact .andTrue (hall g₁ (List.mem_cons_self ..))
          (ih.mpr fun g hg ↦ hall g (List.mem_cons_of_mem _ hg))

/-- A conjoined list of Go boolean expressions `g₁ && ... && gᵣ` evaluates to `false` whenever
every guard is boolean-valued and at least one guard evaluates to `false` (`main.tex:588`). -/
theorem conjoinGoExprs_eval_false {G : GoProg} {ρ : GoEnv} :
    ∀ {gs : List GoExpr} {e : GoExpr},
      conjoinGoExprs gs = some e →
      (∀ g ∈ gs, ∃ b, GoExprEval G ρ g (.vBool b)) →
      (GoExprEval G ρ e (.vBool false) ↔ ∃ g ∈ gs, GoExprEval G ρ g (.vBool false))
  | [], _, h, _ => by simp [conjoinGoExprs] at h
  | [g], e, h, _ => by
      simp only [conjoinGoExprs, Option.some.injEq] at h
      subst h
      simp
  | g₁ :: g₂ :: rest, e, h, hbool => by
      simp only [conjoinGoExprs, Option.map_eq_some_iff] at h
      rcases h with ⟨e', he', rfl⟩
      have ih := conjoinGoExprs_eval_false (G := G) (ρ := ρ) he'
        (fun g hg ↦ hbool g (List.mem_cons_of_mem _ hg))
      constructor
      · intro hand
        cases hand with
        | andFalse h1 => exact ⟨g₁, List.mem_cons_self .., h1⟩
        | andTrue _ h2 =>
            rcases ih.mp h2 with ⟨g, hg, hf⟩
            exact ⟨g, List.mem_cons_of_mem _ hg, hf⟩
      · rintro ⟨g, hg, hf⟩
        rcases hbool g₁ (List.mem_cons_self ..) with ⟨b1, hb1⟩
        cases b1 with
        | false => exact .andFalse hb1
        | true =>
            rcases List.mem_cons.mp hg with rfl | htl
            · have hcontra := goExprEval_deterministic hb1 hf
              cases hcontra
            · exact .andTrue hb1 (ih.mpr ⟨g, htl, hf⟩)

/-- On any well-formed Go value `v`, evaluating a nullary multi-constructor equality guard
`x == κ[τ̄](c[τ̄]{})` yields `true` iff `v` is an interface value whose dynamic type is `c[τ̄]`
(and `false` for every other interface value or `nil`, even when fields contain closures!). -/
theorem eval_nullaryEqGuard_iff {P : ThingolProg} {ρ : GoEnv} {scrutVar c : String}
    {τs : List ThingolTy} {dt : DatatypeDecl} {cd : CtorDecl} {v : GoVal}
    (hct : P.lookupCtor c = some (dt, cd))
    (hnull : cd.argTys = [])
    (hscrut : ρ.lookup scrutVar = some v)
    (hwf : GoValWellFormed P v)
    (hiface_or_nil : (∃ i iτ s sτ fs, v = .vIface i iτ s sτ fs) ∨ v = .vNil) :
    let goTys := τs.map (translateType P)
    let guard := GoExpr.eq (.var scrutVar) (.typeConv dt.name goTys (.structLit c goTys []))
    (GoExprEval (translateProg P) ρ guard (.vBool true) ↔
      ∃ i iτ, v = .vIface i iτ c goTys []) ∧
    (GoExprEval (translateProg P) ρ guard (.vBool false) ↔
      ∀ i iτ fs, v ≠ .vIface i iτ c goTys fs) := by
  intro goTys guard
  have hrhs : GoExprEval (translateProg P) ρ (.typeConv dt.name goTys (.structLit c goTys []))
      (.vIface dt.name goTys c goTys []) :=
    .typeConvStruct (.structLit .nil)
  constructor
  · constructor
    · intro heval
      dsimp only [guard] at heval
      cases heval with
      | eq h1 h2 heq =>
          have hv1 := goExprEval_deterministic h1 (.var hscrut)
          subst hv1
          have hv2 := goExprEval_deterministic h2 hrhs
          subst hv2
          rcases hiface_or_nil with ⟨i, iτ, s, sτ, fs, rfl⟩ | rfl
          · simp only [GoVal.eqVal_vIface_vIface] at heq
            by_cases hcs : (s == c && sτ == goTys) = true
            · simp only [hcs, ↓reduceIte] at heq
              rcases Bool.and_eq_true_iff.mp hcs with ⟨hsc, hsτ⟩
              have rfl1 : s = c := beq_iff_eq.mp hsc
              have rfl2 : sτ = goTys := beq_iff_eq.mp hsτ
              subst rfl1; subst rfl2
              cases hwf with
              | vIface hct' _ hflen _ =>
                  rw [hct] at hct'; cases hct'
                  rw [hnull] at hflen
                  have hfs : fs = [] := List.eq_nil_of_length_eq_zero hflen
                  subst hfs
                  exact ⟨i, iτ, rfl⟩
            · have hf : (s == c && sτ == goTys) = false := Bool.eq_false_iff.mpr hcs
              simp [hf] at heq
          · simp only [GoVal.eqVal_vNil_vIface, Option.some.injEq, Bool.false_eq_true] at heq
    · rintro ⟨i, iτ, rfl⟩
      refine .eq (.var hscrut) hrhs ?_
      simp [GoVal.eqVal_vIface_vIface, GoVal.eqVal.eqValList]
  · constructor
    · intro heval i iτ fs hv
      subst hv
      dsimp only [guard] at heval
      cases heval with
      | eq h1 h2 heq =>
          have hv1 := goExprEval_deterministic h1 (.var hscrut)
          subst hv1
          have hv2 := goExprEval_deterministic h2 hrhs
          subst hv2
          cases hwf with
          | vIface hct' _ hflen _ =>
              rw [hct] at hct'; cases hct'
              rw [hnull] at hflen
              have hfs : fs = [] := List.eq_nil_of_length_eq_zero hflen
              subst hfs
              simp [GoVal.eqVal_vIface_vIface, GoVal.eqVal.eqValList] at heq
    · intro hne
      refine .eq (.var hscrut) hrhs ?_
      rcases hiface_or_nil with ⟨i, iτ, s, sτ, fs, rfl⟩ | rfl
      · simp only [GoVal.eqVal_vIface_vIface]
        have hfalse : (s == c && sτ == goTys) = false := by
          cases h : (s == c && sτ == goTys) with
          | false => rfl
          | true =>
              rcases Bool.and_eq_true_iff.mp h with ⟨hsc, hsτ⟩
              have rfl1 : s = c := beq_iff_eq.mp hsc
              have rfl2 : sτ = goTys := beq_iff_eq.mp hsτ
              subst rfl1; subst rfl2
              exact False.elim (hne i iτ fs rfl)
        simp [hfalse]
      · exact GoVal.eqVal_vNil_vIface ..

/-- **Section 4.3 Nullary Pattern Optimization Equivalence (`main.tex:584-589`)**:
On any well-formed Go interface value (or `nil`) bound to `scrutVar`, replacing a nullary
multi-constructor pattern's type assertion `q, m := x.(c[τ̄]); if (m) { cont }` with the
equality check `if (x == κ[τ̄](c[τ̄]{})) { cont }` produces the exact same statement outcome
whenever `cont` does not depend on the discarded temporary variables `q, m`. -/
theorem nullary_pat_opt_equiv {P : ThingolProg} {ρ : GoEnv} {base nextIdx : ℕ}
    {scrutVar c : String} {τs : List ThingolTy} {dt : DatatypeDecl} {cd : CtorDecl}
    {v : GoVal} {bodyCont : GoStmt}
    (hct : P.lookupCtor c = some (dt, cd))
    (hmulti : dt.isSingleCtor = false)
    (hnull : cd.argTys = [])
    (hscrut : ρ.lookup scrutVar = some v)
    (hwf : GoValWellFormed P v)
    (hiface_or_nil : (∃ i iτ s sτ fs, v = .vIface i iτ s sτ fs) ∨ v = .vNil)
    (hcont_indep : ∀ (v1 v2 : GoVal) (out : GoOutcome),
      GoStmtEval (translateProg P)
        (goBindVar (freshVar base (nextIdx + 1)) v2 (goBindVar (freshVar base nextIdx) v1 ρ))
        bodyCont out ↔
      GoStmtEval (translateProg P) ρ bodyCont out)
    (out : GoOutcome) :
    GoStmtEval (translateProg P) ρ
      (translatePatOpt P base nextIdx scrutVar (.pcon c τs []) bodyCont).1 out ↔
    GoStmtEval (translateProg P) ρ
      (translatePat P base nextIdx scrutVar (.pcon c τs []) bodyCont).1 out := by
  have hsingle : P.isSingleCtor c = false := by
    rw [ThingolProg.isSingleCtor_of_lookupCtor hct, hmulti]
  have hguard : nullaryEqGuard P scrutVar (.pcon c τs []) =
      some (.eq (.var scrutVar)
        (.typeConv dt.name (τs.map (translateType P))
          (.structLit c (τs.map (translateType P)) []))) :=
    nullaryEqGuard_pcon_nil_multi hct hmulti
  have hopt_eq : (translatePatOpt P base nextIdx scrutVar (.pcon c τs []) bodyCont).1 =
      .ifSeq (.eq (.var scrutVar)
        (.typeConv dt.name (τs.map (translateType P))
          (.structLit c (τs.map (translateType P)) []))) bodyCont .skip := by
    conv_lhs => unfold translatePatOpt
    simp [hguard]
  have hunopt_eq : (translatePat P base nextIdx scrutVar (.pcon c τs []) bodyCont).1 =
      .typeAssert (freshVar base nextIdx) (freshVar base (nextIdx + 1)) (.var scrutVar)
        c (τs.map (translateType P))
        (.ifSeq (.var (freshVar base (nextIdx + 1))) bodyCont .skip) := by
    conv_lhs => unfold translatePat
    simp [hsingle]
  rw [hopt_eq, hunopt_eq]
  obtain ⟨htrue, hfalse⟩ := eval_nullaryEqGuard_iff hct hnull hscrut hwf hiface_or_nil
  have hm_ne_blank : freshVar base (nextIdx + 1) ≠ "_" := by
    intro h
    have h1 : ("_").length = 1 := rfl
    have h2 := length_freshVar base (nextIdx + 1)
    rw [h, h1] at h2
    omega
  constructor
  · intro h
    cases h with
    | ifSeqTrueRet hc hb =>
        rcases htrue.mp hc with ⟨i, iτ, rfl⟩
        refine .typeAssertMatch (.var hscrut) ?_
        refine .ifSeqTrueRet (.var ?_) ((hcont_indep _ _ _).mpr hb)
        rw [lookup_goBindVar]; simp [hm_ne_blank]
    | ifSeqTruePanic hc hb =>
        rcases htrue.mp hc with ⟨i, iτ, rfl⟩
        refine .typeAssertMatch (.var hscrut) ?_
        refine .ifSeqTruePanic (.var ?_) ((hcont_indep _ _ _).mpr hb)
        rw [lookup_goBindVar]; simp [hm_ne_blank]
    | ifSeqTrueFall hc hb hsk =>
        cases hsk
        rcases htrue.mp hc with ⟨i, iτ, rfl⟩
        refine .typeAssertMatch (.var hscrut) ?_
        refine .ifSeqTrueFall (.var ?_) ((hcont_indep _ _ _).mpr hb) .skip
        rw [lookup_goBindVar]; simp [hm_ne_blank]
    | ifSeqFalse hc hsk =>
        cases hsk
        have hne := hfalse.mp hc
        refine .typeAssertFail (.var hscrut) hne ?_
        refine .ifSeqFalse (.var ?_) .skip
        rw [lookup_goBindVar]; simp [hm_ne_blank]
  · intro h
    cases h with
    | typeAssertMatch hs hif =>
        have hvEq := goExprEval_deterministic hs (.var hscrut)
        subst hvEq
        cases hwf with
        | vIface hct' _ hflen _ =>
            rw [hct] at hct'; cases hct'
            rw [hnull] at hflen
            have hfs : _ = [] := List.eq_nil_of_length_eq_zero hflen
            subst hfs
            have hgc := htrue.mpr ⟨_, _, rfl⟩
            have hm_true : (goBindVar (freshVar base (nextIdx + 1)) (.vBool true)
                (goBindVar (freshVar base nextIdx)
                  (.vStruct c (τs.map (translateType P)) []) ρ)).lookup
                (freshVar base (nextIdx + 1)) = some (.vBool true) := by
              rw [lookup_goBindVar]; simp [hm_ne_blank]
            cases hif with
            | ifSeqTrueRet _ hb => exact .ifSeqTrueRet hgc ((hcont_indep _ _ _).mp hb)
            | ifSeqTruePanic _ hb => exact .ifSeqTruePanic hgc ((hcont_indep _ _ _).mp hb)
            | ifSeqTrueFall _ hb hsk =>
                cases hsk
                exact .ifSeqTrueFall hgc ((hcont_indep _ _ _).mp hb) .skip
            | ifSeqFalse hm _ =>
                have hc := goExprEval_deterministic hm (.var hm_true)
                cases hc
    | typeAssertFail hs hne hif =>
        have hvEq := goExprEval_deterministic hs (.var hscrut)
        subst hvEq
        have hgc := hfalse.mpr hne
        have hm_false : (goBindVar (freshVar base (nextIdx + 1)) (.vBool false)
            (goBindVar (freshVar base nextIdx) .vNil ρ)).lookup
            (freshVar base (nextIdx + 1)) = some (.vBool false) := by
          rw [lookup_goBindVar]; simp [hm_ne_blank]
        cases hif with
        | ifSeqFalse _ hsk =>
            cases hsk
            exact .ifSeqFalse hgc .skip
        | ifSeqTrueRet hm _ | ifSeqTruePanic hm _ | ifSeqTrueFall hm _ _ =>
            have hc := goExprEval_deterministic hm (.var hm_false)
            cases hc

end

end Papers.arxiv_2310_02704
