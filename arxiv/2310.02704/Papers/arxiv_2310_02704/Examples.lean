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

public import Papers.arxiv_2310_02704.Soundness

/-!
# Worked Paper Examples, Non-Vacuity Witnesses, and Formalization-Note Counterexamples

Formalizes the concrete running examples from Terru Stübinger and Lars Hupel, *Extending
Isabelle/HOL's Code Generator with support for the Go programming language* (`arXiv:2310.02704`),
together with unconditional non-vacuity witnesses for all major predicates and standard-Lean-axiom
counterexamples for the three subtle edge cases in the source presentation:

1. **Figure 1 & Sections 4.2–4.5 (`fig1Prog`, `main.tex:134-158, 595-676, 705-748`)**:
   - Multi-constructor datatypes (`Nat`, `List`, `Option`), single-constructor datatype (`Pair`),
     type classes (`Semigroup`, `Monoid ⊆ Semigroup`), ground instances (`Nat_semigroup`,
     `Nat_monoid`), constrained polymorphic instance (`Pair_semigroup`), recursive multi-clause
     functions (`natAdd`, `fold`, `sum`, `hd2`, `hd2'`), and nullary constant (`twoConst`).
   - Proves `fig1Prog_wellFormed : WellFormedProg fig1Prog` and `fig1Prog_instancesSaturated`
     (unconditional joint non-vacuity witness on intended-domain programs).
   - Verifies end-to-end Thingol vs. translated Go operational agreement (`ValRel`) on `hd2`,
     `hd2'`, `sum` (with `Monoid ⊆ Semigroup` dictionary projection), `Pair_semigroup` (constrained
     polymorphic dictionary construction), and `twoConst`.
2. **Appendix B Red-Black Tree `baliL` (`rbtProg`, `main.tex:939-1263`)**:
   - `Color`, `Tree`, single-constructor `Prod` (omitting Go interface), and `baliL`.
   - Proves `rbtProg_wellFormed`, `rbt_prod_no_interface`, strict nesting-depth reduction of the
     nullary-pattern optimization on `Node(Leaf, va, Leaf)` (`ifDepth` drops from `3` to `2`,
     `main.tex:588, 996, 1157`), and end-to-end Thingol vs. translated Go agreement on left-left
     double-red, left-right double-red, and balanced trees.
3. **Formalization-Note Counterexamples (strictly standard Lean axioms)**:
   - `destructor_scrutinee_illtyped` (`main.tex:553, 564` vs. `600`): calling `Cons_dest(t)` on
     interface-typed `t : List[Nat]` fails `GoMultiCallWellTyped`, whereas `Cons_dest(q)` on
     struct-typed `q : Cons[Nat]` succeeds.
   - `nested_if_else_counterexample` (`main.tex:327-334` vs. `598-615`): rewriting `if (m) { s₁ };
     s₂` as `if (m) { s₁ } else { s₂ }` when `s₁` can fall through breaks `Hd2([1, 2])`.
   - `nested_inner_panic_counterexample` (`main.tex:535, 567` vs. `598-615`): emitting an inner
     `panic("Match failed")` inside clause 2 aborts `Hd2([1, 2])` instead of falling through to
     clause 3.

## Main definitions

- `fig1Prog`: Figure 1 & §4.2–4.5 Thingol program.
- `rbtProg`: Appendix B Red-Black Tree `baliL` Thingol program.

## Main results

- `fig1Prog_wellFormed`, `fig1Prog_instancesSaturated`, `rbtProg_wellFormed`: unconditional
  intended-domain non-vacuity witnesses.
- `fig1_hd2_eval_agree`, `fig1_hd2'_eval_agree`, `fig1_sum_eval_agree`,
  `fig1_pair_semigroup_agree`, `fig1_twoConst_eval_agree`: end-to-end Thingol/Go agreement.
- `rbt_prod_no_interface`, `rbt_nullary_opt_depth_reduction`, `rbt_baliL_eval_agree`: Appendix B
  structural, optimization, and operational theorems.
- `destructor_scrutinee_illtyped`, `nested_if_else_counterexample`,
  `nested_inner_panic_counterexample`: standard-Lean-axiom source-note witnesses.
-/

namespace Papers.arxiv_2310_02704

public section

/-! ### Part 1: Figure 1 & Sections 4.2–4.5 Running Program (`main.tex:134-158, 658-748`) -/

/-- Helper: Thingol type `Nat`. -/
@[expose] def tyNat : ThingolTy := .tcon "Nat" []
/-- Helper: Thingol type `List τ`. -/
@[expose] def tyList (τ : ThingolTy) : ThingolTy := .tcon "List" [τ]
/-- Helper: Thingol type `Option τ`. -/
@[expose] def tyOption (τ : ThingolTy) : ThingolTy := .tcon "Option" [τ]
/-- Helper: Thingol type `Pair τ₁ τ₂`. -/
@[expose] def tyPair (τ₁ τ₂ : ThingolTy) : ThingolTy := .tcon "Pair" [τ₁, τ₂]

/-- Helper: Thingol unary Peano natural numeral term (`0 ↦ Zero`, `n+1 ↦ Suc n`). -/
@[expose] def thNatTerm : ℕ → ThingolTerm
  | 0 => .con "Zero" []
  | n + 1 => .app (.con "Suc" []) (thNatTerm n)

/-- Helper: Thingol unary Peano natural runtime value. -/
@[expose] def thNatVal : ℕ → ThingolVal
  | 0 => .conVal "Zero" [] []
  | n + 1 => .conVal "Suc" [] [thNatVal n]

/-- Helper: Thingol list term of type `List τ`. -/
@[expose] def thListTerm (τ : ThingolTy) : List ThingolTerm → ThingolTerm
  | [] => .con "Nil" [τ]
  | x :: xs => .app (.app (.con "Cons" [τ]) x) (thListTerm τ xs)

/-- Helper: Thingol list runtime value of type `List τ`. -/
@[expose] def thListVal (τ : ThingolTy) : List ThingolVal → ThingolVal
  | [] => .conVal "Nil" [τ] []
  | v :: vs => .conVal "Cons" [τ] [v, thListVal τ vs]

/-- Helper: Go unary Peano natural runtime value. -/
@[expose] def goNatVal : ℕ → GoVal
  | 0 => .vIface "Nat" [] "Zero" [] []
  | n + 1 => .vIface "Nat" [] "Suc" [] [goNatVal n]

/-- Helper: Go unary Peano natural expression. -/
@[expose] def goNatExpr : ℕ → GoExpr
  | 0 => .typeConv "Nat" [] (.structLit "Zero" [] [])
  | n + 1 => .typeConv "Nat" [] (.structLit "Suc" [] [goNatExpr n])

/-- Helper: Go list expression of element type `τG`. -/
@[expose] def goListExpr (τG : GoTy) : List GoExpr → GoExpr
  | [] => .typeConv "List" [τG] (.structLit "Nil" [τG] [])
  | x :: xs => .typeConv "List" [τG] (.structLit "Cons" [τG] [x, goListExpr τG xs])

/-- The complete Figure 1 & Sections 4.2–4.5 Thingol program (`main.tex:134-158, 658-748`),
combining multi-constructor datatypes (`Nat`, `List`, `Option`), single-constructor `Pair`,
type classes (`Semigroup`, `Monoid ⊆ Semigroup`), ground instances (`Nat_semigroup`, `Nat_monoid`),
constrained polymorphic instance (`Pair_semigroup`), multi-clause functions (`natAdd`, `fold`,
`sum`, `hd2`, `hd2'`), and nullary top-level constant (`twoConst`). -/
@[expose]
def fig1Prog : ThingolProg :=
  { datatypes :=
      [{ name := "Nat", tyParams := []
         ctors := [{ name := "Zero", argTys := [] },
                   { name := "Suc", argTys := [tyNat] }] },
       { name := "List", tyParams := ["a"]
         ctors := [{ name := "Nil", argTys := [] },
                   { name := "Cons", argTys := [.tvar "a", tyList (.tvar "a")] }] },
       { name := "Option", tyParams := ["a"]
         ctors := [{ name := "None", argTys := [] },
                   { name := "Some", argTys := [.tvar "a"] }] },
       { name := "Pair", tyParams := ["a", "b"]
         ctors := [{ name := "MkPair", argTys := [.tvar "a", .tvar "b"] }] }]
    classes :=
      [{ name := "Semigroup", tyParam := "a", supers := []
         methods := [{ name := "plus"
                       ty := .arrow (.tvar "a") (.arrow (.tvar "a") (.tvar "a"))
                       arity := 2 }] },
       { name := "Monoid", tyParam := "a", supers := ["Semigroup"]
         methods := [{ name := "zero", ty := .tvar "a", arity := 0 }] }]
    instances :=
      [{ instName := "Nat_semigroup", tyParams := [], dictParams := []
         clsName := "Semigroup", targetTy := tyNat, superDicts := []
         methods :=
           [{ name := "plus", params := [("x", tyNat), ("y", tyNat)], retTy := tyNat
              body := .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y") }] },
       { instName := "Nat_monoid", tyParams := [], dictParams := []
         clsName := "Monoid", targetTy := tyNat
         superDicts := [("Semigroup", .dInst "Nat_semigroup" [] [])]
         methods :=
           [{ name := "zero", params := [], retTy := tyNat
              body := .con "Zero" [] }] },
       { instName := "Pair_semigroup", tyParams := ["a", "b"]
         dictParams := [("da", "Semigroup", "a"), ("db", "Semigroup", "b")]
         clsName := "Semigroup", targetTy := tyPair (.tvar "a") (.tvar "b"), superDicts := []
         methods :=
           [{ name := "plus"
              params := [("p", tyPair (.tvar "a") (.tvar "b")),
                         ("q", tyPair (.tvar "a") (.tvar "b"))]
              retTy := tyPair (.tvar "a") (.tvar "b")
              body :=
                .case_ (.var "p") (tyPair (.tvar "a") (.tvar "b"))
                  (tyPair (.tvar "a") (.tvar "b"))
                  [(.pcon "MkPair" [.tvar "a", .tvar "b"] [.pvar "x1", .pvar "y1"],
                    .case_ (.var "q") (tyPair (.tvar "a") (.tvar "b"))
                      (tyPair (.tvar "a") (.tvar "b"))
                      [(.pcon "MkPair" [.tvar "a", .tvar "b"] [.pvar "x2", .pvar "y2"],
                        .app (.app (.con "MkPair" [.tvar "a", .tvar "b"])
                          (.app (.app (.classOp "Semigroup" "plus" (.dVar "da"))
                            (.var "x1")) (.var "x2")))
                          (.app (.app (.classOp "Semigroup" "plus" (.dVar "db"))
                            (.var "y1")) (.var "y2")))])] }] }]
    funs :=
      [{ name := "natAdd", tyParams := [], dictParams := []
         paramTys := [tyNat, tyNat], retTy := tyNat
         clauses :=
           [{ pats := [.pvar "x", .pcon "Zero" [] []], rhs := .var "x" },
            { pats := [.pcon "Zero" [] [], .pvar "y"], rhs := .var "y" },
            { pats := [.pcon "Suc" [] [.pvar "x"], .pvar "y"]
              rhs := .app (.con "Suc" [])
                (.app (.app (.const "natAdd" [] []) (.var "x")) (.var "y")) }] },
       { name := "twoConst", tyParams := [], dictParams := []
         paramTys := [], retTy := tyNat
         clauses := [{ pats := [], rhs := thNatTerm 2 }] },
       { name := "fold", tyParams := ["a", "b"], dictParams := []
         paramTys := [.arrow (.tvar "a") (.arrow (.tvar "b") (.tvar "b")),
                      tyList (.tvar "a"), .tvar "b"]
         retTy := .tvar "b"
         clauses :=
           [{ pats := [.pvar "f", .pcon "Nil" [.tvar "a"] [], .pvar "acc"]
              rhs := .var "acc" },
            { pats := [.pvar "f", .pcon "Cons" [.tvar "a"] [.pvar "x", .pvar "xs"], .pvar "acc"]
              rhs := .app (.app (.app (.const "fold" [.tvar "a", .tvar "b"] []) (.var "f"))
                (.var "xs")) (.app (.app (.var "f") (.var "x")) (.var "acc")) }] },
       { name := "sum", tyParams := ["a"], dictParams := [("dm", "Monoid", "a")]
         paramTys := [tyList (.tvar "a")], retTy := .tvar "a"
         clauses :=
           [{ pats := [.pvar "xs"]
              rhs := .app (.app (.app (.const "fold" [.tvar "a", .tvar "a"] [])
                (.lam "u" (.tvar "a") (.arrow (.tvar "a") (.tvar "a"))
                  (.lam "v" (.tvar "a") (.tvar "a")
                    (.app (.app (.classOp "Semigroup" "plus"
                      (.dSuper "Monoid" "Semigroup" (.dVar "dm"))) (.var "u")) (.var "v")))))
                (.var "xs"))
                (.classOp "Monoid" "zero" (.dVar "dm")) }] },
       { name := "hd2", tyParams := ["a"], dictParams := []
         paramTys := [tyList (.tvar "a")], retTy := tyOption (.tvar "a")
         clauses :=
           [{ pats := [.pvar "xs"]
              rhs := .case_ (.var "xs") (tyList (.tvar "a")) (tyOption (.tvar "a"))
                [(.pcon "Nil" [.tvar "a"] [], .con "None" [.tvar "a"]),
                 (.pcon "Cons" [.tvar "a"] [.pvar "x", .pcon "Nil" [.tvar "a"] []],
                  .con "None" [.tvar "a"]),
                 (.pcon "Cons" [.tvar "a"]
                    [.pvar "x", .pcon "Cons" [.tvar "a"] [.pvar "y", .pvar "zs"]],
                  .app (.con "Some" [.tvar "a"]) (.var "y"))] }] },
       { name := "hd2'", tyParams := ["a"], dictParams := []
         paramTys := [tyList (.tvar "a")], retTy := tyOption (.tvar "a")
         clauses :=
           [{ pats := [.pcon "Nil" [.tvar "a"] []], rhs := .con "None" [.tvar "a"] },
            { pats := [.pcon "Cons" [.tvar "a"] [.pvar "x", .pcon "Nil" [.tvar "a"] []]]
              rhs := .con "None" [.tvar "a"] },
            { pats := [.pcon "Cons" [.tvar "a"]
                [.pvar "x", .pcon "Cons" [.tvar "a"] [.pvar "y", .pvar "zs"]]]
              rhs := .app (.con "Some" [.tvar "a"]) (.var "y") }] }] }

/-- **Unconditional Joint Non-Vacuity Witness**: `fig1Prog` satisfies `WellFormedProg`, covering
multi-constructor datatypes, single-constructor datatypes, type classes with superclasses,
ground and constrained polymorphic instances, multi-clause functions, and nullary constants. -/
theorem fig1Prog_wellFormed : WellFormedProg fig1Prog := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro cd hcd
    simp only [fig1Prog, List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl <;> decide
  · intro inst hinst
    simp only [fig1Prog, List.mem_cons, List.not_mem_nil, or_false] at hinst
    let semiCls : ClassDecl :=
      { name := "Semigroup", tyParam := "a", supers := []
        methods := [{ name := "plus"
                      ty := .arrow (.tvar "a") (.arrow (.tvar "a") (.tvar "a"))
                      arity := 2 }] }
    let monCls : ClassDecl :=
      { name := "Monoid", tyParam := "a", supers := ["Semigroup"]
        methods := [{ name := "zero", ty := .tvar "a", arity := 0 }] }
    rcases hinst with rfl | rfl | rfl
    · refine ⟨semiCls, rfl, rfl, rfl, by decide, by decide, ?_⟩
      intro mi hmi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
      subst hmi
      exact ⟨by decide, by decide, _, rfl, rfl⟩
    · refine ⟨monCls, rfl, rfl, rfl, by decide, by decide, ?_⟩
      intro mi hmi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
      subst hmi
      exact ⟨by decide, by decide, _, rfl, rfl⟩
    · refine ⟨semiCls, rfl, rfl, rfl, by decide, by decide, ?_⟩
      intro mi hmi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
      subst hmi
      exact ⟨by decide, by decide, _, rfl, rfl⟩
  · intro fd hfd
    simp only [fig1Prog, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl <;> exact ⟨rfl, by simp⟩
    · refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl; exact ⟨rfl, by simp⟩
    · refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl <;> exact ⟨rfl, by simp⟩
    · refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl; exact ⟨rfl, by simp⟩
    · refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl; exact ⟨rfl, by simp⟩
    · refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl <;> exact ⟨rfl, by simp⟩

/-- Every instance in `fig1Prog` is either ground or has `SaturatedBody` method bodies,
jointly witnessing all hypotheses of `translateDict_sound` on ground and constrained instances. -/
theorem fig1Prog_instancesSaturated :
    ∀ inst ∈ fig1Prog.instances,
      inst.tyParams = [] ∨ ∀ mi ∈ inst.methods, SaturatedBody fig1Prog mi.body := by
  intro inst hinst
  simp only [fig1Prog, List.mem_cons, List.not_mem_nil, or_false] at hinst
  rcases hinst with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · right
    intro mi hmi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
    subst hmi
    refine .case_ (.var "p") fun br hbr ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    refine .case_ (.var "q") fun br2 hbr2 ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr2
    subst hbr2
    refine .conApp (c := "MkPair") (τs := [.tvar "a", .tvar "b"])
      (args := [.app (.app (.classOp "Semigroup" "plus" (.dVar "da")) (.var "x1")) (.var "x2"),
                .app (.app (.classOp "Semigroup" "plus" (.dVar "db")) (.var "y1")) (.var "y2")])
      rfl ?_ ?_
    · intro dt cd hct
      have hct' : fig1Prog.lookupCtor "MkPair" =
          some ({ name := "Pair", tyParams := ["a", "b"],
                  ctors := [{ name := "MkPair", argTys := [.tvar "a", .tvar "b"] }] },
                { name := "MkPair", argTys := [.tvar "a", .tvar "b"] }) := rfl
      rw [hct'] at hct; cases hct; decide
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · refine .classOpApp (cls := "Semigroup") (m := "plus") (d := .dVar "da")
          (args := [.var "x1", .var "x2"]) rfl ?_ ?_
        · intro ms hms
          have hms' : fig1Prog.lookupMethodSig "Semigroup" "plus" =
              some { name := "plus",
                     ty := .arrow (.tvar "a") (.arrow (.tvar "a") (.tvar "a")), arity := 2 } := rfl
          rw [hms'] at hms; cases hms; decide
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact .var _
      · refine .classOpApp (cls := "Semigroup") (m := "plus") (d := .dVar "db")
          (args := [.var "y1", .var "y2"]) rfl ?_ ?_
        · intro ms hms
          have hms' : fig1Prog.lookupMethodSig "Semigroup" "plus" =
              some { name := "plus",
                     ty := .arrow (.tvar "a") (.arrow (.tvar "a") (.tvar "a")), arity := 2 } := rfl
          rw [hms'] at hms; cases hms; decide
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact .var _

/-- Helper: `ValRel` lifts every Peano natural `thNatVal n` to `goNatVal n` in `fig1Prog`. -/
theorem valRel_fig1_nat : ∀ n : ℕ, ValRel fig1Prog (thNatVal n) (goNatVal n)
  | 0 => .conMulti (dt := { name := "Nat", tyParams := [],
                             ctors := [{ name := "Zero", argTys := [] },
                                       { name := "Suc", argTys := [tyNat] }] })
      (cd := { name := "Zero", argTys := [] }) rfl rfl rfl .nil
  | n + 1 => .conMulti (dt := { name := "Nat", tyParams := [],
                                 ctors := [{ name := "Zero", argTys := [] },
                                           { name := "Suc", argTys := [tyNat] }] })
      (cd := { name := "Suc", argTys := [tyNat] }) rfl rfl rfl
      (.cons (valRel_fig1_nat n) .nil)

/-- **Figure 1 `twoConst` End-to-End Agreement (`§4.4, main.tex:666-676`)**:
Both Thingol evaluation (`ThingolEval`) and translated Go evaluation (`GoExprEval`) of
`twoConst` produce `ValRel`-related representations of `Suc (Suc Zero)`. -/
theorem fig1_twoConst_eval_agree :
    ThingolEval fig1Prog [] (.const "twoConst" [] []) (thNatVal 2) ∧
    GoExprEval (translateProg fig1Prog) []
      (translateExpr fig1Prog (.const "twoConst" [] [])) (goNatVal 2) ∧
    ValRel fig1Prog (thNatVal 2) (goNatVal 2) := by
  have hT : ThingolEval fig1Prog [] (.const "twoConst" [] []) (thNatVal 2) :=
    evalThingolFuel_sound (fuel := 15) rfl
  have hG : GoExprEval (translateProg fig1Prog) []
      (translateExpr fig1Prog (.const "twoConst" [] [])) (goNatVal 2) := by
    have hfun : fig1Prog.lookupFun "twoConst" =
        some { name := "twoConst", tyParams := [], dictParams := [],
               paramTys := [], retTy := tyNat,
               clauses := [{ pats := [], rhs := thNatTerm 2 }] } := rfl
    have htr_z : translateExpr fig1Prog (.con "Zero" []) = goNatExpr 0 := by
      have hct : fig1Prog.lookupCtor "Zero" =
          some ({ name := "Nat", tyParams := [],
                  ctors := [{ name := "Zero", argTys := [] },
                            { name := "Suc", argTys := [tyNat] }] },
                { name := "Zero", argTys := [] }) := rfl
      conv_lhs => unfold translateExpr
      simp [hct, translateExprList, goNatExpr]
    have htr_suc : ∀ t, translateExpr fig1Prog (.app (.con "Suc" []) t) =
        .typeConv "Nat" [] (.structLit "Suc" [] [translateExpr fig1Prog t]) := by
      intro t
      have hct : fig1Prog.lookupCtor "Suc" =
          some ({ name := "Nat", tyParams := [],
                  ctors := [{ name := "Zero", argTys := [] },
                            { name := "Suc", argTys := [tyNat] }] },
                { name := "Suc", argTys := [tyNat] }) := rfl
      conv_lhs => unfold translateExpr
      simp [hct, translateExprList]
    have hstmt2 : translateStmt fig1Prog (thNatTerm 2) = .ret [goNatExpr 2] := by
      conv_lhs => unfold translateStmt
      simp only [thNatTerm, htr_suc, htr_z, goNatExpr]
    apply translateConst_nullary_sound fig1Prog_wellFormed hfun rfl rfl .nil rfl
    dsimp only
    simp only [hstmt2, List.map_nil, List.zip_nil_left, goStmt_substTy_nil]
    exact .ret (.cons (.typeConvStruct (.structLit
      (.cons (.typeConvStruct (.structLit
        (.cons (.typeConvStruct (.structLit .nil)) .nil))) .nil))) .nil)
  exact ⟨hT, hG, valRel_fig1_nat 2⟩

/-- **Figure 1 `hd2` and `hd2'` Semantic Equivalence in Thingol (`§4.4, main.tex:137-140, 658`)**:
Across empty, singleton, 2-element, and 3-element `Nat` lists, `hd2` and multi-clause `hd2'`
produce identical `Option Nat` results under `ThingolEval`. -/
theorem fig1_hd2_equiv_hd2'_samples :
    let l0 := thListTerm tyNat []
    let l1 := thListTerm tyNat [thNatTerm 1]
    let l2 := thListTerm tyNat [thNatTerm 1, thNatTerm 2]
    let l3 := thListTerm tyNat [thNatTerm 1, thNatTerm 2, thNatTerm 3]
    let vNone := ThingolVal.conVal "None" [tyNat] []
    let vSome2 := ThingolVal.conVal "Some" [tyNat] [thNatVal 2]
    (ThingolEval fig1Prog [] (.app (.const "hd2" [tyNat] []) l0) vNone ∧
     ThingolEval fig1Prog [] (.app (.const "hd2'" [tyNat] []) l0) vNone) ∧
    (ThingolEval fig1Prog [] (.app (.const "hd2" [tyNat] []) l1) vNone ∧
     ThingolEval fig1Prog [] (.app (.const "hd2'" [tyNat] []) l1) vNone) ∧
    (ThingolEval fig1Prog [] (.app (.const "hd2" [tyNat] []) l2) vSome2 ∧
     ThingolEval fig1Prog [] (.app (.const "hd2'" [tyNat] []) l2) vSome2) ∧
    (ThingolEval fig1Prog [] (.app (.const "hd2" [tyNat] []) l3) vSome2 ∧
     ThingolEval fig1Prog [] (.app (.const "hd2'" [tyNat] []) l3) vSome2) := by
  refine ⟨⟨evalThingolFuel_sound (fuel := 25) rfl, evalThingolFuel_sound (fuel := 25) rfl⟩,
          ⟨evalThingolFuel_sound (fuel := 25) rfl, evalThingolFuel_sound (fuel := 25) rfl⟩,
          ⟨evalThingolFuel_sound (fuel := 25) rfl, evalThingolFuel_sound (fuel := 25) rfl⟩,
          ⟨evalThingolFuel_sound (fuel := 25) rfl, evalThingolFuel_sound (fuel := 25) rfl⟩⟩

/-- **Figure 1 `sum` End-to-End Evaluation in Thingol + Dictionary Soundness in Go (`§4.5,
main.tex:156-158, 734-748`)**:
1. `sum[Nat](Nat_monoid) [1, 2, 3]` evaluates to `6` in Thingol (`ThingolEval`).
2. Translating `Nat_monoid` and its superclass projection `dSuper Monoid Semigroup Nat_monoid`
   produces `ValRel`-related Go dictionary structs in `translateProg fig1Prog`
   (by `translateDict_sound`), and projecting `.plus` yields the Go method closure
   (by `translateClassOp_fieldSel_sound`). -/
theorem fig1_sum_and_dict_sound :
    ThingolEval fig1Prog []
      (.app (.const "sum" [tyNat] [.dInst "Nat_monoid" [] []])
        (thListTerm tyNat [thNatTerm 1, thNatTerm 2, thNatTerm 3]))
      (thNatVal 6) ∧
    (∃ dMonG dSemiG,
      GoExprEval (translateProg fig1Prog) []
        (translateDictExpr fig1Prog (.dInst "Nat_monoid" [] [])) dMonG ∧
      GoExprEval (translateProg fig1Prog) []
        (translateDictExpr fig1Prog (.dSuper "Monoid" "Semigroup" (.dInst "Nat_monoid" [] [])))
        dSemiG ∧
      ∃ ρClo, GoExprEval (translateProg fig1Prog) []
        (.fieldSel (translateDictExpr fig1Prog
          (.dSuper "Monoid" "Semigroup" (.dInst "Nat_monoid" [] []))) "plus")
        (.vClosure [("x", .tiface "Nat" []), ("y", .tiface "Nat" [])] [.tiface "Nat" []]
          (translateStmt fig1Prog
            (.app (.app (.const "natAdd" [] []) (.var "x")) (.var "y"))) ρClo)) := by
  have hSum : ThingolEval fig1Prog []
      (.app (.const "sum" [tyNat] [.dInst "Nat_monoid" [] []])
        (thListTerm tyNat [thNatTerm 1, thNatTerm 2, thNatTerm 3]))
      (thNatVal 6) :=
    evalThingolFuel_sound (fuel := 60) rfl
  let natSemiInst : InstanceDecl :=
    { instName := "Nat_semigroup", tyParams := [], dictParams := []
      clsName := "Semigroup", targetTy := tyNat, superDicts := []
      methods := [{ name := "plus", params := [("x", tyNat), ("y", tyNat)], retTy := tyNat
                    body := .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y") }] }
  let natMonInst : InstanceDecl :=
    { instName := "Nat_monoid", tyParams := [], dictParams := []
      clsName := "Monoid", targetTy := tyNat
      superDicts := [("Semigroup", .dInst "Nat_semigroup" [] [])]
      methods := [{ name := "zero", params := [], retTy := tyNat, body := .con "Zero" [] }] }
  have hNatSemi : DictEval fig1Prog [] (.dInst "Nat_semigroup" [] [])
      (.dictVal "Nat_semigroup" "Semigroup" [] [] []
        [("plus", [("x", tyNat), ("y", tyNat)], tyNat,
          .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y"), [])]) :=
    .dInst (inst := natSemiInst) rfl .nil rfl .nil
  have hDictMon : DictEval fig1Prog [] (.dInst "Nat_monoid" [] [])
      (.dictVal "Nat_monoid" "Monoid" [] []
        [("Semigroup", .dictVal "Nat_semigroup" "Semigroup" [] [] []
          [("plus", [("x", tyNat), ("y", tyNat)], tyNat,
            .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y"), [])])]
        [("zero", [], tyNat, .con "Zero" [], [])]) :=
    .dInst (inst := natMonInst) rfl .nil rfl (.cons hNatSemi .nil)
  have hDictSup : DictEval fig1Prog []
      (.dSuper "Monoid" "Semigroup" (.dInst "Nat_monoid" [] []))
      (.dictVal "Nat_semigroup" "Semigroup" [] [] []
        [("plus", [("x", tyNat), ("y", tyNat)], tyNat,
          .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y"), [])]) :=
    .dSuper hDictMon rfl
  have hEmptyEnv : ∀ y, EnvRelAt fig1Prog [] [] y := fun _ ↦ .none rfl rfl
  rcases translateDict_sound fig1Prog_wellFormed fig1Prog_instancesSaturated hDictMon hEmptyEnv
    with ⟨dMonG, _, hdMonEval⟩
  rcases translateDict_sound fig1Prog_wellFormed fig1Prog_instancesSaturated hDictSup hEmptyEnv
    with ⟨dSemiG, hdSemiRel, hdSemiEval⟩
  rcases translateClassOp_fieldSel_sound (m := "plus") fig1Prog_wellFormed hdSemiEval hdSemiRel rfl
    with ⟨ρClo, _, hplusEval⟩
  exact ⟨hSum, dMonG, dSemiG, hdMonEval, hdSemiEval, ρClo, hplusEval⟩

/-- **Section 4.5 Constrained Polymorphic Instance Soundness (`main.tex:719-722`)**:
The constrained instance `Pair_semigroup[Nat, Nat](Nat_semigroup, Nat_semigroup)` evaluates in
Thingol to a dictionary whose `plus` adds pairs componentwise `(1, 2) + (3, 4) = (4, 6)`, and
its Go translation `Pair_semigroup[Nat, Nat](Nat_semigroup(), Nat_semigroup())` evaluates to a
`ValRel`-related Go dictionary struct in `translateProg fig1Prog`. -/
theorem fig1_pair_semigroup_sound :
    let dPair := DictExpr.dInst "Pair_semigroup" [tyNat, tyNat]
      [.dInst "Nat_semigroup" [] [], .dInst "Nat_semigroup" [] []]
    let p1 := ThingolTerm.app (.app (.con "MkPair" [tyNat, tyNat]) (thNatTerm 1)) (thNatTerm 2)
    let p2 := ThingolTerm.app (.app (.con "MkPair" [tyNat, tyNat]) (thNatTerm 3)) (thNatTerm 4)
    ThingolEval fig1Prog []
      (.app (.app (.classOp "Semigroup" "plus" dPair) p1) p2)
      (.conVal "MkPair" [tyNat, tyNat] [thNatVal 4, thNatVal 6]) ∧
    ∃ dPairT dPairG,
      DictEval fig1Prog [] dPair dPairT ∧
      ValRel fig1Prog dPairT dPairG ∧
      GoExprEval (translateProg fig1Prog) [] (translateDictExpr fig1Prog dPair) dPairG := by
  have hPairAdd : ThingolEval fig1Prog []
      (.app (.app (.classOp "Semigroup" "plus"
        (.dInst "Pair_semigroup" [tyNat, tyNat]
          [.dInst "Nat_semigroup" [] [], .dInst "Nat_semigroup" [] []]))
        (.app (.app (.con "MkPair" [tyNat, tyNat]) (thNatTerm 1)) (thNatTerm 2)))
        (.app (.app (.con "MkPair" [tyNat, tyNat]) (thNatTerm 3)) (thNatTerm 4)))
      (.conVal "MkPair" [tyNat, tyNat] [thNatVal 4, thNatVal 6]) :=
    evalThingolFuel_sound (fuel := 60) rfl
  let natSemiInst : InstanceDecl :=
    { instName := "Nat_semigroup", tyParams := [], dictParams := []
      clsName := "Semigroup", targetTy := tyNat, superDicts := []
      methods := [{ name := "plus", params := [("x", tyNat), ("y", tyNat)], retTy := tyNat
                    body := .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y") }] }
  let pairSemiInst : InstanceDecl :=
    { instName := "Pair_semigroup", tyParams := ["a", "b"]
      dictParams := [("da", "Semigroup", "a"), ("db", "Semigroup", "b")]
      clsName := "Semigroup", targetTy := tyPair (.tvar "a") (.tvar "b"), superDicts := []
      methods :=
        [{ name := "plus"
           params := [("p", tyPair (.tvar "a") (.tvar "b")),
                      ("q", tyPair (.tvar "a") (.tvar "b"))]
           retTy := tyPair (.tvar "a") (.tvar "b")
           body :=
             .case_ (.var "p") (tyPair (.tvar "a") (.tvar "b"))
               (tyPair (.tvar "a") (.tvar "b"))
               [(.pcon "MkPair" [.tvar "a", .tvar "b"] [.pvar "x1", .pvar "y1"],
                 .case_ (.var "q") (tyPair (.tvar "a") (.tvar "b"))
                   (tyPair (.tvar "a") (.tvar "b"))
                   [(.pcon "MkPair" [.tvar "a", .tvar "b"] [.pvar "x2", .pvar "y2"],
                     .app (.app (.con "MkPair" [.tvar "a", .tvar "b"])
                       (.app (.app (.classOp "Semigroup" "plus" (.dVar "da"))
                         (.var "x1")) (.var "x2")))
                       (.app (.app (.classOp "Semigroup" "plus" (.dVar "db"))
                         (.var "y1")) (.var "y2")))])] }] }
  have hNatSemi : DictEval fig1Prog [] (.dInst "Nat_semigroup" [] [])
      (.dictVal "Nat_semigroup" "Semigroup" [] [] []
        [("plus", [("x", tyNat), ("y", tyNat)], tyNat,
          .app (.app (.const "natAdd" [] []) (.var "x")) (.var "y"), [])]) :=
    .dInst (inst := natSemiInst) rfl .nil rfl .nil
  have hPairInst : ∃ dPairT, DictEval fig1Prog []
      (.dInst "Pair_semigroup" [tyNat, tyNat]
        [.dInst "Nat_semigroup" [] [], .dInst "Nat_semigroup" [] []]) dPairT :=
    ⟨_, .dInst (inst := pairSemiInst) rfl (.cons hNatSemi (.cons hNatSemi .nil)) rfl .nil⟩
  rcases hPairInst with ⟨dPairT, hdPairT⟩
  rcases translateDict_sound fig1Prog_wellFormed fig1Prog_instancesSaturated hdPairT
    (ρG := []) (fun _ ↦ .none rfl rfl) with ⟨dPairG, hRel, hGoEval⟩
  exact ⟨hPairAdd, dPairT, dPairG, hdPairT, hRel, hGoEval⟩

/-! ### Part 2: Appendix B Red-Black Tree `baliL` (`main.tex:939-1263`) -/

/-- Helper: RBT element type `Prod τ Color`. -/
@[expose] def tyRbtElem (τ : ThingolTy) : ThingolTy := .tcon "Prod" [τ, .tcon "Color" []]
/-- Helper: RBT tree type `Tree (Prod τ Color)`. -/
@[expose] def tyRbt (τ : ThingolTy) : ThingolTy := .tcon "Tree" [tyRbtElem τ]

/-- Abbreviation `R l a r := Node l (Pair a Red) r` (`main.tex:948`) as a Thingol pattern. -/
@[expose] def patR (τ : ThingolTy) (l a r : ThingolPat) : ThingolPat :=
  .pcon "Node" [tyRbtElem τ]
    [l, .pcon "Pair" [τ, .tcon "Color" []] [a, .pcon "Red" [] []], r]

/-- Abbreviation `R l a r := Node l (Pair a Red) r` (`main.tex:948`) as a Thingol term. -/
@[expose] def termR (τ : ThingolTy) (l a r : ThingolTerm) : ThingolTerm :=
  .app (.app (.app (.con "Node" [tyRbtElem τ]) l)
    (.app (.app (.con "Pair" [τ, .tcon "Color" []]) a) (.con "Red" []))) r

/-- Abbreviation `B l a r := Node l (Pair a Black) r` (`main.tex:949`) as a Thingol term. -/
@[expose] def termB (τ : ThingolTy) (l a r : ThingolTerm) : ThingolTerm :=
  .app (.app (.app (.con "Node" [tyRbtElem τ]) l)
    (.app (.app (.con "Pair" [τ, .tcon "Color" []]) a) (.con "Black" []))) r

/-- Appendix B Red-Black Tree program (`main.tex:939-955`): `Color`, `Tree`, single-constructor
`Prod`, `Nat` keys, and the 3-clause left-balancing function `baliL`. -/
@[expose]
def rbtProg : ThingolProg :=
  { datatypes :=
      [{ name := "Color", tyParams := []
         ctors := [{ name := "Red", argTys := [] },
                   { name := "Black", argTys := [] }] },
       { name := "Tree", tyParams := ["a"]
         ctors := [{ name := "Leaf", argTys := [] },
                   { name := "Node"
                     argTys := [.tcon "Tree" [.tvar "a"], .tvar "a", .tcon "Tree" [.tvar "a"]] }] },
       { name := "Prod", tyParams := ["a", "b"]
         ctors := [{ name := "Pair", argTys := [.tvar "a", .tvar "b"] }] },
       { name := "Nat", tyParams := []
         ctors := [{ name := "Zero", argTys := [] },
                   { name := "Suc", argTys := [tyNat] }] }]
    classes := []
    instances := []
    funs :=
      [{ name := "baliL", tyParams := ["a"], dictParams := []
         paramTys := [tyRbt (.tvar "a"), .tvar "a", tyRbt (.tvar "a")]
         retTy := tyRbt (.tvar "a")
         clauses :=
           [{ pats := [patR (.tvar "a") (patR (.tvar "a") (.pvar "t1") (.pvar "a1") (.pvar "t2"))
                         (.pvar "b1") (.pvar "t3"), .pvar "c1", .pvar "t4"]
              rhs := termR (.tvar "a")
                (termB (.tvar "a") (.var "t1") (.var "a1") (.var "t2"))
                (.var "b1")
                (termB (.tvar "a") (.var "t3") (.var "c1") (.var "t4")) },
            { pats := [patR (.tvar "a") (.pvar "t1") (.pvar "a1")
                         (patR (.tvar "a") (.pvar "t2") (.pvar "b1") (.pvar "t3")),
                       .pvar "c1", .pvar "t4"]
              rhs := termR (.tvar "a")
                (termB (.tvar "a") (.var "t1") (.var "a1") (.var "t2"))
                (.var "b1")
                (termB (.tvar "a") (.var "t3") (.var "c1") (.var "t4")) },
            { pats := [.pvar "t1", .pvar "a1", .pvar "t2"]
              rhs := termB (.tvar "a") (.var "t1") (.var "a1") (.var "t2") }] }] }

/-- `rbtProg` satisfies `WellFormedProg` unconditionally. -/
theorem rbtProg_wellFormed : WellFormedProg rbtProg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro cd hcd; simp [rbtProg] at hcd
  · intro inst hinst; simp [rbtProg] at hinst
  · intro fd hfd
    simp only [rbtProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    subst hfd
    refine ⟨by decide, by decide, fun cl hcl ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;>
      exact ⟨rfl, by simp [patR]⟩

/-- **Appendix B Single-Constructor `Prod` Optimization (`main.tex:440-441, 946`)**:
Translating single-constructor `Prod` in `rbtProg` emits no Go `interface{}` declaration, only
struct `Pair` and destructor `Pair_dest`. -/
theorem rbt_prod_no_interface :
    ∀ d ∈ translateDatatype rbtProg
      { name := "Prod", tyParams := ["a", "b"]
        ctors := [{ name := "Pair", argTys := [.tvar "a", .tvar "b"] }] },
      ∀ n tps, d ≠ .typeDecl n tps .ifaceLit := by
  intro d hd n tps heq
  subst heq
  exact translateDatatype_single_no_iface rbtProg
    { name := "Prod", tyParams := ["a", "b"]
      ctors := [{ name := "Pair", argTys := [.tvar "a", .tvar "b"] }] } rfl n tps hd

/-- **Appendix B Nullary-Pattern Optimization Depth Reduction (`main.tex:588, 996, 1157`)**:
On the expanded RBT pattern `Node(Leaf, va, Leaf)` from `main.tex:996`, unoptimized
`translatePat` produces `ifDepth = 3` (one `if` for `Node` and one nested `if` per `Leaf`),
whereas optimized `translatePatOpt` merges the two nullary `Leaf` checks with `&&`, strictly
reducing `ifDepth` to `2` (`2 < 3`). -/
theorem rbt_nullary_opt_depth_reduction :
    let pat := ThingolPat.pcon "Node" [tyRbtElem tyNat]
      [.pcon "Leaf" [tyRbtElem tyNat] [], .pvar "va", .pcon "Leaf" [tyRbtElem tyNat] []]
    (translatePat rbtProg 4 1 "x0" pat (.ret [.var "va"])).1.ifDepth = 3 ∧
    (translatePatOpt rbtProg 4 1 "x0" pat (.ret [.var "va"])).1.ifDepth = 2 ∧
    (translatePatOpt rbtProg 4 1 "x0" pat (.ret [.var "va"])).1.ifDepth <
      (translatePat rbtProg 4 1 "x0" pat (.ret [.var "va"])).1.ifDepth := by
  dsimp only
  have h1 : (translatePat rbtProg 4 1 "x0"
      (.pcon "Node" [tyRbtElem tyNat]
        [.pcon "Leaf" [tyRbtElem tyNat] [], .pvar "va", .pcon "Leaf" [tyRbtElem tyNat] []])
      (.ret [.var "va"])).1.ifDepth = 3 := by
    rw [ifDepth_translatePat_eq]
    decide
  have h2 : (translatePatOpt rbtProg 4 1 "x0"
      (.pcon "Node" [tyRbtElem tyNat]
        [.pcon "Leaf" [tyRbtElem tyNat] [], .pvar "va", .pcon "Leaf" [tyRbtElem tyNat] []])
      (.ret [.var "va"])).1.ifDepth = 2 := by
    have hns : rbtProg.isSingleCtor "Node" = false := rfl
    have hg : ∀ sv, nullaryEqGuard rbtProg sv (.pcon "Leaf" [tyRbtElem tyNat] []) =
        some (.eq (.var sv) (.typeConv "Tree" [translateType rbtProg (tyRbtElem tyNat)]
          (.structLit "Leaf" [translateType rbtProg (tyRbtElem tyNat)] []))) := fun _ ↦ rfl
    have hrem : (translatePatsOptRem rbtProg 4 6 [(freshVar 4 4, .pvar "va")]
        (.ret [.var "va"])).1 = .varDecl "va" (.var (freshVar 4 4)) (.ret [.var "va"]) := by
      unfold translatePatsOptRem
      have h0 : translatePatsOptRem rbtProg 4 6 [] (.ret [.var "va"]) = (.ret [.var "va"], 6) := by
        unfold translatePatsOptRem; rfl
      rw [h0]
      unfold translatePatOpt
      simp
    have hpats : (translatePatsOpt rbtProg 4 6
        ((freshVars 4 3 3).zip
          [.pcon "Leaf" [tyRbtElem tyNat] [], .pvar "va", .pcon "Leaf" [tyRbtElem tyNat] []])
        (.ret [.var "va"])).1.ifDepth = 1 := by
      have hfv : freshVars 4 3 3 = [freshVar 4 3, freshVar 4 4, freshVar 4 5] := rfl
      have hpart : partitionNullaryPats rbtProg
          [(freshVar 4 3, .pcon "Leaf" [tyRbtElem tyNat] []),
           (freshVar 4 4, .pvar "va"),
           (freshVar 4 5, .pcon "Leaf" [tyRbtElem tyNat] [])] =
          ([.eq (.var (freshVar 4 3)) (.typeConv "Tree" [translateType rbtProg (tyRbtElem tyNat)]
              (.structLit "Leaf" [translateType rbtProg (tyRbtElem tyNat)] [])),
            .eq (.var (freshVar 4 5)) (.typeConv "Tree" [translateType rbtProg (tyRbtElem tyNat)]
              (.structLit "Leaf" [translateType rbtProg (tyRbtElem tyNat)] []))],
           [(freshVar 4 4, .pvar "va")]) := rfl
      rw [hfv]
      unfold translatePatsOpt
      simp only [List.zip_cons_cons, List.zip_nil_right, hpart, conjoinGoExprs_pair]
      rw [hrem]
      rfl
    conv_lhs => unfold translatePatOpt
    simp only [nullaryEqGuard_pcon_cons, hns, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
      List.length_cons, List.length_nil, GoStmt.ifDepth_typeAssert, GoStmt.ifDepth_ifSeq,
      GoStmt.ifDepth_multiCallDecl, GoStmt.ifDepth_skip]
    rw [hpats]
    decide
  exact ⟨h1, h2, by omega⟩

/-- **Appendix B `baliL` Operational Verification (`main.tex:951-954`)**:
Verifies exact Thingol evaluation (`ThingolEval`) on all three clauses of `baliL`:
1. Left-left double-red rotation (`R (R Leaf 1 Leaf) 2 Leaf`, `3`, `Leaf`) →
   `R (B Leaf 1 Leaf) 2 (B Leaf 3 Leaf)`.
2. Left-right double-red rotation (`R Leaf 1 (R Leaf 2 Leaf)`, `3`, `Leaf`) →
   `R (B Leaf 1 Leaf) 2 (B Leaf 3 Leaf)`.
3. Default black insertion (`Leaf`, `1`, `Leaf`) → `B Leaf 1 Leaf`. -/
theorem rbt_baliL_three_clauses :
    let leafT := ThingolTerm.con "Leaf" [tyRbtElem tyNat]
    let leafV := ThingolVal.conVal "Leaf" [tyRbtElem tyNat] []
    let valB (l a r : ThingolVal) :=
      ThingolVal.conVal "Node" [tyRbtElem tyNat]
        [l, .conVal "Pair" [tyNat, .tcon "Color" []] [a, .conVal "Black" [] []], r]
    let valR (l a r : ThingolVal) :=
      ThingolVal.conVal "Node" [tyRbtElem tyNat]
        [l, .conVal "Pair" [tyNat, .tcon "Color" []] [a, .conVal "Red" [] []], r]
    let balanced :=
      valR (valB leafV (thNatVal 1) leafV) (thNatVal 2) (valB leafV (thNatVal 3) leafV)
    ThingolEval rbtProg []
      (.app (.app (.app (.const "baliL" [tyNat] [])
        (termR tyNat (termR tyNat leafT (thNatTerm 1) leafT) (thNatTerm 2) leafT))
        (thNatTerm 3)) leafT) balanced ∧
    ThingolEval rbtProg []
      (.app (.app (.app (.const "baliL" [tyNat] [])
        (termR tyNat leafT (thNatTerm 1) (termR tyNat leafT (thNatTerm 2) leafT)))
        (thNatTerm 3)) leafT) balanced ∧
    ThingolEval rbtProg []
      (.app (.app (.app (.const "baliL" [tyNat] []) leafT) (thNatTerm 1)) leafT)
      (valB leafV (thNatVal 1) leafV) := by
  refine ⟨evalThingolFuel_sound (fuel := 40) rfl,
          evalThingolFuel_sound (fuel := 40) rfl,
          evalThingolFuel_sound (fuel := 40) rfl⟩

/-! ### Part 3: Formalization-Note Counterexamples (Standard Lean Axioms) -/

/-- **Formalization Note 1 — Destructor Scrutinee Typing (`main.tex:553, 564` vs. `main.tex:600`)**:
In `translateProg fig1Prog`, the destructor `Cons_dest` has parameter type `Cons[a]` (struct),
not `List[a]` (interface). Consequently:
1. Calling `Cons_dest[Nat](t)` where `t : List[Nat]` (as written literally in displayed equations
   `main.tex:553, 564`) is **ill-typed** (`¬ GoMultiCallWellTyped`).
2. Calling `Cons_dest[Nat](q)` where `q : Cons[Nat]` (after the type assertion
   `q, m := t.(Cons[a])`, as emitted in `Hd2` at `main.tex:600`) is **well-typed**
   (`GoMultiCallWellTyped`). -/
theorem destructor_scrutinee_illtyped :
    let G := translateProg fig1Prog
    let goNat := GoTy.tiface "Nat" []
    let Γ : List (String × GoTy) :=
      [("t", .tiface "List" [goNat]), ("q", .tstruct "Cons" [goNat])]
    ¬ GoMultiCallWellTyped G Γ "Cons_dest" [goNat] [.var "t"] ∧
    GoMultiCallWellTyped G Γ "Cons_dest" [goNat] [.var "q"] := by
  dsimp only
  let listDt : DatatypeDecl :=
    { name := "List", tyParams := ["a"]
      ctors := [{ name := "Nil", argTys := [] },
                { name := "Cons", argTys := [.tvar "a", tyList (.tvar "a")] }] }
  let consCd : CtorDecl := { name := "Cons", argTys := [.tvar "a", tyList (.tvar "a")] }
  have hdt_mem : listDt ∈ fig1Prog.datatypes := by simp [listDt, fig1Prog]
  have hcd_mem : consCd ∈ listDt.ctors := by simp [consCd, listDt]
  have hdest_mem :
      GoDecl.funcDecl "Cons_dest" [("a", .any)]
        { params := [("p", .tstruct "Cons" [.tvar "a"])]
          retTys := [.tvar "a", .tiface "List" [.tvar "a"]] }
        (.ret [.fieldSel (.var "p") "A", .fieldSel (.var "p") "Aa"])
      ∈ translateProg fig1Prog :=
    mem_translateProg_of_datatype hdt_mem
      (mem_translateDatatype_of_ctor hcd_mem
        (destDecl_mem_translateCtor (P := fig1Prog) (dt := listDt) (cd := consCd) (by decide)))
  have hlkDest := lookupFunc_of_mem hdest_mem fig1Prog_wellFormed.funcNamesNodup
  constructor
  · rintro ⟨tps, head, body, hlk, _, _, harg⟩
    rw [hlkDest] at hlk
    cases hlk
    have ht := harg 0 (by simp) (by simp)
    cases ht with
    | var hlookup =>
        simp [GoTy.subst.substList] at hlookup
  · refine ⟨["a"],
      { params := [("p", .tstruct "Cons" [.tvar "a"])]
        retTys := [.tvar "a", .tiface "List" [.tvar "a"]] },
      .ret [.fieldSel (.var "p") "A", .fieldSel (.var "p") "Aa"],
      hlkDest, rfl, rfl, ?_⟩
    intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact .var rfl

/-- **Formalization Note 2 — Necessity of `AlwaysReturns` in §3.4 `if`/`else` Equivalence
(`main.tex:327-334` vs. `main.tex:598-615`)**:
On `Hd2`'s second and third clauses (`main.tex:598-613`) with scrutinee `x0 = [1, 2]`:
- The sequential form `if (m) { inner_nil_check }; clause3` evaluates to `.ret [Some 2]`.
- Rewriting it as `if (m) { inner_nil_check } else { clause3 }` (applying `main.tex:327-334`
  where `inner_nil_check` does NOT satisfy `AlwaysReturns`) evaluates to `.fallthrough`, missing
  `clause3` and breaking `Hd2([1, 2])`. -/
theorem nested_if_else_counterexample :
    let goNat := GoTy.tiface "Nat" []
    let v1 := goNatVal 1
    let v2 := goNatVal 2
    let vListNil := GoVal.vIface "List" [goNat] "Nil" [goNat] []
    let v2List := GoVal.vIface "List" [goNat] "Cons" [goNat] [v2, vListNil]
    let v12List := GoVal.vIface "List" [goNat] "Cons" [goNat] [v1, v2List]
    let vSome2 := GoVal.vIface "Option" [goNat] "Some" [goNat] [v2]
    -- Inner check of clause 2: if (c == List[Nat](Nil[Nat]{})) { return Option[Nat](None[Nat]{}) }
    let innerClause2 : GoStmt :=
      .ifSeq (.eq (.var "c") (.typeConv "List" [goNat] (.structLit "Nil" [goNat] [])))
        (.ret [.typeConv "Option" [goNat] (.structLit "None" [goNat] [])])
        .skip
    -- Clause 3 body returning Some 2 when c is Cons[Nat]{2, Nil}
    let clause3 : GoStmt :=
      .typeAssert "q2" "m2" (.var "c") "Cons" [goNat]
        (.ifSeq (.var "m2")
          (.ret [.typeConv "Option" [goNat] (.structLit "Some" [goNat] [goNatExpr 2])])
          .skip)
    let ρ : GoEnv := [("m", .vBool true), ("c", v2List), ("x0", v12List)]
    ¬ innerClause2.AlwaysReturns ∧
    GoStmtEval [] ρ (.ifSeq (.var "m") innerClause2 clause3) (.ret [vSome2]) ∧
    GoStmtEval [] ρ (.ifElse (.var "m") innerClause2 clause3) .fallthrough := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases h with
    | ifSeq _ _ hskip => cases hskip
  · exact evalGoStmtFuel_sound (fuel := 20) rfl
  · exact evalGoStmtFuel_sound (fuel := 20) rfl

/-- **Formalization Note 3 — Inner `panic` in Nested Pattern Translation
(`main.tex:535, 567` vs. `main.tex:598-615`)**:
Substituting `main.tex:535`'s trailing `panic("Match failed")` inside clause 2's inner pattern
translation (`main.tex:567`) causes `Hd2([1, 2])` to evaluate to `.panicked "Match failed"`
instead of falling through to clause 3 and returning `.ret [Some 2]`. -/
theorem nested_inner_panic_counterexample :
    let goNat := GoTy.tiface "Nat" []
    let v2 := goNatVal 2
    let vListNil := GoVal.vIface "List" [goNat] "Nil" [goNat] []
    let v2List := GoVal.vIface "List" [goNat] "Cons" [goNat] [v2, vListNil]
    let vSome2 := GoVal.vIface "Option" [goNat] "Some" [goNat] [v2]
    let innerWithPanic : GoStmt :=
      .ifSeq (.eq (.var "c") (.typeConv "List" [goNat] (.structLit "Nil" [goNat] [])))
        (.ret [.typeConv "Option" [goNat] (.structLit "None" [goNat] [])])
        (.panic "Match failed")
    let innerWithSkip : GoStmt :=
      .ifSeq (.eq (.var "c") (.typeConv "List" [goNat] (.structLit "Nil" [goNat] [])))
        (.ret [.typeConv "Option" [goNat] (.structLit "None" [goNat] [])])
        .skip
    let clause3 : GoStmt :=
      .typeAssert "q2" "m2" (.var "c") "Cons" [goNat]
        (.ifSeq (.var "m2")
          (.ret [.typeConv "Option" [goNat] (.structLit "Some" [goNat] [goNatExpr 2])])
          .skip)
    let ρ : GoEnv := [("m", .vBool true), ("c", v2List)]
    GoStmtEval [] ρ (.blockSeq (.ifSeq (.var "m") innerWithSkip .skip) clause3) (.ret [vSome2]) ∧
    GoStmtEval [] ρ (.blockSeq (.ifSeq (.var "m") innerWithPanic .skip) clause3)
      (.panicked "Match failed") := by
  exact ⟨evalGoStmtFuel_sound (fuel := 20) rfl, evalGoStmtFuel_sound (fuel := 20) rfl⟩

end

end Papers.arxiv_2310_02704
