module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.BunchedRDvBC

import Mathlib.Data.Finsupp.Basic

/-!
# `LBI_B` Exchange Boundary, Example 4.8, and Figure 2 Separation Witnesses

This module formalizes the exchange boundary witness (`lbibReduction_evalTree_exch_boundary`),
Example 4.8 (`exampleRDvBCTautLeaf`), and separation witnesses for the three Figure 2
rule-notation discrepancies in Gheorghiu and Pym, *"Defining Logical Systems
via Algebraic Constraints on Proofs"* (`arXiv:2301.02125v1`).

## Main declarations

- `Papers.arxiv_2301_02125.lbibReduction_evalTree_exch_boundary`
- `Papers.arxiv_2301_02125.exampleRDvBCTautLeaf`,
  `Papers.arxiv_2301_02125.exampleRDvBCTautLeaf_constraints_iff`
- `Papers.arxiv_2301_02125.sepR_munit_proves`,
  `Papers.arxiv_2301_02125.sepR_munit_right_unprovable`,
  `Papers.arxiv_2301_02125.sepR_munit_right_reduction_unsat`
- `Papers.arxiv_2301_02125.botL_add_deriv`,
  `Papers.arxiv_2301_02125.botL_annotateOne_not_allZero`,
  `Papers.arxiv_2301_02125.botL_add_mulHoleConstraints_unsat`
- `Papers.arxiv_2301_02125.weak_distinct_deriv`,
  `Papers.arxiv_2301_02125.weak_duplicate_cannot_match_distinct`

## Formalization Notes

In Figure 2 (, `main.tex`, lines 288, 306, 334), `\rrn *`, `\lrn ⊥`, and
`\weak` have literal notation discrepancies relative to `LBI`; each witness separates the literal
Figure 2 form from the repaired rules in `LBIBReduction`.
-/

public section

namespace Papers.arxiv_2301_02125

private def bunchSize {A : Type*} : Bunch A → ℕ
  | .form _ | .aunit | .munit => 1
  | .add Γ₁ Γ₂ | .mul Γ₁ Γ₂ => bunchSize Γ₁ + bunchSize Γ₂ + 1

private lemma bunchCtx_fill_mulL {A : Type*} (C : BunchCtx A) (Γ Δ : Bunch A) :
    (BunchCtx.mulL C Γ).fill Δ = .mul (C.fill Δ) Γ := rfl
private lemma bunchCtx_fill_mulR {A : Type*} (Γ : Bunch A) (C : BunchCtx A) (Δ : Bunch A) :
    (BunchCtx.mulR Γ C).fill Δ = .mul Γ (C.fill Δ) := rfl

private lemma bunchSize_pos {A : Type*} (Γ : Bunch A) : 1 ≤ bunchSize Γ := by
  cases Γ <;> simp [bunchSize]

private lemma bunchSize_le_fill {A : Type*} (C : BunchCtx A) (Δ : Bunch A) :
    bunchSize Δ ≤ bunchSize (C.fill Δ) := by
  induction C with
  | hole => exact le_rfl
  | addL _ _ ih | addR _ _ ih | mulL _ _ ih | mulR _ _ ih =>
      change bunchSize Δ ≤ bunchSize _ + bunchSize _ + 1; omega

/-- Boundary witness showing why `LBIBReduction.faithful` characterizes `R.evalTree I` via
`IsLBISeqProofModEquiv` (`main.tex`, lines 135–142 and 207): on `(∅_× , p).annotateOne ▷ p * ⊤*`,
distributing `p` to the left branch and `∅_×` to the right branch yields a valid `LBI` proof tree
modulo `BunchEquiv`, whereas no strict `LBIDeriv` proof tree (where `exch` is an explicit unary
constructor) has `D.toTree = R.evalTree I`. -/
theorem lbibReduction_evalTree_exch_boundary {A : Type*} (p : A) :
    let R : LBIBReduction ((Bunch.mul .munit (.form (.atom p))).annotateOne : AnnBunch A ℕ)
        (.sep (.atom p) .mtop) :=
      .sepR [0, 1] rfl
        (.taut (.mulR (.munit (.var 0)) .hole) (.atom p) (.var 1))
        (.mtopR (.mulL .hole (.form (.atom p) (.compl (.var 1)))) (.compl (.var 0)))
    let I : ℕ → Bool := fun k => decide (k = 1)
    (∀ c ∈ R.constraints, c.Holds I) ∧ IsLBISeqProofModEquiv (R.evalTree I) ∧
      ∀ (Γ : Bunch A) (ψ : BIFormula A) (D : LBIDeriv Γ ψ), D.toTree ≠ R.evalTree I := by
  intro R I
  have hI : ∀ c ∈ R.constraints, c.Holds I := by
    dsimp only [R, I]
    erw [LBIBReduction.constraints_sepR, LBIBReduction.constraints_taut,
      LBIBReduction.constraints_mtopR]
    simp [BoolConstraint.holds_eq]
  refine ⟨hI, R.isLBISeqProofModEquiv_evalTree I hI, fun Γ ψ D hEq => ?_⟩
  have heval : R.evalTree I = .node (.mul .munit (.form (.atom p)), .sep (.atom p) .mtop)
      [.node (.form (.atom p), .atom p) [], .node (.munit, .mtop) []] := by
    dsimp only [R, I]
    rw [LBIBReduction.evalTree_def]
    erw [LBIBReduction.toTree_sepR, LBIBReduction.toTree_taut, LBIBReduction.toTree_mtopR]
    simp [AnnBunch.evalBunch_def]
  have htree := hEq.trans heval
  cases D with
  | taut | botL | mtopR | topR | wandR | sepL | mtopL | andL | topL | orR1 | orR2 | impR |
    weak | exch | cont | andR =>
      simp [LBIDeriv.toTree_taut, LBIDeriv.toTree_botL, LBIDeriv.toTree_mtopR,
        LBIDeriv.toTree_topR, LBIDeriv.toTree_wandR, LBIDeriv.toTree_sepL,
        LBIDeriv.toTree_mtopL, LBIDeriv.toTree_andL, LBIDeriv.toTree_topL,
        LBIDeriv.toTree_orR1, LBIDeriv.toTree_orR2, LBIDeriv.toTree_impR,
        LBIDeriv.toTree_weak, LBIDeriv.toTree_exch, LBIDeriv.toTree_cont,
        LBIDeriv.toTree_andR] at htree
  | @sepR Δ₁ Δ₂ _ _ D₁ _ =>
      simp only [LBIDeriv.toTree_sepR, SeqTree.node.injEq, Prod.mk.injEq, List.cons.injEq,
        and_true] at htree
      rcases htree with ⟨⟨hΔ, -⟩, hD₁, -⟩
      have hroot := congrArg SeqTree.root hD₁
      simp [Bunch.mul.inj hΔ |>.1] at hroot
  | @wandL C Δ₁ Δ₂ φ₁ φ₂ _ _ _ =>
      simp only [LBIDeriv.toTree_wandL, SeqTree.node.injEq, Prod.mk.injEq] at htree
      have hsz := congrArg bunchSize htree.1.1
      have hle := bunchSize_le_fill C (.mul (.mul Δ₁ Δ₂) (.form (.wand φ₁ φ₂)))
      have h1 := bunchSize_pos Δ₁; have h2 := bunchSize_pos Δ₂
      simp only [bunchSize] at hsz hle; omega
  | @impL C Δ₁ φ₁ φ₂ _ _ _ =>
      simp only [LBIDeriv.toTree_impL, SeqTree.node.injEq, Prod.mk.injEq] at htree
      have hfill := htree.1.1
      cases C with
      | hole | addL | addR => cases hfill
      | mulL C' Γ' | mulR Γ' C' =>
          have hsz := congrArg bunchSize hfill
          have hle := bunchSize_le_fill C' (.add Δ₁ (.form (.imp φ₁ φ₂)))
          have h1 := bunchSize_pos Δ₁; have h2 := bunchSize_pos Γ'
          simp only [bunchCtx_fill_mulL, bunchCtx_fill_mulR, bunchSize] at hsz hle; omega
  | @orL C φ₁ φ₂ _ _ _ =>
      simp only [LBIDeriv.toTree_orL, SeqTree.node.injEq, Prod.mk.injEq] at htree
      have hfill := htree.1.1
      cases C with
      | hole | addL | addR => cases hfill
      | mulL C' _ =>
          have hL := (Bunch.mul.inj hfill).1
          cases C' <;> cases hL
      | mulR _ C' =>
          have hR := (Bunch.mul.inj hfill).2
          cases C' with
          | hole => injection hR with hform; cases hform
          | addL | addR | mulL | mulR => cases hR

/-- Explicit `taut` reduction leaf on the left premise `(p · 1x) , (q ; r) · 1y ▷ p` obtained by
applying multiplicative splitting with `[x, y]` to `(p · 1) , (q ; r) · 1 ▷ p * q`. -/
def exampleRDvBCTautLeaf {A X : Type*} (p q r : A) (x y : X) :
    LBIBReduction
      ((Bunch.annotateOne (X := X)
        (.mul (.form (.atom p)) (.add (.form (.atom q)) (.form (.atom r))))).mulPos [x, y])
      (.atom p) :=
  .taut (.mulL .hole (.add (.form (.atom q) .one) (.form (.atom r) .one) (.var y)))
    (.atom p) (.var x)

/-- Exact Boolean constraint characterization for `exampleRDvBCTautLeaf`: the `taut` leaf holds
under `I` if and only if `I x = true` and `I y = false`. -/
theorem exampleRDvBCTautLeaf_constraints_iff {A X : Type*} (p q r : A) (x y : X) (I : X → Bool) :
    (∀ c ∈ (exampleRDvBCTautLeaf p q r x y).constraints, c.Holds I) ↔
      I x = true ∧ I y = false := by
  dsimp only [exampleRDvBCTautLeaf]
  erw [LBIBReduction.constraints_taut]
  simp [BoolConstraint.holds_eq]

/-! ### Separation Witnesses for the Three Figure 2 Notation Discrepancies -/

/-- `(p , q) , ∅_× ⊢ p * q` holds in `LBI` (requiring both `p` and `q` from the left component
`Δ = (p , q)` while `Δ' = ∅_×`). -/
theorem sepR_munit_proves {A : Type*} (p q : A) :
    LBIProves (.mul (.mul (.form (.atom p)) (.form (.atom q))) .munit)
      (.sep (.atom p) (.atom q)) :=
  ⟨.exch (.symm (.mul_munit _)) (.sepR (.taut (.atom p)) (.taut (.atom q)))⟩

/-- Under every Boolean valuation `I` and variable list `V`, `(∅_× · 1) · V̄` evaluates to `∅_×`
and cannot derive `atom q` in `LBI`; thus splitting distinct halves `Δ · V` and `Δ' · V̄` instead
of duplicating the full bunch fails when `Δ = (p , q)` and `Δ' = ∅_×`. -/
theorem sepR_munit_right_unprovable {A X : Type*} (q : A) (V : List X) (I : X → Bool) :
    ¬ LBIProves (((Bunch.munit : Bunch A).annotateOne.mulNeg V).evalBunch I) (.atom q) := by
  have heval : ((Bunch.munit : Bunch A).annotateOne.mulNeg V).evalBunch I = .munit := by
    cases V with
    | nil => simp [AnnBunch.mulNeg_def, AnnBunch.evalBunch_def]
    | cons x xs =>
        simp only [Bunch.annotateOne_munit, AnnBunch.mulNeg_def, List.map_cons,
          AnnBunch.mulWithExprs_munit_cons, BoolExpr.one_smartMul, AnnBunch.evalBunch_def,
          AnnBunch.eval_munit, BoolExpr.evalBool_compl, BoolExpr.evalBool_var]
        by_cases h : (!I x) = true <;> simp [h]
  rw [heval]
  rintro ⟨D⟩
  let v : A → Set (A →₀ ℕ) := fun a => {Finsupp.single a 1}
  have heq : (0 : A →₀ ℕ) = Finsupp.single q 1 :=
    Set.mem_singleton_iff.mp (D.sound v (Set.mem_singleton 0))
  have hval := congrArg (fun f : A →₀ ℕ => f q) heq
  simp at hval

/-- Consequently, no `LBI_B` reduction of the pre-split right premise `(∅_× · 1) · V̄ ▷ q` admits
a satisfying Boolean valuation. -/
theorem sepR_munit_right_reduction_unsat {A X : Type*} (q : A) (V : List X)
    (R : LBIBReduction (((Bunch.munit : Bunch A).annotateOne : AnnBunch A X).mulNeg V) (.atom q))
    (I : X → Bool) : ¬ ∀ c ∈ R.constraints, c.Holds I := by
  intro hI
  obtain ⟨D, _⟩ := (R.faithful I hI).2.2
  exact sepR_munit_right_unprovable q V I ⟨D⟩

/-- `⊥ ; p ▷ q` is derivable in `LBI` because `\lrn ⊥` applies inside additive bunch contexts. -/
def botL_add_deriv {A : Type*} (p q : A) :
    LBIDeriv (.add (.form .bot) (.form (.atom p))) (.atom q) :=
  .botL (.addL .hole (.form (.atom p))) (.atom q)

/-- A `1`-annotated sibling formula `p · 1` never satisfies `allZero`, showing that forcing `V = 0`
on siblings in `\lrn ⊥` rejects `1`-annotated contexts containing non-empty siblings. -/
theorem botL_annotateOne_not_allZero {A X : Type*} (p : A) (I : X → Bool) :
    ¬ ∀ c ∈ ((Bunch.form (.atom p) : Bunch A).annotateOne : AnnBunch A X).allZero, c.Holds I := by
  simp

/-- No multiplicative-hole decomposition `C.fill (⊥ · y)` of `(⊥ ; p).annotateOne` has satisfiable
`mulHoleConstraints`, separating arbitrary-context `\lrn ⊥` from top-level `⊥ · y , Δ · V`. -/
theorem botL_add_mulHoleConstraints_unsat {A X : Type*} (p : A) (C : AnnBunchCtx A X)
    (y : BoolExpr X) (I : X → Bool)
    (hC : C.fill (.form .bot y) = (Bunch.add (.form .bot) (.form (.atom p))).annotateOne) :
    ¬ ∀ c ∈ C.mulHoleConstraints (.eq y .one), c.Holds I := by
  cases C <;> simp at hC ⊢

/-- `p ; q ▷ p` is derivable in `LBI` via general additive weakening. -/
def weak_distinct_deriv {A : Type*} (p q : A) :
    LBIDeriv (.add (.form (.atom p)) (.form (.atom q))) (.atom p) :=
  .weak .hole (.taut (.atom p))

/-- When `p ≠ q`, `(p ; q).annotateOne` is not an instance of duplicate-only weakening
`C.fill (Δ ; Δ)` for any annotated context `C`, sub-bunch `Δ`, and label `e`. -/
theorem weak_duplicate_cannot_match_distinct {A X : Type*} {p q : A} (hpq : p ≠ q)
    (C : AnnBunchCtx A X) (Δ : AnnBunch A X) (e : BoolExpr X) :
    C.fill (.add Δ Δ e) ≠ (Bunch.add (.form (.atom p)) (.form (.atom q))).annotateOne := by
  cases C with
  | hole =>
      intro h
      simp only [AnnBunchCtx.fill_hole, Bunch.annotateOne_add, Bunch.annotateOne_form,
        AnnBunch.add.injEq] at h
      rcases h with ⟨h₁, h₂, -⟩
      rw [h₁] at h₂; injection h₂ with hφ _; injection hφ with hpq'; exact hpq hpq'
  | addL C' _ _ =>
      intro h
      simp only [AnnBunchCtx.fill_addL, Bunch.annotateOne_add, Bunch.annotateOne_form,
        AnnBunch.add.injEq] at h
      cases C' <;> simp at h
  | addR _ C' _ =>
      intro h
      simp only [AnnBunchCtx.fill_addR, Bunch.annotateOne_add, Bunch.annotateOne_form,
        AnnBunch.add.injEq] at h
      cases C' <;> simp at h
  | mulL _ _ | mulR _ _ => simp

end Papers.arxiv_2301_02125
