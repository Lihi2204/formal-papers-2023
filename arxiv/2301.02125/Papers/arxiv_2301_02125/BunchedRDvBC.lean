module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.BunchedLogic
public import Papers.arxiv_2301_02125.ConstraintSystems

/-!
# Resource-Distribution via Boolean Constraints (`LBI_B`)

This module formalizes the Boolean-annotated reduction calculus `LBI_B`, Harland–Pym faithfulness,
and worked evaluation examples from Section 2 of Gheorghiu and Pym,
*"Defining Logical Systems via Algebraic Constraints on Proofs"* (`arXiv:2301.02125v3`).
Harland–Pym adequacy and the Figure 2 / exchange boundary witnesses live in `BunchedRDvBCAdequacy`
and `BunchedRDvBCWitnesses`.

## Main declarations

- `Papers.arxiv_2301_02125.LBIDeriv.toTree`, `Papers.arxiv_2301_02125.LBIDeriv.root_toTree`,
  `Papers.arxiv_2301_02125.LBIStrictRule`, `Papers.arxiv_2301_02125.LBIRuleModEquiv`,
  `Papers.arxiv_2301_02125.lbiCalculusModEquiv`,
  `Papers.arxiv_2301_02125.IsLBISeqProofModEquiv`,
  `Papers.arxiv_2301_02125.LBIDeriv.isLBISeqProofModEquiv_toTree`,
  `Papers.arxiv_2301_02125.IsLBISeqProofModEquiv.toLBIDeriv`,
  `Papers.arxiv_2301_02125.IsLBISeqProofModEquiv.lbiProves`
- `Papers.arxiv_2301_02125.LBIBReduction`, `Papers.arxiv_2301_02125.LBIBReduction.constraints`,
  `Papers.arxiv_2301_02125.LBIBReduction.toTree`,
  `Papers.arxiv_2301_02125.LBIBReduction.root_toTree`,
  `Papers.arxiv_2301_02125.LBIBReduction.evalTree`,
  `Papers.arxiv_2301_02125.LBIBReduction.root_evalTree`,
  `Papers.arxiv_2301_02125.LBIBReduction.evalDeriv`,
  `Papers.arxiv_2301_02125.LBIBReduction.eval`,
  `Papers.arxiv_2301_02125.LBIBReduction.eval_eq_some_evalDeriv`,
  `Papers.arxiv_2301_02125.LBIBReduction.eval_eq_some_iff`,
  `Papers.arxiv_2301_02125.LBIBReduction.isLBISeqProofModEquiv_evalTree`,
  `Papers.arxiv_2301_02125.LBIBReduction.faithful`
- `Papers.arxiv_2301_02125.exampleLBIBReduction`,
  `Papers.arxiv_2301_02125.exampleLBIBReduction_constraints_iff`,
  `Papers.arxiv_2301_02125.exampleLBIBReduction_paper_assignment`,
  `Papers.arxiv_2301_02125.exampleLBIBReduction_eval`,
  `Papers.arxiv_2301_02125.exampleLBIBReduction_evalTree`

## Source correspondence

Anchored to `main.tex` (, lines 279–420):
- Sequent calculus `LBI_B`: Figure 2 (, lines 279–347).
- Valuation `ν_I` and faithfulness: lines 380 and 400–402 (`LBIBReduction.faithful`).
- Worked `LBI_B`-reduction and instantiated proof: Examples 2.2 and 2.3 (lines 348–398).
-/

public section

namespace Papers.arxiv_2301_02125

/-! ### Sequent Trees for `LBI` Modulo Coherent Equivalence -/

/-- Underlying sequent tree of an `LBI` derivation, labeling each node by `(Γ, φ)`. -/
@[expose] def LBIDeriv.toTree {A : Type*} :
    {Γ : Bunch A} → {φ : BIFormula A} → LBIDeriv Γ φ → SeqTree (Bunch A × BIFormula A)
  | _, _, @LBIDeriv.taut _ φ => .node (.form φ, φ) []
  | _, _, @LBIDeriv.botL _ C φ => .node (C.fill (.form .bot), φ) []
  | _, _, @LBIDeriv.mtopR _ => .node (.munit, .mtop) []
  | _, _, @LBIDeriv.topR _ => .node (.aunit, .top) []
  | _, _, @LBIDeriv.wandL _ C Δ Δ' φ ψ χ D₁ D₂ =>
      .node (C.fill (.mul (.mul Δ Δ') (.form (.wand φ ψ))), χ) [D₁.toTree, D₂.toTree]
  | _, _, @LBIDeriv.wandR _ Δ φ ψ D₁ => .node (Δ, .wand φ ψ) [D₁.toTree]
  | _, _, @LBIDeriv.sepL _ C φ ψ χ D₁ => .node (C.fill (.form (.sep φ ψ)), χ) [D₁.toTree]
  | _, _, @LBIDeriv.sepR _ Δ Δ' φ ψ D₁ D₂ => .node (.mul Δ Δ', .sep φ ψ) [D₁.toTree, D₂.toTree]
  | _, _, @LBIDeriv.mtopL _ C χ D₁ => .node (C.fill (.form .mtop), χ) [D₁.toTree]
  | _, _, @LBIDeriv.andL _ C φ ψ χ D₁ => .node (C.fill (.form (.and φ ψ)), χ) [D₁.toTree]
  | _, _, @LBIDeriv.andR _ Δ φ ψ D₁ D₂ => .node (Δ, .and φ ψ) [D₁.toTree, D₂.toTree]
  | _, _, @LBIDeriv.topL _ C χ D₁ => .node (C.fill (.form .top), χ) [D₁.toTree]
  | _, _, @LBIDeriv.orL _ C φ ψ χ D₁ D₂ =>
      .node (C.fill (.form (.or φ ψ)), χ) [D₁.toTree, D₂.toTree]
  | _, _, @LBIDeriv.orR1 _ Δ φ ψ D₁ => .node (Δ, .or φ ψ) [D₁.toTree]
  | _, _, @LBIDeriv.orR2 _ Δ φ ψ D₁ => .node (Δ, .or φ ψ) [D₁.toTree]
  | _, _, @LBIDeriv.impL _ C Δ φ ψ χ D₁ D₂ =>
      .node (C.fill (.add Δ (.form (.imp φ ψ))), χ) [D₁.toTree, D₂.toTree]
  | _, _, @LBIDeriv.impR _ Δ φ ψ D₁ => .node (Δ, .imp φ ψ) [D₁.toTree]
  | _, _, @LBIDeriv.weak _ C Δ₁ Δ₂ χ D₁ => .node (C.fill (.add Δ₁ Δ₂), χ) [D₁.toTree]
  | _, _, @LBIDeriv.exch _ _ Δ' χ _ D₁ => .node (Δ', χ) [D₁.toTree]
  | _, _, @LBIDeriv.cont _ C Δ χ D₁ => .node (C.fill Δ, χ) [D₁.toTree]

/-- The root label of `D.toTree` is the conclusion sequent `(Γ, φ)`. -/
@[simp] theorem LBIDeriv.root_toTree {A : Type*} {Γ : Bunch A} {φ : BIFormula A}
    (D : LBIDeriv Γ φ) : D.toTree.root = (Γ, φ) := by
  cases D <;> rfl

theorem LBIDeriv.toTree_taut {A : Type*} (φ : BIFormula A) :
    (LBIDeriv.taut φ).toTree = .node (.form φ, φ) [] := rfl

theorem LBIDeriv.toTree_botL {A : Type*} (C : BunchCtx A) (φ : BIFormula A) :
    (LBIDeriv.botL C φ).toTree = .node (C.fill (.form .bot), φ) [] := rfl

theorem LBIDeriv.toTree_mtopR {A : Type*} :
    (LBIDeriv.mtopR (A := A)).toTree = .node (.munit, .mtop) [] := rfl

theorem LBIDeriv.toTree_topR {A : Type*} :
    (LBIDeriv.topR (A := A)).toTree = .node (.aunit, .top) [] := rfl

theorem LBIDeriv.toTree_wandL {A : Type*} (C : BunchCtx A) {Δ Δ' : Bunch A}
    {φ ψ χ : BIFormula A} (D₁ : LBIDeriv Δ' φ)
    (D₂ : LBIDeriv (C.fill (.mul Δ (.form ψ))) χ) :
    (LBIDeriv.wandL C D₁ D₂).toTree =
      .node (C.fill (.mul (.mul Δ Δ') (.form (.wand φ ψ))), χ) [D₁.toTree, D₂.toTree] := rfl

theorem LBIDeriv.toTree_wandR {A : Type*} {Δ : Bunch A} {φ ψ : BIFormula A}
    (D₁ : LBIDeriv (.mul Δ (.form φ)) ψ) :
    (LBIDeriv.wandR D₁).toTree = .node (Δ, .wand φ ψ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_sepL {A : Type*} (C : BunchCtx A) {φ ψ χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill (.mul (.form φ) (.form ψ))) χ) :
    (LBIDeriv.sepL C D₁).toTree = .node (C.fill (.form (.sep φ ψ)), χ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_sepR {A : Type*} {Δ Δ' : Bunch A} {φ ψ : BIFormula A}
    (D₁ : LBIDeriv Δ φ) (D₂ : LBIDeriv Δ' ψ) :
    (LBIDeriv.sepR D₁ D₂).toTree = .node (.mul Δ Δ', .sep φ ψ) [D₁.toTree, D₂.toTree] := rfl

theorem LBIDeriv.toTree_mtopL {A : Type*} (C : BunchCtx A) {χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill .munit) χ) :
    (LBIDeriv.mtopL C D₁).toTree = .node (C.fill (.form .mtop), χ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_andL {A : Type*} (C : BunchCtx A) {φ ψ χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill (.add (.form φ) (.form ψ))) χ) :
    (LBIDeriv.andL C D₁).toTree = .node (C.fill (.form (.and φ ψ)), χ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_andR {A : Type*} {Δ : Bunch A} {φ ψ : BIFormula A}
    (D₁ : LBIDeriv Δ φ) (D₂ : LBIDeriv Δ ψ) :
    (LBIDeriv.andR D₁ D₂).toTree = .node (Δ, .and φ ψ) [D₁.toTree, D₂.toTree] := rfl

theorem LBIDeriv.toTree_topL {A : Type*} (C : BunchCtx A) {χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill .aunit) χ) :
    (LBIDeriv.topL C D₁).toTree = .node (C.fill (.form .top), χ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_orL {A : Type*} (C : BunchCtx A) {φ ψ χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill (.form φ)) χ) (D₂ : LBIDeriv (C.fill (.form ψ)) χ) :
    (LBIDeriv.orL C D₁ D₂).toTree =
      .node (C.fill (.form (.or φ ψ)), χ) [D₁.toTree, D₂.toTree] := rfl

theorem LBIDeriv.toTree_orR1 {A : Type*} {Δ : Bunch A} {φ ψ : BIFormula A}
    (D₁ : LBIDeriv Δ φ) :
    (LBIDeriv.orR1 (ψ := ψ) D₁).toTree = .node (Δ, .or φ ψ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_orR2 {A : Type*} {Δ : Bunch A} {φ ψ : BIFormula A}
    (D₁ : LBIDeriv Δ ψ) :
    (LBIDeriv.orR2 (φ := φ) D₁).toTree = .node (Δ, .or φ ψ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_impL {A : Type*} (C : BunchCtx A) {Δ : Bunch A} {φ ψ χ : BIFormula A}
    (D₁ : LBIDeriv Δ φ) (D₂ : LBIDeriv (C.fill (.add Δ (.form ψ))) χ) :
    (LBIDeriv.impL C D₁ D₂).toTree =
      .node (C.fill (.add Δ (.form (.imp φ ψ))), χ) [D₁.toTree, D₂.toTree] := rfl

theorem LBIDeriv.toTree_impR {A : Type*} {Δ : Bunch A} {φ ψ : BIFormula A}
    (D₁ : LBIDeriv (.add Δ (.form φ)) ψ) :
    (LBIDeriv.impR D₁).toTree = .node (Δ, .imp φ ψ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_weak {A : Type*} (C : BunchCtx A) {Δ₁ Δ₂ : Bunch A} {χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill Δ₁) χ) :
    (LBIDeriv.weak C (Δ₂ := Δ₂) D₁).toTree =
      .node (C.fill (.add Δ₁ Δ₂), χ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_exch {A : Type*} {Δ Δ' : Bunch A} {χ : BIFormula A}
    (h : BunchEquiv Δ Δ') (D₁ : LBIDeriv Δ χ) :
    (LBIDeriv.exch h D₁).toTree = .node (Δ', χ) [D₁.toTree] := rfl

theorem LBIDeriv.toTree_cont {A : Type*} (C : BunchCtx A) {Δ : Bunch A} {χ : BIFormula A}
    (D₁ : LBIDeriv (C.fill (.add Δ Δ)) χ) :
    (LBIDeriv.cont C D₁).toTree = .node (C.fill Δ, χ) [D₁.toTree] := rfl

/-- Exact syntactic inference rules of Figure 1 as a `SeqRule` on BI sequents
`Bunch A × BIFormula A`. -/
inductive LBIStrictRule (A : Type*) : SeqRule (Bunch A × BIFormula A)
  | taut (φ : BIFormula A) : LBIStrictRule A (.form φ, φ) []
  | botL (C : BunchCtx A) (φ : BIFormula A) : LBIStrictRule A (C.fill (.form .bot), φ) []
  | mtopR : LBIStrictRule A (.munit, .mtop) []
  | topR : LBIStrictRule A (.aunit, .top) []
  | wandL (C : BunchCtx A) (Δ Δ' : Bunch A) (φ ψ χ : BIFormula A) :
      LBIStrictRule A (C.fill (.mul (.mul Δ Δ') (.form (.wand φ ψ))), χ)
        [(Δ', φ), (C.fill (.mul Δ (.form ψ)), χ)]
  | wandR (Δ : Bunch A) (φ ψ : BIFormula A) :
      LBIStrictRule A (Δ, .wand φ ψ) [(.mul Δ (.form φ), ψ)]
  | sepL (C : BunchCtx A) (φ ψ χ : BIFormula A) :
      LBIStrictRule A (C.fill (.form (.sep φ ψ)), χ) [(C.fill (.mul (.form φ) (.form ψ)), χ)]
  | sepR (Δ Δ' : Bunch A) (φ ψ : BIFormula A) :
      LBIStrictRule A (.mul Δ Δ', .sep φ ψ) [(Δ, φ), (Δ', ψ)]
  | mtopL (C : BunchCtx A) (χ : BIFormula A) :
      LBIStrictRule A (C.fill (.form .mtop), χ) [(C.fill .munit, χ)]
  | andL (C : BunchCtx A) (φ ψ χ : BIFormula A) :
      LBIStrictRule A (C.fill (.form (.and φ ψ)), χ) [(C.fill (.add (.form φ) (.form ψ)), χ)]
  | andR (Δ : Bunch A) (φ ψ : BIFormula A) : LBIStrictRule A (Δ, .and φ ψ) [(Δ, φ), (Δ, ψ)]
  | topL (C : BunchCtx A) (χ : BIFormula A) :
      LBIStrictRule A (C.fill (.form .top), χ) [(C.fill .aunit, χ)]
  | orL (C : BunchCtx A) (φ ψ χ : BIFormula A) :
      LBIStrictRule A (C.fill (.form (.or φ ψ)), χ) [(C.fill (.form φ), χ), (C.fill (.form ψ), χ)]
  | orR1 (Δ : Bunch A) (φ ψ : BIFormula A) : LBIStrictRule A (Δ, .or φ ψ) [(Δ, φ)]
  | orR2 (Δ : Bunch A) (φ ψ : BIFormula A) : LBIStrictRule A (Δ, .or φ ψ) [(Δ, ψ)]
  | impL (C : BunchCtx A) (Δ : Bunch A) (φ ψ χ : BIFormula A) :
      LBIStrictRule A (C.fill (.add Δ (.form (.imp φ ψ))), χ)
        [(Δ, φ), (C.fill (.add Δ (.form ψ)), χ)]
  | impR (Δ : Bunch A) (φ ψ : BIFormula A) : LBIStrictRule A (Δ, .imp φ ψ) [(.add Δ (.form φ), ψ)]
  | weak (C : BunchCtx A) (Δ₁ Δ₂ : Bunch A) (χ : BIFormula A) :
      LBIStrictRule A (C.fill (.add Δ₁ Δ₂), χ) [(C.fill Δ₁, χ)]
  | exch {Δ Δ' : Bunch A} (h : BunchEquiv Δ Δ') (χ : BIFormula A) :
      LBIStrictRule A (Δ', χ) [(Δ, χ)]
  | cont (C : BunchCtx A) (Δ : Bunch A) (χ : BIFormula A) :
      LBIStrictRule A (C.fill Δ, χ) [(C.fill (.add Δ Δ), χ)]

/-- Inference rule of `LBI` relaxed modulo coherent equivalence `BunchEquiv` on bunches
(`main.tex`, lines 135–142 and 207). -/
def LBIRuleModEquiv (A : Type*) : SeqRule (Bunch A × BIFormula A) :=
  fun s ps => ∃ s' ps', LBIStrictRule A s' ps' ∧ BunchEquiv s'.1 s.1 ∧ s'.2 = s.2 ∧
    List.Forall₂ (fun p p' => BunchEquiv p.1 p'.1 ∧ p.2 = p'.2) ps ps'

/-- `SeqCalculus` packaging of `LBI` modulo coherent bunch equivalence (`LBIRuleModEquiv`). -/
def lbiCalculusModEquiv (A : Type*) : SeqCalculus (Bunch A × BIFormula A) where
  rules := {LBIRuleModEquiv A}
  hasAxiom := ⟨LBIRuleModEquiv A, rfl, (.munit, .mtop),
    ⟨(.munit, .mtop), [], .mtopR, .refl _, rfl, .nil⟩⟩

/-- Closed `LBI` proof trees modulo coherent bunch equivalence (`IsSeqProof` for
`lbiCalculusModEquiv`). -/
def IsLBISeqProofModEquiv {A : Type*} (t : SeqTree (Bunch A × BIFormula A)) : Prop :=
  IsSeqProof (lbiCalculusModEquiv A) t

private lemma modEquiv_step0 {A : Type*} {Γ₁ Γ₂ : Bunch A} {φ₁ φ₂ : BIFormula A}
    (hr : LBIStrictRule A (Γ₂, φ₂) []) (h₁ : BunchEquiv Γ₂ Γ₁) (h₂ : φ₂ = φ₁) :
    IsLBISeqProofModEquiv (.node (Γ₁, φ₁) []) :=
  .step _ rfl ⟨(Γ₂, φ₂), [], hr, h₁, h₂, .nil⟩ (fun _ hm => nomatch hm)

private lemma modEquiv_step1 {A : Type*} {Γ₁ Γ₂ : Bunch A} {φ₁ φ₂ : BIFormula A}
    {p₁' : Bunch A × BIFormula A} {t₁ : SeqTree (Bunch A × BIFormula A)}
    (hr : LBIStrictRule A (Γ₂, φ₂) [p₁']) (hs₁ : BunchEquiv Γ₂ Γ₁) (hs₂ : φ₂ = φ₁)
    (hp₁ : BunchEquiv t₁.root.1 p₁'.1) (hp₁₂ : t₁.root.2 = p₁'.2)
    (ht₁ : IsLBISeqProofModEquiv t₁) : IsLBISeqProofModEquiv (.node (Γ₁, φ₁) [t₁]) :=
  .step _ rfl ⟨(Γ₂, φ₂), [p₁'], hr, hs₁, hs₂, .cons ⟨hp₁, hp₁₂⟩ .nil⟩
    (fun _ hc => by rcases List.mem_singleton.mp hc with rfl; exact ht₁)

private lemma modEquiv_step2 {A : Type*} {Γ₁ Γ₂ : Bunch A} {φ₁ φ₂ : BIFormula A}
    {p₁' p₂' : Bunch A × BIFormula A} {t₁ t₂ : SeqTree (Bunch A × BIFormula A)}
    (hr : LBIStrictRule A (Γ₂, φ₂) [p₁', p₂']) (hs₁ : BunchEquiv Γ₂ Γ₁) (hs₂ : φ₂ = φ₁)
    (hp₁ : BunchEquiv t₁.root.1 p₁'.1) (hp₁₂ : t₁.root.2 = p₁'.2)
    (hp₂ : BunchEquiv t₂.root.1 p₂'.1) (hp₂₂ : t₂.root.2 = p₂'.2)
    (ht₁ : IsLBISeqProofModEquiv t₁) (ht₂ : IsLBISeqProofModEquiv t₂) :
    IsLBISeqProofModEquiv (.node (Γ₁, φ₁) [t₁, t₂]) :=
  .step _ rfl ⟨(Γ₂, φ₂), [p₁', p₂'], hr, hs₁, hs₂, .cons ⟨hp₁, hp₁₂⟩ (.cons ⟨hp₂, hp₂₂⟩ .nil)⟩
    (fun _ hc => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ht₁
      · rcases List.mem_singleton.mp hc' with rfl; exact ht₂)

private lemma strict_step1 {A : Type*} {s : Bunch A × BIFormula A}
    {t₁ : SeqTree (Bunch A × BIFormula A)} (hr : LBIStrictRule A s [t₁.root])
    (ht₁ : IsLBISeqProofModEquiv t₁) : IsLBISeqProofModEquiv (.node s [t₁]) :=
  modEquiv_step1 hr (.refl _) rfl (.refl _) rfl ht₁

private lemma strict_step2 {A : Type*} {s : Bunch A × BIFormula A}
    {t₁ t₂ : SeqTree (Bunch A × BIFormula A)} (hr : LBIStrictRule A s [t₁.root, t₂.root])
    (ht₁ : IsLBISeqProofModEquiv t₁) (ht₂ : IsLBISeqProofModEquiv t₂) :
    IsLBISeqProofModEquiv (.node s [t₁, t₂]) :=
  modEquiv_step2 hr (.refl _) rfl (.refl _) rfl (.refl _) rfl ht₁ ht₂

/-- Every `LBI` derivation `D` projects via `LBIDeriv.toTree` to a valid `LBI` proof tree modulo
coherent bunch equivalence. -/
theorem LBIDeriv.isLBISeqProofModEquiv_toTree {A : Type*} {Γ : Bunch A} {φ : BIFormula A}
    (D : LBIDeriv Γ φ) : IsLBISeqProofModEquiv D.toTree := by
  induction D with
  | taut φ => exact modEquiv_step0 (.taut φ) (.refl _) rfl
  | botL C φ => exact modEquiv_step0 (.botL C φ) (.refl _) rfl
  | mtopR => exact modEquiv_step0 .mtopR (.refl _) rfl
  | topR => exact modEquiv_step0 .topR (.refl _) rfl
  | @wandL C Δ Δ' φ ψ χ _ _ h₁ h₂ =>
      exact strict_step2 (by simpa using LBIStrictRule.wandL C Δ Δ' φ ψ χ) h₁ h₂
  | @wandR Δ φ ψ _ h => exact strict_step1 (by simpa using LBIStrictRule.wandR Δ φ ψ) h
  | @sepL C φ ψ χ _ h => exact strict_step1 (by simpa using LBIStrictRule.sepL C φ ψ χ) h
  | @sepR Δ Δ' φ ψ _ _ h₁ h₂ =>
      exact strict_step2 (by simpa using LBIStrictRule.sepR Δ Δ' φ ψ) h₁ h₂
  | @mtopL C χ _ h => exact strict_step1 (by simpa using LBIStrictRule.mtopL C χ) h
  | @andL C φ ψ χ _ h => exact strict_step1 (by simpa using LBIStrictRule.andL C φ ψ χ) h
  | @andR Δ φ ψ _ _ h₁ h₂ => exact strict_step2 (by simpa using LBIStrictRule.andR Δ φ ψ) h₁ h₂
  | @topL C χ _ h => exact strict_step1 (by simpa using LBIStrictRule.topL C χ) h
  | @orL C φ ψ χ _ _ h₁ h₂ => exact strict_step2 (by simpa using LBIStrictRule.orL C φ ψ χ) h₁ h₂
  | @orR1 Δ φ ψ _ h => exact strict_step1 (by simpa using LBIStrictRule.orR1 Δ φ ψ) h
  | @orR2 Δ φ ψ _ h => exact strict_step1 (by simpa using LBIStrictRule.orR2 Δ φ ψ) h
  | @impL C Δ φ ψ χ _ _ h₁ h₂ =>
      exact strict_step2 (by simpa using LBIStrictRule.impL C Δ φ ψ χ) h₁ h₂
  | @impR Δ φ ψ _ h => exact strict_step1 (by simpa using LBIStrictRule.impR Δ φ ψ) h
  | @weak C Δ₁ Δ₂ χ _ h => exact strict_step1 (by simpa using LBIStrictRule.weak C Δ₁ Δ₂ χ) h
  | @exch _ _ χ e _ h => exact strict_step1 (by simpa using LBIStrictRule.exch e χ) h
  | @cont C Δ χ _ h => exact strict_step1 (by simpa using LBIStrictRule.cont C Δ χ) h

private lemma lbiStrictRule_toLBIDeriv {A : Type*} {s : Bunch A × BIFormula A}
    {ps : List (Bunch A × BIFormula A)} (h : LBIStrictRule A s ps)
    (hp : ∀ p ∈ ps, Nonempty (LBIDeriv p.1 p.2)) : Nonempty (LBIDeriv s.1 s.2) := by
  have g1 : ∀ {p₁ : Bunch A × BIFormula A},
      (∀ p ∈ [p₁], Nonempty (LBIDeriv p.1 p.2)) → Nonempty (LBIDeriv p₁.1 p₁.2) :=
    fun f => f _ List.mem_cons_self
  have g2 : ∀ {p₁ p₂ : Bunch A × BIFormula A}, (∀ p ∈ [p₁, p₂], Nonempty (LBIDeriv p.1 p.2)) →
      Nonempty (LBIDeriv p₁.1 p₁.2) ∧ Nonempty (LBIDeriv p₂.1 p₂.2) :=
    fun f => ⟨f _ List.mem_cons_self, f _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  cases h with
  | taut φ => exact ⟨.taut φ⟩ | botL C φ => exact ⟨.botL C φ⟩
  | mtopR => exact ⟨.mtopR⟩ | topR => exact ⟨.topR⟩
  | wandL C => obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := g2 hp; exact ⟨.wandL C d₁ d₂⟩
  | wandR => obtain ⟨d₁⟩ := g1 hp; exact ⟨.wandR d₁⟩
  | sepL C => obtain ⟨d₁⟩ := g1 hp; exact ⟨.sepL C d₁⟩
  | sepR => obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := g2 hp; exact ⟨.sepR d₁ d₂⟩
  | mtopL C => obtain ⟨d₁⟩ := g1 hp; exact ⟨.mtopL C d₁⟩
  | andL C => obtain ⟨d₁⟩ := g1 hp; exact ⟨.andL C d₁⟩
  | andR => obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := g2 hp; exact ⟨.andR d₁ d₂⟩
  | topL C => obtain ⟨d₁⟩ := g1 hp; exact ⟨.topL C d₁⟩
  | orL C => obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := g2 hp; exact ⟨.orL C d₁ d₂⟩
  | orR1 => obtain ⟨d₁⟩ := g1 hp; exact ⟨.orR1 d₁⟩
  | orR2 => obtain ⟨d₁⟩ := g1 hp; exact ⟨.orR2 d₁⟩
  | impL C => obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := g2 hp; exact ⟨.impL C d₁ d₂⟩
  | impR => obtain ⟨d₁⟩ := g1 hp; exact ⟨.impR d₁⟩
  | weak C => obtain ⟨d₁⟩ := g1 hp; exact ⟨.weak C d₁⟩
  | exch e => obtain ⟨d₁⟩ := g1 hp; exact ⟨.exch e d₁⟩
  | cont C => obtain ⟨d₁⟩ := g1 hp; exact ⟨.cont C d₁⟩

private lemma forall₂_transport_lbiDeriv {A : Type*} {ps ps' : List (Bunch A × BIFormula A)}
    (h : List.Forall₂ (fun p p' => BunchEquiv p.1 p'.1 ∧ p.2 = p'.2) ps ps')
    (hp : ∀ p ∈ ps, Nonempty (LBIDeriv p.1 p.2)) : ∀ p' ∈ ps', Nonempty (LBIDeriv p'.1 p'.2) := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons hh _ ih =>
      intro q hq; rcases List.mem_cons.mp hq with rfl | hmem
      · obtain ⟨d⟩ := hp _ List.mem_cons_self; exact ⟨hh.2 ▸ .exch hh.1 d⟩
      · exact ih (fun p hm => hp p (List.mem_cons_of_mem _ hm)) q hmem

/-- Every closed sequent tree satisfying `IsLBISeqProofModEquiv` induces a genuine `LBIDeriv`
derivation of its root sequent by inserting explicit `exch` steps where needed. -/
theorem IsLBISeqProofModEquiv.toLBIDeriv {A : Type*} {t : SeqTree (Bunch A × BIFormula A)}
    (ht : IsLBISeqProofModEquiv t) : Nonempty (LBIDeriv t.root.1 t.root.2) := by
  induction ht with
  | @step s ts r hr happ _ ih =>
      rcases Set.mem_singleton_iff.mp hr with rfl
      obtain ⟨s', ps', hstrict, hs₁, hs₂, hps⟩ := happ
      have hts : ∀ p ∈ ts.map SeqTree.root, Nonempty (LBIDeriv p.1 p.2) := by
        intro p hp; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp; exact ih c hc
      obtain ⟨d'⟩ := lbiStrictRule_toLBIDeriv hstrict (forall₂_transport_lbiDeriv hps hts)
      simpa only [SeqTree.root_node] using ⟨hs₂ ▸ LBIDeriv.exch hs₁ d'⟩

/-- Soundness of `IsLBISeqProofModEquiv` with respect to `LBIProves`. -/
theorem IsLBISeqProofModEquiv.lbiProves {A : Type*} {t : SeqTree (Bunch A × BIFormula A)}
    (ht : IsLBISeqProofModEquiv t) : LBIProves t.root.1 t.root.2 :=
  ht.toLBIDeriv

/-! ### Reduction Calculus `LBI_B` and Harland–Pym Faithfulness -/

/-- Reduction trees of the Boolean-annotated sequent calculus `LBI_B`. -/
inductive LBIBReduction {A X : Type*} : AnnBunch A X → BIFormula A → Type _
  | taut (C : AnnBunchCtx A X) (φ : BIFormula A) (e : BoolExpr X) :
      LBIBReduction (C.fill (.form φ e)) φ
  | botL (C : AnnBunchCtx A X) (φ : BIFormula A) (e : BoolExpr X) :
      LBIBReduction (C.fill (.form .bot e)) φ
  | mtopR (C : AnnBunchCtx A X) (e : BoolExpr X) : LBIBReduction (C.fill (.munit e)) .mtop
  | topR (C : AnnBunchCtx A X) (e : BoolExpr X) : LBIBReduction (C.fill (.aunit e)) .top
  | wandL (C M : AnnBunchCtx A X) {Δ : AnnBunch A X} {φ ψ χ : BIFormula A} {e : BoolExpr X}
      (V : List X) (hV : V.length = Δ.mulWidth) :
      LBIBReduction (Δ.mulPos V) φ → LBIBReduction (C.fill (.mul (Δ.mulNeg V) (.form ψ e))) χ →
      LBIBReduction (C.fill (.mul Δ (M.fill (.form (.wand φ ψ) e)))) χ
  | wandR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (e : BoolExpr X) :
      LBIBReduction (.mul Δ (.form φ e)) ψ → LBIBReduction Δ (.wand φ ψ)
  | sepL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X} :
      LBIBReduction (C.fill (.mul (.form φ e) (.form ψ e))) χ →
      LBIBReduction (C.fill (.form (.sep φ ψ) e)) χ
  | sepR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (V : List X) (hV : V.length = Δ.mulWidth) :
      LBIBReduction (Δ.mulPos V) φ → LBIBReduction (Δ.mulNeg V) ψ → LBIBReduction Δ (.sep φ ψ)
  | mtopL (C : AnnBunchCtx A X) {χ : BIFormula A} {e : BoolExpr X} :
      LBIBReduction (C.fill (.munit e)) χ → LBIBReduction (C.fill (.form .mtop e)) χ
  | andL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X} :
      LBIBReduction (C.fill (.add (.form φ e) (.form ψ e) e)) χ →
      LBIBReduction (C.fill (.form (.and φ ψ) e)) χ
  | andR {Δ : AnnBunch A X} {φ ψ : BIFormula A} :
      LBIBReduction Δ φ → LBIBReduction Δ ψ → LBIBReduction Δ (.and φ ψ)
  | topL (C : AnnBunchCtx A X) {χ : BIFormula A} {e : BoolExpr X} :
      LBIBReduction (C.fill (.aunit e)) χ → LBIBReduction (C.fill (.form .top e)) χ
  | orL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X} :
      LBIBReduction (C.fill (.form φ e)) χ → LBIBReduction (C.fill (.form ψ e)) χ →
      LBIBReduction (C.fill (.form (.or φ ψ) e)) χ
  | orR1 {Δ : AnnBunch A X} {φ ψ : BIFormula A} : LBIBReduction Δ φ → LBIBReduction Δ (.or φ ψ)
  | orR2 {Δ : AnnBunch A X} {φ ψ : BIFormula A} : LBIBReduction Δ ψ → LBIBReduction Δ (.or φ ψ)
  | impL (C M : AnnBunchCtx A X) {Δ : AnnBunch A X} {φ ψ χ : BIFormula A} {e e₀ : BoolExpr X} :
      LBIBReduction Δ φ → LBIBReduction (C.fill (.add Δ (.form ψ e) e₀)) χ →
      LBIBReduction (C.fill (.add Δ (M.fill (.form (.imp φ ψ) e)) e₀)) χ
  | impR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (e e₀ : BoolExpr X) :
      LBIBReduction (.add Δ (.form φ e) e₀) ψ → LBIBReduction Δ (.imp φ ψ)
  | weak (C : AnnBunchCtx A X) {Δ₁ Δ₂ : AnnBunch A X} {χ : BIFormula A} {e : BoolExpr X} :
      LBIBReduction (C.fill Δ₁) χ → LBIBReduction (C.fill (.add Δ₁ Δ₂ e)) χ
  | exch {Δ Δ' : AnnBunch A X} {χ : BIFormula A} {cs : List (BoolConstraint X)}
      (h : AnnCondEquiv cs Δ Δ') : LBIBReduction Δ' χ → LBIBReduction Δ χ
  | cont (C : AnnBunchCtx A X) {Δ : AnnBunch A X} {χ : BIFormula A} (e : BoolExpr X) :
      LBIBReduction (C.fill (.add Δ Δ e)) χ → LBIBReduction (C.fill Δ) χ

namespace LBIBReduction

variable {A X : Type*}

/-- Boolean constraint list generated by an `LBI_B` reduction tree. -/
@[expose] def constraints : {Δ : AnnBunch A X} → {φ : BIFormula A} →
    LBIBReduction Δ φ → List (BoolConstraint X)
  | _, _, .taut C _ e | _, _, .mtopR C e | _, _, .topR C e => C.mulHoleConstraints (.eq e .one)
  | _, _, .botL C _ e => .eq e .one :: C.activeConstraints
  | _, _, @wandL _ _ C M _ _ _ _ e _ _ R₁ R₂ =>
      M.mulHoleConstraints (.eq e .one) ++ C.activeConstraints ++ R₁.constraints ++ R₂.constraints
  | _, _, .wandR e R₁ => .eq e .one :: R₁.constraints
  | _, _, @sepL _ _ C _ _ _ e R₁ | _, _, @mtopL _ _ C _ e R₁ |
    _, _, @andL _ _ C _ _ _ e R₁ | _, _, @topL _ _ C _ e R₁ |
    _, _, @weak _ _ C _ _ _ e R₁ | _, _, .cont C e R₁ =>
      .eq e .one :: (C.activeConstraints ++ R₁.constraints)
  | _, _, .sepR _ _ R₁ R₂ | _, _, .andR R₁ R₂ => R₁.constraints ++ R₂.constraints
  | _, _, @orL _ _ C _ _ _ e R₁ R₂ =>
      .eq e .one :: (C.activeConstraints ++ R₁.constraints ++ R₂.constraints)
  | _, _, .orR1 R₁ | _, _, .orR2 R₁ => R₁.constraints
  | _, _, @impL _ _ C M _ _ _ _ e e₀ R₁ R₂ =>
      M.mulHoleConstraints (.eq e .one) ++ (.eq e₀ .one :: C.activeConstraints) ++
        R₁.constraints ++ R₂.constraints
  | _, _, .impR e e₀ R₁ => .eq e .one :: .eq e₀ .one :: R₁.constraints
  | _, _, @exch _ _ _ _ _ cs _ R₁ => cs ++ R₁.constraints

theorem constraints_taut (C : AnnBunchCtx A X) (φ : BIFormula A) (e : BoolExpr X) :
    (taut C φ e).constraints = C.mulHoleConstraints (.eq e .one) := rfl

theorem constraints_botL (C : AnnBunchCtx A X) (φ : BIFormula A) (e : BoolExpr X) :
    (botL C φ e).constraints = .eq e .one :: C.activeConstraints := rfl

theorem constraints_mtopR (C : AnnBunchCtx A X) (e : BoolExpr X) :
    (mtopR C e).constraints = C.mulHoleConstraints (.eq e .one) := rfl

theorem constraints_topR (C : AnnBunchCtx A X) (e : BoolExpr X) :
    (topR C e).constraints = C.mulHoleConstraints (.eq e .one) := rfl

theorem constraints_wandL (C M : AnnBunchCtx A X) {Δ : AnnBunch A X} {φ ψ χ : BIFormula A}
    {e : BoolExpr X} (V : List X) (hV : V.length = Δ.mulWidth)
    (R₁ : LBIBReduction (Δ.mulPos V) φ)
    (R₂ : LBIBReduction (C.fill (.mul (Δ.mulNeg V) (.form ψ e))) χ) :
    (wandL C M V hV R₁ R₂).constraints =
      M.mulHoleConstraints (.eq e .one) ++ C.activeConstraints ++
        R₁.constraints ++ R₂.constraints := rfl

theorem constraints_wandR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (e : BoolExpr X)
    (R₁ : LBIBReduction (.mul Δ (.form φ e)) ψ) :
    (wandR e R₁).constraints = .eq e .one :: R₁.constraints := rfl

theorem constraints_sepL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.mul (.form φ e) (.form ψ e))) χ) :
    (sepL C R₁).constraints = .eq e .one :: (C.activeConstraints ++ R₁.constraints) := rfl

theorem constraints_sepR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (V : List X)
    (hV : V.length = Δ.mulWidth) (R₁ : LBIBReduction (Δ.mulPos V) φ)
    (R₂ : LBIBReduction (Δ.mulNeg V) ψ) :
    (sepR V hV R₁ R₂).constraints = R₁.constraints ++ R₂.constraints := rfl

theorem constraints_mtopL (C : AnnBunchCtx A X) {χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.munit e)) χ) :
    (mtopL C R₁).constraints = .eq e .one :: (C.activeConstraints ++ R₁.constraints) := rfl

theorem constraints_andL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.add (.form φ e) (.form ψ e) e)) χ) :
    (andL C R₁).constraints = .eq e .one :: (C.activeConstraints ++ R₁.constraints) := rfl

theorem constraints_andR {Δ : AnnBunch A X} {φ ψ : BIFormula A}
    (R₁ : LBIBReduction Δ φ) (R₂ : LBIBReduction Δ ψ) :
    (andR R₁ R₂).constraints = R₁.constraints ++ R₂.constraints := rfl

theorem constraints_topL (C : AnnBunchCtx A X) {χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.aunit e)) χ) :
    (topL C R₁).constraints = .eq e .one :: (C.activeConstraints ++ R₁.constraints) := rfl

theorem constraints_orL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.form φ e)) χ)
    (R₂ : LBIBReduction (C.fill (.form ψ e)) χ) :
    (orL C R₁ R₂).constraints =
      .eq e .one :: (C.activeConstraints ++ R₁.constraints ++ R₂.constraints) := rfl

theorem constraints_orR1 {Δ : AnnBunch A X} {φ ψ : BIFormula A} (R₁ : LBIBReduction Δ φ) :
    (orR1 (ψ := ψ) R₁).constraints = R₁.constraints := rfl

theorem constraints_orR2 {Δ : AnnBunch A X} {φ ψ : BIFormula A} (R₁ : LBIBReduction Δ ψ) :
    (orR2 (φ := φ) R₁).constraints = R₁.constraints := rfl

theorem constraints_impL (C M : AnnBunchCtx A X) {Δ : AnnBunch A X} {φ ψ χ : BIFormula A}
    {e e₀ : BoolExpr X} (R₁ : LBIBReduction Δ φ)
    (R₂ : LBIBReduction (C.fill (.add Δ (.form ψ e) e₀)) χ) :
    (impL C M R₁ R₂).constraints =
      M.mulHoleConstraints (.eq e .one) ++ (.eq e₀ .one :: C.activeConstraints) ++
        R₁.constraints ++ R₂.constraints := rfl

theorem constraints_impR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (e e₀ : BoolExpr X)
    (R₁ : LBIBReduction (.add Δ (.form φ e) e₀) ψ) :
    (impR e e₀ R₁).constraints = .eq e .one :: .eq e₀ .one :: R₁.constraints := rfl

theorem constraints_weak (C : AnnBunchCtx A X) {Δ₁ Δ₂ : AnnBunch A X} {χ : BIFormula A}
    {e : BoolExpr X} (R₁ : LBIBReduction (C.fill Δ₁) χ) :
    (weak C (Δ₂ := Δ₂) (e := e) R₁).constraints =
      .eq e .one :: (C.activeConstraints ++ R₁.constraints) := rfl

theorem constraints_exch {Δ Δ' : AnnBunch A X} {χ : BIFormula A} {cs : List (BoolConstraint X)}
    (h : AnnCondEquiv cs Δ Δ') (R₁ : LBIBReduction Δ' χ) :
    (exch h R₁).constraints = cs ++ R₁.constraints := rfl

theorem constraints_cont (C : AnnBunchCtx A X) {Δ : AnnBunch A X} {χ : BIFormula A}
    (e : BoolExpr X) (R₁ : LBIBReduction (C.fill (.add Δ Δ e)) χ) :
    (cont C e R₁).constraints = .eq e .one :: (C.activeConstraints ++ R₁.constraints) := rfl

/-- Underlying annotated sequent tree of an `LBI_B` reduction, erasing side-condition constraints
and labeling each node by `(Δ, φ)`. -/
@[expose] def toTree : {Δ : AnnBunch A X} → {φ : BIFormula A} →
    LBIBReduction Δ φ → SeqTree (AnnBunch A X × BIFormula A)
  | _, _, @taut _ _ C φ e => .node (C.fill (.form φ e), φ) []
  | _, _, @botL _ _ C φ e => .node (C.fill (.form .bot e), φ) []
  | _, _, @mtopR _ _ C e => .node (C.fill (.munit e), .mtop) []
  | _, _, @topR _ _ C e => .node (C.fill (.aunit e), .top) []
  | _, _, @wandL _ _ C M Δ φ ψ χ e _ _ R₁ R₂ =>
      .node (C.fill (.mul Δ (M.fill (.form (.wand φ ψ) e))), χ) [R₁.toTree, R₂.toTree]
  | _, _, @wandR _ _ Δ φ ψ _ R₁ => .node (Δ, .wand φ ψ) [R₁.toTree]
  | _, _, @sepL _ _ C φ ψ χ e R₁ => .node (C.fill (.form (.sep φ ψ) e), χ) [R₁.toTree]
  | _, _, @sepR _ _ Δ φ ψ _ _ R₁ R₂ => .node (Δ, .sep φ ψ) [R₁.toTree, R₂.toTree]
  | _, _, @mtopL _ _ C χ e R₁ => .node (C.fill (.form .mtop e), χ) [R₁.toTree]
  | _, _, @andL _ _ C φ ψ χ e R₁ => .node (C.fill (.form (.and φ ψ) e), χ) [R₁.toTree]
  | _, _, @andR _ _ Δ φ ψ R₁ R₂ => .node (Δ, .and φ ψ) [R₁.toTree, R₂.toTree]
  | _, _, @topL _ _ C χ e R₁ => .node (C.fill (.form .top e), χ) [R₁.toTree]
  | _, _, @orL _ _ C φ ψ χ e R₁ R₂ => .node (C.fill (.form (.or φ ψ) e), χ) [R₁.toTree, R₂.toTree]
  | _, _, @orR1 _ _ Δ φ ψ R₁ => .node (Δ, .or φ ψ) [R₁.toTree]
  | _, _, @orR2 _ _ Δ φ ψ R₁ => .node (Δ, .or φ ψ) [R₁.toTree]
  | _, _, @impL _ _ C M Δ φ ψ χ e e₀ R₁ R₂ =>
      .node (C.fill (.add Δ (M.fill (.form (.imp φ ψ) e)) e₀), χ) [R₁.toTree, R₂.toTree]
  | _, _, @impR _ _ Δ φ ψ _ _ R₁ => .node (Δ, .imp φ ψ) [R₁.toTree]
  | _, _, @weak _ _ C Δ₁ Δ₂ χ e R₁ => .node (C.fill (.add Δ₁ Δ₂ e), χ) [R₁.toTree]
  | _, _, @exch _ _ Δ _ χ _ _ R₁ => .node (Δ, χ) [R₁.toTree]
  | _, _, @cont _ _ C Δ χ _ R₁ => .node (C.fill Δ, χ) [R₁.toTree]

/-- The root label of `R.toTree` is the root annotated sequent `(Δ, φ)`. -/
@[simp] theorem root_toTree {Δ : AnnBunch A X} {φ : BIFormula A} (R : LBIBReduction Δ φ) :
    R.toTree.root = (Δ, φ) := by
  cases R <;> rfl

theorem toTree_taut (C : AnnBunchCtx A X) (φ : BIFormula A) (e : BoolExpr X) :
    (taut C φ e).toTree = .node (C.fill (.form φ e), φ) [] := rfl

theorem toTree_botL (C : AnnBunchCtx A X) (φ : BIFormula A) (e : BoolExpr X) :
    (botL C φ e).toTree = .node (C.fill (.form .bot e), φ) [] := rfl

theorem toTree_mtopR (C : AnnBunchCtx A X) (e : BoolExpr X) :
    (mtopR C e).toTree = .node (C.fill (.munit e), .mtop) [] := rfl

theorem toTree_topR (C : AnnBunchCtx A X) (e : BoolExpr X) :
    (topR C e).toTree = .node (C.fill (.aunit e), .top) [] := rfl

theorem toTree_wandL (C M : AnnBunchCtx A X) {Δ : AnnBunch A X} {φ ψ χ : BIFormula A}
    {e : BoolExpr X} (V : List X) (hV : V.length = Δ.mulWidth)
    (R₁ : LBIBReduction (Δ.mulPos V) φ)
    (R₂ : LBIBReduction (C.fill (.mul (Δ.mulNeg V) (.form ψ e))) χ) :
    (wandL C M V hV R₁ R₂).toTree =
      .node (C.fill (.mul Δ (M.fill (.form (.wand φ ψ) e))), χ) [R₁.toTree, R₂.toTree] := rfl

theorem toTree_wandR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (e : BoolExpr X)
    (R₁ : LBIBReduction (.mul Δ (.form φ e)) ψ) :
    (wandR e R₁).toTree = .node (Δ, .wand φ ψ) [R₁.toTree] := rfl

theorem toTree_sepL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.mul (.form φ e) (.form ψ e))) χ) :
    (sepL C R₁).toTree = .node (C.fill (.form (.sep φ ψ) e), χ) [R₁.toTree] := rfl

theorem toTree_sepR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (V : List X)
    (hV : V.length = Δ.mulWidth) (R₁ : LBIBReduction (Δ.mulPos V) φ)
    (R₂ : LBIBReduction (Δ.mulNeg V) ψ) :
    (sepR V hV R₁ R₂).toTree = .node (Δ, .sep φ ψ) [R₁.toTree, R₂.toTree] := rfl

theorem toTree_mtopL (C : AnnBunchCtx A X) {χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.munit e)) χ) :
    (mtopL C R₁).toTree = .node (C.fill (.form .mtop e), χ) [R₁.toTree] := rfl

theorem toTree_andL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.add (.form φ e) (.form ψ e) e)) χ) :
    (andL C R₁).toTree = .node (C.fill (.form (.and φ ψ) e), χ) [R₁.toTree] := rfl

theorem toTree_andR {Δ : AnnBunch A X} {φ ψ : BIFormula A}
    (R₁ : LBIBReduction Δ φ) (R₂ : LBIBReduction Δ ψ) :
    (andR R₁ R₂).toTree = .node (Δ, .and φ ψ) [R₁.toTree, R₂.toTree] := rfl

theorem toTree_topL (C : AnnBunchCtx A X) {χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.aunit e)) χ) :
    (topL C R₁).toTree = .node (C.fill (.form .top e), χ) [R₁.toTree] := rfl

theorem toTree_orL (C : AnnBunchCtx A X) {φ ψ χ : BIFormula A} {e : BoolExpr X}
    (R₁ : LBIBReduction (C.fill (.form φ e)) χ)
    (R₂ : LBIBReduction (C.fill (.form ψ e)) χ) :
    (orL C R₁ R₂).toTree = .node (C.fill (.form (.or φ ψ) e), χ) [R₁.toTree, R₂.toTree] := rfl

theorem toTree_orR1 {Δ : AnnBunch A X} {φ ψ : BIFormula A} (R₁ : LBIBReduction Δ φ) :
    (orR1 (ψ := ψ) R₁).toTree = .node (Δ, .or φ ψ) [R₁.toTree] := rfl

theorem toTree_orR2 {Δ : AnnBunch A X} {φ ψ : BIFormula A} (R₁ : LBIBReduction Δ ψ) :
    (orR2 (φ := φ) R₁).toTree = .node (Δ, .or φ ψ) [R₁.toTree] := rfl

theorem toTree_impL (C M : AnnBunchCtx A X) {Δ : AnnBunch A X} {φ ψ χ : BIFormula A}
    {e e₀ : BoolExpr X} (R₁ : LBIBReduction Δ φ)
    (R₂ : LBIBReduction (C.fill (.add Δ (.form ψ e) e₀)) χ) :
    (impL C M R₁ R₂).toTree =
      .node (C.fill (.add Δ (M.fill (.form (.imp φ ψ) e)) e₀), χ) [R₁.toTree, R₂.toTree] := rfl

theorem toTree_impR {Δ : AnnBunch A X} {φ ψ : BIFormula A} (e e₀ : BoolExpr X)
    (R₁ : LBIBReduction (.add Δ (.form φ e) e₀) ψ) :
    (impR e e₀ R₁).toTree = .node (Δ, .imp φ ψ) [R₁.toTree] := rfl

theorem toTree_weak (C : AnnBunchCtx A X) {Δ₁ Δ₂ : AnnBunch A X} {χ : BIFormula A}
    {e : BoolExpr X} (R₁ : LBIBReduction (C.fill Δ₁) χ) :
    (weak C (Δ₂ := Δ₂) (e := e) R₁).toTree =
      .node (C.fill (.add Δ₁ Δ₂ e), χ) [R₁.toTree] := rfl

theorem toTree_exch {Δ Δ' : AnnBunch A X} {χ : BIFormula A} {cs : List (BoolConstraint X)}
    (h : AnnCondEquiv cs Δ Δ') (R₁ : LBIBReduction Δ' χ) :
    (exch h R₁).toTree = .node (Δ, χ) [R₁.toTree] := rfl

theorem toTree_cont (C : AnnBunchCtx A X) {Δ : AnnBunch A X} {χ : BIFormula A}
    (e : BoolExpr X) (R₁ : LBIBReduction (C.fill (.add Δ Δ e)) χ) :
    (cont C e R₁).toTree = .node (C.fill Δ, χ) [R₁.toTree] := rfl

/-- Valuation `ν_I(R)` of an `LBI_B` reduction tree under `I : X → Bool`, acting on each sequent
occurring in `R` via `AnnBunch.evalBunch I` and removing the constraints (`main.tex`, line 380). -/
@[expose] def evalTree (I : X → Bool) {Δ : AnnBunch A X} {φ : BIFormula A} (R : LBIBReduction Δ φ) :
    SeqTree (Bunch A × BIFormula A) :=
  R.toTree.map (fun s => (s.1.evalBunch I, s.2))

/-- Definitional expansion of `LBIBReduction.evalTree`. -/
theorem evalTree_def (I : X → Bool) {Δ : AnnBunch A X} {φ : BIFormula A} (R : LBIBReduction Δ φ) :
    R.evalTree I = R.toTree.map (fun s => (s.1.evalBunch I, s.2)) := rfl

/-- The root label of `R.evalTree I` is `(Δ.evalBunch I, φ)`. -/
@[simp] theorem root_evalTree (I : X → Bool) {Δ : AnnBunch A X} {φ : BIFormula A}
    (R : LBIBReduction Δ φ) : (R.evalTree I).root = (Δ.evalBunch I, φ) := by
  simp [evalTree]

/-- Auxiliary exchange wrapper inserting `.exch` only when the two bunches are syntactically
distinct. -/
noncomputable def exchIfNe {Γ₁ Γ₂ : Bunch A} {φ : BIFormula A}
    (h : BunchEquiv Γ₁ Γ₂) (d : LBIDeriv Γ₁ φ) : LBIDeriv Γ₂ φ := by
  classical
  exact if heq : Γ₁ = Γ₂ then heq ▸ d else .exch h d

private lemma exchIfNe_eq_of_eq {Γ₁ : Bunch A} {φ : BIFormula A}
    (h : BunchEquiv Γ₁ Γ₁) (d : LBIDeriv Γ₁ φ) :
    exchIfNe h d = d := by
  classical
  simp [exchIfNe]

/-- Helper evaluating a multiplicative-context leaf axiom in `LBI_B`. -/
noncomputable def evalMulLeaf {I : X → Bool} {C : AnnBunchCtx A X} {Ξ : AnnBunch A X}
    {e : BoolExpr X} {g : Bunch A} {φ : BIFormula A}
    (hc : ∀ c ∈ C.mulHoleConstraints (.eq e .one), BoolConstraint.Holds I c)
    (hξ : e.evalBool I = true → Ξ.eval I = some g) (d : LBIDeriv g φ) :
    LBIDeriv ((C.fill Ξ).evalBunch I) φ :=
  have heq : g = (C.fill Ξ).evalBunch I := by
    simp [AnnBunch.evalBunch_def, C.eval_mulHole_fill_of_constraints I hc hξ]
  heq ▸ d

/-- Helper evaluating a unary context rule in `LBI_B`. -/
noncomputable def evalCtxUnary {I : X → Bool} {C : AnnBunchCtx A X}
    {Ξ₀ Ξ₁ : AnnBunch A X} {e : BoolExpr X} {g₀ g₁ : Bunch A} {χ : BIFormula A}
    {cs : List (BoolConstraint X)}
    (hI : ∀ c ∈ (.eq e .one :: (C.activeConstraints ++ cs)), BoolConstraint.Holds I c)
    (h₀ : e.evalBool I = true → Ξ₀.eval I = some g₀)
    (h₁ : e.evalBool I = true → Ξ₁.eval I = some g₁)
    (step : ∀ C' : BunchCtx A, LBIDeriv (C'.fill g₁) χ → LBIDeriv (C'.fill g₀) χ)
    (d₁ : (∀ c ∈ cs, BoolConstraint.Holds I c) → LBIDeriv ((C.fill Ξ₁).evalBunch I) χ) :
    LBIDeriv ((C.fill Ξ₀).evalBunch I) χ := by
  have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp))
  have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (by simp [h])
  have hcs : ∀ c ∈ cs, c.Holds I := fun c h => hI c (by simp [h])
  have hp : (C.fill Ξ₁).evalBunch I = (C.evalCtx I).fill g₁ := C.evalBunch_fill I hc (h₁ he)
  have hq : (C.fill Ξ₀).evalBunch I = (C.evalCtx I).fill g₀ := C.evalBunch_fill I hc (h₀ he)
  exact hq.symm ▸ step (C.evalCtx I) (hp ▸ d₁ hcs)

private lemma wandL_data {I : X → Bool} {C M : AnnBunchCtx A X} {Δ : AnnBunch A X}
    {φ ψ : BIFormula A} {e : BoolExpr X} {V : List X} (hV : V.length = Δ.mulWidth)
    {cs₁ cs₂ : List (BoolConstraint X)}
    (hI : ∀ c ∈ (M.mulHoleConstraints (.eq e .one) ++ C.activeConstraints ++ cs₁ ++ cs₂),
      c.Holds I) :
    (∀ c ∈ C.activeConstraints, c.Holds I) ∧
    (∀ c ∈ cs₁, c.Holds I) ∧ (∀ c ∈ cs₂, c.Holds I) ∧
    BunchEquiv ((C.fill (.mul (Δ.mulNeg V) (.form ψ e))).evalBunch I)
      ((C.evalCtx I).fill (.mul ((Δ.mulNeg V).evalBunch I) (.form ψ))) ∧
    BunchEquiv
      ((C.evalCtx I).fill (.mul (.mul ((Δ.mulNeg V).evalBunch I) ((Δ.mulPos V).evalBunch I))
        (.form (.wand φ ψ))))
      ((C.fill (.mul Δ (M.fill (.form (.wand φ ψ) e)))).evalBunch I) := by
  simp only [List.mem_append] at hI
  have hM : ∀ c ∈ M.mulHoleConstraints (.eq e .one), c.Holds I :=
    fun c h => hI c (Or.inl (Or.inl (Or.inl h)))
  have hc : ∀ c ∈ C.activeConstraints, c.Holds I :=
    fun c h => hI c (Or.inl (Or.inl (Or.inr h)))
  have he := AnnBunchCtx.mulHole_eq_one_of_mem hM
  have hψ : (.form ψ e : AnnBunch A X).evalBunch I = .form ψ := by
    simp [AnnBunch.evalBunch_def, he]
  have hw := M.eval_mulHole_fill_of_constraints I (Ξ := .form (.wand φ ψ) e)
    (g := .form (.wand φ ψ)) hM (fun he' => by simp [he'])
  refine ⟨hc, fun c h => hI c (Or.inl (Or.inr h)), fun c h => hI c (Or.inr h), ?_, ?_⟩
  · exact (C.evalBunch_fill_general I _ hc).trans ((C.evalCtx I).fill_congr
      (.trans (AnnBunch.evalBunch_mul_equiv I _ _) (.mul_congr_right _ (hψ ▸ .refl _))))
  · refine .trans ((C.evalCtx I).fill_congr (.symm (.trans
      (AnnBunch.evalBunch_mul_equiv I _ _) (.mul_congr (.symm (.trans (.mul_comm _ _)
        (AnnBunch.evalBunch_mulPos_mulNeg_equiv I Δ V hV))) ?_))))
      (.symm (C.evalBunch_fill_general I _ hc))
    simp [AnnBunch.evalBunch_def, hw, BunchEquiv.refl]

private lemma impL_data {I : X → Bool} {C M : AnnBunchCtx A X} {Δ : AnnBunch A X}
    {φ ψ : BIFormula A} {e e₀ : BoolExpr X} {cs₁ cs₂ : List (BoolConstraint X)}
    (hI : ∀ c ∈ (M.mulHoleConstraints (.eq e .one) ++
      (.eq e₀ .one :: C.activeConstraints) ++ cs₁ ++ cs₂), c.Holds I) :
    (∀ c ∈ cs₁, c.Holds I) ∧ (∀ c ∈ cs₂, c.Holds I) ∧
    (C.fill (.add Δ (M.fill (.form (.imp φ ψ) e)) e₀)).evalBunch I =
      (C.evalCtx I).fill (.add (Δ.evalBunch I) (.form (.imp φ ψ))) ∧
    (C.fill (.add Δ (.form ψ e) e₀)).evalBunch I =
      (C.evalCtx I).fill (.add (Δ.evalBunch I) (.form ψ)) := by
  simp only [List.mem_append, List.mem_cons] at hI
  have hM : ∀ c ∈ M.mulHoleConstraints (.eq e .one), c.Holds I :=
    fun c h => hI c (Or.inl (Or.inl (Or.inl h)))
  have he₀ := AnnBunchCtx.evalBool_of_eq_one
    (hI (.eq e₀ .one) (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
  have hc : ∀ c ∈ C.activeConstraints, c.Holds I :=
    fun c h => hI c (Or.inl (Or.inl (Or.inr (Or.inr h))))
  have he := AnnBunchCtx.mulHole_eq_one_of_mem hM
  have hw := M.eval_mulHole_fill_of_constraints I (Ξ := .form (.imp φ ψ) e)
    (g := .form (.imp φ ψ)) hM (fun he' => by simp [he'])
  refine ⟨fun c h => hI c (Or.inl (Or.inr h)), fun c h => hI c (Or.inr h),
    C.evalBunch_fill I hc (by simp [AnnBunch.evalBunch_def, he₀, hw]),
    C.evalBunch_fill I hc (by simp [AnnBunch.evalBunch_def, he, he₀])⟩

private lemma orL_data {I : X → Bool} {C : AnnBunchCtx A X} {φ ψ : BIFormula A}
    {e : BoolExpr X} {cs₁ cs₂ : List (BoolConstraint X)}
    (hI : ∀ c ∈ (.eq e .one :: (C.activeConstraints ++ cs₁ ++ cs₂)), c.Holds I) :
    (∀ c ∈ cs₁, c.Holds I) ∧ (∀ c ∈ cs₂, c.Holds I) ∧
    (C.fill (.form (.or φ ψ) e)).evalBunch I = (C.evalCtx I).fill (.form (.or φ ψ)) ∧
    (C.fill (.form φ e)).evalBunch I = (C.evalCtx I).fill (.form φ) ∧
    (C.fill (.form ψ e)).evalBunch I = (C.evalCtx I).fill (.form ψ) := by
  simp only [List.mem_cons, List.mem_append] at hI
  have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
  have hc : ∀ c ∈ C.activeConstraints, c.Holds I :=
    fun c h => hI c (Or.inr (Or.inl (Or.inl h)))
  exact ⟨fun c h => hI c (Or.inr (Or.inl (Or.inr h))), fun c h => hI c (Or.inr (Or.inr h)),
    C.evalBunch_fill I hc (by simp [he]),
    C.evalBunch_fill I hc (by simp [he]),
    C.evalBunch_fill I hc (by simp [he])⟩

/-- Evaluate a satisfied `LBI_B` reduction tree directly into an exact `LBIDeriv` proof tree. -/
noncomputable def evalDeriv (I : X → Bool) : {Δ : AnnBunch A X} → {φ : BIFormula A} →
    (R : LBIBReduction Δ φ) → (∀ c ∈ R.constraints, c.Holds I) → LBIDeriv (Δ.evalBunch I) φ
  | _, _, .taut _ φ _, hI =>
      evalMulLeaf hI (g := .form φ) (fun he => by simp [he]) (.taut φ)
  | _, _, .botL C φ e, hI => by
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp [constraints]))
      have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (by simp [constraints, h])
      have hb : (AnnBunch.form (.bot : BIFormula A) e).eval I = some (.form .bot) := by simp [he]
      exact (C.evalBunch_fill I hc hb).symm ▸ .botL (C.evalCtx I) φ
  | _, _, .mtopR _ _, hI => evalMulLeaf hI (g := .munit) (fun he => by simp [he]) .mtopR
  | _, _, .topR _ _, hI => evalMulLeaf hI (g := .aunit) (fun he => by simp [he]) .topR
  | _, _, @wandL _ _ C M _ φ ψ _ e V hV R₁ R₂, hI =>
      let ⟨_, h₁, h₂, hd₂, hconcl⟩ := wandL_data (C := C) (M := M) (φ := φ) (ψ := ψ) hV hI
      exchIfNe hconcl (.wandL (C.evalCtx I) (evalDeriv I R₁ h₁) (exchIfNe hd₂ (evalDeriv I R₂ h₂)))
  | _, _, @wandR _ _ _ φ _ e R₁, hI => by
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp [constraints]))
      have hφ : (.form φ e : AnnBunch A X).evalBunch I = .form φ := by
        simp [AnnBunch.evalBunch_def, he]
      exact .wandR (exchIfNe (.trans (AnnBunch.evalBunch_mul_equiv I _ _)
        (.mul_congr_right _ (hφ ▸ .refl _)))
        (evalDeriv I R₁ (fun c h => hI c (by simp [constraints, h]))))
  | _, _, @sepL _ _ C φ ψ _ e R₁, hI =>
      evalCtxUnary hI (g₀ := .form (.sep φ ψ)) (g₁ := .mul (.form φ) (.form ψ))
        (fun he => by simp [he]) (fun he => by simp [he]) (fun C' d => .sepL C' d) (evalDeriv I R₁)
  | _, _, .sepR V hV R₁ R₂, hI =>
      exchIfNe (AnnBunch.evalBunch_mulPos_mulNeg_equiv I _ V hV)
        (.sepR (evalDeriv I R₁ (fun c h => hI c (List.mem_append_left _ h)))
          (evalDeriv I R₂ (fun c h => hI c (List.mem_append_right _ h))))
  | _, _, .mtopL _ R₁, hI =>
      evalCtxUnary hI (fun he => by simp [he]) (fun he => by simp [he])
        (fun C' d => .mtopL C' d) (evalDeriv I R₁)
  | _, _, @andL _ _ C φ ψ _ e R₁, hI =>
      evalCtxUnary hI (g₀ := .form (.and φ ψ)) (g₁ := .add (.form φ) (.form ψ))
        (fun he => by simp [he]) (fun he => by simp [he]) (fun C' d => .andL C' d) (evalDeriv I R₁)
  | _, _, .andR R₁ R₂, hI =>
      .andR (evalDeriv I R₁ (fun c h => hI c (List.mem_append_left _ h)))
        (evalDeriv I R₂ (fun c h => hI c (List.mem_append_right _ h)))
  | _, _, .topL _ R₁, hI =>
      evalCtxUnary hI (fun he => by simp [he]) (fun he => by simp [he])
        (fun C' d => .topL C' d) (evalDeriv I R₁)
  | _, _, @orL _ _ C φ ψ _ e R₁ R₂, hI =>
      let ⟨h₁, h₂, hor, hφ, hψ⟩ := orL_data (C := C) (φ := φ) (ψ := ψ) (e := e) hI
      hor.symm ▸ .orL (C.evalCtx I) (hφ ▸ evalDeriv I R₁ h₁) (hψ ▸ evalDeriv I R₂ h₂)
  | _, _, .orR1 R₁, hI => .orR1 (evalDeriv I R₁ hI)
  | _, _, .orR2 R₁, hI => .orR2 (evalDeriv I R₁ hI)
  | _, _, @impL _ _ C M _ φ ψ _ e e₀ R₁ R₂, hI =>
      let ⟨h₁, h₂, himp, hψ⟩ :=
        impL_data (C := C) (M := M) (φ := φ) (ψ := ψ) (e := e) (e₀ := e₀) hI
      himp.symm ▸ .impL (C.evalCtx I) (evalDeriv I R₁ h₁) (hψ ▸ evalDeriv I R₂ h₂)
  | _, _, @impR _ _ Δ φ _ e e₀ R₁, hI => by
      simp only [constraints, List.mem_cons] at hI
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
      have he₀ := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e₀ .one) (Or.inr (Or.inl rfl)))
      have hφ : (AnnBunch.add Δ (.form φ e) e₀).evalBunch I = .add (Δ.evalBunch I) (.form φ) := by
        simp [AnnBunch.evalBunch_def, he, he₀]
      exact .impR (hφ ▸ evalDeriv I R₁ (fun c h => hI c (Or.inr (Or.inr h))))
  | _, _, @weak _ _ C Δ₁ Δ₂ _ e R₁, hI => by
      simp only [constraints, List.mem_cons, List.mem_append] at hI
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
      have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (Or.inr (Or.inl h))
      have hadd : (AnnBunch.add Δ₁ Δ₂ e).eval I =
          some (.add (Δ₁.evalBunch I) (Δ₂.evalBunch I)) := by simp [AnnBunch.evalBunch_def, he]
      exact (C.evalBunch_fill I hc hadd).symm ▸
        .weak (C.evalCtx I) (exchIfNe (C.evalBunch_fill_general I _ hc)
          (evalDeriv I R₁ (fun c h => hI c (Or.inr (Or.inr h)))))
  | _, _, .exch h R₁, hI =>
      .exch (.symm (AnnCondEquiv.sound h I (fun c hc => hI c (List.mem_append_left _ hc))))
        (evalDeriv I R₁ (fun c hc => hI c (List.mem_append_right _ hc)))
  | _, _, @cont _ _ C Δ _ e R₁, hI => by
      simp only [constraints, List.mem_cons, List.mem_append] at hI
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
      have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (Or.inr (Or.inl h))
      have hadd : (AnnBunch.add Δ Δ e).eval I =
          some (.add (Δ.evalBunch I) (Δ.evalBunch I)) := by simp [AnnBunch.evalBunch_def, he]
      exact exchIfNe (.symm (C.evalBunch_fill_general I _ hc)) (.cont (C.evalCtx I)
        ((C.evalBunch_fill I hc hadd) ▸
          evalDeriv I R₁ (fun c h => hI c (Or.inr (Or.inr h)))))

private lemma modEquiv_mulLeaf {I : X → Bool} {C : AnnBunchCtx A X} {Ξ : AnnBunch A X}
    {e : BoolExpr X} {g : Bunch A} {φ : BIFormula A}
    (hc : ∀ c ∈ C.mulHoleConstraints (.eq e .one), c.Holds I)
    (hξ : e.evalBool I = true → Ξ.eval I = some g) (hr : LBIStrictRule A (g, φ) []) :
    IsLBISeqProofModEquiv (.node ((C.fill Ξ).evalBunch I, φ) []) :=
  have heq : (C.fill Ξ).evalBunch I = g := by
    rw [AnnBunch.evalBunch_def, C.eval_mulHole_fill_of_constraints I hc hξ]; rfl
  modEquiv_step0 hr (heq ▸ .refl _) rfl

private lemma modEquiv_ctxUnary {I : X → Bool} {C : AnnBunchCtx A X}
    {Ξ₀ Ξ₁ : AnnBunch A X} {e : BoolExpr X} {g₀ g₁ : Bunch A} {χ : BIFormula A}
    {R₁ : LBIBReduction (C.fill Ξ₁) χ}
    (hI : ∀ c ∈ (.eq e .one :: (C.activeConstraints ++ R₁.constraints)), c.Holds I)
    (h₀ : e.evalBool I = true → Ξ₀.eval I = some g₀)
    (h₁ : e.evalBool I = true → Ξ₁.eval I = some g₁)
    (hr : ∀ C' : BunchCtx A, LBIStrictRule A (C'.fill g₀, χ) [(C'.fill g₁, χ)])
    (ih : (∀ c ∈ R₁.constraints, c.Holds I) → IsLBISeqProofModEquiv (R₁.evalTree I)) :
    IsLBISeqProofModEquiv (.node ((C.fill Ξ₀).evalBunch I, χ) [R₁.evalTree I]) := by
  have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp))
  have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (by simp [h])
  have hp : (C.fill Ξ₁).evalBunch I = (C.evalCtx I).fill g₁ := C.evalBunch_fill I hc (h₁ he)
  have hq : (C.fill Ξ₀).evalBunch I = (C.evalCtx I).fill g₀ := C.evalBunch_fill I hc (h₀ he)
  refine modEquiv_step1 (hr (C.evalCtx I)) (hq ▸ .refl _) rfl
    (by rw [root_evalTree, hp]; exact .refl _) (by simp) (ih (fun c h => hI c (by simp [h])))

/-- Tree-level faithfulness: for every `LBI_B` reduction `R` and constraint-satisfying Boolean
interpretation `I`, the pointwise valuation tree `R.evalTree I` (`ν_I(R)`) is a valid `LBI` proof
tree modulo coherent bunch equivalence (`main.tex`, lines 380 and 401–402). -/
theorem isLBISeqProofModEquiv_evalTree {Δ : AnnBunch A X} {φ : BIFormula A}
    (R : LBIBReduction Δ φ) (I : X → Bool) (hI : ∀ c ∈ R.constraints, c.Holds I) :
    IsLBISeqProofModEquiv (R.evalTree I) := by
  induction R with
  | taut C φ e =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_nil] using
        modEquiv_mulLeaf hI (Ξ := .form φ e) (fun he => by simp [he]) (.taut φ)
  | botL C φ e =>
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp [constraints]))
      have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (by simp [constraints, h])
      have hb : (AnnBunch.form (.bot : BIFormula A) e).eval I = some (.form .bot) := by simp [he]
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_nil] using
        modEquiv_step0 (.botL (C.evalCtx I) φ) (C.evalBunch_fill I hc hb ▸ .refl _) rfl
  | mtopR C e =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_nil] using
        modEquiv_mulLeaf hI (Ξ := .munit e) (fun he => by simp [he]) .mtopR
  | topR C e =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_nil] using
        modEquiv_mulLeaf hI (Ξ := .aunit e) (fun he => by simp [he]) .topR
  | @wandL C M Δ φ ψ χ e V hV R₁ R₂ ih₁ ih₂ =>
      obtain ⟨_, h₁, h₂, hd₂, hconcl⟩ := wandL_data (C := C) (M := M) (φ := φ) (ψ := ψ) hV hI
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step2 (LBIStrictRule.wandL (C.evalCtx I) ((Δ.mulNeg V).evalBunch I)
          ((Δ.mulPos V).evalBunch I) φ ψ χ) hconcl rfl (by rw [root_evalTree]; exact .refl _)
          (by simp) (by rw [root_evalTree]; exact hd₂) (by simp) (ih₁ h₁) (ih₂ h₂)
  | @wandR Δ φ ψ e R₁ ih =>
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp [constraints]))
      have hφ : (.form φ e : AnnBunch A X).evalBunch I = .form φ := by
        simp [AnnBunch.evalBunch_def, he]
      have hp₁ : BunchEquiv ((AnnBunch.mul Δ (.form φ e)).evalBunch I)
          (.mul (Δ.evalBunch I) (.form φ)) :=
        .trans (AnnBunch.evalBunch_mul_equiv I _ _) (.mul_congr_right _ (hφ ▸ .refl _))
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.wandR (Δ.evalBunch I) φ ψ) (.refl _) rfl
          (by rw [root_evalTree]; exact hp₁) (by simp)
          (ih (fun c h => hI c (by simp [constraints, h])))
  | @sepL C φ ψ χ e R₁ ih =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_ctxUnary hI (fun he => by simp [he]) (fun he => by simp [he])
          (fun C' => .sepL C' φ ψ χ) ih
  | @sepR Δ φ ψ V hV R₁ R₂ ih₁ ih₂ =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step2 (.sepR ((Δ.mulPos V).evalBunch I) ((Δ.mulNeg V).evalBunch I) φ ψ)
          (AnnBunch.evalBunch_mulPos_mulNeg_equiv I Δ V hV) rfl
          (by rw [root_evalTree]; exact .refl _) (by simp)
          (by rw [root_evalTree]; exact .refl _) (by simp)
          (ih₁ (fun c h => hI c (List.mem_append_left _ h)))
          (ih₂ (fun c h => hI c (List.mem_append_right _ h)))
  | @mtopL C χ e R₁ ih =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_ctxUnary hI (fun he => by simp [he]) (fun he => by simp [he])
          (fun C' => .mtopL C' χ) ih
  | @andL C φ ψ χ e R₁ ih =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_ctxUnary hI (fun he => by simp [he]) (fun he => by simp [he])
          (fun C' => .andL C' φ ψ χ) ih
  | @andR Δ φ ψ R₁ R₂ ih₁ ih₂ =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step2 (.andR (Δ.evalBunch I) φ ψ) (.refl _) rfl
          (by rw [root_evalTree]; exact .refl _) (by simp) (by rw [root_evalTree]; exact .refl _)
          (by simp) (ih₁ (fun c h => hI c (List.mem_append_left _ h)))
          (ih₂ (fun c h => hI c (List.mem_append_right _ h)))
  | @topL C χ e R₁ ih =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_ctxUnary hI (fun he => by simp [he]) (fun he => by simp [he])
          (fun C' => .topL C' χ) ih
  | @orL C φ ψ χ e R₁ R₂ ih₁ ih₂ =>
      obtain ⟨h₁, h₂, hor, hφ, hψ⟩ := orL_data (C := C) hI
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step2 (.orL (C.evalCtx I) φ ψ χ) (hor ▸ .refl _) rfl
          (by rw [root_evalTree, hφ]; exact .refl _) (by simp)
          (by rw [root_evalTree, hψ]; exact .refl _) (by simp) (ih₁ h₁) (ih₂ h₂)
  | @orR1 Δ φ ψ R₁ ih =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.orR1 (Δ.evalBunch I) φ ψ) (.refl _) rfl
          (by rw [root_evalTree]; exact .refl _) (by simp) (ih hI)
  | @orR2 Δ φ ψ R₁ ih =>
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.orR2 (Δ.evalBunch I) φ ψ) (.refl _) rfl
          (by rw [root_evalTree]; exact .refl _) (by simp) (ih hI)
  | @impL C M Δ φ ψ χ e e₀ R₁ R₂ ih₁ ih₂ =>
      obtain ⟨h₁, h₂, himp, hψ⟩ :=
        impL_data (C := C) (M := M) (φ := φ) (ψ := ψ) (e := e) (e₀ := e₀) hI
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step2 (.impL (C.evalCtx I) (Δ.evalBunch I) φ ψ χ) (himp ▸ .refl _) rfl
          (by rw [root_evalTree]; exact .refl _) (by simp)
          (by rw [root_evalTree, hψ]; exact .refl _) (by simp) (ih₁ h₁) (ih₂ h₂)
  | @impR Δ φ ψ e e₀ R₁ ih =>
      simp only [constraints, List.mem_cons] at hI
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
      have he₀ := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e₀ .one) (Or.inr (Or.inl rfl)))
      have hφ : (AnnBunch.add Δ (.form φ e) e₀).evalBunch I = .add (Δ.evalBunch I) (.form φ) := by
        simp [AnnBunch.evalBunch_def, he, he₀]
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.impR (Δ.evalBunch I) φ ψ) (.refl _) rfl
          (by rw [root_evalTree, hφ]; exact .refl _) (by simp)
          (ih (fun c h => hI c (Or.inr (Or.inr h))))
  | @weak C Δ₁ Δ₂ χ e R₁ ih =>
      simp only [constraints, List.mem_cons, List.mem_append] at hI
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
      have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (Or.inr (Or.inl h))
      have hadd : (AnnBunch.add Δ₁ Δ₂ e).eval I =
          some (.add (Δ₁.evalBunch I) (Δ₂.evalBunch I)) := by simp [AnnBunch.evalBunch_def, he]
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.weak (C.evalCtx I) (Δ₁.evalBunch I) (Δ₂.evalBunch I) χ)
          (C.evalBunch_fill I hc hadd ▸ .refl _) rfl
          (by rw [root_evalTree]; exact C.evalBunch_fill_general I Δ₁ hc) (by simp)
          (ih (fun c h => hI c (Or.inr (Or.inr h))))
  | @exch _ _ χ cs h R₁ ih =>
      have heq := AnnCondEquiv.sound h I (fun c hc => hI c (List.mem_append_left _ hc))
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.exch (.symm heq) χ) (.refl _) rfl (by rw [root_evalTree]; exact .refl _)
          (by simp) (ih (fun c hc => hI c (List.mem_append_right _ hc)))
  | @cont C Δ χ e R₁ ih =>
      simp only [constraints, List.mem_cons, List.mem_append] at hI
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (Or.inl rfl))
      have hc : ∀ c ∈ C.activeConstraints, c.Holds I := fun c h => hI c (Or.inr (Or.inl h))
      have hadd : (AnnBunch.add Δ Δ e).eval I =
          some (.add (Δ.evalBunch I) (Δ.evalBunch I)) := by simp [AnnBunch.evalBunch_def, he]
      simpa only [evalTree, toTree, SeqTree.map_node, List.map_cons, List.map_nil] using
        modEquiv_step1 (.cont (C.evalCtx I) (Δ.evalBunch I) χ)
          (.symm (C.evalBunch_fill_general I Δ hc)) rfl
          (by rw [root_evalTree, C.evalBunch_fill I hc hadd]; exact .refl _) (by simp)
          (ih (fun c h => hI c (Or.inr (Or.inr h))))

/-- Evaluate an `LBI_B` reduction tree under `I : X → Bool` into `Option (LBIDeriv ...)`,
returning `some D` iff all generated constraints hold under `I`. -/
noncomputable def eval (I : X → Bool) {Δ : AnnBunch A X} {φ : BIFormula A}
    (R : LBIBReduction Δ φ) : Option (LBIDeriv (Δ.evalBunch I) φ) :=
  if h : R.constraints.all (·.evalBool I) = true then
    some (R.evalDeriv I (fun c hc =>
      (BoolConstraint.evalBool_eq_true_iff I c).mp (List.all_eq_true.mp h c hc)))
  else none

/-- When `R.constraints` hold under `I`, `R.eval I` equals `some (R.evalDeriv I hI)`. -/
theorem eval_eq_some_evalDeriv (I : X → Bool) {Δ : AnnBunch A X} {φ : BIFormula A}
    (R : LBIBReduction Δ φ) (hI : ∀ c ∈ R.constraints, c.Holds I) :
    R.eval I = some (R.evalDeriv I hI) := by
  have hall : R.constraints.all (·.evalBool I) = true :=
    List.all_eq_true.mpr (fun c hc => (BoolConstraint.evalBool_eq_true_iff I c).mpr (hI c hc))
  simp [eval, hall]

/-- Harland–Pym Faithfulness (`main.tex`, lines 380 and 401–402): if `R` is an `LBI_B`-reduction
and `I` satisfies `R.constraints`, then `R.evalTree I` (`ν_I(R)`) is a valid `LBI` proof tree
modulo coherent bunch equivalence with root `(Δ.evalBunch I, φ)`, and `R.eval I` yields an
explicit `LBIDeriv` proof tree of `Δ.evalBunch I ▷ φ`. -/
theorem faithful {Δ : AnnBunch A X} {φ : BIFormula A} (R : LBIBReduction Δ φ)
    (I : X → Bool) (hI : ∀ c ∈ R.constraints, c.Holds I) :
    IsLBISeqProofModEquiv (R.evalTree I) ∧ (R.evalTree I).root = (Δ.evalBunch I, φ) ∧
      ∃ D : LBIDeriv (Δ.evalBunch I) φ, R.eval I = some D :=
  ⟨R.isLBISeqProofModEquiv_evalTree I hI, R.root_evalTree I,
    R.evalDeriv I hI, R.eval_eq_some_evalDeriv I hI⟩

/-- `R.eval I` succeeds with an `LBI` proof iff `I` satisfies every constraint of `R`. -/
theorem eval_eq_some_iff (I : X → Bool) {Δ : AnnBunch A X} {φ : BIFormula A}
    (R : LBIBReduction Δ φ) :
    (∃ D : LBIDeriv (Δ.evalBunch I) φ, R.eval I = some D) ↔ ∀ c ∈ R.constraints, c.Holds I := by
  constructor
  · rintro ⟨D, hD⟩ c hc
    by_cases hall : R.constraints.all (·.evalBool I) = true
    · exact (BoolConstraint.evalBool_eq_true_iff I c).mp (List.all_eq_true.mp hall c hc)
    · simp [eval, hall] at hD
  · exact fun hI => (R.faithful I hI).2.2

private lemma cast_heq {Γ₁ Γ₂ : Bunch A} {φ : BIFormula A}
    (h : Γ₁ = Γ₂) (d : LBIDeriv Γ₁ φ) : HEq (h ▸ d) d := by
  subst h; rfl

private lemma exchIfNe_heq {Γ₁ Γ₂ : Bunch A} {φ : BIFormula A}
    (heq : Γ₁ = Γ₂) (h : BunchEquiv Γ₁ Γ₂) (d : LBIDeriv Γ₁ φ) :
    HEq (exchIfNe h d) d := by
  subst heq; rw [exchIfNe_eq_of_eq]

private lemma sepR_heq {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch A} {φ ψ : BIFormula A}
    (h₁ : Γ₁ = Γ₁') (h₂ : Γ₂ = Γ₂') {d₁ : LBIDeriv Γ₁ φ} {d₁' : LBIDeriv Γ₁' φ}
    {d₂ : LBIDeriv Γ₂ ψ} {d₂' : LBIDeriv Γ₂' ψ} (hd₁ : HEq d₁ d₁') (hd₂ : HEq d₂ d₂') :
    HEq (LBIDeriv.sepR d₁ d₂) (LBIDeriv.sepR d₁' d₂') := by
  subst h₁ h₂ hd₁ hd₂; rfl

end LBIBReduction

/-! ### Worked `LBI_B` Reduction and Valuation -/

/-- Explicit `LBI_B` reduction tree for `(p·1 , (q·1 , r·1)) ▷ p * (q * r)`. -/
def exampleLBIBReduction {A X : Type*} (p q r : A) (x₁ x₂ x₃ y₁ y₂ y₃ : X) :
    LBIBReduction
      (Bunch.annotateOne (X := X)
        (.mul (.form (.atom p)) (.mul (.form (.atom q)) (.form (.atom r)))))
      (.sep (.atom p) (.sep (.atom q) (.atom r))) :=
  .sepR [x₁, x₂, x₃] rfl
    (.taut (.mulL .hole (.mul (.form (.atom q) (.var x₂)) (.form (.atom r) (.var x₃))))
      (.atom p) (.var x₁))
    (.sepR [y₁, y₂, y₃] rfl
      (.taut (.mulR (.form (.atom p) (.mul (.compl (.var x₁)) (.var y₁)))
        (.mulL .hole (.form (.atom r) (.mul (.compl (.var x₃)) (.var y₃)))))
        (.atom q) (.mul (.compl (.var x₂)) (.var y₂)))
      (.taut (.mulR (.form (.atom p) (.mul (.compl (.var x₁)) (.compl (.var y₁))))
        (.mulR (.form (.atom q) (.mul (.compl (.var x₂)) (.compl (.var y₂)))) .hole))
        (.atom r) (.mul (.compl (.var x₃)) (.compl (.var y₃)))))

/-- Exact Boolean constraint characterization for `exampleLBIBReduction` (`y₁` is unconstrained
once `x₁ = 1` zeroes `x̄₁`). -/
theorem exampleLBIBReduction_constraints_iff {A X : Type*} (p q r : A)
    (x₁ x₂ x₃ y₁ y₂ y₃ : X) (I : X → Bool) :
    (∀ c ∈ (exampleLBIBReduction p q r x₁ x₂ x₃ y₁ y₂ y₃).constraints, c.Holds I) ↔
      I x₁ = true ∧ I x₂ = false ∧ I x₃ = false ∧ I y₂ = true ∧ I y₃ = false := by
  simp only [exampleLBIBReduction, LBIBReduction.constraints,
    AnnBunchCtx.mulHoleConstraints_hole, AnnBunchCtx.mulHoleConstraints_mulL,
    AnnBunchCtx.mulHoleConstraints_mulR, AnnBunch.allZero_form, AnnBunch.allZero_mul,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, BoolConstraint.holds_eq, ← BoolExpr.evalBool_def,
    BoolExpr.evalBool_var, BoolExpr.evalBool_one, BoolExpr.evalBool_zero, BoolExpr.evalBool_mul,
    BoolExpr.evalBool_compl]
  by_cases hx₁ : I x₁ = true <;> by_cases hx₂ : I x₂ = true <;> by_cases hx₃ : I x₃ = true <;>
    by_cases hy₂ : I y₂ = true <;> by_cases hy₃ : I y₃ = true <;> simp_all

/-- The assignment `I(x₁) = I(y₂) = true` and `I(x₂) = I(x₃) = I(y₁) = I(y₃) = false` satisfies
every constraint of `exampleLBIBReduction`. -/
theorem exampleLBIBReduction_paper_assignment {A X : Type*} (p q r : A)
    (x₁ x₂ x₃ y₁ y₂ y₃ : X) (I : X → Bool)
    (hI : I x₁ = true ∧ I x₂ = false ∧ I x₃ = false ∧
      I y₁ = false ∧ I y₂ = true ∧ I y₃ = false) :
    ∀ c ∈ (exampleLBIBReduction p q r x₁ x₂ x₃ y₁ y₂ y₃).constraints, c.Holds I :=
  (exampleLBIBReduction_constraints_iff p q r x₁ x₂ x₃ y₁ y₂ y₃ I).mpr
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩

/-- Evaluating `exampleLBIBReduction` under any satisfying assignment `I` recovers the exact `LBI`
proof tree `exampleLBI_succeeds p q r`. -/
theorem exampleLBIBReduction_eval {A X : Type*} (p q r : A) (x₁ x₂ x₃ y₁ y₂ y₃ : X)
    (I : X → Bool)
    (hI : ∀ c ∈ (exampleLBIBReduction p q r x₁ x₂ x₃ y₁ y₂ y₃).constraints, c.Holds I) :
    (exampleLBIBReduction p q r x₁ x₂ x₃ y₁ y₂ y₃).eval I = some (exampleLBI_succeeds p q r) := by
  obtain ⟨hx₁, hx₂, hx₃, hy₂, hy₃⟩ :=
    (exampleLBIBReduction_constraints_iff p q r x₁ x₂ x₃ y₁ y₂ y₃ I).mp hI
  rw [LBIBReduction.eval_eq_some_evalDeriv I _ hI]; congr 1; apply eq_of_heq
  let Δ₀ : AnnBunch A X :=
    Bunch.annotateOne (.mul (.form (.atom p)) (.mul (.form (.atom q)) (.form (.atom r))))
  have hp : (Δ₀.mulPos [x₁, x₂, x₃]).evalBunch I = .form (.atom p) := by
    simp [Δ₀, AnnBunch.mulPos_def, AnnBunch.evalBunch_def, BoolExpr.one_smartMul, hx₁, hx₂, hx₃]
  have hqr : (Δ₀.mulNeg [x₁, x₂, x₃]).evalBunch I = .mul (.form (.atom q)) (.form (.atom r)) := by
    simp [Δ₀, AnnBunch.mulNeg_def, AnnBunch.evalBunch_def, BoolExpr.one_smartMul, hx₁, hx₂, hx₃]
  have hq : ((Δ₀.mulNeg [x₁, x₂, x₃]).mulPos [y₁, y₂, y₃]).evalBunch I = .form (.atom q) := by
    simp [Δ₀, AnnBunch.mulPos_def, AnnBunch.mulNeg_def, AnnBunch.evalBunch_def,
      BoolExpr.one_smartMul, hx₁, hx₂, hx₃, hy₂, hy₃]
  have hr : ((Δ₀.mulNeg [x₁, x₂, x₃]).mulNeg [y₁, y₂, y₃]).evalBunch I = .form (.atom r) := by
    simp [Δ₀, AnnBunch.mulNeg_def, AnnBunch.evalBunch_def, BoolExpr.one_smartMul,
      hx₁, hx₂, hx₃, hy₂, hy₃]
  have hroot : ((Δ₀.mulPos [x₁, x₂, x₃]).evalBunch I).mul ((Δ₀.mulNeg [x₁, x₂, x₃]).evalBunch I) =
      Δ₀.evalBunch I := by rw [hp, hqr, AnnBunch.evalBunch_annotateOne]
  have hsub :
      (((Δ₀.mulNeg [x₁, x₂, x₃]).mulPos [y₁, y₂, y₃]).evalBunch I).mul
        (((Δ₀.mulNeg [x₁, x₂, x₃]).mulNeg [y₁, y₂, y₃]).evalBunch I) =
      (Δ₀.mulNeg [x₁, x₂, x₃]).evalBunch I := by rw [hq, hr, hqr]
  simp only [exampleLBIBReduction, LBIBReduction.evalDeriv, exampleLBI_succeeds_def]
  refine (LBIBReduction.exchIfNe_heq hroot _ _).trans ?_
  refine LBIBReduction.sepR_heq hp hqr
    (by simp only [LBIBReduction.evalMulLeaf]; exact LBIBReduction.cast_heq _ _) ?_
  refine (LBIBReduction.exchIfNe_heq hsub _ _).trans ?_
  exact LBIBReduction.sepR_heq hq hr
    (by simp only [LBIBReduction.evalMulLeaf]; exact LBIBReduction.cast_heq _ _)
    (by simp only [LBIBReduction.evalMulLeaf]; exact LBIBReduction.cast_heq _ _)

/-- Pointwise tree valuation `evalTree I` (`ν_I(D)`) on `exampleLBIBReduction` under any
satisfying assignment `I` equals `(exampleLBI_succeeds p q r).toTree` (`main.tex`, Example 2.3,
lines 382–398). -/
theorem exampleLBIBReduction_evalTree {A X : Type*} (p q r : A) (x₁ x₂ x₃ y₁ y₂ y₃ : X)
    (I : X → Bool)
    (hI : ∀ c ∈ (exampleLBIBReduction p q r x₁ x₂ x₃ y₁ y₂ y₃).constraints, c.Holds I) :
    (exampleLBIBReduction p q r x₁ x₂ x₃ y₁ y₂ y₃).evalTree I =
      (exampleLBI_succeeds p q r).toTree := by
  obtain ⟨hx₁, hx₂, hx₃, hy₂, hy₃⟩ :=
    (exampleLBIBReduction_constraints_iff p q r x₁ x₂ x₃ y₁ y₂ y₃ I).mp hI
  let Δ₀ : AnnBunch A X :=
    Bunch.annotateOne (.mul (.form (.atom p)) (.mul (.form (.atom q)) (.form (.atom r))))
  have hqr : (Δ₀.mulNeg [x₁, x₂, x₃]).evalBunch I = .mul (.form (.atom q)) (.form (.atom r)) := by
    simp [Δ₀, AnnBunch.mulNeg_def, AnnBunch.evalBunch_def, BoolExpr.one_smartMul, hx₁, hx₂, hx₃]
  have hroot : Δ₀.evalBunch I = .mul (.form (.atom p)) (.mul (.form (.atom q)) (.form (.atom r))) :=
    AnnBunch.evalBunch_annotateOne I _
  have h1 : (AnnBunchCtx.fill (.mulL .hole
      (.mul (.form (.atom q) (.var x₂)) (.form (.atom r) (.var x₃))))
      (.form (.atom p) (.var x₁))).evalBunch I = .form (.atom p) := by
    simp [AnnBunch.evalBunch_def, hx₁, hx₂, hx₃]
  have h3 : (AnnBunchCtx.fill (.mulR (.form (.atom p) (.mul (.compl (.var x₁)) (.var y₁)))
      (.mulL .hole (.form (.atom r) (.mul (.compl (.var x₃)) (.var y₃)))))
      (.form (.atom q) (.mul (.compl (.var x₂)) (.var y₂)))).evalBunch I =
      .form (.atom q) := by
    simp [AnnBunch.evalBunch_def, hx₁, hx₂, hx₃, hy₂, hy₃]
  have h4 : (AnnBunchCtx.fill (.mulR (.form (.atom p) (.mul (.compl (.var x₁)) (.compl (.var y₁))))
      (.mulR (.form (.atom q) (.mul (.compl (.var x₂)) (.compl (.var y₂)))) .hole))
      (.form (.atom r) (.mul (.compl (.var x₃)) (.compl (.var y₃))))).evalBunch I =
      .form (.atom r) := by
    simp [AnnBunch.evalBunch_def, hx₁, hx₂, hx₃, hy₂, hy₃]
  dsimp only [Δ₀] at hqr hroot
  rw [LBIBReduction.evalTree]
  simp only [exampleLBIBReduction, exampleLBI_succeeds_def, LBIDeriv.toTree,
    LBIBReduction.toTree, SeqTree.map_node, List.map_cons, List.map_nil]
  simp only [hroot, h1, hqr, h3, h4]


end Papers.arxiv_2301_02125
