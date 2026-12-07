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

public import Papers.arxiv_2301_02125.BunchedRDvBC

/-!
# Harland–Pym Adequacy for `LBI_B`

This module proves Harland–Pym exact tree adequacy for the Boolean-annotated reduction calculus
`LBI_B` (`LBIBReduction.adequate`) from Section 2 of Gheorghiu and Pym,
*"Defining Logical Systems via Algebraic Constraints on Proofs"* (`arXiv:2301.02125v3`).

## Main declarations

- `Papers.arxiv_2301_02125.LBIBReduction.adequate`: every `LBIDeriv Γ φ` lifts to a satisfiable
  `LBIBReduction` from `Γ.annotateOne` whose `evalTree` equals `D.toTree` identically.

## Source correspondence

Anchored to `main.tex`, lines 380 and 403–404.
-/

public section

namespace Papers.arxiv_2301_02125

/-! ### Harland–Pym Adequacy -/

section Adequacy

private def BoolExpr.VarsLt (n : ℕ) : BoolExpr ℕ → Prop
  | .var x => x < n | .zero | .one => True
  | .add e₁ e₂ | .mul e₁ e₂ => e₁.VarsLt n ∧ e₂.VarsLt n | .compl e => e.VarsLt n

private lemma boolExpr_varsLt_mono {n m : ℕ} (hnm : n ≤ m) {e : BoolExpr ℕ} (h : e.VarsLt n) :
    e.VarsLt m := by
  induction e with
  | var _ => exact Nat.lt_of_lt_of_le h hnm
  | zero | one => trivial
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | compl _ ih => exact ih h

private lemma boolExpr_varsLt_smartMul {n : ℕ} {e₁ e₂ : BoolExpr ℕ}
    (h₁ : e₁.VarsLt n) (h₂ : e₂.VarsLt n) : (e₁.smartMul e₂).VarsLt n := by
  cases e₁ <;> cases e₂ <;> first | exact h₁ | exact h₂ | exact ⟨h₁, h₂⟩

private lemma boolExpr_evalBool_eq_of_agree {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {e : BoolExpr ℕ} (he : e.VarsLt n) :
    e.evalBool I₂ = e.evalBool I₁ := by
  induction e with
  | var x => exact hag x he
  | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁ he.1, ih₂ he.2]
  | mul _ _ ih₁ ih₂ => simp [ih₁ he.1, ih₂ he.2]
  | compl _ ih => simp [ih he]

private def BoolConstraint.VarsLt (n : ℕ) : BoolConstraint ℕ → Prop
  | .eq e₁ e₂ => e₁.VarsLt n ∧ e₂.VarsLt n | .top | .bot => True
  | .and c₁ c₂ | .or c₁ c₂ => c₁.VarsLt n ∧ c₂.VarsLt n | .not c => c.VarsLt n

private lemma boolConstraint_varsLt_mono {n m : ℕ} (hnm : n ≤ m) {c : BoolConstraint ℕ}
    (h : c.VarsLt n) : c.VarsLt m := by
  induction c with
  | eq => exact ⟨boolExpr_varsLt_mono hnm h.1, boolExpr_varsLt_mono hnm h.2⟩
  | top | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | not _ ih => exact ih h

private lemma boolConstraint_holds_iff_of_agree {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {c : BoolConstraint ℕ} (hc : c.VarsLt n) :
    c.Holds I₂ ↔ c.Holds I₁ := by
  induction c with
  | eq e₁ e₂ =>
      simp only [BoolConstraint.holds_eq, ← BoolExpr.evalBool_def,
        boolExpr_evalBool_eq_of_agree hag hc.1, boolExpr_evalBool_eq_of_agree hag hc.2]
  | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁ hc.1, ih₂ hc.2]
  | or _ _ ih₁ ih₂ => simp [ih₁ hc.1, ih₂ hc.2]
  | not _ ih => simp [ih hc]

private def AnnBunch.VarsLt {A : Type*} (n : ℕ) : AnnBunch A ℕ → Prop
  | .form _ e | .aunit e | .munit e => e.VarsLt n
  | .add Δ₁ Δ₂ e => Δ₁.VarsLt n ∧ Δ₂.VarsLt n ∧ e.VarsLt n
  | .mul Δ₁ Δ₂ => Δ₁.VarsLt n ∧ Δ₂.VarsLt n

private lemma annBunch_varsLt_mono {A : Type*} {n m : ℕ} (hnm : n ≤ m) {Δ : AnnBunch A ℕ}
    (h : Δ.VarsLt n) : Δ.VarsLt m := by
  induction Δ with
  | form _ _ | aunit _ | munit _ => exact boolExpr_varsLt_mono hnm h
  | add _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2.1, boolExpr_varsLt_mono hnm h.2.2⟩
  | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma annBunch_varsLt_annotateOne {A : Type*} (n : ℕ) (Γ : Bunch A) :
    (Γ.annotateOne : AnnBunch A ℕ).VarsLt n := by
  induction Γ <;> simp [AnnBunch.VarsLt, BoolExpr.VarsLt, *]

private lemma annBunch_varsLt_mulWithExprs {A : Type*} {n : ℕ} {Δ : AnnBunch A ℕ}
    (hΔ : Δ.VarsLt n) {es : List (BoolExpr ℕ)} (hes : ∀ e ∈ es, e.VarsLt n) :
    (Δ.mulWithExprs es).VarsLt n := by
  induction Δ generalizing es with
  | mul _ _ ih₁ ih₂ =>
      rw [AnnBunch.mulWithExprs_mul]
      exact ⟨ih₁ hΔ.1 (fun e he => hes e (List.mem_of_mem_take he)),
        ih₂ hΔ.2 (fun e he => hes e (List.mem_of_mem_drop he))⟩
  | form _ _ | aunit _ | munit _ =>
      cases es with
      | nil => exact hΔ
      | cons e' _ => exact boolExpr_varsLt_smartMul hΔ (hes e' List.mem_cons_self)
  | add _ _ _ =>
      cases es with
      | nil => exact hΔ
      | cons e' _ =>
          exact ⟨hΔ.1, hΔ.2.1, boolExpr_varsLt_smartMul hΔ.2.2 (hes e' List.mem_cons_self)⟩

private lemma annBunch_varsLt_allZero {A : Type*} {n : ℕ} {Δ : AnnBunch A ℕ} (hΔ : Δ.VarsLt n) :
    ∀ c ∈ Δ.allZero, c.VarsLt n := by
  induction Δ with
  | form _ _ =>
      simp only [AnnBunch.allZero_form, List.mem_singleton]; rintro c rfl; exact ⟨hΔ, trivial⟩
  | aunit _ =>
      simp only [AnnBunch.allZero_aunit, List.mem_singleton]; rintro c rfl; exact ⟨hΔ, trivial⟩
  | munit _ =>
      simp only [AnnBunch.allZero_munit, List.mem_singleton]; rintro c rfl; exact ⟨hΔ, trivial⟩
  | add _ _ _ =>
      simp only [AnnBunch.allZero_add, List.mem_singleton]; rintro c rfl; exact ⟨hΔ.2.2, trivial⟩
  | mul _ _ ih₁ ih₂ =>
      simp only [AnnBunch.allZero_mul, List.mem_append]
      rintro c (hc | hc) <;> [exact ih₁ hΔ.1 c hc; exact ih₂ hΔ.2 c hc]

private lemma annBunch_eval_eq_of_agree {A : Type*} {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {Δ : AnnBunch A ℕ} (hΔ : Δ.VarsLt n) :
    Δ.eval I₂ = Δ.eval I₁ := by
  induction Δ with
  | form _ e | aunit e | munit e => simp [boolExpr_evalBool_eq_of_agree hag hΔ]
  | add _ _ _ ih₁ ih₂ =>
      simp [ih₁ hΔ.1, ih₂ hΔ.2.1, boolExpr_evalBool_eq_of_agree hag hΔ.2.2]
  | mul _ _ ih₁ ih₂ => simp [ih₁ hΔ.1, ih₂ hΔ.2]

private lemma annBunch_evalBunch_eq_of_agree {A : Type*} {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {Δ : AnnBunch A ℕ} (hΔ : Δ.VarsLt n) :
    Δ.evalBunch I₂ = Δ.evalBunch I₁ := by
  simp [AnnBunch.evalBunch_def, annBunch_eval_eq_of_agree hag hΔ]

private def AnnBunchCtx.VarsLt {A : Type*} (n : ℕ) : AnnBunchCtx A ℕ → Prop
  | .hole => True
  | .addL C Δ e | .addR Δ C e => C.VarsLt n ∧ Δ.VarsLt n ∧ e.VarsLt n
  | .mulL C Δ | .mulR Δ C => C.VarsLt n ∧ Δ.VarsLt n

private lemma annBunchCtx_varsLt_mono {A : Type*} {n m : ℕ} (hnm : n ≤ m) {C : AnnBunchCtx A ℕ}
    (h : C.VarsLt n) : C.VarsLt m := by
  induction C with
  | hole => trivial
  | addL _ _ _ ih | addR _ _ _ ih =>
      exact ⟨ih h.1, annBunch_varsLt_mono hnm h.2.1, boolExpr_varsLt_mono hnm h.2.2⟩
  | mulL _ _ ih | mulR _ _ ih => exact ⟨ih h.1, annBunch_varsLt_mono hnm h.2⟩

private lemma annBunchCtx_varsLt_fill_iff {A : Type*} {n : ℕ} (C : AnnBunchCtx A ℕ)
    (Ξ : AnnBunch A ℕ) : (C.fill Ξ).VarsLt n ↔ C.VarsLt n ∧ Ξ.VarsLt n := by
  induction C with
  | hole => simp [AnnBunchCtx.VarsLt]
  | addL _ _ _ ih | addR _ _ _ ih =>
      simp only [AnnBunchCtx.fill_addL, AnnBunchCtx.fill_addR, AnnBunch.VarsLt,
        AnnBunchCtx.VarsLt, ih]; tauto
  | mulL _ _ ih | mulR _ _ ih =>
      simp only [AnnBunchCtx.fill_mulL, AnnBunchCtx.fill_mulR, AnnBunch.VarsLt,
        AnnBunchCtx.VarsLt, ih]; tauto

private lemma annBunchCtx_varsLt_activeConstraints {A : Type*} {n : ℕ} {C : AnnBunchCtx A ℕ}
    (hC : C.VarsLt n) : ∀ c ∈ C.activeConstraints, c.VarsLt n := by
  induction C with
  | hole => intro _ hc; cases hc
  | addL _ _ _ ih | addR _ _ _ ih =>
      rintro c hc; cases List.mem_cons.mp hc with
      | inl h => subst h; exact ⟨hC.2.2, trivial⟩
      | inr h => exact ih hC.1 c h
  | mulL _ _ ih | mulR _ _ ih => exact ih hC.1

private lemma annBunchCtx_varsLt_mulHoleConstraints {A : Type*} {n : ℕ} {C : AnnBunchCtx A ℕ}
    (hC : C.VarsLt n) {c₀ : BoolConstraint ℕ} (hc₀ : c₀.VarsLt n) :
    ∀ c ∈ C.mulHoleConstraints c₀, c.VarsLt n := by
  induction C with
  | hole => simp [hc₀]
  | addL _ _ _ | addR _ _ _ => simp [BoolConstraint.VarsLt]
  | mulL _ _ ih =>
      rintro c hc; rcases List.mem_append.mp hc with h | h
      · exact ih hC.1 c h
      · exact annBunch_varsLt_allZero hC.2 c h
  | mulR _ _ ih =>
      rintro c hc; rcases List.mem_append.mp hc with h | h
      · exact annBunch_varsLt_allZero hC.2 c h
      · exact ih hC.1 c h

private inductive TreeVarsLt {A : Type*} (n : ℕ) : SeqTree (AnnBunch A ℕ × BIFormula A) → Prop
  | node {Δ : AnnBunch A ℕ} {φ : BIFormula A} {cs : List (SeqTree (AnnBunch A ℕ × BIFormula A))}
      (hΔ : Δ.VarsLt n) (hcs : ∀ c ∈ cs, TreeVarsLt n c) : TreeVarsLt n (.node (Δ, φ) cs)

private lemma treeVarsLt_mono {A : Type*} {n m : ℕ} (hnm : n ≤ m)
    {t : SeqTree (AnnBunch A ℕ × BIFormula A)} (ht : TreeVarsLt n t) : TreeVarsLt m t := by
  induction ht with
  | node hΔ _ ih => exact .node (annBunch_varsLt_mono hnm hΔ) (fun c hc => ih c hc)

private lemma treeVarsLt_map_evalBunch {A : Type*} {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {t : SeqTree (AnnBunch A ℕ × BIFormula A)} (ht : TreeVarsLt n t) :
    t.map (fun s => (s.1.evalBunch I₂, s.2)) = t.map (fun s => (s.1.evalBunch I₁, s.2)) := by
  induction ht with
  | @node Δ φ cs hΔ _ ih =>
      simp only [SeqTree.map_node, SeqTree.node.injEq, Prod.mk.injEq, and_true]
      exact ⟨annBunch_evalBunch_eq_of_agree hag hΔ, List.map_congr_left (fun c hc => ih c hc)⟩

private inductive BunchRep {A : Type*} (I : ℕ → Bool) : AnnBunch A ℕ → Bunch A → Prop
  | form (φ : BIFormula A) (e : BoolExpr ℕ) (he : e.evalBool I = true) :
      BunchRep I (.form φ e) (.form φ)
  | aunit (e : BoolExpr ℕ) (he : e.evalBool I = true) : BunchRep I (.aunit e) .aunit
  | munit (e : BoolExpr ℕ) (he : e.evalBool I = true) : BunchRep I (.munit e) .munit
  | add {Δ₁ Δ₂ : AnnBunch A ℕ} {Γ₁ Γ₂ : Bunch A} (e : BoolExpr ℕ) (he : e.evalBool I = true) :
      BunchRep I Δ₁ Γ₁ → BunchRep I Δ₂ Γ₂ → BunchRep I (.add Δ₁ Δ₂ e) (.add Γ₁ Γ₂)
  | mul {Δ₁ Δ₂ : AnnBunch A ℕ} {Γ₁ Γ₂ : Bunch A} :
      BunchRep I Δ₁ Γ₁ → BunchRep I Δ₂ Γ₂ → BunchRep I (.mul Δ₁ Δ₂) (.mul Γ₁ Γ₂)
  | mulZeroL (Z : AnnBunch A ℕ) {Δ : AnnBunch A ℕ} {Γ : Bunch A} (hZ : Z.eval I = none) :
      BunchRep I Δ Γ → BunchRep I (.mul Z Δ) Γ
  | mulZeroR {Δ : AnnBunch A ℕ} {Γ : Bunch A} (Z : AnnBunch A ℕ) (hZ : Z.eval I = none) :
      BunchRep I Δ Γ → BunchRep I (.mul Δ Z) Γ

private lemma BunchRep.eval_eq_some {A : Type*} {I : ℕ → Bool} {Δ : AnnBunch A ℕ} {Γ : Bunch A}
    (r : BunchRep I Δ Γ) : Δ.eval I = some Γ := by
  induction r with
  | form _ e he | aunit e he | munit e he => simp [he]
  | add e he _ _ ih₁ ih₂ => simp [he, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mulZeroL _ hZ _ ih | mulZeroR _ hZ _ ih => simp [hZ, ih]

private lemma BunchRep.evalBunch_eq {A : Type*} {I : ℕ → Bool} {Δ : AnnBunch A ℕ} {Γ : Bunch A}
    (r : BunchRep I Δ Γ) : Δ.evalBunch I = Γ := by
  simp [AnnBunch.evalBunch_def, r.eval_eq_some]

private lemma bunchRep_annotateOne {A : Type*} (I : ℕ → Bool) (Γ : Bunch A) :
    BunchRep I Γ.annotateOne Γ := by
  induction Γ with
  | form φ => exact .form φ .one rfl | aunit => exact .aunit .one rfl
  | munit => exact .munit .one rfl | add _ _ ih₁ ih₂ => exact .add .one rfl ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂

private lemma bunchRep_of_agree {A : Type*} {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {Δ : AnnBunch A ℕ} {Γ : Bunch A} (hΔ : Δ.VarsLt n)
    (r : BunchRep I₁ Δ Γ) : BunchRep I₂ Δ Γ := by
  induction r with
  | form φ e he => exact .form φ e (by rw [boolExpr_evalBool_eq_of_agree hag hΔ]; exact he)
  | aunit e he => exact .aunit e (by rw [boolExpr_evalBool_eq_of_agree hag hΔ]; exact he)
  | munit e he => exact .munit e (by rw [boolExpr_evalBool_eq_of_agree hag hΔ]; exact he)
  | add e he _ _ ih₁ ih₂ =>
      exact .add e (by rw [boolExpr_evalBool_eq_of_agree hag hΔ.2.2]; exact he)
        (ih₁ hΔ.1) (ih₂ hΔ.2.1)
  | mul _ _ ih₁ ih₂ => exact .mul (ih₁ hΔ.1) (ih₂ hΔ.2)
  | mulZeroL Z hZ _ ih =>
      exact .mulZeroL Z (by rw [annBunch_eval_eq_of_agree hag hΔ.1]; exact hZ) (ih hΔ.2)
  | mulZeroR Z hZ _ ih =>
      exact .mulZeroR Z (by rw [annBunch_eval_eq_of_agree hag hΔ.2]; exact hZ) (ih hΔ.1)

private lemma eval_mulWithExprs_eq_none {A X : Type*} (I : X → Bool) (Z : AnnBunch A X)
    (es : List (BoolExpr X)) (hZ : Z.eval I = none) : (Z.mulWithExprs es).eval I = none := by
  induction Z generalizing es with
  | mul Z₁ Z₂ ih₁ ih₂ =>
      simp only [AnnBunch.eval_mul] at hZ
      cases h₁ : Z₁.eval I <;> cases h₂ : Z₂.eval I <;> simp [h₁, h₂] at hZ
      simp [AnnBunch.mulWithExprs_mul, ih₁ _ h₁, ih₂ _ h₂]
  | form φ e =>
      have he : e.evalBool I = false := by cases hb : e.evalBool I <;> simp_all
      cases es with | nil => exact hZ | cons e' _ => simp [AnnBunch.mulWithExprs_form_cons, he]
  | aunit e =>
      have he : e.evalBool I = false := by cases hb : e.evalBool I <;> simp_all
      cases es with | nil => exact hZ | cons e' _ => simp [AnnBunch.mulWithExprs_aunit_cons, he]
  | munit e =>
      have he : e.evalBool I = false := by cases hb : e.evalBool I <;> simp_all
      cases es with | nil => exact hZ | cons e' _ => simp [AnnBunch.mulWithExprs_munit_cons, he]
  | add Δ₁ Δ₂ e =>
      have he : e.evalBool I = false := by cases hb : e.evalBool I <;> simp_all
      cases es with | nil => exact hZ | cons e' _ => simp [AnnBunch.mulWithExprs_add_cons, he]

private lemma bunchRep_mulWithExprs_true {A : Type*} (I : ℕ → Bool) {Δ : AnnBunch A ℕ}
    {Γ : Bunch A} (r : BunchRep I Δ Γ) (es : List (BoolExpr ℕ)) (hlen : es.length = Δ.mulWidth)
    (ht : ∀ e ∈ es, e.evalBool I = true) : BunchRep I (Δ.mulWithExprs es) Γ := by
  induction r generalizing es with
  | form φ e he =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      exact .form φ (e.smartMul e') (by simp [he, ht e' List.mem_cons_self])
  | aunit e he =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      exact .aunit (e.smartMul e') (by simp [he, ht e' List.mem_cons_self])
  | munit e he =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      exact .munit (e.smartMul e') (by simp [he, ht e' List.mem_cons_self])
  | add e he r₁ r₂ =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      exact .add (e.smartMul e') (by simp [he, ht e' List.mem_cons_self]) r₁ r₂
  | @mul Δ₁ Δ₂ _ _ _ _ ih₁ ih₂ =>
      rw [AnnBunch.mulWidth_mul] at hlen; rw [AnnBunch.mulWithExprs_mul]
      exact .mul (ih₁ _ (by simp; omega) (fun e he => ht e (List.mem_of_mem_take he)))
        (ih₂ _ (by simp; omega) (fun e he => ht e (List.mem_of_mem_drop he)))
  | @mulZeroL Z _ _ hZ _ ih =>
      rw [AnnBunch.mulWidth_mul] at hlen; rw [AnnBunch.mulWithExprs_mul]
      exact .mulZeroL _ (eval_mulWithExprs_eq_none I Z _ hZ)
        (ih _ (by simp; omega) (fun e he => ht e (List.mem_of_mem_drop he)))
  | @mulZeroR _ _ Z hZ _ ih =>
      rw [AnnBunch.mulWidth_mul] at hlen; rw [AnnBunch.mulWithExprs_mul]
      exact .mulZeroR _ (eval_mulWithExprs_eq_none I Z _ hZ)
        (ih _ (by simp; omega) (fun e he => ht e (List.mem_of_mem_take he)))

private lemma mulSplitPlan {A : Type*} {n₀ : ℕ} {I₀ : ℕ → Bool} {Δ : AnnBunch A ℕ}
    {Γ₁ Γ₂ : Bunch A} (hΔ : Δ.VarsLt n₀) (r : BunchRep I₀ Δ (.mul Γ₁ Γ₂)) (b₁ : Bool) :
    ∃ bs : List Bool, bs.length = Δ.mulWidth ∧
      ∀ (J : ℕ → Bool) (es : List (BoolExpr ℕ)),
        (∀ x < n₀, J x = I₀ x) → es.map (·.evalBool J) = bs →
        BunchRep J (Δ.mulWithExprs es) (if b₁ then Γ₁ else Γ₂) ∧
        BunchRep J (Δ.mulWithExprs (es.map BoolExpr.compl)) (if b₁ then Γ₂ else Γ₁) := by
  cases r with
  | @mul Δ₁ Δ₂ _ _ r₁ r₂ =>
      refine ⟨List.replicate Δ₁.mulWidth b₁ ++ List.replicate Δ₂.mulWidth (!b₁),
        by simp [AnnBunch.mulWidth_mul], ?_⟩
      intro J es hag hm
      have htk : (es.take Δ₁.mulWidth).map (·.evalBool J) = List.replicate Δ₁.mulWidth b₁ := by
        rw [List.map_take, hm, List.take_left' (by simp)]
      have hdr : (es.drop Δ₁.mulWidth).map (·.evalBool J) = List.replicate Δ₂.mulWidth (!b₁) := by
        rw [List.map_drop, hm, List.drop_left' (by simp)]
      have ht₁ : ∀ e ∈ es.take Δ₁.mulWidth, e.evalBool J = b₁ := fun e he =>
        (List.mem_replicate.mp (htk ▸ List.mem_map_of_mem he)).2
      have ht₂ : ∀ e ∈ es.drop Δ₁.mulWidth, e.evalBool J = !b₁ := fun e he =>
        (List.mem_replicate.mp (hdr ▸ List.mem_map_of_mem he)).2
      have hl₁ : (es.take Δ₁.mulWidth).length = Δ₁.mulWidth := by
        simpa [List.length_map] using congrArg List.length htk
      have hl₂ : (es.drop Δ₁.mulWidth).length = Δ₂.mulWidth := by
        simpa [List.length_map] using congrArg List.length hdr
      have hlc₁ : ((es.take Δ₁.mulWidth).map BoolExpr.compl).length = Δ₁.mulWidth := by
        rw [List.length_map, hl₁]
      have hlc₂ : ((es.drop Δ₁.mulWidth).map BoolExpr.compl).length = Δ₂.mulWidth := by
        rw [List.length_map, hl₂]
      have hr₁ := bunchRep_of_agree hag hΔ.1 r₁
      have hr₂ := bunchRep_of_agree hag hΔ.2 r₂
      have hz : ∀ (Δ' : AnnBunch A ℕ) (es' : List (BoolExpr ℕ)), es'.length = Δ'.mulWidth →
          (∀ e ∈ es', e.evalBool J = false) → (Δ'.mulWithExprs es').eval J = none :=
        fun Δ' es' hl hz => by rw [AnnBunch.eval_mulWithExprs_const J _ es' false hl hz]; rfl
      have hcompl : ∀ (l : List (BoolExpr ℕ)) (b : Bool), (∀ e ∈ l, e.evalBool J = b) →
          ∀ e ∈ l.map BoolExpr.compl, e.evalBool J = !b := fun l b hl e he => by
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; simp [hl e₀ he₀]
      rw [AnnBunch.mulWithExprs_mul, AnnBunch.mulWithExprs_mul, ← List.map_take, ← List.map_drop]
      cases b₁
      · exact ⟨.mulZeroL _ (hz _ _ hl₁ (by simpa using ht₁))
            (bunchRep_mulWithExprs_true J hr₂ _ hl₂ (by simpa using ht₂)),
          .mulZeroR _ (hz _ _ hlc₂ (by simpa using hcompl _ _ ht₂))
            (bunchRep_mulWithExprs_true J hr₁ _ hlc₁ (by simpa using hcompl _ _ ht₁))⟩
      · exact ⟨.mulZeroR _ (hz _ _ hl₂ (by simpa using ht₂))
            (bunchRep_mulWithExprs_true J hr₁ _ hl₁ (by simpa using ht₁)),
          .mulZeroL _ (hz _ _ hlc₁ (by simpa using hcompl _ _ ht₁))
            (bunchRep_mulWithExprs_true J hr₂ _ hlc₂ (by simpa using hcompl _ _ ht₂))⟩
  | @mulZeroL Z Δ' _ hZ r' =>
      obtain ⟨bs, hbs, hrec⟩ := mulSplitPlan hΔ.2 r' b₁
      refine ⟨List.replicate Z.mulWidth false ++ bs, by simp [hbs, AnnBunch.mulWidth_mul], ?_⟩
      intro J es hag hm
      have hdr : (es.drop Z.mulWidth).map (·.evalBool J) = bs := by
        rw [List.map_drop, hm, List.drop_left' (by simp)]
      have hZ' : Z.eval J = none := by rw [annBunch_eval_eq_of_agree hag hΔ.1, hZ]
      have ⟨r₁, r₂⟩ := hrec J (es.drop Z.mulWidth) hag hdr
      rw [AnnBunch.mulWithExprs_mul, AnnBunch.mulWithExprs_mul, ← List.map_drop]
      exact ⟨.mulZeroL _ (eval_mulWithExprs_eq_none J Z _ hZ') r₁,
        .mulZeroL _ (eval_mulWithExprs_eq_none J Z _ hZ') r₂⟩
  | @mulZeroR Δ' _ Z hZ r' =>
      obtain ⟨bs, hbs, hrec⟩ := mulSplitPlan hΔ.1 r' b₁
      refine ⟨bs ++ List.replicate Z.mulWidth false, by simp [hbs, AnnBunch.mulWidth_mul], ?_⟩
      intro J es hag hm
      have htk : (es.take Δ'.mulWidth).map (·.evalBool J) = bs := by
        rw [List.map_take, hm, List.take_left' (by simp [hbs])]
      have hZ' : Z.eval J = none := by rw [annBunch_eval_eq_of_agree hag hΔ.2, hZ]
      have ⟨r₁, r₂⟩ := hrec J (es.take Δ'.mulWidth) hag htk
      rw [AnnBunch.mulWithExprs_mul, AnnBunch.mulWithExprs_mul, ← List.map_take]
      exact ⟨.mulZeroR _ (eval_mulWithExprs_eq_none J Z _ hZ') r₁,
        .mulZeroR _ (eval_mulWithExprs_eq_none J Z _ hZ') r₂⟩

private lemma mul_split_nat {A : Type*} {n₀ : ℕ} {I₀ : ℕ → Bool} {Δ₀ : AnnBunch A ℕ}
    {Γ₁ Γ₂ : Bunch A} (hΔ : Δ₀.VarsLt n₀) (r : BunchRep I₀ Δ₀ (.mul Γ₁ Γ₂)) (b₁ : Bool) :
    let w := Δ₀.mulWidth
    let V : List ℕ := List.ofFn (fun j : Fin w => n₀ + j.1)
    ∃ I : ℕ → Bool, (∀ x < n₀, I x = I₀ x) ∧ V.length = w ∧
      (∀ e ∈ V.map BoolExpr.var, e.VarsLt (n₀ + w)) ∧
      (∀ e ∈ V.map (fun x => BoolExpr.compl (.var x)), e.VarsLt (n₀ + w)) ∧
      BunchRep I (Δ₀.mulPos V) (if b₁ then Γ₁ else Γ₂) ∧
      BunchRep I (Δ₀.mulNeg V) (if b₁ then Γ₂ else Γ₁) := by
  intro w V
  obtain ⟨bs, hbs, hplan⟩ := mulSplitPlan hΔ r b₁
  let I : ℕ → Bool := fun x => if hx : x < n₀ then I₀ x else
    if hlt : x - n₀ < bs.length then bs[x - n₀] else false
  have hi₀ : ∀ x < n₀, I x = I₀ x := fun x hx => by simp [I, hx]
  have hm : (V.map BoolExpr.var).map (·.evalBool I) = bs := by
    refine List.ext_getElem (by simp [V, hbs, w]) (fun k hk₁ hk₂ => ?_)
    have h0 : ¬ (n₀ + k < n₀) := by omega
    have h2 : n₀ + k - n₀ = k := by omega
    simp [V, I, h0, h2, hk₂]
  have hsp := hplan I (V.map BoolExpr.var) hi₀ hm
  have hvlt : ∀ x ∈ V, x < n₀ + w := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_ofFn.mp hx; omega
  refine ⟨I, hi₀, List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hvlt x hx
  · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hvlt x hx
  · simpa only [AnnBunch.mulPos_def] using hsp.1
  · simpa only [AnnBunch.mulNeg_def, List.map_map, Function.comp_def] using hsp.2

private def MulZeroCtx {A : Type*} (I : ℕ → Bool) : AnnBunchCtx A ℕ → Prop
  | .hole => True | .addL _ _ _ | .addR _ _ _ => False
  | .mulL M Z => MulZeroCtx I M ∧ Z.eval I = none
  | .mulR Z M => Z.eval I = none ∧ MulZeroCtx I M

private lemma mulZeroCtx_mulHoleConstraints {A : Type*} {I : ℕ → Bool} {M : AnnBunchCtx A ℕ}
    (hM : MulZeroCtx I M) {c₀ : BoolConstraint ℕ} (hc₀ : c₀.Holds I) :
    ∀ c ∈ M.mulHoleConstraints c₀, c.Holds I := by
  induction M with
  | hole => simp [hc₀]
  | addL _ _ _ | addR _ _ _ => cases hM
  | mulL _ Z ih =>
      intro c hc; rcases List.mem_append.mp hc with h | h
      · exact ih hM.1 c h
      · exact (AnnBunch.allZero_holds_iff I Z).mpr hM.2 c h
  | mulR Z _ ih =>
      intro c hc; rcases List.mem_append.mp hc with h | h
      · exact (AnnBunch.allZero_holds_iff I Z).mpr hM.1 c h
      · exact ih hM.2 c h

private inductive CtxRep {A : Type*} (I : ℕ → Bool) : AnnBunchCtx A ℕ → BunchCtx A → Prop
  | hole : CtxRep I .hole .hole
  | addL {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A} {Δ : AnnBunch A ℕ} {Γ : Bunch A}
      (e : BoolExpr ℕ) (he : e.evalBool I = true) :
      CtxRep I C_out C → BunchRep I Δ Γ → CtxRep I (.addL C_out Δ e) (.addL C Γ)
  | addR {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A} {Δ : AnnBunch A ℕ} {Γ : Bunch A}
      (e : BoolExpr ℕ) (he : e.evalBool I = true) :
      BunchRep I Δ Γ → CtxRep I C_out C → CtxRep I (.addR Δ C_out e) (.addR Γ C)
  | mulL {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A} {Δ : AnnBunch A ℕ} {Γ : Bunch A} :
      CtxRep I C_out C → BunchRep I Δ Γ → CtxRep I (.mulL C_out Δ) (.mulL C Γ)
  | mulR {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A} {Δ : AnnBunch A ℕ} {Γ : Bunch A} :
      BunchRep I Δ Γ → CtxRep I C_out C → CtxRep I (.mulR Δ C_out) (.mulR Γ C)
  | mulZeroL (Z : AnnBunch A ℕ) {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A}
      (hZ : Z.eval I = none) : CtxRep I C_out C → CtxRep I (.mulR Z C_out) C
  | mulZeroR {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A} (Z : AnnBunch A ℕ)
      (hZ : Z.eval I = none) : CtxRep I C_out C → CtxRep I (.mulL C_out Z) C

private lemma ctxRep_activeConstraints {A : Type*} {I : ℕ → Bool} {C_out : AnnBunchCtx A ℕ}
    {C : BunchCtx A} (hC : CtxRep I C_out C) : ∀ c ∈ C_out.activeConstraints, c.Holds I := by
  induction hC with
  | hole => intro _ hc; cases hc
  | addL e he _ _ ih =>
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · simpa [BoolExpr.evalBool_def] using he
      · exact ih c hc'
  | addR e he _ _ ih =>
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · simpa [BoolExpr.evalBool_def] using he
      · exact ih c hc'
  | mulL _ _ ih => exact ih
  | mulR _ _ ih => exact ih
  | mulZeroL _ _ _ ih | mulZeroR _ _ _ ih => exact ih

private lemma ctxRep_fill {A : Type*} {I : ℕ → Bool} {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A}
    (hC : CtxRep I C_out C) {Ξ : AnnBunch A ℕ} {Γ : Bunch A} (r : BunchRep I Ξ Γ) :
    BunchRep I (C_out.fill Ξ) (C.fill Γ) := by
  induction hC with
  | hole => exact r
  | addL e he _ rΔ ih => exact .add e he ih rΔ
  | addR e he rΔ _ ih => exact .add e he rΔ ih
  | mulL _ rΔ ih => exact .mul ih rΔ
  | mulR rΔ _ ih => exact .mul rΔ ih
  | mulZeroL Z hZ _ ih => exact .mulZeroL Z hZ ih
  | mulZeroR Z hZ _ ih => exact .mulZeroR Z hZ ih

private lemma mulZeroCtx_comp_left {A : Type*} {I : ℕ → Bool} {M : AnnBunchCtx A ℕ}
    (hM : MulZeroCtx I M) {C' : AnnBunchCtx A ℕ} {C : BunchCtx A}
    (hC : CtxRep I C' C) : CtxRep I (C'.comp M) C := by
  induction C' generalizing C with
  | hole =>
      cases hC
      induction M with
      | hole => exact .hole
      | addL _ _ _ | addR _ _ _ => cases hM
      | mulL _ Z ih => exact .mulZeroR Z hM.2 (ih hM.1)
      | mulR Z _ ih => exact .mulZeroL Z hM.1 (ih hM.2)
  | addL _ _ e ih =>
      cases hC with | addL _ he hC' rΔ => exact .addL e he (ih hC') rΔ
  | addR _ _ e ih =>
      cases hC with | addR _ he rΔ hC' => exact .addR e he rΔ (ih hC')
  | mulL _ Z' ih =>
      cases hC with
      | mulL hC' rΔ => exact .mulL (ih hC') rΔ
      | mulZeroR _ hZ hC' => exact .mulZeroR Z' hZ (ih hC')
  | mulR Z' _ ih =>
      cases hC with
      | mulR rΔ hC' => exact .mulR rΔ (ih hC')
      | mulZeroL _ hZ hC' => exact .mulZeroL Z' hZ (ih hC')

private lemma ctxRep_comp_mulZero {A : Type*} {I : ℕ → Bool} {C_out M : AnnBunchCtx A ℕ}
    {C : BunchCtx A} (hC : CtxRep I C_out C) (hM : MulZeroCtx I M) :
    CtxRep I (C_out.comp M) C :=
  mulZeroCtx_comp_left hM hC

private lemma ctxRep_of_agree {A : Type*} {n : ℕ} {I₁ I₂ : ℕ → Bool}
    (hag : ∀ x < n, I₂ x = I₁ x) {C_out : AnnBunchCtx A ℕ} {C : BunchCtx A}
    (hVn : C_out.VarsLt n) (hC : CtxRep I₁ C_out C) : CtxRep I₂ C_out C := by
  induction hC with
  | hole => exact .hole
  | addL e he _ rΔ ih =>
      exact .addL e (by rw [boolExpr_evalBool_eq_of_agree hag hVn.2.2]; exact he)
        (ih hVn.1) (bunchRep_of_agree hag hVn.2.1 rΔ)
  | addR e he rΔ _ ih =>
      exact .addR e (by rw [boolExpr_evalBool_eq_of_agree hag hVn.2.2]; exact he)
        (bunchRep_of_agree hag hVn.2.1 rΔ) (ih hVn.1)
  | mulL _ rΔ ih => exact .mulL (ih hVn.1) (bunchRep_of_agree hag hVn.2 rΔ)
  | mulR rΔ _ ih => exact .mulR (bunchRep_of_agree hag hVn.2 rΔ) (ih hVn.1)
  | mulZeroL Z hZ _ ih =>
      exact .mulZeroL Z (by rw [annBunch_eval_eq_of_agree hag hVn.2]; exact hZ) (ih hVn.1)
  | mulZeroR Z hZ _ ih =>
      exact .mulZeroR Z (by rw [annBunch_eval_eq_of_agree hag hVn.2]; exact hZ) (ih hVn.1)

private lemma repDecomp_step {A : Type*} {I : ℕ → Bool} {Δ₀ : AnnBunch A ℕ} {Γ : Bunch A}
    (r : BunchRep I Δ₀ Γ) :
    ∀ {C : BunchCtx A} {Γ₁ : Bunch A}, Γ = C.fill Γ₁ →
      ∃ C_out Δ₁, CtxRep I C_out C ∧ BunchRep I Δ₁ Γ₁ ∧ Δ₀ = C_out.fill Δ₁ := by
  induction r with
  | mulZeroL Z hZ _ ih =>
      intro C Γ₁ h; obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := ih h
      exact ⟨.mulR Z C_out, Δ₁, .mulZeroL Z hZ hC, hrep, by simp [heq]⟩
  | mulZeroR Z hZ _ ih =>
      intro C Γ₁ h; obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := ih h
      exact ⟨.mulL C_out Z, Δ₁, .mulZeroR Z hZ hC, hrep, by simp [heq]⟩
  | form φ e he =>
      intro C Γ₁ h; cases C with
      | hole => subst h; exact ⟨.hole, .form φ e, .hole, .form φ e he, rfl⟩
      | addL | addR | mulL | mulR => cases h
  | aunit e he =>
      intro C Γ₁ h; cases C with
      | hole => subst h; exact ⟨.hole, .aunit e, .hole, .aunit e he, rfl⟩
      | addL | addR | mulL | mulR => cases h
  | munit e he =>
      intro C Γ₁ h; cases C with
      | hole => subst h; exact ⟨.hole, .munit e, .hole, .munit e he, rfl⟩
      | addL | addR | mulL | mulR => cases h
  | add e he r₁ r₂ ih₁ ih₂ =>
      intro C Γ₁ h; cases C with
      | hole => subst h; exact ⟨.hole, .add _ _ e, .hole, .add e he r₁ r₂, rfl⟩
      | addL C' _ =>
          injection h with h₁ h₂; subst h₂; obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := ih₁ h₁
          exact ⟨.addL C_out _ e, Δ₁, .addL e he hC r₂, hrep, by simp [heq]⟩
      | addR _ C' =>
          injection h with h₁ h₂; subst h₁; obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := ih₂ h₂
          exact ⟨.addR _ C_out e, Δ₁, .addR e he r₁ hC, hrep, by simp [heq]⟩
      | mulL | mulR => cases h
  | mul r₁ r₂ ih₁ ih₂ =>
      intro C Γ₁ h; cases C with
      | hole => subst h; exact ⟨.hole, .mul _ _, .hole, .mul r₁ r₂, rfl⟩
      | mulL C' _ =>
          injection h with h₁ h₂; subst h₂; obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := ih₁ h₁
          exact ⟨.mulL C_out _, Δ₁, .mulL hC r₂, hrep, by simp [heq]⟩
      | mulR _ C' =>
          injection h with h₁ h₂; subst h₁; obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := ih₂ h₂
          exact ⟨.mulR _ C_out, Δ₁, .mulR r₁ hC, hrep, by simp [heq]⟩
      | addL | addR => cases h

private lemma mulStrip_of_rep {A : Type*} {I : ℕ → Bool} {Δ : AnnBunch A ℕ} {Γ : Bunch A}
    (r : BunchRep I Δ Γ) :
    ∃ M Δ_core, MulZeroCtx I M ∧ Δ = M.fill Δ_core ∧ BunchRep I Δ_core Γ ∧
      (∀ φ, Γ = .form φ → ∃ e, Δ_core = .form φ e ∧ e.evalBool I = true) ∧
      (Γ = .aunit → ∃ e, Δ_core = .aunit e ∧ e.evalBool I = true) ∧
      (Γ = .munit → ∃ e, Δ_core = .munit e ∧ e.evalBool I = true) ∧
      (∀ Γ₁ Γ₂, Γ = .mul Γ₁ Γ₂ → ∃ Δ₁ Δ₂, Δ_core = .mul Δ₁ Δ₂ ∧
        BunchRep I Δ₁ Γ₁ ∧ BunchRep I Δ₂ Γ₂) ∧
      (∀ Γ₁ Γ₂, Γ = .add Γ₁ Γ₂ → ∃ Δ₁ Δ₂ e, Δ_core = .add Δ₁ Δ₂ e ∧
        e.evalBool I = true ∧ BunchRep I Δ₁ Γ₁ ∧ BunchRep I Δ₂ Γ₂) := by
  induction r with
  | mulZeroL Z hZ _ ih =>
      obtain ⟨M, Δc, hM, heq, hc, hf, ha, hm, hmul, hadd⟩ := ih
      exact ⟨.mulR Z M, Δc, ⟨hZ, hM⟩, by simp [heq], hc, hf, ha, hm, hmul, hadd⟩
  | mulZeroR Z hZ _ ih =>
      obtain ⟨M, Δc, hM, heq, hc, hf, ha, hm, hmul, hadd⟩ := ih
      exact ⟨.mulL M Z, Δc, ⟨hM, hZ⟩, by simp [heq], hc, hf, ha, hm, hmul, hadd⟩
  | form φ e he =>
      refine ⟨.hole, .form φ e, trivial, rfl, .form φ e he,
        fun _ h => by injection h with h'; exact ⟨e, by rw [h'], he⟩, ?_, ?_, ?_, ?_⟩ <;>
        intro <;> simp_all
  | aunit e he =>
      refine ⟨.hole, .aunit e, trivial, rfl, .aunit e he, ?_,
        fun _ => ⟨e, rfl, he⟩, ?_, ?_, ?_⟩ <;> intro <;> simp_all
  | munit e he =>
      refine ⟨.hole, .munit e, trivial, rfl, .munit e he, ?_, ?_,
        fun _ => ⟨e, rfl, he⟩, ?_, ?_⟩ <;> intro <;> simp_all
  | add e he r₁ r₂ =>
      refine ⟨.hole, .add _ _ e, trivial, rfl, .add e he r₁ r₂, ?_, ?_, ?_, ?_, fun _ _ h => ?_⟩
      · intro _ h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _ _ h; cases h
      · injection h with h₁ h₂; subst h₁ h₂; exact ⟨_, _, e, rfl, he, r₁, r₂⟩
  | mul r₁ r₂ =>
      refine ⟨.hole, .mul _ _, trivial, rfl, .mul r₁ r₂, ?_, ?_, ?_, fun _ _ h => ?_, ?_⟩
      · intro _ h; cases h
      · intro h; cases h
      · intro h; cases h
      · injection h with h₁ h₂; subst h₁ h₂; exact ⟨_, _, rfl, r₁, r₂⟩
      · intro _ _ h; cases h

private lemma rep_decomp_form {A : Type*} {I : ℕ → Bool} {Δ₀ : AnnBunch A ℕ} {C : BunchCtx A}
    {φ : BIFormula A} (r : BunchRep I Δ₀ (C.fill (.form φ))) :
    ∃ (C' : AnnBunchCtx A ℕ) (e : BoolExpr ℕ),
      Δ₀ = C'.fill (.form φ e) ∧ CtxRep I C' C ∧ e.evalBool I = true := by
  obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := repDecomp_step r rfl
  obtain ⟨M, _, hM, heqM, _, hf, _, _, _, _⟩ := mulStrip_of_rep hrep
  obtain ⟨e, heq_c, he⟩ := hf φ rfl
  rw [heq_c] at heqM
  exact ⟨C_out.comp M, e, by rw [heq, heqM, AnnBunchCtx.fill_comp],
    ctxRep_comp_mulZero hC hM, he⟩

private lemma bunchRep_to_annCondEquiv_annotateOne {A : Type*} {n : ℕ} (I : ℕ → Bool)
    {Δ : AnnBunch A ℕ} {Γ : Bunch A} (hVn : Δ.VarsLt n) (r : BunchRep I Δ Γ) :
    ∃ cs, (∀ c ∈ cs, c.Holds I) ∧ (∀ c ∈ cs, c.VarsLt n) ∧ AnnCondEquiv cs Δ Γ.annotateOne := by
  induction r with
  | form φ e he =>
      exact ⟨[.eq e .one],
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; simpa [BoolExpr.evalBool_def] using he,
        fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hVn, trivial⟩,
        .set_one_form φ e⟩
  | aunit e he =>
      exact ⟨[.eq e .one],
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; simpa [BoolExpr.evalBool_def] using he,
        fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hVn, trivial⟩,
        .set_one_aunit e⟩
  | munit e he =>
      exact ⟨[.eq e .one],
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; simpa [BoolExpr.evalBool_def] using he,
        fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hVn, trivial⟩,
        .set_one_munit e⟩
  | add e he _ _ ih₁ ih₂ =>
      obtain ⟨cs₁, h₁, v₁, eq₁⟩ := ih₁ hVn.1; obtain ⟨cs₂, h₂, v₂, eq₂⟩ := ih₂ hVn.2.1
      refine ⟨(cs₁ ++ cs₂) ++ [.eq e .one], fun c hc => ?_, fun c hc => ?_,
        .trans (.add_congr eq₁ eq₂) (.set_one_add _ _ e)⟩
      · rcases List.mem_append.mp hc with h | h
        · rcases List.mem_append.mp h with h' | h' <;> [exact h₁ c h'; exact h₂ c h']
        · rcases List.mem_singleton.mp h with rfl; simpa [BoolExpr.evalBool_def] using he
      · rcases List.mem_append.mp hc with h | h
        · rcases List.mem_append.mp h with h' | h' <;> [exact v₁ c h'; exact v₂ c h']
        · rcases List.mem_singleton.mp h with rfl; exact ⟨hVn.2.2, trivial⟩
  | mul _ _ ih₁ ih₂ =>
      obtain ⟨cs₁, h₁, v₁, eq₁⟩ := ih₁ hVn.1; obtain ⟨cs₂, h₂, v₂, eq₂⟩ := ih₂ hVn.2
      refine ⟨cs₁ ++ cs₂, fun c hc => ?_, fun c hc => ?_, .mul_congr eq₁ eq₂⟩
      · rcases List.mem_append.mp hc with h | h <;> [exact h₁ c h; exact h₂ c h]
      · rcases List.mem_append.mp hc with h | h <;> [exact v₁ c h; exact v₂ c h]
  | @mulZeroL Z Δ' Γ' hZ _ ih =>
      obtain ⟨cs, hcs, vcs, eq⟩ := ih hVn.2
      have hdrop : AnnCondEquiv Z.allZero (.mul Z Δ') Δ' :=
        .trans (.mul_comm Z Δ') (.drop_zero_right Δ' Z)
      refine ⟨Z.allZero ++ cs, fun c hc => ?_, fun c hc => ?_, .trans hdrop eq⟩
      · rcases List.mem_append.mp hc with h | h
        · exact (AnnBunch.allZero_holds_iff I Z).mpr hZ c h
        · exact hcs c h
      · rcases List.mem_append.mp hc with h | h
        · exact annBunch_varsLt_allZero hVn.1 c h
        · exact vcs c h
  | mulZeroR Z hZ _ ih =>
      obtain ⟨cs, hcs, vcs, eq⟩ := ih hVn.1
      refine ⟨Z.allZero ++ cs, fun c hc => ?_, fun c hc => ?_, .trans (.drop_zero_right _ Z) eq⟩
      · rcases List.mem_append.mp hc with h | h
        · exact (AnnBunch.allZero_holds_iff I Z).mpr hZ c h
        · exact hcs c h
      · rcases List.mem_append.mp hc with h | h
        · exact annBunch_varsLt_allZero hVn.2 c h
        · exact vcs c h

private lemma adequate_mulLeaf {A : Type*} {Γ : Bunch A} {φ : BIFormula A} {n₀ : ℕ}
    {I₀ : ℕ → Bool} {Δ₀ : AnnBunch A ℕ} (hVn : Δ₀.VarsLt n₀) (r : BunchRep I₀ Δ₀ Γ)
    {M : AnnBunchCtx A ℕ} {Ξ : AnnBunch A ℕ} {e : BoolExpr ℕ}
    (heq : Δ₀ = M.fill Ξ) (hM : MulZeroCtx I₀ M) (he : e.evalBool I₀ = true) (heV : e.VarsLt n₀)
    (R₀ : LBIBReduction (M.fill Ξ) φ) (hcon : R₀.constraints = M.mulHoleConstraints (.eq e .one))
    (htree : R₀.toTree = .node (M.fill Ξ, φ) []) :
    ∃ (n₁ : ℕ) (I₁ : ℕ → Bool) (R : LBIBReduction Δ₀ φ),
      n₀ ≤ n₁ ∧ (∀ x < n₀, I₁ x = I₀ x) ∧ (∀ c ∈ R.constraints, c.Holds I₁) ∧
      (∀ c ∈ R.constraints, c.VarsLt n₁) ∧ TreeVarsLt n₁ R.toTree ∧
      R.evalTree I₁ = .node (Γ, φ) [] := by
  subst heq
  have hMV : M.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M Ξ).mp hVn |>.1
  refine ⟨n₀, I₀, R₀, le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [hcon]; exact mulZeroCtx_mulHoleConstraints hM (by simpa [BoolExpr.evalBool_def] using he)
  · rw [hcon]; exact annBunchCtx_varsLt_mulHoleConstraints hMV ⟨heV, trivial⟩
  · rw [htree]; exact .node hVn (fun _ hm => nomatch hm)
  · rw [LBIBReduction.evalTree_def, htree, SeqTree.map_node, List.map_nil, r.evalBunch_eq]

private lemma adequate_ctx1 {A : Type*} {Γ₀ Γ₁ : Bunch A} {C : BunchCtx A} {χ : BIFormula A}
    {n₀ : ℕ} {I₀ : ℕ → Bool} {Δ₀ : AnnBunch A ℕ} {C_out : AnnBunchCtx A ℕ}
    {e : BoolExpr ℕ} {Ξ₀ Ξ₁ : AnnBunch A ℕ} {D₁ : LBIDeriv (C.fill Γ₁) χ}
    (hVn : Δ₀.VarsLt n₀) (r₀ : BunchRep I₀ Δ₀ (C.fill Γ₀))
    (heq : Δ₀ = C_out.fill Ξ₀) (hC : CtxRep I₀ C_out C) (he : e.evalBool I₀ = true)
    (hΞ₁V : Ξ₁.VarsLt n₀) (heV : e.VarsLt n₀) (r₁ : BunchRep I₀ (C_out.fill Ξ₁) (C.fill Γ₁))
    (step : LBIBReduction (C_out.fill Ξ₁) χ → LBIBReduction (C_out.fill Ξ₀) χ)
    (hcon : ∀ R', (step R').constraints = .eq e .one :: (C_out.activeConstraints ++ R'.constraints))
    (htree : ∀ R', (step R').toTree = .node (C_out.fill Ξ₀, χ) [R'.toTree])
    (ih : ∀ {n'} (I' : ℕ → Bool) (Δ' : AnnBunch A ℕ), Δ'.VarsLt n' → BunchRep I' Δ' (C.fill Γ₁) →
      ∃ (n'' : ℕ) (I'' : ℕ → Bool) (R : LBIBReduction Δ' χ),
        n' ≤ n'' ∧ (∀ x < n', I'' x = I' x) ∧ (∀ c ∈ R.constraints, c.Holds I'') ∧
        (∀ c ∈ R.constraints, c.VarsLt n'') ∧ TreeVarsLt n'' R.toTree ∧
        R.evalTree I'' = D₁.toTree) :
    ∃ (n₁ : ℕ) (I₁ : ℕ → Bool) (R : LBIBReduction Δ₀ χ),
      n₀ ≤ n₁ ∧ (∀ x < n₀, I₁ x = I₀ x) ∧ (∀ c ∈ R.constraints, c.Holds I₁) ∧
      (∀ c ∈ R.constraints, c.VarsLt n₁) ∧ TreeVarsLt n₁ R.toTree ∧
      R.evalTree I₁ = .node (C.fill Γ₀, χ) [D₁.toTree] := by
  subst heq
  have hCV : C_out.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C_out Ξ₀).mp hVn |>.1
  obtain ⟨n₁, I₁, R₁, hn, hag, hR₁, hR₁V, ht₁V, ht₁⟩ :=
    ih I₀ (C_out.fill Ξ₁) ((annBunchCtx_varsLt_fill_iff C_out Ξ₁).mpr ⟨hCV, hΞ₁V⟩) r₁
  refine ⟨n₁, I₁, step R₁, hn, hag, ?_, ?_, ?_, ?_⟩
  · rw [hcon]; intro c hc; rcases List.mem_cons.mp hc with rfl | hmem
    · simp only [BoolConstraint.holds_eq, ← BoolExpr.evalBool_def,
        boolExpr_evalBool_eq_of_agree hag heV]; exact he
    · rcases List.mem_append.mp hmem with h | h
      · exact (boolConstraint_holds_iff_of_agree hag
          (annBunchCtx_varsLt_activeConstraints hCV c h)).mpr (ctxRep_activeConstraints hC c h)
      · exact hR₁ c h
  · rw [hcon]; intro c hc; rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨boolExpr_varsLt_mono hn heV, trivial⟩
    · rcases List.mem_append.mp hmem with h | h
      · exact boolConstraint_varsLt_mono hn (annBunchCtx_varsLt_activeConstraints hCV c h)
      · exact hR₁V c h
  · rw [htree]; exact .node (annBunch_varsLt_mono hn hVn) (fun c hc => by
      rcases List.mem_singleton.mp hc with rfl; exact ht₁V)
  · rw [LBIBReduction.evalTree_def, htree, SeqTree.map_node, List.map_cons, List.map_nil]
    have hroot : (C_out.fill Ξ₀).evalBunch I₁ = C.fill Γ₀ := by
      rw [annBunch_evalBunch_eq_of_agree hag hVn, r₀.evalBunch_eq]
    exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
      (by simpa [LBIBReduction.evalTree_def] using ht₁)

private lemma agree_trans {n₀ n₁ : ℕ} {I₀ I₁ I₂ : ℕ → Bool} (hn : n₀ ≤ n₁)
    (h₁ : ∀ x < n₀, I₁ x = I₀ x) (h₂ : ∀ x < n₁, I₂ x = I₁ x) :
    ∀ x < n₀, I₂ x = I₀ x := fun x hx => (h₂ x (Nat.lt_of_lt_of_le hx hn)).trans (h₁ x hx)

private lemma adequate_nat {A : Type*} {Γ : Bunch A} {φ : BIFormula A} (D : LBIDeriv Γ φ) :
    ∀ {n₀ : ℕ} (I₀ : ℕ → Bool) (Δ₀ : AnnBunch A ℕ),
      Δ₀.VarsLt n₀ → BunchRep I₀ Δ₀ Γ →
      ∃ (n₁ : ℕ) (I₁ : ℕ → Bool) (R : LBIBReduction Δ₀ φ),
        n₀ ≤ n₁ ∧ (∀ x < n₀, I₁ x = I₀ x) ∧ (∀ c ∈ R.constraints, c.Holds I₁) ∧
        (∀ c ∈ R.constraints, c.VarsLt n₁) ∧ TreeVarsLt n₁ R.toTree ∧ R.evalTree I₁ = D.toTree := by
  induction D with
  | taut φ =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨M, _, hM, hΔ, _, hf, _, _, _, _⟩ := mulStrip_of_rep r
      obtain ⟨e, heq_c, he⟩ := hf φ rfl; rw [heq_c] at hΔ; subst hΔ
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M (.form φ e)).mp hVn |>.2
      exact adequate_mulLeaf hVn r rfl hM he heV (.taut M φ e) rfl rfl
  | botL C φ =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C', e, heq, hC', he⟩ := rep_decomp_form r
      subst heq
      have hCV : C'.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form .bot e)).mp hVn |>.1
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form .bot e)).mp hVn |>.2
      refine ⟨n₀, I₀, .botL C' φ e, le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · simpa [BoolExpr.evalBool_def] using he
        · exact ctxRep_activeConstraints hC' c hc'
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨heV, trivial⟩
        · exact annBunchCtx_varsLt_activeConstraints hCV c hc'
      · exact .node hVn (fun _ hm => nomatch hm)
      · simp [LBIBReduction.evalTree_def, LBIBReduction.toTree_botL, LBIDeriv.toTree_botL,
          r.evalBunch_eq]
  | mtopR =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨M, _, hM, hΔ, _, _, _, hm, _, _⟩ := mulStrip_of_rep r
      obtain ⟨e, heq_c, he⟩ := hm rfl; rw [heq_c] at hΔ; subst hΔ
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M (.munit e)).mp hVn |>.2
      exact adequate_mulLeaf hVn r rfl hM he heV (.mtopR M e) rfl rfl
  | topR =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨M, _, hM, hΔ, _, _, ha, _, _, _⟩ := mulStrip_of_rep r
      obtain ⟨e, heq_c, he⟩ := ha rfl; rw [heq_c] at hΔ; subst hΔ
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M (.aunit e)).mp hVn |>.2
      exact adequate_mulLeaf hVn r rfl hM he heV (.topR M e) rfl rfl
  | @wandL C Δ Δ' φ ψ χ D₁ D₂ ih₁ ih₂ =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C_out, Δ₁₃, hC, hrep, heq⟩ := repDecomp_step r rfl
      obtain ⟨M₁, _, hM₁, heqM₁, _, _, _, _, hmul, _⟩ := mulStrip_of_rep hrep
      obtain ⟨Δ₁₂, Δ₃, heq_mul, r₁₂, r₃⟩ := hmul (.mul Δ Δ') (.form (.wand φ ψ)) rfl
      obtain ⟨M₂, _, hM₂, heqM₂, _, hf, _, _, _, _⟩ := mulStrip_of_rep r₃
      obtain ⟨e, heq_f, he⟩ := hf (.wand φ ψ) rfl
      rw [heq_f] at heqM₂; rw [heq_mul, heqM₂] at heqM₁; rw [heqM₁] at heq
      rw [← AnnBunchCtx.fill_comp] at heq; subst heq
      set C' := C_out.comp M₁
      have hC' : CtxRep I₀ C' C := ctxRep_comp_mulZero hC hM₁
      have hC'V : C'.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' _).mp hVn |>.1
      have hmulV := (annBunchCtx_varsLt_fill_iff C' _).mp hVn |>.2
      have hΔ₁₂V : Δ₁₂.VarsLt n₀ := hmulV.1
      have hMV : M₂.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M₂ _).mp hmulV.2 |>.1
      have heV : e.VarsLt n₀ :=
        (annBunchCtx_varsLt_fill_iff M₂ (.form (.wand φ ψ) e)).mp hmulV.2 |>.2
      let w := Δ₁₂.mulWidth; let V : List ℕ := List.ofFn (fun j : Fin w => n₀ + j.1)
      obtain ⟨I_m, hm_ag, hV, hVpV, hVnV, r_p, r_n⟩ := mul_split_nat hΔ₁₂V r₁₂ false
      simp only [Bool.false_eq_true, ↓reduceIte] at r_p r_n
      let n_m := n₀ + w
      have hposV : (Δ₁₂.mulPos V).VarsLt n_m :=
        annBunch_varsLt_mulWithExprs (annBunch_varsLt_mono (by omega) hΔ₁₂V) hVpV
      have hnegV : (Δ₁₂.mulNeg V).VarsLt n_m :=
        annBunch_varsLt_mulWithExprs (annBunch_varsLt_mono (by omega) hΔ₁₂V) hVnV
      have he_m : e.evalBool I_m = true := by
        rw [boolExpr_evalBool_eq_of_agree hm_ag heV]; exact he
      obtain ⟨n₁, I₁, R₁, hn₁, hag₁, hR₁, hR₁V, ht₁V, ht₁⟩ := ih₁ I_m (Δ₁₂.mulPos V) hposV r_p
      have hnegV₁ : (Δ₁₂.mulNeg V).VarsLt n₁ := annBunch_varsLt_mono hn₁ hnegV
      have heV₁ : e.VarsLt n₁ := boolExpr_varsLt_mono (by omega) heV
      have hC'V₁ : C'.VarsLt n₁ := annBunchCtx_varsLt_mono (by omega) hC'V
      have r₂_in : BunchRep I₁ (C'.fill (.mul (Δ₁₂.mulNeg V) (.form ψ e)))
          (C.fill (.mul Δ (.form ψ))) :=
        ctxRep_fill (ctxRep_of_agree (agree_trans (by omega) hm_ag hag₁) hC'V hC')
          (.mul (bunchRep_of_agree hag₁ hnegV r_n)
            (.form ψ e (by
              rw [boolExpr_evalBool_eq_of_agree hag₁ (boolExpr_varsLt_mono (by omega) heV)]
              exact he_m)))
      obtain ⟨n₂, I₂, R₂, hn₂, hag₂, hR₂, hR₂V, ht₂V, ht₂⟩ :=
        ih₂ I₁ (C'.fill (.mul (Δ₁₂.mulNeg V) (.form ψ e)))
          ((annBunchCtx_varsLt_fill_iff C' _).mpr ⟨hC'V₁, hnegV₁, heV₁⟩) r₂_in
      have hag_02 : ∀ x < n₀, I₂ x = I₀ x :=
        agree_trans (by omega) hm_ag (agree_trans hn₁ hag₁ hag₂)
      refine ⟨n₂, I₂, LBIBReduction.wandL C' M₂ V hV R₁ R₂, by omega, hag_02, ?_, ?_, ?_, ?_⟩
      · simp only [LBIBReduction.constraints_wandL, List.mem_append]
        rintro c (((hc | hc) | hc) | hc)
        · have hM₂' : ∀ c ∈ M₂.mulHoleConstraints (.eq e .one), c.Holds I₀ :=
            mulZeroCtx_mulHoleConstraints hM₂ (by simpa [BoolExpr.evalBool_def] using he)
          have hc₀ : (BoolConstraint.eq e .one).VarsLt n₀ := ⟨heV, trivial⟩
          exact (boolConstraint_holds_iff_of_agree hag_02
            (annBunchCtx_varsLt_mulHoleConstraints hMV hc₀ c hc)).mpr (hM₂' c hc)
        · exact (boolConstraint_holds_iff_of_agree hag_02
            (annBunchCtx_varsLt_activeConstraints hC'V c hc)).mpr
            (ctxRep_activeConstraints hC' c hc)
        · exact (boolConstraint_holds_iff_of_agree hag₂ (hR₁V c hc)).mpr (hR₁ c hc)
        · exact hR₂ c hc
      · simp only [LBIBReduction.constraints_wandL, List.mem_append]
        rintro c (((hc | hc) | hc) | hc)
        · have hc₀ : (BoolConstraint.eq e .one).VarsLt n₀ := ⟨heV, trivial⟩
          exact boolConstraint_varsLt_mono (by omega)
            (annBunchCtx_varsLt_mulHoleConstraints hMV hc₀ c hc)
        · exact boolConstraint_varsLt_mono (by omega)
            (annBunchCtx_varsLt_activeConstraints hC'V c hc)
        · exact boolConstraint_varsLt_mono hn₂ (hR₁V c hc)
        · exact hR₂V c hc
      · exact .node (annBunch_varsLt_mono (by omega) hVn) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact treeVarsLt_mono hn₂ ht₁V
          · rcases List.mem_singleton.mp hc' with rfl; exact ht₂V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_wandL, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_wandL]
        have hroot : (C'.fill (.mul Δ₁₂ (M₂.fill (.form (.wand φ ψ) e)))).evalBunch I₂ =
            C.fill (.mul (.mul Δ Δ') (.form (.wand φ ψ))) := by
          rw [annBunch_evalBunch_eq_of_agree hag_02 hVn, r.evalBunch_eq]
        have ht₁' : R₁.evalTree I₂ = D₁.toTree := by
          rw [LBIBReduction.evalTree_def, treeVarsLt_map_evalBunch hag₂ ht₁V]; exact ht₁
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using And.intro ht₁' ht₂)
  | @wandR Δ φ ψ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨n₁, I₁, R₁, hn, hag, hR₁, hR₁V, ht₁V, ht₁⟩ :=
        ih I₀ (.mul Δ₀ (.form φ .one)) ⟨hVn, trivial⟩ (.mul r (.form φ .one rfl))
      refine ⟨n₁, I₁, .wandR .one R₁, hn, hag, ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · simp [BoolConstraint.holds_eq]
        · exact hR₁ c hc'
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨trivial, trivial⟩
        · exact hR₁V c hc'
      · exact .node (annBunch_varsLt_mono hn hVn) (fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; exact ht₁V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_wandR, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_wandR]
        have hroot : Δ₀.evalBunch I₁ = Δ := by
          rw [annBunch_evalBunch_eq_of_agree hag hVn, r.evalBunch_eq]
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using ht₁)
  | @sepL C φ ψ χ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C', e, heq, hC', he⟩ := rep_decomp_form r
      have hVn' : (C'.fill (.form (.sep φ ψ) e)).VarsLt n₀ := heq ▸ hVn
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form (.sep φ ψ) e)).mp hVn' |>.2
      exact adequate_ctx1 (Ξ₁ := .mul (.form φ e) (.form ψ e)) hVn r heq hC' he
        ⟨heV, heV⟩ heV (ctxRep_fill hC' (.mul (.form φ e he) (.form ψ e he)))
        (fun R' => .sepL C' R') (fun _ => rfl) (fun _ => rfl) ih
  | @sepR Δ₁ Δ₂ φ ψ D₁ D₂ ih₁ ih₂ =>
      intro n₀ I₀ Δ₀ hVn r
      let w := Δ₀.mulWidth; let V : List ℕ := List.ofFn (fun j : Fin w => n₀ + j.1)
      obtain ⟨I_m, hm_ag, hV, hVpV, hVnV, r₁, r₂⟩ := mul_split_nat hVn r true
      simp only [↓reduceIte] at r₁ r₂
      let n_m := n₀ + w
      have hposV : (Δ₀.mulPos V).VarsLt n_m :=
        annBunch_varsLt_mulWithExprs (annBunch_varsLt_mono (by omega) hVn) hVpV
      have hnegV : (Δ₀.mulNeg V).VarsLt n_m :=
        annBunch_varsLt_mulWithExprs (annBunch_varsLt_mono (by omega) hVn) hVnV
      obtain ⟨n₁, I₁, R₁, hn₁, hag₁, hR₁, hR₁V, ht₁V, ht₁⟩ := ih₁ I_m (Δ₀.mulPos V) hposV r₁
      have r₂' := bunchRep_of_agree hag₁ hnegV r₂
      obtain ⟨n₂, I₂, R₂, hn₂, hag₂, hR₂, hR₂V, ht₂V, ht₂⟩ :=
        ih₂ I₁ (Δ₀.mulNeg V) (annBunch_varsLt_mono hn₁ hnegV) r₂'
      have hag_02 : ∀ x < n₀, I₂ x = I₀ x :=
        agree_trans (by omega) hm_ag (agree_trans hn₁ hag₁ hag₂)
      refine ⟨n₂, I₂, .sepR V hV R₁ R₂, by omega, hag_02, ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_append.mp hc with h | h
        · exact (boolConstraint_holds_iff_of_agree hag₂ (hR₁V c h)).mpr (hR₁ c h)
        · exact hR₂ c h
      · intro c hc; rcases List.mem_append.mp hc with h | h
        · exact boolConstraint_varsLt_mono hn₂ (hR₁V c h)
        · exact hR₂V c h
      · exact .node (annBunch_varsLt_mono (by omega) hVn) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact treeVarsLt_mono hn₂ ht₁V
          · rcases List.mem_singleton.mp hc' with rfl; exact ht₂V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_sepR, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_sepR]
        have hroot : Δ₀.evalBunch I₂ = .mul Δ₁ Δ₂ := by
          rw [annBunch_evalBunch_eq_of_agree hag_02 hVn, r.evalBunch_eq]
        have ht₁' : R₁.evalTree I₂ = D₁.toTree := by
          rw [LBIBReduction.evalTree_def, treeVarsLt_map_evalBunch hag₂ ht₁V]; exact ht₁
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using And.intro ht₁' ht₂)
  | @mtopL C χ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C', e, heq, hC', he⟩ := rep_decomp_form r
      have hVn' : (C'.fill (.form .mtop e)).VarsLt n₀ := heq ▸ hVn
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form .mtop e)).mp hVn' |>.2
      exact adequate_ctx1 (Ξ₁ := .munit e) hVn r heq hC' he heV heV
        (ctxRep_fill hC' (.munit e he)) (fun R' => .mtopL C' R') (fun _ => rfl) (fun _ => rfl) ih
  | @andL C φ ψ χ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C', e, heq, hC', he⟩ := rep_decomp_form r
      have hVn' : (C'.fill (.form (.and φ ψ) e)).VarsLt n₀ := heq ▸ hVn
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form (.and φ ψ) e)).mp hVn' |>.2
      exact adequate_ctx1 (Ξ₁ := .add (.form φ e) (.form ψ e) e) hVn r heq hC' he
        ⟨heV, heV, heV⟩ heV (ctxRep_fill hC' (.add e he (.form φ e he) (.form ψ e he)))
        (fun R' => .andL C' R') (fun _ => rfl) (fun _ => rfl) ih
  | @andR Δ φ ψ D₁ D₂ ih₁ ih₂ =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨n₁, I₁, R₁, hn₁, hag₁, hR₁, hR₁V, ht₁V, ht₁⟩ := ih₁ I₀ Δ₀ hVn r
      obtain ⟨n₂, I₂, R₂, hn₂, hag₂, hR₂, hR₂V, ht₂V, ht₂⟩ :=
        ih₂ I₁ Δ₀ (annBunch_varsLt_mono hn₁ hVn) (bunchRep_of_agree hag₁ hVn r)
      have hag_02 : ∀ x < n₀, I₂ x = I₀ x := agree_trans hn₁ hag₁ hag₂
      refine ⟨n₂, I₂, .andR R₁ R₂, Nat.le_trans hn₁ hn₂, hag_02, ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_append.mp hc with h | h
        · exact (boolConstraint_holds_iff_of_agree hag₂ (hR₁V c h)).mpr (hR₁ c h)
        · exact hR₂ c h
      · intro c hc; rcases List.mem_append.mp hc with h | h
        · exact boolConstraint_varsLt_mono hn₂ (hR₁V c h)
        · exact hR₂V c h
      · exact .node (annBunch_varsLt_mono (Nat.le_trans hn₁ hn₂) hVn) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact treeVarsLt_mono hn₂ ht₁V
          · rcases List.mem_singleton.mp hc' with rfl; exact ht₂V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_andR, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_andR]
        have hroot : Δ₀.evalBunch I₂ = Δ := by
          rw [annBunch_evalBunch_eq_of_agree hag_02 hVn, r.evalBunch_eq]
        have ht₁' : R₁.evalTree I₂ = D₁.toTree := by
          rw [LBIBReduction.evalTree_def, treeVarsLt_map_evalBunch hag₂ ht₁V]; exact ht₁
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using And.intro ht₁' ht₂)
  | @topL C χ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C', e, heq, hC', he⟩ := rep_decomp_form r
      have hVn' : (C'.fill (.form .top e)).VarsLt n₀ := heq ▸ hVn
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form .top e)).mp hVn' |>.2
      exact adequate_ctx1 (Ξ₁ := .aunit e) hVn r heq hC' he heV heV
        (ctxRep_fill hC' (.aunit e he)) (fun R' => .topL C' R') (fun _ => rfl) (fun _ => rfl) ih
  | @orL C φ ψ χ D₁ D₂ ih₁ ih₂ =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C', e, heq, hC', he⟩ := rep_decomp_form r
      subst heq
      have hCV : C'.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form (.or φ ψ) e)).mp hVn |>.1
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' (.form (.or φ ψ) e)).mp hVn |>.2
      obtain ⟨n₁, I₁, R₁, hn₁, hag₁, hR₁, hR₁V, ht₁V, ht₁⟩ :=
        ih₁ I₀ (C'.fill (.form φ e)) ((annBunchCtx_varsLt_fill_iff C' _).mpr ⟨hCV, heV⟩)
          (ctxRep_fill hC' (.form φ e he))
      have he₁ : e.evalBool I₁ = true := by
        rw [boolExpr_evalBool_eq_of_agree hag₁ heV]; exact he
      obtain ⟨n₂, I₂, R₂, hn₂, hag₂, hR₂, hR₂V, ht₂V, ht₂⟩ :=
        ih₂ I₁ (C'.fill (.form ψ e))
          ((annBunchCtx_varsLt_fill_iff C' _).mpr
            ⟨annBunchCtx_varsLt_mono hn₁ hCV, boolExpr_varsLt_mono hn₁ heV⟩)
          (ctxRep_fill (ctxRep_of_agree hag₁ hCV hC') (.form ψ e he₁))
      have hag_02 : ∀ x < n₀, I₂ x = I₀ x := agree_trans hn₁ hag₁ hag₂
      refine ⟨n₂, I₂, .orL C' R₁ R₂, Nat.le_trans hn₁ hn₂, hag_02, ?_, ?_, ?_, ?_⟩
      · simp only [LBIBReduction.constraints_orL, List.mem_cons, List.mem_append]
        rintro c (rfl | (hc | hc) | hc)
        · simp only [BoolConstraint.holds_eq, ← BoolExpr.evalBool_def,
            boolExpr_evalBool_eq_of_agree hag_02 heV]; exact he
        · exact (boolConstraint_holds_iff_of_agree hag_02
            (annBunchCtx_varsLt_activeConstraints hCV c hc)).mpr
            (ctxRep_activeConstraints hC' c hc)
        · exact (boolConstraint_holds_iff_of_agree hag₂ (hR₁V c hc)).mpr (hR₁ c hc)
        · exact hR₂ c hc
      · simp only [LBIBReduction.constraints_orL, List.mem_cons, List.mem_append]
        rintro c (rfl | (hc | hc) | hc)
        · exact ⟨boolExpr_varsLt_mono (Nat.le_trans hn₁ hn₂) heV, trivial⟩
        · exact boolConstraint_varsLt_mono (Nat.le_trans hn₁ hn₂)
            (annBunchCtx_varsLt_activeConstraints hCV c hc)
        · exact boolConstraint_varsLt_mono hn₂ (hR₁V c hc)
        · exact hR₂V c hc
      · exact .node (annBunch_varsLt_mono (Nat.le_trans hn₁ hn₂) hVn) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact treeVarsLt_mono hn₂ ht₁V
          · rcases List.mem_singleton.mp hc' with rfl; exact ht₂V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_orL, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_orL]
        have hroot : (C'.fill (.form (.or φ ψ) e)).evalBunch I₂ = C.fill (.form (.or φ ψ)) := by
          rw [annBunch_evalBunch_eq_of_agree hag_02 hVn, r.evalBunch_eq]
        have ht₁' : R₁.evalTree I₂ = D₁.toTree := by
          rw [LBIBReduction.evalTree_def, treeVarsLt_map_evalBunch hag₂ ht₁V]; exact ht₁
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using And.intro ht₁' ht₂)
  | @orR1 Δ φ ψ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨n₁, I₁, R₁, hn, hag, hR₁, hR₁V, ht₁V, ht₁⟩ := ih I₀ Δ₀ hVn r
      refine ⟨n₁, I₁, .orR1 R₁, hn, hag, hR₁, hR₁V, .node (annBunch_varsLt_mono hn hVn)
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ht₁V), ?_⟩
      simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_orR1, SeqTree.map_node,
        List.map_cons, List.map_nil, LBIDeriv.toTree_orR1]
      have hroot : Δ₀.evalBunch I₁ = Δ := by
        rw [annBunch_evalBunch_eq_of_agree hag hVn, r.evalBunch_eq]
      exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
        (by simpa [LBIBReduction.evalTree_def] using ht₁)
  | @orR2 Δ φ ψ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨n₁, I₁, R₁, hn, hag, hR₁, hR₁V, ht₁V, ht₁⟩ := ih I₀ Δ₀ hVn r
      refine ⟨n₁, I₁, .orR2 R₁, hn, hag, hR₁, hR₁V, .node (annBunch_varsLt_mono hn hVn)
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ht₁V), ?_⟩
      simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_orR2, SeqTree.map_node,
        List.map_cons, List.map_nil, LBIDeriv.toTree_orR2]
      have hroot : Δ₀.evalBunch I₁ = Δ := by
        rw [annBunch_evalBunch_eq_of_agree hag hVn, r.evalBunch_eq]
      exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
        (by simpa [LBIBReduction.evalTree_def] using ht₁)
  | @impL C Δ φ ψ χ D₁ D₂ ih₁ ih₂ =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C_out, Δ_in, hC, hrep, heq⟩ := repDecomp_step r rfl
      obtain ⟨M₁, _, hM₁, heqM₁, _, _, _, _, _, hadd⟩ := mulStrip_of_rep hrep
      obtain ⟨Δ₁, Δ₂, e₀, heq_add, he₀, rΔ₁, r₂⟩ := hadd Δ (.form (.imp φ ψ)) rfl
      obtain ⟨M₂, _, hM₂, heqM₂, _, hf, _, _, _, _⟩ := mulStrip_of_rep r₂
      obtain ⟨e, heq_f, he⟩ := hf (.imp φ ψ) rfl
      rw [heq_f] at heqM₂; rw [heq_add, heqM₂] at heqM₁; rw [heqM₁] at heq
      rw [← AnnBunchCtx.fill_comp] at heq; subst heq
      set C' := C_out.comp M₁
      have hC' : CtxRep I₀ C' C := ctxRep_comp_mulZero hC hM₁
      have hC'V : C'.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C' _).mp hVn |>.1
      have haddV := (annBunchCtx_varsLt_fill_iff C' _).mp hVn |>.2
      have hΔ₁V : Δ₁.VarsLt n₀ := haddV.1
      have hMV : M₂.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M₂ _).mp haddV.2.1 |>.1
      have heV : e.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff M₂ (.form (.imp φ ψ) e)).mp
        haddV.2.1 |>.2
      have he₀V : e₀.VarsLt n₀ := haddV.2.2
      obtain ⟨n₁, I₁, R₁, hn₁, hag₁, hR₁, hR₁V, ht₁V, ht₁⟩ := ih₁ I₀ Δ₁ hΔ₁V rΔ₁
      have he₁ : e.evalBool I₁ = true := by rw [boolExpr_evalBool_eq_of_agree hag₁ heV]; exact he
      have he₀₁ : e₀.evalBool I₁ = true := by
        rw [boolExpr_evalBool_eq_of_agree hag₁ he₀V]; exact he₀
      have r₂_in : BunchRep I₁ (C'.fill (.add Δ₁ (.form ψ e) e₀)) (C.fill (.add Δ (.form ψ))) :=
        ctxRep_fill (ctxRep_of_agree hag₁ hC'V hC')
          (.add e₀ he₀₁ (bunchRep_of_agree hag₁ hΔ₁V rΔ₁) (.form ψ e he₁))
      obtain ⟨n₂, I₂, R₂, hn₂, hag₂, hR₂, hR₂V, ht₂V, ht₂⟩ :=
        ih₂ I₁ (C'.fill (.add Δ₁ (.form ψ e) e₀))
          ((annBunchCtx_varsLt_fill_iff C' _).mpr ⟨annBunchCtx_varsLt_mono hn₁ hC'V,
            annBunch_varsLt_mono hn₁ hΔ₁V, boolExpr_varsLt_mono hn₁ heV,
            boolExpr_varsLt_mono hn₁ he₀V⟩) r₂_in
      have hag_02 : ∀ x < n₀, I₂ x = I₀ x := agree_trans hn₁ hag₁ hag₂
      refine ⟨n₂, I₂, .impL C' M₂ R₁ R₂, Nat.le_trans hn₁ hn₂, hag_02, ?_, ?_, ?_, ?_⟩
      · simp only [LBIBReduction.constraints_impL, List.mem_append, List.mem_cons]
        rintro c (((hc | (rfl | hc)) | hc) | hc)
        · have hM₂' : ∀ c ∈ M₂.mulHoleConstraints (.eq e .one), c.Holds I₀ :=
            mulZeroCtx_mulHoleConstraints hM₂ (by simpa [BoolExpr.evalBool_def] using he)
          have hc₀ : (BoolConstraint.eq e .one).VarsLt n₀ := ⟨heV, trivial⟩
          exact (boolConstraint_holds_iff_of_agree hag_02
            (annBunchCtx_varsLt_mulHoleConstraints hMV hc₀ c hc)).mpr (hM₂' c hc)
        · simp only [BoolConstraint.holds_eq, ← BoolExpr.evalBool_def,
            boolExpr_evalBool_eq_of_agree hag_02 he₀V]; exact he₀
        · exact (boolConstraint_holds_iff_of_agree hag_02
            (annBunchCtx_varsLt_activeConstraints hC'V c hc)).mpr
            (ctxRep_activeConstraints hC' c hc)
        · exact (boolConstraint_holds_iff_of_agree hag₂ (hR₁V c hc)).mpr (hR₁ c hc)
        · exact hR₂ c hc
      · simp only [LBIBReduction.constraints_impL, List.mem_append, List.mem_cons]
        rintro c (((hc | (rfl | hc)) | hc) | hc)
        · have hc₀ : (BoolConstraint.eq e .one).VarsLt n₀ := ⟨heV, trivial⟩
          exact boolConstraint_varsLt_mono (Nat.le_trans hn₁ hn₂)
            (annBunchCtx_varsLt_mulHoleConstraints hMV hc₀ c hc)
        · exact ⟨boolExpr_varsLt_mono (Nat.le_trans hn₁ hn₂) he₀V, trivial⟩
        · exact boolConstraint_varsLt_mono (Nat.le_trans hn₁ hn₂)
            (annBunchCtx_varsLt_activeConstraints hC'V c hc)
        · exact boolConstraint_varsLt_mono hn₂ (hR₁V c hc)
        · exact hR₂V c hc
      · exact .node (annBunch_varsLt_mono (Nat.le_trans hn₁ hn₂) hVn) (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact treeVarsLt_mono hn₂ ht₁V
          · rcases List.mem_singleton.mp hc' with rfl; exact ht₂V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_impL, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_impL]
        have hroot : (C'.fill (.add Δ₁ (M₂.fill (.form (.imp φ ψ) e)) e₀)).evalBunch I₂ =
            C.fill (.add Δ (.form (.imp φ ψ))) := by
          rw [annBunch_evalBunch_eq_of_agree hag_02 hVn, r.evalBunch_eq]
        have ht₁' : R₁.evalTree I₂ = D₁.toTree := by
          rw [LBIBReduction.evalTree_def, treeVarsLt_map_evalBunch hag₂ ht₁V]; exact ht₁
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using And.intro ht₁' ht₂)
  | @impR Δ φ ψ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨n₁, I₁, R₁, hn, hag, hR₁, hR₁V, ht₁V, ht₁⟩ :=
        ih I₀ (.add Δ₀ (.form φ .one) .one) ⟨hVn, trivial, trivial⟩
          (.add .one rfl r (.form φ .one rfl))
      refine ⟨n₁, I₁, .impR .one .one R₁, hn, hag, ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · simp [BoolConstraint.holds_eq]
        · rcases List.mem_cons.mp hc' with rfl | hc'' <;>
            [simp [BoolConstraint.holds_eq]; exact hR₁ c hc'']
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨trivial, trivial⟩
        · rcases List.mem_cons.mp hc' with rfl | hc'' <;>
            [exact ⟨trivial, trivial⟩; exact hR₁V c hc'']
      · exact .node (annBunch_varsLt_mono hn hVn) (fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; exact ht₁V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_impR, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_impR]
        have hroot : Δ₀.evalBunch I₁ = Δ := by
          rw [annBunch_evalBunch_eq_of_agree hag hVn, r.evalBunch_eq]
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using ht₁)
  | @weak C Δ₁ Δ₂ χ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C_out, Δ_in, hC, hrep, heq⟩ := repDecomp_step r rfl
      obtain ⟨M₁, _, hM₁, heqM₁, _, _, _, _, _, hadd⟩ := mulStrip_of_rep hrep
      obtain ⟨Ξ₁, Ξ₂, e, heq_add, he, r₁, _⟩ := hadd Δ₁ Δ₂ rfl
      rw [heq_add] at heqM₁; rw [heqM₁] at heq; rw [← AnnBunchCtx.fill_comp] at heq
      set C' := C_out.comp M₁
      have hC' : CtxRep I₀ C' C := ctxRep_comp_mulZero hC hM₁
      have hVn' : (C'.fill (.add Ξ₁ Ξ₂ e)).VarsLt n₀ := heq ▸ hVn
      have haddV := (annBunchCtx_varsLt_fill_iff C' _).mp hVn' |>.2
      exact adequate_ctx1 hVn r heq hC' he haddV.1 haddV.2.2 (ctxRep_fill hC' r₁)
        (fun R' => .weak C' R') (fun _ => rfl) (fun _ => rfl) ih
  | @exch Δ₁ Δ₂ χ h D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨cs, hcs, hcsV, eq₁⟩ := bunchRep_to_annCondEquiv_annotateOne I₀ hVn r
      obtain ⟨n₁, I₁, R₁, hn, hag, hR₁, hR₁V, ht₁V, ht₁⟩ :=
        ih I₀ Δ₁.annotateOne (annBunch_varsLt_annotateOne n₀ Δ₁) (bunchRep_annotateOne I₀ Δ₁)
      have eq' : AnnCondEquiv cs Δ₀ Δ₁.annotateOne :=
        List.append_nil cs ▸ .trans eq₁ (AnnCondEquiv.ofBunchEquiv (.symm h))
      refine ⟨n₁, I₁, .exch eq' R₁, hn, hag, ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_append.mp hc with h' | h'
        · exact (boolConstraint_holds_iff_of_agree hag (hcsV c h')).mpr (hcs c h')
        · exact hR₁ c h'
      · intro c hc; rcases List.mem_append.mp hc with h' | h'
        · exact boolConstraint_varsLt_mono hn (hcsV c h')
        · exact hR₁V c h'
      · exact .node (annBunch_varsLt_mono hn hVn) (fun c hc => by
          rcases List.mem_singleton.mp hc with rfl; exact ht₁V)
      · simp only [LBIBReduction.evalTree_def, LBIBReduction.toTree_exch, SeqTree.map_node,
          List.map_cons, List.map_nil, LBIDeriv.toTree_exch]
        have hroot : Δ₀.evalBunch I₁ = Δ₂ := by
          rw [annBunch_evalBunch_eq_of_agree hag hVn, r.evalBunch_eq]
        exact congrArg₂ SeqTree.node (Prod.ext hroot rfl)
          (by simpa [LBIBReduction.evalTree_def] using ht₁)
  | @cont C Δ χ D₁ ih =>
      intro n₀ I₀ Δ₀ hVn r
      obtain ⟨C_out, Δ₁, hC, hrep, heq⟩ := repDecomp_step r rfl
      have hVn' : (C_out.fill Δ₁).VarsLt n₀ := heq ▸ hVn
      have hΔ₁V : Δ₁.VarsLt n₀ := (annBunchCtx_varsLt_fill_iff C_out Δ₁).mp hVn' |>.2
      exact adequate_ctx1 (e := .one) (Ξ₁ := .add Δ₁ Δ₁ .one) hVn r heq hC rfl
        ⟨hΔ₁V, hΔ₁V, trivial⟩ trivial (ctxRep_fill hC (.add .one rfl hrep hrep))
        (fun R' => .cont C_out .one R') (fun _ => rfl) (fun _ => rfl) ih

/-- Harland–Pym Adequacy (`main.tex`, lines 380 and 403–404): every `LBI` derivation `D` of `Γ ▷ φ`
yields a satisfiable `LBI_B` reduction tree `R` from `Γ.annotateOne` and a Boolean assignment `I`
satisfying `R.constraints` such that `R.evalTree I = D.toTree` (`ν_I(R) = D`) and `R.eval I`
produces an `LBI` derivation of `Γ ▷ φ`. -/
theorem LBIBReduction.adequate {A : Type*} {Γ : Bunch A} {φ : BIFormula A} (D : LBIDeriv Γ φ) :
    ∃ (R : LBIBReduction (Γ.annotateOne : AnnBunch A ℕ) φ) (I : ℕ → Bool),
      (∀ c ∈ R.constraints, c.Holds I) ∧ R.evalTree I = D.toTree ∧
      ∃ D' : LBIDeriv (AnnBunch.evalBunch I (Γ.annotateOne : AnnBunch A ℕ)) φ,
        R.eval I = some D' := by
  obtain ⟨_, I, R, _, _, hI, _, _, htree⟩ :=
    adequate_nat D (fun _ => false) Γ.annotateOne
      (annBunch_varsLt_annotateOne 0 Γ) (bunchRep_annotateOne _ Γ)
  obtain ⟨D', hD'⟩ := (R.faithful I hI).2.2
  exact ⟨R, I, hI, htree, D', hD'⟩

end Adequacy

end Papers.arxiv_2301_02125
