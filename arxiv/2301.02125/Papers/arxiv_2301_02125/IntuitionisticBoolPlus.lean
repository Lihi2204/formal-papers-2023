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

public import Papers.arxiv_2301_02125.IntuitionisticBool

/-!
# Locally Faithful and Adequate Constraint System `LK⁺ ⊕ B`

Formalization of the Boolean-algebra constraint system `LK⁺ ⊕ B` and its local faithfulness and
adequacy with respect to the multiple-conclusion intuitionistic sequent calculus `LJ⁺` from
Section 6.2 of Gheorghiu and Pym, *Defining Logical Systems via Algebraic Constraints on Proofs*
(`arXiv:2301.02125v1`), together with counterexample witnesses documenting the Figure 10 rule
discrepancies.

## Main declarations

- Repaired locally faithful and adequate constraint system `LK⁺ ⊕ B`: `LKPlusBoolRule`,
  `lkPlusBoolCalculus`, `lkPlusBool_isFaithfulTo_ljPlus`, `lkPlusBool_isAdequateFor_ljPlus`,
  `lkPlusBool_proves_iff_ljPlusProves`, `lkPlusBool_proves_iff_ljProves`.
- Counterexample witnesses for Figure 10 discrepancies: `LKPlusBoolLitRule`,
  `lkPlusBoolLit_ax_not_faithful`, `lkPlusBoolLit_impR_peirce`,
  `peirce_not_ljPlusProves`, `lkPlusBoolLit_orR_not_adequate`.

## Source correspondence

- `main.tex` (, Figure 10
  , Proposition 6.11 ): `LKPlusBoolRule`,
  `lkPlusBoolCalculus`, `lkPlusBool_isFaithfulTo_ljPlus`, `lkPlusBool_isAdequateFor_ljPlus`.

## Formalization Notes

- In Section 6.2, Figure 10 omits `e₁ = 1 ∧ e₂ = 1` on `ax`
  (`lkPlusBoolLit_ax_not_faithful`), leaves the side-succedent `Δ` unscaled in `→_R^B` and
  `¬_R^B` so that classical Peirce's law becomes derivable (`lkPlusBoolLit_impR_peirce`,
  `peirce_not_ljPlusProves`), and splits `∨_R^B` into `φ · (xy) ; ψ · (xȳ)` so no rule instance
  erases to the `LJ⁺` `∨_R` inference (`lkPlusBoolLit_orR_not_adequate`), alongside printing `;`
  for `,` in `¬_L^B` (`¬ φ ; Γ ▷ Δ`). The repaired calculus `lkPlusBoolCalculus` establishes both
  faithfulness and adequacy with respect to `ljPlusCalculus` under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v

/-! ### Locally Faithful and Adequate Constraint System `LK⁺ ⊕ B` (Section 6.2) -/

/-- Constraint rules of the locally faithful and adequate Boolean constraint system `LK⁺ ⊕ B`
with active-formula constraints `e = 1`, side-succedent suppression in `¬_R^B` and `→_R^B`, and
non-splitting `∨_R^B`. -/
inductive LKPlusBoolRule (A : Type u) (X : Type v) :
    ConstraintRule (EnrichedIPLSequent A X) (IPLBoolEq X) where
  | ax (φ : PropExpr (iplAlphabet A)) (e₁ e₂ : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form φ e₁) Γ, .semi Δ (.form φ e₂))
        [.inr (e₁, .one), .inr (e₂, .one)]
  | wL (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form φ e) Γ, Δ) [.inl (Γ, Δ), .inr (e, .one)]
  | wR (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (Γ, .semi Δ (.form φ e)) [.inl (Γ, Δ), .inr (e, .one)]
  | cL (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form φ e) Γ, Δ)
        [.inl (.comma (.form φ e) (.comma (.form φ e) Γ), Δ), .inr (e, .one)]
  | exch (Γ Γ' Δ Δ' : EnrichedIPLDatum A X)
      (hΓ : EnrichedIPLContextEquiv Γ Γ') (hΔ : EnrichedIPLContextEquiv Δ Δ') :
      LKPlusBoolRule A X (Γ, Δ) [.inl (Γ', Δ')]
  | negL (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form (iplNeg φ) e) Γ, Δ)
        [.inl (Γ, .semi Δ (.form φ e)), .inr (e, .one)]
  | negR (φ : PropExpr (iplAlphabet A)) (e y : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (Γ, .semi Δ (.form (iplNeg φ) e))
        [.inl (.comma (.form φ (.mul e y)) Γ, .empty), .inr (.mul e y, .one)]
  | andL (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form (iplAnd φ ψ) e) Γ, Δ)
        [.inl (.comma (.form φ e) (.comma (.form ψ e) Γ), Δ), .inr (e, .one)]
  | andR (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (Γ, .semi Δ (.form (iplAnd φ ψ) e))
        [.inl (Γ, .semi Δ (.form φ e)), .inl (Γ, .semi Δ (.form ψ e)), .inr (e, .one)]
  | orL (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form (iplOr φ ψ) e) Γ, Δ)
        [.inl (.comma (.form φ e) Γ, Δ), .inl (.comma (.form ψ e) Γ, Δ), .inr (e, .one)]
  | orR (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (Γ, .semi (.form (iplOr φ ψ) e) Δ)
        [.inl (Γ, .semi (.form φ e) (.semi (.form ψ e) Δ)), .inr (e, .one)]
  | impL (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (.comma (.form (iplImp φ ψ) e) Γ, Δ)
        [.inl (Γ, .semi Δ (.form φ e)), .inl (.comma (.form ψ e) Γ, Δ), .inr (e, .one)]
  | impR (φ ψ : PropExpr (iplAlphabet A)) (e y : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolRule A X (Γ, .semi (.form (iplImp φ ψ) e) Δ)
        [.inl (.comma Γ (.form φ (.mul e y)), .form ψ (.mul e y)), .inr (.mul e y, .one)]

/-- The locally faithful and adequate constraint calculus `LK⁺ ⊕ B`. -/
def lkPlusBoolCalculus (A : Type u) (X : Type v) :
    ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X) :=
  {LKPlusBoolRule A X}

/-- Local faithfulness of `LK⁺ ⊕ B` with respect to `LJ⁺` under the choice ergo `σ`: every
coherent `LK⁺ ⊕ B`-reduction erases to a genuine proof tree in `LJ⁺`. -/
theorem lkPlusBool_isFaithfulTo_ljPlus (A : Type u) [Nonempty A] (X : Type v) :
    (lkPlusBoolCalculus A X).IsFaithfulTo evalIPLBoolEq choiceErgo (ljPlusCalculus A) := by
  apply ConstraintCalculus.isFaithfulTo_of_ruleMap
  intro r hr I s ps happ hc
  rw [lkPlusBoolCalculus, Set.mem_singleton_iff] at hr; subst hr
  have hm : LJPlusRule A ∈ (ljPlusCalculus A).rules := Set.mem_singleton _
  cases happ with
  | ax φ e₁ e₂ Γ Δ =>
      have h1 : e₁.eval I = true := hc (e₁, .one) (by simp)
      have h2 : e₂.eval I = true := hc (e₂, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_semi,
          choiceErgoContext_form, h1, h2, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          Sum.elim_inr]
        exact .ax φ _ _⟩
  | wL φ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .wL φ _ _⟩
  | wR φ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_semi, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .wR φ _ _⟩
  | cL φ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .cL φ _ _⟩
  | exch Γ Γ' Δ Δ' hΓ hΔ =>
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl]
        exact .exch _ _ _ _ (choiceErgoContext_equiv I hΓ) (choiceErgoContext_equiv I hΔ)⟩
  | negL φ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_semi,
          choiceErgoContext_form, h1, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          Sum.elim_inl, Sum.elim_inr]
        exact .negL φ _ _⟩
  | negR φ e y Γ Δ =>
      have hxy : (IPLBoolExpr.mul e y).eval I = true := hc (.mul e y, .one) (by simp)
      have he : e.eval I = true := (Bool.and_eq_true _ _).mp hxy |>.1
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_semi,
          choiceErgoContext_empty, choiceErgoContext_form, hxy, he, ↓reduceIte,
          List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .negR φ _ _⟩
  | andL φ ψ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .andL φ ψ _ _⟩
  | andR φ ψ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_semi, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .andR φ ψ _ _⟩
  | orL φ ψ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .orL φ ψ _ _⟩
  | orR φ ψ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_semi, choiceErgoContext_form, h1,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Sum.elim_inl, Sum.elim_inr]
        exact .orR φ ψ _ _⟩
  | impL φ ψ e Γ Δ =>
      have h1 : e.eval I = true := hc (e, .one) (by simp)
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_semi,
          choiceErgoContext_form, h1, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          Sum.elim_inl, Sum.elim_inr]
        exact .impL φ ψ _ _⟩
  | impR φ ψ e y Γ Δ =>
      have hxy : (IPLBoolExpr.mul e y).eval I = true := hc (.mul e y, .one) (by simp)
      have he : e.eval I = true := (Bool.and_eq_true _ _).mp hxy |>.1
      exact ⟨LJPlusRule A, hm, by
        simp only [choiceErgo_apply, choiceErgoContext_comma, choiceErgoContext_semi,
          choiceErgoContext_form, hxy, he, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          Sum.elim_inl, Sum.elim_inr]
        exact .impR φ ψ _ _⟩

/-- Local adequacy of `LK⁺ ⊕ B` with respect to `LJ⁺` under the choice ergo `σ`: every `LJ⁺`
proof tree arises as the choice-ergo erasure of a coherent `LK⁺ ⊕ B`-reduction. -/
theorem lkPlusBool_isAdequateFor_ljPlus (A : Type u) [Nonempty A] (X : Type v) :
    (lkPlusBoolCalculus A X).IsAdequateFor evalIPLBoolEq choiceErgo (ljPlusCalculus A) := by
  let I₀ : X → Bool := fun _ => true
  have hm : LKPlusBoolRule A X ∈ lkPlusBoolCalculus A X := Set.mem_singleton _
  intro d hd
  suffices h : ∃ t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X),
      IsConstraintReduction (lkPlusBoolCalculus A X) t ∧
      t.root.1.allTrue I₀ ∧ t.root.2.allTrue I₀ ∧
      (∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c) ∧
      t.eraseConstraints (choiceErgo I₀) = d by
    rcases h with ⟨t, ht, _, _, hsc, her⟩
    exact ⟨t, ht, I₀, hsc, her⟩
  have hlift : ∀ (d' : SeqTree (PropSequent (iplAlphabet A))), IsSeqProof (ljPlusCalculus A) d' →
      ∀ Γe Δe : EnrichedIPLDatum A X, Γe.allTrue I₀ → Δe.allTrue I₀ →
        choiceErgoContext I₀ Γe = d'.root.1 → choiceErgoContext I₀ Δe = d'.root.2 →
        ∃ t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X),
          IsConstraintReduction (lkPlusBoolCalculus A X) t ∧
          t.root = (Γe, Δe) ∧
          (∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c) ∧
          t.eraseConstraints (choiceErgo I₀) = d' := by
    intro d' hd'
    induction hd' with
    | @step s ds r₀ hr₀ happ _ ih =>
        rw [ljPlusCalculus_rules, Set.mem_singleton_iff] at hr₀; subst hr₀
        intro Γe Δe hgt hdt hge hde
        have h1 {p : PropSequent (iplAlphabet A)} (hmap : ds.map SeqTree.root = [p]) :
            ∃ d₁, ds = [d₁] ∧ d₁.root = p ∧
              ∀ Γ₁ Δ₁ : EnrichedIPLDatum A X, Γ₁.allTrue I₀ → Δ₁.allTrue I₀ →
                choiceErgoContext I₀ Γ₁ = p.1 → choiceErgoContext I₀ Δ₁ = p.2 →
                ∃ t₁, IsConstraintReduction (lkPlusBoolCalculus A X) t₁ ∧ t₁.root = (Γ₁, Δ₁) ∧
                  (∀ c ∈ t₁.sideConditions, evalIPLBoolEq I₀ c) ∧
                  t₁.eraseConstraints (choiceErgo I₀) = d₁ := by
          rcases ds with _ | ⟨d₁, _ | _⟩
          · cases hmap
          · injection hmap with h1eq
            refine ⟨d₁, rfl, h1eq, fun Γ₁ Δ₁ h1t h2t h1e h2e =>
              ih d₁ (List.mem_singleton.mpr rfl) Γ₁ Δ₁ h1t h2t (h1eq ▸ h1e) (h1eq ▸ h2e)⟩
          · injection hmap with _ h2; cases h2
        have h2 {p₁ p₂ : PropSequent (iplAlphabet A)} (hmap : ds.map SeqTree.root = [p₁, p₂]) :
            ∃ d₁ d₂, ds = [d₁, d₂] ∧ d₁.root = p₁ ∧ d₂.root = p₂ ∧
              (∀ Γ₁ Δ₁ : EnrichedIPLDatum A X, Γ₁.allTrue I₀ → Δ₁.allTrue I₀ →
                choiceErgoContext I₀ Γ₁ = p₁.1 → choiceErgoContext I₀ Δ₁ = p₁.2 →
                ∃ t₁, IsConstraintReduction (lkPlusBoolCalculus A X) t₁ ∧ t₁.root = (Γ₁, Δ₁) ∧
                  (∀ c ∈ t₁.sideConditions, evalIPLBoolEq I₀ c) ∧
                  t₁.eraseConstraints (choiceErgo I₀) = d₁) ∧
              (∀ Γ₂ Δ₂ : EnrichedIPLDatum A X, Γ₂.allTrue I₀ → Δ₂.allTrue I₀ →
                choiceErgoContext I₀ Γ₂ = p₂.1 → choiceErgoContext I₀ Δ₂ = p₂.2 →
                ∃ t₂, IsConstraintReduction (lkPlusBoolCalculus A X) t₂ ∧ t₂.root = (Γ₂, Δ₂) ∧
                  (∀ c ∈ t₂.sideConditions, evalIPLBoolEq I₀ c) ∧
                  t₂.eraseConstraints (choiceErgo I₀) = d₂) := by
          rcases ds with _ | ⟨d₁, _ | ⟨d₂, _ | _⟩⟩
          · cases hmap
          · injection hmap with _ h2; cases h2
          · injection hmap with h1eq h2eq; injection h2eq with h2eq'
            refine ⟨d₁, d₂, rfl, h1eq, h2eq',
              fun Γ₁ Δ₁ h1t h2t h1e h2e =>
                ih d₁ (List.mem_cons_self ..) Γ₁ Δ₁ h1t h2t (h1eq ▸ h1e) (h1eq ▸ h2e),
              fun Γ₂ Δ₂ h1t h2t h1e h2e =>
                ih d₂ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) Γ₂ Δ₂ h1t h2t
                  (h2eq' ▸ h1e) (h2eq' ▸ h2e)⟩
          · injection hmap with _ h2; injection h2 with _ h3; cases h3
        have mk1 {p : EnrichedIPLSequent A X} {e : IPLBoolExpr X} {d₁ : SeqTree _}
            (hds : ds = [d₁]) (he : e.eval I₀ = true)
            (hrule : LKPlusBoolRule A X (Γe, Δe) [.inl p, .inr (e, .one)])
            (ht₁ : ∃ t₁, IsConstraintReduction (lkPlusBoolCalculus A X) t₁ ∧ t₁.root = p ∧
              (∀ c ∈ t₁.sideConditions, evalIPLBoolEq I₀ c) ∧
              t₁.eraseConstraints (choiceErgo I₀) = d₁) :
            ∃ t, IsConstraintReduction (lkPlusBoolCalculus A X) t ∧ t.root = (Γe, Δe) ∧
              (∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c) ∧
              t.eraseConstraints (choiceErgo I₀) = .node s ds := by
          rcases ht₁ with ⟨t₁, ht₁r, ht₁root, ht₁c, ht₁er⟩
          refine ⟨.node (Γe, Δe) [.inl t₁, .inr (e, .one)], .node (LKPlusBoolRule A X) hm
            (by simpa only [List.map_cons, List.map_nil, Sum.map_inl, Sum.map_inr, id_eq,
              ht₁root] using hrule) ?_, rfl, ?_, ?_⟩
          · intro t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
              reduceCtorEq] at ht
            exact ht ▸ ht₁r
          · intro c hc
            simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
              Sum.elim_inl, Sum.elim_inr, List.append_nil, List.mem_append,
              List.mem_singleton] at hc
            exact hc.elim (ht₁c c) (· ▸ he)
          · subst hds
            simp only [ReductionTree.eraseConstraints_node, List.filterMap_cons,
              List.filterMap_nil, Sum.elim_inl, Sum.elim_inr, choiceErgo_apply, ht₁er,
              SeqTree.node.injEq, and_true]
            exact Prod.ext hge hde
        have mk2 {p₁ p₂ : EnrichedIPLSequent A X} {e : IPLBoolExpr X} {d₁ d₂ : SeqTree _}
            (hds : ds = [d₁, d₂]) (he : e.eval I₀ = true)
            (hrule : LKPlusBoolRule A X (Γe, Δe) [.inl p₁, .inl p₂, .inr (e, .one)])
            (ht₁ : ∃ t₁, IsConstraintReduction (lkPlusBoolCalculus A X) t₁ ∧ t₁.root = p₁ ∧
              (∀ c ∈ t₁.sideConditions, evalIPLBoolEq I₀ c) ∧
              t₁.eraseConstraints (choiceErgo I₀) = d₁)
            (ht₂ : ∃ t₂, IsConstraintReduction (lkPlusBoolCalculus A X) t₂ ∧ t₂.root = p₂ ∧
              (∀ c ∈ t₂.sideConditions, evalIPLBoolEq I₀ c) ∧
              t₂.eraseConstraints (choiceErgo I₀) = d₂) :
            ∃ t, IsConstraintReduction (lkPlusBoolCalculus A X) t ∧ t.root = (Γe, Δe) ∧
              (∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c) ∧
              t.eraseConstraints (choiceErgo I₀) = .node s ds := by
          rcases ht₁ with ⟨t₁, ht₁r, ht₁root, ht₁c, ht₁er⟩
          rcases ht₂ with ⟨t₂, ht₂r, ht₂root, ht₂c, ht₂er⟩
          refine ⟨.node (Γe, Δe) [.inl t₁, .inl t₂, .inr (e, .one)], .node (LKPlusBoolRule A X) hm
            (by simpa only [List.map_cons, List.map_nil, Sum.map_inl, Sum.map_inr, id_eq,
              ht₁root, ht₂root] using hrule) ?_, rfl, ?_, ?_⟩
          · intro t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
              reduceCtorEq] at ht
            rcases ht with rfl | rfl
            · exact ht₁r
            · exact ht₂r
          · intro c hc
            simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
              Sum.elim_inl, Sum.elim_inr, List.append_nil, List.mem_append,
              List.mem_singleton] at hc
            rcases hc with h | h | rfl
            · exact ht₁c c h
            · exact ht₂c c h
            · exact he
          · subst hds
            simp only [ReductionTree.eraseConstraints_node, List.filterMap_cons,
              List.filterMap_nil, Sum.elim_inl, Sum.elim_inr, choiceErgo_apply, ht₁er, ht₂er,
              SeqTree.node.injEq, and_true]
            exact Prod.ext hge hde
        generalize hmap : ds.map SeqTree.root = ps at happ
        cases happ with
        | ax φ Γ₀ Δ₀ =>
            have hds : ds = [] := List.map_eq_nil_iff.mp hmap
            subst hds
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e₁, he₁, rfl⟩
            rcases allTrue_semi_inv hdt hde with ⟨c, d₀, hct, hd₀t, hce, hd₀e, rfl⟩
            rcases allTrue_form_inv hd₀t hd₀e with ⟨e₂, he₂, rfl⟩
            refine ⟨.node (.comma (.form φ e₁) b, .semi c (.form φ e₂))
              [.inr (e₁, .one), .inr (e₂, .one)],
              .node (LKPlusBoolRule A X) hm (.ax φ e₁ e₂ b c) (fun _ h => by simp at h),
              rfl, ?_, ?_⟩
            · intro cc hcc
              simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
                Sum.elim_inr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcc
              rcases hcc with rfl | rfl
              · exact he₁
              · exact he₂
            · simp only [ReductionTree.eraseConstraints_node, List.filterMap_cons,
                List.filterMap_nil, Sum.elim_inr, choiceErgo_apply, choiceErgoContext_comma,
                choiceErgoContext_semi, choiceErgoContext_form, he₁, he₂, ↓reduceIte, hbe, hce]
        | wL φ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk1 hds he (.wL φ e b Δe) (hih₁ b Δe hbt hdt hbe hde)
        | wR φ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_semi_inv hdt hde with ⟨c, d₀, hct, hd₀t, hce, hd₀e, rfl⟩
            rcases allTrue_form_inv hd₀t hd₀e with ⟨e, he, rfl⟩
            exact mk1 hds he (.wR φ e Γe c) (hih₁ Γe c hgt hct hge hce)
        | cL φ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk1 hds he (.cL φ e b Δe)
              (hih₁ (.comma (.form φ e) (.comma (.form φ e) b)) Δe ⟨he, he, hbt⟩ hdt
                (by simp [he, hbe]) hde)
        | exch Γ₀ Γ' Δ₀ Δ' hΓe hΔe =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases (enrichedEquiv_lift_allTrue I₀ hΓe).1 Γe hgt hge with ⟨Γe', hgt', hge', heΓ⟩
            rcases (enrichedEquiv_lift_allTrue I₀ hΔe).1 Δe hdt hde with ⟨Δe', hdt', hde', heΔ⟩
            rcases hih₁ Γe' Δe' hgt' hdt' hge' hde' with ⟨t₁, ht₁r, ht₁root, ht₁c, ht₁er⟩
            refine ⟨.node (Γe, Δe) [.inl t₁], .node (LKPlusBoolRule A X) hm
              (by simpa only [List.map_cons, List.map_nil, Sum.map_inl, ht₁root] using
                LKPlusBoolRule.exch Γe Γe' Δe Δe' heΓ heΔ) ?_, rfl, ?_, ?_⟩
            · intro t ht; simp only [List.mem_singleton, Sum.inl.injEq] at ht; exact ht ▸ ht₁r
            · intro cc hcc
              simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
                Sum.elim_inl, List.append_nil] at hcc
              exact ht₁c cc hcc
            · subst hds
              simp only [ReductionTree.eraseConstraints_node, List.filterMap_cons,
                List.filterMap_nil, Sum.elim_inl, choiceErgo_apply, ht₁er,
                SeqTree.node.injEq, and_true]
              exact Prod.ext hge hde
        | negL φ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk1 hds he (.negL φ e b Δe)
              (hih₁ b (.semi Δe (.form φ e)) hbt ⟨hdt, he⟩ hbe (by simp [he, hde]))
        | negR φ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_semi_inv hdt hde with ⟨c, d₀, hct, hd₀t, hce, hd₀e, rfl⟩
            rcases allTrue_form_inv hd₀t hd₀e with ⟨e, he, rfl⟩
            have hmul : (IPLBoolExpr.mul e .one).eval I₀ = true := by simp [he]
            exact mk1 hds hmul (.negR φ e .one Γe c)
              (hih₁ (.comma (.form φ (.mul e .one)) Γe) .empty ⟨hmul, hgt⟩ trivial
                (by simp [hmul, hge]) rfl)
        | andL φ ψ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk1 hds he (.andL φ ψ e b Δe)
              (hih₁ (.comma (.form φ e) (.comma (.form ψ e) b)) Δe ⟨he, he, hbt⟩ hdt
                (by simp [he, hbe]) hde)
        | andR φ ψ Γ₀ Δ₀ =>
            rcases h2 hmap with ⟨d₁, d₂, hds, _, _, hih₁, hih₂⟩
            rcases allTrue_semi_inv hdt hde with ⟨c, d₀, hct, hd₀t, hce, hd₀e, rfl⟩
            rcases allTrue_form_inv hd₀t hd₀e with ⟨e, he, rfl⟩
            exact mk2 hds he (.andR φ ψ e Γe c)
              (hih₁ Γe (.semi c (.form φ e)) hgt ⟨hct, he⟩ hge (by simp [he, hce]))
              (hih₂ Γe (.semi c (.form ψ e)) hgt ⟨hct, he⟩ hge (by simp [he, hce]))
        | orL φ ψ Γ₀ Δ₀ =>
            rcases h2 hmap with ⟨d₁, d₂, hds, _, _, hih₁, hih₂⟩
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk2 hds he (.orL φ ψ e b Δe)
              (hih₁ (.comma (.form φ e) b) Δe ⟨he, hbt⟩ hdt (by simp [he, hbe]) hde)
              (hih₂ (.comma (.form ψ e) b) Δe ⟨he, hbt⟩ hdt (by simp [he, hbe]) hde)
        | orR φ ψ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_semi_inv hdt hde with ⟨a, c, hat, hct, hae, hce, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk1 hds he (.orR φ ψ e Γe c)
              (hih₁ Γe (.semi (.form φ e) (.semi (.form ψ e) c)) hgt ⟨he, he, hct⟩ hge
                (by simp [he, hce]))
        | impL φ ψ Γ₀ Δ₀ =>
            rcases h2 hmap with ⟨d₁, d₂, hds, _, _, hih₁, hih₂⟩
            rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            exact mk2 hds he (.impL φ ψ e b Δe)
              (hih₁ b (.semi Δe (.form φ e)) hbt ⟨hdt, he⟩ hbe (by simp [he, hde]))
              (hih₂ (.comma (.form ψ e) b) Δe ⟨he, hbt⟩ hdt (by simp [he, hbe]) hde)
        | impR φ ψ Γ₀ Δ₀ =>
            rcases h1 hmap with ⟨d₁, hds, _, hih₁⟩
            rcases allTrue_semi_inv hdt hde with ⟨a, c, hat, hct, hae, hce, rfl⟩
            rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
            have hmul : (IPLBoolExpr.mul e .one).eval I₀ = true := by simp [he]
            exact mk1 hds hmul (.impR φ ψ e .one Γe c)
              (hih₁ (.comma Γe (.form φ (.mul e .one))) (.form ψ (.mul e .one)) ⟨hgt, hmul⟩ hmul
                (by simp [hmul, hge]) (by simp [hmul]))
  rcases hlift d hd (enrichContextWith .one d.root.1) (enrichContextWith .one d.root.2)
      (enrichContextWith_allTrue I₀ rfl _) (enrichContextWith_allTrue I₀ rfl _)
      (choiceErgoContext_enrichContextWith_one I₀ _)
      (choiceErgoContext_enrichContextWith_one I₀ _) with ⟨t, ht, hroot, hsc, her⟩
  exact ⟨t, ht, by rw [hroot]; exact enrichContextWith_allTrue I₀ rfl _,
    by rw [hroot]; exact enrichContextWith_allTrue I₀ rfl _, hsc, her⟩

/-- Global soundness and completeness of `LK⁺ ⊕ B` for `LJ⁺` as a direct corollary of local
faithfulness and adequacy. -/
theorem lkPlusBool_proves_iff_ljPlusProves (A : Type u) [Nonempty A] (X : Type v)
    (Γ Δ : PropContext (iplAlphabet A)) :
    ConstraintProves (lkPlusBoolCalculus A X) evalIPLBoolEq choiceErgo (Γ, Δ) ↔
      LJPlusProves Γ Δ := by
  rw [← seqProves_ljPlusCalculus_iff]
  exact ⟨(lkPlusBool_isFaithfulTo_ljPlus A X).isSoundFor (fun _ => id) (Γ, Δ),
    (lkPlusBool_isAdequateFor_ljPlus A X).isCompleteFor (fun _ => id) (Γ, Δ)⟩

/-- Soundness and completeness of `LK⁺ ⊕ B` for `LJ` on comma-built antecedents and `LJ`
succedents (`φ` or `∅`). -/
theorem lkPlusBool_proves_iff_ljProves (A : Type u) [Nonempty A] (X : Type v)
    {Γ Δ : PropContext (iplAlphabet A)} (hΓ : IsCommaContext Γ) (hΔ : IsLJSuccedent Δ) :
    ConstraintProves (lkPlusBoolCalculus A X) evalIPLBoolEq choiceErgo (Γ, Δ) ↔ LJProves Γ Δ :=
  (lkPlusBool_proves_iff_ljPlusProves A X Γ Δ).trans
    (ljProves_iff_ljPlusProves_succedent hΓ hΔ).symm

/-! ### Source-Discrepancy Counterexample Witnesses (Section 6.2) -/

/-- Literal rule relation of `LK⁺ ⊕ B` omitting `e₁ = 1 ∧ e₂ = 1` on `ax`, leaving `Δ` unscaled in
`→_R^B`, and splitting `∨_R^B` into `φ · (xy) ; ψ · (xȳ)`. -/
inductive LKPlusBoolLitRule (A : Type u) (X : Type v) :
    ConstraintRule (EnrichedIPLSequent A X) (IPLBoolEq X) where
  | ax (φ : PropExpr (iplAlphabet A)) (e₁ e₂ : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolLitRule A X (.comma (.form φ e₁) Γ, .semi Δ (.form φ e₂)) []
  | exch (Γ Γ' Δ Δ' : EnrichedIPLDatum A X)
      (hΓ : EnrichedIPLContextEquiv Γ Γ') (hΔ : EnrichedIPLContextEquiv Δ Δ') :
      LKPlusBoolLitRule A X (Γ, Δ) [.inl (Γ', Δ')]
  | orR (φ ψ : PropExpr (iplAlphabet A)) (x y : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolLitRule A X (Γ, .semi (.form (iplOr φ ψ) x) Δ)
        [.inl (Γ, .semi (.form φ (.mul x y)) (.semi (.form ψ (.mul x (.compl y))) Δ))]
  | impR (φ ψ : PropExpr (iplAlphabet A)) (x y : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolLitRule A X (Γ, .semi (.form (iplImp φ ψ) x) Δ)
        [.inl (.comma Γ (.form φ (.mul x y)), .semi (.form ψ (.mul x y)) Δ),
         .inr (.mul x y, .one)]
  | impL (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKPlusBoolLitRule A X (.comma (.form (iplImp φ ψ) e) Γ, Δ)
        [.inl (Γ, .semi Δ (.form φ e)), .inl (.comma (.form ψ e) Γ, Δ)]

/-- Without `e₁ = 1 ∧ e₂ = 1` on `ax`, the zero-labelled leaf `p · 0 , ∅ ▷ ∅ ; p · 0` is a
coherent `LKPlusBoolLitRule`-reduction whose choice-ergo erasure `∅ , ∅ ▷ ∅ ; ∅` is not an `LJ⁺`
proof tree. -/
theorem lkPlusBoolLit_ax_not_faithful (A : Type u) [Nonempty A] (X : Type v) :
    ¬ ({LKPlusBoolLitRule A X} :
        ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X)).IsFaithfulTo
      evalIPLBoolEq choiceErgo (ljPlusCalculus A) := by
  intro hfaith
  let p : A := Classical.arbitrary A
  let s : EnrichedIPLSequent A X :=
    (.comma (.form (.atom p) .zero) .empty, .semi .empty (.form (.atom p) .zero))
  let t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) := .node s []
  have ht : IsConstraintReduction ({LKPlusBoolLitRule A X} :
      ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X)) t :=
    .node (LKPlusBoolLitRule A X) (Set.mem_singleton _) (.ax (.atom p) .zero .zero .empty .empty)
      (fun _ h => by simp at h)
  have hproof := hfaith t ht (fun _ => true) (fun _ h => by simp [t] at h)
  have hroot : t.eraseConstraints (choiceErgo (fun _ : X => true)) =
      SeqTree.node (iplComma iplEmpty iplEmpty, iplSemi iplEmpty iplEmpty) [] := rfl
  rw [hroot] at hproof
  cases hproof with
  | @step _ _ r hr happ _ =>
      rw [ljPlusCalculus_rules, Set.mem_singleton_iff] at hr; subst hr
      generalize hseq :
        ((iplComma iplEmpty iplEmpty, iplSemi iplEmpty iplEmpty) :
          PropSequent (iplAlphabet A)) = q at happ
      cases happ with
      | ax φ Γ₀ Δ₀ =>
          have h1 := congrArg Prod.fst hseq
          have h2 := (iplComma_inj.mp h1).1
          cases h2

/-- Leaving `Δ` unscaled in the premise of `→_R^B` makes classical Peirce's law
`∅ ▷ ((p → q) → p) → p` provable in `LKPlusBoolLitRule` under the choice ergo. -/
theorem lkPlusBoolLit_impR_peirce (A : Type u) (X : Type v) (p q : A) :
    let peirce : PropExpr (iplAlphabet A) :=
      iplImp (iplImp (iplImp (.atom p) (.atom q)) (.atom p)) (.atom p)
    ConstraintProves ({LKPlusBoolLitRule A X} :
      ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X)) evalIPLBoolEq choiceErgo
      (iplEmpty, iplSemi (.form peirce) iplEmpty) := by
  intro peirce
  let R : ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X) := {LKPlusBoolLitRule A X}
  have hm : LKPlusBoolLitRule A X ∈ R := Set.mem_singleton _
  let I₀ : X → Bool := fun _ => true
  let e11 : IPLBoolExpr X := .mul .one .one
  let e111 : IPLBoolExpr X := .mul e11 .one
  let hyp : PropExpr (iplAlphabet A) := iplImp (iplImp (.atom p) (.atom q)) (.atom p)
  let s_ax1 : EnrichedIPLSequent A X :=
    (.comma (.form (.atom p) e111) .empty,
     .semi (.semi (.form (.atom q) e111) .empty) (.form (.atom p) e11))
  let s_l3 : EnrichedIPLSequent A X :=
    (.comma .empty (.form (.atom p) e111),
     .semi (.form (.atom q) e111) (.semi .empty (.form (.atom p) e11)))
  let s_l2 : EnrichedIPLSequent A X :=
    (.empty, .semi (.form (iplImp (.atom p) (.atom q)) e11) (.semi .empty (.form (.atom p) e11)))
  let s_l1 : EnrichedIPLSequent A X :=
    (.empty, .semi (.semi .empty (.form (.atom p) e11)) (.form (iplImp (.atom p) (.atom q)) e11))
  let s_r1 : EnrichedIPLSequent A X :=
    (.comma (.form (.atom p) e11) .empty, .semi .empty (.form (.atom p) e11))
  let s_mid : EnrichedIPLSequent A X :=
    (.comma (.form hyp e11) .empty, .semi .empty (.form (.atom p) e11))
  let s_mid0 : EnrichedIPLSequent A X :=
    (.comma .empty (.form hyp e11), .semi (.form (.atom p) e11) .empty)
  let s_root : EnrichedIPLSequent A X := (.empty, .semi (.form peirce .one) .empty)
  let t_ax1 : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) := .node s_ax1 []
  have h_ax1 : IsConstraintReduction R t_ax1 ∧ ∀ c ∈ t_ax1.sideConditions, evalIPLBoolEq I₀ c :=
    ⟨.node (LKPlusBoolLitRule A X) hm
      (.ax (.atom p) e111 e11 .empty (.semi (.form (.atom q) e111) .empty))
      (fun _ h => by simp at h), fun _ h => by simp [t_ax1] at h⟩
  let t_l3 : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) := .node s_l3 [.inl t_ax1]
  have h_l3 : IsConstraintReduction R t_l3 ∧ ∀ c ∈ t_l3.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node (LKPlusBoolLitRule A X) hm
      (.exch _ _ _ _ (.comma_comm _ _) (.symm (.semi_assoc _ _ _))) ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton, Sum.inl.injEq] at ht; exact ht ▸ h_ax1.1
    · intro c hc; simp [t_l3, t_ax1] at hc
  let t_l2 : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) :=
    .node s_l2 [.inl t_l3, .inr (e111, .one)]
  have h_l2 : IsConstraintReduction R t_l2 ∧ ∀ c ∈ t_l2.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node (LKPlusBoolLitRule A X) hm
      (.impR (.atom p) (.atom q) e11 .one .empty (.semi .empty (.form (.atom p) e11))) ?_, ?_⟩
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
        reduceCtorEq] at ht; exact ht ▸ h_l3.1
    · intro c hc
      simp only [t_l2, t_l3, t_ax1, ReductionTree.sideConditions_node, List.flatMap_cons,
        List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, List.nil_append,
        List.mem_singleton] at hc
      subst hc; rfl
  let t_l1 : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) := .node s_l1 [.inl t_l2]
  have h_l1 : IsConstraintReduction R t_l1 ∧ ∀ c ∈ t_l1.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node (LKPlusBoolLitRule A X) hm (.exch _ _ _ _ (.refl _) (.semi_comm _ _)) ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton, Sum.inl.injEq] at ht; exact ht ▸ h_l2.1
    · intro c hc; simp only [t_l1, ReductionTree.sideConditions_node, List.flatMap_cons,
        List.flatMap_nil, Sum.elim_inl, List.append_nil] at hc; exact h_l2.2 c hc
  let t_r1 : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) := .node s_r1 []
  have h_r1 : IsConstraintReduction R t_r1 ∧ ∀ c ∈ t_r1.sideConditions, evalIPLBoolEq I₀ c :=
    ⟨.node (LKPlusBoolLitRule A X) hm (.ax (.atom p) e11 e11 .empty .empty)
      (fun _ h => by simp at h), fun _ h => by simp [t_r1] at h⟩
  let t_mid : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) :=
    .node s_mid [.inl t_l1, .inl t_r1]
  have h_mid : IsConstraintReduction R t_mid ∧ ∀ c ∈ t_mid.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node (LKPlusBoolLitRule A X) hm
      (.impL (iplImp (.atom p) (.atom q)) (.atom p) e11 .empty
        (.semi .empty (.form (.atom p) e11))) ?_, ?_⟩
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at ht
      exact ht.elim (· ▸ h_l1.1) (· ▸ h_r1.1)
    · intro c hc
      simp only [t_mid, ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
        Sum.elim_inl, List.append_nil, List.mem_append] at hc
      exact hc.elim (h_l1.2 c) (h_r1.2 c)
  let t_mid0 : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) := .node s_mid0 [.inl t_mid]
  have h_mid0 : IsConstraintReduction R t_mid0 ∧
      ∀ c ∈ t_mid0.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node (LKPlusBoolLitRule A X) hm
      (.exch _ _ _ _ (.comma_comm _ _) (.semi_comm _ _)) ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton, Sum.inl.injEq] at ht; exact ht ▸ h_mid.1
    · intro c hc; simp only [t_mid0, ReductionTree.sideConditions_node, List.flatMap_cons,
        List.flatMap_nil, Sum.elim_inl, List.append_nil] at hc; exact h_mid.2 c hc
  let t_root : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X) :=
    .node s_root [.inl t_mid0, .inr (e11, .one)]
  refine ⟨t_root, .node (LKPlusBoolLitRule A X) hm
    (.impR hyp (.atom p) .one .one .empty .empty) ?_, I₀, ?_, ?_⟩
  · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
      reduceCtorEq] at ht; exact ht ▸ h_mid0.1
  · intro c hc
    simp only [t_root, ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
      Sum.elim_inl, Sum.elim_inr, List.append_nil, List.mem_append, List.mem_singleton] at hc
    exact hc.elim (h_mid0.2 c) (· ▸ rfl)
  · rfl

private def heyting3Eval {A : Type u} (v : A → ℕ) : PropExpr (iplAlphabet A) → ℕ
  | .atom a => v a
  | .op .and args =>
      min (heyting3Eval v (args ⟨0, Nat.zero_lt_two⟩)) (heyting3Eval v (args ⟨1, Nat.one_lt_two⟩))
  | .op .or args =>
      max (heyting3Eval v (args ⟨0, Nat.zero_lt_two⟩)) (heyting3Eval v (args ⟨1, Nat.one_lt_two⟩))
  | .op .imp args =>
      let x := heyting3Eval v (args ⟨0, Nat.zero_lt_two⟩)
      let y := heyting3Eval v (args ⟨1, Nat.one_lt_two⟩)
      if x ≤ y then 2 else y
  | .op .neg args => if heyting3Eval v (args ⟨0, Nat.zero_lt_one⟩) = 0 then 2 else 0

private theorem heyting3Eval_atom {A : Type u} (v : A → ℕ) (a : A) :
    heyting3Eval v (.atom a) = v a := rfl
private theorem heyting3Eval_and {A : Type u} (v : A → ℕ) (φ ψ : PropExpr (iplAlphabet A)) :
    heyting3Eval v (iplAnd φ ψ) = min (heyting3Eval v φ) (heyting3Eval v ψ) := rfl
private theorem heyting3Eval_or {A : Type u} (v : A → ℕ) (φ ψ : PropExpr (iplAlphabet A)) :
    heyting3Eval v (iplOr φ ψ) = max (heyting3Eval v φ) (heyting3Eval v ψ) := rfl
private theorem heyting3Eval_imp {A : Type u} (v : A → ℕ) (φ ψ : PropExpr (iplAlphabet A)) :
    heyting3Eval v (iplImp φ ψ) =
      if heyting3Eval v φ ≤ heyting3Eval v ψ then 2 else heyting3Eval v ψ := rfl
private theorem heyting3Eval_neg {A : Type u} (v : A → ℕ) (φ : PropExpr (iplAlphabet A)) :
    heyting3Eval v (iplNeg φ) = if heyting3Eval v φ = 0 then 2 else 0 := rfl

private theorem heyting3Eval_le_two {A : Type u} {v : A → ℕ} (hv : ∀ a, v a ≤ 2)
    (φ : PropExpr (iplAlphabet A)) : heyting3Eval v φ ≤ 2 := by
  induction φ with
  | atom a => exact hv a
  | op o args ih =>
      cases o with
      | and => exact le_trans (min_le_left _ _) (ih ⟨0, Nat.zero_lt_two⟩)
      | or => exact max_le (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)
      | imp =>
          have h1 := ih ⟨1, Nat.one_lt_two⟩
          change (if heyting3Eval v _ ≤ heyting3Eval v _ then 2 else _) ≤ 2
          split_ifs <;> omega
      | neg =>
          change (if heyting3Eval v _ = 0 then 2 else 0) ≤ 2
          split_ifs <;> omega

private def heytingOptMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

private def heytingOptMax : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

private def heyting3Ctx {A : Type u} (v : A → ℕ) : PropContext (iplAlphabet A) → Option ℕ
  | .form φ => some (heyting3Eval v φ)
  | .ctor .empty _ => none
  | .ctor .comma f =>
      heytingOptMin (heyting3Ctx v (f ⟨0, Nat.zero_lt_two⟩))
        (heyting3Ctx v (f ⟨1, Nat.one_lt_two⟩))
  | .ctor .semi f =>
      heytingOptMax (heyting3Ctx v (f ⟨0, Nat.zero_lt_two⟩))
        (heyting3Ctx v (f ⟨1, Nat.one_lt_two⟩))

private theorem heyting3Ctx_form {A : Type u} (v : A → ℕ) (φ : PropExpr (iplAlphabet A)) :
    heyting3Ctx v (.form φ) = some (heyting3Eval v φ) := rfl
private theorem heyting3Ctx_empty {A : Type u} (v : A → ℕ) :
    heyting3Ctx v (iplEmpty (A := A)) = none := rfl
private theorem heyting3Ctx_comma {A : Type u} (v : A → ℕ)
    (Γ Δ : PropContext (iplAlphabet A)) :
    heyting3Ctx v (iplComma Γ Δ) = heytingOptMin (heyting3Ctx v Γ) (heyting3Ctx v Δ) := rfl
private theorem heyting3Ctx_semi {A : Type u} (v : A → ℕ)
    (Γ Δ : PropContext (iplAlphabet A)) :
    heyting3Ctx v (iplSemi Γ Δ) = heytingOptMax (heyting3Ctx v Γ) (heyting3Ctx v Δ) := rfl

private theorem heyting3Ctx_getD_two_le {A : Type u} {v : A → ℕ} (hv : ∀ a, v a ≤ 2)
    (Γ : PropContext (iplAlphabet A)) : (heyting3Ctx v Γ).getD 2 ≤ 2 := by
  induction Γ with
  | form φ => exact heyting3Eval_le_two hv φ
  | ctor c f ih =>
      cases c with
      | empty => exact le_rfl
      | comma =>
          have h0 := ih ⟨0, Nat.zero_lt_two⟩; have h1 := ih ⟨1, Nat.one_lt_two⟩
          change (heytingOptMin _ _).getD 2 ≤ 2
          rcases e0 : heyting3Ctx v (f ⟨0, Nat.zero_lt_two⟩) with _ | a <;>
            rcases e1 : heyting3Ctx v (f ⟨1, Nat.one_lt_two⟩) with _ | b <;>
            simp [e0, e1, heytingOptMin] at h0 h1 ⊢ <;> omega
      | semi =>
          have h0 := ih ⟨0, Nat.zero_lt_two⟩; have h1 := ih ⟨1, Nat.one_lt_two⟩
          change (heytingOptMax _ _).getD 2 ≤ 2
          rcases e0 : heyting3Ctx v (f ⟨0, Nat.zero_lt_two⟩) with _ | a <;>
            rcases e1 : heyting3Ctx v (f ⟨1, Nat.one_lt_two⟩) with _ | b <;>
            simp [e0, e1, heytingOptMax] at h0 h1 ⊢ <;> omega

private theorem heyting3Ctx_equiv {A : Type u} (v : A → ℕ)
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    heyting3Ctx v Γ = heyting3Ctx v Δ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comma_congr _ _ ih₁ ih₂ => rw [heyting3Ctx_comma, heyting3Ctx_comma, ih₁, ih₂]
  | semi_congr _ _ ih₁ ih₂ => rw [heyting3Ctx_semi, heyting3Ctx_semi, ih₁, ih₂]
  | comma_assoc a b c =>
      simp only [heyting3Ctx_comma]
      cases heyting3Ctx v a <;> cases heyting3Ctx v b <;> cases heyting3Ctx v c <;>
        simp [heytingOptMin, min_assoc]
  | comma_comm a b =>
      simp only [heyting3Ctx_comma]
      cases heyting3Ctx v a <;> cases heyting3Ctx v b <;> simp [heytingOptMin, min_comm]
  | comma_empty_left a => rw [heyting3Ctx_comma, heyting3Ctx_empty]; rfl
  | comma_empty_right a =>
      rw [heyting3Ctx_comma, heyting3Ctx_empty]; cases heyting3Ctx v a <;> rfl
  | semi_assoc a b c =>
      simp only [heyting3Ctx_semi]
      cases heyting3Ctx v a <;> cases heyting3Ctx v b <;> cases heyting3Ctx v c <;>
        simp [heytingOptMax, max_assoc]
  | semi_comm a b =>
      simp only [heyting3Ctx_semi]
      cases heyting3Ctx v a <;> cases heyting3Ctx v b <;> simp [heytingOptMax, max_comm]
  | semi_empty_left a => rw [heyting3Ctx_semi, heyting3Ctx_empty]; rfl
  | semi_empty_right a =>
      rw [heyting3Ctx_semi, heyting3Ctx_empty]; cases heyting3Ctx v a <;> rfl

private theorem ljPlusProves_heyting3_sound {A : Type u} {v : A → ℕ} (hv : ∀ a, v a ≤ 2)
    {Γ Δ : PropContext (iplAlphabet A)} (h : LJPlusProves Γ Δ) :
    (heyting3Ctx v Γ).getD 2 ≤ (heyting3Ctx v Δ).getD 0 := by
  have hc (x y : PropContext (iplAlphabet A)) :
      (heyting3Ctx v (iplComma x y)).getD 2 =
        min ((heyting3Ctx v x).getD 2) ((heyting3Ctx v y).getD 2) := by
    have hx := heyting3Ctx_getD_two_le hv x; have hy := heyting3Ctx_getD_two_le hv y
    rw [heyting3Ctx_comma]
    rcases ex : heyting3Ctx v x with _ | a <;> rcases ey : heyting3Ctx v y with _ | b <;>
      simp [ex, ey, heytingOptMin] at hx hy ⊢ <;> omega
  have hs (x y : PropContext (iplAlphabet A)) :
      (heyting3Ctx v (iplSemi x y)).getD 0 =
        max ((heyting3Ctx v x).getD 0) ((heyting3Ctx v y).getD 0) := by
    rw [heyting3Ctx_semi]
    rcases heyting3Ctx v x with _ | a <;> rcases heyting3Ctx v y with _ | b <;>
      dsimp [heytingOptMax] at * <;> omega
  have hf2 (φ : PropExpr (iplAlphabet A)) :
      (heyting3Ctx v (.form φ)).getD 2 = heyting3Eval v φ := rfl
  have hf0 (φ : PropExpr (iplAlphabet A)) :
      (heyting3Ctx v (.form φ)).getD 0 = heyting3Eval v φ := rfl
  induction h with
  | ax φ Γ₀ Δ₀ => rw [hc, hs, hf2, hf0]; omega
  | wL φ _ ih => rw [hc]; omega
  | wR φ _ ih => rw [hs]; omega
  | cL φ _ ih => rw [hc, hc] at ih; rw [hc]; omega
  | exch hΓ hΔ _ ih => rwa [heyting3Ctx_equiv v hΓ, heyting3Ctx_equiv v hΔ]
  | @negL φ Γ₀ _ _ ih =>
      have hg := heyting3Ctx_getD_two_le hv Γ₀
      rw [hc, hf2, heyting3Eval_neg]; rw [hs, hf0] at ih
      split_ifs <;> omega
  | @negR φ Γ₀ _ _ ih =>
      have hg := heyting3Ctx_getD_two_le hv Γ₀
      rw [hs, hf0, heyting3Eval_neg]; rw [hc, hf2, heyting3Ctx_empty] at ih
      dsimp at ih; split_ifs <;> omega
  | andL φ ψ _ ih => rw [hc, hf2, heyting3Eval_and]; rw [hc, hc, hf2, hf2] at ih; omega
  | andR φ ψ _ _ ih₁ ih₂ => rw [hs, hf0, heyting3Eval_and]; rw [hs, hf0] at ih₁ ih₂; omega
  | orL φ ψ _ _ ih₁ ih₂ => rw [hc, hf2, heyting3Eval_or]; rw [hc, hf2] at ih₁ ih₂; omega
  | orR φ ψ _ ih => rw [hs, hf0, heyting3Eval_or]; rw [hs, hs, hf0, hf0] at ih; omega
  | @impL φ ψ Γ₀ _ _ _ ih₁ ih₂ =>
      have hg := heyting3Ctx_getD_two_le hv Γ₀
      rw [hc, hf2, heyting3Eval_imp]; rw [hs, hf0] at ih₁; rw [hc, hf2] at ih₂
      split_ifs <;> omega
  | @impR φ ψ Γ₀ _ _ ih =>
      have hg := heyting3Ctx_getD_two_le hv Γ₀
      rw [hs, hf0, heyting3Eval_imp]; rw [hc, hf2, hf0] at ih
      split_ifs <;> omega

/-- Classical Peirce's law `∅ ▷ ((p → q) → p) → p ; ∅` is unprovable in `LJ⁺` for distinct
atoms `p ≠ q`, separating `LKPlusBoolLitRule` from `LJ⁺` and `LJ`. -/
theorem peirce_not_ljPlusProves {A : Type u} {p q : A} (hpq : p ≠ q) :
    ¬ LJPlusProves iplEmpty
      (iplSemi (.form (iplImp (iplImp (iplImp (.atom p) (.atom q)) (.atom p)) (.atom p)))
        iplEmpty) := by
  classical
  intro hp
  let v : A → ℕ := fun a => if a = p then 1 else 0
  have hv_le : ∀ a, v a ≤ 2 := fun a => by dsimp [v]; split_ifs <;> omega
  have hs := ljPlusProves_heyting3_sound hv_le hp
  have hv : (heyting3Ctx v (iplSemi
      (.form (iplImp (iplImp (iplImp (.atom p) (.atom q)) (.atom p)) (.atom p)))
      iplEmpty)).getD 0 = 1 := by
    rw [heyting3Ctx_semi, heyting3Ctx_form, heyting3Ctx_empty]
    simp only [heytingOptMax, Option.getD_some, heyting3Eval_imp, heyting3Eval_atom, v,
      ↓reduceIte, hpq.symm]
    decide
  have he : (heyting3Ctx v iplEmpty).getD 2 = 2 := rfl
  rw [he, hv] at hs
  omega

/-- Splitting `φ ∨ ψ · x` into `φ · (xy) ; ψ · (xȳ)` forces at least one of `φ`, `ψ` to evaluate
to `∅` under every Boolean assignment `I`, so no `LKPlusBoolLitRule` instance erases to the `LJ⁺`
`∨_R` premise `p ∨ q ▷ p ; q ; ∅`. -/
theorem lkPlusBoolLit_orR_not_adequate (A : Type u) (X : Type v) (p q : A) :
    ∀ (I : X → Bool) (Γ Δ : EnrichedIPLDatum A X) (x y : IPLBoolExpr X),
      choiceErgo I (Γ, .semi (.form (.atom p) (.mul x y))
        (.semi (.form (.atom q) (.mul x (.compl y))) Δ)) ≠
      (iplComma (.form (iplOr (.atom p) (.atom q))) iplEmpty,
       iplSemi (.form (.atom p)) (iplSemi (.form (.atom q)) iplEmpty)) := by
  intro I Γ Δ x y heq
  have h2 := congrArg Prod.snd heq
  simp only [choiceErgo_apply, choiceErgoContext_semi, choiceErgoContext_form,
    IPLBoolExpr.eval_mul, IPLBoolExpr.eval_compl] at h2
  rcases iplSemi_inj.mp h2 with ⟨hp, hqΔ⟩
  rcases iplSemi_inj.mp hqΔ with ⟨hq, _⟩
  cases hx : x.eval I <;> cases hy : y.eval I
  · simp only [hx, hy] at hp; cases hp
  · simp only [hx, hy] at hp; cases hp
  · simp only [hx, hy] at hp; cases hp
  · simp only [hx, hy] at hq; cases hq

end Papers.arxiv_2301_02125
