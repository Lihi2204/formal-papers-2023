module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ian Shillito, Iris van der Giessen,
Rajeev Goré, Rosalie Iemhoff, "A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised", arXiv:2309.00486 (v1),
https://arxiv.org/abs/2309.00486v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_00486.AdmissibleRules
public import Papers.arxiv_2309_00486.Termination

/-!
# Admissibility of Additive Cut and Syntactic Cut-Elimination for $\mathsf{G4iSLt}$

This module formalizes Section 5 and the Appendix cut-admissibility proof of Shillito,
van der Giessen, Goré, and Iemhoff, *A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised* (`arXiv:2309.00486v1`), proved under
standard Lean axioms:

1. **Failure of upward $\Theta$-decrease across contraction**:
   Contraction increases (rather than decreases) the termination measure $\Theta$ upwards in the
   shortlex order $<_{\mathrm{slex}}$, so $\Theta(\varphi, \varphi, \Gamma \Rightarrow \chi)
   \not<_{\mathrm{slex}} \Theta(\varphi, \Gamma \Rightarrow \chi)$
   (`ISLFormula.shortlex_thetaMeasure_ctr`, `ISLFormula.not_shortlex_thetaMeasure_ctr`,
   `ISLFormula.not_shortlex_thetaMeasure_ctr_append`), explaining why the secondary induction
   requires additive rather than multiplicative cuts.
2. **Syntactic admissibility of additive cut in $\mathsf{G4iSLt}$**:
   Constructive transformation of $\mathsf{G4iSLt}$ proof trees eliminating a single additive cut
   (`ISLFormula.G4iSLtProof.cutCons`, `ISLFormula.G4iSLtProof.cut`), proved by primary strong
   induction on the Dyckhoff weight $w(\varphi)$ of the cut formula and secondary well-founded
   induction on the conclusion measure $\Theta(\Gamma \Rightarrow \chi)$ under
   $<_{\mathrm{slex}}$, together with provability-level admissibility
   (`ISLFormula.g4iSLt_cut_adm`, `ISLFormula.G4iSLtPrv.cutCons`, `ISLFormula.G4iSLtPrv.cut`) and
   the rule-schema admissibility instance (`ISLFormula.cutRuleSchema`,
   `ISLFormula.isAdmissibleRule_cutRuleSchema`).
3. **Calculus $\mathsf{G4iSLt} + (\mathrm{cut})$ and syntactic cut-elimination**:
   Deep embedding `ISLFormula.G4iSLtCutProof` of proof trees in $\mathsf{G4iSLt}$ extended with
   the explicit additive cut rule, provability predicate `ISLFormula.G4iSLtCutPrv`, topmost-cut
   elimination `ISLFormula.G4iSLtCutProof.eliminateCuts`, and the syntactic cut-elimination
   theorems `ISLFormula.g4iSLt_cut_elimination` and `ISLFormula.g4iSLtCutPrv_iff_g4iSLtPrv`.

## Main declarations

* `ISLFormula.shortlex_thetaMeasure_ctr`, `ISLFormula.not_shortlex_thetaMeasure_ctr`,
  `ISLFormula.not_shortlex_thetaMeasure_ctr_append`: contraction increases $\Theta$ upwards and
  therefore fails upward $<_{\mathrm{slex}}$-decrease.
* `ISLFormula.G4iSLtProof.cutCons`, `ISLFormula.G4iSLtProof.cut`: constructive additive cut on
  $\mathsf{G4iSLt}$ proof trees.
* `ISLFormula.g4iSLt_cut_adm`, `ISLFormula.G4iSLtPrv.cutCons`, `ISLFormula.G4iSLtPrv.cut`:
  admissibility of additive cut for $\mathsf{G4iSLt}$ provability.
* `ISLFormula.cutRuleSchema`, `ISLFormula.isAdmissibleRule_cutRuleSchema`: additive cut rule
  schema and its `IsAdmissibleRule` proof.
* `ISLFormula.G4iSLtCutProof`, `ISLFormula.G4iSLtCutPrv`,
  `ISLFormula.G4iSLtProof.toCutProof`, `ISLFormula.G4iSLtPrv.toCutPrv`: proof trees and
  provability in $\mathsf{G4iSLt} + (\mathrm{cut})$.
* `ISLFormula.G4iSLtCutProof.eliminateCuts`, `ISLFormula.g4iSLt_cut_elimination`,
  `ISLFormula.g4iSLtCutPrv_iff_g4iSLtPrv`: constructive cut-elimination from
  $\mathsf{G4iSLt} + (\mathrm{cut})$ to $\mathsf{G4iSLt}$.

## Source correspondence

* Section 5, Theorem 2 `\label{thm-CE-G4iSLt}` and Appendix proof of Theorem 2
  (lines 813–1089, 1385–1590) $\leftrightarrow$ `ISLFormula.G4iSLtProof.cutCons`,
  `ISLFormula.G4iSLtProof.cut`, `ISLFormula.g4iSLt_cut_adm`, `ISLFormula.cutRuleSchema`,
  `ISLFormula.isAdmissibleRule_cutRuleSchema`.
* Section 5, contraction non-decrease remark for $\Theta$ (line 1108) $\leftrightarrow$
  `ISLFormula.shortlex_thetaMeasure_ctr`, `ISLFormula.not_shortlex_thetaMeasure_ctr`,
  `ISLFormula.not_shortlex_thetaMeasure_ctr_append`.
* Section 5, calculus $\mathsf{G4iSLt} + (\mathrm{cut})$ and Theorem 3 (lines 1124–1145)
  $\leftrightarrow$ `ISLFormula.G4iSLtCutProof`, `ISLFormula.G4iSLtCutPrv`,
  `ISLFormula.G4iSLtCutProof.eliminateCuts`, `ISLFormula.g4iSLt_cut_elimination`,
  `ISLFormula.g4iSLtCutPrv_iff_g4iSLtPrv`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Contraction Non-Decrease of $\Theta$ -/

/-- Duplicating a formula at the head of the antecedent strictly increases the sequent measure
$\Theta$ in the shortlex order:
$\Theta(\varphi, \Gamma \Rightarrow \chi) <_{\mathrm{slex}}
\Theta(\varphi, \varphi, \Gamma \Rightarrow \chi)$. -/
theorem shortlex_thetaMeasure_ctr (Γ : List (ISLFormula α)) (φ χ : ISLFormula α) :
    Shortlex (thetaMeasure (φ :: Γ) χ) (thetaMeasure (φ :: φ :: Γ) χ) := by
  simp only [thetaMeasure_def, unboxContext_cons]
  rw [weightHistogram_eq_of_perm (List.Perm.swap φ.unbox χ (φ.unbox :: unboxContext Γ))]
  exact shortlex_weightHistogram_cons φ.unbox (χ :: φ.unbox :: unboxContext Γ)

/-- Contraction at the head of the antecedent does not decrease $\Theta$ upwards in the shortlex
order: $\neg (\Theta(\varphi, \varphi, \Gamma \Rightarrow \chi) <_{\mathrm{slex}}
\Theta(\varphi, \Gamma \Rightarrow \chi))$. -/
theorem not_shortlex_thetaMeasure_ctr (Γ : List (ISLFormula α)) (φ χ : ISLFormula α) :
    ¬ Shortlex (thetaMeasure (φ :: φ :: Γ) χ) (thetaMeasure (φ :: Γ) χ) :=
  (shortlex_thetaMeasure_ctr Γ φ χ).asymm

/-- Contraction at the right end of the antecedent does not decrease $\Theta$ upwards in the
shortlex order: $\neg (\Theta(\Gamma, \varphi, \varphi \Rightarrow \chi) <_{\mathrm{slex}}
\Theta(\Gamma, \varphi \Rightarrow \chi))$. -/
theorem not_shortlex_thetaMeasure_ctr_append (Γ : List (ISLFormula α)) (φ χ : ISLFormula α) :
    ¬ Shortlex (thetaMeasure (Γ ++ [φ, φ]) χ) (thetaMeasure (Γ ++ [φ]) χ) := by
  have hp₂ : (Γ ++ [φ, φ]).Perm (φ :: φ :: Γ) := List.perm_append_comm
  have hp₁ : (Γ ++ [φ]).Perm (φ :: Γ) := List.perm_append_comm
  rw [thetaMeasure_eq_of_perm hp₂, thetaMeasure_eq_of_perm hp₁]
  exact not_shortlex_thetaMeasure_ctr Γ φ χ

/-! ### Admissibility of Additive Cut in $\mathsf{G4iSLt}$ -/

private theorem perm_impImpL_ctr₁ {β : Type u} (γ₀ b : β) (Ε₀ Δ₁ : List β) :
    (Ε₀ ++ γ₀ :: b :: b :: Δ₁).Perm (b :: b :: γ₀ :: (Ε₀ ++ Δ₁)) := by
  have h₁ : (Ε₀ ++ γ₀ :: b :: b :: Δ₁).Perm (γ₀ :: (Ε₀ ++ b :: b :: Δ₁)) := List.perm_middle
  have h₂ : (Ε₀ ++ b :: b :: Δ₁).Perm (b :: (Ε₀ ++ b :: Δ₁)) := List.perm_middle
  have h₃ : (Ε₀ ++ b :: Δ₁).Perm (b :: (Ε₀ ++ Δ₁)) := List.perm_middle
  have h₄ : (γ₀ :: b :: b :: (Ε₀ ++ Δ₁)).Perm (b :: b :: γ₀ :: (Ε₀ ++ Δ₁)) :=
    (List.Perm.swap b γ₀ (b :: (Ε₀ ++ Δ₁))).trans ((List.Perm.swap b γ₀ (Ε₀ ++ Δ₁)).cons b)
  exact h₁.trans (((h₂.trans (h₃.cons b)).cons γ₀).trans h₄)

private theorem perm_impImpL_ctr₂ {β : Type u} (γ₀ b : β) (Ε₀ Δ₁ : List β) :
    (b :: γ₀ :: (Ε₀ ++ Δ₁)).Perm (γ₀ :: (Ε₀ ++ b :: Δ₁)) :=
  (List.Perm.swap γ₀ b (Ε₀ ++ Δ₁)).trans (List.perm_middle.symm.cons γ₀)

private theorem perm_wkn_second {β : Type u} (a b : β) (Γ : List β) :
    (b :: a :: Γ).Perm (a :: b :: Γ) :=
  List.Perm.swap a b Γ

namespace G4iSLtProof

private noncomputable def unboxAroundMiddle {Ε₀ Δ₁ : List (ISLFormula α)}
    {γ₁ ψ : ISLFormula α} (d : G4iSLtProof (Ε₀ ++ γ₁ :: Δ₁) ψ) :
    G4iSLtProof (unboxContext Ε₀ ++ γ₁ :: unboxContext Δ₁) ψ := by
  have d₁ : G4iSLtProof ((unboxContext Ε₀ ++ [γ₁]) ++ Δ₁) ψ := by
    simpa [List.append_assoc] using d.unboxLPrefix (L := Ε₀) (Γ := γ₁ :: Δ₁)
  simpa [List.append_assoc] using d₁.unboxLSuffix (Γ := unboxContext Ε₀ ++ [γ₁]) (L := Δ₁)

private noncomputable def cutImpR
    {φ₀ φ₁ : ISLFormula α}
    (pih : ∀ {φ' : ISLFormula α}, φ'.weight < (ISLFormula.imp φ₀ φ₁).weight →
      ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
        G4iSLtProof Γ' φ' → G4iSLtProof (φ' :: Γ') χ' → G4iSLtProof Γ' χ')
    {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (sih : ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
      Shortlex (thetaMeasure Γ' χ') (thetaMeasure Γ χ) →
      G4iSLtProof Γ' (.imp φ₀ φ₁) → G4iSLtProof (.imp φ₀ φ₁ :: Γ') χ' →
      G4iSLtProof Γ' χ')
    (d₁₀ : G4iSLtProof (φ₀ :: Γ) φ₁)
    {Δ : List (ISLFormula α)} (d₂ : G4iSLtProof Δ χ) (hΔ : Δ = .imp φ₀ φ₁ :: Γ) :
    G4iSLtProof Γ χ := by
  let d₁ : G4iSLtProof Γ (.imp φ₀ φ₁) := .impR d₁₀
  cases d₂ with
  | botL Δ₀ Δ₁ χ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ => cases hΔ; exact .botL Ε₀ Δ₁ χ
  | idP Δ₀ Δ₁ p =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ => cases hΔ; exact .idP Ε₀ Δ₁ p
  | @andR _ χ₁ χ₂ d₂L d₂R =>
    subst hΔ
    exact .andR
      (sih (thetaMeasure_shortlex_andR_left Γ χ₁ χ₂) d₁ d₂L)
      (sih (thetaMeasure_shortlex_andR_right Γ χ₁ χ₂) d₁ d₂R)
  | @orR1 _ χ₁ χ₂ d₂₀ =>
    subst hΔ; exact .orR1 (sih (thetaMeasure_shortlex_orR1 Γ χ₁ χ₂) d₁ d₂₀)
  | @orR2 _ χ₁ χ₂ d₂₀ =>
    subst hΔ; exact .orR2 (sih (thetaMeasure_shortlex_orR2 Γ χ₁ χ₂) d₁ d₂₀)
  | @impR _ χ₀ χ₁ d₂₀ =>
    subst hΔ
    exact .impR (sih (thetaMeasure_shortlex_impR Γ χ₀ χ₁)
      (d₁.wknCons χ₀) (d₂₀.perm (perm_wkn_second (.imp φ₀ φ₁) χ₀ Γ)))
  | @andL Δ₀ Δ₁ γ₁ γ₂ χ d₂₀ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      exact .andL (sih (thetaMeasure_shortlex_andL Ε₀ Δ₁ γ₁ γ₂ χ) d₁.andLInv d₂₀)
  | @orL Δ₀ Δ₁ γ₁ γ₂ χ d₂L d₂R =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      exact .orL
        (sih (thetaMeasure_shortlex_orL_left Ε₀ Δ₁ γ₁ γ₂ χ) d₁.orLInvLeft d₂L)
        (sih (thetaMeasure_shortlex_orL_right Ε₀ Δ₁ γ₁ γ₂ χ) d₁.orLInvRight d₂R)
  | @impVarL Δ₀ Δ₁ p γ₁ χ hp d₂₀ =>
    cases Δ₀ with
    | nil =>
      cases hΔ
      exact pih (by simp; omega) (d₁₀.ctrMem hp) d₂₀
    | cons _ Ε₀ =>
      cases hΔ
      have hp' : .var p ∈ Ε₀ ++ Δ₁ := (List.mem_cons.mp hp).resolve_left nofun
      exact .impVarL hp' (sih (thetaMeasure_shortlex_impVarL Ε₀ Δ₁ p γ₁ χ) d₁.impVarLInv d₂₀)
  | @andImpL Δ₀ Δ₁ γ₁ γ₂ γ₃ χ d₂₀ =>
    cases Δ₀ with
    | nil =>
      cases hΔ
      let e := ((d₁₀.andLInv (Γ₀ := [])).perm (List.Perm.swap γ₂ γ₁ Γ)).impR.impR
      exact pih (weight_imp_imp_lt_weight_and_imp γ₁ γ₂ φ₁) e d₂₀
    | cons _ Ε₀ =>
      cases hΔ
      exact .andImpL (sih (thetaMeasure_shortlex_andImpL Ε₀ Δ₁ γ₁ γ₂ γ₃ χ) d₁.andImpLInv d₂₀)
  | @orImpL Δ₀ Δ₁ γ₁ γ₂ γ₃ χ d₂₀ =>
    cases Δ₀ with
    | nil =>
      cases hΔ
      let e₁ := (d₁₀.orLInvLeft (Γ₀ := [])).impR
      let e₂ := (d₁₀.orLInvRight (Γ₀ := [])).impR
      let m := pih (by have := γ₂.one_le_weight; simp; omega) (e₁.wknCons (.imp γ₂ φ₁)) d₂₀
      exact pih (by have := γ₁.one_le_weight; simp; omega) e₂ m
    | cons _ Ε₀ =>
      cases hΔ
      exact .orImpL (sih (thetaMeasure_shortlex_orImpL Ε₀ Δ₁ γ₁ γ₂ γ₃ χ) d₁.orImpLInv d₂₀)
  | @impImpL Δ₀ Δ₁ γ₀ γ₁ γ₂ χ d₂L d₂R =>
    cases Δ₀ with
    | nil =>
      cases hΔ
      have hw₁₂ : (ISLFormula.imp γ₀ γ₁).weight <
          (ISLFormula.imp (.imp γ₀ γ₁) φ₁).weight := by
        have := φ₁.one_le_weight; simp; omega
      have hw₂₃ : (ISLFormula.imp γ₁ φ₁).weight <
          (ISLFormula.imp (.imp γ₀ γ₁) φ₁).weight := by
        have := γ₀.one_le_weight; simp; omega
      have hw₃ : φ₁.weight < (ISLFormula.imp (.imp γ₀ γ₁) φ₁).weight := by simp; omega
      let u₁ : G4iSLtProof (γ₁ :: Γ) (.imp γ₀ γ₁) := ((idCons γ₁ Γ).wknCons γ₀).impR
      let u₂ := (d₁₀.wknCons γ₁).perm (perm_wkn_second (.imp γ₀ γ₁) γ₁ Γ)
      let e₀ : G4iSLtProof Γ (.imp γ₁ φ₁) := (pih hw₁₂ u₁ u₂).impR
      let e₁ : G4iSLtProof Γ (.imp γ₀ γ₁) := pih hw₂₃ e₀ d₂L
      let e₂ : G4iSLtProof Γ φ₁ := pih hw₁₂ e₁ d₁₀
      exact pih hw₃ e₂ d₂R
    | cons _ Ε₀ =>
      cases hΔ
      let pL₁ := ((d₁.impImpLInvLeft.perm (perm_impImpL_ctr₁ γ₀ (.imp γ₁ γ₂) Ε₀ Δ₁)).ctrCons).perm
        (perm_impImpL_ctr₂ γ₀ (.imp γ₁ γ₂) Ε₀ Δ₁)
      let pL₂ := d₂L.impRInv.perm (perm_wkn_second (.imp φ₀ φ₁) γ₀ (Ε₀ ++ .imp γ₁ γ₂ :: Δ₁))
      have hslL := (thetaMeasure_shortlex_impR (Ε₀ ++ .imp γ₁ γ₂ :: Δ₁) γ₀ γ₁).trans
        (thetaMeasure_shortlex_impImpL_left Ε₀ Δ₁ γ₀ γ₁ γ₂ χ)
      let rL := (sih hslL pL₁ pL₂).impR
      let rR := sih (thetaMeasure_shortlex_impImpL_right Ε₀ Δ₁ γ₀ γ₁ γ₂ χ) d₁.impImpLInvRight d₂R
      exact .impImpL rL rR
  | @boxImpL Δ₀ Δ₁ γ₀ γ₁ χ d₂L d₂R =>
    cases Δ₀ with
    | nil =>
      cases hΔ
      have hwBox : (ISLFormula.box γ₀).weight < (ISLFormula.imp (.box γ₀) φ₁).weight := by
        have := φ₁.one_le_weight; simp; omega
      have hw₁ : φ₁.weight < (ISLFormula.imp (.box γ₀) φ₁).weight := by simp; omega
      let u₁ : G4iSLtProof (.box γ₀ :: unboxContext Γ) φ₁ :=
        d₁₀.unboxLSuffix (Γ := [.box γ₀]) (L := Γ)
      let u₂ := d₂L.perm (perm_wkn_second φ₁ (.box γ₀) (unboxContext Γ))
      let e₁ : G4iSLtProof Γ (.box γ₀) := .sltR (pih hw₁ u₁ u₂)
      let e₂ : G4iSLtProof Γ φ₁ := pih hwBox e₁ d₁₀
      exact pih hw₁ e₂ d₂R
    | cons _ Ε₀ =>
      cases hΔ
      let pL₁ := (d₁.boxImpLInvRight.unboxAroundMiddle).wknCons (.box γ₀)
      let pL₂ := d₂L.perm (perm_wkn_second (.imp φ₀ φ₁) (.box γ₀)
        (unboxContext Ε₀ ++ γ₁ :: unboxContext Δ₁))
      let rL := sih (thetaMeasure_shortlex_boxImpL_left Ε₀ Δ₁ γ₀ γ₁ χ) pL₁ pL₂
      let rR := sih (thetaMeasure_shortlex_boxImpL_right Ε₀ Δ₁ γ₀ γ₁ χ) d₁.boxImpLInvRight d₂R
      exact .boxImpL rL rR
  | @sltR _ χ₀ d₂₀ =>
    subst hΔ
    let p₁ := d₁.unboxLContext.wknCons (.box χ₀)
    let p₂ := d₂₀.perm (perm_wkn_second (.imp φ₀ φ₁) (.box χ₀) (unboxContext Γ))
    exact .sltR (sih (thetaMeasure_shortlex_sltR Γ χ₀) p₁ p₂)

private noncomputable def cutSltR
    {φ₀ : ISLFormula α}
    (pih : ∀ {φ' : ISLFormula α}, φ'.weight < (ISLFormula.box φ₀).weight →
      ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
        G4iSLtProof Γ' φ' → G4iSLtProof (φ' :: Γ') χ' → G4iSLtProof Γ' χ')
    {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (sih : ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
      Shortlex (thetaMeasure Γ' χ') (thetaMeasure Γ χ) →
      G4iSLtProof Γ' (.box φ₀) → G4iSLtProof (.box φ₀ :: Γ') χ' →
      G4iSLtProof Γ' χ')
    (d₁₀ : G4iSLtProof (.box φ₀ :: unboxContext Γ) φ₀)
    {Δ : List (ISLFormula α)} (d₂ : G4iSLtProof Δ χ) (hΔ : Δ = .box φ₀ :: Γ) :
    G4iSLtProof Γ χ := by
  let d₁ : G4iSLtProof Γ (.box φ₀) := .sltR d₁₀
  cases d₂ with
  | botL Δ₀ Δ₁ χ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ => cases hΔ; exact .botL Ε₀ Δ₁ χ
  | idP Δ₀ Δ₁ p =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ => cases hΔ; exact .idP Ε₀ Δ₁ p
  | @andR _ χ₁ χ₂ d₂L d₂R =>
    subst hΔ
    exact .andR
      (sih (thetaMeasure_shortlex_andR_left Γ χ₁ χ₂) d₁ d₂L)
      (sih (thetaMeasure_shortlex_andR_right Γ χ₁ χ₂) d₁ d₂R)
  | @orR1 _ χ₁ χ₂ d₂₀ =>
    subst hΔ; exact .orR1 (sih (thetaMeasure_shortlex_orR1 Γ χ₁ χ₂) d₁ d₂₀)
  | @orR2 _ χ₁ χ₂ d₂₀ =>
    subst hΔ; exact .orR2 (sih (thetaMeasure_shortlex_orR2 Γ χ₁ χ₂) d₁ d₂₀)
  | @impR _ χ₀ χ₁ d₂₀ =>
    subst hΔ
    exact .impR (sih (thetaMeasure_shortlex_impR Γ χ₀ χ₁)
      (d₁.wknCons χ₀) (d₂₀.perm (perm_wkn_second (.box φ₀) χ₀ Γ)))
  | @andL Δ₀ Δ₁ γ₁ γ₂ χ d₂₀ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      exact .andL (sih (thetaMeasure_shortlex_andL Ε₀ Δ₁ γ₁ γ₂ χ) d₁.andLInv d₂₀)
  | @orL Δ₀ Δ₁ γ₁ γ₂ χ d₂L d₂R =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      exact .orL
        (sih (thetaMeasure_shortlex_orL_left Ε₀ Δ₁ γ₁ γ₂ χ) d₁.orLInvLeft d₂L)
        (sih (thetaMeasure_shortlex_orL_right Ε₀ Δ₁ γ₁ γ₂ χ) d₁.orLInvRight d₂R)
  | @impVarL Δ₀ Δ₁ p γ₁ χ hp d₂₀ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      have hp' : .var p ∈ Ε₀ ++ Δ₁ := (List.mem_cons.mp hp).resolve_left nofun
      exact .impVarL hp' (sih (thetaMeasure_shortlex_impVarL Ε₀ Δ₁ p γ₁ χ) d₁.impVarLInv d₂₀)
  | @andImpL Δ₀ Δ₁ γ₁ γ₂ γ₃ χ d₂₀ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      exact .andImpL (sih (thetaMeasure_shortlex_andImpL Ε₀ Δ₁ γ₁ γ₂ γ₃ χ) d₁.andImpLInv d₂₀)
  | @orImpL Δ₀ Δ₁ γ₁ γ₂ γ₃ χ d₂₀ =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      exact .orImpL (sih (thetaMeasure_shortlex_orImpL Ε₀ Δ₁ γ₁ γ₂ γ₃ χ) d₁.orImpLInv d₂₀)
  | @impImpL Δ₀ Δ₁ γ₀ γ₁ γ₂ χ d₂L d₂R =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      let pL₁ := ((d₁.impImpLInvLeft.perm (perm_impImpL_ctr₁ γ₀ (.imp γ₁ γ₂) Ε₀ Δ₁)).ctrCons).perm
        (perm_impImpL_ctr₂ γ₀ (.imp γ₁ γ₂) Ε₀ Δ₁)
      let pL₂ := d₂L.impRInv.perm (perm_wkn_second (.box φ₀) γ₀ (Ε₀ ++ .imp γ₁ γ₂ :: Δ₁))
      have hslL := (thetaMeasure_shortlex_impR (Ε₀ ++ .imp γ₁ γ₂ :: Δ₁) γ₀ γ₁).trans
        (thetaMeasure_shortlex_impImpL_left Ε₀ Δ₁ γ₀ γ₁ γ₂ χ)
      let rL := (sih hslL pL₁ pL₂).impR
      let rR := sih (thetaMeasure_shortlex_impImpL_right Ε₀ Δ₁ γ₀ γ₁ γ₂ χ) d₁.impImpLInvRight d₂R
      exact .impImpL rL rR
  | @boxImpL Δ₀ Δ₁ γ₀ γ₁ χ d₂L d₂R =>
    cases Δ₀ with
    | nil => nomatch hΔ
    | cons _ Ε₀ =>
      cases hΔ
      let U := ISLFormula.box γ₀ :: (unboxContext Ε₀ ++ γ₁ :: unboxContext Δ₁)
      have d₁₀' : G4iSLtProof
          ((.box φ₀ :: unboxContext Ε₀) ++ .imp (.box γ₀) γ₁ :: unboxContext Δ₁) φ₀ := by
        simpa [unboxContext_append] using d₁₀
      let q₁ : G4iSLtProof (.box φ₀ :: U) φ₀ :=
        ((d₁₀'.boxImpLInvRight (Γ₀ := .box φ₀ :: unboxContext Ε₀)).wknCons (.box γ₀)).perm
          (perm_wkn_second (.box φ₀) (.box γ₀) (unboxContext Ε₀ ++ γ₁ :: unboxContext Δ₁))
      let q₂ : G4iSLtProof (φ₀ :: .box φ₀ :: U) γ₀ :=
        ((d₂L.perm (perm_wkn_second φ₀ (.box γ₀)
          (unboxContext Ε₀ ++ γ₁ :: unboxContext Δ₁))).wknCons (.box φ₀)).perm
          (perm_wkn_second φ₀ (.box φ₀) U)
      let π₁ : G4iSLtProof (.box φ₀ :: U) γ₀ := pih (by simp) q₁ q₂
      let p₀ : G4iSLtProof U (.box φ₀) := (d₁.boxImpLInvRight.unboxAroundMiddle).wknCons (.box γ₀)
      let π₀ : G4iSLtProof U γ₀ := sih (thetaMeasure_shortlex_boxImpL_left Ε₀ Δ₁ γ₀ γ₁ χ) p₀ π₁
      let rR := sih (thetaMeasure_shortlex_boxImpL_right Ε₀ Δ₁ γ₀ γ₁ χ) d₁.boxImpLInvRight d₂R
      exact .boxImpL π₀ rR
  | @sltR _ χ₀ d₂₀ =>
    subst hΔ
    let V := ISLFormula.box χ₀ :: unboxContext Γ
    let p₁ : G4iSLtProof V (.box φ₀) := d₁.unboxLContext.wknCons (.box χ₀)
    let q₁ : G4iSLtProof (.box φ₀ :: V) φ₀ :=
      (d₁₀.wknCons (.box χ₀)).perm (perm_wkn_second (.box φ₀) (.box χ₀) (unboxContext Γ))
    let q₂ : G4iSLtProof (φ₀ :: .box φ₀ :: V) χ₀ :=
      ((d₂₀.perm (perm_wkn_second φ₀ (.box χ₀) (unboxContext Γ))).wknCons (.box φ₀)).perm
        (perm_wkn_second φ₀ (.box φ₀) V)
    let p₂ : G4iSLtProof (.box φ₀ :: V) χ₀ := pih (by simp) q₁ q₂
    exact .sltR (sih (thetaMeasure_shortlex_sltR Γ χ₀) p₁ p₂)

private noncomputable def cutConsStep {φ : ISLFormula α}
    (pih : ∀ {φ' : ISLFormula α}, φ'.weight < φ.weight →
      ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
        G4iSLtProof Γ' φ' → G4iSLtProof (φ' :: Γ') χ' → G4iSLtProof Γ' χ')
    {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (sih : ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
      Shortlex (thetaMeasure Γ' χ') (thetaMeasure Γ χ) →
      G4iSLtProof Γ' φ → G4iSLtProof (φ :: Γ') χ' → G4iSLtProof Γ' χ')
    (d₁ : G4iSLtProof Γ φ) (d₂ : G4iSLtProof (φ :: Γ) χ) :
    G4iSLtProof Γ χ := by
  cases d₁ with
  | botL Δ₀ Δ₁ _ => exact .botL Δ₀ Δ₁ χ
  | idP Δ₀ Δ₁ p =>
    exact ((d₂.perm (List.perm_middle.cons (var p))).ctrCons).perm List.perm_middle.symm
  | @andL Δ₀ Δ₁ ψ₁ ψ₂ _ d₁₀ =>
    exact .andL (sih (thetaMeasure_shortlex_andL Δ₀ Δ₁ ψ₁ ψ₂ χ)
      d₁₀ (d₂.andLInv (Γ₀ := φ :: Δ₀)))
  | @orL Δ₀ Δ₁ ψ₁ ψ₂ _ d₁L d₁R =>
    exact .orL
      (sih (thetaMeasure_shortlex_orL_left Δ₀ Δ₁ ψ₁ ψ₂ χ)
        d₁L (d₂.orLInvLeft (Γ₀ := φ :: Δ₀)))
      (sih (thetaMeasure_shortlex_orL_right Δ₀ Δ₁ ψ₁ ψ₂ χ)
        d₁R (d₂.orLInvRight (Γ₀ := φ :: Δ₀)))
  | @impVarL Δ₀ Δ₁ p ψ₁ _ hp d₁₀ =>
    exact .impVarL hp (sih (thetaMeasure_shortlex_impVarL Δ₀ Δ₁ p ψ₁ χ)
      d₁₀ (d₂.impVarLInv (Γ₀ := φ :: Δ₀)))
  | @andImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ d₁₀ =>
    exact .andImpL (sih (thetaMeasure_shortlex_andImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ χ)
      d₁₀ (d₂.andImpLInv (Γ₀ := φ :: Δ₀)))
  | @orImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ d₁₀ =>
    exact .orImpL (sih (thetaMeasure_shortlex_orImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ χ)
      d₁₀ (d₂.orImpLInv (Γ₀ := φ :: Δ₀)))
  | @impImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ d₁L d₁R =>
    exact .impImpL d₁L (sih (thetaMeasure_shortlex_impImpL_right Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ χ)
      d₁R (d₂.impImpLInvRight (Γ₀ := φ :: Δ₀)))
  | @boxImpL Δ₀ Δ₁ ψ₁ ψ₂ _ d₁L d₁R =>
    exact .boxImpL d₁L (sih (thetaMeasure_shortlex_boxImpL_right Δ₀ Δ₁ ψ₁ ψ₂ χ)
      d₁R (d₂.boxImpLInvRight (Γ₀ := φ :: Δ₀)))
  | @andR _ φ₁ φ₂ d₁L d₁R =>
    let e₀ := d₂.andLInv (Γ₀ := [])
    let e₁ := pih (by simp; omega) (d₁L.wknCons φ₂) e₀
    exact pih (by simp; omega) d₁R e₁
  | @orR1 _ φ₁ φ₂ d₁₀ =>
    exact pih (by have := φ₂.one_le_weight; simp; omega) d₁₀ (d₂.orLInvLeft (Γ₀ := []))
  | @orR2 _ φ₁ φ₂ d₁₀ =>
    exact pih (by have := φ₁.one_le_weight; simp; omega) d₁₀ (d₂.orLInvRight (Γ₀ := []))
  | impR d₁₀ => exact cutImpR pih sih d₁₀ d₂ rfl
  | sltR d₁₀ => exact cutSltR pih sih d₁₀ d₂ rfl

private noncomputable def cutConsTheta (φ : ISLFormula α)
    (pih : ∀ {φ' : ISLFormula α}, φ'.weight < φ.weight →
      ∀ {Γ' : List (ISLFormula α)} {χ' : ISLFormula α},
        G4iSLtProof Γ' φ' → G4iSLtProof (φ' :: Γ') χ' → G4iSLtProof Γ' χ') :
    ∀ (s : ISLSequent α), G4iSLtProof s.1 φ → G4iSLtProof (φ :: s.1) s.2 → G4iSLtProof s.1 s.2 :=
  (InvImage.wf (fun s : ISLSequent α ↦ thetaMeasure s.1 s.2) wellFounded_shortlex).fix
    fun _ ih d₁ d₂ ↦
      cutConsStep pih (fun hsl e₁ e₂ ↦ ih (_, _) hsl e₁ e₂) d₁ d₂

private noncomputable def cutConsWeight :
    ∀ (φ : ISLFormula α) {Γ : List (ISLFormula α)} {χ : ISLFormula α},
      G4iSLtProof Γ φ → G4iSLtProof (φ :: Γ) χ → G4iSLtProof Γ χ :=
  (InvImage.wf (@weight α) Nat.lt_wfRel.wf).fix
    fun φ ih {Γ} {χ} d₁ d₂ ↦
      cutConsTheta φ (fun {φ'} hlt {_} {_} e₁ e₂ ↦ ih φ' hlt e₁ e₂) (Γ, χ) d₁ d₂

/-- Additive cut rule $(\mathrm{Cut})$ at the head of the antecedent context: from
$\Gamma \Rightarrow \varphi$ and $\varphi, \Gamma \Rightarrow \chi$ construct a $\mathsf{G4iSLt}$
proof tree of $\Gamma \Rightarrow \chi$. -/
noncomputable def cutCons {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d₁ : G4iSLtProof Γ φ) (d₂ : G4iSLtProof (φ :: Γ) χ) : G4iSLtProof Γ χ :=
  cutConsWeight φ d₁ d₂

/-- Additive cut rule $(\mathrm{Cut})$ at an arbitrary context split: from
$\Gamma_0, \Gamma_1 \Rightarrow \varphi$ and $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$
construct a $\mathsf{G4iSLt}$ proof tree of $\Gamma_0, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def cut {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d₁ : G4iSLtProof (Γ₀ ++ Γ₁) φ) (d₂ : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ Γ₁) χ :=
  d₁.cutCons (d₂.perm List.perm_middle)

end G4iSLtProof

/-- Additive cut rule $(\mathrm{Cut})$ at the head of the antecedent context for $\mathsf{G4iSLt}$
provability. -/
theorem G4iSLtPrv.cutCons {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (h₁ : G4iSLtPrv Γ φ) (h₂ : G4iSLtPrv (φ :: Γ) χ) : G4iSLtPrv Γ χ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨d₁.cutCons d₂⟩

/-- Additive cut rule $(\mathrm{Cut})$ at an arbitrary context split for $\mathsf{G4iSLt}$
provability. -/
theorem G4iSLtPrv.cut {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (h₁ : G4iSLtPrv (Γ₀ ++ Γ₁) φ) (h₂ : G4iSLtPrv (Γ₀ ++ φ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ Γ₁) χ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨d₁.cut d₂⟩

/-- Admissibility of the additive cut rule in $\mathsf{G4iSLt}$: if both
$\Gamma_0, \Gamma_1 \Rightarrow \varphi$ and $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$ are
provable in $\mathsf{G4iSLt}$, then $\Gamma_0, \Gamma_1 \Rightarrow \chi$ is provable in
$\mathsf{G4iSLt}$. -/
theorem g4iSLt_cut_adm (φ : ISLFormula α) (Γ₀ Γ₁ : List (ISLFormula α)) (χ : ISLFormula α) :
    G4iSLtPrv (Γ₀ ++ Γ₁) φ ∧ G4iSLtPrv (Γ₀ ++ φ :: Γ₁) χ → G4iSLtPrv (Γ₀ ++ Γ₁) χ :=
  fun ⟨h₁, h₂⟩ ↦ h₁.cut h₂

/-- The additive cut rule schema $(\mathrm{Cut})$ with premises
$\Gamma_0, \Gamma_1 \Rightarrow \varphi$ and $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$ and
conclusion $\Gamma_0, \Gamma_1 \Rightarrow \chi$. -/
def cutRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ χ : ISLFormula α),
      r = ⟨[(Γ₀ ++ Γ₁, φ), (Γ₀ ++ φ :: Γ₁, χ)], (Γ₀ ++ Γ₁, χ)⟩ }

/-- Definitional unfolding of `ISLFormula.cutRuleSchema`. -/
theorem cutRuleSchema_def :
    (@cutRuleSchema α) =
      { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ χ : ISLFormula α),
          r = ⟨[(Γ₀ ++ Γ₁, φ), (Γ₀ ++ φ :: Γ₁, χ)], (Γ₀ ++ Γ₁, χ)⟩ } := by rfl

/-- Membership characterization for `ISLFormula.cutRuleSchema`. -/
@[simp]
theorem mem_cutRuleSchema_iff {r : SequentRuleInstance α} :
    r ∈ (@cutRuleSchema α) ↔
      ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ χ : ISLFormula α),
        r = ⟨[(Γ₀ ++ Γ₁, φ), (Γ₀ ++ φ :: Γ₁, χ)], (Γ₀ ++ Γ₁, χ)⟩ := by rfl

/-- The additive cut rule schema $(\mathrm{Cut})$ is admissible in $\mathsf{G4iSLt}$. -/
theorem isAdmissibleRule_cutRuleSchema : IsAdmissibleRule (@cutRuleSchema α) := by
  rw [isAdmissibleRule_def]
  rintro _ ⟨Γ₀, Γ₁, φ, χ, rfl⟩ hprem
  exact G4iSLtPrv.cut
    (hprem (Γ₀ ++ Γ₁, φ) (by simp))
    (hprem (Γ₀ ++ φ :: Γ₁, χ) (by simp))

/-! ### Calculus $\mathsf{G4iSLt} + (\mathrm{cut})$ and Syntactic Cut-Elimination -/

/-- Proof trees of a sequent $\Gamma \Rightarrow \chi$ in the calculus
$\mathsf{G4iSLt} + (\mathrm{cut})$, extending $\mathsf{G4iSLt}$ with the explicit additive cut
rule. -/
inductive G4iSLtCutProof : List (ISLFormula α) → ISLFormula α → Type u where
  /-- Initial rule $(\bot\mathrm{L})$: $\Gamma_0, \bot, \Gamma_1 \Rightarrow \chi$. -/
  | botL (Γ₀ Γ₁ : List (ISLFormula α)) (χ : ISLFormula α) :
      G4iSLtCutProof (Γ₀ ++ .bot :: Γ₁) χ
  /-- Initial rule $(\mathrm{IdP})$: $\Gamma_0, p, \Gamma_1 \Rightarrow p$. -/
  | idP (Γ₀ Γ₁ : List (ISLFormula α)) (p : α) :
      G4iSLtCutProof (Γ₀ ++ .var p :: Γ₁) (.var p)
  /-- Left conjunction rule $(\land\mathrm{L})$. -/
  | andL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α} :
      G4iSLtCutProof (Γ₀ ++ φ :: ψ :: Γ₁) χ → G4iSLtCutProof (Γ₀ ++ .and φ ψ :: Γ₁) χ
  /-- Right conjunction rule $(\land\mathrm{R})$. -/
  | andR {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α} :
      G4iSLtCutProof Γ φ → G4iSLtCutProof Γ ψ → G4iSLtCutProof Γ (.and φ ψ)
  /-- Left disjunction rule $(\lor\mathrm{L})$. -/
  | orL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α} :
      G4iSLtCutProof (Γ₀ ++ φ :: Γ₁) χ → G4iSLtCutProof (Γ₀ ++ ψ :: Γ₁) χ →
      G4iSLtCutProof (Γ₀ ++ .or φ ψ :: Γ₁) χ
  /-- First right disjunction rule $(\lor\mathrm{R}_1)$. -/
  | orR1 {Γ : List (ISLFormula α)} {φ₁ φ₂ : ISLFormula α} :
      G4iSLtCutProof Γ φ₁ → G4iSLtCutProof Γ (.or φ₁ φ₂)
  /-- Second right disjunction rule $(\lor\mathrm{R}_2)$. -/
  | orR2 {Γ : List (ISLFormula α)} {φ₁ φ₂ : ISLFormula α} :
      G4iSLtCutProof Γ φ₂ → G4iSLtCutProof Γ (.or φ₁ φ₂)
  /-- Variable-antecedent left implication rule $(p{\to}\mathrm{L})$. -/
  | impVarL {Γ₀ Γ₁ : List (ISLFormula α)} {p : α} {φ χ : ISLFormula α}
      (hp : .var p ∈ Γ₀ ++ Γ₁) :
      G4iSLtCutProof (Γ₀ ++ φ :: Γ₁) χ → G4iSLtCutProof (Γ₀ ++ .imp (.var p) φ :: Γ₁) χ
  /-- Right implication rule $({\to}\mathrm{R})$. -/
  | impR {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α} :
      G4iSLtCutProof (φ :: Γ) ψ → G4iSLtCutProof Γ (.imp φ ψ)
  /-- Box-antecedent left implication rule $(\Box{\to}\mathrm{L})$. -/
  | boxImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α} :
      G4iSLtCutProof (.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁)) φ →
      G4iSLtCutProof (Γ₀ ++ ψ :: Γ₁) χ → G4iSLtCutProof (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ
  /-- Strong Löb right modal rule $(\mathrm{SLtR})$. -/
  | sltR {Γ : List (ISLFormula α)} {φ : ISLFormula α} :
      G4iSLtCutProof (.box φ :: unboxContext Γ) φ → G4iSLtCutProof Γ (.box φ)
  /-- Conjunction-antecedent left implication rule $(\land{\to}\mathrm{L})$. -/
  | andImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α} :
      G4iSLtCutProof (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ →
      G4iSLtCutProof (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁) δ
  /-- Disjunction-antecedent left implication rule $(\lor{\to}\mathrm{L})$. -/
  | orImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α} :
      G4iSLtCutProof (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ →
      G4iSLtCutProof (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁) δ
  /-- Implication-antecedent left implication rule $({\to}{\to}\mathrm{L})$. -/
  | impImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α} :
      G4iSLtCutProof (Γ₀ ++ .imp ψ χ :: Γ₁) (.imp φ ψ) →
      G4iSLtCutProof (Γ₀ ++ χ :: Γ₁) δ → G4iSLtCutProof (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ
  /-- Additive cut rule $(\mathrm{Cut})$: from $\Gamma_0, \Gamma_1 \Rightarrow \varphi$ and
  $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$ infer $\Gamma_0, \Gamma_1 \Rightarrow \chi$. -/
  | cut {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α} :
      G4iSLtCutProof (Γ₀ ++ Γ₁) φ → G4iSLtCutProof (Γ₀ ++ φ :: Γ₁) χ →
      G4iSLtCutProof (Γ₀ ++ Γ₁) χ

/-- Provability of a sequent $\Gamma \Rightarrow \chi$ in $\mathsf{G4iSLt} + (\mathrm{cut})$,
defined as non-emptiness of `G4iSLtCutProof Γ χ`. -/
def G4iSLtCutPrv (Γ : List (ISLFormula α)) (χ : ISLFormula α) : Prop :=
  Nonempty (G4iSLtCutProof Γ χ)

/-- Definitional unfolding of `ISLFormula.G4iSLtCutPrv`. -/
theorem g4iSLtCutPrv_def (Γ : List (ISLFormula α)) (χ : ISLFormula α) :
    G4iSLtCutPrv Γ χ = Nonempty (G4iSLtCutProof Γ χ) := by rfl

/-- Characterization of `ISLFormula.G4iSLtCutPrv` by `Nonempty`. -/
@[simp]
theorem g4iSLtCutPrv_iff (Γ : List (ISLFormula α)) (χ : ISLFormula α) :
    G4iSLtCutPrv Γ χ ↔ Nonempty (G4iSLtCutProof Γ χ) := by rfl

/-- Any concrete proof tree in $\mathsf{G4iSLt} + (\mathrm{cut})$ witnesses `G4iSLtCutPrv`. -/
theorem G4iSLtCutProof.prv {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtCutProof Γ χ) : G4iSLtCutPrv Γ χ := ⟨d⟩

/-- Head-antecedent additive cut in $\mathsf{G4iSLt} + (\mathrm{cut})$: from
$\Gamma \Rightarrow \varphi$ and $\varphi, \Gamma \Rightarrow \chi$ construct a
$\mathsf{G4iSLt} + (\mathrm{cut})$ proof tree of $\Gamma \Rightarrow \chi$. -/
def G4iSLtCutProof.cutCons {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d₁ : G4iSLtCutProof Γ φ) (d₂ : G4iSLtCutProof (φ :: Γ) χ) : G4iSLtCutProof Γ χ :=
  .cut (Γ₀ := []) d₁ d₂

/-- Head-antecedent additive cut for $\mathsf{G4iSLt} + (\mathrm{cut})$ provability. -/
theorem G4iSLtCutPrv.cutCons {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (h₁ : G4iSLtCutPrv Γ φ) (h₂ : G4iSLtCutPrv (φ :: Γ) χ) : G4iSLtCutPrv Γ χ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨d₁.cutCons d₂⟩

/-- Arbitrary-split additive cut for $\mathsf{G4iSLt} + (\mathrm{cut})$ provability. -/
theorem G4iSLtCutPrv.cut {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (h₁ : G4iSLtCutPrv (Γ₀ ++ Γ₁) φ) (h₂ : G4iSLtCutPrv (Γ₀ ++ φ :: Γ₁) χ) :
    G4iSLtCutPrv (Γ₀ ++ Γ₁) χ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨.cut d₁ d₂⟩

/-- Canonical inclusion of cut-free $\mathsf{G4iSLt}$ proof trees into
$\mathsf{G4iSLt} + (\mathrm{cut})$ proof trees. -/
def G4iSLtProof.toCutProof {Γ : List (ISLFormula α)} {χ : ISLFormula α} :
    G4iSLtProof Γ χ → G4iSLtCutProof Γ χ
  | .botL Γ₀ Γ₁ χ => .botL Γ₀ Γ₁ χ
  | .idP Γ₀ Γ₁ p => .idP Γ₀ Γ₁ p
  | .andL d => .andL d.toCutProof
  | .andR d₁ d₂ => .andR d₁.toCutProof d₂.toCutProof
  | .orL d₁ d₂ => .orL d₁.toCutProof d₂.toCutProof
  | .orR1 d => .orR1 d.toCutProof
  | .orR2 d => .orR2 d.toCutProof
  | .impVarL hp d => .impVarL hp d.toCutProof
  | .impR d => .impR d.toCutProof
  | .boxImpL d₁ d₂ => .boxImpL d₁.toCutProof d₂.toCutProof
  | .sltR d => .sltR d.toCutProof
  | .andImpL d => .andImpL d.toCutProof
  | .orImpL d => .orImpL d.toCutProof
  | .impImpL d₁ d₂ => .impImpL d₁.toCutProof d₂.toCutProof

/-- Structural recursion equation for `ISLFormula.G4iSLtProof.toCutProof`. -/
theorem G4iSLtProof.toCutProof_def {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) :
    d.toCutProof = match d with
      | .botL Γ₀ Γ₁ χ => .botL Γ₀ Γ₁ χ
      | .idP Γ₀ Γ₁ p => .idP Γ₀ Γ₁ p
      | .andL d₁ => .andL d₁.toCutProof
      | .andR d₁ d₂ => .andR d₁.toCutProof d₂.toCutProof
      | .orL d₁ d₂ => .orL d₁.toCutProof d₂.toCutProof
      | .orR1 d₁ => .orR1 d₁.toCutProof
      | .orR2 d₁ => .orR2 d₁.toCutProof
      | .impVarL hp d₁ => .impVarL hp d₁.toCutProof
      | .impR d₁ => .impR d₁.toCutProof
      | .boxImpL d₁ d₂ => .boxImpL d₁.toCutProof d₂.toCutProof
      | .sltR d₁ => .sltR d₁.toCutProof
      | .andImpL d₁ => .andImpL d₁.toCutProof
      | .orImpL d₁ => .orImpL d₁.toCutProof
      | .impImpL d₁ d₂ => .impImpL d₁.toCutProof d₂.toCutProof := by
  cases d <;> rfl

/-- Every sequent provable in cut-free $\mathsf{G4iSLt}$ is provable in
$\mathsf{G4iSLt} + (\mathrm{cut})$. -/
theorem G4iSLtPrv.toCutPrv {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (h : G4iSLtPrv Γ χ) : G4iSLtCutPrv Γ χ :=
  let ⟨d⟩ := h; ⟨d.toCutProof⟩

/-- Constructive cut-elimination procedure transforming any proof tree in
$\mathsf{G4iSLt} + (\mathrm{cut})$ into a cut-free proof tree in $\mathsf{G4iSLt}$ by recursively
eliminating topmost additive cuts first. -/
noncomputable def G4iSLtCutProof.eliminateCuts {Γ : List (ISLFormula α)} {χ : ISLFormula α} :
    G4iSLtCutProof Γ χ → G4iSLtProof Γ χ
  | .botL Γ₀ Γ₁ χ => .botL Γ₀ Γ₁ χ
  | .idP Γ₀ Γ₁ p => .idP Γ₀ Γ₁ p
  | .andL d => .andL d.eliminateCuts
  | .andR d₁ d₂ => .andR d₁.eliminateCuts d₂.eliminateCuts
  | .orL d₁ d₂ => .orL d₁.eliminateCuts d₂.eliminateCuts
  | .orR1 d => .orR1 d.eliminateCuts
  | .orR2 d => .orR2 d.eliminateCuts
  | .impVarL hp d => .impVarL hp d.eliminateCuts
  | .impR d => .impR d.eliminateCuts
  | .boxImpL d₁ d₂ => .boxImpL d₁.eliminateCuts d₂.eliminateCuts
  | .sltR d => .sltR d.eliminateCuts
  | .andImpL d => .andImpL d.eliminateCuts
  | .orImpL d => .orImpL d.eliminateCuts
  | .impImpL d₁ d₂ => .impImpL d₁.eliminateCuts d₂.eliminateCuts
  | .cut d₁ d₂ => d₁.eliminateCuts.cut d₂.eliminateCuts

/-- Structural recursion equation for `ISLFormula.G4iSLtCutProof.eliminateCuts`. -/
theorem G4iSLtCutProof.eliminateCuts_def {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtCutProof Γ χ) :
    d.eliminateCuts = match d with
      | .botL Γ₀ Γ₁ χ => .botL Γ₀ Γ₁ χ
      | .idP Γ₀ Γ₁ p => .idP Γ₀ Γ₁ p
      | .andL d₁ => .andL d₁.eliminateCuts
      | .andR d₁ d₂ => .andR d₁.eliminateCuts d₂.eliminateCuts
      | .orL d₁ d₂ => .orL d₁.eliminateCuts d₂.eliminateCuts
      | .orR1 d₁ => .orR1 d₁.eliminateCuts
      | .orR2 d₁ => .orR2 d₁.eliminateCuts
      | .impVarL hp d₁ => .impVarL hp d₁.eliminateCuts
      | .impR d₁ => .impR d₁.eliminateCuts
      | .boxImpL d₁ d₂ => .boxImpL d₁.eliminateCuts d₂.eliminateCuts
      | .sltR d₁ => .sltR d₁.eliminateCuts
      | .andImpL d₁ => .andImpL d₁.eliminateCuts
      | .orImpL d₁ => .orImpL d₁.eliminateCuts
      | .impImpL d₁ d₂ => .impImpL d₁.eliminateCuts d₂.eliminateCuts
      | .cut d₁ d₂ => d₁.eliminateCuts.cut d₂.eliminateCuts := by
  cases d <;> rfl

/-- Eliminating cuts on a `.cut` node applies syntactic additive cut to the recursively
cut-eliminated subproofs. -/
@[simp]
theorem G4iSLtCutProof.eliminateCuts_cut {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d₁ : G4iSLtCutProof (Γ₀ ++ Γ₁) φ) (d₂ : G4iSLtCutProof (Γ₀ ++ φ :: Γ₁) χ) :
    (G4iSLtCutProof.cut d₁ d₂).eliminateCuts = d₁.eliminateCuts.cut d₂.eliminateCuts := by
  rfl

/-- Cut-elimination acts as the identity on embedded cut-free $\mathsf{G4iSLt}$ proof trees. -/
@[simp]
theorem G4iSLtCutProof.eliminateCuts_toCutProof {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : d.toCutProof.eliminateCuts = d := by
  induction d <;> simp_all [G4iSLtProof.toCutProof, G4iSLtCutProof.eliminateCuts]

/-- Eliminability of the additive cut rule from $\mathsf{G4iSLt} + (\mathrm{cut})$: every sequent
provable in $\mathsf{G4iSLt} + (\mathrm{cut})$ is provable in cut-free $\mathsf{G4iSLt}$. -/
theorem G4iSLtCutPrv.toPrv {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (h : G4iSLtCutPrv Γ χ) : G4iSLtPrv Γ χ :=
  let ⟨d⟩ := h; ⟨d.eliminateCuts⟩

/-- Syntactic cut-elimination for $\mathsf{G4iSLt} + (\mathrm{cut})$: for every sequent $s$,
provability in $\mathsf{G4iSLt} + (\mathrm{cut})$ implies cut-free provability in
$\mathsf{G4iSLt}$. -/
theorem g4iSLt_cut_elimination (s : ISLSequent α) :
    G4iSLtCutPrv s.1 s.2 → G4iSLtPrv s.1 s.2 :=
  G4iSLtCutPrv.toPrv

/-- Equivalence of provability in $\mathsf{G4iSLt} + (\mathrm{cut})$ and cut-free provability in
$\mathsf{G4iSLt}$. -/
theorem g4iSLtCutPrv_iff_g4iSLtPrv {Γ : List (ISLFormula α)} {χ : ISLFormula α} :
    G4iSLtCutPrv Γ χ ↔ G4iSLtPrv Γ χ :=
  ⟨G4iSLtCutPrv.toPrv, G4iSLtPrv.toCutPrv⟩

end ISLFormula

end Papers.arxiv_2309_00486

end
