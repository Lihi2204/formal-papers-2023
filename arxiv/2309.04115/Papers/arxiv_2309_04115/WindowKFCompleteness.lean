module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115 (v1),
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04115.WindowKF

/-!
# Hilbert System $\mathbf{KF}$, Translation Theorem 5(a), and Strong Completeness

This module formalizes the proof-theoretic results of Subsection 2.2 of Howlader and Liau
(*Two-sorted Modal Logic for Formal and Rough Concepts*, `arXiv:2309.04115` v1, lines 326–413):

- The repaired Hilbert-style axiomatic system $\mathbf{KF} = \{\mathbf{KF}_{s_1},
  \mathbf{KF}_{s_2}\}$ (`KFProvable`, `KFSetProvable`, `KFConsistent`, Figure 2 repaired) with
  propositional tautologies `(PL)`, window distribution axioms
  $(K_{\boxminus}^1) : \boxminus(\phi_1 \wedge \neg\phi_2) \to (\boxminus\phi_2 \to
  \boxminus\phi_1)$ and $(K_{\boxminus^{-1}}^2) : \boxminus^{-1}(\psi_1 \wedge \neg\psi_2) \to
  (\boxminus^{-1}\psi_2 \to \boxminus^{-1}\psi_1)$, symmetry/Brouwer axioms $(B^1)$, $(B^2)$, and
  inference rules $(MP)_s$, $(UG_{\boxminus}^1)$, $(UG_{\boxminus^{-1}}^2)$.
- Antitonicity of the window modalities $\boxminus$ and $\boxminus^{-1}$
  (`kfProvable_win_antitone`, `kfProvable_winInv_antitone`, Proposition 5, repaired).
- Proof-theoretic translation equivalence $\Phi \vdash^{\mathbf{KF}} \phi \iff
  \rho(\Phi) \vdash^{\mathbf{KB}_2} \rho(\phi)$ (`kfSetProvable_iff_kb2SetProvable`, Theorem 5(a),
  repaired).
- Soundness and strong completeness of repaired $\mathbf{KF}$ with respect to the class
  $\mathcal{SF}_2$ of all two-sorted bidirectional models (`kf_sound`, `kf_strongly_complete`,
  `kf_sound_and_strongly_complete`, Theorem 6, repaired).
- The literal Figure 2 system `KFProvableLiteral` (`KFSetProvableLiteral`), its soundness
  `kfLiteral_sound`, positive derivability witness `kfSetProvableLiteral_witness`, and formal
  counterexamples (`not_prop5a_literal`, `not_prop5b_literal`, `not_thm5a_literal`,
  `not_thm6_completeness_literal`) over any nonempty variable family `P : Sort₂ → Type w`.

## Main declarations

- `KFIsPropTaut`, `KFProvable`, `KFSetProvable`, `KFConsistent`: repaired Figure 2 system
  $\mathbf{KF}$.
- `kfProvable_win_antitone`, `kfProvable_winInv_antitone`: Proposition 5 (repaired).
- `kfSetProvable_iff_kb2SetProvable`: Theorem 5(a) (repaired).
- `kf_sound`, `kf_strongly_complete`, `kf_sound_and_strongly_complete`: Theorem 6 (repaired).
- `KFProvableLiteral`, `KFSetProvableLiteral`, `kfProvable_of_kfProvableLiteral`,
  `kfLiteral_sound`, `kfSetProvableLiteral_witness`: literal Figure 2 system, its soundness on
  $\mathcal{SF}_2$, and a positive derivability witness.
- `kfLiteralCounterVal`, `kfLiteralCounterVal_eq_true_of_provable`, `not_prop5a_literal`,
  `not_prop5b_literal`, `not_thm5a_literal`, `not_thm6_completeness_literal`: syntactic Boolean
  valuation and formal counterexamples to literal Proposition 5(a)–(b), Theorem 5(a), and
  Theorem 6 completeness over any nonempty variable family `P`.

## Source correspondence

- `main.tex` (Subsection 2.2, lines 326–413): Figure 2,
  Theorem 5(a), Proposition 5 (`needproflattic`), and Theorem 6.

## Formalization notes

All results in this module are proved under standard Lean axioms. In Figure 2
(`main.tex`, lines 332 and 334, `arXiv:2309.04115v1`), axioms
$(K_{\boxminus}^1)$ and $(K_{\boxminus^{-1}}^2)$ are printed as
$\boxminus(\phi_1 \wedge \neg\phi_2) \to (\boxminus\neg\phi_1 \to \boxminus\neg\phi_2)$ and
$\boxminus^{-1}(\psi_1 \wedge \neg\psi_2) \to (\boxminus^{-1}\neg\psi_1 \to
\boxminus^{-1}\neg\psi_2)$. Although semantically sound (`kfLiteral_sound`), every modal
consequent wraps a negated formula (or $\boxminus^{-1}\psi$ / $\boxminus\phi$), so the literal
system `KFProvableLiteral` cannot derive $\boxminus\neg\neg p \to \boxminus p$ or
$\boxminus^{-1}\neg\neg q \to \boxminus^{-1} q$ for any propositional variables $p, q$;
consequently Proposition 5(a)–(b) (lines 388–390), Theorem 5(a) (line 369), and Theorem 6
completeness (line 407) do not hold for the printed rules (`not_prop5a_literal`,
`not_prop5b_literal`, `not_thm5a_literal`, `not_thm6_completeness_literal`). Replacing the
consequents by $(\boxminus\phi_2 \to \boxminus\phi_1)$ and $(\boxminus^{-1}\psi_2 \to
\boxminus^{-1}\psi_1)$ (`KFProvable`) matches the $\rho$-translation of normal modal axiom $(K)$
on $\neg\rho(\phi_2) \to \neg\rho(\phi_1)$ and restores Theorem 5(a), Proposition 5(a)–(b), and
Theorem 6.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u w

section ProofSystemKF

variable {P : Sort₂ → Type w}

/-- Classical propositional tautology predicate `(PL)` on `KFFormula P s`, treating atoms and
modal formulas $\boxminus \phi, \boxminus^{-1} \psi$ as propositional variables. -/
def KFIsPropTaut {s : Sort₂} (φ : KFFormula P s) : Prop :=
  ∀ b : KFFormula P s → Bool,
    (∀ ψ, b (.neg ψ) = !(b ψ)) →
    (∀ ψ₁ ψ₂, b (.and ψ₁ ψ₂) = (b ψ₁ && b ψ₂)) →
    b φ = true

private noncomputable def kfAtomVal {s : Sort₂} (b : KFFormula P s → Bool) {s' : Sort₂}
    (χ : MSFormula rsSig P s') : Bool := by
  classical
  exact if hex : ∃ (h_eq : s' = s) (ψ : KFFormula P s), ψ.toRS = h_eq ▸ χ then
    b hex.choose_spec.choose
  else false

private noncomputable def kfLift {s : Sort₂} (b : KFFormula P s → Bool) {s' : Sort₂} :
    MSFormula rsSig P s' → Bool
  | .var p => kfAtomVal b (.var p)
  | .neg χ => !(kfLift b χ)
  | .and χ₁ χ₂ => kfLift b χ₁ && kfLift b χ₂
  | .box m us => kfAtomVal b (.box m us)
  | .dia m us => kfAtomVal b (.dia m us)

private theorem kfLift_toRS {s : Sort₂} (b : KFFormula P s → Bool)
    (hb_neg : ∀ ψ, b (.neg ψ) = !(b ψ))
    (hb_and : ∀ ψ₁ ψ₂, b (.and ψ₁ ψ₂) = (b ψ₁ && b ψ₂)) :
    ∀ {s' : Sort₂} (ψ : KFFormula P s') (h_eq : s' = s),
      kfLift b ψ.toRS = b (h_eq ▸ ψ)
  | _, .var p, rfl => by
      dsimp [KFFormula.toRS, kfLift, kfAtomVal]
      split_ifs with hex
      · exact congrArg b (KFFormula.toRS_injective hex.choose_spec.choose_spec)
      · exact absurd ⟨rfl, .var p, rfl⟩ hex
  | _, .neg ψ, rfl => by
      dsimp [KFFormula.toRS, kfLift]
      rw [kfLift_toRS b hb_neg hb_and ψ rfl, hb_neg]
  | _, .and ψ₁ ψ₂, rfl => by
      dsimp [KFFormula.toRS, kfLift]
      rw [kfLift_toRS b hb_neg hb_and ψ₁ rfl, kfLift_toRS b hb_neg hb_and ψ₂ rfl, hb_and]
  | _, .win ψ, h_eq => by
      subst h_eq
      dsimp [KFFormula.toRS, rsBox, biBox, kfLift, kfAtomVal]
      split_ifs with hex
      · exact congrArg b (KFFormula.toRS_injective hex.choose_spec.choose_spec)
      · exact absurd ⟨rfl, .win ψ, rfl⟩ hex
  | _, .winInv ψ, h_eq => by
      subst h_eq
      dsimp [KFFormula.toRS, rsBoxInv, biBoxInv, kfLift, kfAtomVal]
      split_ifs with hex
      · exact congrArg b (KFFormula.toRS_injective hex.choose_spec.choose_spec)
      · exact absurd ⟨rfl, .winInv ψ, rfl⟩ hex

theorem kfIsPropTaut_iff_isPropTaut_toRS {s : Sort₂} (φ : KFFormula P s) :
    KFIsPropTaut φ ↔ IsPropTaut φ.toRS := by
  constructor
  · intro h b hb
    refine h (fun ψ ↦ b ψ.toRS) (fun ψ ↦ hb.neg ψ.toRS) (fun ψ₁ ψ₂ ↦ hb.and ψ₁.toRS ψ₂.toRS)
  · intro h b hb_neg hb_and
    rw [← kfLift_toRS b hb_neg hb_and φ rfl]
    exact h (kfLift b) ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem isPropTaut_toKF {s : Sort₂} {χ : RSFormula P s} (h : IsPropTaut χ) :
    KFIsPropTaut (RSFormula.toKF χ) := by
  intro b hb_neg hb_and
  exact h (fun ψ ↦ b (RSFormula.toKF ψ))
    ⟨fun ψ ↦ hb_neg (RSFormula.toKF ψ), fun ψ₁ ψ₂ ↦ hb_and (RSFormula.toKF ψ₁) (RSFormula.toKF ψ₂)⟩

private theorem kfIsPropTaut_subst {s : Sort₂} (θ : ∀ s' : Sort₂, P s' → KFFormula P s')
    {φ : KFFormula P s} (h : KFIsPropTaut φ) : KFIsPropTaut (φ.subst θ) := by
  intro b hb_neg hb_and
  exact h (fun ψ ↦ b (ψ.subst θ)) (fun ψ ↦ hb_neg _) (fun ψ₁ ψ₂ ↦ hb_and _ _)

/-- Repaired Hilbert-style theoremhood $\vdash^{\mathbf{KF}} \phi$ for Figure 2 (`main.tex`,
lines 328–347), with distribution axioms $(K_{\boxminus}^1) : \boxminus(\phi_1 \wedge \neg\phi_2)
\to (\boxminus\phi_2 \to \boxminus\phi_1)$ and $(K_{\boxminus^{-1}}^2) :
\boxminus^{-1}(\psi_1 \wedge \neg\psi_2) \to (\boxminus^{-1}\psi_2 \to \boxminus^{-1}\psi_1)$
(see `KFProvableLiteral` for the literal printed axioms on lines 332 and 334). -/
inductive KFProvable : ∀ {s : Sort₂}, KFFormula P s → Prop where
  | prop_taut {s : Sort₂} {φ : KFFormula P s} (h : KFIsPropTaut φ) : KFProvable φ
  | k_win (φ₁ φ₂ : KFFormula P .s₁) :
      KFProvable ((KFFormula.win (.and φ₁ (.neg φ₂))).imp
        ((KFFormula.win φ₂).imp (KFFormula.win φ₁)))
  | b_win (φ : KFFormula P .s₁) :
      KFProvable (φ.imp (.winInv (.win φ)))
  | k_winInv (ψ₁ ψ₂ : KFFormula P .s₂) :
      KFProvable ((KFFormula.winInv (.and ψ₁ (.neg ψ₂))).imp
        ((KFFormula.winInv ψ₂).imp (KFFormula.winInv ψ₁)))
  | b_winInv (ψ : KFFormula P .s₂) :
      KFProvable (ψ.imp (.win (.winInv ψ)))
  | mp {s : Sort₂} {φ ψ : KFFormula P s}
      (h₁ : KFProvable (φ.imp ψ)) (h₂ : KFProvable φ) : KFProvable ψ
  | ug_win {φ : KFFormula P .s₁} (h : KFProvable (.neg φ)) : KFProvable (.win φ)
  | ug_winInv {ψ : KFFormula P .s₂} (h : KFProvable (.neg ψ)) : KFProvable (.winInv ψ)

/-- Syntactic derivability $\Phi \vdash^{\mathbf{KF}} \phi$ from a set of premises $\Phi$. -/
def KFSetProvable [∀ s, Nonempty (P s)] {s : Sort₂} (Φ : Set (KFFormula P s))
    (φ : KFFormula P s) : Prop :=
  ∃ Γ : List (KFFormula P s), (∀ ψ ∈ Γ, ψ ∈ Φ) ∧ KFProvable ((KFFormula.conjList s Γ).imp φ)

/-- Consistency of a set of $\mathbf{KF}$-formulas. -/
def KFConsistent [∀ s, Nonempty (P s)] {s : Sort₂} (Φ : Set (KFFormula P s)) : Prop :=
  ¬ KFSetProvable Φ (KFFormula.botOf s)

private theorem kf_pl {s : Sort₂} {φ : KFFormula P s} (h : KFIsPropTaut φ) : KFProvable φ :=
  .prop_taut h

private theorem kfProvable_subst (θ : ∀ s' : Sort₂, P s' → KFFormula P s')
    {s : Sort₂} {φ : KFFormula P s} (h : KFProvable φ) :
    KFProvable (φ.subst θ) := by
  induction h with
  | prop_taut ht => exact .prop_taut (kfIsPropTaut_subst θ ht)
  | k_win φ₁ φ₂ => exact .k_win (φ₁.subst θ) (φ₂.subst θ)
  | b_win φ => exact .b_win (φ.subst θ)
  | k_winInv ψ₁ ψ₂ => exact .k_winInv (ψ₁.subst θ) (ψ₂.subst θ)
  | b_winInv ψ => exact .b_winInv (ψ.subst θ)
  | mp _ _ ih₁ ih₂ => exact KFProvable.mp ih₁ ih₂
  | ug_win _ ih => exact .ug_win ih
  | ug_winInv _ ih => exact .ug_winInv ih

/-- Proposition 5(a) (`needproflattic`, repaired): $\phi_1 \to \phi_2 \vdash^{\mathbf{KF}}
\boxminus \phi_2 \to \boxminus \phi_1$ in the repaired system `KFProvable`. -/
theorem kfProvable_win_antitone {φ₁ φ₂ : KFFormula P .s₁}
    (h : KFProvable (φ₁.imp φ₂)) :
    KFProvable ((KFFormula.win φ₂).imp (KFFormula.win φ₁)) :=
  KFProvable.mp (.k_win φ₁ φ₂) (.ug_win h)

/-- Proposition 5(b) (`needproflattic`, repaired): $\psi_1 \to \psi_2 \vdash^{\mathbf{KF}}
\boxminus^{-1} \psi_2 \to \boxminus^{-1} \psi_1$ in the repaired system `KFProvable`. -/
theorem kfProvable_winInv_antitone {ψ₁ ψ₂ : KFFormula P .s₂}
    (h : KFProvable (ψ₁.imp ψ₂)) :
    KFProvable ((KFFormula.winInv ψ₂).imp (KFFormula.winInv ψ₁)) :=
  KFProvable.mp (.k_winInv ψ₁ ψ₂) (.ug_winInv h)

private theorem kfProvable_iff_trans {s : Sort₂} {φ ψ χ : KFFormula P s}
    (h₁ : KFProvable (φ.iff ψ)) (h₂ : KFProvable (ψ.iff χ)) : KFProvable (φ.iff χ) :=
  KFProvable.mp (KFProvable.mp (kf_pl fun b hn ha ↦ by
    simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
    cases b φ <;> cases b ψ <;> cases b χ <;> rfl) h₁) h₂

private theorem kfProvable_win_iff {φ₁ φ₂ : KFFormula P .s₁}
    (h : KFProvable (φ₁.iff φ₂)) :
    KFProvable ((KFFormula.win φ₁).iff (KFFormula.win φ₂)) := by
  have h12 : KFProvable (φ₁.imp φ₂) :=
    KFProvable.mp (kf_pl fun b hn ha ↦ by
      simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
      cases b φ₁ <;> cases b φ₂ <;> rfl) h
  have h21 : KFProvable (φ₂.imp φ₁) :=
    KFProvable.mp (kf_pl fun b hn ha ↦ by
      simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
      cases b φ₁ <;> cases b φ₂ <;> rfl) h
  exact KFProvable.mp (KFProvable.mp (kf_pl fun b hn ha ↦ by
    simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
    cases b (.win φ₁) <;> cases b (.win φ₂) <;> rfl)
    (kfProvable_win_antitone h21)) (kfProvable_win_antitone h12)

private theorem kfProvable_winInv_iff {ψ₁ ψ₂ : KFFormula P .s₂}
    (h : KFProvable (ψ₁.iff ψ₂)) :
    KFProvable ((KFFormula.winInv ψ₁).iff (KFFormula.winInv ψ₂)) := by
  have h12 : KFProvable (ψ₁.imp ψ₂) :=
    KFProvable.mp (kf_pl fun b hn ha ↦ by
      simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
      cases b ψ₁ <;> cases b ψ₂ <;> rfl) h
  have h21 : KFProvable (ψ₂.imp ψ₁) :=
    KFProvable.mp (kf_pl fun b hn ha ↦ by
      simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
      cases b ψ₁ <;> cases b ψ₂ <;> rfl) h
  exact KFProvable.mp (KFProvable.mp (kf_pl fun b hn ha ↦ by
    simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
    cases b (.winInv ψ₁) <;> cases b (.winInv ψ₂) <;> rfl)
    (kfProvable_winInv_antitone h21)) (kfProvable_winInv_antitone h12)

theorem kfProvable_toRS_toKF_iff : ∀ {s : Sort₂} (φ : KFFormula P s),
    KFProvable ((RSFormula.toKF φ.toRS).iff φ)
  | _, .var p => kf_pl fun b hn ha ↦ by
      simp [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
  | _, .neg φ =>
      KFProvable.mp (kf_pl fun b hn ha ↦ by
        simp only [KFFormula.toRS_neg, RSFormula.toKF_neg, KFFormula.iff_def, KFFormula.imp_def,
          hn, ha]
        cases b (RSFormula.toKF φ.toRS) <;> cases b φ <;> rfl)
        (kfProvable_toRS_toKF_iff φ)
  | _, .and φ ψ =>
      KFProvable.mp (KFProvable.mp (kf_pl fun b hn ha ↦ by
        simp only [KFFormula.toRS_and, RSFormula.toKF_and, KFFormula.iff_def, KFFormula.imp_def,
          hn, ha]
        cases b (RSFormula.toKF φ.toRS) <;> cases b φ <;>
          cases b (RSFormula.toKF ψ.toRS) <;> cases b ψ <;> rfl)
        (kfProvable_toRS_toKF_iff φ)) (kfProvable_toRS_toKF_iff ψ)
  | _, .win φ => by
      simp only [KFFormula.toRS_win, biBox_def, RSFormula.toKF_box_inl,
        singTuple_mk_zero]
      have hnn : KFProvable ((KFFormula.neg (.neg (RSFormula.toKF φ.toRS))).iff φ) :=
        kfProvable_iff_trans
          (kf_pl fun b hn ha ↦ by
            simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
            cases b (RSFormula.toKF φ.toRS) <;> rfl)
          (kfProvable_toRS_toKF_iff φ)
      exact kfProvable_win_iff hnn
  | _, .winInv ψ => by
      simp only [KFFormula.toRS_winInv, biBoxInv_def, RSFormula.toKF_box_inr,
        singTuple_mk_zero]
      have hnn : KFProvable ((KFFormula.neg (.neg (RSFormula.toKF ψ.toRS))).iff ψ) :=
        kfProvable_iff_trans
          (kf_pl fun b hn ha ↦ by
            simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
            cases b (RSFormula.toKF ψ.toRS) <;> rfl)
          (kfProvable_toRS_toKF_iff ψ)
      exact kfProvable_winInv_iff hnn

private theorem rsFormula_subst_toKF (θ : ∀ s' : Sort₂, P s' → RSFormula P s')
    {s : rsSig.S} (χ : MSFormula rsSig P s) :
    RSFormula.toKF (χ.subst θ) = (RSFormula.toKF χ).subst (fun s' p ↦ RSFormula.toKF (θ s' p)) := by
  induction χ with
  | var _ => rfl
  | neg _ ih => exact congrArg KFFormula.neg ih
  | and _ _ ih₁ ih₂ => exact congrArg₂ KFFormula.and ih₁ ih₂
  | box m _ ih =>
    cases m with
    | inl u =>
      cases u
      simp only [MSFormula.subst_box, RSFormula.toKF_box_inl, KFFormula.subst_win,
        KFFormula.subst_neg]
      exact congrArg (fun x ↦ KFFormula.win (.neg x)) (ih ⟨0, by simp⟩)
    | inr u =>
      cases u
      simp only [MSFormula.subst_box, RSFormula.toKF_box_inr, KFFormula.subst_winInv,
        KFFormula.subst_neg]
      exact congrArg (fun x ↦ KFFormula.winInv (.neg x)) (ih ⟨0, by simp⟩)
  | dia m _ ih =>
    cases m with
    | inl u =>
      cases u
      simp only [MSFormula.subst_dia, RSFormula.toKF_dia_inl, KFFormula.subst_neg,
        KFFormula.subst_win]
      exact congrArg (fun x ↦ KFFormula.neg (.win (.neg (.neg x)))) (ih ⟨0, by simp⟩)
    | inr u =>
      cases u
      simp only [MSFormula.subst_dia, RSFormula.toKF_dia_inr, KFFormula.subst_neg,
        KFFormula.subst_winInv]
      exact congrArg (fun x ↦ KFFormula.neg (.winInv (.neg (.neg x)))) (ih ⟨0, by simp⟩)

theorem rsProvable_toKF_kf {s : rsSig.S} {χ : MSFormula rsSig P s} (h : MSProvable (kb2Logic P) χ) :
    KFProvable (RSFormula.toKF χ) := by
  induction h with
  | pl ht => exact .prop_taut (isPropTaut_toKF ht)
  | k_ax m i args ψ =>
    cases m with
    | inl u =>
      cases u
      obtain ⟨idx, hi⟩ := i
      match idx with
      | 0 =>
        simp only [MSFormula.imp_def, RSFormula.toKF_neg, RSFormula.toKF_and,
          RSFormula.toKF_box_inl]
        simp only [Function.update, ↓reduceDIte]
        set a := RSFormula.toKF (args 0)
        set b := RSFormula.toKF ψ
        change KFProvable ((KFFormula.win (.neg (.neg (a.and b.neg)))).imp
          ((KFFormula.win (.neg a)).imp (KFFormula.win (.neg b))))
        have hstep1 : KFProvable ((KFFormula.win (.neg (.neg (a.and b.neg)))).imp
            (.win (.and (.neg b) (.neg (.neg a))))) :=
          kfProvable_win_antitone (kf_pl fun val hn ha ↦ by
            simp only [KFFormula.imp_def, hn, ha]
            cases val a <;> cases val b <;> simp)
        exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.imp_def, hn, ha]
          cases val (a.and b.neg).neg.neg.win <;>
            cases val (b.neg.and a.neg.neg).win <;>
            cases val a.neg.win <;> cases val b.neg.win <;> simp)
          hstep1) (KFProvable.k_win (.neg b) (.neg a))
    | inr u =>
      cases u
      obtain ⟨idx, hi⟩ := i
      match idx with
      | 0 =>
        simp only [MSFormula.imp_def, RSFormula.toKF_neg, RSFormula.toKF_and,
          RSFormula.toKF_box_inr]
        simp only [Function.update, ↓reduceDIte]
        set a := RSFormula.toKF (args 0)
        set b := RSFormula.toKF ψ
        change KFProvable ((KFFormula.winInv (.neg (.neg (a.and b.neg)))).imp
          ((KFFormula.winInv (.neg a)).imp (KFFormula.winInv (.neg b))))
        have hstep1 : KFProvable ((KFFormula.winInv (.neg (.neg (a.and b.neg)))).imp
            (.winInv (.and (.neg b) (.neg (.neg a))))) :=
          kfProvable_winInv_antitone (kf_pl fun val hn ha ↦ by
            simp only [KFFormula.imp_def, hn, ha]
            cases val a <;> cases val b <;> simp)
        exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.imp_def, hn, ha]
          cases val (a.and b.neg).neg.neg.winInv <;>
            cases val (b.neg.and a.neg.neg).winInv <;>
            cases val a.neg.winInv <;> cases val b.neg.winInv <;> simp)
          hstep1) (KFProvable.k_winInv (.neg b) (.neg a))
  | dual_ax m args =>
    cases m with
    | inl u =>
      cases u
      exact kf_pl fun val hn ha ↦ by
        simp only [MSFormula.iff_def, MSFormula.imp_def, RSFormula.toKF_and, RSFormula.toKF_neg,
          RSFormula.toKF_dia_inl, RSFormula.toKF_box_inl, hn, ha]
        cases val (RSFormula.toKF (args 0)).neg.neg.win <;> simp
    | inr u =>
      cases u
      exact kf_pl fun val hn ha ↦ by
        simp only [MSFormula.iff_def, MSFormula.imp_def, RSFormula.toKF_and, RSFormula.toKF_neg,
          RSFormula.toKF_dia_inr, RSFormula.toKF_box_inr, hn, ha]
        cases val (RSFormula.toKF (args 0)).neg.neg.winInv <;> simp
  | axiom_subst hax θ =>
    rw [rsFormula_subst_toKF]
    refine kfProvable_subst (fun s' p ↦ RSFormula.toKF (θ s' p)) ?_
    rcases hax with ⟨u, p⟩ | ⟨u, q⟩
    · cases u
      simp only [MSFormula.imp_def, biBoxInv_def, biDia_def, RSFormula.toKF_neg,
        RSFormula.toKF_and, RSFormula.toKF_var, RSFormula.toKF_box_inr, RSFormula.toKF_dia_inl,
        singTuple_mk_zero]
      have hnn_in : KFProvable ((KFFormula.win (.neg (.neg (.var p)))).iff (.win (.var p))) :=
        kfProvable_win_iff (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
          cases val (.var p) <;> rfl)
      have hnn_out : KFProvable ((KFFormula.winInv (.neg (.neg (.win (.neg (.neg (.var p))))))).iff
          (.winInv (.win (.var p)))) :=
        kfProvable_winInv_iff (kfProvable_iff_trans
          (kf_pl fun val hn ha ↦ by
            simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
            cases val (.win (.neg (.neg (.var p)))) <;> rfl) hnn_in)
      exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
        cases val (.var p) <;> cases val (.winInv (.win (.var p))) <;>
          cases val (.winInv (.neg (.neg (.win (.neg (.neg (.var p))))))) <;> simp)
        hnn_out) (KFProvable.b_win (.var p))
    · cases u
      simp only [MSFormula.imp_def, biBox_def, biDiaInv_def, RSFormula.toKF_neg,
        RSFormula.toKF_and, RSFormula.toKF_var, RSFormula.toKF_box_inl, RSFormula.toKF_dia_inr,
        singTuple_mk_zero]
      have hnn_in : KFProvable ((KFFormula.winInv (.neg (.neg (.var q)))).iff (.winInv (.var q))) :=
        kfProvable_winInv_iff (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
          cases val (.var q) <;> rfl)
      have hnn_out : KFProvable ((KFFormula.win (.neg (.neg (.winInv (.neg (.neg (.var q))))))).iff
          (.win (.winInv (.var q)))) :=
        kfProvable_win_iff (kfProvable_iff_trans
          (kf_pl fun val hn ha ↦ by
            simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
            cases val (.winInv (.neg (.neg (.var q)))) <;> rfl) hnn_in)
      exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
        cases val (.var q) <;> cases val (.win (.winInv (.var q))) <;>
          cases val (.win (.neg (.neg (.winInv (.neg (.neg (.var q))))))) <;> simp)
        hnn_out) (KFProvable.b_winInv (.var q))
  | mp _ _ ih1 ih2 => exact KFProvable.mp ih2 ih1
  | ug m i args _ ih =>
    cases m with
    | inl u =>
      cases u
      obtain ⟨idx, hi⟩ := i
      match idx with
      | 0 =>
        rw [RSFormula.toKF_box_inl]
        exact .ug_win (KFProvable.mp (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.imp_def, hn, ha]
          cases val (RSFormula.toKF (args ⟨0, hi⟩)) <;> simp) ih)
    | inr u =>
      cases u
      obtain ⟨idx, hi⟩ := i
      match idx with
      | 0 =>
        rw [RSFormula.toKF_box_inr]
        exact .ug_winInv (KFProvable.mp (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.imp_def, hn, ha]
          cases val (RSFormula.toKF (args ⟨0, hi⟩)) <;> simp) ih)

theorem kfProvable_toRS_kb2 [∀ s, Nonempty (P s)] {s : Sort₂} {φ : KFFormula P s}
    (h : KFProvable φ) : MSProvable (kb2Logic P) φ.toRS := by
  induction h with
  | prop_taut ht => exact .pl ((kfIsPropTaut_iff_isPropTaut_toRS _).mp ht)
  | k_win φ₁ φ₂ =>
    simp only [KFFormula.imp_def, KFFormula.toRS_neg, KFFormula.toRS_and, KFFormula.toRS_win,
      biBox_def]
    have hK1 := MSProvable.k_ax (Λ := kb2Logic P) (m := Sum.inl ())
      (i := ⟨0, by simp⟩) (singTuple (φ₁.toRS.and φ₂.toRS.neg).neg)
      (φ₂.toRS.neg.imp φ₁.toRS.neg)
    have himp : MSProvable (kb2Logic P)
        (MSFormula.box (sig := rsSig) (Sum.inl ())
          (Function.update (singTuple (φ₁.toRS.and φ₂.toRS.neg).neg) ⟨0, by simp⟩
            ((singTuple (φ₁.toRS.and φ₂.toRS.neg).neg ⟨0, by simp⟩).imp
              (φ₂.toRS.neg.imp φ₁.toRS.neg)))) := by
      refine MSProvable.ug (Λ := kb2Logic P) (m := Sum.inl ()) (i := ⟨0, by simp⟩) _
        (.pl fun b hb ↦ ?_)
      simp only [Function.update, ↓reduceDIte, singTuple_mk_zero, hb.imp, hb.neg, hb.and]
      cases b φ₁.toRS <;> cases b φ₂.toRS <;> rfl
    have hupdA : Function.update (singTuple (φ₁.toRS.and φ₂.toRS.neg).neg) ⟨0, by simp⟩
        (φ₂.toRS.neg.imp φ₁.toRS.neg) =
        singTuple (φ₂.toRS.neg.imp φ₁.toRS.neg) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hupdA] at hK1
    have hK2 := MSProvable.k_ax (Λ := kb2Logic P) (m := Sum.inl ())
      (i := ⟨0, by simp⟩) (singTuple φ₂.toRS.neg) φ₁.toRS.neg
    have hupdB : Function.update (singTuple φ₂.toRS.neg) ⟨0, by simp⟩
        ((singTuple φ₂.toRS.neg ⟨0, by simp⟩).imp φ₁.toRS.neg) =
        singTuple (φ₂.toRS.neg.imp φ₁.toRS.neg) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    have hupdC : Function.update (singTuple φ₂.toRS.neg) ⟨0, by simp⟩ φ₁.toRS.neg =
        singTuple φ₁.toRS.neg := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hupdB, hupdC] at hK2
    exact .mp (.mp himp hK1) (.mp hK2 (.pl fun b hb ↦ by
      simp only [MSFormula.imp_def, hb.neg, hb.and]
      cases b (MSFormula.box (sig := rsSig) (Sum.inl ())
          (singTuple (φ₁.toRS.and φ₂.toRS.neg).neg)) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inl ())
          (singTuple (φ₂.toRS.neg.imp φ₁.toRS.neg))) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inl ()) (singTuple φ₂.toRS.neg)) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inl ()) (singTuple φ₁.toRS.neg)) <;> simp))
  | b_win φ =>
    let θ : ∀ s' : Sort₂, P s' → RSFormula P s' := fun s' _ ↦
      match s' with
      | .s₁ => φ.toRS
      | .s₂ => MSFormula.var (Classical.arbitrary (P .s₂))
    have hsub := MSProvable.axiom_subst (Λ := kb2Logic P)
      (KBAxiom.b₁ () (Classical.arbitrary (P .s₁))) θ
    have heq : MSFormula.subst θ
        ((MSFormula.var (Classical.arbitrary (P .s₁))).imp
          (biBoxInv () (biDia () (MSFormula.var (Classical.arbitrary (P .s₁)))))) =
        φ.toRS.imp (biBoxInv () (biDia () φ.toRS)) := by
      simp only [MSFormula.imp_def, MSFormula.subst_neg, MSFormula.subst_and, biBoxInv_def,
        biDia_def, MSFormula.subst_box]
      congr 3
      refine congrArg (MSFormula.box (sig := rsSig) (Sum.inr ())) ?_
      funext ⟨i, hi⟩
      match i with
      | 0 =>
        simp only [singTuple_mk_zero, MSFormula.subst_dia]
        refine congrArg (MSFormula.dia (sig := rsSig) (Sum.inl ())) ?_
        funext ⟨j, hj⟩
        match j with
        | 0 => rfl
    rw [heq] at hsub
    have hdual := MSProvable.dual_ax (Λ := kb2Logic P) (Sum.inl () : rsSig.Mod) (singTuple φ.toRS)
    have hsing : (fun j : Fin (rsSig.inArity (Sum.inl () : rsSig.Mod)).length ↦
        (singTuple φ.toRS j).neg) = singTuple φ.toRS.neg := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hsing] at hdual
    have hK := MSProvable.k_ax (Λ := kb2Logic P) (m := Sum.inr ()) (i := ⟨0, by simp⟩)
      (singTuple (biDia () φ.toRS)) (MSFormula.neg (rsBox φ.toRS.neg))
    have hug : MSProvable (kb2Logic P)
        (MSFormula.box (sig := rsSig) (Sum.inr ())
          (Function.update (singTuple (biDia () φ.toRS)) ⟨0, by simp⟩
            ((singTuple (biDia () φ.toRS) ⟨0, by simp⟩).imp
              (MSFormula.neg (rsBox φ.toRS.neg))))) := by
      refine MSProvable.ug (Λ := kb2Logic P) (m := Sum.inr ()) (i := ⟨0, by simp⟩) _
        (.mp hdual (.pl fun b hb ↦ ?_))
      simp only [Function.update, ↓reduceDIte, singTuple_mk_zero, biDia_def, biBox_def,
        hb.iff, hb.imp]
      cases b (MSFormula.dia (sig := rsSig) (Sum.inl ()) (singTuple φ.toRS)) <;>
        cases b (MSFormula.neg (MSFormula.box (sig := rsSig) (Sum.inl ())
          (singTuple φ.toRS.neg))) <;> simp
    have hupd1 : Function.update (singTuple (biDia () φ.toRS)) ⟨0, by simp⟩
        ((singTuple (biDia () φ.toRS) ⟨0, by simp⟩).imp (MSFormula.neg (rsBox φ.toRS.neg))) =
        singTuple ((biDia () φ.toRS).imp (MSFormula.neg (rsBox φ.toRS.neg))) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    have hupd2 : Function.update (singTuple (biDia () φ.toRS)) ⟨0, by simp⟩
        (MSFormula.neg (rsBox φ.toRS.neg)) =
        singTuple (MSFormula.neg (rsBox φ.toRS.neg)) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hupd1] at hug
    rw [hupd1, hupd2] at hK
    have hbridge := MSProvable.mp hug hK
    simp only [KFFormula.imp_def, KFFormula.toRS_neg, KFFormula.toRS_and, KFFormula.toRS_win,
      KFFormula.toRS_winInv]
    exact .mp hsub (.mp hbridge (.pl fun b hb ↦ by
      simp only [MSFormula.imp_def, biBoxInv_def, hb.neg, hb.and]
      cases b φ.toRS <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inr ()) (singTuple (biDia () φ.toRS))) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inr ())
          (singTuple (MSFormula.neg (rsBox (MSFormula.neg φ.toRS))))) <;> simp))
  | k_winInv ψ₁ ψ₂ =>
    simp only [KFFormula.imp_def, KFFormula.toRS_neg, KFFormula.toRS_and, KFFormula.toRS_winInv,
      biBoxInv_def]
    have hK1 := MSProvable.k_ax (Λ := kb2Logic P) (m := Sum.inr ())
      (i := ⟨0, by simp⟩) (singTuple (ψ₁.toRS.and ψ₂.toRS.neg).neg)
      (ψ₂.toRS.neg.imp ψ₁.toRS.neg)
    have himp : MSProvable (kb2Logic P)
        (MSFormula.box (sig := rsSig) (Sum.inr ())
          (Function.update (singTuple (ψ₁.toRS.and ψ₂.toRS.neg).neg) ⟨0, by simp⟩
            ((singTuple (ψ₁.toRS.and ψ₂.toRS.neg).neg ⟨0, by simp⟩).imp
              (ψ₂.toRS.neg.imp ψ₁.toRS.neg)))) := by
      refine MSProvable.ug (Λ := kb2Logic P) (m := Sum.inr ()) (i := ⟨0, by simp⟩) _
        (.pl fun b hb ↦ ?_)
      simp only [Function.update, ↓reduceDIte, singTuple_mk_zero, hb.imp, hb.neg, hb.and]
      cases b ψ₁.toRS <;> cases b ψ₂.toRS <;> rfl
    have hupdA : Function.update (singTuple (ψ₁.toRS.and ψ₂.toRS.neg).neg) ⟨0, by simp⟩
        (ψ₂.toRS.neg.imp ψ₁.toRS.neg) =
        singTuple (ψ₂.toRS.neg.imp ψ₁.toRS.neg) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hupdA] at hK1
    have hK2 := MSProvable.k_ax (Λ := kb2Logic P) (m := Sum.inr ())
      (i := ⟨0, by simp⟩) (singTuple ψ₂.toRS.neg) ψ₁.toRS.neg
    have hupdB : Function.update (singTuple ψ₂.toRS.neg) ⟨0, by simp⟩
        ((singTuple ψ₂.toRS.neg ⟨0, by simp⟩).imp ψ₁.toRS.neg) =
        singTuple (ψ₂.toRS.neg.imp ψ₁.toRS.neg) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    have hupdC : Function.update (singTuple ψ₂.toRS.neg) ⟨0, by simp⟩ ψ₁.toRS.neg =
        singTuple ψ₁.toRS.neg := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hupdB, hupdC] at hK2
    exact .mp (.mp himp hK1) (.mp hK2 (.pl fun b hb ↦ by
      simp only [MSFormula.imp_def, hb.neg, hb.and]
      cases b (MSFormula.box (sig := rsSig) (Sum.inr ())
          (singTuple (ψ₁.toRS.and ψ₂.toRS.neg).neg)) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inr ())
          (singTuple (ψ₂.toRS.neg.imp ψ₁.toRS.neg))) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inr ()) (singTuple ψ₂.toRS.neg)) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inr ()) (singTuple ψ₁.toRS.neg)) <;> simp))
  | b_winInv ψ =>
    let θ : ∀ s' : Sort₂, P s' → RSFormula P s' := fun s' _ ↦
      match s' with
      | .s₁ => MSFormula.var (Classical.arbitrary (P .s₁))
      | .s₂ => ψ.toRS
    have hsub := MSProvable.axiom_subst (Λ := kb2Logic P)
      (KBAxiom.b₂ () (Classical.arbitrary (P .s₂))) θ
    have heq : MSFormula.subst θ
        ((MSFormula.var (Classical.arbitrary (P .s₂))).imp
          (biBox () (biDiaInv () (MSFormula.var (Classical.arbitrary (P .s₂)))))) =
        ψ.toRS.imp (biBox () (biDiaInv () ψ.toRS)) := by
      simp only [MSFormula.imp_def, MSFormula.subst_neg, MSFormula.subst_and, biBox_def,
        biDiaInv_def, MSFormula.subst_box]
      congr 3
      refine congrArg (MSFormula.box (sig := rsSig) (Sum.inl ())) ?_
      funext ⟨i, hi⟩
      match i with
      | 0 =>
        simp only [singTuple_mk_zero, MSFormula.subst_dia]
        refine congrArg (MSFormula.dia (sig := rsSig) (Sum.inr ())) ?_
        funext ⟨j, hj⟩
        match j with
        | 0 => rfl
    rw [heq] at hsub
    have hdual := MSProvable.dual_ax (Λ := kb2Logic P) (Sum.inr () : rsSig.Mod) (singTuple ψ.toRS)
    have hsing : (fun j : Fin (rsSig.inArity (Sum.inr () : rsSig.Mod)).length ↦
        (singTuple ψ.toRS j).neg) = singTuple ψ.toRS.neg := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hsing] at hdual
    have hK := MSProvable.k_ax (Λ := kb2Logic P) (m := Sum.inl ()) (i := ⟨0, by simp⟩)
      (singTuple (biDiaInv () ψ.toRS)) (MSFormula.neg (rsBoxInv ψ.toRS.neg))
    have hug : MSProvable (kb2Logic P)
        (MSFormula.box (sig := rsSig) (Sum.inl ())
          (Function.update (singTuple (biDiaInv () ψ.toRS)) ⟨0, by simp⟩
            ((singTuple (biDiaInv () ψ.toRS) ⟨0, by simp⟩).imp
              (MSFormula.neg (rsBoxInv ψ.toRS.neg))))) := by
      refine MSProvable.ug (Λ := kb2Logic P) (m := Sum.inl ()) (i := ⟨0, by simp⟩) _
        (.mp hdual (.pl fun b hb ↦ ?_))
      simp only [Function.update, ↓reduceDIte, singTuple_mk_zero, biDiaInv_def,
        biBoxInv_def, hb.iff, hb.imp]
      cases b (MSFormula.dia (sig := rsSig) (Sum.inr ()) (singTuple ψ.toRS)) <;>
        cases b (MSFormula.neg (MSFormula.box (sig := rsSig) (Sum.inr ())
          (singTuple ψ.toRS.neg))) <;> simp
    have hupd1 : Function.update (singTuple (biDiaInv () ψ.toRS)) ⟨0, by simp⟩
        ((singTuple (biDiaInv () ψ.toRS) ⟨0, by simp⟩).imp (MSFormula.neg (rsBoxInv ψ.toRS.neg))) =
        singTuple ((biDiaInv () ψ.toRS).imp (MSFormula.neg (rsBoxInv ψ.toRS.neg))) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    have hupd2 : Function.update (singTuple (biDiaInv () ψ.toRS)) ⟨0, by simp⟩
        (MSFormula.neg (rsBoxInv ψ.toRS.neg)) =
        singTuple (MSFormula.neg (rsBoxInv ψ.toRS.neg)) := by
      funext ⟨j, hj⟩; match j with | 0 => rfl
    rw [hupd1] at hug
    rw [hupd1, hupd2] at hK
    have hbridge := MSProvable.mp hug hK
    simp only [KFFormula.imp_def, KFFormula.toRS_neg, KFFormula.toRS_and, KFFormula.toRS_winInv,
      KFFormula.toRS_win]
    exact .mp hsub (.mp hbridge (.pl fun b hb ↦ by
      simp only [MSFormula.imp_def, biBox_def, hb.neg, hb.and]
      cases b ψ.toRS <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inl ()) (singTuple (biDiaInv () ψ.toRS))) <;>
        cases b (MSFormula.box (sig := rsSig) (Sum.inl ())
          (singTuple (MSFormula.neg (rsBoxInv (MSFormula.neg ψ.toRS))))) <;> simp))
  | mp _ _ ih₁ ih₂ => exact .mp ih₂ ih₁
  | ug_win _ ih =>
    exact MSProvable.ug (Λ := kb2Logic P) (m := Sum.inl ()) (i := ⟨0, by simp⟩) (singTuple _) ih
  | ug_winInv _ ih =>
    exact MSProvable.ug (Λ := kb2Logic P) (m := Sum.inr ()) (i := ⟨0, by simp⟩) (singTuple _) ih

private theorem conjList_toRS_iff [∀ s, Nonempty (P s)] (s : Sort₂) :
    ∀ L : List (KFFormula P s),
      MSProvable (kb2Logic P)
        ((KFFormula.conjList s L).toRS.iff
          (MSFormula.conjList (Classical.arbitrary (P s)) (L.map KFFormula.toRS)))
  | [] => .pl fun b hb ↦ by
      simp [KFFormula.conjList_nil, KFFormula.topOf_def, KFFormula.botOf_def,
        MSFormula.conjList_nil, MSFormula.topOf_def, hb.iff, hb.imp, hb.neg, hb.and]
  | [_] => .pl fun b hb ↦ by
      simp [KFFormula.conjList_singleton, MSFormula.conjList_singleton, hb.iff]
  | φ :: ψ :: rest =>
      .mp (conjList_toRS_iff s (ψ :: rest)) (.pl fun b hb ↦ by
        simp only [KFFormula.conjList_cons_cons, KFFormula.toRS_and, List.map_cons,
          MSFormula.conjList_cons_cons, hb.iff, hb.imp, hb.and]
        cases b φ.toRS <;> cases b (KFFormula.conjList s (ψ :: rest)).toRS <;>
          cases b (MSFormula.conjList (Classical.arbitrary (P s))
            (ψ.toRS :: List.map KFFormula.toRS rest)) <;> simp)

private theorem conjList_toKF_iff [∀ s, Nonempty (P s)] (s : Sort₂) :
    ∀ L : List (RSFormula P s),
      KFProvable
        ((RSFormula.toKF (MSFormula.conjList (Classical.arbitrary (P s)) L)).iff
          (KFFormula.conjList s (L.map RSFormula.toKF)))
  | [] => kf_pl fun val hn ha ↦ by
      simp [MSFormula.conjList_nil, MSFormula.topOf_def, MSFormula.imp_def,
        KFFormula.conjList_nil, KFFormula.topOf_def, KFFormula.botOf_def, KFFormula.iff_def,
        KFFormula.imp_def, hn, ha]
  | [_] => kf_pl fun val hn ha ↦ by
      simp [MSFormula.conjList_singleton, KFFormula.conjList_singleton, KFFormula.iff_def,
        KFFormula.imp_def, hn, ha]
  | χ₁ :: χ₂ :: rest =>
      KFProvable.mp (kf_pl fun val hn ha ↦ by
        simp only [MSFormula.conjList_cons_cons, RSFormula.toKF_and, List.map_cons,
          KFFormula.conjList_cons_cons, KFFormula.iff_def, KFFormula.imp_def, hn, ha]
        cases val (RSFormula.toKF χ₁) <;>
          cases val (RSFormula.toKF
            (MSFormula.conjList (Classical.arbitrary (P s)) (χ₂ :: rest))) <;>
          cases val (KFFormula.conjList s
            (RSFormula.toKF χ₂ :: List.map RSFormula.toKF rest)) <;> simp)
        (conjList_toKF_iff s (χ₂ :: rest))

/-- Theorem 5(a) (`translation`, repaired): $\Phi \vdash^{\mathbf{KF}} \phi \iff
\rho(\Phi) \vdash^{\mathbf{KB}_2} \rho(\phi)$ for any $\Phi \subseteq Fm(\mathbf{KF})_{s_i}$ in
the repaired system `KFSetProvable`. -/
theorem kfSetProvable_iff_kb2SetProvable [∀ s, Nonempty (P s)] {s : Sort₂}
    (Φ : Set (KFFormula P s)) (φ : KFFormula P s) :
    KFSetProvable Φ φ ↔ MSSetProvable (kb2Logic P) (KFFormula.toRS '' Φ) φ.toRS := by
  constructor
  · rintro ⟨Γ, hΓΦ, hΓ⟩
    refine ⟨Γ.map KFFormula.toRS, ?_, ?_⟩
    · intro χ hχ
      rw [List.mem_map] at hχ
      rcases hχ with ⟨ψ, hψ, rfl⟩
      exact ⟨ψ, hΓΦ ψ hψ, rfl⟩
    · have h1 := kfProvable_toRS_kb2 hΓ
      have h2 := conjList_toRS_iff s Γ
      exact .mp h2 (.mp h1 (.pl fun b hb ↦ by
        simp only [KFFormula.imp_def, KFFormula.toRS_neg, KFFormula.toRS_and, hb.imp, hb.iff,
          hb.neg, hb.and]
        cases b (KFFormula.conjList s Γ).toRS <;>
          cases b (MSFormula.conjList (Classical.arbitrary (P s)) (Γ.map KFFormula.toRS)) <;>
          cases b φ.toRS <;> simp))
  · rintro ⟨L, hLΦ, hL⟩
    have hexists : ∀ L : List (RSFormula P s), (∀ χ ∈ L, χ ∈ KFFormula.toRS '' Φ) →
        ∃ Γ : List (KFFormula P s), Γ.length = L.length ∧ (∀ ψ ∈ Γ, ψ ∈ Φ) ∧
          KFProvable
            ((KFFormula.conjList s Γ).imp (KFFormula.conjList s (L.map RSFormula.toKF))) := by
      intro L
      induction L with
      | nil =>
        intro _
        refine ⟨[], rfl, ?_, ?_⟩
        · intro _ h; exact nomatch h
        · exact kf_pl fun val hn ha ↦ by
            simp [KFFormula.conjList_nil, KFFormula.topOf_def, KFFormula.botOf_def,
              KFFormula.imp_def, hn, ha]
      | cons χ tl ih =>
        intro hmem
        rcases hmem χ (List.mem_cons_self ..) with ⟨ψ, hψΦ, rfl⟩
        obtain ⟨Γ', hlen, hΓ'Φ, hΓ'imp⟩ := ih fun χ' hχ' ↦ hmem χ' (List.mem_cons_of_mem _ hχ')
        have hψimp : KFProvable (ψ.imp (RSFormula.toKF ψ.toRS)) :=
          KFProvable.mp (kf_pl fun val hn ha ↦ by
            simp only [KFFormula.iff_def, KFFormula.imp_def, hn, ha]
            cases val (RSFormula.toKF ψ.toRS) <;> cases val ψ <;> rfl)
            (kfProvable_toRS_toKF_iff ψ)
        refine ⟨ψ :: Γ', by simp [hlen], ?_, ?_⟩
        · intro ψ' hψ'
          rcases List.mem_cons.mp hψ' with rfl | hψ'
          · exact hψΦ
          · exact hΓ'Φ ψ' hψ'
        · cases tl with
          | nil =>
            have hnil : Γ' = [] := List.length_eq_zero_iff.mp hlen
            subst hnil
            simpa [KFFormula.conjList_singleton] using hψimp
          | cons χ₂ rest =>
            cases Γ' with
            | nil => simp at hlen
            | cons ψ₂ rest' =>
              simp only [List.map_cons, KFFormula.conjList_cons_cons] at hΓ'imp ⊢
              exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
                simp only [KFFormula.imp_def, hn, ha]
                cases val (RSFormula.toKF ψ.toRS) <;> cases val ψ <;>
                  cases val (KFFormula.conjList s
                    (RSFormula.toKF χ₂ :: List.map RSFormula.toKF rest)) <;>
                  cases val (KFFormula.conjList s (ψ₂ :: rest')) <;> simp) hψimp) hΓ'imp
    obtain ⟨Γ, _, hΓΦ, hΓimp⟩ := hexists L hLΦ
    refine ⟨Γ, hΓΦ, ?_⟩
    have h1 : KFProvable ((RSFormula.toKF (MSFormula.conjList (Classical.arbitrary (P s)) L)).imp
        (RSFormula.toKF φ.toRS)) := rsProvable_toKF_kf hL
    have h2 := conjList_toKF_iff s L
    have h3 := kfProvable_toRS_toKF_iff φ
    exact KFProvable.mp (KFProvable.mp (KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
      simp only [KFFormula.imp_def, KFFormula.iff_def, hn, ha]
      cases val (RSFormula.toKF (MSFormula.conjList (Classical.arbitrary (P s)) L)) <;>
        cases val (KFFormula.conjList s (L.map RSFormula.toKF)) <;>
        cases val (KFFormula.conjList s Γ) <;>
        cases val (RSFormula.toKF φ.toRS) <;> cases val φ <;> simp) h1) h2) hΓimp) h3

/-- Theorem 6 (`kf_sound`): repaired $\mathbf{KF}$ (`KFSetProvable`) is sound with respect to
$\mathcal{SF}_2$. -/
theorem kf_sound [∀ s, Nonempty (P s)] {s : Sort₂} {Φ : Set (KFFormula P s)}
    {φ : KFFormula P s} (hprov : KFSetProvable Φ φ) :
    KFSemConseq.{u, w} Φ φ := by
  intro M hF w hΦ
  have hkb2 := (kfSetProvable_iff_kb2SetProvable Φ φ).mp hprov
  have hsound := kb_sound ((isBidirectionalMSFrame_compl_iff M.frame).mpr hF) hkb2
  rw [kfSatisfies_iff_compl_rsSatisfies]
  refine hsound M.compl rfl w ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact (kfSatisfies_iff_compl_rsSatisfies M w ψ).mp (hΦ ψ hψ)

/-- Theorem 6 (`kf_strongly_complete`, repaired): repaired $\mathbf{KF}$ (`KFSetProvable`) is
strongly complete with respect to $\mathcal{SF}_2$ at any world universe `max u w`. -/
theorem kf_strongly_complete [∀ s, Nonempty (P s)] {s : Sort₂}
    (Φ : Set (KFFormula P s)) (φ : KFFormula P s)
    (hsem : KFSemConseq.{max u w, w} Φ φ) :
    KFSetProvable Φ φ := by
  rw [kfSetProvable_iff_kb2SetProvable]
  refine (kb2_sound_and_strongly_complete (KFFormula.toRS '' Φ) φ.toRS).mpr ?_
  intro M hF w hΦ
  have hFc : IsBidirectionalMSFrame M.compl.frame :=
    (isBidirectionalMSFrame_compl_iff M.frame).mpr hF
  have hsat := hsem M.compl hFc w fun ψ hψ ↦ by
    rw [kfSatisfies_iff_compl_rsSatisfies, msModel_compl_compl_satisfies]
    exact hΦ ψ.toRS ⟨ψ, hψ, rfl⟩
  rw [kfSatisfies_iff_compl_rsSatisfies, msModel_compl_compl_satisfies] at hsat
  exact hsat

/-- Theorem 6 (repaired): repaired $\mathbf{KF}$ (`KFSetProvable`) is sound and strongly complete
with respect to $\mathcal{SF}_2$ at any world universe `max u w`. -/
theorem kf_sound_and_strongly_complete [∀ s, Nonempty (P s)] {s : Sort₂}
    (Φ : Set (KFFormula P s)) (φ : KFFormula P s) :
    KFSetProvable Φ φ ↔ KFSemConseq.{max u w, w} Φ φ :=
  ⟨kf_sound, kf_strongly_complete Φ φ⟩

end ProofSystemKF

section LiteralFigure2Counterexamples

variable {P : Sort₂ → Type w}

/-- Literal Hilbert-style proof system $\vdash^{\mathbf{KF}_{\mathrm{lit}}} \phi$ as printed in
Figure 2 (`main.tex`, lines 328–347), where $(K_{\boxminus}^1)$ (line 332) and
$(K_{\boxminus^{-1}}^2)$ (line 334) have negated modal consequents
$(\boxminus\neg\phi_1 \to \boxminus\neg\phi_2)$ and
$(\boxminus^{-1}\neg\psi_1 \to \boxminus^{-1}\neg\psi_2)$. -/
inductive KFProvableLiteral : ∀ {s : Sort₂}, KFFormula P s → Prop where
  | prop_taut {s : Sort₂} {φ : KFFormula P s} (h : KFIsPropTaut φ) : KFProvableLiteral φ
  | k_win (φ₁ φ₂ : KFFormula P .s₁) :
      KFProvableLiteral ((KFFormula.win (.and φ₁ (.neg φ₂))).imp
        ((KFFormula.win (.neg φ₁)).imp (KFFormula.win (.neg φ₂))))
  | b_win (φ : KFFormula P .s₁) :
      KFProvableLiteral (φ.imp (.winInv (.win φ)))
  | k_winInv (ψ₁ ψ₂ : KFFormula P .s₂) :
      KFProvableLiteral ((KFFormula.winInv (.and ψ₁ (.neg ψ₂))).imp
        ((KFFormula.winInv (.neg ψ₁)).imp (KFFormula.winInv (.neg ψ₂))))
  | b_winInv (ψ : KFFormula P .s₂) :
      KFProvableLiteral (ψ.imp (.win (.winInv ψ)))
  | mp {s : Sort₂} {φ ψ : KFFormula P s}
      (h₁ : KFProvableLiteral (φ.imp ψ)) (h₂ : KFProvableLiteral φ) : KFProvableLiteral ψ
  | ug_win {φ : KFFormula P .s₁} (h : KFProvableLiteral (.neg φ)) : KFProvableLiteral (.win φ)
  | ug_winInv {ψ : KFFormula P .s₂} (h : KFProvableLiteral (.neg ψ)) :
      KFProvableLiteral (.winInv ψ)

/-- Syntactic derivability $\Phi \vdash^{\mathbf{KF}_{\mathrm{lit}}} \phi$ from premises $\Phi$ in
the literal Figure 2 system `KFProvableLiteral`. -/
def KFSetProvableLiteral [∀ s, Nonempty (P s)] {s : Sort₂} (Φ : Set (KFFormula P s))
    (φ : KFFormula P s) : Prop :=
  ∃ Γ : List (KFFormula P s),
    (∀ ψ ∈ Γ, ψ ∈ Φ) ∧ KFProvableLiteral ((KFFormula.conjList s Γ).imp φ)

/-- Definitional expansion of `KFSetProvableLiteral`. -/
lemma KFSetProvableLiteral_def [∀ s, Nonempty (P s)] {s : Sort₂} (Φ : Set (KFFormula P s))
    (φ : KFFormula P s) :
    KFSetProvableLiteral Φ φ ↔
      ∃ Γ : List (KFFormula P s),
        (∀ ψ ∈ Γ, ψ ∈ Φ) ∧ KFProvableLiteral ((KFFormula.conjList s Γ).imp φ) :=
  Iff.rfl

/-- Every theorem of the literal Figure 2 system `KFProvableLiteral` is derivable in the repaired
system `KFProvable`. -/
theorem kfProvable_of_kfProvableLiteral {s : Sort₂} {φ : KFFormula P s}
    (h : KFProvableLiteral φ) : KFProvable φ := by
  induction h with
  | prop_taut ht => exact .prop_taut ht
  | k_win φ₁ φ₂ =>
      have hstep : KFProvable ((KFFormula.win (.and φ₁ (.neg φ₂))).imp
          (.win (.and (.neg φ₂) (.neg (.neg φ₁))))) :=
        kfProvable_win_antitone (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.imp_def, hn, ha]
          cases val φ₁ <;> cases val φ₂ <;> simp)
      exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.imp_def, hn, ha]
        cases val (φ₁.and φ₂.neg).win <;>
          cases val (φ₂.neg.and φ₁.neg.neg).win <;>
          cases val φ₁.neg.win <;> cases val φ₂.neg.win <;> simp)
        hstep) (KFProvable.k_win (.neg φ₂) (.neg φ₁))
  | b_win φ => exact .b_win φ
  | k_winInv ψ₁ ψ₂ =>
      have hstep : KFProvable ((KFFormula.winInv (.and ψ₁ (.neg ψ₂))).imp
          (.winInv (.and (.neg ψ₂) (.neg (.neg ψ₁))))) :=
        kfProvable_winInv_antitone (kf_pl fun val hn ha ↦ by
          simp only [KFFormula.imp_def, hn, ha]
          cases val ψ₁ <;> cases val ψ₂ <;> simp)
      exact KFProvable.mp (KFProvable.mp (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.imp_def, hn, ha]
        cases val (ψ₁.and ψ₂.neg).winInv <;>
          cases val (ψ₂.neg.and ψ₁.neg.neg).winInv <;>
          cases val ψ₁.neg.winInv <;> cases val ψ₂.neg.winInv <;> simp)
        hstep) (KFProvable.k_winInv (.neg ψ₂) (.neg ψ₁))
  | b_winInv ψ => exact .b_winInv ψ
  | mp _ _ ih₁ ih₂ => exact KFProvable.mp ih₁ ih₂
  | ug_win _ ih => exact .ug_win ih
  | ug_winInv _ ih => exact .ug_winInv ih

/-- Every premise-set derivation in `KFSetProvableLiteral` is a valid derivation in the repaired
system `KFSetProvable`. -/
theorem kfSetProvable_of_kfSetProvableLiteral [∀ s, Nonempty (P s)] {s : Sort₂}
    {Φ : Set (KFFormula P s)} {φ : KFFormula P s} (h : KFSetProvableLiteral Φ φ) :
    KFSetProvable Φ φ := by
  rcases h with ⟨Γ, hΓ, hp⟩
  exact ⟨Γ, hΓ, kfProvable_of_kfProvableLiteral hp⟩

/-- Soundness of the literal Figure 2 system `KFSetProvableLiteral` with respect to
$\mathcal{SF}_2$: the printed axioms $(K_{\boxminus}^1)$ and $(K_{\boxminus^{-1}}^2)$ are
semantically valid on all two-sorted bidirectional models. -/
theorem kfLiteral_sound [∀ s, Nonempty (P s)] {s : Sort₂} {Φ : Set (KFFormula P s)}
    {φ : KFFormula P s} (hprov : KFSetProvableLiteral Φ φ) :
    KFSemConseq.{u, w} Φ φ :=
  kf_sound (kfSetProvable_of_kfSetProvableLiteral hprov)

/-- Positive derivability witness for `KFSetProvableLiteral` over any nonempty variable family
`P : Sort₂ → Type w` with `p : P .s₁`: axiom $(B^1)$ is derivable from the empty premise set in
the literal Figure 2 calculus. -/
theorem kfSetProvableLiteral_witness [∀ s, Nonempty (P s)] (p : P .s₁) :
    KFSetProvableLiteral (∅ : Set (KFFormula P .s₁))
      ((KFFormula.var p).imp (.winInv (.win (.var p)))) := by
  refine ⟨[], ?_, ?_⟩
  · intro _ hmem
    exact nomatch hmem
  · exact KFProvableLiteral.mp (.prop_taut fun val hn ha ↦ by
      simp only [KFFormula.imp_def, hn, ha]
      cases val (KFFormula.conjList .s₁ []) <;> cases val (KFFormula.var p) <;>
        cases val (KFFormula.var p).win.winInv <;> simp)
      (.b_win (.var p))

/-- Syntactic Boolean valuation on `KFFormula P` witnessing incompleteness of the literal Figure 2
system `KFProvableLiteral` over any variable family `P : Sort₂ → Type w`: maps atomic variables to
`true`, maps $\boxminus p$ and $\boxminus^{-1} q$ on atomic variables to `false`, and maps all
compound modal formulas $\boxminus \phi$ and $\boxminus^{-1} \psi$ to `true`. -/
def kfLiteralCounterVal : ∀ {s : Sort₂}, KFFormula P s → Bool
  | _, .var _ => true
  | _, .neg χ => !(kfLiteralCounterVal χ)
  | _, .and χ₁ χ₂ => kfLiteralCounterVal χ₁ && kfLiteralCounterVal χ₂
  | _, .win (.var _) => false
  | _, .win _ => true
  | _, .winInv (.var _) => false
  | _, .winInv _ => true

private lemma kfLiteralCounterVal_imp {s : Sort₂} (φ ψ : KFFormula P s) :
    kfLiteralCounterVal (φ.imp ψ) = (!(kfLiteralCounterVal φ) || kfLiteralCounterVal ψ) := by
  simp [KFFormula.imp_def, kfLiteralCounterVal, Bool.not_and]

/-- Every theorem of the literal Figure 2 system `KFProvableLiteral` over any variable family
`P : Sort₂ → Type w` evaluates to `true` under `kfLiteralCounterVal`. -/
theorem kfLiteralCounterVal_eq_true_of_provable {s : Sort₂}
    {φ : KFFormula P s} (h : KFProvableLiteral φ) :
    kfLiteralCounterVal φ = true := by
  induction h with
  | prop_taut ht =>
      exact ht (fun ψ ↦ kfLiteralCounterVal ψ) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  | k_win φ₁ φ₂ =>
      rw [kfLiteralCounterVal_imp, kfLiteralCounterVal_imp]
      have hcons : kfLiteralCounterVal (.win (.neg φ₂)) = true := rfl
      rw [hcons, Bool.or_true, Bool.or_true]
  | b_win φ =>
      rw [kfLiteralCounterVal_imp]
      have hcons : kfLiteralCounterVal (.winInv (.win φ)) = true := rfl
      rw [hcons, Bool.or_true]
  | k_winInv ψ₁ ψ₂ =>
      rw [kfLiteralCounterVal_imp, kfLiteralCounterVal_imp]
      have hcons : kfLiteralCounterVal (.winInv (.neg ψ₂)) = true := rfl
      rw [hcons, Bool.or_true, Bool.or_true]
  | b_winInv ψ =>
      rw [kfLiteralCounterVal_imp]
      have hcons : kfLiteralCounterVal (.win (.winInv ψ)) = true := rfl
      rw [hcons, Bool.or_true]
  | mp _ _ ih₁ ih₂ =>
      rw [kfLiteralCounterVal_imp, ih₂] at ih₁
      simpa using ih₁
  | @ug_win φ _ ih =>
      cases φ with
      | var _ => simp [kfLiteralCounterVal] at ih
      | neg _ | and _ _ | winInv _ => rfl
  | @ug_winInv ψ _ ih =>
      cases ψ with
      | var _ => simp [kfLiteralCounterVal] at ih
      | neg _ | and _ _ | win _ => rfl

private theorem not_kfSetProvableLiteral_empty_of_val_false [∀ s, Nonempty (P s)] {s : Sort₂}
    {φ : KFFormula P s} (hf : kfLiteralCounterVal φ = false) :
    ¬ KFSetProvableLiteral (∅ : Set (KFFormula P s)) φ := by
  rintro ⟨Γ, hΓ, hprov⟩
  cases Γ with
  | nil =>
      have hval := kfLiteralCounterVal_eq_true_of_provable hprov
      have htop : kfLiteralCounterVal (KFFormula.conjList (P := P) s []) = true := by
        simp only [KFFormula.conjList_nil, KFFormula.topOf_def, KFFormula.botOf_def,
          kfLiteralCounterVal]
        rfl
      rw [kfLiteralCounterVal_imp, htop, hf] at hval
      exact Bool.false_ne_true hval
  | cons ψ _ =>
      exact False.elim (hΓ ψ (List.mem_cons_self ..))

private theorem kfSetProvable_empty_of_kfProvable [∀ s, Nonempty (P s)] {s : Sort₂}
    {φ : KFFormula P s} (h : KFProvable φ) :
    KFSetProvable (∅ : Set (KFFormula P s)) φ := by
  refine ⟨[], ?_, ?_⟩
  · intro _ hmem; exact nomatch hmem
  · exact KFProvable.mp (kf_pl fun val hn ha ↦ by
      simp only [KFFormula.imp_def, hn, ha]
      cases val (KFFormula.conjList s []) <;> cases val φ <;> simp) h

/-- Counterexample to Proposition 5(a) (`needproflattic`, `main.tex` line 388) under the literal
Figure 2 system `KFProvableLiteral` for any variable family `P : Sort₂ → Type w` and any
`p : P .s₁`: for $\phi_1 = p$ and $\phi_2 = \neg\neg p$, $\vdash \phi_1 \to \phi_2$ is derivable
in `KFProvableLiteral`, whereas $\boxminus\phi_2 \to \boxminus\phi_1$ is not derivable in
`KFProvableLiteral`. -/
theorem not_prop5a_literal (p : P .s₁) :
    let φ₁ : KFFormula P .s₁ := .var p
    let φ₂ : KFFormula P .s₁ := .neg (.neg (.var p))
    KFProvableLiteral (φ₁.imp φ₂) ∧
      ¬ KFProvableLiteral ((KFFormula.win φ₂).imp (KFFormula.win φ₁)) := by
  intro φ₁ φ₂
  refine ⟨.prop_taut fun val hn ha ↦ ?_, fun h ↦ ?_⟩
  · simp only [φ₁, φ₂, KFFormula.imp_def, hn, ha]
    cases val (.var p) <;> rfl
  · have hval := kfLiteralCounterVal_eq_true_of_provable h
    exact Bool.false_ne_true hval

/-- Counterexample to Proposition 5(b) (`needproflattic`, `main.tex` line 389) under the literal
Figure 2 system `KFProvableLiteral` for any variable family `P : Sort₂ → Type w` and any
`q : P .s₂`: for $\psi_1 = q$ and $\psi_2 = \neg\neg q$, $\vdash \psi_1 \to \psi_2$ is derivable
in `KFProvableLiteral`, whereas $\boxminus^{-1}\psi_2 \to \boxminus^{-1}\psi_1$ is not derivable
in `KFProvableLiteral`. -/
theorem not_prop5b_literal (q : P .s₂) :
    let ψ₁ : KFFormula P .s₂ := .var q
    let ψ₂ : KFFormula P .s₂ := .neg (.neg (.var q))
    KFProvableLiteral (ψ₁.imp ψ₂) ∧
      ¬ KFProvableLiteral ((KFFormula.winInv ψ₂).imp (KFFormula.winInv ψ₁)) := by
  intro ψ₁ ψ₂
  refine ⟨.prop_taut fun val hn ha ↦ ?_, fun h ↦ ?_⟩
  · simp only [ψ₁, ψ₂, KFFormula.imp_def, hn, ha]
    cases val (.var q) <;> rfl
  · have hval := kfLiteralCounterVal_eq_true_of_provable h
    exact Bool.false_ne_true hval

/-- Counterexample to Theorem 5(a) (`translation`, `main.tex` line 369) under the literal Figure 2
system `KFSetProvableLiteral` for any nonempty variable family `P : Sort₂ → Type w` and any
`p : P .s₁`, `q : P .s₂`: on both sorts $s_2$ and $s_1$, $\rho(\boxminus\neg\neg p \to
\boxminus p)$ and $\rho(\boxminus^{-1}\neg\neg q \to \boxminus^{-1} q)$ are derivable from
$\rho(\emptyset)$ in $\mathbf{KB}_2$, whereas neither formula is derivable from $\emptyset$ in
`KFSetProvableLiteral`. -/
theorem not_thm5a_literal [∀ s, Nonempty (P s)] (p : P .s₁) (q : P .s₂) :
    let χ₂ : KFFormula P .s₂ :=
      (KFFormula.win (.neg (.neg (.var p)))).imp (.win (.var p))
    let χ₁ : KFFormula P .s₁ :=
      (KFFormula.winInv (.neg (.neg (.var q)))).imp (.winInv (.var q))
    (MSSetProvable (kb2Logic P) (KFFormula.toRS '' (∅ : Set (KFFormula P .s₂))) χ₂.toRS ∧
      ¬ KFSetProvableLiteral (∅ : Set (KFFormula P .s₂)) χ₂) ∧
    (MSSetProvable (kb2Logic P) (KFFormula.toRS '' (∅ : Set (KFFormula P .s₁))) χ₁.toRS ∧
      ¬ KFSetProvableLiteral (∅ : Set (KFFormula P .s₁)) χ₁) := by
  intro χ₂ χ₁
  have hχ₂ : KFSetProvable (∅ : Set (KFFormula P .s₂)) χ₂ :=
    kfSetProvable_empty_of_kfProvable
      (kfProvable_win_antitone (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.imp_def, hn, ha]
        cases val (.var p) <;> rfl))
  have hχ₁ : KFSetProvable (∅ : Set (KFFormula P .s₁)) χ₁ :=
    kfSetProvable_empty_of_kfProvable
      (kfProvable_winInv_antitone (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.imp_def, hn, ha]
        cases val (.var q) <;> rfl))
  exact ⟨⟨(kfSetProvable_iff_kb2SetProvable _ _).mp hχ₂,
      not_kfSetProvableLiteral_empty_of_val_false rfl⟩,
    ⟨(kfSetProvable_iff_kb2SetProvable _ _).mp hχ₁,
      not_kfSetProvableLiteral_empty_of_val_false rfl⟩⟩

/-- Counterexample to strong completeness in Theorem 6 (`main.tex` line 407) under the literal
Figure 2 system `KFSetProvableLiteral` for any nonempty variable family `P : Sort₂ → Type w` and
any `p : P .s₁`, `q : P .s₂`: $\boxminus\neg\neg p \to \boxminus p$ and
$\boxminus^{-1}\neg\neg q \to \boxminus^{-1} q$ are valid across all two-sorted bidirectional
models in $\mathcal{SF}_2$, yet neither is derivable from $\emptyset$ in
`KFSetProvableLiteral`. -/
theorem not_thm6_completeness_literal [∀ s, Nonempty (P s)] (p : P .s₁) (q : P .s₂) :
    let χ₂ : KFFormula P .s₂ :=
      (KFFormula.win (.neg (.neg (.var p)))).imp (.win (.var p))
    let χ₁ : KFFormula P .s₁ :=
      (KFFormula.winInv (.neg (.neg (.var q)))).imp (.winInv (.var q))
    (KFSemConseq.{u, w} (∅ : Set (KFFormula P .s₂)) χ₂ ∧
      ¬ KFSetProvableLiteral (∅ : Set (KFFormula P .s₂)) χ₂) ∧
    (KFSemConseq.{u, w} (∅ : Set (KFFormula P .s₁)) χ₁ ∧
      ¬ KFSetProvableLiteral (∅ : Set (KFFormula P .s₁)) χ₁) := by
  intro χ₂ χ₁
  have hχ₂ : KFSetProvable (∅ : Set (KFFormula P .s₂)) χ₂ :=
    kfSetProvable_empty_of_kfProvable
      (kfProvable_win_antitone (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.imp_def, hn, ha]
        cases val (.var p) <;> rfl))
  have hχ₁ : KFSetProvable (∅ : Set (KFFormula P .s₁)) χ₁ :=
    kfSetProvable_empty_of_kfProvable
      (kfProvable_winInv_antitone (kf_pl fun val hn ha ↦ by
        simp only [KFFormula.imp_def, hn, ha]
        cases val (.var q) <;> rfl))
  exact ⟨⟨kf_sound hχ₂, not_kfSetProvableLiteral_empty_of_val_false rfl⟩,
    ⟨kf_sound hχ₁, not_kfSetProvableLiteral_empty_of_val_false rfl⟩⟩

end LiteralFigure2Counterexamples

end Papers.arxiv_2309_04115
