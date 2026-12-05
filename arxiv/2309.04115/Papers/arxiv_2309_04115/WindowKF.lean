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

public import Papers.arxiv_2309_04115.BidirectionalKB

/-!
# Two-Sorted Window Modal Logic $\mathbf{KF}$: Semantics, Translation, and Formal Concepts

This module formalizes the syntax, window semantics, translation $\rho : Fm(\mathbf{KF}) \to
Fm(\mathbf{RS})$, semantic equivalence (Theorem 5(b)–(c)), truth-set identities (Proposition 6),
and formal-concept formula pairs $Fm_{FC}$ (Definition 9) from Subsection 2.2 of Howlader and Liau
(*Two-sorted Modal Logic for Formal and Rough Concepts*, `arXiv:2309.04115` v1, lines 312–434).
The Hilbert-style proof system $\mathbf{KF}$ (Figure 2), syntactic translation Theorem 5(a),
antitonicity (Proposition 5), and strong completeness (Theorem 6) are formalized in
`Papers.arxiv_2309_04115.WindowKFCompleteness`.

## Main declarations

- `KFFormula`: two-sorted window modal formulas $Fm(\mathbf{KF}) = \{Fm(\mathbf{KF})_{s_1},
  Fm(\mathbf{KF})_{s_2}\}$.
- `KFSatisfies`, `kfTruthSet`, `KFSemConseq`, `KFValidOnFrame`, `KFValidOnSF2`: Definition 8.
- `KFFormula.toRS`, `RSFormula.toKF`, `MSModel.compl`, `kfSatisfies_iff_compl_rsSatisfies`,
  `kfValidOnSF2_iff_rsValidOnSF2`: translation $\rho$ and Theorem 5(b)–(c).
- `kfTruthSet_win_eq`, `kfTruthSet_winInv_eq`: Proposition 6.
- `fmFCExt`, `fmFCInt`, `fmFC`, `fmFCToFormalConcept`: Definition 9.
- `kfSatisfies_and_validOnFrame_nontrivial_witness`: unconditional finite non-degeneracy witness
  for `KFSatisfies` and `KFValidOnFrame` on a proper nonempty `Fin 2 × Fin 2` context.

## Source correspondence

- `main.tex` (Subsection 2.2, lines 312–385 and 414–434):
  Definition 8, Theorem 5(b)–(c), Proposition 6, and Definition 9.

## Formalization notes

All results in this module are proved under standard Lean axioms. In Definition 9(b)
(`main.tex`, line 429, `arXiv:2309.04115v1`), the display prints
$\phi \in Fm_{PC_{ext}}, \psi \in Fm_{PC_{int}}$ where Definition 9(a) (line 426) defines
$Fm_{FC_{ext}}, Fm_{FC_{int}}$ for $\mathbf{KF}$-formulas; `fmFC` uses `fmFCExt` and `fmFCInt`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u w

/-- Formulas $Fm(\mathbf{KF}) = \{Fm(\mathbf{KF})_{s_1}, Fm(\mathbf{KF})_{s_2}\}$ over the
window signature $(\{s_1, s_2\}, \{\boxminus, \boxminus^{-1}\})$. -/
inductive KFFormula (P : Sort₂ → Type w) : Sort₂ → Type w where
  | var {s : Sort₂} (p : P s) : KFFormula P s
  | neg {s : Sort₂} (φ : KFFormula P s) : KFFormula P s
  | and {s : Sort₂} (φ ψ : KFFormula P s) : KFFormula P s
  | win (φ : KFFormula P .s₁) : KFFormula P .s₂
  | winInv (ψ : KFFormula P .s₂) : KFFormula P .s₁

namespace KFFormula

variable {P : Sort₂ → Type w}

/-- Propositional falsum $\bot_s$ of sort $s$. -/
noncomputable def botOf (s : Sort₂) [Nonempty (P s)] : KFFormula P s :=
  let p := Classical.arbitrary (P s)
  .and (.var p) (.neg (.var p))

/-- Propositional verum $\top_s$ of sort $s$. -/
noncomputable def topOf (s : Sort₂) [Nonempty (P s)] : KFFormula P s :=
  .neg (botOf s)

/-- Propositional disjunction $\phi \vee \psi$. -/
def or {s : Sort₂} (φ ψ : KFFormula P s) : KFFormula P s :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Material implication $\phi \to \psi$. -/
def imp {s : Sort₂} (φ ψ : KFFormula P s) : KFFormula P s :=
  .neg (.and φ (.neg ψ))

/-- Material biconditional $\phi \leftrightarrow \psi$. -/
def iff {s : Sort₂} (φ ψ : KFFormula P s) : KFFormula P s :=
  .and (imp φ ψ) (imp ψ φ)

/-- Finite conjunction of a list of $\mathbf{KF}$-formulas of sort $s$. -/
noncomputable def conjList [∀ s, Nonempty (P s)] (s : Sort₂) :
    List (KFFormula P s) → KFFormula P s
  | [] => topOf s
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (conjList s (ψ :: rest))

/-- Uniform substitution of propositional variables in `KFFormula`. -/
def subst (θ : ∀ s : Sort₂, P s → KFFormula P s) : ∀ {s : Sort₂}, KFFormula P s → KFFormula P s
  | s, .var p => θ s p
  | _, .neg φ => .neg (subst θ φ)
  | _, .and φ ψ => .and (subst θ φ) (subst θ ψ)
  | _, .win φ => .win (subst θ φ)
  | _, .winInv ψ => .winInv (subst θ ψ)

/-- Definitional expansion of propositional falsum. -/
lemma botOf_def (s : Sort₂) [Nonempty (P s)] :
    botOf (P := P) s =
      let p := Classical.arbitrary (P s)
      .and (.var p) (.neg (.var p)) := rfl

/-- Definitional expansion of propositional verum. -/
lemma topOf_def (s : Sort₂) [Nonempty (P s)] :
    topOf (P := P) s = .neg (botOf s) := rfl

/-- Definitional expansion of propositional disjunction. -/
lemma or_def {s : Sort₂} (φ ψ : KFFormula P s) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Definitional expansion of material implication. -/
lemma imp_def {s : Sort₂} (φ ψ : KFFormula P s) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Definitional expansion of material biconditional. -/
lemma iff_def {s : Sort₂} (φ ψ : KFFormula P s) :
    φ.iff ψ = .and (imp φ ψ) (imp ψ φ) := rfl

/-- Definitional equation for `conjList` on the empty list. -/
lemma conjList_nil [∀ s, Nonempty (P s)] (s : Sort₂) :
    conjList (P := P) s [] = topOf s := rfl

/-- Definitional equation for `conjList` on a singleton list. -/
lemma conjList_singleton [∀ s, Nonempty (P s)] (s : Sort₂) (φ : KFFormula P s) :
    conjList s [φ] = φ := rfl

/-- Definitional equation for `conjList` on a list of length at least two. -/
lemma conjList_cons_cons [∀ s, Nonempty (P s)] (s : Sort₂) (φ ψ : KFFormula P s)
    (rest : List (KFFormula P s)) :
    conjList s (φ :: ψ :: rest) = .and φ (conjList s (ψ :: rest)) := rfl

/-- Substitution equation for variable formulas. -/
@[simp]
lemma subst_var (θ : ∀ s : Sort₂, P s → KFFormula P s) {s : Sort₂} (p : P s) :
    (KFFormula.var p).subst θ = θ s p := rfl

/-- Substitution equation for negated formulas. -/
@[simp]
lemma subst_neg (θ : ∀ s : Sort₂, P s → KFFormula P s) {s : Sort₂} (φ : KFFormula P s) :
    φ.neg.subst θ = (φ.subst θ).neg := rfl

/-- Substitution equation for conjunctions. -/
@[simp]
lemma subst_and (θ : ∀ s : Sort₂, P s → KFFormula P s) {s : Sort₂} (φ ψ : KFFormula P s) :
    (φ.and ψ).subst θ = (φ.subst θ).and (ψ.subst θ) := rfl

/-- Substitution equation for $\boxminus \phi$. -/
@[simp]
lemma subst_win (θ : ∀ s : Sort₂, P s → KFFormula P s) (φ : KFFormula P .s₁) :
    (KFFormula.win φ).subst θ = .win (φ.subst θ) := rfl

/-- Substitution equation for $\boxminus^{-1} \psi$. -/
@[simp]
lemma subst_winInv (θ : ∀ s : Sort₂, P s → KFFormula P s) (ψ : KFFormula P .s₂) :
    (KFFormula.winInv ψ).subst θ = .winInv (ψ.subst θ) := rfl

end KFFormula

section WindowSemantics

variable {P : Sort₂ → Type w}

/-- Definition 8 (`windosatis`): window satisfaction $\mathfrak{M}, w \models_s \phi$ over a
two-sorted relational model `M : MSModel rsSig P`. -/
def KFSatisfies (M : MSModel.{0, 0, w, u} rsSig P) :
    ∀ {s : Sort₂}, M.frame.W s → KFFormula P s → Prop
  | s, w, .var p => w ∈ M.val s p
  | _, w, .neg φ => ¬ KFSatisfies M w φ
  | _, w, .and φ ψ => KFSatisfies M w φ ∧ KFSatisfies M w ψ
  | _, w, .win φ =>
      ∀ w' : M.frame.W .s₁, KFSatisfies M w' φ → (w, singTuple w') ∈ M.frame.rel (Sum.inl ())
  | _, w, .winInv ψ =>
      ∀ w' : M.frame.W .s₂, KFSatisfies M w' ψ → (w, singTuple w') ∈ M.frame.rel (Sum.inr ())

@[simp]
theorem kfSatisfies_var (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (w : M.frame.W s)
    (p : P s) : KFSatisfies M w (.var p) ↔ w ∈ M.val s p :=
  Iff.rfl

@[simp]
theorem kfSatisfies_neg (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (w : M.frame.W s)
    (φ : KFFormula P s) : KFSatisfies M w (.neg φ) ↔ ¬ KFSatisfies M w φ :=
  Iff.rfl

@[simp]
theorem kfSatisfies_and (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (w : M.frame.W s)
    (φ ψ : KFFormula P s) :
    KFSatisfies M w (.and φ ψ) ↔ KFSatisfies M w φ ∧ KFSatisfies M w ψ :=
  Iff.rfl

@[simp]
theorem kfSatisfies_or (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (w : M.frame.W s)
    (φ ψ : KFFormula P s) :
    KFSatisfies M w (φ.or ψ) ↔ KFSatisfies M w φ ∨ KFSatisfies M w ψ := by
  simp only [KFFormula.or, kfSatisfies_neg, kfSatisfies_and]
  tauto

@[simp]
theorem kfSatisfies_imp (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (w : M.frame.W s)
    (φ ψ : KFFormula P s) :
    KFSatisfies M w (φ.imp ψ) ↔ (KFSatisfies M w φ → KFSatisfies M w ψ) := by
  simp only [KFFormula.imp, kfSatisfies_neg, kfSatisfies_and]
  tauto

@[simp]
theorem kfSatisfies_iff (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (w : M.frame.W s)
    (φ ψ : KFFormula P s) :
    KFSatisfies M w (φ.iff ψ) ↔ (KFSatisfies M w φ ↔ KFSatisfies M w ψ) := by
  simp only [KFFormula.iff, kfSatisfies_and, kfSatisfies_imp]
  tauto

@[simp]
theorem kfSatisfies_win (M : MSModel.{0, 0, w, u} rsSig P) (w : M.frame.W .s₂)
    (φ : KFFormula P .s₁) :
    KFSatisfies M w (.win φ) ↔
      ∀ w' : M.frame.W .s₁, KFSatisfies M w' φ → (w, singTuple w') ∈ M.frame.rel (Sum.inl ()) :=
  Iff.rfl

@[simp]
theorem kfSatisfies_winInv (M : MSModel.{0, 0, w, u} rsSig P) (w : M.frame.W .s₁)
    (ψ : KFFormula P .s₂) :
    KFSatisfies M w (.winInv ψ) ↔
      ∀ w' : M.frame.W .s₂, KFSatisfies M w' ψ → (w, singTuple w') ∈ M.frame.rel (Sum.inr ()) :=
  Iff.rfl

/-- Truth set $[[\phi]]_{\mathfrak{M}} := \{w \in W_s \mid \mathfrak{M}, w \models_s \phi\}$. -/
def kfTruthSet (M : MSModel.{0, 0, w, u} rsSig P) {s : Sort₂} (φ : KFFormula P s) :
    Set (M.frame.W s) :=
  {w | KFSatisfies M w φ}

/-- Local semantic consequence $\Phi \models^{\mathbf{KF}} \phi$ over bidirectional models. -/
def KFSemConseq {s : Sort₂} (Φ : Set (KFFormula P s)) (φ : KFFormula P s) : Prop :=
  ∀ (M : MSModel.{0, 0, w, u} rsSig P), IsBidirectionalMSFrame M.frame →
    ∀ w : M.frame.W s, (∀ ψ ∈ Φ, KFSatisfies M w ψ) → KFSatisfies M w φ

/-- Frame validity $\models^{\mathfrak{F}}_s \phi$ for $\mathbf{KF}$-formulas. -/
def KFValidOnFrame (F : MSFrame.{0, 0, u} rsSig) {s : Sort₂} (φ : KFFormula P s) : Prop :=
  ∀ (v : MSValuation rsSig P F) (w : F.W s), KFSatisfies ⟨F, v⟩ w φ

/-- Validity in the class $\mathcal{SF}_2$ of all two-sorted bidirectional frames. -/
def KFValidOnSF2 {s : Sort₂} (φ : KFFormula P s) : Prop :=
  ∀ (M : MSModel.{0, 0, w, u} rsSig P), IsBidirectionalMSFrame M.frame →
    ∀ w : M.frame.W s, KFSatisfies M w φ

end WindowSemantics

section Translations

variable {P : Sort₂ → Type w}

/-- Translation $\rho = \{\rho_1, \rho_2\} : Fm(\mathbf{KF}) \to Fm(\mathbf{RS})$
(lines 351–358). -/
def KFFormula.toRS : ∀ {s : Sort₂}, KFFormula P s → RSFormula P s
  | _, .var p => .var p
  | _, .neg φ => .neg φ.toRS
  | _, .and φ ψ => .and φ.toRS ψ.toRS
  | _, .win φ => rsBox φ.toRS.neg
  | _, .winInv ψ => rsBoxInv ψ.toRS.neg

/-- Inverse translation $\tau : Fm(\mathbf{RS}) \to Fm(\mathbf{KF})$ mapping $\square \chi$ to
$\boxminus \neg \tau(\chi)$ and $\square^{-1} \chi$ to $\boxminus^{-1} \neg \tau(\chi)$. -/
def RSFormula.toKF : ∀ {s : Sort₂}, RSFormula P s → KFFormula P s
  | _, .var p => .var p
  | _, .neg χ => .neg (RSFormula.toKF χ)
  | _, .and χ₁ χ₂ => .and (RSFormula.toKF χ₁) (RSFormula.toKF χ₂)
  | _, .box (Sum.inl ()) us => .win (.neg (RSFormula.toKF (us ⟨0, by simp⟩)))
  | _, .box (Sum.inr ()) us => .winInv (.neg (RSFormula.toKF (us ⟨0, by simp⟩)))
  | _, .dia (Sum.inl ()) us => .neg (.win (.neg (.neg (RSFormula.toKF (us ⟨0, by simp⟩)))))
  | _, .dia (Sum.inr ()) us => .neg (.winInv (.neg (.neg (RSFormula.toKF (us ⟨0, by simp⟩)))))

/-- Translation equation for variable formulas. -/
@[simp]
lemma KFFormula.toRS_var {s : Sort₂} (p : P s) :
    (KFFormula.var p).toRS = .var p := rfl

/-- Translation equation for negated formulas. -/
@[simp]
lemma KFFormula.toRS_neg {s : Sort₂} (φ : KFFormula P s) :
    φ.neg.toRS = φ.toRS.neg := rfl

/-- Translation equation for conjunctions. -/
@[simp]
lemma KFFormula.toRS_and {s : Sort₂} (φ ψ : KFFormula P s) :
    (φ.and ψ).toRS = φ.toRS.and ψ.toRS := rfl

/-- Translation equation for $\boxminus \phi$. -/
@[simp]
lemma KFFormula.toRS_win (φ : KFFormula P .s₁) :
    (KFFormula.win φ).toRS = rsBox φ.toRS.neg := rfl

/-- Translation equation for $\boxminus^{-1} \psi$. -/
@[simp]
lemma KFFormula.toRS_winInv (ψ : KFFormula P .s₂) :
    (KFFormula.winInv ψ).toRS = rsBoxInv ψ.toRS.neg := rfl

/-- Inverse translation equation for variable formulas. -/
@[simp]
lemma RSFormula.toKF_var {s : Sort₂} (p : P s) :
    RSFormula.toKF (.var p) = .var p := rfl

/-- Inverse translation equation for negated formulas. -/
@[simp]
lemma RSFormula.toKF_neg {s : Sort₂} (χ : RSFormula P s) :
    RSFormula.toKF χ.neg = (RSFormula.toKF χ).neg := rfl

/-- Inverse translation equation for conjunctions. -/
@[simp]
lemma RSFormula.toKF_and {s : Sort₂} (χ₁ χ₂ : RSFormula P s) :
    RSFormula.toKF (χ₁.and χ₂) = (RSFormula.toKF χ₁).and (RSFormula.toKF χ₂) := rfl

/-- Inverse translation equation for forward necessity $\square \chi$. -/
@[simp]
lemma RSFormula.toKF_box_inl
    (us : ∀ i : Fin (rsSig.inArity (Sum.inl ())).length,
      RSFormula P ((rsSig.inArity (Sum.inl ()))[i])) :
    RSFormula.toKF (.box (Sum.inl ()) us) = .win (.neg (RSFormula.toKF (us ⟨0, by simp⟩))) := rfl

/-- Inverse translation equation for converse necessity $\square^{-1} \chi$. -/
@[simp]
lemma RSFormula.toKF_box_inr
    (us : ∀ i : Fin (rsSig.inArity (Sum.inr ())).length,
      RSFormula P ((rsSig.inArity (Sum.inr ()))[i])) :
    RSFormula.toKF (.box (Sum.inr ()) us) = .winInv (.neg (RSFormula.toKF (us ⟨0, by simp⟩))) := rfl

/-- Inverse translation equation for forward possibility $\lozenge \chi$. -/
@[simp]
lemma RSFormula.toKF_dia_inl
    (us : ∀ i : Fin (rsSig.inArity (Sum.inl ())).length,
      RSFormula P ((rsSig.inArity (Sum.inl ()))[i])) :
    RSFormula.toKF (.dia (Sum.inl ()) us) =
      .neg (.win (.neg (.neg (RSFormula.toKF (us ⟨0, by simp⟩))))) := rfl

/-- Inverse translation equation for converse possibility $\lozenge^{-1} \chi$. -/
@[simp]
lemma RSFormula.toKF_dia_inr
    (us : ∀ i : Fin (rsSig.inArity (Sum.inr ())).length,
      RSFormula P ((rsSig.inArity (Sum.inr ()))[i])) :
    RSFormula.toKF (.dia (Sum.inr ()) us) =
      .neg (.winInv (.neg (.neg (RSFormula.toKF (us ⟨0, by simp⟩))))) := rfl

theorem KFFormula.toRS_injective : ∀ {s : Sort₂} {φ ψ : KFFormula P s},
    φ.toRS = ψ.toRS → φ = ψ
  | _, .var p, .var q, h => by
      injection h with _ hp
      exact congrArg KFFormula.var hp
  | _, .neg φ, .neg ψ, h => by
      injection h with _ h'
      exact congrArg KFFormula.neg (toRS_injective h')
  | _, .and φ₁ φ₂, .and ψ₁ ψ₂, h => by
      injection h with _ h₁ h₂
      exact congrArg₂ KFFormula.and (toRS_injective h₁) (toRS_injective h₂)
  | _, .win φ, .win ψ, h => by
      simp only [KFFormula.toRS, biBox_def] at h
      injection h with _ h'
      have h0 : (singTuple φ.toRS.neg) ⟨0, by simp⟩ = (singTuple ψ.toRS.neg) ⟨0, by simp⟩ :=
        congrFun h' ⟨0, by simp⟩
      injection h0 with _ h1
      exact congrArg KFFormula.win (toRS_injective h1)
  | _, .winInv φ, .winInv ψ, h => by
      simp only [KFFormula.toRS, biBoxInv_def] at h
      injection h with _ h'
      have h0 : (singTuple φ.toRS.neg) ⟨0, by simp⟩ = (singTuple ψ.toRS.neg) ⟨0, by simp⟩ :=
        congrFun h' ⟨0, by simp⟩
      injection h0 with _ h1
      exact congrArg KFFormula.winInv (toRS_injective h1)

/-- Complemented two-sorted model $\mathfrak{M}^c := (W_1, W_2, I^c, (I^{-1})^c, v)$ obtained by
negating the accessibility relations while keeping the valuation $v$ unchanged. -/
abbrev MSModel.compl (M : MSModel.{0, 0, w, u} rsSig P) : MSModel.{0, 0, w, u} rsSig P where
  frame :=
    { W := M.frame.W
      nonempty := M.frame.nonempty
      rel := fun m ↦ (M.frame.rel m)ᶜ }
  val := M.val

theorem isBidirectionalMSFrame_compl_iff (F : MSFrame.{0, 0, u} rsSig) :
    IsBidirectionalMSFrame
      { W := F.W
        nonempty := F.nonempty
        rel := fun m ↦ (F.rel m)ᶜ } ↔ IsBidirectionalMSFrame F := by
  constructor
  · intro h () w₁ w₂
    have h' := h () w₁ w₂
    simp only [Set.mem_compl_iff] at h'
    tauto
  · intro h () w₁ w₂
    simp only [Set.mem_compl_iff]
    exact not_iff_not.mpr (h () w₁ w₂)

theorem msModel_compl_compl (M : MSModel.{0, 0, w, u} rsSig P) : M.compl.compl = M := by
  cases M with
  | mk frame val =>
    cases frame with
    | mk W ne rel =>
      dsimp [MSModel.compl]
      congr 2
      funext m
      exact compl_compl (rel m)

theorem msModel_compl_compl_satisfies (M : MSModel.{0, 0, w, u} rsSig P)
    {s : rsSig.S} (w : M.frame.W s) (χ : MSFormula rsSig P s) :
    M.compl.compl.Satisfies w χ ↔ M.Satisfies w χ := by
  induction χ with
  | var _ => rfl
  | neg _ ih => exact not_iff_not.mpr (ih w)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | box _ _ ih =>
    simp only [MSModel.satisfies_box, MSModel.compl, compl_compl]
    exact forall₂_congr fun vs _ ↦ exists_congr fun i ↦ ih i (vs i)
  | dia _ _ ih =>
    simp only [MSModel.satisfies_dia, MSModel.compl, compl_compl]
    exact exists_congr fun vs ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ih i (vs i)

/-- Theorem 5(b) (`translation`): $\mathfrak{M}, w \models_{s_i} \phi \iff
\mathfrak{M}^c, w \models_{s_i} \rho(\phi)$ for all $i = 1, 2$. -/
theorem kfSatisfies_iff_compl_rsSatisfies (M : MSModel.{0, 0, w, u} rsSig P) :
    ∀ {s : Sort₂} (w : M.frame.W s) (φ : KFFormula P s),
      KFSatisfies M w φ ↔ M.compl.Satisfies w φ.toRS
  | _, w, .var p => Iff.rfl
  | _, w, .neg φ => not_iff_not.mpr (kfSatisfies_iff_compl_rsSatisfies M w φ)
  | _, w, .and φ ψ =>
      and_congr (kfSatisfies_iff_compl_rsSatisfies M w φ)
        (kfSatisfies_iff_compl_rsSatisfies M w ψ)
  | _, w₂, .win φ => by
      rw [kfSatisfies_win, KFFormula.toRS, rsBox, satisfies_biBox (M := M.compl)]
      constructor
      · intro h w₁ hnrel hsat
        exact hnrel (h w₁ ((kfSatisfies_iff_compl_rsSatisfies M w₁ φ).mpr hsat))
      · intro h w₁ hsat
        by_contra hnrel
        exact h w₁ hnrel ((kfSatisfies_iff_compl_rsSatisfies M w₁ φ).mp hsat)
  | _, w₁, .winInv ψ => by
      rw [kfSatisfies_winInv, KFFormula.toRS, rsBoxInv, satisfies_biBoxInv (M := M.compl)]
      constructor
      · intro h w₂ hnrel hsat
        exact hnrel (h w₂ ((kfSatisfies_iff_compl_rsSatisfies M w₂ ψ).mpr hsat))
      · intro h w₂ hsat
        by_contra hnrel
        exact h w₂ hnrel ((kfSatisfies_iff_compl_rsSatisfies M w₂ ψ).mp hsat)

/-- Theorem 5(c) (`translation`): $\phi$ is valid in $\mathcal{SF}_2$ if and only if $\rho(\phi)$
is valid in $\mathcal{SF}_2$. -/
theorem kfValidOnSF2_iff_rsValidOnSF2 {s : Sort₂} (φ : KFFormula P s) :
    KFValidOnSF2.{u, w} φ ↔
      ValidOnClass (fun M : MSModel.{0, 0, w, u} rsSig P ↦ IsBidirectionalMSFrame M.frame)
        φ.toRS := by
  constructor
  · intro h M hF w _
    have hFc : IsBidirectionalMSFrame M.compl.frame :=
      (isBidirectionalMSFrame_compl_iff M.frame).mpr hF
    have hsat := h M.compl hFc w
    rw [kfSatisfies_iff_compl_rsSatisfies M.compl, msModel_compl_compl_satisfies] at hsat
    exact hsat
  · intro h M hF w
    rw [kfSatisfies_iff_compl_rsSatisfies]
    exact h M.compl ((isBidirectionalMSFrame_compl_iff M.frame).mpr hF) w fun _ hf ↦ False.elim hf

end Translations

section Proposition6AndDef9

variable {G M : Type u} [Nonempty G] [Nonempty M] {P : Sort₂ → Type w}

/-- Proposition 6(i): $[[\boxminus \phi]]_{\mathfrak{M}} = [[\phi]]^+$ in any model
$\mathfrak{M}$ based on a formal context $(G, M, I)$. -/
theorem kfTruthSet_win_eq (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    (φ : KFFormula P .s₁) :
    kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) (.win φ) =
      polarPos I (kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) φ) := by
  ext m
  simp only [kfTruthSet, kfSatisfies_win, Set.mem_ofPred_eq, polarPos_def, SetRel.mem_inv]
  rfl

/-- Proposition 6(ii): $[[\boxminus^{-1} \psi]]_{\mathfrak{M}} = [[\psi]]^-$ in any model
$\mathfrak{M}$ based on a formal context $(G, M, I)$. -/
theorem kfTruthSet_winInv_eq (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    (ψ : KFFormula P .s₂) :
    kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) (.winInv ψ) =
      polarNeg I (kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) ψ) := by
  ext g
  simp only [kfTruthSet, kfSatisfies_winInv, Set.mem_ofPred_eq, polarNeg_def, SetRel.inv_inv]
  rfl

/-- Definition 9(a), first part:
$Fm_{FC_{ext}} := \{\phi \in Fm(\mathbf{KF})_{s_1} \mid \models^{\mathfrak{C}}_{s_1}
\boxminus^{-1}\boxminus\phi \leftrightarrow \phi\}$. -/
def fmFCExt (I : SetRel G M) : Set (KFFormula P .s₁) :=
  {φ | KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((KFFormula.winInv (.win φ)).iff φ)}

/-- Membership characterization for `fmFCExt`. -/
lemma mem_fmFCExt_iff (I : SetRel G M) (φ : KFFormula P .s₁) :
    φ ∈ fmFCExt I ↔
      KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame
        ((KFFormula.winInv (.win φ)).iff φ) :=
  Iff.rfl

/-- Definition 9(a), second part:
$Fm_{FC_{int}} := \{\psi \in Fm(\mathbf{KF})_{s_2} \mid \models^{\mathfrak{C}}_{s_2}
\boxminus\boxminus^{-1}\psi \leftrightarrow \psi\}$. -/
def fmFCInt (I : SetRel G M) : Set (KFFormula P .s₂) :=
  {ψ | KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((KFFormula.win (.winInv ψ)).iff ψ)}

/-- Membership characterization for `fmFCInt`. -/
lemma mem_fmFCInt_iff (I : SetRel G M) (ψ : KFFormula P .s₂) :
    ψ ∈ fmFCInt I ↔
      KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame
        ((KFFormula.win (.winInv ψ)).iff ψ) :=
  Iff.rfl

/-- Definition 9(b) (with the typographical slip $Fm_{PC_{ext}}, Fm_{PC_{int}}$ on `main.tex`
line 429 corrected to $Fm_{FC_{ext}}, Fm_{FC_{int}}$ from line 426):
$Fm_{FC} := \{(\phi, \psi) \mid \phi \in Fm_{FC_{ext}}, \psi \in Fm_{FC_{int}},
\models^{\mathfrak{C}}_{s_1} \phi \leftrightarrow \boxminus^{-1}\psi,
\models^{\mathfrak{C}}_{s_2} \boxminus\phi \leftrightarrow \psi\}$. -/
def fmFC (I : SetRel G M) : Set (KFFormula P .s₁ × KFFormula P .s₂) :=
  {p | p.1 ∈ fmFCExt I ∧ p.2 ∈ fmFCInt I ∧
    KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (p.1.iff (.winInv p.2)) ∧
    KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((KFFormula.win p.1).iff p.2)}

/-- Membership characterization for `fmFC`. -/
lemma mem_fmFC_iff (I : SetRel G M) (p : KFFormula P .s₁ × KFFormula P .s₂) :
    p ∈ fmFC I ↔ p.1 ∈ fmFCExt I ∧ p.2 ∈ fmFCInt I ∧
      KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (p.1.iff (.winInv p.2)) ∧
      KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((KFFormula.win p.1).iff p.2) :=
  Iff.rfl

/-- Every pair $(\phi, \psi) \in Fm_{FC}$ yields a formal concept
$([[\phi]]_{\mathfrak{M}}, [[\psi]]_{\mathfrak{M}}) \in \mathcal{FC}$ in any valuation. -/
def fmFCToFormalConcept (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    {φ : KFFormula P .s₁} {ψ : KFFormula P .s₂} (hp : (φ, ψ) ∈ fmFC I) :
    FormalConcept I where
  extent := kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) φ
  intent := kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) ψ
  upperPolar_extent := by
    rcases hp with ⟨_, _, _, h2⟩
    refine (kfTruthSet_win_eq I v φ).symm.trans ?_
    ext m
    exact (kfSatisfies_iff _ m _ _).mp (h2 v m)
  lowerPolar_intent := by
    rcases hp with ⟨_, _, h1, _⟩
    refine (kfTruthSet_winInv_eq I v ψ).symm.trans ?_
    ext g
    exact ((kfSatisfies_iff _ g _ _).mp (h1 v g)).symm

end Proposition6AndDef9

/-- Unconditional finite non-degeneracy witness for `KFSatisfies` and `KFValidOnFrame` on the
proper nonempty context $I = \{(g, m) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \mid
g = 0 \lor m = 0\}$ over any variable family `P : Sort₂ → Type w` with `p : P .s₁`: axiom
$(B^1)$ is frame-valid while `p` is not, and under the valuation sending every $s_1$-variable to
`{1}` the window formula $\boxminus p$ holds at $0$ and fails at $1$. -/
theorem kfSatisfies_and_validOnFrame_nontrivial_witness {P : Sort₂ → Type w} (p : P .s₁) :
    let I : SetRel (Fin 2) (Fin 2) := {q : Fin 2 × Fin 2 | q.1 = 0 ∨ q.2 = 0}
    let F := (contextToBidirectionalFrame I).toMSFrame
    let v : MSValuation rsSig P F := fun s _ ↦
      match s with
      | .s₁ => ({1} : Set (Fin 2))
      | .s₂ => ({0} : Set (Fin 2))
    let M₀ : MSModel.{0, 0, w, 0} rsSig P := ⟨F, v⟩
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
      KFValidOnFrame F ((KFFormula.var p).imp (.winInv (.win (.var p)))) ∧
      ¬ KFValidOnFrame F (.var p) ∧
      KFSatisfies M₀ (0 : Fin 2) (.win (.var p)) ∧
      ¬ KFSatisfies M₀ (1 : Fin 2) (.win (.var p)) := by
  intro I F v M₀
  have hI_ne_bot : I ≠ ⊥ := by
    intro h
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ I := Or.inl rfl
    rw [h] at h00
    exact h00
  have hI_ne_top : I ≠ ⊤ := by
    intro h
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I := by
      rw [h]
      trivial
    rcases h11 with h1 | h1 <;> exact absurd h1 (by decide)
  have hB1 : KFValidOnFrame F ((KFFormula.var p).imp (.winInv (.win (.var p)))) := by
    intro v' g
    rw [kfSatisfies_imp]
    intro hp m hm
    exact (isBidirectionalMSFrame_toMSFrame (contextToBidirectionalFrame I) () g m).mp (hm g hp)
  have hNotValid : ¬ KFValidOnFrame F (.var p) := fun h ↦ h (fun _ _ ↦ ∅) (0 : Fin 2)
  have hSat0 : KFSatisfies M₀ (0 : Fin 2) (.win (.var p)) := fun _ _ ↦ Or.inr rfl
  have hNotSat1 : ¬ KFSatisfies M₀ (1 : Fin 2) (.win (.var p)) := by
    intro h
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I := h (1 : Fin 2) rfl
    rcases h11 with h1 | h1 <;> exact absurd h1 (by decide)
  exact ⟨hI_ne_bot, hI_ne_top, hB1, hNotValid, hSat0, hNotSat1⟩

end Papers.arxiv_2309_04115
