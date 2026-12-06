module

public import Papers.arxiv_2310_05777.SyntaxSemantics

import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic

/-!
# Admissible Forms, Proof System $\mathbb{LUT}$, and Soundness

This module formalizes the proof-theoretic axiomatization and soundness results of Section 4
("Axiomatization and Soundness") of Jie Fan, *Unknown Truths and
Unknowable Truths* (`arXiv:2310.05777v1`). Theories, theory extensions, and Lindenbaum's Lemma are
developed in `Papers.arxiv_2310_05777.Theories`.

## Main declarations

- `Papers.arxiv_2310_05777.AdmissibleForm`: recursive syntax of admissible forms
  $\eta(\sharp) ::= \sharp \mid \varphi \to \eta(\sharp) \mid \textit{K}_i \eta(\sharp) \mid
  [\varphi]\eta(\sharp)$.
- `Papers.arxiv_2310_05777.AdmissibleForm.apply`: substitution $\eta(\chi)$ replacing the
  placeholder $\sharp$ in $\eta(\sharp)$ with a formula $\chi$.
- `Papers.arxiv_2310_05777.Formula.evalProp`, `Papers.arxiv_2310_05777.Formula.IsTautology`:
  truth-functional propositional evaluation and classical tautology instances for axiom schema `PL`.
- `Papers.arxiv_2310_05777.Formula.Proves`: the Hilbert proof system $\mathbb{LUT}$ with axioms
  `PL`, `K`, `KA`, `T`, `AP`, `AN`, `AC`, `AK`, `AA`, `AU` and inference rules `MP`, `GEN`, `GENA`,
  `RU`.
- `Papers.arxiv_2310_05777.AdmissibleForm.satisfies_apply_unknowable_of_forall_isEL`: inductive
  lemma $(\star)$ for the infinitary rule `RU`.
- `Papers.arxiv_2310_05777.Formula.Proves.satisfies`,
  `Papers.arxiv_2310_05777.Formula.Proves.validOnFrame`,
  `Papers.arxiv_2310_05777.Formula.Proves.valid`,
  `Papers.arxiv_2310_05777.Formula.not_proves_bot`: universe-polymorphic soundness and
  consistency of $\mathbb{LUT}$.

## Source correspondence

- `Unknown_Truths_and_Unknowable_Truths.tex`
  (Section 4, *Axiomatization and Soundness*, lines 618–683):
  - Definition 18 (lines 622–637): `AdmissibleForm`, `AdmissibleForm.apply`.
  - Definition 19 (lines 642–670): `Formula.IsTautology`, `Formula.Proves`.
  - Proposition 20 (lines 672–682): `AdmissibleForm.satisfies_apply_unknowable_of_forall_isEL`,
    `Formula.Proves.satisfies`, `Formula.Proves.validOnFrame`, `Formula.Proves.valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05777

universe u v w

/-! ### Admissible Forms -/

/-- Admissible forms $\eta(\sharp) ::= \sharp \mid \varphi \to \eta(\sharp) \mid
\textit{K}_i \eta(\sharp) \mid [\varphi]\eta(\sharp)$ over propositional variables `P` and
agents `I`. -/
inductive AdmissibleForm (P : Type u) (I : Type v) : Type (max u v)
  /-- The placeholder $\sharp$. -/
  | hole : AdmissibleForm P I
  /-- Implication context $\varphi \to \eta(\sharp)$. -/
  | imp (φ : Formula P I) (η : AdmissibleForm P I) : AdmissibleForm P I
  /-- Knowledge context $\textit{K}_i \eta(\sharp)$. -/
  | know (i : I) (η : AdmissibleForm P I) : AdmissibleForm P I
  /-- Public announcement context $[\varphi]\eta(\sharp)$. -/
  | announce (φ : Formula P I) (η : AdmissibleForm P I) : AdmissibleForm P I
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  instDecidableEqAdmissibleForm instDecidableEqAdmissibleForm.decEq

namespace AdmissibleForm

variable {S : Type w} {P : Type u} {I : Type v}

/-- Default admissible form `hole`. -/
@[nolint defsWithUnderscore]
instance instInhabited : Inhabited (AdmissibleForm P I) := ⟨hole⟩

/-- Replace the placeholder $\sharp$ in an admissible form $\eta(\sharp)$ with a formula $\chi$ to
obtain the formula $\eta(\chi)$. -/
@[expose, nolint defsWithUnderscore]
def apply : AdmissibleForm P I → Formula P I → Formula P I
  | hole, χ => χ
  | imp φ η, χ => φ.imp (η.apply χ)
  | know i η, χ => .know i (η.apply χ)
  | announce φ η, χ => .announce φ (η.apply χ)

@[simp, grind =]
lemma apply_hole (χ : Formula P I) : (hole : AdmissibleForm P I).apply χ = χ := rfl

@[simp, grind =]
lemma apply_imp (φ : Formula P I) (η : AdmissibleForm P I) (χ : Formula P I) :
    (imp φ η).apply χ = φ.imp (η.apply χ) := rfl

@[simp, grind =]
lemma apply_know (i : I) (η : AdmissibleForm P I) (χ : Formula P I) :
    (know i η).apply χ = .know i (η.apply χ) := rfl

@[simp, grind =]
lemma apply_announce (φ : Formula P I) (η : AdmissibleForm P I) (χ : Formula P I) :
    (announce φ η).apply χ = .announce φ (η.apply χ) := rfl

private def encodeNat (fF : Formula P I → ℕ) (fI : I → ℕ) : AdmissibleForm P I → ℕ
  | hole => Nat.pair 0 0
  | imp φ η => Nat.pair 1 (Nat.pair (fF φ) (encodeNat fF fI η))
  | know i η => Nat.pair 2 (Nat.pair (fI i) (encodeNat fF fI η))
  | announce φ η => Nat.pair 3 (Nat.pair (fF φ) (encodeNat fF fI η))

private lemma encodeNat_injective {fF : Formula P I → ℕ} {fI : I → ℕ}
    (hF : Function.Injective fF) (hI : Function.Injective fI) :
    Function.Injective (encodeNat fF fI) := by
  intro η₁
  induction η₁ with
  | hole =>
    rintro (_ | ⟨ψ, η₂⟩ | ⟨j, η₂⟩ | ⟨ψ, η₂⟩) h
    · rfl
    · simp only [encodeNat, Nat.pair_eq_pair] at h; cases h.1
    · simp only [encodeNat, Nat.pair_eq_pair] at h; cases h.1
    · simp only [encodeNat, Nat.pair_eq_pair] at h; cases h.1
  | imp φ η₁ ih =>
    rintro (_ | ⟨ψ, η₂⟩ | ⟨j, η₂⟩ | ⟨ψ, η₂⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ imp (hF h.2.1) (ih h.2.2)
  | know i η₁ ih =>
    rintro (_ | ⟨ψ, η₂⟩ | ⟨j, η₂⟩ | ⟨ψ, η₂⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ know (hI h.2.1) (ih h.2.2)
  | announce φ η₁ ih =>
    rintro (_ | ⟨ψ, η₂⟩ | ⟨j, η₂⟩ | ⟨ψ, η₂⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ announce (hF h.2.1) (ih h.2.2)

/-- If `P` and `I` are countable, then `AdmissibleForm P I` is countable. -/
instance instCountable [Countable P] [Countable I] : Countable (AdmissibleForm P I) := by
  obtain ⟨fF, hF⟩ := Countable.exists_injective_nat (Formula P I)
  obtain ⟨fI, hI⟩ := Countable.exists_injective_nat I
  exact Function.Injective.countable (encodeNat_injective hF hI)

/-- Pointwise soundness lemma for the infinitary rule `RU`: for any model $\mathcal{M}$, state
$s$, and admissible form $\eta(\sharp)$, if
$\mathcal{M}, s \vDash \eta(\varphi \land [\psi]\neg\textit{K}_i\varphi)$ for every
$\psi \in \mathbf{EL}$, then $\mathcal{M}, s \vDash \eta(U_i\varphi)$. -/
theorem satisfies_apply_unknowable_of_forall_isEL (η : AdmissibleForm P I) (i : I)
    (φ : Formula P I) {M : Model S P I} {s : S}
    (h : ∀ ψ : Formula P I, ψ.IsEL →
      M.Satisfies s (η.apply (φ.and (.announce ψ (Formula.know i φ).neg)))) :
    M.Satisfies s (η.apply (.unknowable i φ)) := by
  induction η generalizing M s with
  | hole =>
    have hvar : (Formula.var φ.firstVar : Formula P I).IsEL := Formula.isEL_var φ.firstVar
    have h0 := h (Formula.var φ.firstVar) hvar
    simp only [apply_hole, Model.satisfies_and] at h0
    simp only [apply_hole, Model.satisfies_unknowable]
    refine ⟨h0.1, fun ψ hψ ↦ ?_⟩
    have hψ' := h ψ hψ
    simp only [apply_hole, Model.satisfies_and] at hψ'
    exact hψ'.2
  | imp χ η ih =>
    simp only [apply_imp, Model.satisfies_imp]
    intro hχ
    refine ih (fun ψ hψ ↦ ?_)
    have hψ' := h ψ hψ
    simp only [apply_imp, Model.satisfies_imp] at hψ'
    exact hψ' hχ
  | know j η ih =>
    simp only [apply_know, Model.satisfies_know]
    intro t ht hst
    refine ih (fun ψ hψ ↦ ?_)
    have hψ' := h ψ hψ
    simp only [apply_know, Model.satisfies_know] at hψ'
    exact hψ' t ht hst
  | announce χ η ih =>
    simp only [apply_announce, Model.satisfies_announce]
    intro hχ
    refine ih (M := M.restrict χ) (fun ψ hψ ↦ ?_)
    have hψ' := h ψ hψ
    simp only [apply_announce, Model.satisfies_announce] at hψ'
    exact hψ' hχ

/-- Validity soundness for the rule `RU`: if
$\vDash \eta(\varphi \land [\psi]\neg\textit{K}_i\varphi)$ for all $\psi \in \mathbf{EL}$, then
$\vDash \eta(U_i\varphi)$. -/
theorem valid_apply_unknowable_of_forall_isEL (η : AdmissibleForm P I) (i : I) (φ : Formula P I)
    (h : ∀ ψ : Formula P I, ψ.IsEL →
      (η.apply (φ.and (.announce ψ (Formula.know i φ).neg))).Valid) :
    (η.apply (.unknowable i φ)).Valid :=
  Formula.valid_iff_forall_models.mpr fun _ M hM _ hs ↦
    η.satisfies_apply_unknowable_of_forall_isEL i φ (fun ψ hψ ↦ (h ψ hψ).satisfies M hM hs)

end AdmissibleForm

/-! ### Propositional Tautologies and the Proof System $\mathbb{LUT}$ -/

namespace Formula

variable {S : Type w} {P : Type u} {I : Type v}

/-- Truth-functional propositional evaluation of a formula $\varphi \in \mathbf{LUT}$ under a truth
assignment `v : Formula P I → Prop` treating atomic variables and modal subformulas (`know`,
`announce`, `unknowable`) as propositional atoms. -/
@[expose, nolint defsWithUnderscore]
def evalProp (v : Formula P I → Prop) : Formula P I → Prop
  | var p => v (var p)
  | neg φ => ¬ evalProp v φ
  | and φ ψ => evalProp v φ ∧ evalProp v ψ
  | know i φ => v (know i φ)
  | announce ψ φ => v (announce ψ φ)
  | unknowable i φ => v (unknowable i φ)

@[simp, grind =]
lemma evalProp_var (v : Formula P I → Prop) (p : P) :
    evalProp v (var p) = v (var p) := rfl

@[simp, grind =]
lemma evalProp_neg (v : Formula P I → Prop) (φ : Formula P I) :
    evalProp v φ.neg ↔ ¬ evalProp v φ := Iff.rfl

@[simp, grind =]
lemma evalProp_and (v : Formula P I → Prop) (φ ψ : Formula P I) :
    evalProp v (φ.and ψ) ↔ (evalProp v φ ∧ evalProp v ψ) := Iff.rfl

@[simp, grind =]
lemma evalProp_know (v : Formula P I → Prop) (i : I) (φ : Formula P I) :
    evalProp v (know i φ) = v (know i φ) := rfl

@[simp, grind =]
lemma evalProp_announce (v : Formula P I → Prop) (ψ φ : Formula P I) :
    evalProp v (announce ψ φ) = v (announce ψ φ) := rfl

@[simp, grind =]
lemma evalProp_unknowable (v : Formula P I → Prop) (i : I) (φ : Formula P I) :
    evalProp v (unknowable i φ) = v (unknowable i φ) := rfl

@[simp, grind =]
lemma evalProp_imp (v : Formula P I → Prop) (φ ψ : Formula P I) :
    evalProp v (φ.imp ψ) ↔ (evalProp v φ → evalProp v ψ) := by
  simp only [imp_def, evalProp_neg, evalProp_and]
  tauto

@[simp, grind =]
lemma evalProp_or (v : Formula P I → Prop) (φ ψ : Formula P I) :
    evalProp v (φ.or ψ) ↔ (evalProp v φ ∨ evalProp v ψ) := by
  simp only [or_def, evalProp_neg, evalProp_and]
  tauto

@[simp, grind =]
lemma evalProp_iff (v : Formula P I → Prop) (φ ψ : Formula P I) :
    evalProp v (φ.iff ψ) ↔ (evalProp v φ ↔ evalProp v ψ) := by
  simp only [iff_def, evalProp_and, evalProp_imp]
  tauto

@[simp]
lemma not_evalProp_bot [Inhabited P] (v : Formula P I → Prop) :
    ¬ evalProp v (bot : Formula P I) := by
  simp [bot_def]

lemma evalProp_bot_iff [Inhabited P] (v : Formula P I → Prop) :
    evalProp v (bot : Formula P I) ↔ False :=
  ⟨not_evalProp_bot v, False.elim⟩

@[simp]
lemma evalProp_top [Inhabited P] (v : Formula P I → Prop) :
    evalProp v (top : Formula P I) := by
  simp [top_def]

/-- A formula $\varphi \in \mathbf{LUT}$ is an instance of a classical propositional tautology
(axiom schema `PL`) if `evalProp v φ` holds under every propositional truth assignment `v`. -/
@[expose, nolint defsWithUnderscore]
def IsTautology (φ : Formula P I) : Prop :=
  ∀ v : Formula P I → Prop, evalProp v φ

/-- Definitional expansion of `Formula.IsTautology`. -/
lemma isTautology_def (φ : Formula P I) :
    φ.IsTautology = (∀ v : Formula P I → Prop, evalProp v φ) := rfl

@[simp, grind =]
lemma isTautology_iff {φ : Formula P I} :
    φ.IsTautology ↔ ∀ v : Formula P I → Prop, evalProp v φ := Iff.rfl

/-- At any state $s$ of a model $\mathcal{M}$, semantic satisfaction agrees with
truth-functional propositional evaluation over the atomic/modal assignment
`M.Satisfies s`. -/
lemma satisfies_iff_evalProp (M : Model S P I) (s : S) (φ : Formula P I) :
    M.Satisfies s φ ↔ evalProp (M.Satisfies s) φ := by
  induction φ with
  | var p => rfl
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | know i φ => rfl
  | announce ψ φ => rfl
  | unknowable i φ => rfl

/-- Every instance of a propositional tautology (`PL`) holds at every state of every model. -/
theorem IsTautology.satisfies {φ : Formula P I} (h : φ.IsTautology) (M : Model S P I) (s : S) :
    M.Satisfies s φ :=
  (satisfies_iff_evalProp M s φ).mpr (h (M.Satisfies s))

/-- Every instance of a propositional tautology (`PL`) is valid. -/
theorem IsTautology.valid {φ : Formula P I} (h : φ.IsTautology) : φ.Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ h.satisfies M s

/-- Hilbert derivability $\vdash \varphi$ in the proof system $\mathbb{LUT}$. -/
inductive Proves : Formula P I → Prop
  /-- Axiom `PL`: all instances of classical propositional tautologies. -/
  | pl {φ : Formula P I} (h : φ.IsTautology) : Proves φ
  /-- Axiom `K`: $\textit{K}_i(\varphi \to \psi) \to (\textit{K}_i\varphi \to \textit{K}_i\psi)$. -/
  | k (i : I) (φ ψ : Formula P I) :
      Proves ((know i (φ.imp ψ)).imp ((know i φ).imp (know i ψ)))
  /-- Axiom `KA`: $[\chi](\varphi \to \psi) \to ([\chi]\varphi \to [\chi]\psi)$. -/
  | ka (χ φ ψ : Formula P I) :
      Proves ((announce χ (φ.imp ψ)).imp ((announce χ φ).imp (announce χ ψ)))
  /-- Axiom `T`: $\textit{K}_i\varphi \to \varphi$. -/
  | t (i : I) (φ : Formula P I) :
      Proves ((know i φ).imp φ)
  /-- Axiom `AP`: $[\psi]p \leftrightarrow (\psi \to p)$. -/
  | ap (ψ : Formula P I) (p : P) :
      Proves ((announce ψ (var p)).iff (ψ.imp (var p)))
  /-- Axiom `AN`: $[\psi]\neg\varphi \leftrightarrow (\psi \to \neg[\psi]\varphi)$. -/
  | an (ψ φ : Formula P I) :
      Proves ((announce ψ φ.neg).iff (ψ.imp (announce ψ φ).neg))
  /-- Axiom `AC`: $[\psi](\varphi \land \chi) \leftrightarrow ([\psi]\varphi \land [\psi]\chi)$. -/
  | ac (ψ φ χ : Formula P I) :
      Proves ((announce ψ (φ.and χ)).iff ((announce ψ φ).and (announce ψ χ)))
  /-- Axiom `AK`:
  $[\psi]\textit{K}_i\varphi \leftrightarrow (\psi \to \textit{K}_i[\psi]\varphi)$. -/
  | ak (ψ : Formula P I) (i : I) (φ : Formula P I) :
      Proves ((announce ψ (know i φ)).iff (ψ.imp (know i (announce ψ φ))))
  /-- Axiom `AA`: $[\psi][\chi]\varphi \leftrightarrow [\psi \land [\psi]\chi]\varphi$. -/
  | aa (ψ χ φ : Formula P I) :
      Proves ((announce ψ (announce χ φ)).iff (announce (ψ.and (announce ψ χ)) φ))
  /-- Axiom `AU`: $U_i\varphi \to \varphi \land [\psi]\neg\textit{K}_i\varphi$ for
  $\psi \in \mathbf{EL}$. -/
  | au (i : I) (φ : Formula P I) {ψ : Formula P I} (hψ : ψ.IsEL) :
      Proves ((unknowable i φ).imp (φ.and (announce ψ (know i φ).neg)))
  /-- Rule `MP` (Modus Ponens): from $\varphi$ and $\varphi \to \psi$ infer $\psi$. -/
  | mp {φ ψ : Formula P I} (h₁ : Proves φ) (h₂ : Proves (φ.imp ψ)) : Proves ψ
  /-- Rule `GEN` (Epistemic Necessitation): from $\varphi$ infer $\textit{K}_i\varphi$. -/
  | gen (i : I) {φ : Formula P I} (h : Proves φ) : Proves (know i φ)
  /-- Rule `GENA` (Announcement Necessitation): from $\varphi$ infer $[\chi]\varphi$. -/
  | gena (χ : Formula P I) {φ : Formula P I} (h : Proves φ) : Proves (announce χ φ)
  /-- Rule `RU` (Unknowability Rule): from $\eta(\varphi \land [\psi]\neg\textit{K}_i\varphi)$
  for all $\psi \in \mathbf{EL}$, infer $\eta(U_i\varphi)$. -/
  | ru (η : AdmissibleForm P I) (i : I) (φ : Formula P I)
      (h : ∀ ψ : Formula P I, ψ.IsEL →
        Proves (η.apply (φ.and (announce ψ (know i φ).neg)))) :
      Proves (η.apply (unknowable i φ))

/-! ### Soundness of $\mathbb{LUT}$ -/

/-- Pointwise soundness of axiom `K` on any model and state. -/
theorem satisfies_axiom_k (M : Model S P I) (s : S) (i : I) (φ ψ : Formula P I) :
    M.Satisfies s ((know i (φ.imp ψ)).imp ((know i φ).imp (know i ψ))) := by
  simp only [Model.satisfies_imp, Model.satisfies_know]
  intro h1 h2 t ht hst
  exact h1 t ht hst (h2 t ht hst)

/-- Pointwise soundness of axiom `KA` on any model and state. -/
theorem satisfies_axiom_ka (M : Model S P I) (s : S) (χ φ ψ : Formula P I) :
    M.Satisfies s ((announce χ (φ.imp ψ)).imp ((announce χ φ).imp (announce χ ψ))) := by
  simp only [Model.satisfies_imp, Model.satisfies_announce]
  intro h1 h2 hχ
  exact h1 hχ (h2 hχ)

/-- Pointwise soundness of axiom `T` on any reflexive model and state. -/
theorem satisfies_axiom_t {M : Model S P I} (hM : M.IsReflexive) {s : S} (hs : s ∈ M.states)
    (i : I) (φ : Formula P I) :
    M.Satisfies s ((know i φ).imp φ) := by
  simp only [Model.satisfies_imp, Model.satisfies_know]
  intro h
  exact h s hs (hM i s hs)

/-- Pointwise soundness of axiom `AP` on any model and state. -/
theorem satisfies_axiom_ap (M : Model S P I) (s : S) (ψ : Formula P I) (p : P) :
    M.Satisfies s ((announce ψ (var p)).iff (ψ.imp (var p))) := by
  simp

/-- Pointwise soundness of axiom `AN` on any model and state. -/
theorem satisfies_axiom_an (M : Model S P I) (s : S) (ψ φ : Formula P I) :
    M.Satisfies s ((announce ψ φ.neg).iff (ψ.imp (announce ψ φ).neg)) := by
  simp only [Model.satisfies_iff, Model.satisfies_announce, Model.satisfies_neg,
    Model.satisfies_imp]
  tauto

/-- Pointwise soundness of axiom `AC` on any model and state. -/
theorem satisfies_axiom_ac (M : Model S P I) (s : S) (ψ φ χ : Formula P I) :
    M.Satisfies s ((announce ψ (φ.and χ)).iff ((announce ψ φ).and (announce ψ χ))) := by
  simp only [Model.satisfies_iff, Model.satisfies_announce, Model.satisfies_and]
  tauto

/-- Pointwise soundness of axiom `AK` on any model and state. -/
theorem satisfies_axiom_ak (M : Model S P I) (s : S) (ψ : Formula P I) (i : I) (φ : Formula P I) :
    M.Satisfies s ((announce ψ (know i φ)).iff (ψ.imp (know i (announce ψ φ)))) := by
  simp only [Model.satisfies_iff, Model.satisfies_announce, Model.satisfies_know,
    Model.satisfies_imp, Model.mem_restrict_states_iff, Model.restrict_rel]
  constructor
  · intro h hψ t ht hst hψt
    exact h hψ t ⟨ht, hψt⟩ hst
  · intro h hψ t ht hst
    exact h hψ t ht.1 hst ht.2

/-- Pointwise soundness of axiom `AA` on any model and state. -/
theorem satisfies_axiom_aa (M : Model S P I) (s : S) (ψ χ φ : Formula P I) :
    M.Satisfies s ((announce ψ (announce χ φ)).iff (announce (ψ.and (announce ψ χ)) φ)) := by
  simp only [Model.satisfies_iff, Model.satisfies_announce, Model.satisfies_and,
    Model.restrict_restrict]
  tauto

/-- Pointwise soundness of axiom `AU` on any model and state. -/
theorem satisfies_axiom_au (M : Model S P I) (s : S) (i : I) (φ : Formula P I)
    {ψ : Formula P I} (hψ : ψ.IsEL) :
    M.Satisfies s ((unknowable i φ).imp (φ.and (announce ψ (know i φ).neg))) := by
  simp only [Model.satisfies_imp, Model.satisfies_unknowable, Model.satisfies_and]
  exact fun h ↦ ⟨h.1, h.2 ψ hψ⟩

/-- Validity of axiom `K`:
$\vDash \textit{K}_i(\varphi \to \psi) \to (\textit{K}_i\varphi \to \textit{K}_i\psi)$. -/
theorem valid_axiom_k (i : I) (φ ψ : Formula P I) :
    ((know i (φ.imp ψ)).imp ((know i φ).imp (know i ψ))).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_k M s i φ ψ

/-- Validity of axiom `KA`:
$\vDash [\chi](\varphi \to \psi) \to ([\chi]\varphi \to [\chi]\psi)$. -/
theorem valid_axiom_ka (χ φ ψ : Formula P I) :
    ((announce χ (φ.imp ψ)).imp ((announce χ φ).imp (announce χ ψ))).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_ka M s χ φ ψ

/-- Validity of axiom `T`: $\vDash \textit{K}_i\varphi \to \varphi$. -/
theorem valid_axiom_t (i : I) (φ : Formula P I) :
    ((know i φ).imp φ).Valid :=
  valid_iff_forall_models.mpr fun _ _ hM _ hs ↦ satisfies_axiom_t hM hs i φ

/-- Validity of axiom `AP`: $\vDash [\psi]p \leftrightarrow (\psi \to p)$. -/
theorem valid_axiom_ap (ψ : Formula P I) (p : P) :
    ((announce ψ (var p)).iff (ψ.imp (var p))).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_ap M s ψ p

/-- Validity of axiom `AN`:
$\vDash [\psi]\neg\varphi \leftrightarrow (\psi \to \neg[\psi]\varphi)$. -/
theorem valid_axiom_an (ψ φ : Formula P I) :
    ((announce ψ φ.neg).iff (ψ.imp (announce ψ φ).neg)).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_an M s ψ φ

/-- Validity of axiom `AC`:
$\vDash [\psi](\varphi \land \chi) \leftrightarrow ([\psi]\varphi \land [\psi]\chi)$. -/
theorem valid_axiom_ac (ψ φ χ : Formula P I) :
    ((announce ψ (φ.and χ)).iff ((announce ψ φ).and (announce ψ χ))).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_ac M s ψ φ χ

/-- Validity of axiom `AK`:
$\vDash [\psi]\textit{K}_i\varphi \leftrightarrow (\psi \to \textit{K}_i[\psi]\varphi)$. -/
theorem valid_axiom_ak (ψ : Formula P I) (i : I) (φ : Formula P I) :
    ((announce ψ (know i φ)).iff (ψ.imp (know i (announce ψ φ)))).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_ak M s ψ i φ

/-- Validity of axiom `AA`:
$\vDash [\psi][\chi]\varphi \leftrightarrow [\psi \land [\psi]\chi]\varphi$. -/
theorem valid_axiom_aa (ψ χ φ : Formula P I) :
    ((announce ψ (announce χ φ)).iff (announce (ψ.and (announce ψ χ)) φ)).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_aa M s ψ χ φ

/-- Validity of axiom `AU`:
$\vDash U_i\varphi \to \varphi \land [\psi]\neg\textit{K}_i\varphi$ for $\psi \in \mathbf{EL}$. -/
theorem valid_axiom_au (i : I) (φ : Formula P I) {ψ : Formula P I} (hψ : ψ.IsEL) :
    ((unknowable i φ).imp (φ.and (announce ψ (know i φ).neg))).Valid :=
  valid_iff_forall_models.mpr fun _ M _ s _ ↦ satisfies_axiom_au M s i φ hψ

/-- Pointwise soundness of $\mathbb{LUT}$ across every carrier universe `w`: every theorem of
$\mathbb{LUT}$ holds at every state of every reflexive model `M : Model S P I`. -/
theorem Proves.satisfies {φ : Formula P I} (h : φ.Proves) :
    ∀ {M : Model S P I}, M.IsReflexive → ∀ {s : S}, s ∈ M.states → M.Satisfies s φ := by
  induction h with
  | pl hTaut => intro M _ s _; exact hTaut.satisfies M s
  | k i φ ψ => intro M _ s _; exact satisfies_axiom_k M s i φ ψ
  | ka χ φ ψ => intro M _ s _; exact satisfies_axiom_ka M s χ φ ψ
  | t i φ => intro M hM s hs; exact satisfies_axiom_t hM hs i φ
  | ap ψ p => intro M _ s _; exact satisfies_axiom_ap M s ψ p
  | an ψ φ => intro M _ s _; exact satisfies_axiom_an M s ψ φ
  | ac ψ φ χ => intro M _ s _; exact satisfies_axiom_ac M s ψ φ χ
  | ak ψ i φ => intro M _ s _; exact satisfies_axiom_ak M s ψ i φ
  | aa ψ χ φ => intro M _ s _; exact satisfies_axiom_aa M s ψ χ φ
  | au i φ hψ => intro M _ s _; exact satisfies_axiom_au M s i φ hψ
  | mp _ _ ih₁ ih₂ =>
    intro M hM s hs
    exact (Model.satisfies_imp.mp (ih₂ hM hs)) (ih₁ hM hs)
  | gen i _ ih =>
    intro M hM s _
    simp only [Model.satisfies_know]
    exact fun t ht _ ↦ ih hM ht
  | gena χ _ ih =>
    intro M hM s hs
    simp only [Model.satisfies_announce]
    exact fun hχ ↦ ih (hM.restrict χ) ⟨hs, hχ⟩
  | ru η i φ _ ih =>
    intro M hM s hs
    exact η.satisfies_apply_unknowable_of_forall_isEL i φ (fun ψ hψ ↦ ih ψ hψ hM hs)

/-- Frame soundness of $\mathbb{LUT}$ across arbitrary carrier universes `w`: every theorem of
$\mathbb{LUT}$ is valid on every reflexive frame `F : Frame S I`. -/
theorem Proves.validOnFrame {φ : Formula P I} (h : φ.Proves)
    (F : Frame S I) (hF : F.IsReflexive) :
    F.ValidOnFrame φ :=
  fun V _ hs ↦ h.satisfies (M := Model.mk F V) hF hs

/-- Soundness of $\mathbb{LUT}$: every theorem of $\mathbb{LUT}$ is valid over all reflexive
frames. -/
theorem Proves.valid {φ : Formula P I} (h : φ.Proves) : φ.Valid :=
  fun _ F hF ↦ h.validOnFrame F hF

/-- Consistency of $\mathbb{LUT}$: falsum $\bot$ is not provable in $\mathbb{LUT}$. -/
theorem not_proves_bot [Inhabited P] : ¬ (bot : Formula P I).Proves := by
  intro h
  let M : Model Unit P I :=
    { states := Set.univ
      rel := fun _ ↦ SetRel.id
      val := fun _ ↦ ∅ }
  have hM : M.IsReflexive := fun _ _ _ ↦ rfl
  exact Model.not_satisfies_bot M () (h.satisfies hM (Set.mem_univ ()))

end Formula

end Papers.arxiv_2310_05777
