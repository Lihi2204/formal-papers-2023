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

public import Mathlib.Data.List.Perm.Basic
public import Papers.arxiv_2309_00486.SyntaxSemantics

/-!
# Sequent Calculus $\mathsf{G4iSLt}$, Kripke Soundness, Exchange, and Weakening

This module formalizes Section 2.4 and the height-preserving permutation, exchange $(\mathrm{Exc})$,
and weakening $(\mathrm{Wkn})$ rules from Section 3 of Shillito, van der Giessen, Goré, and
Iemhoff, *A new calculus for intuitionistic Strong Löb logic: strong termination and
cut-elimination, formalised* (`arXiv:2309.00486v1`), proved under standard Lean axioms:

1. **Sequent calculus $\mathsf{G4iSLt}$ and rule properties (Section 2.4)**:
   List-based sequents `ISLFormula.ISLSequent α` (with `ISLFormula.Seq := ISLSequent ℕ`), the deep
   embedding `ISLFormula.G4iSLtProof` of proof trees in $\mathsf{G4iSLt}$ (`Type u`, Figure 2),
   the provability predicate `ISLFormula.G4iSLtPrv`, the derivation height function
   `ISLFormula.G4iSLtProof.height`, and the general proof-theoretic properties of admissibility,
   invertibility, and height-preservation for rule schemas.
2. **Kripke soundness of $\mathsf{G4iSLt}$**:
   Preservation of forcing across modal transitions under context unboxing
   (`ISLKripkeModel.ForcesList.unboxContext_of_rel`) and soundness of $\mathsf{G4iSLt}$ proofs
   with respect to local Kripke consequence (`ISLFormula.G4iSLtProof.forces`,
   `ISLFormula.G4iSLtPrv.listLocalConseq`).
3. **Height-preserving permutation, exchange $(\mathrm{Exc})$, and weakening $(\mathrm{Wkn})$**:
   Height-preserving permutation (`ISLFormula.G4iSLtProof.permWithHeight`), 5-block exchange
   $(\mathrm{Exc})$ (`ISLFormula.G4iSLtProof.excWithHeight`), and height-preserving weakening
   $(\mathrm{Wkn})$ (`ISLFormula.G4iSLtProof.wknWithHeight`).

## Main declarations

* `ISLFormula.ISLSequent`, `ISLFormula.Seq`: sequents $\Gamma \Rightarrow \chi$ encoded as pairs of
  a formula list and a consequent formula.
* `ISLFormula.G4iSLtProof`: proof trees in the sequent calculus $\mathsf{G4iSLt}$.
* `ISLFormula.G4iSLtPrv`: provability predicate $\vdash_{\mathsf{G4iSLt}} \Gamma \Rightarrow \chi$.
* `ISLFormula.G4iSLtProof.height`: height $h(\pi)$ of a $\mathsf{G4iSLt}$ proof tree.
* `ISLFormula.SequentRuleInstance`, `ISLFormula.SequentRuleSchema`,
  `ISLFormula.IsAdmissibleRule`, `ISLFormula.IsInvertibleRule`,
  `ISLFormula.IsHeightPreservingAdmissibleRule`,
  `ISLFormula.IsHeightPreservingInvertibleRule`: admissibility, invertibility, and
  height-preservation predicates on sequent rule schemas.
* `ISLKripkeModel.ForcesList.unboxContext_of_rel`, `ISLFormula.G4iSLtProof.forces`,
  `ISLFormula.G4iSLtPrv.listLocalConseq`: Kripke soundness of $\mathsf{G4iSLt}$.
* `ISLFormula.G4iSLtProof.permWithHeight`, `ISLFormula.G4iSLtProof.excWithHeight`:
  height-preserving context permutation and 5-block exchange $(\mathrm{Exc})$.
* `ISLFormula.G4iSLtProof.wknWithHeight`, `ISLFormula.G4iSLtProof.wknConsWithHeight`:
  height-preserving weakening $(\mathrm{Wkn})$.

## Source correspondence

* Section 2.4, sequents and `Seq` (lines 370–375) $\leftrightarrow$ `ISLFormula.ISLSequent`,
  `ISLFormula.Seq`.
* Section 2.4, Definition 4 `\label{def-sd}` and Figure 2 `\label{fig:iseq-pc}` (lines 383–508)
  $\leftrightarrow$ `ISLFormula.G4iSLtProof`, `ISLFormula.G4iSLtPrv`.
* Section 2.4, Definition 5 (lines 399–401) $\leftrightarrow$ `ISLFormula.G4iSLtProof.height`.
* Section 2.4, Definition 6 `\label{GenDefAdmInv}` (lines 403–414) $\leftrightarrow$
  `ISLFormula.SequentRuleInstance`, `ISLFormula.SequentRuleSchema`,
  `ISLFormula.IsAdmissibleRule`, `ISLFormula.IsInvertibleRule`,
  `ISLFormula.IsHeightPreservingAdmissibleRule`,
  `ISLFormula.IsHeightPreservingInvertibleRule`.
* Section 2.4, Theorem 1(2) (lines 547–565) $\leftrightarrow$ `ISLFormula.G4iSLtProof.forces`,
  `ISLFormula.G4iSLtPrv.forces`, `ISLFormula.G4iSLtPrv.listLocalConseq`.
* Section 3, Figure 3 `\label{fig:adm}`, rules $(\mathrm{Exc})$ and $(\mathrm{Wkn})$
  (lines 593–601) $\leftrightarrow$ `ISLFormula.G4iSLtProof.excWithHeight`,
  `ISLFormula.G4iSLtProof.wknWithHeight`.

## Formalization Notes

None.
-/

public section

universe u w

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Sequents, $\mathsf{G4iSLt}$ Proofs, Height, and Rule Properties -/

/-- A sequent $\Gamma \Rightarrow \varphi$ over propositional variables `α`, encoded as a pair of a
list of antecedent formulas and a consequent formula. -/
abbrev ISLSequent (α : Type u) : Type u := List (ISLFormula α) × ISLFormula α

/-- Sequents over natural-number propositional variables. -/
abbrev Seq : Type := ISLSequent ℕ

/-- Proof trees of a sequent $\Gamma \Rightarrow \chi$ in the sequent calculus $\mathsf{G4iSLt}$.

Proof trees live in `Type u` and encode context split positions explicitly via list decompositions
$\Gamma_0 \mathbin{+\!\!+} \varphi :: \Gamma_1$. In the modal rules $(\Box{\to}\mathrm{L})$ and
$(\mathrm{SLtR})$, decomposing an antecedent into its non-boxed part $\Phi$ and boxed part
$\Box\Gamma$ and replacing $\Phi, \Box\Gamma$ by $\Phi, \Gamma$ is encoded uniformly via
`ISLFormula.unboxContext`. -/
inductive G4iSLtProof : List (ISLFormula α) → ISLFormula α → Type u where
  /-- Initial rule $(\bot\mathrm{L})$: $\Gamma_0, \bot, \Gamma_1 \Rightarrow \chi$. -/
  | botL (Γ₀ Γ₁ : List (ISLFormula α)) (χ : ISLFormula α) : G4iSLtProof (Γ₀ ++ .bot :: Γ₁) χ
  /-- Initial rule $(\mathrm{IdP})$: $\Gamma_0, p, \Gamma_1 \Rightarrow p$. -/
  | idP (Γ₀ Γ₁ : List (ISLFormula α)) (p : α) : G4iSLtProof (Γ₀ ++ .var p :: Γ₁) (.var p)
  /-- Left conjunction rule $(\land\mathrm{L})$. -/
  | andL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α} :
      G4iSLtProof (Γ₀ ++ φ :: ψ :: Γ₁) χ → G4iSLtProof (Γ₀ ++ .and φ ψ :: Γ₁) χ
  /-- Right conjunction rule $(\land\mathrm{R})$. -/
  | andR {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α} :
      G4iSLtProof Γ φ → G4iSLtProof Γ ψ → G4iSLtProof Γ (.and φ ψ)
  /-- Left disjunction rule $(\lor\mathrm{L})$. -/
  | orL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α} :
      G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ → G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ →
      G4iSLtProof (Γ₀ ++ .or φ ψ :: Γ₁) χ
  /-- First right disjunction rule $(\lor\mathrm{R}_1)$. -/
  | orR1 {Γ : List (ISLFormula α)} {φ₁ φ₂ : ISLFormula α} :
      G4iSLtProof Γ φ₁ → G4iSLtProof Γ (.or φ₁ φ₂)
  /-- Second right disjunction rule $(\lor\mathrm{R}_2)$. -/
  | orR2 {Γ : List (ISLFormula α)} {φ₁ φ₂ : ISLFormula α} :
      G4iSLtProof Γ φ₂ → G4iSLtProof Γ (.or φ₁ φ₂)
  /-- Variable-antecedent left implication rule $(p{\to}\mathrm{L})$. -/
  | impVarL {Γ₀ Γ₁ : List (ISLFormula α)} {p : α} {φ χ : ISLFormula α}
      (hp : .var p ∈ Γ₀ ++ Γ₁) :
      G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ → G4iSLtProof (Γ₀ ++ .imp (.var p) φ :: Γ₁) χ
  /-- Right implication rule $({\to}\mathrm{R})$. -/
  | impR {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α} :
      G4iSLtProof (φ :: Γ) ψ → G4iSLtProof Γ (.imp φ ψ)
  /-- Box-antecedent left implication rule $(\Box{\to}\mathrm{L})$. -/
  | boxImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α} :
      G4iSLtProof (.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁)) φ →
      G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ → G4iSLtProof (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ
  /-- Strong Löb right modal rule $(\mathrm{SLtR})$. -/
  | sltR {Γ : List (ISLFormula α)} {φ : ISLFormula α} :
      G4iSLtProof (.box φ :: unboxContext Γ) φ → G4iSLtProof Γ (.box φ)
  /-- Conjunction-antecedent left implication rule $(\land{\to}\mathrm{L})$. -/
  | andImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α} :
      G4iSLtProof (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ →
      G4iSLtProof (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁) δ
  /-- Disjunction-antecedent left implication rule $(\lor{\to}\mathrm{L})$. -/
  | orImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α} :
      G4iSLtProof (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ →
      G4iSLtProof (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁) δ
  /-- Implication-antecedent left implication rule $({\to}{\to}\mathrm{L})$. -/
  | impImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α} :
      G4iSLtProof (Γ₀ ++ .imp ψ χ :: Γ₁) (.imp φ ψ) →
      G4iSLtProof (Γ₀ ++ χ :: Γ₁) δ → G4iSLtProof (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ

/-- Provability of a sequent $\Gamma \Rightarrow \chi$ in $\mathsf{G4iSLt}$, defined as
non-emptiness of the proof type `G4iSLtProof Γ χ`. -/
@[expose]
def G4iSLtPrv (Γ : List (ISLFormula α)) (χ : ISLFormula α) : Prop :=
  Nonempty (G4iSLtProof Γ χ)

theorem g4iSLtPrv_def (Γ : List (ISLFormula α)) (χ : ISLFormula α) :
    G4iSLtPrv Γ χ = Nonempty (G4iSLtProof Γ χ) := rfl

@[simp]
theorem g4iSLtPrv_iff (Γ : List (ISLFormula α)) (χ : ISLFormula α) :
    G4iSLtPrv Γ χ ↔ Nonempty (G4iSLtProof Γ χ) := Iff.rfl

/-- Any concrete $\mathsf{G4iSLt}$ proof tree witnesses provability `G4iSLtPrv`. -/
theorem G4iSLtProof.prv {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : G4iSLtPrv Γ χ := ⟨d⟩

namespace G4iSLtProof

/-- The height $h(\pi)$ of a $\mathsf{G4iSLt}$ proof tree: the maximum number of nodes on a path
from root to leaf. -/
@[expose]
def height : {Γ : List (ISLFormula α)} → {χ : ISLFormula α} → G4iSLtProof Γ χ → ℕ
  | _, _, .botL _ _ _ => 1
  | _, _, .idP _ _ _ => 1
  | _, _, .andL d => d.height + 1
  | _, _, .andR d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orL d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orR1 d => d.height + 1
  | _, _, .orR2 d => d.height + 1
  | _, _, .impVarL _ d => d.height + 1
  | _, _, .impR d => d.height + 1
  | _, _, .boxImpL d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .sltR d => d.height + 1
  | _, _, .andImpL d => d.height + 1
  | _, _, .orImpL d => d.height + 1
  | _, _, .impImpL d₁ d₂ => max d₁.height d₂.height + 1

theorem height_def {Γ : List (ISLFormula α)} {χ : ISLFormula α} (d : G4iSLtProof Γ χ) :
    d.height = match d with
      | .botL _ _ _ => 1
      | .idP _ _ _ => 1
      | .andL d₁ => d₁.height + 1
      | .andR d₁ d₂ => max d₁.height d₂.height + 1
      | .orL d₁ d₂ => max d₁.height d₂.height + 1
      | .orR1 d₁ => d₁.height + 1
      | .orR2 d₁ => d₁.height + 1
      | .impVarL _ d₁ => d₁.height + 1
      | .impR d₁ => d₁.height + 1
      | .boxImpL d₁ d₂ => max d₁.height d₂.height + 1
      | .sltR d₁ => d₁.height + 1
      | .andImpL d₁ => d₁.height + 1
      | .orImpL d₁ => d₁.height + 1
      | .impImpL d₁ d₂ => max d₁.height d₂.height + 1 := by
  cases d <;> rfl

@[simp, grind =] theorem height_botL (Γ₀ Γ₁ : List (ISLFormula α)) (χ : ISLFormula α) :
    (botL Γ₀ Γ₁ χ).height = 1 := rfl
@[simp, grind =] theorem height_idP (Γ₀ Γ₁ : List (ISLFormula α)) (p : α) :
    (idP Γ₀ Γ₁ p).height = 1 := rfl
@[simp, grind =] theorem height_andL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ φ :: ψ :: Γ₁) χ) : (andL d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_andR {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d₁ : G4iSLtProof Γ φ) (d₂ : G4iSLtProof Γ ψ) :
    (andR d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp, grind =] theorem height_orL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (d₁ : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ) (d₂ : G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ) :
    (orL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp, grind =] theorem height_orR1 {Γ : List (ISLFormula α)} {φ₁ φ₂ : ISLFormula α}
    (d : G4iSLtProof Γ φ₁) : (orR1 (φ₂ := φ₂) d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_orR2 {Γ : List (ISLFormula α)} {φ₁ φ₂ : ISLFormula α}
    (d : G4iSLtProof Γ φ₂) : (orR2 (φ₁ := φ₁) d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_impVarL {Γ₀ Γ₁ : List (ISLFormula α)} {p : α} {φ χ : ISLFormula α}
    (hp : .var p ∈ Γ₀ ++ Γ₁) (d : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ) :
    (impVarL hp d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_impR {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof (φ :: Γ) ψ) : (impR d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_boxImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (d₁ : G4iSLtProof (.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁)) φ)
    (d₂ : G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ) :
    (boxImpL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp, grind =] theorem height_sltR {Γ : List (ISLFormula α)} {φ : ISLFormula α}
    (d : G4iSLtProof (.box φ :: unboxContext Γ) φ) : (sltR d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_andImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ) : (andImpL d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_orImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ) :
    (orImpL d).height = d.height + 1 := rfl
@[simp, grind =] theorem height_impImpL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ δ : ISLFormula α}
    (d₁ : G4iSLtProof (Γ₀ ++ .imp ψ χ :: Γ₁) (.imp φ ψ)) (d₂ : G4iSLtProof (Γ₀ ++ χ :: Γ₁) δ) :
    (impImpL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Every $\mathsf{G4iSLt}$ proof tree has height at least $1$. -/
theorem one_le_height {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : 1 ≤ d.height := by cases d <;> simp

/-- Every $\mathsf{G4iSLt}$ proof tree has strictly positive height. -/
theorem height_pos {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : 0 < d.height := d.one_le_height

end G4iSLtProof

/-- An instance of a sequent rule with a finite list of premise sequents and a conclusion
sequent. -/
structure SequentRuleInstance (α : Type u) : Type u where
  /-- The list of premise sequents $S_0, \dots, S_n$ of the rule instance. -/
  premises : List (ISLSequent α)
  /-- The conclusion sequent $S$ of the rule instance. -/
  conclusion : ISLSequent α

/-- A sequent rule schema $\mathsf{R}$, modeled extensionally as the set of its rule instances. -/
abbrev SequentRuleSchema (α : Type u) : Type u := Set (SequentRuleInstance α)

/-- A rule schema $\mathsf{R}$ is *admissible* in $\mathsf{G4iSLt}$ if for every instance
$r \in \mathsf{R}$, the conclusion of $r$ is provable whenever all premises of $r$ are provable. -/
def IsAdmissibleRule (R : SequentRuleSchema α) : Prop :=
  ∀ r ∈ R, (∀ S ∈ r.premises, G4iSLtPrv S.1 S.2) →
    G4iSLtPrv r.conclusion.1 r.conclusion.2

theorem isAdmissibleRule_def (R : SequentRuleSchema α) :
    IsAdmissibleRule R ↔
      ∀ r ∈ R, (∀ S ∈ r.premises, G4iSLtPrv S.1 S.2) →
        G4iSLtPrv r.conclusion.1 r.conclusion.2 := Iff.rfl

/-- A rule schema $\mathsf{R}$ is *invertible* in $\mathsf{G4iSLt}$ if for every instance
$r \in \mathsf{R}$, all premises of $r$ are provable whenever the conclusion of $r$ is provable. -/
def IsInvertibleRule (R : SequentRuleSchema α) : Prop :=
  ∀ r ∈ R, G4iSLtPrv r.conclusion.1 r.conclusion.2 →
    ∀ S ∈ r.premises, G4iSLtPrv S.1 S.2

theorem isInvertibleRule_def (R : SequentRuleSchema α) :
    IsInvertibleRule R ↔
      ∀ r ∈ R, G4iSLtPrv r.conclusion.1 r.conclusion.2 →
        ∀ S ∈ r.premises, G4iSLtPrv S.1 S.2 := Iff.rfl

/-- A rule schema $\mathsf{R}$ is *height-preserving admissible* in $\mathsf{G4iSLt}$ if for every
instance $r \in \mathsf{R}$ and family of proofs $\pi_i$ of the premises $S_i$ of $r$, there exists
a proof $\pi$ of the conclusion of $r$ such that $h(\pi) \le h(\pi_i)$ for some premise $S_i$ of
$r$. -/
def IsHeightPreservingAdmissibleRule (R : SequentRuleSchema α) : Prop :=
  ∀ r ∈ R, ∀ (f : ∀ S ∈ r.premises, G4iSLtProof S.1 S.2),
    ∃ d : G4iSLtProof r.conclusion.1 r.conclusion.2,
      ∃ (S : ISLSequent α) (hS : S ∈ r.premises), d.height ≤ (f S hS).height

theorem isHeightPreservingAdmissibleRule_def (R : SequentRuleSchema α) :
    IsHeightPreservingAdmissibleRule R ↔
      ∀ r ∈ R, ∀ (f : ∀ S ∈ r.premises, G4iSLtProof S.1 S.2),
        ∃ d : G4iSLtProof r.conclusion.1 r.conclusion.2,
          ∃ (S : ISLSequent α) (hS : S ∈ r.premises), d.height ≤ (f S hS).height := Iff.rfl

/-- A rule schema $\mathsf{R}$ is *height-preserving invertible* in $\mathsf{G4iSLt}$ if for every
instance $r \in \mathsf{R}$ and proof $\pi$ of the conclusion of $r$, every premise $S_i$ of $r$
has a proof $\pi_i$ satisfying $h(\pi_i) \le h(\pi)$. -/
def IsHeightPreservingInvertibleRule (R : SequentRuleSchema α) : Prop :=
  ∀ r ∈ R, ∀ (d : G4iSLtProof r.conclusion.1 r.conclusion.2),
    ∀ S ∈ r.premises, ∃ d' : G4iSLtProof S.1 S.2, d'.height ≤ d.height

theorem isHeightPreservingInvertibleRule_def (R : SequentRuleSchema α) :
    IsHeightPreservingInvertibleRule R ↔
      ∀ r ∈ R, ∀ (d : G4iSLtProof r.conclusion.1 r.conclusion.2),
        ∀ S ∈ r.premises, ∃ d' : G4iSLtProof S.1 S.2, d'.height ≤ d.height := Iff.rfl

/-- Every height-preserving admissible rule schema is admissible. -/
theorem IsHeightPreservingAdmissibleRule.isAdmissibleRule {R : SequentRuleSchema α}
    (hR : IsHeightPreservingAdmissibleRule R) : IsAdmissibleRule R := by
  intro r hr hprem
  have hf : ∀ S ∈ r.premises, G4iSLtProof S.1 S.2 := fun S hS ↦ (hprem S hS).some
  rcases hR r hr hf with ⟨d, _, _, _⟩
  exact ⟨d⟩

/-- Every height-preserving invertible rule schema is invertible. -/
theorem IsHeightPreservingInvertibleRule.isInvertibleRule {R : SequentRuleSchema α}
    (hR : IsHeightPreservingInvertibleRule R) : IsInvertibleRule R := by
  intro r hr ⟨d⟩ S hS
  rcases hR r hr d S hS with ⟨d', _⟩
  exact ⟨d'⟩

end ISLFormula

/-! ### Kripke Soundness of $\mathsf{G4iSLt}$ -/

namespace ISLKripkeModel

variable {α : Type u} {W : Type w} [Nonempty W]

/-- If $\mathcal{M}, w \Vdash \Gamma$ and $w R v$, then
$\mathcal{M}, v \Vdash \mathrm{unbox}(\Gamma)$: boxed formulas in $\Gamma$ hold at $v$ by the
semantics of $\Box$, while non-boxed formulas hold at $v$ by the inclusion $R \subseteq {\leq}$
and intuitionistic persistence. -/
theorem ForcesList.unboxContext_of_rel (M : ISLKripkeModel α W)
    {Γ : List (ISLFormula α)} {w v : W}
    (hrel : M.rel w v) (hΓ : M.ForcesList w Γ) :
    M.ForcesList v (ISLFormula.unboxContext Γ) := by
  intro ψ hψ
  rw [ISLFormula.unboxContext_def, List.mem_map] at hψ
  rcases hψ with ⟨φ, hφ, rfl⟩
  have hforces : M.Forces w φ := hΓ φ hφ
  cases φ with
  | box δ => exact hforces v hrel
  | var _ | bot | and _ _ | or _ _ | imp _ _ =>
    exact hforces.mono M (M.rel_sub_le hrel)

end ISLKripkeModel

namespace ISLFormula

variable {α : Type u}

/-- Soundness of $\mathsf{G4iSLt}$ proof trees with respect to Kripke models: if $\pi$ is a
$\mathsf{G4iSLt}$ proof of $\Gamma \Rightarrow \chi$ and $\mathcal{M}, w \Vdash \Gamma$, then
$\mathcal{M}, w \Vdash \chi$. -/
theorem G4iSLtProof.forces {W : Type w} [Nonempty W] (M : ISLKripkeModel α W)
    {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) :
    ∀ {w : W}, M.ForcesList w Γ → M.Forces w χ := by
  induction d with
  | botL Γ₀ Γ₁ χ => intro w hΓ; exact False.elim (hΓ .bot (by simp))
  | idP Γ₀ Γ₁ p => intro w hΓ; exact hΓ (.var p) (by simp)
  | andL _ ih =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons,
      ISLKripkeModel.forces_and] at hΓ
    apply ih
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons,
      ISLKripkeModel.forcesList_cons]
    exact ⟨hΓ.1, hΓ.2.1.1, hΓ.2.1.2, hΓ.2.2⟩
  | andR _ _ ih₁ ih₂ => intro w hΓ; exact ⟨ih₁ hΓ, ih₂ hΓ⟩
  | orL _ _ ih₁ ih₂ =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons,
      ISLKripkeModel.forces_or] at hΓ
    rcases hΓ.2.1 with hφ | hψ
    · apply ih₁; rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
      exact ⟨hΓ.1, hφ, hΓ.2.2⟩
    · apply ih₂; rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
      exact ⟨hΓ.1, hψ, hΓ.2.2⟩
  | orR1 _ ih => intro w hΓ; exact Or.inl (ih hΓ)
  | orR2 _ ih => intro w hΓ; exact Or.inr (ih hΓ)
  | @impVarL Γ₀ Γ₁ p φ χ hp _ ih =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons] at hΓ
    have hp_forces : M.Forces w (.var p) := by
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact hΓ.1 (.var p) hp₀
      · exact hΓ.2.2 (.var p) hp₁
    apply ih
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
    exact ⟨hΓ.1, hΓ.2.1 w (M.le_refl w) hp_forces, hΓ.2.2⟩
  | impR _ ih =>
    intro w hΓ v hle hφ
    apply ih; rw [ISLKripkeModel.forcesList_cons]; exact ⟨hφ, hΓ.mono M hle⟩
  | @boxImpL Γ₀ Γ₁ φ ψ χ _ _ ih₁ ih₂ =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons] at hΓ
    rcases hΓ with ⟨hΓ₀, himp, hΓ₁⟩
    have hbox_w : M.Forces w (.box φ) := by
      intro v
      refine M.rel_converseWellFounded.induction
        (C := fun u ↦ M.rel w u → M.Forces u φ) v ?_
      intro u ihu hrel_wu
      have hbox_u : M.Forces u (.box φ) :=
        fun z hrel_uz ↦ ihu z hrel_uz (M.rel_trans hrel_wu hrel_uz)
      apply ih₁
      rw [ISLKripkeModel.forcesList_cons, ISLKripkeModel.forcesList_append,
        ISLKripkeModel.forcesList_cons]
      exact ⟨hbox_u, hΓ₀.unboxContext_of_rel M hrel_wu,
        himp u (M.rel_sub_le hrel_wu) hbox_u, hΓ₁.unboxContext_of_rel M hrel_wu⟩
    apply ih₂
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
    exact ⟨hΓ₀, himp w (M.le_refl w) hbox_w, hΓ₁⟩
  | @sltR Γ φ _ ih =>
    intro w hΓ v
    refine M.rel_converseWellFounded.induction
      (C := fun u ↦ M.rel w u → M.Forces u φ) v ?_
    intro u ihu hrel_wu
    have hbox_u : M.Forces u (.box φ) :=
      fun z hrel_uz ↦ ihu z hrel_uz (M.rel_trans hrel_wu hrel_uz)
    apply ih; rw [ISLKripkeModel.forcesList_cons]
    exact ⟨hbox_u, hΓ.unboxContext_of_rel M hrel_wu⟩
  | @andImpL Γ₀ Γ₁ φ ψ χ δ _ ih =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons] at hΓ
    rcases hΓ with ⟨hΓ₀, himp, hΓ₁⟩
    apply ih; rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
    exact ⟨hΓ₀, fun v hle_wv hφ u hle_vu hψ ↦
      himp u (M.le_trans hle_wv hle_vu) ⟨hφ.mono M hle_vu, hψ⟩, hΓ₁⟩
  | @orImpL Γ₀ Γ₁ φ ψ χ δ _ ih =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons] at hΓ
    rcases hΓ with ⟨hΓ₀, himp, hΓ₁⟩
    apply ih
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons,
      ISLKripkeModel.forcesList_cons]
    exact ⟨hΓ₀, fun v hle hφ ↦ himp v hle (Or.inl hφ),
      fun v hle hψ ↦ himp v hle (Or.inr hψ), hΓ₁⟩
  | @impImpL Γ₀ Γ₁ φ ψ χ δ _ _ ih₁ ih₂ =>
    intro w hΓ
    rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons] at hΓ
    rcases hΓ with ⟨hΓ₀, himp, hΓ₁⟩
    have hφψ_w : M.Forces w (.imp φ ψ) := by
      intro v hle_wv hφ
      have hψχ_v : M.Forces v (.imp ψ χ) := fun u hle_vu hψ ↦
        himp u (M.le_trans hle_wv hle_vu) (fun z hle_uz _ ↦ hψ.mono M hle_uz)
      have hφψ_v : M.Forces v (.imp φ ψ) := by
        apply ih₁; rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
        exact ⟨hΓ₀.mono M hle_wv, hψχ_v, hΓ₁.mono M hle_wv⟩
      exact hφψ_v v (M.le_refl v) hφ
    apply ih₂; rw [ISLKripkeModel.forcesList_append, ISLKripkeModel.forcesList_cons]
    exact ⟨hΓ₀, himp w (M.le_refl w) hφψ_w, hΓ₁⟩

/-- Soundness of $\mathsf{G4iSLt}$ provability at a world of a Kripke model. -/
theorem G4iSLtPrv.forces {W : Type w} [Nonempty W] (M : ISLKripkeModel α W)
    {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) {w : W} (hΓ : M.ForcesList w Γ) : M.Forces w χ :=
  let ⟨d⟩ := hprv; d.forces M hΓ

/-- Soundness of $\mathsf{G4iSLt}$ with respect to local semantic consequence: if
$\Gamma \Rightarrow \chi$ is provable in $\mathsf{G4iSLt}$, then $\Gamma \models \chi$. -/
theorem G4iSLtPrv.listLocalConseq {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) : ListLocalConseq Γ χ :=
  fun _ _ M _ hΓ ↦ hprv.forces M hΓ

/-! ### Permutation, Exchange $(\mathrm{Exc})$, and Weakening $(\mathrm{Wkn})$ -/

private theorem nat_max_le_max {a b c d : ℕ} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    max a b ≤ max c d := by omega

private theorem exists_split_of_perm_cons {β : Type u}
    {Γ₀ Γ₁ Δ : List β} {a : β} (h : (Γ₀ ++ a :: Γ₁).Perm Δ) :
    ∃ Δ₀ Δ₁, Δ = Δ₀ ++ a :: Δ₁ ∧ (Γ₀ ++ Γ₁).Perm (Δ₀ ++ Δ₁) := by
  have ha : a ∈ Δ := h.subset (by simp)
  rcases List.append_of_mem ha with ⟨Δ₀, Δ₁, rfl⟩
  exact ⟨Δ₀, Δ₁, rfl, (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv⟩

private noncomputable def splitOfPermCons {β : Type u}
    {Γ₀ Γ₁ Δ : List β} {a : β} (h : (Γ₀ ++ a :: Γ₁).Perm Δ) :
    Σ' (Δ₀ Δ₁ : List β), Δ = Δ₀ ++ a :: Δ₁ ∧ (Γ₀ ++ Γ₁).Perm (Δ₀ ++ Δ₁) :=
  let hsplit := exists_split_of_perm_cons h
  ⟨hsplit.choose, hsplit.choose_spec.choose, hsplit.choose_spec.choose_spec⟩

private theorem perm_insert₁ {β : Type u} {Γ₀ Γ₁ Δ₀ Δ₁ : List β} (a : β)
    (h : (Γ₀ ++ Γ₁).Perm (Δ₀ ++ Δ₁)) :
    (Γ₀ ++ a :: Γ₁).Perm (Δ₀ ++ a :: Δ₁) :=
  List.perm_middle.trans ((h.cons a).trans List.perm_middle.symm)

private theorem perm_insert₂ {β : Type u} {Γ₀ Γ₁ Δ₀ Δ₁ : List β} (a b : β)
    (h : (Γ₀ ++ Γ₁).Perm (Δ₀ ++ Δ₁)) :
    (Γ₀ ++ a :: b :: Γ₁).Perm (Δ₀ ++ a :: b :: Δ₁) :=
  perm_insert₁ a (perm_insert₁ b h)

namespace G4iSLtProof

/-- Height-preserving permutation of the antecedent of a $\mathsf{G4iSLt}$ proof tree: if
$\pi$ is a proof of $\Gamma \Rightarrow \chi$ and $\Gamma'$ is a permutation of $\Gamma$, then
there is a proof $\pi'$ of $\Gamma' \Rightarrow \chi$ with $h(\pi') \le h(\pi)$. -/
noncomputable def permWithHeight {Γ Γ' : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (h : Γ.Perm Γ') :
    { d' : G4iSLtProof Γ' χ // d'.height ≤ d.height } := by
  induction d generalizing Γ' with
  | botL Γ₀ Γ₁ χ =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, _⟩; exact ⟨.botL Δ₀ Δ₁ χ, le_rfl⟩
  | idP Γ₀ Γ₁ p =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, _⟩; exact ⟨.idP Δ₀ Δ₁ p, le_rfl⟩
  | @andL Γ₀ Γ₁ φ ψ χ _ ih =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_insert₂ φ ψ hperm')
    exact ⟨.andL d₁', Nat.add_le_add_right hd₁' 1⟩
  | andR _ _ ih₁ ih₂ =>
    let ⟨d₁', hd₁'⟩ := ih₁ h; let ⟨d₂', hd₂'⟩ := ih₂ h
    exact ⟨.andR d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | @orL Γ₀ Γ₁ φ ψ χ _ _ ih₁ ih₂ =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    let ⟨d₁', hd₁'⟩ := ih₁ (perm_insert₁ φ hperm')
    let ⟨d₂', hd₂'⟩ := ih₂ (perm_insert₁ ψ hperm')
    exact ⟨.orL d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | orR1 _ ih => let ⟨d₁', hd₁'⟩ := ih h; exact ⟨.orR1 d₁', Nat.add_le_add_right hd₁' 1⟩
  | orR2 _ ih => let ⟨d₁', hd₁'⟩ := ih h; exact ⟨.orR2 d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impVarL Γ₀ Γ₁ p φ χ hp _ ih =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_insert₁ φ hperm')
    exact ⟨.impVarL (hperm'.subset hp) d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impR Γ φ ψ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih (h.cons φ); exact ⟨.impR d₁', Nat.add_le_add_right hd₁' 1⟩
  | @boxImpL Γ₀ Γ₁ φ ψ χ _ _ ih₁ ih₂ =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    have hunbox :
        (unboxContext Γ₀ ++ unboxContext Γ₁).Perm (unboxContext Δ₀ ++ unboxContext Δ₁) := by
      simpa [unboxContext_def] using hperm'.map unbox
    let ⟨d₁', hd₁'⟩ := ih₁ ((perm_insert₁ ψ hunbox).cons (.box φ))
    let ⟨d₂', hd₂'⟩ := ih₂ (perm_insert₁ ψ hperm')
    exact ⟨.boxImpL d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | @sltR Γ φ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih ((h.map unbox).cons (.box φ))
    exact ⟨.sltR d₁', Nat.add_le_add_right hd₁' 1⟩
  | @andImpL Γ₀ Γ₁ φ ψ χ δ _ ih =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_insert₁ (.imp φ (.imp ψ χ)) hperm')
    exact ⟨.andImpL d₁', Nat.add_le_add_right hd₁' 1⟩
  | @orImpL Γ₀ Γ₁ φ ψ χ δ _ ih =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_insert₂ (.imp φ χ) (.imp ψ χ) hperm')
    exact ⟨.orImpL d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impImpL Γ₀ Γ₁ φ ψ χ δ _ _ ih₁ ih₂ =>
    rcases splitOfPermCons h with ⟨Δ₀, Δ₁, rfl, hperm'⟩
    let ⟨d₁', hd₁'⟩ := ih₁ (perm_insert₁ (.imp ψ χ) hperm')
    let ⟨d₂', hd₂'⟩ := ih₂ (perm_insert₁ χ hperm')
    exact ⟨.impImpL d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩

/-- Permutation of the antecedent of a $\mathsf{G4iSLt}$ proof tree. -/
noncomputable def perm {Γ Γ' : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (h : Γ.Perm Γ') : G4iSLtProof Γ' χ :=
  (d.permWithHeight h).1

@[simp]
theorem height_perm_le {Γ Γ' : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (h : Γ.Perm Γ') :
    (d.perm h).height ≤ d.height :=
  (d.permWithHeight h).2

end G4iSLtProof

/-- Permutation of the antecedent for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.perm {Γ Γ' : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) (h : Γ.Perm Γ') : G4iSLtPrv Γ' χ :=
  let ⟨d⟩ := hprv; ⟨d.perm h⟩

private theorem perm_exc {β : Type u} (Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : List β) :
    (Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄).Perm (Γ₀ ++ Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄) := by
  have hmid : (Γ₃ ++ Γ₂ ++ Γ₁).Perm (Γ₁ ++ Γ₂ ++ Γ₃) := by
    have h1 : (Γ₃ ++ (Γ₂ ++ Γ₁)).Perm ((Γ₂ ++ Γ₁) ++ Γ₃) := List.perm_append_comm
    have h2 : ((Γ₂ ++ Γ₁) ++ Γ₃).Perm ((Γ₁ ++ Γ₂) ++ Γ₃) :=
      List.perm_append_comm.append_right Γ₃
    simpa [List.append_assoc] using h1.trans h2
  simpa [List.append_assoc] using (hmid.append_left Γ₀).append_right Γ₄

namespace G4iSLtProof

/-- Height-preserving admissibility of the 5-block exchange rule $(\mathrm{Exc})$:
from $\Gamma_0, \Gamma_3, \Gamma_2, \Gamma_1, \Gamma_4 \Rightarrow \chi$ infer
$\Gamma_0, \Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4 \Rightarrow \chi$ without increasing height. -/
noncomputable def excWithHeight {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄) χ) :
    { d' : G4iSLtProof (Γ₀ ++ Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄) χ // d'.height ≤ d.height } :=
  d.permWithHeight (perm_exc Γ₀ Γ₁ Γ₂ Γ₃ Γ₄)

/-- The 5-block exchange rule $(\mathrm{Exc})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def exc {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄) χ) :
    G4iSLtProof (Γ₀ ++ Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄) χ :=
  d.excWithHeight.1

end G4iSLtProof

/-- The 5-block exchange rule $(\mathrm{Exc})$ on $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.exc {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv (Γ₀ ++ Γ₃ ++ Γ₂ ++ Γ₁ ++ Γ₄) χ) :
    G4iSLtPrv (Γ₀ ++ Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄) χ :=
  let ⟨d⟩ := hprv; ⟨d.exc⟩

namespace G4iSLtProof

/-- Height-preserving left-cons weakening: from $\Gamma \Rightarrow \chi$ infer
$\varphi, \Gamma \Rightarrow \chi$ without increasing proof height. -/
noncomputable def wknConsWithHeight {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (φ : ISLFormula α) :
    { d' : G4iSLtProof (φ :: Γ) χ // d'.height ≤ d.height } := by
  induction d generalizing φ with
  | botL Γ₀ Γ₁ χ => exact ⟨.botL (φ :: Γ₀) Γ₁ χ, le_rfl⟩
  | idP Γ₀ Γ₁ p => exact ⟨.idP (φ :: Γ₀) Γ₁ p, le_rfl⟩
  | @andL Γ₀ Γ₁ ψ₁ ψ₂ χ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih φ; exact ⟨.andL (Γ₀ := φ :: Γ₀) d₁', Nat.add_le_add_right hd₁' 1⟩
  | andR _ _ ih₁ ih₂ =>
    let ⟨d₁', hd₁'⟩ := ih₁ φ; let ⟨d₂', hd₂'⟩ := ih₂ φ
    exact ⟨.andR d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | @orL Γ₀ Γ₁ ψ₁ ψ₂ χ _ _ ih₁ ih₂ =>
    let ⟨d₁', hd₁'⟩ := ih₁ φ; let ⟨d₂', hd₂'⟩ := ih₂ φ
    exact ⟨.orL (Γ₀ := φ :: Γ₀) d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | orR1 _ ih => let ⟨d₁', hd₁'⟩ := ih φ; exact ⟨.orR1 d₁', Nat.add_le_add_right hd₁' 1⟩
  | orR2 _ ih => let ⟨d₁', hd₁'⟩ := ih φ; exact ⟨.orR2 d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impVarL Γ₀ Γ₁ p ψ χ hp _ ih =>
    let ⟨d₁', hd₁'⟩ := ih φ
    exact ⟨.impVarL (Γ₀ := φ :: Γ₀) (List.mem_cons_of_mem φ hp) d₁',
      Nat.add_le_add_right hd₁' 1⟩
  | @impR Γ ψ₁ ψ₂ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih φ
    let ⟨d₁'', hd₁''⟩ := d₁'.permWithHeight (List.Perm.swap ψ₁ φ Γ)
    exact ⟨.impR d₁'', Nat.add_le_add_right (hd₁''.trans hd₁') 1⟩
  | @boxImpL Γ₀ Γ₁ ψ₁ ψ₂ χ _ _ ih₁ ih₂ =>
    let ⟨d₁', hd₁'⟩ := ih₁ φ.unbox
    let ⟨d₁'', hd₁''⟩ := d₁'.permWithHeight
      (List.Perm.swap (.box ψ₁) φ.unbox (unboxContext Γ₀ ++ ψ₂ :: unboxContext Γ₁))
    let ⟨d₂', hd₂'⟩ := ih₂ φ
    exact ⟨.boxImpL (Γ₀ := φ :: Γ₀) d₁'' d₂',
      Nat.add_le_add_right (nat_max_le_max (hd₁''.trans hd₁') hd₂') 1⟩
  | @sltR Γ ψ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih φ.unbox
    let ⟨d₁'', hd₁''⟩ := d₁'.permWithHeight (List.Perm.swap (.box ψ) φ.unbox (unboxContext Γ))
    exact ⟨.sltR d₁'', Nat.add_le_add_right (hd₁''.trans hd₁') 1⟩
  | @andImpL Γ₀ Γ₁ ψ₁ ψ₂ ψ₃ δ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih φ; exact ⟨.andImpL (Γ₀ := φ :: Γ₀) d₁', Nat.add_le_add_right hd₁' 1⟩
  | @orImpL Γ₀ Γ₁ ψ₁ ψ₂ ψ₃ δ _ ih =>
    let ⟨d₁', hd₁'⟩ := ih φ; exact ⟨.orImpL (Γ₀ := φ :: Γ₀) d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impImpL Γ₀ Γ₁ ψ₁ ψ₂ ψ₃ δ _ _ ih₁ ih₂ =>
    let ⟨d₁', hd₁'⟩ := ih₁ φ; let ⟨d₂', hd₂'⟩ := ih₂ φ
    exact ⟨.impImpL (Γ₀ := φ :: Γ₀) d₁' d₂',
      Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩

/-- Left-cons weakening on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def wknCons {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (φ : ISLFormula α) : G4iSLtProof (φ :: Γ) χ :=
  (d.wknConsWithHeight φ).1

/-- Height-preserving admissibility of the weakening rule $(\mathrm{Wkn})$:
from $\Gamma_0, \Gamma_1 \Rightarrow \chi$ infer $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$
without increasing proof height. -/
noncomputable def wknWithHeight {Γ₀ Γ₁ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ Γ₁) χ) (φ : ISLFormula α) :
    { d' : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := d.wknConsWithHeight φ
  let ⟨d₂, hd₂⟩ := d₁.permWithHeight List.perm_middle.symm
  ⟨d₂, hd₂.trans hd₁⟩

/-- The weakening rule $(\mathrm{Wkn})$ at an arbitrary context split on $\mathsf{G4iSLt}$ proof
trees. -/
noncomputable def wkn {Γ₀ Γ₁ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ Γ₁) χ) (φ : ISLFormula α) : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ :=
  (d.wknWithHeight φ).1

/-- Height-preserving left list-append weakening: from $\Gamma \Rightarrow \chi$ infer
$\Delta \mathbin{+\!\!+} \Gamma \Rightarrow \chi$ without increasing height. -/
noncomputable def wknAppendLeftWithHeight {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) :
    ∀ (Δ : List (ISLFormula α)), { d' : G4iSLtProof (Δ ++ Γ) χ // d'.height ≤ d.height }
  | [] => ⟨d, le_rfl⟩
  | φ :: Δ =>
    let ⟨d₁, hd₁⟩ := d.wknAppendLeftWithHeight Δ
    let ⟨d₂, hd₂⟩ := d₁.wknConsWithHeight φ
    ⟨d₂, hd₂.trans hd₁⟩

/-- Left list-append weakening on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def wknAppendLeft {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (Δ : List (ISLFormula α)) : G4iSLtProof (Δ ++ Γ) χ :=
  (d.wknAppendLeftWithHeight Δ).1

/-- Height-preserving right list-append weakening: from $\Gamma \Rightarrow \chi$ infer
$\Gamma \mathbin{+\!\!+} \Delta \Rightarrow \chi$ without increasing height. -/
noncomputable def wknAppendRightWithHeight {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (Δ : List (ISLFormula α)) :
    { d' : G4iSLtProof (Γ ++ Δ) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := d.wknAppendLeftWithHeight Δ
  let ⟨d₂, hd₂⟩ := d₁.permWithHeight List.perm_append_comm
  ⟨d₂, hd₂.trans hd₁⟩

/-- Right list-append weakening on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def wknAppendRight {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) (Δ : List (ISLFormula α)) : G4iSLtProof (Γ ++ Δ) χ :=
  (d.wknAppendRightWithHeight Δ).1

end G4iSLtProof

/-- Weakening at an arbitrary context split for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.wkn {Γ₀ Γ₁ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv (Γ₀ ++ Γ₁) χ) (φ : ISLFormula α) : G4iSLtPrv (Γ₀ ++ φ :: Γ₁) χ :=
  let ⟨d⟩ := hprv; ⟨d.wkn φ⟩

/-- Left-cons weakening for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.wknCons {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) (φ : ISLFormula α) : G4iSLtPrv (φ :: Γ) χ :=
  let ⟨d⟩ := hprv; ⟨d.wknCons φ⟩

/-- Left list-append weakening for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.wknAppendLeft {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) (Δ : List (ISLFormula α)) : G4iSLtPrv (Δ ++ Γ) χ :=
  let ⟨d⟩ := hprv; ⟨d.wknAppendLeft Δ⟩

/-- Right list-append weakening for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.wknAppendRight {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) (Δ : List (ISLFormula α)) : G4iSLtPrv (Γ ++ Δ) χ :=
  let ⟨d⟩ := hprv; ⟨d.wknAppendRight Δ⟩

end ISLFormula

end Papers.arxiv_2309_00486

end
