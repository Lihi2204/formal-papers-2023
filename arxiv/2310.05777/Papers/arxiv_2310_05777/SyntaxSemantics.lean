module

public import Mathlib.Basic.Countable.Basic
public import Mathlib.Basic.Rel

import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic

/-!
# Syntax and Semantics of the Logic of Unknowable Truths

This module formalizes Section 2 of Jie Fan, *Unknown Truths and
Unknowable Truths* (`arXiv:2310.05777v1`):
- The recursive syntax of the language $\mathbf{LUT}$ (`Papers.arxiv_2310_05777.Formula`) over a
  propositional variable type `P` and an agent type `I`, together with its derived connectives
  (`imp`, `or`, `iff`, `bot`, `top`, the unknown-truth operator $\bullet_i \varphi$ as `unknown`,
  the dual announcement modality $\langle \psi \rangle \varphi$ as `diaAnnounce`, and epistemic
  possibility $\Diamond_i \varphi$ as `poss`), the epistemic logic fragment $\mathbf{EL}$
  (`Formula.IsEL`), and the public announcement logic fragment $\mathbf{PAL}$ (`Formula.IsPAL`).
- Relational Kripke frames (`Papers.arxiv_2310_05777.Frame`) and models
  (`Papers.arxiv_2310_05777.Model`) with explicit state domains `states : Set S`, agent
  accessibility relations `rel : I → SetRel S S`, atomic valuations `val : P → Set S`, frame
  conditions (`IsReflexive`, `IsTransitive`, `IsEuclidean`), and model restriction
  $\mathcal{M}|_\psi$ (`Model.restrictStates`, `Model.restrict`).
- The Tarskian satisfaction relation $\mathcal{M}, s \vDash \varphi$ (`Model.Satisfies`), frame
  validity (`Frame.ValidOnFrame`), validity over all reflexive frames (`Formula.Valid`), and
  satisfiability (`Formula.Satisfiable`).

## Main declarations

- `Papers.arxiv_2310_05777.Formula`: recursive syntax of $\mathbf{LUT}$ (`var`, `neg`, `and`,
  `know`, `announce`, `unknowable`).
- `Papers.arxiv_2310_05777.Formula.unknown`, `Papers.arxiv_2310_05777.Formula.diaAnnounce`,
  `Papers.arxiv_2310_05777.Formula.IsEL`, `Papers.arxiv_2310_05777.Formula.IsPAL`:
  unknown-truth operator $\bullet_i \varphi$, dual announcement $\langle \psi \rangle \varphi$,
  and the $\mathbf{EL}$ and $\mathbf{PAL}$ sublanguages.
- `Papers.arxiv_2310_05777.Frame`, `Papers.arxiv_2310_05777.Model`,
  `Papers.arxiv_2310_05777.Frame.IsReflexive`, `Papers.arxiv_2310_05777.Frame.IsTransitive`,
  `Papers.arxiv_2310_05777.Frame.IsEuclidean`: relational frames, models, and frame properties.
- `Papers.arxiv_2310_05777.Model.Satisfies`, `Papers.arxiv_2310_05777.Model.restrict`,
  `Papers.arxiv_2310_05777.Frame.ValidOnFrame`, `Papers.arxiv_2310_05777.Formula.Valid`,
  `Papers.arxiv_2310_05777.Formula.Satisfiable`: satisfaction $\mathcal{M}, s \vDash \varphi$,
  model restriction $\mathcal{M}|_\psi$, frame validity, validity $\vDash \varphi$, and
  satisfiability.

## Source correspondence

- `Unknown_Truths_and_Unknowable_Truths.tex`
  (Section 2, *Syntax and Semantics*, lines 153–214):
  - Definition 1 (lines 156–170): `Formula`, `Formula.imp`, `Formula.or`, `Formula.iff`,
    `Formula.bot`, `Formula.top`, `Formula.unknown`, `Formula.diaAnnounce`, `Formula.IsEL`,
    `Formula.IsPAL`.
  - Definition 2 (lines 172–174): `Frame`, `Model`, `Frame.IsReflexive`, `Model.IsReflexive`.
  - Definition 3 and derived semantics (lines 176–213): `Model.Satisfies`, `Model.restrict`,
    `Model.satisfies_var`, `Model.satisfies_neg`, `Model.satisfies_and`, `Model.satisfies_know`,
    `Model.satisfies_announce`, `Model.satisfies_unknowable`, `Model.satisfies_unknown`,
    `Model.satisfies_diaAnnounce`, `Frame.ValidOnFrame`, `Formula.Valid`, `Formula.Satisfiable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05777

universe u v w

/-! ### Syntax of $\mathbf{LUT}$ and Sublanguages $\mathbf{EL}$ and $\mathbf{PAL}$ -/

/-- Formulas of the logic of unknowable truths $\mathbf{LUT}$ over propositional variables `P` and
agents `I`. -/
inductive Formula (P : Type u) (I : Type v) : Type (max u v)
  /-- Atomic propositional variable $p \in \mathbf{P}$. -/
  | var (p : P) : Formula P I
  /-- Negation $\neg \varphi$. -/
  | neg (φ : Formula P I) : Formula P I
  /-- Conjunction $(\varphi \land \psi)$. -/
  | and (φ ψ : Formula P I) : Formula P I
  /-- Knowledge modality $\textit{K}_i \varphi$ ("agent $i$ knows that $\varphi$"). -/
  | know (i : I) (φ : Formula P I) : Formula P I
  /-- Public announcement modality $[\psi]\varphi$ ("after every truthful public announcement of
  $\psi$, it is the case that $\varphi$"). -/
  | announce (ψ φ : Formula P I) : Formula P I
  /-- Unknowable-truth modality $U_i \varphi$ ("$\varphi$ is an unknowable truth for agent $i$"). -/
  | unknowable (i : I) (φ : Formula P I) : Formula P I
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFormula instDecidableEqFormula.decEq

namespace Formula

variable {P : Type u} {I : Type v}

/-- Default formula `var default` when `P` is inhabited. -/
@[nolint defsWithUnderscore]
instance instInhabited [Inhabited P] : Inhabited (Formula P I) := ⟨var default⟩

/-- `Formula P I` is nontrivial whenever `P` is nonempty. -/
instance instNontrivial [Nonempty P] : Nontrivial (Formula P I) :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨⟨var p, (var p).neg, by rintro ⟨⟩⟩⟩

/-- Material implication $\varphi \to \psi := \neg(\varphi \land \neg\psi)$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : Formula P I) : Formula P I := (φ.and ψ.neg).neg

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (φ ψ : Formula P I) : φ.imp ψ = (φ.and ψ.neg).neg := rfl

/-- Disjunction $\varphi \lor \psi := \neg(\neg\varphi \land \neg\psi)$. -/
@[expose, nolint defsWithUnderscore]
def or (φ ψ : Formula P I) : Formula P I := (φ.neg.and ψ.neg).neg

/-- Definitional expansion of `Formula.or`. -/
lemma or_def (φ ψ : Formula P I) : φ.or ψ = (φ.neg.and ψ.neg).neg := rfl

/-- Material biconditional $\varphi \leftrightarrow \psi :=
(\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose, nolint defsWithUnderscore]
def iff (φ ψ : Formula P I) : Formula P I := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `Formula.iff`. -/
lemma iff_def (φ ψ : Formula P I) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Falsum $\bot := p_0 \land \neg p_0$ over an inhabited variable type `P`. -/
@[expose, nolint defsWithUnderscore]
def bot [Inhabited P] : Formula P I := (var default).and (var default).neg

/-- Definitional expansion of `Formula.bot`. -/
lemma bot_def [Inhabited P] : (bot : Formula P I) = (var default).and (var default).neg := rfl

/-- Verum $\top := \neg \bot$ over an inhabited variable type `P`. -/
@[expose, nolint defsWithUnderscore]
def top [Inhabited P] : Formula P I := bot.neg

/-- Definitional expansion of `Formula.top`. -/
lemma top_def [Inhabited P] : (top : Formula P I) = (bot : Formula P I).neg := rfl

/-- Unknown-truth abbreviation $\bullet_i \varphi := \varphi \land \neg \textit{K}_i \varphi$
("$\varphi$ is an unknown truth for agent $i$"). -/
@[expose, nolint defsWithUnderscore]
def unknown (i : I) (φ : Formula P I) : Formula P I := φ.and (know i φ).neg

/-- Definitional expansion of `Formula.unknown`. -/
lemma unknown_def (i : I) (φ : Formula P I) : φ.unknown i = φ.and (know i φ).neg := rfl

/-- Dual public announcement abbreviation $\langle \psi \rangle \varphi :=
\neg [\psi]\neg \varphi$. -/
@[expose, nolint defsWithUnderscore]
def diaAnnounce (ψ φ : Formula P I) : Formula P I := (announce ψ φ.neg).neg

/-- Definitional expansion of `Formula.diaAnnounce`. -/
lemma diaAnnounce_def (ψ φ : Formula P I) : diaAnnounce ψ φ = (announce ψ φ.neg).neg := rfl

/-- Epistemic possibility abbreviation $\Diamond_i \varphi := \neg \textit{K}_i \neg \varphi$. -/
@[expose, nolint defsWithUnderscore]
def poss (i : I) (φ : Formula P I) : Formula P I := (know i φ.neg).neg

/-- Definitional expansion of `Formula.poss`. -/
lemma poss_def (i : I) (φ : Formula P I) : φ.poss i = (know i φ.neg).neg := rfl

/-- Leftmost propositional variable occurring in a formula $\varphi \in \mathbf{LUT}$. -/
@[expose, nolint defsWithUnderscore]
def firstVar : Formula P I → P
  | .var p => p
  | .neg φ => φ.firstVar
  | .and φ _ => φ.firstVar
  | .know _ φ => φ.firstVar
  | .announce ψ _ => ψ.firstVar
  | .unknowable _ φ => φ.firstVar

/-- Formula-specific verum $p_\varphi \to p_\varphi \in \mathbf{EL}$, allowing any formula $\varphi$
to supply an $\mathbf{EL}$-tautology without requiring an external `[Inhabited P]` instance. -/
@[expose, nolint defsWithUnderscore]
def verumOf (φ : Formula P I) : Formula P I :=
  (var φ.firstVar).imp (var φ.firstVar)

/-- Definitional expansion of `Formula.verumOf`. -/
lemma verumOf_def (φ : Formula P I) : φ.verumOf = (var φ.firstVar).imp (var φ.firstVar) := rfl

/-- Predicate cutting out the epistemic logic sublanguage $\mathbf{EL}$ (formulas without
$[\psi]\varphi$ and without $U_i \varphi$). -/
@[expose, nolint defsWithUnderscore]
def IsEL : Formula P I → Prop
  | .var _ => True
  | .neg φ => φ.IsEL
  | .and φ ψ => φ.IsEL ∧ ψ.IsEL
  | .know _ φ => φ.IsEL
  | .announce _ _ => False
  | .unknowable _ _ => False

/-- Structural expansion of `Formula.IsEL`. -/
lemma isEL_def (φ : Formula P I) :
    φ.IsEL = match φ with
      | .var _ => True | .neg ψ => ψ.IsEL | .and ψ χ => ψ.IsEL ∧ χ.IsEL
      | .know _ ψ => ψ.IsEL | .announce _ _ => False | .unknowable _ _ => False := by
  cases φ <;> rfl

@[simp] theorem isEL_var (p : P) : (var p : Formula P I).IsEL := trivial
@[simp, grind =] theorem isEL_neg {φ : Formula P I} : φ.neg.IsEL ↔ φ.IsEL := Iff.rfl
@[simp, grind =] theorem isEL_and {φ ψ : Formula P I} :
    (φ.and ψ).IsEL ↔ φ.IsEL ∧ ψ.IsEL := Iff.rfl
@[simp, grind =] theorem isEL_know {i : I} {φ : Formula P I} : (know i φ).IsEL ↔ φ.IsEL := Iff.rfl
@[simp] theorem not_isEL_announce (ψ φ : Formula P I) : ¬ (announce ψ φ).IsEL := id
@[simp] theorem not_isEL_unknowable (i : I) (φ : Formula P I) :
    ¬ (unknowable i φ).IsEL := id

@[simp, grind =] theorem isEL_imp {φ ψ : Formula P I} :
    (φ.imp ψ).IsEL ↔ φ.IsEL ∧ ψ.IsEL := Iff.rfl

@[simp, grind =] theorem isEL_or {φ ψ : Formula P I} :
    (φ.or ψ).IsEL ↔ φ.IsEL ∧ ψ.IsEL := Iff.rfl

@[simp, grind =] theorem isEL_iff {φ ψ : Formula P I} :
    (φ.iff ψ).IsEL ↔ (φ.IsEL ∧ ψ.IsEL) ∧ (ψ.IsEL ∧ φ.IsEL) := Iff.rfl

@[simp] theorem isEL_bot [Inhabited P] : (bot : Formula P I).IsEL := by
  simp [bot_def]

@[simp] theorem isEL_top [Inhabited P] : (top : Formula P I).IsEL := by
  simp [top_def]

@[simp] theorem isEL_verumOf (φ : Formula P I) : φ.verumOf.IsEL :=
  ⟨trivial, trivial⟩

@[simp, grind =] theorem isEL_unknown {i : I} {φ : Formula P I} :
    (φ.unknown i).IsEL ↔ φ.IsEL := by
  simp [unknown_def]

@[simp, grind =] theorem isEL_poss {i : I} {φ : Formula P I} :
    (φ.poss i).IsEL ↔ φ.IsEL := Iff.rfl

/-- Predicate cutting out the public announcement logic sublanguage $\mathbf{PAL}$ (formulas
without $U_i \varphi$). -/
@[expose, nolint defsWithUnderscore]
def IsPAL : Formula P I → Prop
  | .var _ => True
  | .neg φ => φ.IsPAL
  | .and φ ψ => φ.IsPAL ∧ ψ.IsPAL
  | .know _ φ => φ.IsPAL
  | .announce ψ φ => ψ.IsPAL ∧ φ.IsPAL
  | .unknowable _ _ => False

/-- Structural expansion of `Formula.IsPAL`. -/
lemma isPAL_def (φ : Formula P I) :
    φ.IsPAL = match φ with
      | .var _ => True | .neg ψ => ψ.IsPAL | .and ψ χ => ψ.IsPAL ∧ χ.IsPAL
      | .know _ ψ => ψ.IsPAL | .announce ψ χ => ψ.IsPAL ∧ χ.IsPAL
      | .unknowable _ _ => False := by
  cases φ <;> rfl

@[simp] theorem isPAL_var (p : P) : (var p : Formula P I).IsPAL := trivial
@[simp, grind =] theorem isPAL_neg {φ : Formula P I} : φ.neg.IsPAL ↔ φ.IsPAL := Iff.rfl
@[simp, grind =] theorem isPAL_and {φ ψ : Formula P I} :
    (φ.and ψ).IsPAL ↔ φ.IsPAL ∧ ψ.IsPAL := Iff.rfl
@[simp, grind =] theorem isPAL_know {i : I} {φ : Formula P I} :
    (know i φ).IsPAL ↔ φ.IsPAL := Iff.rfl
@[simp, grind =] theorem isPAL_announce {ψ φ : Formula P I} :
    (announce ψ φ).IsPAL ↔ ψ.IsPAL ∧ φ.IsPAL := Iff.rfl
@[simp] theorem not_isPAL_unknowable (i : I) (φ : Formula P I) :
    ¬ (unknowable i φ).IsPAL := id

/-- Every $\mathbf{EL}$-formula belongs to $\mathbf{PAL}$. -/
theorem IsEL.isPAL {φ : Formula P I} (h : φ.IsEL) : φ.IsPAL := by
  induction φ with
  | var _ => trivial
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | know _ _ ih => exact ih h
  | announce _ _ => exact False.elim h
  | unknowable _ _ => exact False.elim h

private def encodeNat (fP : P → ℕ) (fI : I → ℕ) : Formula P I → ℕ
  | .var p => Nat.pair 0 (fP p)
  | .neg φ => Nat.pair 1 (encodeNat fP fI φ)
  | .and φ ψ => Nat.pair 2 (Nat.pair (encodeNat fP fI φ) (encodeNat fP fI ψ))
  | .know i φ => Nat.pair 3 (Nat.pair (fI i) (encodeNat fP fI φ))
  | .announce ψ φ => Nat.pair 4 (Nat.pair (encodeNat fP fI ψ) (encodeNat fP fI φ))
  | .unknowable i φ => Nat.pair 5 (Nat.pair (fI i) (encodeNat fP fI φ))

private lemma encodeNat_injective {fP : P → ℕ} {fI : I → ℕ}
    (hP : Function.Injective fP) (hI : Function.Injective fI) :
    Function.Injective (encodeNat fP fI) := by
  intro φ
  induction φ with
  | var p =>
    rintro (q | ψ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg var (hP h.2)
  | neg φ ih =>
    rintro (q | ψ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg neg (ih h.2)
  | and φ₁ φ₂ ih₁ ih₂ =>
    rintro (q | ψ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ and (ih₁ h.2.1) (ih₂ h.2.2)
  | know i φ ih =>
    rintro (q | ψ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ know (hI h.2.1) (ih h.2.2)
  | announce φ₁ φ₂ ih₁ ih₂ =>
    rintro (q | ψ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ announce (ih₁ h.2.1) (ih₂ h.2.2)
  | unknowable i φ ih =>
    rintro (q | ψ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩ | ⟨ψ₁, ψ₂⟩ | ⟨j, ψ⟩) h <;>
      simp only [encodeNat, Nat.pair_eq_pair] at h <;> cases h.1
    exact congrArg₂ unknowable (hI h.2.1) (ih h.2.2)

/-- `Formula P I` is countable whenever `P` and `I` are countable. -/
instance instCountable [Countable P] [Countable I] : Countable (Formula P I) := by
  obtain ⟨fP, hP⟩ := Countable.exists_injective_nat P
  obtain ⟨fI, hI⟩ := Countable.exists_injective_nat I
  exact Function.Injective.countable (encodeNat_injective hP hI)

end Formula

/-! ### Frames, Models, Frame Properties, and Model Restriction -/

/-- A relational Kripke frame $\langle S, \{R_i \mid i \in \mathbf{I}\} \rangle$ consisting of a
state domain `states : Set S` and an accessibility relation `rel i : SetRel S S` for each agent
`i : I`. -/
@[ext]
structure Frame (S : Type w) (I : Type v) where
  /-- Active set of states $S$ in the frame. -/
  states : Set S
  /-- Accessibility relation $R_i$ for each agent $i \in \mathbf{I}$. -/
  rel : I → SetRel S S

namespace Frame

attribute [nolint defsWithUnderscore] states rel

variable {S : Type w} {I : Type v}

/-- A frame is reflexive if every $R_i$ is reflexive on `F.states`. -/
@[expose, nolint defsWithUnderscore]
def IsReflexive (F : Frame S I) : Prop :=
  ∀ i : I, ∀ s ∈ F.states, (s, s) ∈ F.rel i

/-- Definitional expansion of `Frame.IsReflexive`. -/
lemma isReflexive_def (F : Frame S I) :
    F.IsReflexive = (∀ i : I, ∀ s ∈ F.states, (s, s) ∈ F.rel i) := rfl

@[simp, grind =] theorem isReflexive_iff {F : Frame S I} :
    F.IsReflexive ↔ ∀ i : I, ∀ s ∈ F.states, (s, s) ∈ F.rel i := Iff.rfl

/-- A frame is transitive if every $R_i$ is transitive on `F.states`. -/
@[expose, nolint defsWithUnderscore]
def IsTransitive (F : Frame S I) : Prop :=
  ∀ i : I, ∀ s ∈ F.states, ∀ t ∈ F.states, ∀ u ∈ F.states,
    (s, t) ∈ F.rel i → (t, u) ∈ F.rel i → (s, u) ∈ F.rel i

/-- Definitional expansion of `Frame.IsTransitive`. -/
lemma isTransitive_def (F : Frame S I) :
    F.IsTransitive = (∀ i : I, ∀ s ∈ F.states, ∀ t ∈ F.states, ∀ u ∈ F.states,
      (s, t) ∈ F.rel i → (t, u) ∈ F.rel i → (s, u) ∈ F.rel i) := rfl

@[simp, grind =] theorem isTransitive_iff {F : Frame S I} :
    F.IsTransitive ↔ ∀ i : I, ∀ s ∈ F.states, ∀ t ∈ F.states, ∀ u ∈ F.states,
      (s, t) ∈ F.rel i → (t, u) ∈ F.rel i → (s, u) ∈ F.rel i := Iff.rfl

/-- A frame is Euclidean if for every agent $i$ and $s, t, u \in F.\mathrm{states}$,
$s R_i t$ and $s R_i u$ imply $t R_i u$. -/
@[expose, nolint defsWithUnderscore]
def IsEuclidean (F : Frame S I) : Prop :=
  ∀ i : I, ∀ s ∈ F.states, ∀ t ∈ F.states, ∀ u ∈ F.states,
    (s, t) ∈ F.rel i → (s, u) ∈ F.rel i → (t, u) ∈ F.rel i

/-- Definitional expansion of `Frame.IsEuclidean`. -/
lemma isEuclidean_def (F : Frame S I) :
    F.IsEuclidean = (∀ i : I, ∀ s ∈ F.states, ∀ t ∈ F.states, ∀ u ∈ F.states,
      (s, t) ∈ F.rel i → (s, u) ∈ F.rel i → (t, u) ∈ F.rel i) := rfl

@[simp, grind =] theorem isEuclidean_iff {F : Frame S I} :
    F.IsEuclidean ↔ ∀ i : I, ∀ s ∈ F.states, ∀ t ∈ F.states, ∀ u ∈ F.states,
      (s, t) ∈ F.rel i → (s, u) ∈ F.rel i → (t, u) ∈ F.rel i := Iff.rfl

/-- Restriction of a frame `F` to a state subset `U ⊆ S`. -/
@[expose, nolint defsWithUnderscore]
def restrictStates (F : Frame S I) (U : Set S) : Frame S I where
  states := F.states ∩ U
  rel := F.rel

/-- Definitional expansion of `Frame.restrictStates`. -/
lemma restrictStates_def (F : Frame S I) (U : Set S) :
    F.restrictStates U = ⟨F.states ∩ U, F.rel⟩ := rfl

@[simp, grind =] theorem restrictStates_states (F : Frame S I) (U : Set S) :
    (F.restrictStates U).states = F.states ∩ U := rfl

@[simp, grind =] theorem restrictStates_rel (F : Frame S I) (U : Set S) :
    (F.restrictStates U).rel = F.rel := rfl

/-- Frame reflexivity is preserved under `Frame.restrictStates`. -/
theorem IsReflexive.restrictStates {F : Frame S I} (hF : F.IsReflexive) (U : Set S) :
    (F.restrictStates U).IsReflexive :=
  fun i s hs ↦ hF i s hs.1

/-- Frame transitivity is preserved under `Frame.restrictStates`. -/
theorem IsTransitive.restrictStates {F : Frame S I} (hF : F.IsTransitive) (U : Set S) :
    (F.restrictStates U).IsTransitive :=
  fun i s hs t ht u hu hst htu ↦ hF i s hs.1 t ht.1 u hu.1 hst htu

/-- Frame Euclidicity is preserved under `Frame.restrictStates`. -/
theorem IsEuclidean.restrictStates {F : Frame S I} (hF : F.IsEuclidean) (U : Set S) :
    (F.restrictStates U).IsEuclidean :=
  fun i s hs t ht u hu hst hsu ↦ hF i s hs.1 t ht.1 u hu.1 hst hsu

end Frame

/-- A relational Kripke model $\mathcal{M} = \langle S, \{R_i \mid i \in \mathbf{I}\}, V \rangle$
extending a `Frame S I` with a valuation `val : P → Set S`. -/
@[ext]
structure Model (S : Type w) (P : Type u) (I : Type v) extends Frame S I where
  /-- Valuation $V : \mathbf{P} \to \mathcal{P}(S)$ assigning a truth set to each variable. -/
  val : P → Set S

namespace Model

attribute [nolint defsWithUnderscore] val

variable {S : Type w} {P : Type u} {I : Type v}

/-- A model is reflexive if its underlying frame is reflexive. -/
@[expose, nolint defsWithUnderscore]
def IsReflexive (M : Model S P I) : Prop := M.toFrame.IsReflexive

/-- Definitional expansion of `Model.IsReflexive`. -/
lemma isReflexive_def (M : Model S P I) : M.IsReflexive = M.toFrame.IsReflexive := rfl

@[simp, grind =] theorem isReflexive_iff {M : Model S P I} :
    M.IsReflexive ↔ ∀ i : I, ∀ s ∈ M.states, (s, s) ∈ M.rel i := Iff.rfl

/-- A model is transitive if its underlying frame is transitive. -/
@[expose, nolint defsWithUnderscore]
def IsTransitive (M : Model S P I) : Prop := M.toFrame.IsTransitive

/-- Definitional expansion of `Model.IsTransitive`. -/
lemma isTransitive_def (M : Model S P I) : M.IsTransitive = M.toFrame.IsTransitive := rfl

@[simp, grind =] theorem isTransitive_iff {M : Model S P I} :
    M.IsTransitive ↔ ∀ i : I, ∀ s ∈ M.states, ∀ t ∈ M.states, ∀ u ∈ M.states,
      (s, t) ∈ M.rel i → (t, u) ∈ M.rel i → (s, u) ∈ M.rel i := Iff.rfl

/-- A model is Euclidean if its underlying frame is Euclidean. -/
@[expose, nolint defsWithUnderscore]
def IsEuclidean (M : Model S P I) : Prop := M.toFrame.IsEuclidean

/-- Definitional expansion of `Model.IsEuclidean`. -/
lemma isEuclidean_def (M : Model S P I) : M.IsEuclidean = M.toFrame.IsEuclidean := rfl

@[simp, grind =] theorem isEuclidean_iff {M : Model S P I} :
    M.IsEuclidean ↔ ∀ i : I, ∀ s ∈ M.states, ∀ t ∈ M.states, ∀ u ∈ M.states,
      (s, t) ∈ M.rel i → (s, u) ∈ M.rel i → (t, u) ∈ M.rel i := Iff.rfl

/-- Restriction of a model `M` to a state subset `U ⊆ S`. -/
@[expose, nolint defsWithUnderscore]
def restrictStates (M : Model S P I) (U : Set S) : Model S P I where
  toFrame := M.toFrame.restrictStates U
  val := M.val

/-- Definitional expansion of `Model.restrictStates`. -/
lemma restrictStates_def (M : Model S P I) (U : Set S) :
    M.restrictStates U = ⟨M.toFrame.restrictStates U, M.val⟩ := rfl

@[simp, grind =] theorem restrictStates_states (M : Model S P I) (U : Set S) :
    (M.restrictStates U).states = M.states ∩ U := rfl

@[simp, grind =] theorem restrictStates_rel (M : Model S P I) (U : Set S) :
    (M.restrictStates U).rel = M.rel := rfl

@[simp, grind =] theorem restrictStates_val (M : Model S P I) (U : Set S) :
    (M.restrictStates U).val = M.val := rfl

@[simp, grind =] theorem restrictStates_toFrame (M : Model S P I) (U : Set S) :
    (M.restrictStates U).toFrame = M.toFrame.restrictStates U := rfl

/-- Iterated subset restriction of a model intersects the state subsets. -/
@[simp] theorem restrictStates_restrictStates (M : Model S P I) (U₁ U₂ : Set S) :
    (M.restrictStates U₁).restrictStates U₂ = M.restrictStates (U₁ ∩ U₂) := by
  ext <;> simp [Set.inter_assoc]

/-- Model reflexivity is preserved under `Model.restrictStates`. -/
theorem IsReflexive.restrictStates {M : Model S P I} (hM : M.IsReflexive) (U : Set S) :
    (M.restrictStates U).IsReflexive :=
  Frame.IsReflexive.restrictStates hM U

/-- Model transitivity is preserved under `Model.restrictStates`. -/
theorem IsTransitive.restrictStates {M : Model S P I} (hM : M.IsTransitive) (U : Set S) :
    (M.restrictStates U).IsTransitive :=
  Frame.IsTransitive.restrictStates hM U

/-- Model Euclidicity is preserved under `Model.restrictStates`. -/
theorem IsEuclidean.restrictStates {M : Model S P I} (hM : M.IsEuclidean) (U : Set S) :
    (M.restrictStates U).IsEuclidean :=
  Frame.IsEuclidean.restrictStates hM U

/-! ### Tarskian Satisfaction and Model Restriction -/

/-- Auxiliary satisfaction relation for the $\mathbf{EL}$ sublanguage, used to define the
quantification over $\psi \in \mathbf{EL}$ in the semantics of $U_i \varphi$ by structural recursion
without circularity. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesEL (M : Model S P I) (s : S) : Formula P I → Prop
  | .var p => s ∈ M.val p
  | .neg φ => ¬ M.SatisfiesEL s φ
  | .and φ ψ => M.SatisfiesEL s φ ∧ M.SatisfiesEL s ψ
  | .know i φ => ∀ t ∈ M.states, (s, t) ∈ M.rel i → M.SatisfiesEL t φ
  | .announce _ _ => False
  | .unknowable _ _ => False

/-- Tarskian satisfaction relation $\mathcal{M}, s \vDash \varphi$ for $\mathbf{LUT}$. -/
@[expose, nolint defsWithUnderscore]
def Satisfies (M : Model S P I) (s : S) : Formula P I → Prop
  | .var p => s ∈ M.val p
  | .neg φ => ¬ M.Satisfies s φ
  | .and φ ψ => M.Satisfies s φ ∧ M.Satisfies s ψ
  | .know i φ => ∀ t ∈ M.states, (s, t) ∈ M.rel i → M.Satisfies t φ
  | .announce ψ φ => M.Satisfies s ψ → (M.restrictStates {t | M.Satisfies t ψ}).Satisfies s φ
  | .unknowable i φ =>
      M.Satisfies s φ ∧
        ∀ ψ : Formula P I, ψ.IsEL →
          (M.SatisfiesEL s ψ →
            ¬ ∀ t ∈ (M.restrictStates {u | M.SatisfiesEL u ψ}).states,
              (s, t) ∈ M.rel i →
                (M.restrictStates {u | M.SatisfiesEL u ψ}).Satisfies t φ)

/-- Structural expansion of `Model.Satisfies`. -/
lemma satisfies_def (M : Model S P I) (s : S) (φ : Formula P I) :
    M.Satisfies s φ = match φ with
      | .var p => s ∈ M.val p
      | .neg ψ => ¬ M.Satisfies s ψ
      | .and ψ χ => M.Satisfies s ψ ∧ M.Satisfies s χ
      | .know i ψ => ∀ t ∈ M.states, (s, t) ∈ M.rel i → M.Satisfies t ψ
      | .announce ψ χ =>
          M.Satisfies s ψ → (M.restrictStates {t | M.Satisfies t ψ}).Satisfies s χ
      | .unknowable i ψ =>
          M.Satisfies s ψ ∧
            ∀ χ : Formula P I, χ.IsEL →
              (M.SatisfiesEL s χ →
                ¬ ∀ t ∈ (M.restrictStates {u | M.SatisfiesEL u χ}).states,
                  (s, t) ∈ M.rel i →
                    (M.restrictStates {u | M.SatisfiesEL u χ}).Satisfies t ψ) := by
  cases φ <;> rfl

/-- On $\mathbf{EL}$-formulas, `Model.SatisfiesEL` coincides with `Model.Satisfies`. -/
theorem satisfiesEL_iff_satisfies {M : Model S P I} {s : S} {ψ : Formula P I} (hψ : ψ.IsEL) :
    M.SatisfiesEL s ψ ↔ M.Satisfies s ψ := by
  induction ψ generalizing s with
  | var _ => rfl
  | neg _ ih => exact not_congr (ih hψ)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | know i _ ih =>
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ih hψ
  | announce _ _ => exact False.elim hψ
  | unknowable _ _ => exact False.elim hψ

/-- Model restriction $\mathcal{M}|_\psi$ to $\psi$-states. -/
@[expose, nolint defsWithUnderscore]
def restrict (M : Model S P I) (ψ : Formula P I) : Model S P I :=
  M.restrictStates {t : S | M.Satisfies t ψ}

/-- Definitional expansion of `Model.restrict`. -/
lemma restrict_def (M : Model S P I) (ψ : Formula P I) :
    M.restrict ψ = M.restrictStates {t : S | M.Satisfies t ψ} := rfl

@[simp, grind =] theorem mem_restrict_states_iff {M : Model S P I} {ψ : Formula P I} {t : S} :
    t ∈ (M.restrict ψ).states ↔ t ∈ M.states ∧ M.Satisfies t ψ := Iff.rfl

@[simp, grind =] theorem restrict_rel (M : Model S P I) (ψ : Formula P I) :
    (M.restrict ψ).rel = M.rel := rfl

@[simp, grind =] theorem restrict_val (M : Model S P I) (ψ : Formula P I) :
    (M.restrict ψ).val = M.val := rfl

/-- Model reflexivity is preserved under announcement restriction $\mathcal{M}|_\psi$. -/
theorem IsReflexive.restrict {M : Model S P I} (hM : M.IsReflexive) (ψ : Formula P I) :
    (M.restrict ψ).IsReflexive :=
  hM.restrictStates _

/-- Model transitivity is preserved under announcement restriction $\mathcal{M}|_\psi$. -/
theorem IsTransitive.restrict {M : Model S P I} (hM : M.IsTransitive) (ψ : Formula P I) :
    (M.restrict ψ).IsTransitive :=
  hM.restrictStates _

/-- Model Euclidicity is preserved under announcement restriction $\mathcal{M}|_\psi$. -/
theorem IsEuclidean.restrict {M : Model S P I} (hM : M.IsEuclidean) (ψ : Formula P I) :
    (M.restrict ψ).IsEuclidean :=
  hM.restrictStates _

/-- Satisfaction clause for atomic variables: $\mathcal{M}, s \vDash p \iff s \in V(p)$. -/
@[simp, grind =] theorem satisfies_var {M : Model S P I} {s : S} {p : P} :
    M.Satisfies s (.var p) ↔ s ∈ M.val p := Iff.rfl

/-- Satisfaction clause for negation:
$\mathcal{M}, s \vDash \neg \varphi \iff \mathcal{M}, s \nvDash \varphi$. -/
@[simp, grind =] theorem satisfies_neg {M : Model S P I} {s : S} {φ : Formula P I} :
    M.Satisfies s φ.neg ↔ ¬ M.Satisfies s φ := Iff.rfl

/-- Satisfaction clause for conjunction:
$\mathcal{M}, s \vDash \varphi \land \psi \iff
\mathcal{M}, s \vDash \varphi \land \mathcal{M}, s \vDash \psi$. -/
@[simp, grind =] theorem satisfies_and {M : Model S P I} {s : S} {φ ψ : Formula P I} :
    M.Satisfies s (φ.and ψ) ↔ M.Satisfies s φ ∧ M.Satisfies s ψ := Iff.rfl

/-- Satisfaction clause for knowledge:
$\mathcal{M}, s \vDash \textit{K}_i \varphi \iff
\forall t \in S, s R_i t \to \mathcal{M}, t \vDash \varphi$. -/
@[simp, grind =] theorem satisfies_know {M : Model S P I} {s : S} {i : I} {φ : Formula P I} :
    M.Satisfies s (.know i φ) ↔ ∀ t ∈ M.states, (s, t) ∈ M.rel i → M.Satisfies t φ := Iff.rfl

/-- Satisfaction clause for public announcement:
$\mathcal{M}, s \vDash [\psi]\varphi \iff
(\mathcal{M}, s \vDash \psi \to \mathcal{M}|_\psi, s \vDash \varphi)$. -/
@[simp, grind =] theorem satisfies_announce {M : Model S P I} {s : S} {ψ φ : Formula P I} :
    M.Satisfies s (.announce ψ φ) ↔ (M.Satisfies s ψ → (M.restrict ψ).Satisfies s φ) := Iff.rfl

/-- Satisfaction clause for unknowable truth:
$\mathcal{M}, s \vDash U_i \varphi \iff
\mathcal{M}, s \vDash \varphi \text{ and } \forall \psi \in \mathbf{EL},
\mathcal{M}, s \vDash [\psi]\neg \textit{K}_i \varphi$. -/
@[simp, grind =] theorem satisfies_unknowable {M : Model S P I} {s : S} {i : I} {φ : Formula P I} :
    M.Satisfies s (.unknowable i φ) ↔
      M.Satisfies s φ ∧
        ∀ ψ : Formula P I, ψ.IsEL → M.Satisfies s (.announce ψ (.neg (.know i φ))) := by
  rw [satisfies_def]
  refine and_congr_right' (forall_congr' fun ψ ↦ imp_congr_right fun hψ ↦ ?_)
  have heq : {u : S | M.SatisfiesEL u ψ} = {u : S | M.Satisfies u ψ} := by
    ext u
    exact satisfiesEL_iff_satisfies hψ
  rw [satisfiesEL_iff_satisfies hψ, heq]
  rfl

/-- Satisfaction clause for material implication $\varphi \to \psi$. -/
@[simp, grind =] theorem satisfies_imp {M : Model S P I} {s : S} {φ ψ : Formula P I} :
    M.Satisfies s (φ.imp ψ) ↔ (M.Satisfies s φ → M.Satisfies s ψ) := by
  simp [Formula.imp_def]

/-- Satisfaction clause for disjunction $\varphi \lor \psi$. -/
@[simp, grind =] theorem satisfies_or {M : Model S P I} {s : S} {φ ψ : Formula P I} :
    M.Satisfies s (φ.or ψ) ↔ (M.Satisfies s φ ∨ M.Satisfies s ψ) := by
  simp only [Formula.or_def, satisfies_neg, satisfies_and]
  tauto

/-- Satisfaction clause for material biconditional $\varphi \leftrightarrow \psi$. -/
@[simp, grind =] theorem satisfies_iff {M : Model S P I} {s : S} {φ ψ : Formula P I} :
    M.Satisfies s (φ.iff ψ) ↔ (M.Satisfies s φ ↔ M.Satisfies s ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]
  tauto

/-- Satisfaction clause for falsum $\bot$. -/
@[simp] theorem not_satisfies_bot [Inhabited P] (M : Model S P I) (s : S) :
    ¬ M.Satisfies s Formula.bot := by
  simp [Formula.bot_def]

/-- Satisfaction clause for verum $\top$. -/
@[simp] theorem satisfies_top [Inhabited P] (M : Model S P I) (s : S) :
    M.Satisfies s Formula.top := by
  simp [Formula.top_def]

@[simp] theorem satisfies_verumOf (M : Model S P I) (s : S) (φ : Formula P I) :
    M.Satisfies s φ.verumOf := by
  simp [Formula.verumOf_def]

@[simp] theorem restrict_verumOf (M : Model S P I) (φ : Formula P I) :
    M.restrict φ.verumOf = M := by
  ext t <;> simp

/-- Computed semantics of the unknown-truth operator $\bullet_i \varphi$:
$\mathcal{M}, s \vDash \bullet_i \varphi \iff
\mathcal{M}, s \vDash \varphi \text{ and } \exists t \in S, s R_i t \land
\mathcal{M}, t \nvDash \varphi$. -/
@[simp, grind =] theorem satisfies_unknown {M : Model S P I} {s : S} {i : I} {φ : Formula P I} :
    M.Satisfies s (φ.unknown i) ↔
      M.Satisfies s φ ∧ ∃ t ∈ M.states, (s, t) ∈ M.rel i ∧ ¬ M.Satisfies t φ := by
  simp only [Formula.unknown_def, satisfies_and, satisfies_neg, satisfies_know]
  push Not
  rfl

/-- Computed semantics of the dual announcement modality $\langle \psi \rangle \varphi$:
$\mathcal{M}, s \vDash \langle \psi \rangle \varphi \iff
\mathcal{M}, s \vDash \psi \land \mathcal{M}|_\psi, s \vDash \varphi$. -/
@[simp, grind =] theorem satisfies_diaAnnounce {M : Model S P I} {s : S} {ψ φ : Formula P I} :
    M.Satisfies s (Formula.diaAnnounce ψ φ) ↔
      M.Satisfies s ψ ∧ (M.restrict ψ).Satisfies s φ := by
  simp only [Formula.diaAnnounce_def, satisfies_neg, satisfies_announce]
  push Not
  rfl

/-- Computed semantics of epistemic possibility $\Diamond_i \varphi$:
$\mathcal{M}, s \vDash \Diamond_i \varphi \iff
\exists t \in S, s R_i t \land \mathcal{M}, t \vDash \varphi$. -/
@[simp, grind =] theorem satisfies_poss {M : Model S P I} {s : S} {i : I} {φ : Formula P I} :
    M.Satisfies s (φ.poss i) ↔ ∃ t ∈ M.states, (s, t) ∈ M.rel i ∧ M.Satisfies t φ := by
  simp only [Formula.poss_def, satisfies_neg, satisfies_know]
  push Not
  rfl

/-- Composition of announcement restrictions:
$(\mathcal{M}|_\psi)|_\chi = \mathcal{M}|_{\psi \land [\psi]\chi}$. -/
@[simp] theorem restrict_restrict (M : Model S P I) (ψ χ : Formula P I) :
    (M.restrict ψ).restrict χ = M.restrict (ψ.and (.announce ψ χ)) := by
  ext t
  · simp only [mem_restrict_states_iff, satisfies_and, satisfies_announce]
    exact ⟨fun ⟨⟨ht, hψ⟩, hχ⟩ ↦ ⟨ht, hψ, fun _ ↦ hχ⟩,
      fun ⟨ht, hψ, hχ⟩ ↦ ⟨⟨ht, hψ⟩, hχ hψ⟩⟩
  · rfl
  · rfl

end Model

/-! ### Frame Validity, Validity over All Reflexive Frames, and Satisfiability -/

namespace Frame

variable {S : Type w} {P : Type u} {I : Type v}

/-- A formula $\varphi$ is *valid over a frame $F$* if for all models $\mathcal{M}$ based on $F$
and all states $s \in F.\mathrm{states}$, $\mathcal{M}, s \vDash \varphi$. -/
@[expose, nolint defsWithUnderscore]
def ValidOnFrame (F : Frame S I) (φ : Formula P I) : Prop :=
  ∀ (V : P → Set S), ∀ s ∈ F.states, (Model.mk F V).Satisfies s φ

/-- Definitional expansion of `Frame.ValidOnFrame`. -/
lemma validOnFrame_def (F : Frame S I) (φ : Formula P I) :
    F.ValidOnFrame φ = (∀ (V : P → Set S), ∀ s ∈ F.states, (Model.mk F V).Satisfies s φ) := rfl

@[simp, grind =] theorem validOnFrame_iff {F : Frame S I} {φ : Formula P I} :
    F.ValidOnFrame φ ↔ ∀ (V : P → Set S), ∀ s ∈ F.states, (Model.mk F V).Satisfies s φ :=
  Iff.rfl

end Frame

namespace Formula

variable {P : Type u} {I : Type v}

/-- A formula $\varphi$ is *valid*, denoted $\vDash \varphi$, if it is valid over all reflexive
frames of carrier universe `max u v`. -/
@[expose, nolint defsWithUnderscore]
def Valid (φ : Formula P I) : Prop :=
  ∀ ⦃S : Type (max u v)⦄ (F : Frame S I), F.IsReflexive → F.ValidOnFrame φ

/-- Definitional expansion of `Formula.Valid`. -/
lemma valid_def (φ : Formula P I) :
    φ.Valid = (∀ ⦃S : Type (max u v)⦄ (F : Frame S I), F.IsReflexive → F.ValidOnFrame φ) := rfl

@[simp, grind =] theorem valid_iff {φ : Formula P I} :
    φ.Valid ↔ ∀ ⦃S : Type (max u v)⦄ (F : Frame S I), F.IsReflexive → F.ValidOnFrame φ :=
  Iff.rfl

/-- Characterization of `Formula.Valid` in terms of all reflexive models and states. -/
theorem valid_iff_forall_models {φ : Formula P I} :
    φ.Valid ↔
      ∀ ⦃S : Type (max u v)⦄ (M : Model S P I), M.IsReflexive →
        ∀ s ∈ M.states, M.Satisfies s φ :=
  ⟨fun h _ M hM s hs ↦ h M.toFrame hM M.val s hs,
    fun h _ F hF V s hs ↦ h (Model.mk F V) hF s hs⟩

/-- Characterization of `Formula.Valid` restricted explicitly to nonempty reflexive frames. -/
theorem valid_iff_forall_nonempty_frames {φ : Formula P I} :
    φ.Valid ↔
      ∀ ⦃S : Type (max u v)⦄ (F : Frame S I), F.states.Nonempty → F.IsReflexive →
        F.ValidOnFrame φ :=
  ⟨fun h _ F _ hF ↦ h F hF, fun h _ F hF V s hs ↦ h F ⟨s, hs⟩ hF V s hs⟩

/-- Any valid formula holds at every state of any reflexive model in `Type (max u v)`. -/
theorem Valid.satisfies {S : Type (max u v)} {φ : Formula P I} (h : φ.Valid)
    (M : Model S P I) (hM : M.IsReflexive) {s : S} (hs : s ∈ M.states) :
    M.Satisfies s φ :=
  h M.toFrame hM M.val s hs

/-- A formula $\varphi$ is *satisfiable* if there exists a pointed reflexive model
$(\mathcal{M}, s)$ with $s \in \mathcal{M}.\mathrm{states}$ such that
$\mathcal{M}, s \vDash \varphi$. -/
@[expose, nolint defsWithUnderscore]
def Satisfiable (φ : Formula P I) : Prop :=
  ∃ (S : Type (max u v)) (M : Model S P I), M.IsReflexive ∧ ∃ s ∈ M.states, M.Satisfies s φ

/-- Definitional expansion of `Formula.Satisfiable`. -/
lemma satisfiable_def (φ : Formula P I) :
    φ.Satisfiable =
      (∃ (S : Type (max u v)) (M : Model S P I),
        M.IsReflexive ∧ ∃ s ∈ M.states, M.Satisfies s φ) := rfl

@[simp, grind =] theorem satisfiable_iff {φ : Formula P I} :
    φ.Satisfiable ↔
      ∃ (S : Type (max u v)) (M : Model S P I),
        M.IsReflexive ∧ ∃ s ∈ M.states, M.Satisfies s φ :=
  Iff.rfl

/-- Duality between validity of $\neg \varphi$ and satisfiability of $\varphi$:
$\nvDash \neg \varphi \iff \varphi$ is satisfiable. -/
theorem not_valid_neg_iff_satisfiable {φ : Formula P I} :
    ¬ φ.neg.Valid ↔ φ.Satisfiable := by
  rw [valid_iff_forall_models, satisfiable_iff]
  push Not
  simp only [Model.satisfies_neg, Classical.not_not]

/-- A formula $\varphi$ is not valid if and only if $\neg \varphi$ is satisfiable. -/
theorem not_valid_iff_satisfiable_neg {φ : Formula P I} :
    ¬ φ.Valid ↔ φ.neg.Satisfiable := by
  rw [valid_iff_forall_models, satisfiable_iff]
  push Not
  simp only [Model.satisfies_neg]

end Formula

end Papers.arxiv_2310_05777
