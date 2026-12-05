module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115v1,
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic

/-!
# Many-Sorted Polyadic Modal Logic

This module formalizes the syntax, Kripke semantics, Hilbert-style proof systems
$\mathbf{K}_{(S, \Sigma)}$ and $\mathbf{K}\Lambda$, and soundness for many-sorted polyadic modal
logic from Subsection 1.1 of Howlader and Liau (*Two-sorted Modal Logic for Formal and Rough
Concepts*, `arXiv:2309.04115v1`, reviewing Leuștean, Moangă, and Șerbănuță 2020):

- Many-sorted modal signatures `ManySortedSignature` and inductively defined sorted formulas
  `MSFormula sig P s` with possibility ($\sigma$) and necessity ($\sigma^\square$) modalities.
- Many-sorted relational frames `MSFrame sig`, valuations `MSValuation`, models `MSModel sig P`,
  Tarskian satisfaction `MSModel.Satisfies`, truth sets `MSModel.truthSet`, and local semantic
  consequence `SemConseq` (Definitions 1 and 2).
- Propositional tautologies `IsPropTaut`, uniform substitution `MSFormula.subst`, normal modal
  logics `MSLogic`, Hilbert derivability `MSProvable`, set derivability `MSSetProvable`, and
  consistency `MSConsistent` (Definitions 3 and 4, Figure 1).
- Soundness of $\mathbf{K}\Lambda$ on frames validating $\Lambda$ (`msProvable_sound`,
  `msSetProvable_sound`) and non-degeneracy witnesses (`isPropTaut_or_neg_self`,
  `validOnFrame_and_semConseq_nontrivial_witness`).

## Main declarations

- `ManySortedSignature`, `MSFormula`: many-sorted polyadic modal signatures and formulas.
- `MSFrame`, `MSValuation`, `MSModel`, `MSModel.Satisfies`, `MSModel.truthSet`, `SemConseq`,
  `ValidOnFrame`, `ValidOnClass`: relational frames, models, satisfaction, truth sets, and
  semantic consequence (Definitions 1 and 2).
- `IsPropTaut`, `MSFormula.subst`, `MSLogic`, `MSProvable`, `MSSetProvable`, `MSConsistent`:
  axiomatic system $\mathbf{K}\Lambda$ and syntactic consequence (Definitions 3 and 4).
- `msProvable_sound`, `msSetProvable_sound`: soundness of $\mathbf{K}\Lambda$.

## Source correspondence

- `main.tex` (Subsection 1.1, lines 150–171, Definition 1):
  `ManySortedSignature`, `MSFormula`, `MSFrame`, `MSValuation`, `MSModel`, `MSModel.Satisfies`,
  `MSModel.truthSet`.
- `main.tex` (Subsection 1.1, lines 174–179, Definition 2):
  `MSModel.SatisfiesSet`, `SemConseq`, `ValidOnFrame`, `ValidOnClass`.
- `main.tex` (Subsection 1.1, lines 181–208, Figure 1,
  Definitions 3 and 4): `IsPropTaut`, `MSFormula.subst`, `MSLogic`, `MSProvable`,
  `MSSetProvable`, `MSConsistent`.

## Formalization notes

- Definition 1 (`main.tex`, line 166) lists satisfaction clauses 1–4 for $p$, $\neg\phi$,
  $\phi_1 \wedge \phi_2$, and $\sigma(\phi_1, \ldots, \phi_n)$ while leaving the clause for the
  primitive necessity connective $\sigma^\square(\phi_1, \ldots, \phi_n)$ (line 154) implicit;
  `MSModel.Satisfies` supplies the unique clause determined by `(Dual_\sigma)` (line 188) and
  Lemma 1(a) (line 231). All proofs in this module rely only on standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u v w u'

/-- A many-sorted polyadic modal signature $(S, \Sigma)$, associating to each modality
$\sigma \in \Sigma$ an input sort tuple $(s_1, \ldots, s_n)$ and an output sort $s$. -/
structure ManySortedSignature where
  /-- The collection of sorts $S$. -/
  S : Type u
  /-- The collection of modal operators $\Sigma$. -/
  Mod : Type v
  /-- The input sort list $(s_1, \ldots, s_n)$ of each modality $\sigma$. -/
  inArity : Mod → List S
  /-- The target sort $s$ of each modality $\sigma : s_1 \ldots s_n \to s$. -/
  outSort : Mod → S

/-- The $S$-indexed family of formulas $Fm_S = \{Fm_s\}_{s \in S}$ over a many-sorted signature
`sig` and propositional variable family `P : sig.S → Type w`. -/
inductive MSFormula (sig : ManySortedSignature.{u, v}) (P : sig.S → Type w) :
    sig.S → Type (max u v w) where
  | var {s : sig.S} (p : P s) : MSFormula sig P s
  | neg {s : sig.S} (φ : MSFormula sig P s) : MSFormula sig P s
  | and {s : sig.S} (φ ψ : MSFormula sig P s) : MSFormula sig P s
  | dia (m : sig.Mod)
      (args : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i])) :
      MSFormula sig P (sig.outSort m)
  | box (m : sig.Mod)
      (args : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i])) :
      MSFormula sig P (sig.outSort m)

namespace MSFormula

variable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w} {s : sig.S}

/-- Propositional disjunction $\phi \vee \psi := \neg(\neg\phi \wedge \neg\psi)$. -/
def or (φ ψ : MSFormula sig P s) : MSFormula sig P s :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Material implication $\phi \to \psi := \neg(\phi \wedge \neg\psi)$. -/
def imp (φ ψ : MSFormula sig P s) : MSFormula sig P s :=
  .neg (.and φ (.neg ψ))

/-- Material biconditional $\phi \leftrightarrow \psi := (\phi \to \psi) \wedge (\psi \to \phi)$.
-/
def iff (φ ψ : MSFormula sig P s) : MSFormula sig P s :=
  .and (imp φ ψ) (imp ψ φ)

/-- Propositional truth $\top := p \to p$ for a designated propositional variable $p \in P_s$. -/
def topOf (p : P s) : MSFormula sig P s :=
  imp (.var p) (.var p)

/-- Propositional falsity $\bot := \neg \top$. -/
def botOf (p : P s) : MSFormula sig P s :=
  .neg (topOf p)

/-- Finite conjunction $\phi_1 \wedge \cdots \wedge \phi_n$ of a list of formulas, defaulting to
`topOf p` on the empty list. -/
def conjList (p : P s) : List (MSFormula sig P s) → MSFormula sig P s
  | [] => topOf p
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (conjList p (ψ :: rest))

/-- Simultaneous uniform substitution $\theta : \forall s,\ P_s \to Fm_s$ applied to a formula. -/
def subst (θ : ∀ s : sig.S, P s → MSFormula sig P s) {s : sig.S} :
    MSFormula sig P s → MSFormula sig P s
  | .var p => θ _ p
  | .neg φ => .neg (subst θ φ)
  | .and φ ψ => .and (subst θ φ) (subst θ ψ)
  | .dia m args => .dia m (fun i ↦ subst θ (args i))
  | .box m args => .box m (fun i ↦ subst θ (args i))

/-- Definitional expansion of propositional disjunction. -/
lemma or_def (φ ψ : MSFormula sig P s) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Definitional expansion of material implication. -/
lemma imp_def (φ ψ : MSFormula sig P s) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Definitional expansion of material biconditional. -/
lemma iff_def (φ ψ : MSFormula sig P s) :
    φ.iff ψ = .and (imp φ ψ) (imp ψ φ) := rfl

/-- Definitional expansion of propositional truth. -/
lemma topOf_def (p : P s) :
    topOf (sig := sig) p = imp (.var p) (.var p) := rfl

/-- Definitional expansion of propositional falsity. -/
lemma botOf_def (p : P s) :
    botOf (sig := sig) p = .neg (topOf p) := rfl

/-- Definitional equation for `conjList` on the empty list. -/
lemma conjList_nil (p : P s) :
    conjList (sig := sig) p [] = topOf p := rfl

/-- Definitional equation for `conjList` on a singleton list. -/
lemma conjList_singleton (p : P s) (φ : MSFormula sig P s) :
    conjList p [φ] = φ := rfl

/-- Definitional equation for `conjList` on a list of length at least two. -/
lemma conjList_cons_cons (p : P s) (φ ψ : MSFormula sig P s) (rest : List (MSFormula sig P s)) :
    conjList p (φ :: ψ :: rest) = .and φ (conjList p (ψ :: rest)) := rfl

/-- Substitution equation for variable formulas. -/
@[simp]
lemma subst_var (θ : ∀ s : sig.S, P s → MSFormula sig P s) (p : P s) :
    (MSFormula.var p).subst θ = θ s p := rfl

/-- Substitution equation for negated formulas. -/
@[simp]
lemma subst_neg (θ : ∀ s : sig.S, P s → MSFormula sig P s) (φ : MSFormula sig P s) :
    φ.neg.subst θ = (φ.subst θ).neg := rfl

/-- Substitution equation for conjunctions. -/
@[simp]
lemma subst_and (θ : ∀ s : sig.S, P s → MSFormula sig P s) (φ ψ : MSFormula sig P s) :
    (φ.and ψ).subst θ = (φ.subst θ).and (ψ.subst θ) := rfl

/-- Substitution equation for possibility modalities. -/
@[simp]
lemma subst_dia (θ : ∀ s : sig.S, P s → MSFormula sig P s) (m : sig.Mod)
    (args : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i])) :
    (MSFormula.dia m args).subst θ = .dia m (fun i ↦ (args i).subst θ) := rfl

/-- Substitution equation for necessity modalities. -/
@[simp]
lemma subst_box (θ : ∀ s : sig.S, P s → MSFormula sig P s) (m : sig.Mod)
    (args : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i])) :
    (MSFormula.box m args).subst θ = .box m (fun i ↦ (args i).subst θ) := rfl

end MSFormula

/-- A many-sorted relational frame $\mathfrak{F} = (\{W_s\}_{s \in S}, \{R_\sigma\}_{\sigma \in
\Sigma})$ with nonempty sort domains $W_s$ and accessibility relations
$R_\sigma \subseteq W_s \times W_{s_1} \times \cdots \times W_{s_n}$. -/
structure MSFrame (sig : ManySortedSignature.{u, v}) where
  /-- Domain $W_s$ for each sort $s \in S$. -/
  W : sig.S → Type u'
  /-- Every sort domain $W_s$ is nonempty. -/
  nonempty : ∀ s : sig.S, Nonempty (W s)
  /-- Accessibility relation $R_\sigma$ for each modality $\sigma$. -/
  rel : ∀ m : sig.Mod, Set (W (sig.outSort m) ×
    (∀ i : Fin (sig.inArity m).length, W ((sig.inArity m)[i])))

instance instNonemptyMSFrameW {sig : ManySortedSignature.{u, v}}
    (F : MSFrame.{u, v, u'} sig) (s : sig.S) :
    Nonempty (F.W s) :=
  F.nonempty s

/-- A valuation $v = \{v_s\}_{s \in S}$ on a many-sorted frame `F`, mapping each propositional
variable $p \in P_s$ to a subset of $F.W\, s$. -/
def MSValuation (sig : ManySortedSignature.{u, v}) (P : sig.S → Type w)
    (F : MSFrame.{u, v, u'} sig) :=
  ∀ s : sig.S, P s → Set (F.W s)

/-- A many-sorted relational model $\mathfrak{M} = (\mathfrak{F}, v)$. -/
structure MSModel (sig : ManySortedSignature.{u, v}) (P : sig.S → Type w) where
  /-- Underlying many-sorted relational frame. -/
  frame : MSFrame.{u, v, u'} sig
  /-- Propositional variable valuation. -/
  val : MSValuation sig P frame

namespace MSModel

variable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w}

/-- Definition 1 (`satisfiction`): Tarskian satisfaction $\mathfrak{M}, w \models_s \phi$ for a
many-sorted model $\mathfrak{M}$, world $w \in W_s$, and formula $\phi \in Fm_s$ (with clause 5
for $\sigma^\square$ supplied from `(Dual_\sigma)`, `main.tex` lines 166, 188, and 231). -/
def Satisfies (M : MSModel.{u, v, w, u'} sig P) {s : sig.S} (w : M.frame.W s) :
    MSFormula sig P s → Prop
  | .var p => w ∈ M.val s p
  | .neg φ => ¬ Satisfies M w φ
  | .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .dia m args =>
      ∃ ws, (w, ws) ∈ M.frame.rel m ∧ ∀ i, Satisfies M (ws i) (args i)
  | .box m args =>
      ∀ ws, (w, ws) ∈ M.frame.rel m → ∃ i, Satisfies M (ws i) (args i)

/-- Satisfaction of a propositional variable. -/
@[simp]
theorem satisfies_var {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {p : P s} : M.Satisfies w (.var p) ↔ w ∈ M.val s p := Iff.rfl

/-- Satisfaction of a negated formula. -/
@[simp]
theorem satisfies_neg {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {φ : MSFormula sig P s} : M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := Iff.rfl

/-- Satisfaction of a conjunction. -/
@[simp]
theorem satisfies_and {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {φ ψ : MSFormula sig P s} :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := Iff.rfl

/-- Satisfaction of a possibility modality. -/
theorem satisfies_dia {M : MSModel.{u, v, w, u'} sig P} {m : sig.Mod}
    {w : M.frame.W (sig.outSort m)}
    {args : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i])} :
    M.Satisfies w (.dia m args) ↔
      ∃ ws, (w, ws) ∈ M.frame.rel m ∧ ∀ i, M.Satisfies (ws i) (args i) := Iff.rfl

/-- Satisfaction of a necessity modality. -/
theorem satisfies_box {M : MSModel.{u, v, w, u'} sig P} {m : sig.Mod}
    {w : M.frame.W (sig.outSort m)}
    {args : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i])} :
    M.Satisfies w (.box m args) ↔
      ∀ ws, (w, ws) ∈ M.frame.rel m → ∃ i, M.Satisfies (ws i) (args i) := Iff.rfl

/-- Satisfaction of a disjunction. -/
@[simp]
theorem satisfies_or {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {φ ψ : MSFormula sig P s} :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  simp only [MSFormula.or, satisfies_neg, satisfies_and]
  tauto

/-- Satisfaction of a material implication. -/
@[simp]
theorem satisfies_imp {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {φ ψ : MSFormula sig P s} :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by
  simp only [MSFormula.imp, satisfies_neg, satisfies_and]
  tauto

/-- Satisfaction of a material biconditional. -/
@[simp]
theorem satisfies_iff {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {φ ψ : MSFormula sig P s} :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  simp only [MSFormula.iff, satisfies_and, satisfies_imp]
  tauto

/-- Satisfaction of propositional truth. -/
@[simp]
theorem satisfies_topOf {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {p : P s} : M.Satisfies w (MSFormula.topOf p) := by
  simp [MSFormula.topOf]

/-- Non-satisfaction of propositional falsity. -/
@[simp]
theorem not_satisfies_botOf {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {p : P s} : ¬ M.Satisfies w (MSFormula.botOf p) := by
  simp [MSFormula.botOf]

/-- Satisfaction of a finite list conjunction. -/
theorem satisfies_conjList_iff {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {p : P s} {L : List (MSFormula sig P s)} :
    M.Satisfies w (MSFormula.conjList p L) ↔ ∀ φ ∈ L, M.Satisfies w φ := by
  induction L with
  | nil => simp [MSFormula.conjList]
  | cons φ tl ih =>
    cases tl with
    | nil => simp [MSFormula.conjList]
    | cons ψ rest =>
      simp only [MSFormula.conjList, satisfies_and, List.mem_cons, forall_eq_or_imp] at ih ⊢
      exact and_congr_right fun _ ↦ ih

/-- The truth set $[[\phi]]_{\mathfrak{M}} = \{w \in W_s \mid \mathfrak{M}, w \models_s \phi\}$. -/
def truthSet (M : MSModel.{u, v, w, u'} sig P) {s : sig.S} (φ : MSFormula sig P s) :
    Set (M.frame.W s) :=
  {w : M.frame.W s | M.Satisfies w φ}

/-- Definitional expansion of `truthSet`. -/
lemma truthSet_def (M : MSModel.{u, v, w, u'} sig P) {s : sig.S} (φ : MSFormula sig P s) :
    M.truthSet φ = {w : M.frame.W s | M.Satisfies w φ} := rfl

/-- Membership characterization for `truthSet`. -/
@[simp, grind =]
theorem mem_truthSet_iff {M : MSModel.{u, v, w, u'} sig P} {s : sig.S} {w : M.frame.W s}
    {φ : MSFormula sig P s} : w ∈ M.truthSet φ ↔ M.Satisfies w φ := Iff.rfl

/-- Definition 2: satisfaction of a set of formulas $\Phi_s$ at world $w$ in $\mathfrak{M}$. -/
def SatisfiesSet (M : MSModel.{u, v, w, u'} sig P) {s : sig.S} (w : M.frame.W s)
    (Φ : Set (MSFormula sig P s)) : Prop :=
  ∀ φ ∈ Φ, M.Satisfies w φ

end MSModel

section Semantics

variable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w}

/-- Definition 2: local semantic consequence $\Phi_s \models^{\mathcal{C}}_s \phi$ over a class
of models $\mathcal{C}$ (represented as a predicate `C : MSModel sig P → Prop`). -/
def SemConseq (C : MSModel.{u, v, w, u'} sig P → Prop) {s : sig.S}
    (Φ : Set (MSFormula sig P s)) (φ : MSFormula sig P s) : Prop :=
  ∀ M : MSModel.{u, v, w, u'} sig P, C M → ∀ w : M.frame.W s,
    M.SatisfiesSet w Φ → M.Satisfies w φ

/-- Validity of a formula $\phi \in Fm_s$ in a single frame $\mathfrak{F}$. -/
def ValidOnFrame (F : MSFrame.{u, v, u'} sig) {s : sig.S} (φ : MSFormula sig P s) : Prop :=
  ∀ (v : MSValuation sig P F) (w : F.W s), (MSModel.mk F v).Satisfies w φ

/-- Local semantic consequence $\Phi_s \models^{\mathfrak{F}}_s \phi$ over all models based on
a frame $\mathfrak{F}$. -/
def FrameSemConseq (F : MSFrame.{u, v, u'} sig) {s : sig.S}
    (Φ : Set (MSFormula sig P s)) (φ : MSFormula sig P s) : Prop :=
  SemConseq (fun M ↦ M.frame = F) Φ φ

/-- Validity $\mathcal{C} \models_s \phi$ over a class of models $\mathcal{C}$. -/
def ValidOnClass (C : MSModel.{u, v, w, u'} sig P → Prop) {s : sig.S}
    (φ : MSFormula sig P s) : Prop :=
  SemConseq C ∅ φ

end Semantics

section ProofSystem

variable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w}

/-- A Boolean truth assignment `b : MSFormula sig P s → Bool` respects propositional connectives
$\neg$ and $\wedge$. -/
structure IsBoolVal {s : sig.S} (b : MSFormula sig P s → Bool) : Prop where
  neg : ∀ φ : MSFormula sig P s, b φ.neg = !(b φ)
  and : ∀ φ ψ : MSFormula sig P s, b (φ.and ψ) = (b φ && b ψ)

lemma IsBoolVal.or {s : sig.S} {b : MSFormula sig P s → Bool} (hb : IsBoolVal b)
    (φ ψ : MSFormula sig P s) : b (φ.or ψ) = (b φ || b ψ) := by
  simp [MSFormula.or, hb.neg, hb.and]

lemma IsBoolVal.imp {s : sig.S} {b : MSFormula sig P s → Bool} (hb : IsBoolVal b)
    (φ ψ : MSFormula sig P s) : b (φ.imp ψ) = (!(b φ) || b ψ) := by
  simp [MSFormula.imp, hb.neg, hb.and, Bool.not_and]

lemma IsBoolVal.iff {s : sig.S} {b : MSFormula sig P s → Bool} (hb : IsBoolVal b)
    (φ ψ : MSFormula sig P s) : b (φ.iff ψ) = (b φ == b ψ) := by
  simp only [MSFormula.iff, hb.and, hb.imp]
  cases b φ <;> cases b ψ <;> rfl

/-- Propositional tautology predicate `(PL)` on `MSFormula sig P s`: `φ` evaluates to `true`
under every Boolean-respecting truth assignment. -/
def IsPropTaut {s : sig.S} (φ : MSFormula sig P s) : Prop :=
  ∀ b : MSFormula sig P s → Bool, IsBoolVal b → b φ = true

lemma isPropTaut_subst {s : sig.S} (θ : ∀ s : sig.S, P s → MSFormula sig P s)
    {φ : MSFormula sig P s} (h : IsPropTaut φ) : IsPropTaut (φ.subst θ) := by
  intro b hb
  exact h (fun ψ ↦ b (ψ.subst θ)) ⟨fun ψ ↦ hb.neg _, fun ψ₁ ψ₂ ↦ hb.and _ _⟩

lemma isPropTaut_valid {s : sig.S} {φ : MSFormula sig P s} (h : IsPropTaut φ)
    (M : MSModel.{u, v, w, u'} sig P) (w : M.frame.W s) : M.Satisfies w φ := by
  classical
  have hb : IsBoolVal (fun ψ : MSFormula sig P s ↦ decide (M.Satisfies w ψ)) :=
    ⟨fun ψ ↦ by simp, fun ψ₁ ψ₂ ↦ by simp⟩
  exact of_decide_eq_true (h _ hb)

/-- An $S$-sorted set of modal axioms $\Lambda \subseteq Fm_S$ (Definition 3). -/
def MSLogic (sig : ManySortedSignature.{u, v}) (P : sig.S → Type w) :=
  ∀ s : sig.S, Set (MSFormula sig P s)

/-- Hilbert-style derivability $\vdash_s^{\mathbf{K}\Lambda} \phi$ in the normal modal logic
$\mathbf{K}\Lambda$ (Figure 1 and Definitions 3–4). -/
inductive MSProvable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w}
    (Λ : MSLogic sig P) : {s : sig.S} → MSFormula sig P s → Prop where
  | pl {s : sig.S} {φ : MSFormula sig P s} (h : IsPropTaut φ) : MSProvable Λ φ
  | k_ax (m : sig.Mod) (i : Fin (sig.inArity m).length)
      (args : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j]))
      (ψ : MSFormula sig P ((sig.inArity m)[i])) :
      MSProvable Λ
        ((@MSFormula.box sig P m (Function.update args i ((args i).imp ψ))).imp
          ((@MSFormula.box sig P m args).imp
            (@MSFormula.box sig P m (Function.update args i ψ))))
  | dual_ax (m : sig.Mod)
      (args : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j])) :
      MSProvable Λ
        ((@MSFormula.dia sig P m args).iff (@MSFormula.box sig P m (fun j ↦ (args j).neg)).neg)
  | axiom_subst {s : sig.S} {ax : MSFormula sig P s} (hax : ax ∈ Λ s)
      (θ : ∀ s' : sig.S, P s' → MSFormula sig P s') :
      MSProvable Λ (ax.subst θ)
  | mp {s : sig.S} {φ ψ : MSFormula sig P s}
      (h1 : MSProvable Λ φ) (h2 : MSProvable Λ (φ.imp ψ)) : MSProvable Λ ψ
  | ug (m : sig.Mod) (i : Fin (sig.inArity m).length)
      (args : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j]))
      (h : MSProvable Λ (args i)) :
      MSProvable Λ (@MSFormula.box sig P m args)

/-- Definition 4: $\Phi \vdash_s^{\mathbf{K}\Lambda} \phi$ iff there exists a finite list
$[\phi_1, \ldots, \phi_n]$ of elements of $\Phi$ such that
$\vdash_s^{\mathbf{K}\Lambda} (\phi_1 \wedge \cdots \wedge \phi_n) \to \phi$. -/
def MSSetProvable (Λ : MSLogic sig P) [∀ s, Nonempty (P s)] {s : sig.S}
    (Φ : Set (MSFormula sig P s)) (φ : MSFormula sig P s) : Prop :=
  ∃ L : List (MSFormula sig P s), (∀ ψ ∈ L, ψ ∈ Φ) ∧
    MSProvable Λ ((MSFormula.conjList (Classical.arbitrary (P s)) L).imp φ)

/-- Definition 4: $\Phi \subseteq Fm_s$ is $\mathbf{K}\Lambda$-consistent if $\bot$ is not
provable from $\Phi$. -/
def MSConsistent (Λ : MSLogic sig P) [∀ s, Nonempty (P s)] {s : sig.S}
    (Φ : Set (MSFormula sig P s)) : Prop :=
  ¬ MSSetProvable Λ Φ (MSFormula.botOf (Classical.arbitrary (P s)))

/-- Soundness of $\mathbf{K}\Lambda$ on any frame validating all axioms in $\Lambda$. -/
theorem msProvable_sound {Λ : MSLogic sig P} {F : MSFrame.{u, v, u'} sig}
    (hΛ : ∀ s (ax : MSFormula sig P s), ax ∈ Λ s → ValidOnFrame F ax)
    {s : sig.S} {φ : MSFormula sig P s} (h : MSProvable Λ φ) :
    ValidOnFrame F φ := by
  induction h with
  | pl htaut =>
    intro v w
    exact isPropTaut_valid htaut ⟨F, v⟩ w
  | k_ax m i args ψ =>
    intro v w
    rw [MSModel.satisfies_imp, MSModel.satisfies_imp]
    intro himp hbox ws hrel
    by_cases hi : (MSModel.mk F v).Satisfies (ws i) (args i)
    · obtain ⟨j, hj⟩ := himp ws hrel
      by_cases hji : j = i
      · subst hji
        refine ⟨j, ?_⟩
        simp only [Function.update, dite_true, MSModel.satisfies_imp] at hj ⊢
        exact hj hi
      · refine ⟨j, ?_⟩
        simp only [Function.update, dite_eq_right hji] at hj ⊢
        exact hj
    · obtain ⟨j, hj⟩ := hbox ws hrel
      by_cases hji : j = i
      · subst hji
        exact absurd hj hi
      · refine ⟨j, ?_⟩
        simp only [Function.update, dite_eq_right hji]
        exact hj
  | dual_ax m args =>
    intro v w
    simp only [MSModel.satisfies_iff, MSModel.Satisfies, not_forall, not_exists, not_not]
    exact exists_congr fun _ ↦ exists_prop.symm
  | axiom_subst hax θ =>
    intro v w
    let v' : MSValuation sig P F := fun s' p ↦ {u | (MSModel.mk F v).Satisfies u (θ s' p)}
    have hsubst : ∀ {s' : sig.S} (χ : MSFormula sig P s') (u : F.W s'),
        (MSModel.mk F v).Satisfies u (χ.subst θ) ↔ (MSModel.mk F v').Satisfies u χ := by
      intro s' χ
      induction χ with
      | var p => intro u; rfl
      | neg χ ih => intro u; simp [ih]
      | and χ₁ χ₂ ih₁ ih₂ => intro u; simp [ih₁, ih₂]
      | dia m args ih =>
        intro u
        simp only [MSFormula.subst, MSModel.Satisfies]
        exact exists_congr fun ws ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ih j (ws j)
      | box m args ih =>
        intro u
        simp only [MSFormula.subst, MSModel.Satisfies]
        exact forall₂_congr fun ws _ ↦ exists_congr fun j ↦ ih j (ws j)
    exact (hsubst _ w).mpr (hΛ _ _ hax v' w)
  | mp _ _ ih1 ih2 =>
    intro v w
    exact (MSModel.satisfies_imp.mp (ih2 v w)) (ih1 v w)
  | ug m i args _ ih =>
    intro v w ws hrel
    exact ⟨i, ih v (ws i)⟩

/-- Soundness of set derivability $\Phi \vdash_s^{\mathbf{K}\Lambda} \phi$. -/
theorem msSetProvable_sound [∀ s, Nonempty (P s)] {Λ : MSLogic sig P}
    {F : MSFrame.{u, v, u'} sig}
    (hΛ : ∀ s (ax : MSFormula sig P s), ax ∈ Λ s → ValidOnFrame F ax)
    {s : sig.S} {Φ : Set (MSFormula sig P s)} {φ : MSFormula sig P s}
    (h : MSSetProvable Λ Φ φ) :
    FrameSemConseq F Φ φ := by
  rcases h with ⟨L, hLΦ, hprov⟩
  intro M hMF w hΦ
  subst hMF
  have hvalid := msProvable_sound hΛ hprov M.val w
  rw [MSModel.satisfies_imp, MSModel.satisfies_conjList_iff] at hvalid
  exact hvalid (fun ψ hψ ↦ hΦ ψ (hLΦ ψ hψ))

private def constBoolVal (v : Bool) : ∀ {s : sig.S}, MSFormula sig P s → Bool
  | _, .var _ => v
  | _, .neg φ => !(constBoolVal v φ)
  | _, .and φ ψ => constBoolVal v φ && constBoolVal v ψ
  | _, .dia _ _ => v
  | _, .box _ _ => v

/-- Every sort admits a concrete Boolean-respecting valuation on `MSFormula sig P s`. -/
theorem exists_isBoolVal {s : sig.S} :
    ∃ b : MSFormula sig P s → Bool, IsBoolVal b :=
  ⟨constBoolVal (sig := sig) (P := P) true, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- When sort `s` has at least one propositional variable, there exist two distinct
Boolean-respecting valuations on `MSFormula sig P s`. -/
theorem exists_distinct_isBoolVal {s : sig.S} [Nonempty (P s)] :
    ∃ b₁ b₂ : MSFormula sig P s → Bool, IsBoolVal b₁ ∧ IsBoolVal b₂ ∧ b₁ ≠ b₂ := by
  refine ⟨constBoolVal (sig := sig) (P := P) true, constBoolVal (sig := sig) (P := P) false,
    ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  intro h
  have hp := congrFun h (MSFormula.var (Classical.arbitrary (P s)))
  exact Bool.noConfusion hp

/-- For any propositional variable `p`, the law of excluded middle `p ∨ ¬p` is a propositional
tautology while `p` itself is not, witnessing nontriviality of `IsPropTaut`. -/
theorem isPropTaut_or_neg_self {s : sig.S} (p : P s) :
    IsPropTaut ((MSFormula.var p).or (.neg (.var p))) ∧
      ¬ IsPropTaut (MSFormula.var (sig := sig) p) := by
  refine ⟨fun b hb ↦ ?_, fun h ↦ ?_⟩
  · simp only [hb.or, hb.neg, Bool.or_not_self]
  · have hfalse : IsBoolVal (constBoolVal (sig := sig) (P := P) (s := s) false) :=
      ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    exact Bool.noConfusion (h _ hfalse)

/-- Unconditional two-world witness showing that `ValidOnFrame` and `SemConseq` are inhabited
and nontrivial on a frame with two distinct worlds and nontrivial accessibility. -/
theorem validOnFrame_and_semConseq_nontrivial_witness {s : sig.S} (p : P s) :
    ∃ F : MSFrame.{u, v, u'} sig,
      ValidOnFrame F ((MSFormula.var p).or (.neg (.var p))) ∧
      ¬ ValidOnFrame F (MSFormula.var (sig := sig) p) ∧
      SemConseq (fun _ : MSModel.{u, v, w, u'} sig P ↦ True)
        {MSFormula.var p} ((MSFormula.var p).or (.neg (.var p))) ∧
      ¬ SemConseq (fun _ : MSModel.{u, v, w, u'} sig P ↦ True)
        (∅ : Set (MSFormula sig P s)) (MSFormula.var p) := by
  let F : MSFrame.{u, v, u'} sig :=
    { W := fun _ ↦ ULift.{u'} (Fin 2)
      nonempty := fun _ ↦ ⟨ULift.up 0⟩
      rel := fun _ ↦ {(w, ws) | w.down = 0 ∧ ∀ i, (ws i).down = 1} }
  let v₀ : MSValuation sig P F := fun _ _ ↦ {ULift.up 0}
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro v w
    rw [MSModel.satisfies_or, MSModel.satisfies_neg]
    exact Classical.em _
  · intro hval
    have h1 : ULift.up (1 : Fin 2) = ULift.up (0 : Fin 2) := hval v₀ (ULift.up 1)
    exact absurd (congrArg ULift.down h1) (by decide)
  · intro M _ w hΦ
    rw [MSModel.satisfies_or]
    exact Or.inl (hΦ _ rfl)
  · intro hsem
    have h1 : ULift.up (1 : Fin 2) = ULift.up (0 : Fin 2) :=
      hsem (MSModel.mk F v₀) trivial (ULift.up 1) (fun _ hf ↦ False.elim hf)
    exact absurd (congrArg ULift.down h1) (by decide)

end ProofSystem

end Papers.arxiv_2309_04115
