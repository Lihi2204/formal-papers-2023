module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v3), https://arxiv.org/abs/2307.09561v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

/-!
# Classical Description Logic $\mathcal{ALC}$

Syntax and set-theoretic relational semantics of classical $\mathcal{ALC}$ concepts, assertions,
ABoxes, TBoxes, knowledge bases, consistency, acyclicity, well-founded complete unravelling, and
model expansion.

## Main declarations

- `ALCConcept`, `ALCInterpretation`, `ALCConcept.eval`, `ALCAssertion`, `ALCABox`,
  `ALCTBoxAxiom`, `ALCTBox`, `ALCKnowledgeBase`, `ALCInterpretation.IsModel`, `ALCIsConsistentKB`,
  `ALCIsConsistentABox`, `ALCIsConsistentTBox`
- `ALCConceptDef`, `ALCTBoxOfDefs`, `ALCConcept.Mentions`, `DirectlyUses`, `Uses`,
  `IsAcyclicTBox`, `IsCompletelyUnravelledTBox`, `wellFounded_directDep`, `unravelConcept`,
  `unravelTBox`, `isCompletelyUnravelledTBox_unravelTBox`,
  `satisfiesTBoxOfDefs_unravelTBox_iff`, `ALCInterpretation.expandWithTBox`,
  `satisfiesTBoxOfDefs_expandWithTBox`

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 2.1 (lines 88–136).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09561

universe x u v w

section SyntaxAndSemantics

/-- Concept descriptions of classical $\mathcal{ALC}$ over atomic concepts `C` and roles `R`. -/
inductive ALCConcept (C : Type u) (R : Type v) : Type (max u v)
  | atom : C → ALCConcept C R
  | top : ALCConcept C R
  | bot : ALCConcept C R
  | and : ALCConcept C R → ALCConcept C R → ALCConcept C R
  | or : ALCConcept C R → ALCConcept C R → ALCConcept C R
  | neg : ALCConcept C R → ALCConcept C R
  | existsRel : R → ALCConcept C R → ALCConcept C R
  | forallRel : R → ALCConcept C R → ALCConcept C R
  deriving DecidableEq, Repr

namespace ALCConcept

/-- Default $\mathcal{ALC}$ concept description $\top$. -/
instance instInhabited (C : Type u) (R : Type v) : Inhabited (ALCConcept C R) := ⟨.top⟩
/-- The type of $\mathcal{ALC}$ concept descriptions is nontrivial ($\top \ne \bot$). -/
instance instNontrivial (C : Type u) (R : Type v) : Nontrivial (ALCConcept C R) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩
/-- Structural size of an $\mathcal{ALC}$ concept description. -/
@[expose] def size {C : Type u} {R : Type v} : ALCConcept C R → ℕ
  | .atom _ | .top | .bot => 1
  | .and C₁ C₂ | .or C₁ C₂ => size C₁ + size C₂ + 1
  | .neg C₁ | .existsRel _ C₁ | .forallRel _ C₁ => size C₁ + 1
/-- Every $\mathcal{ALC}$ concept description has positive structural size. -/
theorem size_pos {C : Type u} {R : Type v} (C₁ : ALCConcept C R) : 0 < C₁.size := by
  cases C₁ <;> simp [size]

end ALCConcept

/-- An interpretation $\mathrm{I} = (\Delta^{\mathrm{I}}, \cdot^{\mathrm{I}})$ of $\mathcal{ALC}$
over atomic concepts `C` and roles `R`. -/
structure ALCInterpretation (C : Type u) (R : Type v) : Type (max u v (w + 1)) where
  /-- Non-empty interpretation domain $\Delta^{\mathrm{I}}$. -/
  domain : Type w
  /-- Non-emptiness witness for $\Delta^{\mathrm{I}}$. -/
  nonempty_domain : Nonempty domain
  /-- Atomic concept interpretation $A^{\mathrm{I}} \subseteq \Delta^{\mathrm{I}}$. -/
  conceptVal : C → Set domain
  /-- Role interpretation $r^{\mathrm{I}} \subseteq \Delta^{\mathrm{I}} \times \Delta^{\mathrm{I}}$.
  -/
  roleVal : R → Set (domain × domain)

/-- Non-emptiness instance for the domain of an `ALCInterpretation`. -/
instance ALCInterpretation.instNonemptyDomain {C : Type u} {R : Type v}
    (I : ALCInterpretation.{u, v, w} C R) : Nonempty I.domain := I.nonempty_domain

namespace ALCConcept

variable {C : Type u} {R : Type v} (I : ALCInterpretation.{u, v, w} C R)

/-- Extension $C^{\mathrm{I}} \subseteq \Delta^{\mathrm{I}}$ of an $\mathcal{ALC}$ concept $C$ in
$\mathrm{I}$. -/
@[expose] def eval : ALCConcept C R → Set I.domain
  | .atom A => I.conceptVal A | .top => Set.univ | .bot => ∅
  | .and C₁ C₂ => eval C₁ ∩ eval C₂ | .or C₁ C₂ => eval C₁ ∪ eval C₂
  | .neg C₁ => (eval C₁)ᶜ
  | .existsRel r C₁ => {d : I.domain | ∃ e : I.domain, (d, e) ∈ I.roleVal r ∧ e ∈ eval C₁}
  | .forallRel r C₁ => {d : I.domain | ∀ e : I.domain, (d, e) ∈ I.roleVal r → e ∈ eval C₁}
/-- Structural match expansion of `ALCConcept.eval`. -/
lemma eval_def (C₁ : ALCConcept C R) : C₁.eval I = match C₁ with
    | .atom A => I.conceptVal A | .top => Set.univ | .bot => ∅
    | .and D₁ D₂ => D₁.eval I ∩ D₂.eval I | .or D₁ D₂ => D₁.eval I ∪ D₂.eval I
    | .neg D₁ => (D₁.eval I)ᶜ
    | .existsRel r D₁ => {d : I.domain | ∃ e : I.domain, (d, e) ∈ I.roleVal r ∧ e ∈ D₁.eval I}
    | .forallRel r D₁ => {d : I.domain | ∀ e : I.domain, (d, e) ∈ I.roleVal r → e ∈ D₁.eval I} := by
  cases C₁ <;> rfl
/-- Semantic clause for atomic concepts: $A^{\mathrm{I}} = \mathrm{I}.\mathrm{conceptVal}(A)$. -/
@[simp, grind =] theorem eval_atom (A : C) :
    (ALCConcept.atom A : ALCConcept C R).eval I = I.conceptVal A := rfl
/-- Semantic clause for $\top$: $\top^{\mathrm{I}} = \Delta^{\mathrm{I}}$. -/
@[simp, grind =] theorem eval_top : (ALCConcept.top : ALCConcept C R).eval I = Set.univ := rfl
/-- Semantic clause for $\bot$: $\bot^{\mathrm{I}} = \varnothing$. -/
@[simp, grind =] theorem eval_bot : (ALCConcept.bot : ALCConcept C R).eval I = ∅ := rfl
/-- Semantic clause for conjunction $(C_1 \wedge C_2)^{\mathrm{I}}$. -/
@[simp, grind =] theorem eval_and (C₁ C₂ : ALCConcept C R) :
    (C₁.and C₂).eval I = C₁.eval I ∩ C₂.eval I := rfl
/-- Semantic clause for disjunction $(C_1 \vee C_2)^{\mathrm{I}}$. -/
@[simp, grind =] theorem eval_or (C₁ C₂ : ALCConcept C R) :
    (C₁.or C₂).eval I = C₁.eval I ∪ C₂.eval I := rfl
/-- Semantic clause for negation $(\neg C_1)^{\mathrm{I}}$. -/
@[simp, grind =] theorem eval_neg (C₁ : ALCConcept C R) : C₁.neg.eval I = (C₁.eval I)ᶜ := rfl
/-- Semantic clause for existential restriction $\exists r. C_1$. -/
@[simp, grind =] theorem eval_existsRel (r : R) (C₁ : ALCConcept C R) :
    (C₁.existsRel r).eval I =
      {d : I.domain | ∃ e : I.domain, (d, e) ∈ I.roleVal r ∧ e ∈ C₁.eval I} := rfl
/-- Semantic clause for universal restriction $\forall r. C_1$. -/
@[simp, grind =] theorem eval_forallRel (r : R) (C₁ : ALCConcept C R) :
    (C₁.forallRel r).eval I =
      {d : I.domain | ∀ e : I.domain, (d, e) ∈ I.roleVal r → e ∈ C₁.eval I} := rfl
/-- Membership characterization for existential restrictions. -/
theorem mem_eval_existsRel {r : R} {C₁ : ALCConcept C R} {d : I.domain} :
    d ∈ (C₁.existsRel r).eval I ↔ ∃ e : I.domain, (d, e) ∈ I.roleVal r ∧ e ∈ C₁.eval I := Iff.rfl
/-- Membership characterization for universal restrictions. -/
theorem mem_eval_forallRel {r : R} {C₁ : ALCConcept C R} {d : I.domain} :
    d ∈ (C₁.forallRel r).eval I ↔ ∀ e : I.domain, (d, e) ∈ I.roleVal r → e ∈ C₁.eval I := Iff.rfl

end ALCConcept

end SyntaxAndSemantics

section KnowledgeBasesAndConsistency

/-- $\mathcal{ALC}$ ABox assertions: concept assertions $a : C$ and role assertions $(a, b) : r$.
-/
inductive ALCAssertion (S : Type x) (C : Type u) (R : Type v) : Type (max x u v)
  | conceptAssertion : S → ALCConcept C R → ALCAssertion S C R
  | roleAssertion : S → S → R → ALCAssertion S C R
  deriving DecidableEq, Repr
/-- An $\mathcal{ALC}$ ABox is a finite set of concept and role assertions. -/
abbrev ALCABox (S : Type x) (C : Type u) (R : Type v) : Type (max x u v) :=
  Finset (ALCAssertion S C R)
/-- An $\mathcal{ALC}$ TBox axiom $C_1 \equiv C_2$ asserting concept equivalence. -/
@[ext] structure ALCTBoxAxiom (C : Type u) (R : Type v) : Type (max u v) where
  /-- Left-hand side concept description $C_1$. -/
  lhs : ALCConcept C R
  /-- Right-hand side concept description $C_2$. -/
  rhs : ALCConcept C R
  deriving DecidableEq, Repr
/-- An $\mathcal{ALC}$ TBox is a finite set of TBox axioms $C_1 \equiv C_2$. -/
abbrev ALCTBox (C : Type u) (R : Type v) : Type (max u v) := Finset (ALCTBoxAxiom C R)
/-- An $\mathcal{ALC}$ knowledge base $(\mathcal{A}, \mathcal{T})$. -/
@[ext] structure ALCKnowledgeBase (S : Type x) (C : Type u) (R : Type v) : Type (max x u v) where
  /-- ABox component $\mathcal{A}$. -/
  abox : ALCABox S C R
  /-- TBox component $\mathcal{T}$. -/
  tbox : ALCTBox C R
  deriving DecidableEq

variable {S : Type x} {C : Type u} {R : Type v}

namespace ALCInterpretation

variable (I : ALCInterpretation.{u, v, w} C R)

section ABoxSatisfaction
variable (indVal : S → I.domain)

/-- Satisfaction of an ABox assertion $\alpha$ in $\mathrm{I}$ under `indVal : S → I.domain`.
-/
@[expose] def SatisfiesAssertion : ALCAssertion S C R → Prop
  | .conceptAssertion a C₁ => indVal a ∈ C₁.eval I
  | .roleAssertion a b r => (indVal a, indVal b) ∈ I.roleVal r
/-- Definitional expansion of `ALCInterpretation.SatisfiesAssertion`. -/
lemma satisfiesAssertion_def (α : ALCAssertion S C R) : I.SatisfiesAssertion indVal α =
    match α with
    | .conceptAssertion a C₁ => indVal a ∈ C₁.eval I
    | .roleAssertion a b r => (indVal a, indVal b) ∈ I.roleVal r := by cases α <;> rfl
/-- Satisfaction of $a : C_1$ iff $a^{\mathrm{I}} \in C_1^{\mathrm{I}}$. -/
@[simp, grind =] theorem satisfiesAssertion_conceptAssertion (a : S) (C₁ : ALCConcept C R) :
    I.SatisfiesAssertion indVal (.conceptAssertion a C₁) ↔ indVal a ∈ C₁.eval I := Iff.rfl
/-- Satisfaction of $(a, b) : r$ iff $(a^{\mathrm{I}}, b^{\mathrm{I}}) \in r^{\mathrm{I}}$. -/
@[simp, grind =] theorem satisfiesAssertion_roleAssertion (a b : S) (r : R) :
    I.SatisfiesAssertion indVal (.roleAssertion a b r) ↔ (indVal a, indVal b) ∈ I.roleVal r :=
  Iff.rfl
/-- Satisfaction of an ABox $\mathcal{A}$ in $(\mathrm{I}, \mathrm{indVal})$. -/
@[expose] def SatisfiesABox (abox : ALCABox S C R) : Prop :=
  ∀ α ∈ abox, I.SatisfiesAssertion indVal α
/-- Definitional expansion of `ALCInterpretation.SatisfiesABox`. -/
lemma satisfiesABox_def (abox : ALCABox S C R) :
    I.SatisfiesABox indVal abox = ∀ α ∈ abox, I.SatisfiesAssertion indVal α := rfl
/-- Unfolding characterization of `ALCInterpretation.SatisfiesABox`. -/
@[simp, grind =] theorem satisfiesABox_iff (abox : ALCABox S C R) :
    I.SatisfiesABox indVal abox ↔ ∀ α ∈ abox, I.SatisfiesAssertion indVal α := Iff.rfl
/-- Every interpretation satisfies the empty ABox $\varnothing$. -/
theorem satisfiesABox_empty : I.SatisfiesABox indVal (∅ : ALCABox S C R) := by simp

end ABoxSatisfaction

/-- Satisfaction of a TBox axiom $C_1 \equiv C_2$ in $\mathrm{I}$:
$C_1^{\mathrm{I}} = C_2^{\mathrm{I}}$. -/
@[expose] def SatisfiesTBoxAxiom (ax : ALCTBoxAxiom C R) : Prop :=
  ax.lhs.eval I = ax.rhs.eval I
/-- Definitional expansion of `ALCInterpretation.SatisfiesTBoxAxiom`. -/
lemma satisfiesTBoxAxiom_def (ax : ALCTBoxAxiom C R) :
    I.SatisfiesTBoxAxiom ax = (ax.lhs.eval I = ax.rhs.eval I) := rfl
/-- Unfolding characterization of `ALCInterpretation.SatisfiesTBoxAxiom`. -/
@[simp, grind =] theorem satisfiesTBoxAxiom_iff (C₁ C₂ : ALCConcept C R) :
    I.SatisfiesTBoxAxiom ⟨C₁, C₂⟩ ↔ C₁.eval I = C₂.eval I := Iff.rfl
/-- Satisfaction of a TBox $\mathcal{T}$ in $\mathrm{I}$. -/
@[expose] def SatisfiesTBox (tbox : ALCTBox C R) : Prop := ∀ ax ∈ tbox, I.SatisfiesTBoxAxiom ax
/-- Definitional expansion of `ALCInterpretation.SatisfiesTBox`. -/
lemma satisfiesTBox_def (tbox : ALCTBox C R) :
    I.SatisfiesTBox tbox = ∀ ax ∈ tbox, I.SatisfiesTBoxAxiom ax := rfl
/-- Unfolding characterization of `ALCInterpretation.SatisfiesTBox`. -/
@[simp, grind =] theorem satisfiesTBox_iff (tbox : ALCTBox C R) :
    I.SatisfiesTBox tbox ↔ ∀ ax ∈ tbox, I.SatisfiesTBoxAxiom ax := Iff.rfl
/-- Every interpretation satisfies the empty TBox $\varnothing$. -/
theorem satisfiesTBox_empty : I.SatisfiesTBox (∅ : ALCTBox C R) := by simp
/-- $(\mathrm{I}, \mathrm{indVal})$ is a model of $(\mathcal{A}, \mathcal{T})$ iff it satisfies
all members of $\mathcal{A}$ and $\mathcal{T}$. -/
@[expose] def IsModel (indVal : S → I.domain) (kb : ALCKnowledgeBase S C R) : Prop :=
  I.SatisfiesABox indVal kb.abox ∧ I.SatisfiesTBox kb.tbox
/-- Definitional expansion of `ALCInterpretation.IsModel`. -/
lemma isModel_def (indVal : S → I.domain) (kb : ALCKnowledgeBase S C R) :
    I.IsModel indVal kb = (I.SatisfiesABox indVal kb.abox ∧ I.SatisfiesTBox kb.tbox) := rfl
/-- Unfolding characterization of `ALCInterpretation.IsModel`. -/
@[grind =] theorem isModel_iff (indVal : S → I.domain) (kb : ALCKnowledgeBase S C R) :
    I.IsModel indVal kb ↔ I.SatisfiesABox indVal kb.abox ∧ I.SatisfiesTBox kb.tbox := Iff.rfl

end ALCInterpretation

/-- A knowledge base $(\mathcal{A}, \mathcal{T})$ is consistent iff it has a model. -/
@[expose] def ALCIsConsistentKB (kb : ALCKnowledgeBase S C R) : Prop :=
  ∃ (I : ALCInterpretation.{u, v, max u v x} C R) (indVal : S → I.domain), I.IsModel indVal kb
/-- Definitional expansion of `ALCIsConsistentKB`. -/
lemma alcIsConsistentKB_def (kb : ALCKnowledgeBase S C R) : ALCIsConsistentKB kb =
    ∃ (I : ALCInterpretation.{u, v, max u v x} C R) (indVal : S → I.domain),
      I.IsModel indVal kb := rfl
/-- Unfolding characterization of `ALCIsConsistentKB`. -/
@[simp, grind =] theorem alcIsConsistentKB_iff (kb : ALCKnowledgeBase S C R) :
    ALCIsConsistentKB kb ↔
      ∃ (I : ALCInterpretation.{u, v, max u v x} C R) (indVal : S → I.domain),
        I.IsModel indVal kb := Iff.rfl
/-- An ABox $\mathcal{A}$ is consistent iff $(\mathcal{A}, \varnothing)$ is consistent. -/
@[expose] def ALCIsConsistentABox (abox : ALCABox S C R) : Prop :=
  ∃ (I : ALCInterpretation.{u, v, max u v x} C R) (indVal : S → I.domain),
    I.SatisfiesABox indVal abox
/-- Definitional expansion of `ALCIsConsistentABox`. -/
lemma alcIsConsistentABox_def (abox : ALCABox S C R) : ALCIsConsistentABox abox =
    ∃ (I : ALCInterpretation.{u, v, max u v x} C R) (indVal : S → I.domain),
      I.SatisfiesABox indVal abox := rfl
/-- Unfolding characterization of `ALCIsConsistentABox`. -/
@[simp, grind =] theorem alcIsConsistentABox_iff (abox : ALCABox S C R) :
    ALCIsConsistentABox abox ↔
      ∃ (I : ALCInterpretation.{u, v, max u v x} C R) (indVal : S → I.domain),
        I.SatisfiesABox indVal abox := Iff.rfl
/-- An ABox $\mathcal{A}$ is consistent iff $(\mathcal{A}, \varnothing)$ is consistent. -/
theorem alcIsConsistentABox_iff_alcIsConsistentKB (abox : ALCABox S C R) :
    ALCIsConsistentABox abox ↔ ALCIsConsistentKB (⟨abox, ∅⟩ : ALCKnowledgeBase S C R) := by
  simp [ALCInterpretation.isModel_iff]
/-- A TBox $\mathcal{T}$ is consistent iff $(\varnothing, \mathcal{T})$ is consistent. -/
@[expose] def ALCIsConsistentTBox (tbox : ALCTBox C R) : Prop :=
  ∃ (I : ALCInterpretation.{u, v, max u v} C R), I.SatisfiesTBox tbox
/-- Definitional expansion of `ALCIsConsistentTBox`. -/
lemma alcIsConsistentTBox_def (tbox : ALCTBox C R) : ALCIsConsistentTBox tbox =
    ∃ (I : ALCInterpretation.{u, v, max u v} C R), I.SatisfiesTBox tbox := rfl
/-- Unfolding characterization of `ALCIsConsistentTBox`. -/
@[simp, grind =] theorem alcIsConsistentTBox_iff (tbox : ALCTBox C R) :
    ALCIsConsistentTBox tbox ↔
      ∃ (I : ALCInterpretation.{u, v, max u v} C R), I.SatisfiesTBox tbox := Iff.rfl
private def alcUliftInterp (I : ALCInterpretation.{u, v, w} C R) :
    ALCInterpretation.{u, v, max w x} C R where
  domain := ULift.{x, w} I.domain
  nonempty_domain := I.nonempty_domain.map ULift.up
  conceptVal A := ULift.up '' I.conceptVal A
  roleVal r := {p | (p.1.down, p.2.down) ∈ I.roleVal r}

private lemma mem_eval_alcUliftInterp (I : ALCInterpretation.{u, v, w} C R)
    (C₁ : ALCConcept C R) (d : I.domain) :
    (ULift.up d : (alcUliftInterp.{x} I).domain) ∈ C₁.eval (alcUliftInterp.{x} I) ↔
      d ∈ C₁.eval I := by
  induction C₁ generalizing d with
  | atom A =>
    change ULift.up d ∈ ULift.up '' I.conceptVal A ↔ d ∈ I.conceptVal A
    exact Set.mem_image_iff_of_inverse ULift.down_up ULift.up_down
  | top => exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  | bot => exact ⟨False.elim, False.elim⟩
  | and D₁ D₂ ih₁ ih₂ => exact ⟨fun h ↦ ⟨(ih₁ d).1 h.1, (ih₂ d).1 h.2⟩,
      fun h ↦ ⟨(ih₁ d).2 h.1, (ih₂ d).2 h.2⟩⟩
  | or D₁ D₂ ih₁ ih₂ => exact ⟨fun h ↦ h.imp (ih₁ d).1 (ih₂ d).1,
      fun h ↦ h.imp (ih₁ d).2 (ih₂ d).2⟩
  | neg D₁ ih => exact not_congr (ih d)
  | existsRel r D₁ ih =>
    simp only [ALCConcept.mem_eval_existsRel]
    exact ⟨fun ⟨⟨e⟩, hr, he⟩ ↦ ⟨e, hr, (ih e).1 he⟩, fun ⟨e, hr, he⟩ ↦ ⟨⟨e⟩, hr, (ih e).2 he⟩⟩
  | forallRel r D₁ ih =>
    simp only [ALCConcept.mem_eval_forallRel]
    exact ⟨fun h e hr ↦ (ih e).1 (h ⟨e⟩ hr), fun h ⟨e⟩ hr ↦ (ih e).2 (h e hr)⟩

private def alcTypeOf (I : ALCInterpretation.{u, v, w} C R) (d : I.domain) :
    ALCConcept C R → Prop :=
  fun D ↦ d ∈ D.eval I

private def alcCollapseInterp (I : ALCInterpretation.{u, v, w} C R) :
    ALCInterpretation.{u, v, max u v} C R where
  domain := Set.range (alcTypeOf I)
  nonempty_domain :=
    let d₀ := Classical.choice I.nonempty_domain
    ⟨⟨alcTypeOf I d₀, d₀, rfl⟩⟩
  conceptVal A := {s | s.1 (.atom A)}
  roleVal r := {p | ∃ d₁ d₂ : I.domain,
    alcTypeOf I d₁ = p.1.1 ∧ alcTypeOf I d₂ = p.2.1 ∧ (d₁, d₂) ∈ I.roleVal r}

private lemma mem_eval_alcCollapseInterp (I : ALCInterpretation.{u, v, w} C R)
    (C₁ : ALCConcept C R) (s : (alcCollapseInterp I).domain) :
    s ∈ C₁.eval (alcCollapseInterp I) ↔ s.1 C₁ := by
  induction C₁ generalizing s with
  | atom A => rfl
  | top =>
    rcases s with ⟨_, d, rfl⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  | bot =>
    rcases s with ⟨_, d, rfl⟩
    exact ⟨False.elim, False.elim⟩
  | and D₁ D₂ ih₁ ih₂ =>
    rcases s with ⟨_, d, rfl⟩
    exact ⟨fun h ↦ ⟨(ih₁ _).1 h.1, (ih₂ _).1 h.2⟩,
      fun h ↦ ⟨(ih₁ _).2 h.1, (ih₂ _).2 h.2⟩⟩
  | or D₁ D₂ ih₁ ih₂ =>
    rcases s with ⟨_, d, rfl⟩
    exact ⟨fun h ↦ h.imp (ih₁ _).1 (ih₂ _).1,
      fun h ↦ h.imp (ih₁ _).2 (ih₂ _).2⟩
  | neg D₁ ih =>
    rcases s with ⟨_, d, rfl⟩
    exact not_congr (ih _)
  | existsRel r D₁ ih =>
    rcases s with ⟨_, d, rfl⟩
    refine ⟨fun ⟨s₂, ⟨d₁, d₂, hd₁, hd₂, hr⟩, hs₂⟩ ↦ ?_, fun ⟨e, hr, he⟩ ↦ ?_⟩
    · have hd₂D : d₂ ∈ D₁.eval I := by
        have h2 := (ih s₂).1 hs₂
        rw [← hd₂] at h2
        exact h2
      have hd₁E : alcTypeOf I d₁ (D₁.existsRel r) := ⟨d₂, hr, hd₂D⟩
      exact (congrFun hd₁ (D₁.existsRel r)).mp hd₁E
    · let s₂ : (alcCollapseInterp I).domain := ⟨alcTypeOf I e, e, rfl⟩
      exact ⟨s₂, ⟨d, e, rfl, rfl, hr⟩, (ih s₂).2 he⟩
  | forallRel r D₁ ih =>
    rcases s with ⟨_, d, rfl⟩
    refine ⟨fun h e hr ↦ ?_, fun h s₂ ⟨d₁, d₂, hd₁, hd₂, hr⟩ ↦ ?_⟩
    · let s₂ : (alcCollapseInterp I).domain := ⟨alcTypeOf I e, e, rfl⟩
      exact (ih s₂).1 (h s₂ ⟨d, e, rfl, rfl, hr⟩)
    · have hd₁F : alcTypeOf I d₁ (D₁.forallRel r) := (congrFun hd₁ (D₁.forallRel r)).mpr h
      exact (ih s₂).2 (hd₂ ▸ (hd₁F d₂ hr : alcTypeOf I d₂ D₁))

/-- A TBox $\mathcal{T}$ is consistent iff $(\varnothing, \mathcal{T})$ is consistent. -/
theorem alcIsConsistentTBox_iff_alcIsConsistentKB (tbox : ALCTBox C R) :
    ALCIsConsistentTBox tbox ↔ ALCIsConsistentKB (⟨∅, tbox⟩ : ALCKnowledgeBase S C R) := by
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun ⟨I, _, ⟨_, hI⟩⟩ ↦ ?_⟩
  · let I' := alcUliftInterp.{x} I
    refine ⟨I', fun _ ↦ Classical.choice I'.nonempty_domain, ⟨by simp, fun ax hax ↦ ?_⟩⟩
    ext ⟨d⟩
    exact (mem_eval_alcUliftInterp.{x} I ax.lhs d).trans
      ((Set.ext_iff.1 (hI ax hax) d).trans (mem_eval_alcUliftInterp.{x} I ax.rhs d).symm)
  · refine ⟨alcCollapseInterp I, fun ax hax ↦ ?_⟩
    ext s
    rcases s with ⟨_, d, rfl⟩
    let s₀ : (alcCollapseInterp I).domain := ⟨alcTypeOf I d, d, rfl⟩
    exact (mem_eval_alcCollapseInterp I ax.lhs s₀).trans
      ((Set.ext_iff.1 (hI ax hax) d).trans (mem_eval_alcCollapseInterp I ax.rhs s₀).symm)

end KnowledgeBasesAndConsistency

section ConceptDefinitionsAndUnravelling
/-- An $\mathcal{ALC}$ concept definition $A \equiv C$ where $A$ is an atomic concept. -/
@[ext] structure ALCConceptDef (C : Type u) (R : Type v) : Type (max u v) where
  /-- Atomic concept name $A$ on the left-hand side. -/
  lhs : C
  /-- Concept description $C$ on the right-hand side. -/
  rhs : ALCConcept C R
  deriving DecidableEq, Repr
/-- Convert a concept definition $A \equiv C$ into a TBox axiom. -/
def ALCConceptDef.toTBoxAxiom {C : Type u} {R : Type v} (d : ALCConceptDef C R) :
    ALCTBoxAxiom C R := ⟨.atom d.lhs, d.rhs⟩
/-- A finite collection of $\mathcal{ALC}$ concept definitions $A \equiv C$. -/
abbrev ALCTBoxOfDefs (C : Type u) (R : Type v) : Type (max u v) := List (ALCConceptDef C R)
variable {C : Type u} {R : Type v}
namespace ALCConcept

/-- Occurrence predicate `C₁.Mentions B`: atomic concept `B` occurs in `C₁`. -/
@[expose] def Mentions : ALCConcept C R → C → Prop
  | .atom A, B => A = B | .top, _ | .bot, _ => False
  | .and C₁ C₂, B | .or C₁ C₂, B => Mentions C₁ B ∨ Mentions C₂ B
  | .neg C₁, B | .existsRel _ C₁, B | .forallRel _ C₁, B => Mentions C₁ B
/-- Structural match expansion of `ALCConcept.Mentions`. -/
lemma mentions_def (C₁ : ALCConcept C R) (B : C) : C₁.Mentions B = match C₁ with
    | .atom A => A = B | .top | .bot => False
    | .and D₁ D₂ | .or D₁ D₂ => D₁.Mentions B ∨ D₂.Mentions B
    | .neg D₁ | .existsRel _ D₁ | .forallRel _ D₁ => D₁.Mentions B := by cases C₁ <;> rfl
/-- `atom A` mentions `B` iff `A = B`. -/
@[simp, grind =] theorem mentions_atom (A B : C) :
    (ALCConcept.atom A : ALCConcept C R).Mentions B ↔ A = B := Iff.rfl
/-- `top` mentions no atomic concept. -/
@[simp] theorem mentions_top (B : C) : ¬ (ALCConcept.top : ALCConcept C R).Mentions B := id
/-- `bot` mentions no atomic concept. -/
@[simp] theorem mentions_bot (B : C) : ¬ (ALCConcept.bot : ALCConcept C R).Mentions B := id
/-- `C₁.and C₂` mentions `B` iff `C₁` mentions `B` or `C₂` mentions `B`. -/
@[simp, grind =] theorem mentions_and (C₁ C₂ : ALCConcept C R) (B : C) :
    (C₁.and C₂).Mentions B ↔ C₁.Mentions B ∨ C₂.Mentions B := Iff.rfl
/-- `C₁.or C₂` mentions `B` iff `C₁` mentions `B` or `C₂` mentions `B`. -/
@[simp, grind =] theorem mentions_or (C₁ C₂ : ALCConcept C R) (B : C) :
    (C₁.or C₂).Mentions B ↔ C₁.Mentions B ∨ C₂.Mentions B := Iff.rfl
/-- `C₁.neg` mentions `B` iff `C₁` mentions `B`. -/
@[simp, grind =] theorem mentions_neg (C₁ : ALCConcept C R) (B : C) :
    C₁.neg.Mentions B ↔ C₁.Mentions B := Iff.rfl
/-- `C₁.existsRel r` mentions `B` iff `C₁` mentions `B`. -/
@[simp, grind =] theorem mentions_existsRel (r : R) (C₁ : ALCConcept C R) (B : C) :
    (C₁.existsRel r).Mentions B ↔ C₁.Mentions B := Iff.rfl
/-- `C₁.forallRel r` mentions `B` iff `C₁` mentions `B`. -/
@[simp, grind =] theorem mentions_forallRel (r : R) (C₁ : ALCConcept C R) (B : C) :
    (C₁.forallRel r).Mentions B ↔ C₁.Mentions B := Iff.rfl
/-- Decidability of `ALCConcept.Mentions` when atomic concept equality is decidable. -/
instance instDecidableMentions [DecidableEq C] (C₁ : ALCConcept C R) (B : C) :
    Decidable (C₁.Mentions B) := match C₁ with
  | .atom A => inferInstanceAs (Decidable (A = B))
  | .top | .bot => isFalse id
  | .and D₁ D₂ | .or D₁ D₂ =>
      @instDecidableOr _ _ (instDecidableMentions D₁ B) (instDecidableMentions D₂ B)
  | .neg D₁ | .existsRel _ D₁ | .forallRel _ D₁ => instDecidableMentions D₁ B
/-- Coincidence lemma: two interpretations sharing domain and roles agree on `C₁` whenever they
agree on all atomic concepts mentioned in `C₁`. -/
theorem eval_eq_of_forall_mentions {D : Type w} (hne : Nonempty D) (rVal : R → Set (D × D))
    (cVal₁ cVal₂ : C → Set D) (C₁ : ALCConcept C R)
    (hagree : ∀ A : C, C₁.Mentions A → cVal₁ A = cVal₂ A) :
    C₁.eval ⟨D, hne, cVal₁, rVal⟩ = C₁.eval ⟨D, hne, cVal₂, rVal⟩ := by
  induction C₁ with
  | atom A => exact hagree A rfl
  | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp [ih₁ fun _ h ↦ hagree _ (.inl h), ih₂ fun _ h ↦ hagree _ (.inr h)]
  | neg _ ih | existsRel _ _ ih | forallRel _ _ ih => simp [ih hagree]

end ALCConcept

/-- Atomic concept `A` directly uses `B` in `T` if there is a definition `A ≡ C` in `T` such that
`B` occurs in `C`. -/
@[expose] def DirectlyUses (T : ALCTBoxOfDefs C R) (A B : C) : Prop :=
  ∃ d ∈ T, d.lhs = A ∧ d.rhs.Mentions B
/-- Definitional expansion of `DirectlyUses`. -/
lemma directlyUses_def (T : ALCTBoxOfDefs C R) (A B : C) :
    DirectlyUses T A B = ∃ d ∈ T, d.lhs = A ∧ d.rhs.Mentions B := rfl
/-- Unfolding characterization of `DirectlyUses`. -/
@[simp, grind =] theorem directlyUses_iff (T : ALCTBoxOfDefs C R) (A B : C) :
    DirectlyUses T A B ↔ ∃ d ∈ T, d.lhs = A ∧ d.rhs.Mentions B := Iff.rfl
/-- Atomic concept `A` uses `B` in `T` (`Relation.TransGen (DirectlyUses T) A B`). -/
@[expose] def Uses (T : ALCTBoxOfDefs C R) (A B : C) : Prop :=
  Relation.TransGen (DirectlyUses T) A B
/-- Definitional expansion of `Uses`. -/
lemma uses_def (T : ALCTBoxOfDefs C R) (A B : C) :
    Uses T A B = Relation.TransGen (DirectlyUses T) A B := rfl
/-- Unfolding characterization of `Uses`. -/
@[simp, grind =] theorem uses_iff (T : ALCTBoxOfDefs C R) (A B : C) :
    Uses T A B ↔ Relation.TransGen (DirectlyUses T) A B := Iff.rfl
/-- Direct usage implies usage. -/
theorem DirectlyUses.uses {T : ALCTBoxOfDefs C R} {A B : C} (h : DirectlyUses T A B) :
    Uses T A B := Relation.TransGen.single h
/-- Usage is transitive. -/
theorem Uses.trans {T : ALCTBoxOfDefs C R} {A B B' : C} (h₁ : Uses T A B) (h₂ : Uses T B B') :
    Uses T A B' := Relation.TransGen.trans h₁ h₂

/-- A finite collection `T` of concept definitions is an *acyclic* TBox if no concept uses itself
and no concept occurs more than once on the left-hand side of a definition in `T`. -/
@[expose] def IsAcyclicTBox (T : ALCTBoxOfDefs C R) : Prop :=
  (∀ A : C, ¬ Uses T A A) ∧ (T.map ALCConceptDef.lhs).Nodup
/-- Definitional expansion of `IsAcyclicTBox`. -/
lemma isAcyclicTBox_def (T : ALCTBoxOfDefs C R) :
    IsAcyclicTBox T = ((∀ A : C, ¬ Uses T A A) ∧ (T.map ALCConceptDef.lhs).Nodup) := rfl
/-- Unfolding characterization of `IsAcyclicTBox`. -/
@[grind =] theorem isAcyclicTBox_iff (T : ALCTBoxOfDefs C R) :
    IsAcyclicTBox T ↔ (∀ A : C, ¬ Uses T A A) ∧ (T.map ALCConceptDef.lhs).Nodup := Iff.rfl
/-- Index-based characterization of unique left-hand sides in `T`. -/
theorem nodup_map_lhs_iff (T : ALCTBoxOfDefs C R) :
    (T.map ALCConceptDef.lhs).Nodup ↔ ∀ i j : Fin T.length, T[i].lhs = T[j].lhs → i = j := by
  rw [List.nodup_iff_injective_getElem]
  refine ⟨fun hinj i j hij ↦ Fin.ext (by
    simpa using congrArg Fin.val (@hinj ⟨i, by simp⟩ ⟨j, by simp⟩ (by simpa using hij))),
    fun hinj i j hij ↦ Fin.ext (by
      simpa using congrArg Fin.val
        (hinj ⟨i, by simpa using i.isLt⟩ ⟨j, by simpa using j.isLt⟩ (by simpa using hij)))⟩

/-- A finite collection `T` of concept definitions is a *completely unravelled* TBox if it is
acyclic and no left-hand side of a definition in `T` is mentioned in the right-hand side of any
definition in `T`. -/
@[expose] def IsCompletelyUnravelledTBox (T : ALCTBoxOfDefs C R) : Prop :=
  IsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs
/-- Definitional expansion of `IsCompletelyUnravelledTBox`. -/
lemma isCompletelyUnravelledTBox_def (T : ALCTBoxOfDefs C R) : IsCompletelyUnravelledTBox T =
    (IsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs) := rfl
/-- Unfolding characterization of `IsCompletelyUnravelledTBox`. -/
@[grind =] theorem isCompletelyUnravelledTBox_iff (T : ALCTBoxOfDefs C R) :
    IsCompletelyUnravelledTBox T ↔
      IsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs := Iff.rfl
/-- Every completely unravelled TBox is acyclic. -/
theorem IsCompletelyUnravelledTBox.isAcyclicTBox {T : ALCTBoxOfDefs C R}
    (h : IsCompletelyUnravelledTBox T) : IsAcyclicTBox T := h.1
/-- Equivalence between forbidding left-hand side concepts in any right-hand side versus in
distinct right-hand sides under acyclicity. -/
theorem isCompletelyUnravelledTBox_iff_ne (T : ALCTBoxOfDefs C R) :
    IsCompletelyUnravelledTBox T ↔
      IsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁ ≠ d₂ → ¬ d₂.rhs.Mentions d₁.lhs := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun d₁ hd₁ d₂ hd₂ _ ↦ h2 d₁ hd₁ d₂ hd₂⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun d₁ hd₁ d₂ hd₂ hm ↦ ?_⟩⟩
  by_cases heq : d₁ = d₂
  · subst heq; exact h1.1 d₁.lhs (Relation.TransGen.single ⟨d₁, hd₁, rfl, hm⟩)
  · exact h2 d₁ hd₁ d₂ hd₂ heq hm

private lemma exists_lhs_eq_of_uses {T : ALCTBoxOfDefs C R} {A B : C} (h : Uses T A B) :
    ∃ d ∈ T, d.lhs = A := by
  induction h with
  | single hdir => obtain ⟨d, hdT, rfl, _⟩ := hdir; exact ⟨d, hdT, rfl⟩
  | tail _ _ ih => exact ih
/-- Any TBox with unique left-hand sides in which no left-hand side concept is mentioned on any
right-hand side is acyclic. -/
theorem isAcyclicTBox_of_no_lhs_in_rhs (T : ALCTBoxOfDefs C R)
    (hnodup : (T.map ALCConceptDef.lhs).Nodup)
    (hno : ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs) : IsAcyclicTBox T := by
  refine ⟨fun A huse ↦ ?_, hnodup⟩
  obtain ⟨d₁, hd₁T, rfl⟩ := exists_lhs_eq_of_uses huse
  cases huse <;> (rename_i hdir; obtain ⟨d₂, hd₂T, _, hm⟩ := hdir; exact hno d₁ hd₁T d₂ hd₂T hm)

/-- Reverse direct-dependency relation `DirectDep T B A` meaning `A` directly uses `B` in `T`. -/
def DirectDep (T : ALCTBoxOfDefs C R) (B A : C) : Prop := DirectlyUses T A B

private lemma nodup_length_le_of_subset {α : Type u} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hnd, hsub => by
      classical
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hle := nodup_length_le_of_subset (List.nodup_cons.mp hnd).2 fun x hx ↦
        (List.mem_erase_of_ne fun h : x = a ↦ (List.nodup_cons.mp hnd).1 (h ▸ hx)).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hlen := List.length_erase_of_mem ha; have hpos := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

private lemma acc_directDep_aux (T : ALCTBoxOfDefs C R) (hNoCycle : ∀ x : C, ¬ Uses T x x) :
    ∀ (k : ℕ) (visited : List C), visited.Nodup → (∀ x ∈ visited, ∃ d ∈ T, d.lhs = x) →
      T.length - visited.length ≤ k → ∀ A : C, (∀ x ∈ visited, Uses T x A) →
      Acc (DirectDep T) A
  | k, visited, hnd, hsub, hk, A, hreach => by
    refine Acc.intro A fun B hAB ↦ ?_; obtain ⟨d, hdT, rfl, hment⟩ := hAB
    have hnd' : (d.lhs :: visited).Nodup :=
      List.nodup_cons.mpr ⟨fun hm ↦ hNoCycle d.lhs (hreach d.lhs hm), hnd⟩
    have hsub' : ∀ x ∈ d.lhs :: visited, ∃ d' ∈ T, d'.lhs = x := fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ ⟨d, hdT, h.symm⟩) (hsub x)
    have hle := nodup_length_le_of_subset (l₂ := T.map ALCConceptDef.lhs) hnd' fun x hx ↦ by
      obtain ⟨d', hd'T, rfl⟩ := hsub' x hx; exact List.mem_map.mpr ⟨d', hd'T, rfl⟩
    simp only [List.length_cons, List.length_map] at hle
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact acc_directDep_aux T hNoCycle k' (d.lhs :: visited) hnd' hsub'
      (by simp only [List.length_cons]; omega) B fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Relation.TransGen.single ⟨d, hdT, rfl, hment⟩)
          (fun h ↦ Relation.TransGen.tail (hreach x h) ⟨d, hdT, rfl, hment⟩)
/-- For any acyclic TBox `T`, `DirectDep T` is well-founded. -/
theorem wellFounded_directDep (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) :
    WellFounded (DirectDep T) :=
  ⟨fun A ↦ acc_directDep_aux T hT.1 T.length [] List.nodup_nil (by simp) (by simp) A (by simp)⟩

/-- Structural replacement of atomic concepts via a map `f : C → ALCConcept C R`. -/
def expandConceptWith (f : C → ALCConcept C R) : ALCConcept C R → ALCConcept C R
  | .atom A => f A | .top => .top | .bot => .bot
  | .and C₁ C₂ => .and (expandConceptWith f C₁) (expandConceptWith f C₂)
  | .or C₁ C₂ => .or (expandConceptWith f C₁) (expandConceptWith f C₂)
  | .neg C₁ => .neg (expandConceptWith f C₁)
  | .existsRel r C₁ => .existsRel r (expandConceptWith f C₁)
  | .forallRel r C₁ => .forallRel r (expandConceptWith f C₁)
/-- Dependency-guarded structural replacement of atomic concepts inside well-founded recursion. -/
def expandConceptWithDep (T : ALCTBoxOfDefs C R) (A : C)
    (ih : ∀ B : C, DirectDep T B A → ALCConcept C R) :
    (C₁ : ALCConcept C R) → (∀ B, C₁.Mentions B → DirectDep T B A) → ALCConcept C R
  | .atom B, hB => ih B (hB B rfl)
  | .top, _ => .top | .bot, _ => .bot
  | .and C₁ C₂, hC => .and (expandConceptWithDep T A ih C₁ fun B h ↦ hC B (.inl h))
      (expandConceptWithDep T A ih C₂ fun B h ↦ hC B (.inr h))
  | .or C₁ C₂, hC => .or (expandConceptWithDep T A ih C₁ fun B h ↦ hC B (.inl h))
      (expandConceptWithDep T A ih C₂ fun B h ↦ hC B (.inr h))
  | .neg C₁, hC => .neg (expandConceptWithDep T A ih C₁ fun B h ↦ hC B h)
  | .existsRel r C₁, hC => .existsRel r (expandConceptWithDep T A ih C₁ fun B h ↦ hC B h)
  | .forallRel r C₁, hC => .forallRel r (expandConceptWithDep T A ih C₁ fun B h ↦ hC B h)
private lemma expandConceptWithDep_eq (T : ALCTBoxOfDefs C R) (A : C) (f : C → ALCConcept C R)
    (C₁ : ALCConcept C R) (hC : ∀ B, C₁.Mentions B → DirectDep T B A) :
    expandConceptWithDep T A (fun B _ ↦ f B) C₁ hC = expandConceptWith f C₁ := by
  induction C₁ with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [expandConceptWithDep, expandConceptWith, ih₁, ih₂]
  | neg _ ih | existsRel _ _ ih | forallRel _ _ ih =>
      simp only [expandConceptWithDep, expandConceptWith]; rw [ih]
/-- Helper extracting membership and left-hand side equality from `List.find?`. -/
lemma mem_and_lhs_of_find? [DecidableEq C] {T : ALCTBoxOfDefs C R} {A : C}
    {d : ALCConceptDef C R}
    (h : T.find? (fun d : ALCConceptDef C R ↦ decide (d.lhs = A)) = some d) :
    d ∈ T ∧ d.lhs = A :=
  ⟨List.mem_of_find?_eq_some h,
   of_decide_eq_true (List.find?_some (p := fun d : ALCConceptDef C R ↦ decide (d.lhs = A)) h)⟩
/-- Well-founded complete expansion of an atomic concept `A` with respect to an acyclic TBox `T`.
-/
def expandAtom [DecidableEq C] (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) (A : C) :
    ALCConcept C R := (wellFounded_directDep T hT).fix (fun A ih ↦
  (match hfind : T.find? (fun d : ALCConceptDef C R ↦ decide (d.lhs = A)) with
  | none => ALCConcept.atom A
  | some d => expandConceptWithDep T A ih d.rhs fun _ hB ↦
      ⟨d, (mem_and_lhs_of_find? hfind).1, (mem_and_lhs_of_find? hfind).2, hB⟩ :
    ALCConcept C R)) A
/-- Recursive unfolding equation for `expandAtom`. -/
theorem expandAtom_eq [DecidableEq C] (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) (A : C) :
    expandAtom T hT A = match T.find? (fun d : ALCConceptDef C R ↦ decide (d.lhs = A)) with
      | none => .atom A | some d => expandConceptWith (expandAtom T hT) d.rhs := by
  rw [expandAtom, WellFounded.fix_eq]; split
  · rename_i h; conv_rhs => rw [h]
  · rename_i d h; conv_rhs => rw [h]
    exact expandConceptWithDep_eq T A (expandAtom T hT) _ _
/-- Complete unravelling of a concept description `C₁` with respect to an acyclic TBox `T`. -/
def unravelConcept [DecidableEq C] (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T)
    (C₁ : ALCConcept C R) : ALCConcept C R := expandConceptWith (expandAtom T hT) C₁
/-- Complete unravelling of an acyclic TBox `T` of concept definitions. -/
def unravelTBox [DecidableEq C] (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) :
    ALCTBoxOfDefs C R := T.map fun d ↦ ⟨d.lhs, unravelConcept T hT d.rhs⟩

private lemma expandConceptWith_not_mentions (f : C → ALCConcept C R) (C₁ : ALCConcept C R) (A : C)
    (hf : ∀ B : C, C₁.Mentions B → ¬ (f B).Mentions A) : ¬ (expandConceptWith f C₁).Mentions A := by
  induction C₁ with
  | atom B => exact hf B rfl
  | top | bot => simp [expandConceptWith]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [expandConceptWith, ALCConcept.mentions_and, ALCConcept.mentions_or, not_or]
      exact ⟨ih₁ fun _ h ↦ hf _ (.inl h), ih₂ fun _ h ↦ hf _ (.inr h)⟩
  | neg _ ih | existsRel _ _ ih | forallRel _ _ ih => simp [expandConceptWith, ih hf]

/-- No left-hand side concept of `T` is mentioned in `expandAtom T hT A`. -/
theorem expandAtom_not_mentions_lhs [DecidableEq C] (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T)
    (A : C) : ∀ d ∈ T, ¬ (expandAtom T hT A).Mentions d.lhs := by
  refine @WellFounded.induction C (DirectDep T) (wellFounded_directDep T hT)
    (fun A ↦ ∀ d ∈ T, ¬ (expandAtom T hT A).Mentions d.lhs) A fun A ih d hdT ↦ ?_
  rw [expandAtom_eq]; split
  · rename_i h; simp only [ALCConcept.mentions_atom]; rintro rfl
    have hf := List.find?_eq_none.mp h d hdT; simp at hf
  · rename_i d₀ h; obtain ⟨hd₀T, hd₀l⟩ := mem_and_lhs_of_find? h
    exact expandConceptWith_not_mentions _ d₀.rhs d.lhs
      fun B hB ↦ ih B ⟨d₀, hd₀T, hd₀l, hB⟩ d hdT
/-- No left-hand side concept of `T` is mentioned in `unravelConcept T hT C₁`. -/
theorem unravelConcept_not_mentions_lhs [DecidableEq C] (T : ALCTBoxOfDefs C R)
    (hT : IsAcyclicTBox T) (C₁ : ALCConcept C R) :
    ∀ d ∈ T, ¬ (unravelConcept T hT C₁).Mentions d.lhs := fun d hdT ↦
  expandConceptWith_not_mentions _ C₁ d.lhs fun B _ ↦ expandAtom_not_mentions_lhs T hT B d hdT

/-- Unravelling any acyclic TBox `T` produces a completely unravelled TBox. -/
theorem isCompletelyUnravelledTBox_unravelTBox [DecidableEq C] (T : ALCTBoxOfDefs C R)
    (hT : IsAcyclicTBox T) : IsCompletelyUnravelledTBox (unravelTBox T hT) := by
  have hno : ∀ d₁ ∈ unravelTBox T hT, ∀ d₂ ∈ unravelTBox T hT, ¬ d₂.rhs.Mentions d₁.lhs := by
    rintro d₁ hd₁ d₂ hd₂; obtain ⟨d₁', hd₁'T, rfl⟩ := List.mem_map.mp hd₁
    obtain ⟨d₂', _, rfl⟩ := List.mem_map.mp hd₂
    exact unravelConcept_not_mentions_lhs T hT d₂'.rhs d₁' hd₁'T
  exact ⟨isAcyclicTBox_of_no_lhs_in_rhs _ ((by simp [unravelTBox] :
    (unravelTBox T hT).map ALCConceptDef.lhs = T.map ALCConceptDef.lhs) ▸ hT.2) hno, hno⟩
/-- Unravelling any acyclic TBox `T` produces an acyclic TBox. -/
theorem isAcyclicTBox_unravelTBox [DecidableEq C] (T : ALCTBoxOfDefs C R)
    (hT : IsAcyclicTBox T) : IsAcyclicTBox (unravelTBox T hT) :=
  (isCompletelyUnravelledTBox_unravelTBox T hT).isAcyclicTBox

/-- Satisfaction of a TBox of concept definitions `T` in `I`: $A^{\mathrm{I}} = C^{\mathrm{I}}$
for every $A \equiv C$ in `T`. -/
@[expose] def ALCInterpretation.SatisfiesTBoxOfDefs (I : ALCInterpretation.{u, v, w} C R)
    (T : ALCTBoxOfDefs C R) : Prop := ∀ d ∈ T, I.conceptVal d.lhs = d.rhs.eval I
/-- Definitional expansion of `ALCInterpretation.SatisfiesTBoxOfDefs`. -/
lemma ALCInterpretation.satisfiesTBoxOfDefs_def (I : ALCInterpretation.{u, v, w} C R)
    (T : ALCTBoxOfDefs C R) :
    I.SatisfiesTBoxOfDefs T = ∀ d ∈ T, I.conceptVal d.lhs = d.rhs.eval I := rfl
/-- Unfolding characterization of `ALCInterpretation.SatisfiesTBoxOfDefs`. -/
@[simp, grind =] theorem ALCInterpretation.satisfiesTBoxOfDefs_iff
    (I : ALCInterpretation.{u, v, w} C R) (T : ALCTBoxOfDefs C R) :
    I.SatisfiesTBoxOfDefs T ↔ ∀ d ∈ T, I.conceptVal d.lhs = d.rhs.eval I := Iff.rfl
private lemma expandConceptWith_eval_eq (I : ALCInterpretation.{u, v, w} C R)
    (f : C → ALCConcept C R) (C₁ : ALCConcept C R)
    (hf : ∀ A : C, C₁.Mentions A → (f A).eval I = I.conceptVal A) :
    (expandConceptWith f C₁).eval I = C₁.eval I := by
  induction C₁ with
  | atom A => exact hf A rfl
  | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp [expandConceptWith, ih₁ fun _ h ↦ hf _ (.inl h), ih₂ fun _ h ↦ hf _ (.inr h)]
  | neg _ ih | existsRel _ _ ih | forallRel _ _ ih => simp [expandConceptWith, ih hf]
/-- In any model of an acyclic TBox `T`, every concept has the same extension as its complete
unravelling. -/
theorem unravelConcept_eval_eq_of_satisfies [DecidableEq C]
    {I : ALCInterpretation.{u, v, w} C R} {T : ALCTBoxOfDefs C R}
    (hT : IsAcyclicTBox T) (hI : I.SatisfiesTBoxOfDefs T) (C₁ : ALCConcept C R) :
    (unravelConcept T hT C₁).eval I = C₁.eval I := by
  have hatom : ∀ A : C, (expandAtom T hT A).eval I = I.conceptVal A := fun A ↦
    @WellFounded.induction C (DirectDep T) (wellFounded_directDep T hT)
      (fun A ↦ (expandAtom T hT A).eval I = I.conceptVal A) A fun A ih ↦ by
        rw [expandAtom_eq]; split
        · rfl
        · rename_i d h; obtain ⟨hdT, hdl⟩ := mem_and_lhs_of_find? h
          rw [expandConceptWith_eval_eq I _ d.rhs fun B hB ↦ ih B ⟨d, hdT, hdl, hB⟩, ← hdl]
          exact (hI d hdT).symm
  exact expandConceptWith_eval_eq I _ C₁ fun A _ ↦ hatom A
/-- Semantic equivalence of an acyclic TBox `T` and its complete unravelling `unravelTBox T hT`.
-/
theorem satisfiesTBoxOfDefs_unravelTBox_iff [DecidableEq C]
    (I : ALCInterpretation.{u, v, w} C R) (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) :
    I.SatisfiesTBoxOfDefs (unravelTBox T hT) ↔ I.SatisfiesTBoxOfDefs T := by
  refine ⟨fun hU ↦ ?_, fun hI d' hd'U ↦ ?_⟩
  · have hatom : ∀ A : C, (expandAtom T hT A).eval I = I.conceptVal A := fun A ↦ by
      rw [expandAtom_eq]; split
      · rfl
      · rename_i d h; obtain ⟨hdT, hdl⟩ := mem_and_lhs_of_find? h; rw [← hdl]
        exact (hU ⟨d.lhs, unravelConcept T hT d.rhs⟩ (List.mem_map.mpr ⟨d, hdT, rfl⟩)).symm
    intro d hdT
    rw [hU ⟨d.lhs, unravelConcept T hT d.rhs⟩ (List.mem_map.mpr ⟨d, hdT, rfl⟩)]
    exact expandConceptWith_eval_eq I _ d.rhs fun A _ ↦ hatom A
  · obtain ⟨d, hdT, rfl⟩ := List.mem_map.mp hd'U
    rw [hI d hdT]; exact (unravelConcept_eval_eq_of_satisfies hT hI d.rhs).symm
/-- Canonical model expansion of `I` along an acyclic TBox `T`. -/
def ALCInterpretation.expandWithTBox [DecidableEq C] (I : ALCInterpretation.{u, v, w} C R)
    (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) : ALCInterpretation.{u, v, w} C R :=
  ⟨I.domain, I.nonempty_domain, fun A ↦ (expandAtom T hT A).eval I, I.roleVal⟩
private lemma find?_eq_some_of_mem_nodup [DecidableEq C] (T : ALCTBoxOfDefs C R)
    (hnodup : (T.map ALCConceptDef.lhs).Nodup) (d : ALCConceptDef C R) (hdT : d ∈ T) :
    T.find? (fun d' ↦ decide (d'.lhs = d.lhs)) = some d := by
  induction T with
  | nil => simp at hdT
  | cons d₀ tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnodup
      rcases List.mem_cons.mp hdT with rfl | hdtl
      · simp [List.find?]
      · have hne : d₀.lhs ≠ d.lhs := fun heq ↦ hnodup.1 d hdtl heq.symm
        simp [List.find?, hne, ih hnodup.2 hdtl]
/-- For any interpretation `I` and acyclic TBox `T`, `I.expandWithTBox T hT` satisfies `T`. -/
theorem satisfiesTBoxOfDefs_expandWithTBox [DecidableEq C] (I : ALCInterpretation.{u, v, w} C R)
    (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) :
    (I.expandWithTBox T hT).SatisfiesTBoxOfDefs T := by
  rw [← satisfiesTBoxOfDefs_unravelTBox_iff (I.expandWithTBox T hT) T hT]
  intro d' hd'U; obtain ⟨d, hdT, rfl⟩ := List.mem_map.mp hd'U
  change (expandAtom T hT d.lhs).eval I =
    (unravelConcept T hT d.rhs).eval (I.expandWithTBox T hT)
  rw [show expandAtom T hT d.lhs = unravelConcept T hT d.rhs by
    rw [expandAtom_eq, find?_eq_some_of_mem_nodup T hT.2 d hdT]; rfl]
  refine ALCConcept.eval_eq_of_forall_mentions I.nonempty_domain I.roleVal _ _
    (unravelConcept T hT d.rhs) fun A hA ↦ ?_
  rw [expandAtom_eq]; split
  · rfl
  · rename_i d₀ h; obtain ⟨hd₀T, hd₀l⟩ := mem_and_lhs_of_find? h
    exact False.elim (unravelConcept_not_mentions_lhs T hT d.rhs d₀ hd₀T (hd₀l ▸ hA))
/-- Every acyclic TBox of concept definitions is consistent. -/
theorem isConsistentTBoxOfDefs_of_isAcyclicTBox (T : ALCTBoxOfDefs C R) (hT : IsAcyclicTBox T) :
    ∃ I : ALCInterpretation.{u, v, 0} C R, I.SatisfiesTBoxOfDefs T := by
  classical
  exact ⟨(⟨Unit, ⟨()⟩, fun _ ↦ Set.univ, fun _ ↦ ∅⟩ :
    ALCInterpretation.{u, v, 0} C R).expandWithTBox T hT, satisfiesTBoxOfDefs_expandWithTBox _ T hT⟩

end ConceptDefinitionsAndUnravelling

section ConcreteWitnesses

/-- Sample individual names for benchmark witnesses. -/
inductive SampleIndividual | alice | bob deriving DecidableEq, Repr
/-- Sample atomic concept names for benchmark witnesses. -/
inductive SampleConcept | Parent | Mother | Female | Human deriving DecidableEq, Repr
/-- Sample role names for benchmark witnesses. -/
inductive SampleRole | hasChild deriving DecidableEq, Repr
/-- Concrete acyclic, non-unravelled TBox: `Mother ≡ Female ∧ Parent` and
`Parent ≡ Human ∧ ∃ hasChild. Human`. -/
def sampleAcyclicTBox : ALCTBoxOfDefs SampleConcept SampleRole :=
  [ ⟨.Mother, .and (.atom .Female) (.atom .Parent)⟩,
    ⟨.Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩ ]
/-- `sampleAcyclicTBox` is acyclic. -/
theorem isAcyclicTBox_sampleAcyclicTBox : IsAcyclicTBox sampleAcyclicTBox := by
  refine ⟨fun A huse ↦ ?_, by decide⟩
  have hstep : ∀ X Y, DirectlyUses sampleAcyclicTBox X Y →
      (X = .Mother ∧ (Y = .Female ∨ Y = .Parent)) ∨ (X = .Parent ∧ Y = .Human) := by
    rintro X Y ⟨d, hdT, rfl, hm⟩
    simp only [sampleAcyclicTBox, List.mem_cons, List.not_mem_nil, or_false] at hdT
    rcases hdT with rfl | rfl <;> simp_all [eq_comm]
  have hreach : ∀ X Y, Uses sampleAcyclicTBox X Y →
      (X = .Mother ∧ Y ≠ .Mother) ∨ (X = .Parent ∧ Y = .Human) := by
    intro X Y hxy; induction hxy with
    | single h => rcases hstep _ _ h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    | tail _ h ih => rcases hstep _ _ h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  rcases hreach A A huse with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
/-- `sampleAcyclicTBox` is not completely unravelled. -/
theorem not_isCompletelyUnravelledTBox_sampleAcyclicTBox :
    ¬ IsCompletelyUnravelledTBox sampleAcyclicTBox := fun ⟨_, hno⟩ ↦
  hno ⟨.Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩
    (by simp [sampleAcyclicTBox]) ⟨.Mother, .and (.atom .Female) (.atom .Parent)⟩
    (by simp [sampleAcyclicTBox]) (by simp)
private lemma find_sampleAcyclic (A : SampleConcept) :
    sampleAcyclicTBox.find? (fun d : ALCConceptDef SampleConcept SampleRole ↦
      decide (d.lhs = A)) = match A with
      | .Mother => some ⟨.Mother, .and (.atom .Female) (.atom .Parent)⟩
      | .Parent => some ⟨.Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩
      | .Female | .Human => none := by cases A <;> rfl
/-- Explicit expanded form of `unravelTBox sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox`. -/
theorem unravel_sampleAcyclicTBox_eq :
    unravelTBox sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox =
      [ ⟨.Mother, .and (.atom .Female)
          (.and (.atom .Human) (.existsRel .hasChild (.atom .Human)))⟩,
        ⟨.Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩ ] := by
  have hH : expandAtom sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox .Human = .atom .Human :=
    by rw [expandAtom_eq, find_sampleAcyclic]
  have hF : expandAtom sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox .Female =
      .atom .Female := by rw [expandAtom_eq, find_sampleAcyclic]
  have hP : expandAtom sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox .Parent =
      .and (.atom .Human) (.existsRel .hasChild (.atom .Human)) := by
    rw [expandAtom_eq, find_sampleAcyclic]; simp only [expandConceptWith, hH]
  unfold unravelTBox; conv_lhs => arg 2; rw [show sampleAcyclicTBox =
    [ ⟨.Mother, .and (.atom .Female) (.atom .Parent)⟩,
      ⟨.Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩ ] from rfl]
  simp only [List.map_cons, List.map_nil, unravelConcept, expandConceptWith, hF, hP, hH]
/-- The unravelling of `sampleAcyclicTBox` is completely unravelled. -/
theorem isCompletelyUnravelledTBox_unravel_sampleAcyclicTBox :
    IsCompletelyUnravelledTBox (unravelTBox sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox) :=
  isCompletelyUnravelledTBox_unravelTBox sampleAcyclicTBox isAcyclicTBox_sampleAcyclicTBox
/-- Concrete cyclic TBox (`Parent ≡ ∃ hasChild. Parent`) failing `IsAcyclicTBox`. -/
def sampleCyclicTBox : ALCTBoxOfDefs SampleConcept SampleRole :=
  [ ⟨.Parent, .existsRel .hasChild (.atom .Parent)⟩ ]
/-- `sampleCyclicTBox` fails `IsAcyclicTBox`. -/
theorem not_isAcyclicTBox_sampleCyclicTBox : ¬ IsAcyclicTBox sampleCyclicTBox := fun ⟨h, _⟩ ↦
  h .Parent (Relation.TransGen.single
    ⟨⟨.Parent, .existsRel .hasChild (.atom .Parent)⟩, by simp [sampleCyclicTBox], rfl, by simp⟩)
/-- Concrete mutually cyclic TBox with no direct self-loop failing `IsAcyclicTBox`. -/
def sampleMutualCyclicTBox : ALCTBoxOfDefs SampleConcept SampleRole :=
  [ ⟨.Mother, .existsRel .hasChild (.atom .Parent)⟩,
    ⟨.Parent, .existsRel .hasChild (.atom .Mother)⟩ ]
/-- `sampleMutualCyclicTBox` fails `IsAcyclicTBox`. -/
theorem not_isAcyclicTBox_sampleMutualCyclicTBox : ¬ IsAcyclicTBox sampleMutualCyclicTBox :=
  fun ⟨h, _⟩ ↦ h .Mother (Relation.TransGen.tail (Relation.TransGen.single
    ⟨⟨.Mother, .existsRel .hasChild (.atom .Parent)⟩,
      by simp [sampleMutualCyclicTBox], rfl, by simp⟩)
    ⟨⟨.Parent, .existsRel .hasChild (.atom .Mother)⟩,
      by simp [sampleMutualCyclicTBox], rfl, by simp⟩)
/-- Concrete non-cyclic TBox with duplicate left-hand sides failing `IsAcyclicTBox`. -/
def sampleDuplicateLhsTBox : ALCTBoxOfDefs SampleConcept SampleRole :=
  [ ⟨.Mother, .atom .Female⟩, ⟨.Mother, .atom .Human⟩ ]
/-- `sampleDuplicateLhsTBox` fails `IsAcyclicTBox`. -/
theorem not_isAcyclicTBox_sampleDuplicateLhsTBox : ¬ IsAcyclicTBox sampleDuplicateLhsTBox := by
  rintro ⟨_, hnd⟩; simp [sampleDuplicateLhsTBox] at hnd
/-- Concrete consistent $\mathcal{ALC}$ knowledge base witnessed on a two-element domain. -/
def sampleConsistentKB : ALCKnowledgeBase SampleIndividual SampleConcept SampleRole :=
  { abox := { .conceptAssertion .alice (.atom .Mother),
      .roleAssertion .alice .bob .hasChild, .conceptAssertion .bob (.atom .Human) }
    tbox := { ⟨.atom .Mother, .and (.atom .Female) (.atom .Parent)⟩,
      ⟨.atom .Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩ } }
/-- `sampleConsistentKB` is consistent. -/
theorem alcIsConsistentKB_sampleConsistentKB : ALCIsConsistentKB sampleConsistentKB := by
  refine ⟨⟨SampleIndividual, ⟨.alice⟩,
    fun | .Mother | .Female | .Parent => {.alice} | .Human => {.alice, .bob},
    fun .hasChild => {(.alice, .bob)}⟩, id, fun α hα ↦ ?_, fun ax hax ↦ ?_⟩
  · rcases (by simpa [sampleConsistentKB] using hα :
      α = .conceptAssertion .alice (.atom .Mother) ∨ α = .roleAssertion .alice .bob .hasChild ∨
        α = .conceptAssertion .bob (.atom .Human)) with rfl | rfl | rfl <;> simp
  · rcases (by simpa [sampleConsistentKB] using hax :
      ax = ⟨.atom .Mother, .and (.atom .Female) (.atom .Parent)⟩ ∨
        ax = ⟨.atom .Parent, .and (.atom .Human) (.existsRel .hasChild (.atom .Human))⟩) with
      rfl | rfl <;> ext x <;> simp
/-- Concrete inconsistent $\mathcal{ALC}$ knowledge base (`alice : Parent ∧ ¬ Parent`). -/
def sampleInconsistentKB : ALCKnowledgeBase SampleIndividual SampleConcept SampleRole :=
  { abox := { .conceptAssertion .alice (.and (.atom .Parent) (.neg (.atom .Parent))) }, tbox := ∅ }
/-- `sampleInconsistentKB` is inconsistent. -/
theorem not_alcIsConsistentKB_sampleInconsistentKB : ¬ ALCIsConsistentKB sampleInconsistentKB := by
  rintro ⟨I, indVal, habox, _⟩
  simpa using habox (.conceptAssertion .alice (.and (.atom .Parent) (.neg (.atom .Parent))))
    (by simp [sampleInconsistentKB])

end ConcreteWitnesses

end Papers.arxiv_2307_09561
