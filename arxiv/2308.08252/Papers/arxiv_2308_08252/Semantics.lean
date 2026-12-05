module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hirschbrunn, Yevgeny Kazakov,
   "Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts",
   arXiv:2308.08252, https://arxiv.org/abs/2308.08252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08252.Syntax

/-!
# Schema Semantics, Second-Order Semantics, Lemma 1, and Section 2 Examples

Formalizes interpretations, valuations, schema semantics (Definition 2), second-order semantics
(Definition 3), the comparison showing second-order semantics is stronger than schema semantics,
Lemma 1 (`lem:emptyEta`), and Examples 1–4 (`example:syntax`, `ex:schema:conservativity`,
`ex:not-range-restricted`, `ex:not-safe`) of `arXiv:2308.08252`.

## Main definitions

* `Papers.arxiv_2308_08252.Interp`: description logic interpretation with nonempty domain.
* `Papers.arxiv_2308_08252.Valuation`: variable assignment `NX → Set I.Dom`.
* `Papers.arxiv_2308_08252.ELXConcept.eval`, `ModelsAt`, `ModelsSO`, `SOEntails`:
  second-order semantics (Definition 3).
* `Papers.arxiv_2308_08252.GroundEntails`, `SchemaEntails`, `ELSchemaEntails`:
  ground entailment and schema semantics (Definition 2).

## Main results

* `Papers.arxiv_2308_08252.soEntails_of_schemaEntails`: second-order semantics is at least as
  strong as schema semantics.
* `Papers.arxiv_2308_08252.eval_eq_empty_of_valuation_empty`: Lemma 1 (`lem:emptyEta`).
* `Papers.arxiv_2308_08252.example2_beta_entails_alpha`,
  `example2_alpha_entails_beta_of_or_closed`, `example2_kb_alpha_not_elSchemaEntails`,
  `example2_kb_alpha_soEntails`, `example3_soEntails`, `example3_not_elSchemaEntails`,
  `example4_soEntails`, `example4_not_elSchemaEntails`: Examples 2–4 of Section 2.
-/

public section

namespace Papers.arxiv_2308_08252

universe u v w d d'

/-- A description logic interpretation `I = (Δ^I, ·^I)` over concept names `NC` and role names
`NR` with nonempty domain `Dom` (standard DL semantics, Definitions 2–3, 7 of `arXiv:2308.08252`).
-/
structure Interp (NC : Type u) (NR : Type v) : Type (max u v (d + 1)) where
  /-- The nonempty domain `Δ^I` of the interpretation. -/
  Dom : Type d
  /-- Witness that `Δ^I` is nonempty. -/
  nonempty : Nonempty Dom
  /-- Interpretation `A^I ⊆ Δ^I` of atomic concept names. -/
  concept : NC → Set Dom
  /-- Interpretation `r^I ⊆ Δ^I × Δ^I` of role names. -/
  role : NR → Set (Dom × Dom)

/-- A valuation (variable assignment) for an interpretation `I` assigns a subset `η(X) ⊆ Δ^I` to
each concept variable `X ∈ N_X` (Definition 3 of `arXiv:2308.08252`). -/
abbrev Valuation {NC : Type u} {NR : Type v} (I : Interp.{u, v, d} NC NR) (NX : Type w) :
    Type (max w d) :=
  NX → Set I.Dom

namespace Interp

variable {NC : Type u} {NR : Type v}

/-- Universe-lift an interpretation from `Type d` to `Type (max d d')`. -/
@[expose] def ulift (I : Interp.{u, v, d} NC NR) : Interp.{u, v, max d d'} NC NR where
  Dom := ULift.{d'} I.Dom
  nonempty := I.nonempty.map ULift.up
  concept A := {x | x.down ∈ I.concept A}
  role r := {p | (p.1.down, p.2.down) ∈ I.role r}

/-- Pull a valuation on `I.ulift` back to a valuation on `I`. -/
@[expose] def downValuation {NX : Type w} (I : Interp.{u, v, d} NC NR)
    (η : Valuation (Interp.ulift.{u, v, d, d'} I) NX) : Valuation I NX :=
  fun X => {a | ULift.up a ∈ η X}

/-- Push a valuation on `I` forward to a valuation on `I.ulift`. -/
@[expose] def upValuation {NX : Type w} (I : Interp.{u, v, d} NC NR)
    (η : Valuation I NX) : Valuation (Interp.ulift.{u, v, d, d'} I) NX :=
  fun X => {x | x.down ∈ η X}

end Interp

namespace ELXConcept

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Interpretation `C^{I, η}` of an `ELX` concept `C` under interpretation `I` and valuation `η`
(Definition 3 of `arXiv:2308.08252`). -/
def eval (I : Interp.{u, v, d} NC NR) (η : Valuation I NX) :
    ELXConcept NC NR NX → Set I.Dom
  | .top => Set.univ
  | .atom A => I.concept A
  | .var X => η X
  | .and C D => C.eval I η ∩ D.eval I η
  | .existsR r C => {a | ∃ b ∈ C.eval I η, (a, b) ∈ I.role r}

@[simp] theorem eval_top (I : Interp.{u, v, d} NC NR) (η : Valuation I NX) :
    (top : ELXConcept NC NR NX).eval I η = Set.univ := by rfl

@[simp] theorem eval_atom (I : Interp.{u, v, d} NC NR) (η : Valuation I NX) (A : NC) :
    (atom A : ELXConcept NC NR NX).eval I η = I.concept A := by rfl

@[simp] theorem eval_var (I : Interp.{u, v, d} NC NR) (η : Valuation I NX) (X : NX) :
    (var X : ELXConcept NC NR NX).eval I η = η X := by rfl

@[simp] theorem eval_and (I : Interp.{u, v, d} NC NR) (η : Valuation I NX)
    (C D : ELXConcept NC NR NX) :
    (and C D).eval I η = C.eval I η ∩ D.eval I η := by rfl

@[simp] theorem eval_existsR (I : Interp.{u, v, d} NC NR) (η : Valuation I NX)
    (r : NR) (C : ELXConcept NC NR NX) :
    (existsR r C).eval I η = {a | ∃ b ∈ C.eval I η, (a, b) ∈ I.role r} := by rfl

/-- Valuations agreeing on `vars(C)` yield the same concept interpretation `C^{I, η}`. -/
theorem eval_congr {I : Interp.{u, v, d} NC NR} {η₁ η₂ : Valuation I NX}
    {C : ELXConcept NC NR NX} (h : ∀ X ∈ C.vars, η₁ X = η₂ X) :
    C.eval I η₁ = C.eval I η₂ := by
  induction C with
  | top | atom _ => rfl
  | var X => exact h X (by simp)
  | and C D ihC ihD =>
    simp only [eval_and]
    rw [ihC fun X hX => h X (by simp [hX]), ihD fun X hX => h X (by simp [hX])]
  | existsR r C ih =>
    simp only [eval_existsR]
    rw [ih fun X hX => h X (by simpa only [vars_existsR] using hX)]

/-- Ground concepts have valuation-independent interpretations. -/
theorem eval_of_isGround {I : Interp.{u, v, d} NC NR} {C : ELXConcept NC NR NX}
    (hC : C.IsGround) (η₁ η₂ : Valuation I NX) :
    C.eval I η₁ = C.eval I η₂ :=
  eval_congr fun X hX =>
    False.elim ((isGround_iff_forall_not_mem_vars C).mp hC X hX)

/-- Ground interpretation `C^I` of a ground `EL` concept `C` (evaluated under the empty
valuation, which agrees with every valuation on ground concepts). -/
def evalGround (I : Interp.{u, v, d} NC NR) (C : ELXConcept NC NR NX) : Set I.Dom :=
  C.eval I (fun _ => ∅)

theorem eval_eq_evalGround {I : Interp.{u, v, d} NC NR} {C : ELXConcept NC NR NX}
    (hC : C.IsGround) (η : Valuation I NX) :
    C.eval I η = C.evalGround I :=
  eval_of_isGround hC η _

@[simp] theorem evalGround_top (I : Interp.{u, v, d} NC NR) :
    (top : ELXConcept NC NR NX).evalGround I = Set.univ := by rfl

@[simp] theorem evalGround_atom (I : Interp.{u, v, d} NC NR) (A : NC) :
    (atom A : ELXConcept NC NR NX).evalGround I = I.concept A := by rfl

@[simp] theorem evalGround_and (I : Interp.{u, v, d} NC NR) (C D : ELXConcept NC NR NX) :
    (and C D).evalGround I = C.evalGround I ∩ D.evalGround I := by rfl

@[simp] theorem evalGround_existsR (I : Interp.{u, v, d} NC NR) (r : NR)
    (C : ELXConcept NC NR NX) :
    (existsR r C).evalGround I = {a | ∃ b ∈ C.evalGround I, (a, b) ∈ I.role r} := by rfl

/-- Substitution lemma: `(C.subst θ)^{I, η} = C^{I, X ↦ (θ X)^{I, η}}`. -/
theorem eval_subst (I : Interp.{u, v, d} NC NR) (η : Valuation I NX)
    (θ : NX → ELXConcept NC NR NX) (C : ELXConcept NC NR NX) :
    (C.subst θ).eval I η = C.eval I (fun X => (θ X).eval I η) := by
  induction C with
  | top | atom _ | var _ => rfl
  | and C D ihC ihD => simp only [subst_and, eval_and, ihC, ihD]
  | existsR r C ih => simp only [subst_existsR, eval_existsR, ih]

/-- Universe-lifting preserves `ELX` concept evaluation. -/
theorem mem_eval_ulift_iff (I : Interp.{u, v, d} NC NR)
    (η : Valuation (Interp.ulift.{u, v, d, d'} I) NX) (C : ELXConcept NC NR NX)
    (x : ULift.{d'} I.Dom) :
    x ∈ C.eval (Interp.ulift.{u, v, d, d'} I) η ↔
      x.down ∈ C.eval I (Interp.downValuation.{u, v, w, d, d'} I η) := by
  induction C generalizing x with
  | top => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | atom A => rfl
  | var X =>
    cases x
    rfl
  | and C D ihC ihD =>
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨(ihC x).mp h₁, (ihD x).mp h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨(ihC x).mpr h₁, (ihD x).mpr h₂⟩⟩
  | existsR r C ih =>
    simp only [eval_existsR, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y.down, (ih y).mp hy, hxy⟩
    · rintro ⟨b, hb, hab⟩
      exact ⟨ULift.up b, (ih (ULift.up b)).mpr hb, hab⟩

/-- **Lemma 1 (`lem:emptyEta`, `main.tex:415-419`)**: If an `ELX` concept `D` contains a concept
variable `X` and `η(X) = ∅`, then `D^{I, η} = ∅`. -/
theorem eval_eq_empty_of_valuation_empty (I : Interp.{u, v, d} NC NR)
    {D : ELXConcept NC NR NX} {X : NX} (hX : X ∈ D.vars) {η : Valuation I NX}
    (hη : η X = ∅) : D.eval I η = ∅ := by
  induction D with
  | top => simp only [vars_top, Set.mem_empty_iff_false] at hX
  | atom _ => simp only [vars_atom, Set.mem_empty_iff_false] at hX
  | var Y =>
    simp only [vars_var, Set.mem_singleton_iff] at hX
    subst hX
    exact hη
  | existsR r E ih =>
    rw [vars_existsR] at hX
    have hE : E.eval I η = ∅ := ih hX
    ext a
    simp only [eval_existsR, hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and,
      exists_false]
  | and E₁ E₂ ih₁ ih₂ =>
    simp only [vars_and, Set.mem_union] at hX
    rcases hX with h₁ | h₂
    · simp only [eval_and, ih₁ h₁, Set.empty_inter]
    · simp only [eval_and, ih₂ h₂, Set.inter_empty]

end ELXConcept

/-! ### Satisfaction and Entailment for `ELX` -/

section ELXSemantics

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- `I ⊨²_η α`: axiom `C ⊑ D` is satisfied under interpretation `I` and valuation `η`
(Definition 3 of `arXiv:2308.08252`). -/
def ModelsAt (I : Interp.{u, v, d} NC NR) (η : Valuation I NX) (α : ELXAxiom NC NR NX) : Prop :=
  α.lhs.eval I η ⊆ α.rhs.eval I η

theorem modelsAt_iff {I : Interp.{u, v, d} NC NR} {η : Valuation I NX} {α : ELXAxiom NC NR NX} :
    ModelsAt I η α ↔ α.lhs.eval I η ⊆ α.rhs.eval I η := by rfl

/-- `I ⊨² α`: axiom `α` is satisfied in `I` under second-order semantics
(Definition 3 of `arXiv:2308.08252`). -/
def ModelsSO (I : Interp.{u, v, d} NC NR) (α : ELXAxiom NC NR NX) : Prop :=
  ∀ η : Valuation I NX, ModelsAt I η α

theorem modelsSO_iff {I : Interp.{u, v, d} NC NR} {α : ELXAxiom NC NR NX} :
    ModelsSO I α ↔ ∀ η : Valuation I NX, ModelsAt I η α := by rfl

/-- `I ⊨² K`: ontology `K` is satisfied in `I` under second-order semantics. -/
def ModelsSOOntology (I : Interp.{u, v, d} NC NR) (K : ELXOntology NC NR NX) : Prop :=
  ∀ β ∈ K, ModelsSO I β

theorem modelsSOOntology_iff {I : Interp.{u, v, d} NC NR} {K : ELXOntology NC NR NX} :
    ModelsSOOntology I K ↔ ∀ β ∈ K, ModelsSO I β := by rfl

/-- `K ⊨² α`: second-order entailment (Definition 3 of `arXiv:2308.08252`), quantified over
interpretations with domains in `Type d`. -/
def SOEntails (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) : Prop :=
  ∀ I : Interp.{u, v, d} NC NR, ModelsSOOntology I K → ModelsSO I α

theorem soEntails_iff {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX} :
    SOEntails.{u, v, w, d} K α ↔
      ∀ I : Interp.{u, v, d} NC NR, ModelsSOOntology I K → ModelsSO I α := by rfl

/-- Classical (ground) satisfaction `I ⊨ α` of a ground `EL` axiom `α`. -/
def ModelsGround (I : Interp.{u, v, d} NC NR) (α : ELXAxiom NC NR NX) : Prop :=
  α.lhs.evalGround I ⊆ α.rhs.evalGround I

theorem modelsGround_iff {I : Interp.{u, v, d} NC NR} {α : ELXAxiom NC NR NX} :
    ModelsGround I α ↔ α.lhs.evalGround I ⊆ α.rhs.evalGround I := by rfl

/-- Classical (ground) satisfaction `I ⊨ G` of a ground `EL` ontology `G`. -/
def ModelsGroundOntology (I : Interp.{u, v, d} NC NR) (G : ELXOntology NC NR NX) : Prop :=
  ∀ β ∈ G, ModelsGround I β

theorem modelsGroundOntology_iff {I : Interp.{u, v, d} NC NR} {G : ELXOntology NC NR NX} :
    ModelsGroundOntology I G ↔ ∀ β ∈ G, ModelsGround I β := by rfl

/-- Classical (ground) entailment `G ⊨ α` of a ground `EL` axiom `α` from a ground ontology `G`. -/
def GroundEntails (G : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) : Prop :=
  ∀ I : Interp.{u, v, d} NC NR, ModelsGroundOntology I G → ModelsGround I α

theorem groundEntails_iff {G : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX} :
    GroundEntails.{u, v, w, d} G α ↔
      ∀ I : Interp.{u, v, d} NC NR, ModelsGroundOntology I G → ModelsGround I α := by rfl

/-- Schema semantics entailment `K ⊨*_H α` for a concept base `H`
(Definition 2 / `def:semantics:schema` of `arXiv:2308.08252`):
every `H`-ground instance of `α` is classically entailed by `K_{↓ H}`. -/
def SchemaEntails (H : Set (ELXConcept NC NR NX))
    (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) : Prop :=
  ∀ α' ∈ α.instances H, GroundEntails.{u, v, w, d} (ELXOntology.instances H K) α'

theorem schemaEntails_iff {H : Set (ELXConcept NC NR NX)}
    {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX} :
    SchemaEntails.{u, v, w, d} H K α ↔
      ∀ α' ∈ α.instances H, GroundEntails.{u, v, w, d} (ELXOntology.instances H K) α' := by rfl

/-- Schema semantics entailment `K ⊨*_EL α` with concept base `H = EL` (all ground `EL` concepts;
Definition 2 of `arXiv:2308.08252`). -/
def ELSchemaEntails (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) : Prop :=
  SchemaEntails.{u, v, w, d} (ELXConcept.elConcepts NC NR NX) K α

theorem elSchemaEntails_iff {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX} :
    ELSchemaEntails.{u, v, w, d} K α ↔
      SchemaEntails.{u, v, w, d} (ELXConcept.elConcepts NC NR NX) K α := by rfl

/-- On a ground axiom, `ModelsAt I η α` agrees with `ModelsGround I α`. -/
theorem modelsAt_iff_modelsGround {I : Interp.{u, v, d} NC NR} {α : ELXAxiom NC NR NX}
    (hα : α.IsGround) (η : Valuation I NX) :
    ModelsAt I η α ↔ ModelsGround I α := by
  rw [ELXAxiom.isGround_iff] at hα
  simp only [ModelsAt, ModelsGround, ELXConcept.eval_eq_evalGround hα.1,
    ELXConcept.eval_eq_evalGround hα.2]

/-- On a ground axiom, `ModelsSO I α` agrees with `ModelsGround I α`. -/
theorem modelsSO_iff_modelsGround {I : Interp.{u, v, d} NC NR} {α : ELXAxiom NC NR NX}
    (hα : α.IsGround) : ModelsSO I α ↔ ModelsGround I α := by
  constructor
  · intro h
    exact (modelsAt_iff_modelsGround hα (fun _ => ∅)).mp (h (fun _ => ∅))
  · intro h η
    exact (modelsAt_iff_modelsGround hα η).mpr h

/-- Universe lifting preserves second-order axiom satisfaction. -/
theorem modelsSO_ulift_iff {I : Interp.{u, v, d} NC NR} {α : ELXAxiom NC NR NX} :
    ModelsSO (Interp.ulift.{u, v, d, d'} I) α ↔ ModelsSO I α := by
  constructor
  · intro h η a ha
    let η' := Interp.upValuation.{u, v, w, d, d'} I η
    have hmem : ULift.up a ∈ α.lhs.eval (Interp.ulift.{u, v, d, d'} I) η' :=
      (ELXConcept.mem_eval_ulift_iff I η' α.lhs (ULift.up a)).mpr ha
    have hres := h η' hmem
    exact (ELXConcept.mem_eval_ulift_iff I η' α.rhs (ULift.up a)).mp hres
  · intro h η x hx
    have hdown := (ELXConcept.mem_eval_ulift_iff I η α.lhs x).mp hx
    have hres := h (Interp.downValuation.{u, v, w, d, d'} I η) hdown
    exact (ELXConcept.mem_eval_ulift_iff I η α.rhs x).mpr hres

/-- Universe lifting preserves ground axiom satisfaction. -/
theorem modelsGround_ulift_iff {I : Interp.{u, v, d} NC NR} {α : ELXAxiom NC NR NX} :
    ModelsGround (Interp.ulift.{u, v, d, d'} I) α ↔ ModelsGround I α := by
  constructor
  · intro h a ha
    have hmem : ULift.up a ∈ α.lhs.evalGround (Interp.ulift.{u, v, d, d'} I) :=
      (ELXConcept.mem_eval_ulift_iff I (fun _ => ∅) α.lhs (ULift.up a)).mpr ha
    exact (ELXConcept.mem_eval_ulift_iff I (fun _ => ∅) α.rhs (ULift.up a)).mp (h hmem)
  · intro h x hx
    have hdown := (ELXConcept.mem_eval_ulift_iff I (fun _ => ∅) α.lhs x).mp hx
    exact (ELXConcept.mem_eval_ulift_iff I (fun _ => ∅) α.rhs x).mpr (h hdown)

/-- Universe lifting preserves second-order ontology satisfaction. -/
theorem modelsSOOntology_ulift_iff {I : Interp.{u, v, d} NC NR} {K : ELXOntology NC NR NX} :
    ModelsSOOntology (Interp.ulift.{u, v, d, d'} I) K ↔ ModelsSOOntology I K := by
  simp only [ModelsSOOntology, modelsSO_ulift_iff]

/-- Every second-order model of `K` satisfies all `H`-ground instances `K_{↓ H}` when `H` consists
of ground `EL` concepts. -/
theorem modelsGroundOntology_instances_of_modelsSO {I : Interp.{u, v, d} NC NR}
    {H : Set (ELXConcept NC NR NX)}
    {K : ELXOntology NC NR NX} (hI : ModelsSOOntology I K) :
    ModelsGroundOntology I (ELXOntology.instances H K) := by
  intro γ hγ
  rw [ELXOntology.mem_instances] at hγ
  rcases hγ with ⟨β, hβ, hinst⟩
  rcases (ELXAxiom.mem_instances).mp hinst with ⟨θ, -, rfl⟩
  let η : Valuation I NX := fun X => (θ X).evalGround I
  have hβη : ModelsAt I η β := hI β hβ η
  intro a ha
  have hlhs : (β.lhs.subst θ).evalGround I = β.lhs.eval I η := by
    simpa only [ELXConcept.evalGround, η] using ELXConcept.eval_subst I (fun _ => ∅) θ β.lhs
  have hrhs : (β.rhs.subst θ).evalGround I = β.rhs.eval I η := by
    simpa only [ELXConcept.evalGround, η] using ELXConcept.eval_subst I (fun _ => ∅) θ β.rhs
  rw [ELXAxiom.subst_lhs, hlhs] at ha
  rw [ELXAxiom.subst_rhs, hrhs]
  exact hβη ha

/-- Second-order semantics is at least as strong as schema semantics for ground conclusions
(Section 1 & Section 2 of `arXiv:2308.08252`). -/
theorem soEntails_of_schemaEntails {H : Set (ELXConcept NC NR NX)}
    {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX}
    (hα : α.IsGround) (h : SchemaEntails.{u, v, w, d} H K α) :
    SOEntails.{u, v, w, d} K α := by
  intro I hI
  rw [modelsSO_iff_modelsGround hα]
  have hmem : α ∈ α.instances H := by
    rw [ELXAxiom.instances_of_isGround H hα]
    exact Set.mem_singleton α
  exact h α hmem I (modelsGroundOntology_instances_of_modelsSO hI)

/-- Non-range-restricted consequence (Section 2, lines 411–413 of `arXiv:2308.08252`):
if `X ∈ vars(D) \ vars(C)` and `I ⊨² C ⊑ D`, then `C^{I, η} = ∅` for every valuation `η`. -/
theorem eval_lhs_eq_empty_of_not_rangeRestricted {I : Interp.{u, v, d} NC NR}
    {C D : ELXConcept NC NR NX} {X : NX} (hXD : X ∈ D.vars) (hXC : X ∉ C.vars)
    (hI : ModelsSO I ⟨C, D⟩) (η : Valuation I NX) : C.eval I η = ∅ := by
  classical
  let η' : Valuation I NX := fun Y => if Y = X then ∅ else η Y
  have hCeq : C.eval I η = C.eval I η' := by
    apply ELXConcept.eval_congr
    intro Y hY
    have hYX : Y ≠ X := fun h => hXC (h ▸ hY)
    simp only [η', hYX, ↓reduceIte]
  have hDempty : D.eval I η' = ∅ :=
    ELXConcept.eval_eq_empty_of_valuation_empty I hXD (by simp [η'])
  rw [hCeq]
  exact Set.eq_empty_of_subset (by rw [← hDempty]; exact hI η') rfl

end ELXSemantics

/-! ### `ALCX` Semantics (for Examples 1 and 2 of `arXiv:2308.08252`) -/

namespace ALCXConcept

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Interpretation `C^{I, η}` of an `ALCX` concept under `I` and `η`. -/
def eval (I : Interp.{u, v, d} NC NR) (η : Valuation I NX) :
    ALCXConcept NC NR NX → Set I.Dom
  | .top => Set.univ
  | .bot => ∅
  | .atom A => I.concept A
  | .var X => η X
  | .neg C => (C.eval I η)ᶜ
  | .and C D => C.eval I η ∩ D.eval I η
  | .or C D => C.eval I η ∪ D.eval I η
  | .existsR r C => {a | ∃ b ∈ C.eval I η, (a, b) ∈ I.role r}
  | .forallR r C => {a | ∀ b, (a, b) ∈ I.role r → b ∈ C.eval I η}

/-- Ground interpretation `C^I` of an `ALCX` concept. -/
def evalGround (I : Interp.{u, v, d} NC NR) (C : ALCXConcept NC NR NX) : Set I.Dom :=
  C.eval I (fun _ => ∅)

@[simp] theorem eval_toALCX (I : Interp.{u, v, d} NC NR) (η : Valuation I NX)
    (C : ELXConcept NC NR NX) : C.toALCX.eval I η = C.eval I η := by
  induction C with
  | top | atom _ | var _ => rfl
  | and C D ihC ihD =>
    simp only [ELXConcept.toALCX_and, eval, ELXConcept.eval_and, ihC, ihD]
  | existsR r C ih =>
    simp only [ELXConcept.toALCX_existsR, eval, ELXConcept.eval_existsR, ih]

@[simp] theorem evalGround_toALCX (I : Interp.{u, v, d} NC NR) (C : ELXConcept NC NR NX) :
    C.toALCX.evalGround I = C.evalGround I :=
  eval_toALCX I (fun _ => ∅) C

theorem eval_subst (I : Interp.{u, v, d} NC NR) (η : Valuation I NX)
    (θ : NX → ALCXConcept NC NR NX) (C : ALCXConcept NC NR NX) :
    (C.subst θ).eval I η = C.eval I (fun X => (θ X).eval I η) := by
  induction C with
  | top | bot | atom _ | var _ => rfl
  | neg C ih => simp only [subst_neg, eval, ih]
  | and C D ihC ihD => simp only [subst_and, eval, ihC, ihD]
  | or C D ihC ihD => simp only [subst_or, eval, ihC, ihD]
  | existsR r C ih => simp only [subst_existsR, eval, ih]
  | forallR r C ih => simp only [subst_forallR, eval, ih]

end ALCXConcept

section ALCXSemantics

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Ground satisfaction `I ⊨ α` of an `ALCX` axiom. -/
def ALCXModelsGround (I : Interp.{u, v, d} NC NR) (α : ALCXAxiom NC NR NX) : Prop :=
  α.lhs.evalGround I ⊆ α.rhs.evalGround I

/-- Ground satisfaction `I ⊨ G` of an `ALCX` ontology. -/
def ALCXModelsGroundOntology (I : Interp.{u, v, d} NC NR) (G : ALCXOntology NC NR NX) : Prop :=
  ∀ β ∈ G, ALCXModelsGround I β

/-- Ground entailment `G ⊨ α` in `ALC`. -/
def ALCXGroundEntails (G : ALCXOntology NC NR NX) (α : ALCXAxiom NC NR NX) : Prop :=
  ∀ I : Interp.{u, v, d} NC NR, ALCXModelsGroundOntology I G → ALCXModelsGround I α

/-- Schema semantics entailment `K ⊨*_H α` in `ALCX` (Definition 2 of `arXiv:2308.08252`). -/
def ALCXSchemaEntails (H : Set (ALCXConcept NC NR NX))
    (K : ALCXOntology NC NR NX) (α : ALCXAxiom NC NR NX) : Prop :=
  ∀ α' ∈ α.instances H, ALCXGroundEntails.{u, v, w, d} (ALCXOntology.instances H K) α'

end ALCXSemantics

/-! ### Examples 1–4 of Section 2 (`arXiv:2308.08252`) -/

section Section2Examples

/-- **Example 1 (`example:syntax`, `main.tex:277-296`)**: positive/negative subconcepts and
variables of `α = ∃r.X ⊓ ∃s.X ⊑ ∃t.X` and `β = ∃r.X ⊓ ∃s.Y ⊑ ∃t.(X ⊔ Y)`. -/
theorem example1_syntax_facts {NC NR NX : Type u} (r s t : NR) (X Y : NX) :
    let α : ELXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var X)), .existsR t (.var X)⟩
    let β : ALCXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var Y)), .existsR t (.or (.var X) (.var Y))⟩
    α.subPos = {.existsR t (.var X), .var X} ∧
      β.subNeg = {.and (.existsR r (.var X)) (.existsR s (.var Y)),
        .existsR r (.var X), .existsR s (.var Y), .var X, .var Y} ∧
      β.vars = {X, Y} := by
  intro α β
  refine ⟨?_, ?_, ?_⟩
  · ext C
    simp [α]
  · ext C
    simp only [β, ALCXAxiom.subNeg_mk, ALCXConcept.subPol_existsR, ALCXConcept.subPol_or,
      ALCXConcept.subPol_and, ALCXConcept.subPol_var, Bool.false_eq_true, ↓reduceIte,
      Set.empty_union, Set.union_empty, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    tauto
  · ext Z
    simp only [β, ALCXAxiom.vars_mk, ALCXConcept.vars_and, ALCXConcept.vars_existsR,
      ALCXConcept.vars_or, ALCXConcept.vars_var, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    tauto

/-- **Example 2, Part 1 (`ex:schema:conservativity`, `main.tex:321-327`)**:
`{β} ⊨*_H α` for every concept base `H`, where `α = ∃r.X ⊓ ∃s.X ⊑ ∃t.X` and
`β = ∃r.X ⊓ ∃s.Y ⊑ ∃t.(X ⊔ Y)`. -/
theorem example2_beta_entails_alpha {NC NR NX : Type u} (r s t : NR) (X Y : NX)
    (H : Set (ALCXConcept NC NR NX)) :
    let α : ALCXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var X)), .existsR t (.var X)⟩
    let β : ALCXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var Y)), .existsR t (.or (.var X) (.var Y))⟩
    ALCXSchemaEntails.{u, u, u, d} H {β} α := by
  intro α β α' hα' I hI
  rcases ALCXAxiom.mem_instances.mp hα' with ⟨θ, hθ, rfl⟩
  let θ' : NX → ALCXConcept NC NR NX := fun _ => θ X
  have hβ' : β.subst θ' ∈ ALCXOntology.instances H {β} := by
    rw [ALCXOntology.mem_instances]
    refine ⟨β, Set.mem_singleton β, ALCXAxiom.mem_instances.mpr ?_⟩
    exact ⟨θ', fun _ _ => hθ X (by simp [α]), rfl⟩
  have hmod := hI (β.subst θ') hβ'
  intro a ha
  have ha' : a ∈ (β.subst θ').lhs.evalGround I := by
    simpa [α, β, θ', ALCXConcept.evalGround, ALCXConcept.eval] using ha
  have hres := hmod ha'
  simpa [α, β, θ', ALCXConcept.evalGround, ALCXConcept.eval] using hres

/-- **Example 2, Part 2 (`ex:schema:conservativity`, `main.tex:328-332`)**:
If `H` is closed under concept disjunction `⊔` (in particular, `H = ALC`), then `{α} ⊨*_H β`. -/
theorem example2_alpha_entails_beta_of_or_closed {NC NR NX : Type u} (r s t : NR) (X Y : NX)
    {H : Set (ALCXConcept NC NR NX)} (hH : ∀ C ∈ H, ∀ D ∈ H, ALCXConcept.or C D ∈ H) :
    let α : ALCXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var X)), .existsR t (.var X)⟩
    let β : ALCXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var Y)), .existsR t (.or (.var X) (.var Y))⟩
    ALCXSchemaEntails.{u, u, u, d} H {α} β := by
  intro α β β' hβ' I hI
  rcases ALCXAxiom.mem_instances.mp hβ' with ⟨θ, hθ, rfl⟩
  have hXmem : X ∈ β.vars := by simp [β]
  have hYmem : Y ∈ β.vars := by simp [β]
  let θ' : NX → ALCXConcept NC NR NX := fun _ => .or (θ X) (θ Y)
  have hα' : α.subst θ' ∈ ALCXOntology.instances H {α} := by
    rw [ALCXOntology.mem_instances]
    refine ⟨α, Set.mem_singleton α, ALCXAxiom.mem_instances.mpr ?_⟩
    exact ⟨θ', fun _ _ => hH _ (hθ X hXmem) _ (hθ Y hYmem), rfl⟩
  have hmod := hI (α.subst θ') hα'
  intro a ha
  simp only [β, ALCXAxiom.subst_lhs, ALCXAxiom.subst_rhs, ALCXConcept.subst_and,
    ALCXConcept.subst_or, ALCXConcept.subst_existsR, ALCXConcept.subst_var,
    ALCXConcept.evalGround, ALCXConcept.eval, Set.mem_inter_iff, Set.mem_ofPred_eq] at ha ⊢
  rcases ha with ⟨⟨b₁, hb₁, hrb₁⟩, ⟨b₂, hb₂, hsb₂⟩⟩
  have ha' : a ∈ (α.subst θ').lhs.evalGround I := by
    simp only [α, θ', ALCXAxiom.subst_lhs, ALCXConcept.subst_and, ALCXConcept.subst_existsR,
      ALCXConcept.subst_var, ALCXConcept.evalGround, ALCXConcept.eval, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨⟨b₁, Or.inl hb₁, hrb₁⟩, ⟨b₂, Or.inr hb₂, hsb₂⟩⟩
  have hres := hmod ha'
  simpa only [α, θ', ALCXAxiom.subst_rhs, ALCXConcept.subst_existsR, ALCXConcept.subst_var,
    ALCXConcept.evalGround, ALCXConcept.eval, Set.mem_ofPred_eq] using hres

/-- **Example 2, Part 3 (`ex:schema:conservativity`, `main.tex:336-343`)**:
`K ∪ {β} ⊨*_EL A ⊑ D` for `K = {A ⊑ ∃r.B ⊓ ∃s.C, ∃t.B ⊑ D, ∃t.C ⊑ D}`. -/
theorem example2_kb_beta_entails {NC NR NX : Type u}
    (A B C D : NC) (r s t : NR) (X Y : NX) (hXY : X ≠ Y) :
    let α₀ : ALCXAxiom NC NR NX := ⟨.atom A, .and (.existsR r (.atom B)) (.existsR s (.atom C))⟩
    let α₁ : ALCXAxiom NC NR NX := ⟨.existsR t (.atom B), .atom D⟩
    let α₂ : ALCXAxiom NC NR NX := ⟨.existsR t (.atom C), .atom D⟩
    let β : ALCXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var Y)), .existsR t (.or (.var X) (.var Y))⟩
    ALCXSchemaEntails.{u, u, u, d} (ALCXConcept.elConceptsInALCX NC NR NX)
      {α₀, α₁, α₂, β} ⟨.atom A, .atom D⟩ := by
  classical
  intro α₀ α₁ α₂ β γ hγ I hI
  rcases ALCXAxiom.mem_instances.mp hγ with ⟨θ, -, rfl⟩
  have hmem0 : α₀ ∈ ALCXOntology.instances (ALCXConcept.elConceptsInALCX NC NR NX)
      {α₀, α₁, α₂, β} := by
    rw [ALCXOntology.mem_instances]
    refine ⟨α₀, by simp, ALCXAxiom.mem_instances.mpr ?_⟩
    exact ⟨fun _ => .top, fun Z hZ => by simp [α₀] at hZ, rfl⟩
  have hmem1 : α₁ ∈ ALCXOntology.instances (ALCXConcept.elConceptsInALCX NC NR NX)
      {α₀, α₁, α₂, β} := by
    rw [ALCXOntology.mem_instances]
    refine ⟨α₁, by simp, ALCXAxiom.mem_instances.mpr ?_⟩
    exact ⟨fun _ => .top, fun Z hZ => by simp [α₁] at hZ, rfl⟩
  have hmem2 : α₂ ∈ ALCXOntology.instances (ALCXConcept.elConceptsInALCX NC NR NX)
      {α₀, α₁, α₂, β} := by
    rw [ALCXOntology.mem_instances]
    refine ⟨α₂, by simp, ALCXAxiom.mem_instances.mpr ?_⟩
    exact ⟨fun _ => .top, fun Z hZ => by simp [α₂] at hZ, rfl⟩
  let θ' : NX → ALCXConcept NC NR NX := fun Z => if Z = X then .atom B else .atom C
  have hmemβ : β.subst θ' ∈ ALCXOntology.instances (ALCXConcept.elConceptsInALCX NC NR NX)
      {α₀, α₁, α₂, β} := by
    rw [ALCXOntology.mem_instances]
    refine ⟨β, by simp, ALCXAxiom.mem_instances.mpr ?_⟩
    refine ⟨θ', fun Z _ => ALCXConcept.mem_elConceptsInALCX.mpr ?_, rfl⟩
    by_cases hZX : Z = X
    · exact ⟨.atom B, ELXConcept.isGround_atom B, by simp [θ', hZX]⟩
    · exact ⟨.atom C, ELXConcept.isGround_atom C, by simp [θ', hZX]⟩
  intro a ha
  have h0 := hI α₀ hmem0 ha
  have hβlhs : a ∈ (β.subst θ').lhs.evalGround I := by
    simpa [α₀, β, θ', hXY.symm, ALCXConcept.evalGround, ALCXConcept.eval] using h0
  have hβrhs := hI (β.subst θ') hmemβ hβlhs
  simp only [β, θ', ↓reduceIte, hXY.symm, ALCXAxiom.subst_rhs, ALCXConcept.subst_existsR,
    ALCXConcept.subst_or, ALCXConcept.subst_var, ALCXConcept.evalGround, ALCXConcept.eval,
    Set.mem_ofPred_eq, Set.mem_union] at hβrhs
  rcases hβrhs with ⟨b, hbB | hbC, htab⟩
  · exact hI α₁ hmem1 ⟨b, hbB, htab⟩
  · exact hI α₂ hmem2 ⟨b, hbC, htab⟩

/-- **Example 2, Part 4 (`ex:schema:conservativity`, `main.tex:344-365`)**:
`K ∪ {α} ⊭*_EL A ⊑ D`, while `K ∪ {α} ⊨² A ⊑ D`. -/
theorem example2_kb_alpha_not_elSchemaEntails {NC NR NX : Type u}
    {A B C D : NC} {r s t : NR} (X : NX)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    let α : ELXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var X)), .existsR t (.var X)⟩
    let K : ELXOntology NC NR NX :=
      {⟨.atom A, .and (.existsR r (.atom B)) (.existsR s (.atom C))⟩,
       ⟨.existsR t (.atom B), .atom D⟩,
       ⟨.existsR t (.atom C), .atom D⟩,
       α}
    ¬ ELSchemaEntails.{u, u, u, 0} K ⟨.atom A, .atom D⟩ := by
  classical
  intro α K hEnt
  let I : Interp.{u, u, 0} NC NR :=
    { Dom := Fin 3
      nonempty := ⟨0⟩
      concept := fun E =>
        if E = A then {0} else if E = B then {1} else if E = C then {2} else ∅
      role := fun h =>
        if h = r then {(0, 1)} else if h = s then {(0, 2)} else if h = t then {(0, 0)} else ∅ }
  have hcard : ∀ F : ELXConcept NC NR NX, F.IsGround →
      F.evalGround I = Set.univ ∨ ∃ x : Fin 3, F.evalGround I ⊆ {x} := by
    intro F hF
    induction F with
    | top => exact Or.inl rfl
    | atom E =>
      right
      simp only [ELXConcept.evalGround_atom, I]
      split_ifs
      · exact ⟨0, Set.Subset.rfl⟩
      · exact ⟨1, Set.Subset.rfl⟩
      · exact ⟨2, Set.Subset.rfl⟩
      · exact ⟨0, Set.empty_subset _⟩
    | var Z => exact (ELXConcept.not_isGround_var Z hF).elim
    | and F₁ F₂ ih₁ ih₂ =>
      rw [ELXConcept.isGround_and_iff] at hF
      rcases ih₁ hF.1 with h₁ | ⟨x₁, hx₁⟩
      · rcases ih₂ hF.2 with h₂ | ⟨x₂, hx₂⟩
        · exact Or.inl (by simp [h₁, h₂])
        · exact Or.inr ⟨x₂, fun z hz => hx₂ hz.2⟩
      · exact Or.inr ⟨x₁, fun z hz => hx₁ hz.1⟩
    | existsR h E _ =>
      right
      refine ⟨0, fun z hz => ?_⟩
      simp only [ELXConcept.evalGround_existsR, Set.mem_ofPred_eq, I] at hz
      rcases hz with ⟨b, -, hzb⟩
      split_ifs at hzb
      · exact (Prod.mk.inj (Set.mem_singleton_iff.mp hzb)).1
      · exact (Prod.mk.inj (Set.mem_singleton_iff.mp hzb)).1
      · exact (Prod.mk.inj (Set.mem_singleton_iff.mp hzb)).1
      · exact hzb.elim
  have hI : ModelsGroundOntology I (ELXOntology.instances (ELXConcept.elConcepts NC NR NX) K) := by
    intro γ hγ
    rw [ELXOntology.mem_instances] at hγ
    rcases hγ with ⟨β, hβ, hinst⟩
    rcases ELXAxiom.mem_instances.mp hinst with ⟨θ, hθ, rfl⟩
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
    rcases hβ with rfl | rfl | rfl | rfl
    · intro x hx
      simp only [ELXAxiom.subst_lhs, ELXConcept.subst_atom, ELXConcept.evalGround_atom,
        I, ↓reduceIte, Set.mem_singleton_iff] at hx
      subst hx
      simp only [ELXAxiom.subst_rhs, ELXConcept.subst_and, ELXConcept.subst_existsR,
        ELXConcept.subst_atom, ELXConcept.evalGround_and, ELXConcept.evalGround_existsR,
        ELXConcept.evalGround_atom, Set.mem_inter_iff, Set.mem_ofPred_eq, I, ↓reduceIte,
        hAB.symm, hAC.symm, hBC.symm, hrs.symm]
      exact ⟨⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩⟩
    · intro x hx
      simp only [ELXAxiom.subst_lhs, ELXConcept.subst_existsR, ELXConcept.subst_atom,
        ELXConcept.evalGround_existsR, ELXConcept.evalGround_atom, Set.mem_ofPred_eq, I,
        hrt.symm, hst.symm, ↓reduceIte, Set.mem_singleton_iff, Prod.mk.injEq, hAB.symm] at hx
      rcases hx with ⟨b, rfl, -, hb0⟩
      exact absurd hb0 (by decide)
    · intro x hx
      simp only [ELXAxiom.subst_lhs, ELXConcept.subst_existsR, ELXConcept.subst_atom,
        ELXConcept.evalGround_existsR, ELXConcept.evalGround_atom, Set.mem_ofPred_eq, I,
        hrt.symm, hst.symm, ↓reduceIte, Set.mem_singleton_iff, Prod.mk.injEq, hAC.symm,
        hBC.symm] at hx
      rcases hx with ⟨b, rfl, -, hb0⟩
      exact absurd hb0 (by decide)
    · intro x hx
      have hθX : (θ X).IsGround :=
        ELXConcept.mem_elConcepts.mp (hθ X (by simp [α]))
      simp only [α, ELXAxiom.subst_lhs, ELXConcept.subst_and, ELXConcept.subst_existsR,
        ELXConcept.subst_var, ELXConcept.evalGround_and, ELXConcept.evalGround_existsR,
        Set.mem_inter_iff, Set.mem_ofPred_eq, I, ↓reduceIte, hrs.symm, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨b₁, hb₁, rfl, rfl⟩, ⟨b₂, hb₂, -, rfl⟩⟩
      rcases hcard (θ X) hθX with huniv | ⟨y, hy⟩
      · simp only [α, ELXAxiom.subst_rhs, ELXConcept.subst_existsR, ELXConcept.subst_var,
          ELXConcept.evalGround_existsR, Set.mem_ofPred_eq, I, hrt.symm, hst.symm, ↓reduceIte]
        refine ⟨0, ?_, rfl⟩
        rw [huniv]
        trivial
      · have h1 : (1 : Fin 3) = y := hy hb₁
        have h2 : (2 : Fin 3) = y := hy hb₂
        exact absurd (h1.trans h2.symm) (by decide)
  have hADg : (⟨.atom A, .atom D⟩ : ELXAxiom NC NR NX).IsGround :=
    (ELXAxiom.isGround_iff _).mpr ⟨ELXConcept.isGround_atom A, ELXConcept.isGround_atom D⟩
  have hmemAD : (⟨.atom A, .atom D⟩ : ELXAxiom NC NR NX) ∈
      (⟨.atom A, .atom D⟩ : ELXAxiom NC NR NX).instances (ELXConcept.elConcepts NC NR NX) := by
    rw [ELXAxiom.instances_of_isGround _ hADg]
    exact Set.mem_singleton _
  have hADmod := hEnt ⟨.atom A, .atom D⟩ hmemAD I hI
  have h0inD : (0 : Fin 3) ∈ (ELXConcept.atom D : ELXConcept NC NR NX).evalGround I :=
    hADmod (by simp [I])
  simp [I, hAD.symm, hBD.symm, hCD.symm] at h0inD

/-- **Example 2, Part 5 (`ex:schema:conservativity`, `main.tex:448-450`)**:
Under second-order semantics, `K ∪ {α} ⊨² A ⊑ D`. -/
theorem example2_kb_alpha_soEntails {NC NR NX : Type u}
    (A B C D : NC) (r s t : NR) (X : NX) :
    let α : ELXAxiom NC NR NX :=
      ⟨.and (.existsR r (.var X)) (.existsR s (.var X)), .existsR t (.var X)⟩
    let K : ELXOntology NC NR NX :=
      {⟨.atom A, .and (.existsR r (.atom B)) (.existsR s (.atom C))⟩,
       ⟨.existsR t (.atom B), .atom D⟩,
       ⟨.existsR t (.atom C), .atom D⟩,
       α}
    SOEntails.{u, u, u, d} K ⟨.atom A, .atom D⟩ := by
  intro α K I hI η a ha
  have h0 := hI ⟨.atom A, .and (.existsR r (.atom B)) (.existsR s (.atom C))⟩ (by simp [K]) η ha
  rcases h0 with ⟨⟨b, hbB, hrab⟩, ⟨c, hcC, hsac⟩⟩
  let η' : Valuation I NX := fun _ => I.concept B ∪ I.concept C
  have hα := hI α (by simp [K]) η' ⟨⟨b, Or.inl hbB, hrab⟩, ⟨c, Or.inr hcC, hsac⟩⟩
  rcases hα with ⟨y, hyB | hyC, htay⟩
  · exact hI ⟨.existsR t (.atom B), .atom D⟩ (by simp [K]) η ⟨y, hyB, htay⟩
  · exact hI ⟨.existsR t (.atom C), .atom D⟩ (by simp [K]) η ⟨y, hyC, htay⟩

/-- **Example 3, Part 1 (`ex:not-range-restricted`, `main.tex:393-398`)**:
For `K = {A ⊑ ∃r.X}`, `K ⊨² ∃r.A ⊑ A`. -/
theorem example3_soEntails {NC NR NX : Type u} (A : NC) (r : NR) (X : NX) :
    SOEntails.{u, u, u, d} {⟨.atom A, .existsR r (.var X)⟩} ⟨.existsR r (.atom A), .atom A⟩ := by
  intro I hI η a ha
  have hAempty : I.concept A = ∅ := by
    have h0 := hI ⟨.atom A, .existsR r (.var X)⟩ (Set.mem_singleton _) (fun _ => ∅)
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases h0 hx with ⟨b, hb, -⟩
    exact hb
  rcases ha with ⟨b, hb, -⟩
  rw [ELXConcept.eval_atom, hAempty] at hb
  exact hb.elim

/-- **Example 3, Part 2 (`ex:not-range-restricted`, `main.tex:399-409`)**:
For `K = {A ⊑ ∃r.X}`, `K ⊭*_EL ∃r.A ⊑ A`. -/
theorem example3_not_elSchemaEntails {NC NR NX : Type u} (A : NC) (r : NR) (X : NX) :
    ¬ ELSchemaEntails.{u, u, u, 0} {⟨.atom A, .existsR r (.var X)⟩}
        ⟨.existsR r (.atom A), .atom A⟩ := by
  classical
  intro hEnt
  let I : Interp.{u, u, 0} NC NR :=
    { Dom := Fin 2
      nonempty := ⟨0⟩
      concept := fun B => if B = A then {0} else Set.univ
      role := fun _ => {(0, 0), (1, 0)} }
  have h0mem : ∀ C : ELXConcept NC NR NX, C.IsGround → (0 : Fin 2) ∈ C.evalGround I := by
    intro C hC
    induction C with
    | top => trivial
    | atom B =>
      simp only [ELXConcept.evalGround_atom, I]
      by_cases hBA : B = A <;> simp [hBA]
    | var Z => exact (ELXConcept.not_isGround_var Z hC).elim
    | and C₁ C₂ ih₁ ih₂ =>
      rw [ELXConcept.isGround_and_iff] at hC
      exact ⟨ih₁ hC.1, ih₂ hC.2⟩
    | existsR s C ih =>
      exact ⟨0, ih ((ELXConcept.isGround_existsR_iff s C).mp hC), Or.inl rfl⟩
  have hI : ModelsGroundOntology I
      (ELXOntology.instances (ELXConcept.elConcepts NC NR NX)
        {⟨.atom A, .existsR r (.var X)⟩}) := by
    intro γ hγ
    rw [ELXOntology.mem_instances] at hγ
    rcases hγ with ⟨β, hβ, hinst⟩
    rcases ELXAxiom.mem_instances.mp hinst with ⟨θ, hθ, rfl⟩
    rw [Set.mem_singleton_iff] at hβ
    subst hβ
    intro x hx
    simp only [ELXAxiom.subst_lhs, ELXConcept.subst_atom, ELXConcept.evalGround_atom,
      I, ↓reduceIte, Set.mem_singleton_iff] at hx
    subst hx
    have hθX : (θ X).IsGround := ELXConcept.mem_elConcepts.mp (hθ X (by simp))
    exact ⟨0, h0mem (θ X) hθX, Or.inl rfl⟩
  have hQg : (⟨.existsR r (.atom A), .atom A⟩ : ELXAxiom NC NR NX).IsGround :=
    (ELXAxiom.isGround_iff _).mpr ⟨(ELXConcept.isGround_existsR_iff r _).mpr
      (ELXConcept.isGround_atom A), ELXConcept.isGround_atom A⟩
  have hmem : (⟨.existsR r (.atom A), .atom A⟩ : ELXAxiom NC NR NX) ∈
      (⟨.existsR r (.atom A), .atom A⟩ : ELXAxiom NC NR NX).instances
        (ELXConcept.elConcepts NC NR NX) := by
    rw [ELXAxiom.instances_of_isGround _ hQg]
    exact Set.mem_singleton _
  have hmod := hEnt _ hmem I hI
  have h1in : (1 : Fin 2) ∈ (ELXConcept.existsR r (.atom A) : ELXConcept NC NR NX).evalGround I :=
    ⟨0, by simp [I], Or.inr rfl⟩
  have h1inA := hmod h1in
  simp [I] at h1inA

/-- **Example 4, Part 1 (`ex:not-safe`, `main.tex:457-469`)**:
For `K = {∃r.X ⊑ ∃s.(X ⊓ A)}`, `K ⊨² ∃r.⊤ ⊑ ∃r.A`. -/
theorem example4_soEntails {NC NR NX : Type u} (A : NC) (r s : NR) (X : NX) :
    SOEntails.{u, u, u, d} {⟨.existsR r (.var X), .existsR s (.and (.var X) (.atom A))⟩}
      ⟨.existsR r .top, .existsR r (.atom A)⟩ := by
  intro I hI η d hd
  rcases hd with ⟨d', -, hdd'⟩
  let η' : Valuation I NX := fun _ => {d'}
  have hres := hI _ (Set.mem_singleton _) η' ⟨d', Set.mem_singleton d', hdd'⟩
  rcases hres with ⟨d'', ⟨hd''eq, hd''A⟩, -⟩
  simp only [ELXConcept.eval_var, η', Set.mem_singleton_iff] at hd''eq
  subst hd''eq
  exact ⟨d'', hd''A, hdd'⟩

/-- **Example 4, Part 2 (`ex:not-safe`, `main.tex:470-484`)**:
For `K = {∃r.X ⊑ ∃s.(X ⊓ A)}` with `r ≠ s`, `K ⊭*_EL ∃r.⊤ ⊑ ∃r.A`. -/
theorem example4_not_elSchemaEntails {NC NR NX : Type u} (A : NC) {r s : NR} (hrs : r ≠ s)
    (X : NX) :
    ¬ ELSchemaEntails.{u, u, u, 0}
        {⟨.existsR r (.var X), .existsR s (.and (.var X) (.atom A))⟩}
        ⟨.existsR r .top, .existsR r (.atom A)⟩ := by
  classical
  intro hEnt
  let I : Interp.{u, u, 0} NC NR :=
    { Dom := Fin 2
      nonempty := ⟨0⟩
      concept := fun E => if E = A then {0} else ∅
      role := fun h => if h = r then {(0, 1)} else if h = s then {(0, 0)} else ∅ }
  have h1imp0 : ∀ C : ELXConcept NC NR NX, C.IsGround →
      (1 : Fin 2) ∈ C.evalGround I → (0 : Fin 2) ∈ C.evalGround I := by
    intro C hC h1
    induction C with
    | top => trivial
    | atom E =>
      simp only [ELXConcept.evalGround_atom, I] at h1
      by_cases hEA : E = A
      · simp [hEA] at h1
      · simp [hEA] at h1
    | var Z => exact (ELXConcept.not_isGround_var Z hC).elim
    | and C₁ C₂ ih₁ ih₂ =>
      rw [ELXConcept.isGround_and_iff] at hC
      exact ⟨ih₁ hC.1 h1.1, ih₂ hC.2 h1.2⟩
    | existsR h E _ =>
      simp only [ELXConcept.evalGround_existsR, Set.mem_ofPred_eq, I] at h1
      rcases h1 with ⟨b, -, h1b⟩
      by_cases hhr : h = r
      · simp [hhr] at h1b
      · by_cases hhs : h = s
        · simp [hhs, hrs.symm] at h1b
        · simp [hhr, hhs] at h1b
  have hI : ModelsGroundOntology I
      (ELXOntology.instances (ELXConcept.elConcepts NC NR NX)
        {⟨.existsR r (.var X), .existsR s (.and (.var X) (.atom A))⟩}) := by
    intro γ hγ
    rw [ELXOntology.mem_instances] at hγ
    rcases hγ with ⟨β, hβ, hinst⟩
    rcases ELXAxiom.mem_instances.mp hinst with ⟨θ, hθ, rfl⟩
    rw [Set.mem_singleton_iff] at hβ
    subst hβ
    intro x hx
    simp only [ELXAxiom.subst_lhs, ELXConcept.subst_existsR, ELXConcept.subst_var,
      ELXConcept.evalGround_existsR, Set.mem_ofPred_eq, I, ↓reduceIte, Set.mem_singleton_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨b, hb, rfl, rfl⟩
    have hθX : (θ X).IsGround := ELXConcept.mem_elConcepts.mp (hθ X (by simp))
    have h0C : (0 : Fin 2) ∈ (θ X).evalGround I := h1imp0 (θ X) hθX hb
    simp only [ELXAxiom.subst_rhs, ELXConcept.subst_existsR, ELXConcept.subst_and,
      ELXConcept.subst_var, ELXConcept.subst_atom, ELXConcept.evalGround_existsR,
      ELXConcept.evalGround_and, ELXConcept.evalGround_atom, Set.mem_ofPred_eq,
      Set.mem_inter_iff, I, hrs.symm, ↓reduceIte]
    exact ⟨0, ⟨h0C, rfl⟩, rfl⟩
  have hQg : (⟨.existsR r .top, .existsR r (.atom A)⟩ : ELXAxiom NC NR NX).IsGround :=
    (ELXAxiom.isGround_iff _).mpr ⟨(ELXConcept.isGround_existsR_iff r _).mpr
      ELXConcept.isGround_top,
      (ELXConcept.isGround_existsR_iff r _).mpr (ELXConcept.isGround_atom A)⟩
  have hmem : (⟨.existsR r .top, .existsR r (.atom A)⟩ : ELXAxiom NC NR NX) ∈
      (⟨.existsR r .top, .existsR r (.atom A)⟩ : ELXAxiom NC NR NX).instances
        (ELXConcept.elConcepts NC NR NX) := by
    rw [ELXAxiom.instances_of_isGround _ hQg]
    exact Set.mem_singleton _
  have hmod := hEnt _ hmem I hI
  have h0in : (0 : Fin 2) ∈ (ELXConcept.existsR r .top : ELXConcept NC NR NX).evalGround I :=
    ⟨1, trivial, by simp [I]⟩
  have h0res := hmod h0in
  simp only [ELXConcept.evalGround_existsR, ELXConcept.evalGround_atom, Set.mem_ofPred_eq,
    I, ↓reduceIte, Set.mem_singleton_iff, Prod.mk.injEq] at h0res
  rcases h0res with ⟨b, rfl, -, hb⟩
  exact absurd hb (by decide)

end Section2Examples

end Papers.arxiv_2308_08252
