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

public import Papers.arxiv_2308_08252.Semantics
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Coincidence of Schema Semantics and Second-Order Semantics for `ELX_F1`

Formalizes Section 3 of `arXiv:2308.08252`: singleton valuations (Definition 6), shrinking and
monotonicity (Lemmas 2–3), the Singleton Property (Theorem 1), canonical interpretations and
canonical substitutions (Definitions 7–8), characterization of concept evaluations in canonical
interpretations (Lemma 4, Example 5, Corollaries 1–2), expansion and expansion base (Definition 9,
Lemma 5), and the main coincidence theorems (Theorems 2 and 3).

## Main definitions

* `Papers.arxiv_2308_08252.IsSingletonValuation`: singleton valuation (Definition 6).
* `Papers.arxiv_2308_08252.canonicalInterp`: canonical interpretation `I(G, H)` (Definition 7).
* `Papers.arxiv_2308_08252.IsCanonicalSubst`, `canonicalSubst`: canonical substitution `θ_η`
  (Definition 8).
* `Papers.arxiv_2308_08252.expansionBaseIter`, `expansionBase`, `expansion`:
  `H^i`, `H^∞`, and `K^∞` (Definition 9).

## Main results

* `Papers.arxiv_2308_08252.exists_singleton_valuation_subset`: Lemma 2 (`lem:shrinkEta`).
* `Papers.arxiv_2308_08252.eval_mono_valuation`: Lemma 3 (`lem:growEta`).
* `Papers.arxiv_2308_08252.modelsSO_of_singleton`: Theorem 1 (`thm:singletonModel`).
* `Papers.arxiv_2308_08252.eval_canonicalInterp_subset`,
  `subset_eval_canonicalInterp_of_isSafe`: Lemma 4 (`lem:singletonInSaturation`).
* `Papers.arxiv_2308_08252.groundEntails_of_models_canonicalInterp`: Corollary 1
  (`cor:canonical:entail`).
* `Papers.arxiv_2308_08252.modelsSO_canonicalInterp_of_isELXF1`: Corollary 2
  (`cor:canonical:model`).
* `Papers.arxiv_2308_08252.conceptInstances_subset_expansionBase`: Lemma 5 (`lem:Fixpoint`).
* `Papers.arxiv_2308_08252.groundEntails_expansion_of_soEntails`: Theorem 2
  (`thm:canonicalModelK`).
* `Papers.arxiv_2308_08252.soEntails_iff_elSchemaEntails`: Theorem 3 (`thm:SemanticsCoincide`).
-/

public section

namespace Papers.arxiv_2308_08252

universe u v w d

/-! ### Singleton Valuations and the Singleton Property (Definition 6, Lemmas 2–3, Theorem 1) -/

section SingletonProperty

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- A valuation `η` is a singleton valuation if every concept variable is assigned a singleton
subset of `Δ^I` (Definition 6 of `arXiv:2308.08252`). -/
def IsSingletonValuation {I : Interp.{u, v, d} NC NR} (η : Valuation I NX) : Prop :=
  ∀ X : NX, ∃ a : I.Dom, η X = {a}

/-- Characterization matching the cardinality formulation `∀ X, ‖η(X)‖ = 1` in Definition 6. -/
theorem isSingletonValuation_iff_encard_eq_one {I : Interp.{u, v, d} NC NR}
    (η : Valuation I NX) :
    IsSingletonValuation η ↔ ∀ X : NX, (η X).encard = 1 := by
  simp only [IsSingletonValuation, Set.encard_eq_one]

/-- **Lemma 2 (`lem:shrinkEta`, `main.tex:527-530`)**: If `C` is a linear `ELX` concept and
`a ∈ C^{I, η}`, then there is a singleton valuation `η'` such that `η'(X) ⊆ η(X)` for every
`X ∈ vars(C)` and `a ∈ C^{I, η'}`. -/
theorem exists_singleton_valuation_subset {I : Interp.{u, v, d} NC NR}
    {C : ELXConcept NC NR NX} (hlin : C.IsLinear) {η : Valuation I NX} {a : I.Dom}
    (ha : a ∈ C.eval I η) :
    ∃ η' : Valuation I NX,
      IsSingletonValuation η' ∧ (∀ X ∈ C.vars, η' X ⊆ η X) ∧ a ∈ C.eval I η' := by
  classical
  induction C generalizing a with
  | top =>
    exact ⟨fun _ => {a}, fun _ => ⟨a, rfl⟩,
      fun X hX => False.elim (by simp at hX), by simp⟩
  | atom A =>
    simp only [ELXConcept.eval_atom] at ha ⊢
    exact ⟨fun _ => {a}, fun _ => ⟨a, rfl⟩,
      fun X hX => False.elim (by simp at hX), ha⟩
  | var X =>
    simp only [ELXConcept.eval_var] at ha ⊢
    refine ⟨fun _ => {a}, fun _ => ⟨a, rfl⟩, ?_, Set.mem_singleton a⟩
    intro Y hY
    simp only [ELXConcept.vars_var, Set.mem_singleton_iff] at hY
    subst hY
    exact Set.singleton_subset_iff.mpr ha
  | existsR r E ih =>
    simp only [ELXConcept.eval_existsR, Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ⟨b, hb, hab⟩
    rcases ih ((ELXConcept.isLinear_existsR_iff r E).mp hlin) hb with ⟨η', hsing, hsub, hb'⟩
    refine ⟨η', hsing, ?_, ⟨b, hb', hab⟩⟩
    intro X hX
    rw [ELXConcept.vars_existsR] at hX
    exact hsub X hX
  | and E₁ E₂ ih₁ ih₂ =>
    rw [ELXConcept.isLinear_and_iff] at hlin
    rcases hlin with ⟨hlin₁, hlin₂, hdisj⟩
    simp only [ELXConcept.eval_and, Set.mem_inter_iff] at ha ⊢
    rcases ha with ⟨ha₁, ha₂⟩
    rcases ih₁ hlin₁ ha₁ with ⟨η₁', hsing₁, hsub₁, ha₁'⟩
    rcases ih₂ hlin₂ ha₂ with ⟨η₂', hsing₂, hsub₂, ha₂'⟩
    let η' : Valuation I NX := fun X => if X ∈ E₁.vars then η₁' X else η₂' X
    have hsing : IsSingletonValuation η' := fun X => by
      by_cases hX : X ∈ E₁.vars
      · simpa only [η', hX, ↓reduceIte] using hsing₁ X
      · simpa only [η', hX, ↓reduceIte] using hsing₂ X
    have hsub : ∀ X ∈ (E₁.and E₂).vars, η' X ⊆ η X := by
      intro X hX
      simp only [ELXConcept.vars_and, Set.mem_union] at hX
      by_cases hX₁ : X ∈ E₁.vars
      · simpa only [η', hX₁, ↓reduceIte] using hsub₁ X hX₁
      · rcases hX with h₁ | h₂
        · exact (hX₁ h₁).elim
        · simpa only [η', hX₁, ↓reduceIte] using hsub₂ X h₂
    have heq₁ : E₁.eval I η' = E₁.eval I η₁' :=
      ELXConcept.eval_congr fun X hX => by simp only [η', hX, ↓reduceIte]
    have heq₂ : E₂.eval I η' = E₂.eval I η₂' := by
      apply ELXConcept.eval_congr
      intro X hX
      have hnot₁ : X ∉ E₁.vars := Set.disjoint_right.mp hdisj hX
      simp only [η', hnot₁, ↓reduceIte]
    exact ⟨η', hsing, hsub, ⟨heq₁ ▸ ha₁', heq₂ ▸ ha₂'⟩⟩

/-- **Lemma 3 (`lem:growEta`, `main.tex:557-562`)**: Monotonicity of `ELX` concept evaluation in the
valuation: if `η'(X) ⊆ η(X)` for all `X ∈ vars(D)`, then `D^{I, η'} ⊆ D^{I, η}`. -/
theorem eval_mono_valuation {I : Interp.{u, v, d} NC NR} {D : ELXConcept NC NR NX}
    {η' η : Valuation I NX} (h : ∀ X ∈ D.vars, η' X ⊆ η X) :
    D.eval I η' ⊆ D.eval I η := by
  induction D with
  | top => simp only [ELXConcept.eval_top]; exact Set.Subset.rfl
  | atom _ => simp only [ELXConcept.eval_atom]; exact Set.Subset.rfl
  | var X =>
    simp only [ELXConcept.eval_var]
    exact h X (by simp)
  | existsR r E ih =>
    intro a ha
    simp only [ELXConcept.eval_existsR, Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ⟨b, hb, hab⟩
    exact ⟨b, ih (fun X hX => h X (by simpa only [ELXConcept.vars_existsR] using hX)) hb, hab⟩
  | and E₁ E₂ ih₁ ih₂ =>
    intro a ha
    simp only [ELXConcept.eval_and, Set.mem_inter_iff] at ha ⊢
    exact ⟨ih₁ (fun X hX => h X (by simp [hX])) ha.1,
      ih₂ (fun X hX => h X (by simp [hX])) ha.2⟩

/-- **Theorem 1 (Singleton Property, `thm:singletonModel`, `main.tex:582-585`)**:
If `β = C ⊑ D` is a range-restricted `ELX` axiom with `C` linear, and `I ⊨²_{η'} β` for every
singleton valuation `η'`, then `I ⊨² β`. -/
theorem modelsSO_of_singleton {I : Interp.{u, v, d} NC NR} {β : ELXAxiom NC NR NX}
    (hrr : β.IsRangeRestricted) (hlin : β.lhs.IsLinear)
    (hsing : ∀ η' : Valuation I NX, IsSingletonValuation η' → ModelsAt I η' β) :
    ModelsSO I β := by
  rw [modelsSO_iff]
  intro η
  rw [modelsAt_iff]
  intro a ha
  rcases exists_singleton_valuation_subset hlin ha with ⟨η', hη'sing, hsub, ha'⟩
  have hD' : a ∈ β.rhs.eval I η' := (modelsAt_iff.mp (hsing η' hη'sing)) ha'
  exact eval_mono_valuation (fun X hX => hsub X (ELXAxiom.isRangeRestricted_iff.mp hrr hX)) hD'

end SingletonProperty

/-! ### Canonical Interpretations and Canonical Substitutions (Definitions 7–8, Lemma 4) -/

section CanonicalInterpretation

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- The canonical interpretation `I(G, H)` with respect to an `EL` ontology `G` and a nonempty
concept base `H` (Definition 7 / `def:canonicalModel` of `arXiv:2308.08252`). -/
@[expose] def canonicalInterp (G : ELXOntology NC NR NX) (H : Set (ELXConcept NC NR NX))
    (hH : H.Nonempty) : Interp.{u, v, max u v w} NC NR where
  Dom := {C : ELXConcept NC NR NX // C ∈ H}
  nonempty := hH.to_subtype
  concept A := {x | GroundEntails.{u, v, w, d} G ⟨x.1, .atom A⟩}
  role r := {p | GroundEntails.{u, v, w, d} G ⟨p.1.1, .existsR r p.2.1⟩}

/-- Canonical element `x_C ∈ Δ^{I(G, H)}` for `C ∈ H`. -/
@[expose] def canonicalElem {G : ELXOntology NC NR NX} {H : Set (ELXConcept NC NR NX)}
    {hH : H.Nonempty} (C : ELXConcept NC NR NX) (hC : C ∈ H) :
    (canonicalInterp.{u, v, w, d} G H hH).Dom :=
  ⟨C, hC⟩

/-- Underlying concept `C ∈ H` of a domain element `x_C` in `canonicalInterp G H hH`. -/
@[expose] def canonicalConcept {G : ELXOntology NC NR NX} {H : Set (ELXConcept NC NR NX)}
    {hH : H.Nonempty} (x : (canonicalInterp.{u, v, w, d} G H hH).Dom) :
    ELXConcept NC NR NX :=
  x.1

theorem canonicalConcept_mem {G : ELXOntology NC NR NX} {H : Set (ELXConcept NC NR NX)}
    {hH : H.Nonempty} (x : (canonicalInterp.{u, v, w, d} G H hH).Dom) :
    canonicalConcept x ∈ H := x.2

@[simp] theorem canonicalConcept_canonicalElem {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty} {C : ELXConcept NC NR NX} (hC : C ∈ H) :
    canonicalConcept (canonicalElem (G := G) (hH := hH) C hC) = C := rfl

theorem mem_canonicalInterp_concept_iff {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty} {A : NC}
    {x : (canonicalInterp.{u, v, w, d} G H hH).Dom} :
    x ∈ (canonicalInterp.{u, v, w, d} G H hH).concept A ↔
      GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, .atom A⟩ := by rfl

theorem mem_canonicalInterp_role_iff {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty} {r : NR}
    {x y : (canonicalInterp.{u, v, w, d} G H hH).Dom} :
    (x, y) ∈ (canonicalInterp.{u, v, w, d} G H hH).role r ↔
      GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, .existsR r (canonicalConcept y)⟩ := by
  rfl

/-- A concept variable substitution `θ` is canonical for a concept base `H` if `θ(X) ∈ H` for
every variable `X` (Definition 8 / `def:canonical:substitution` of `arXiv:2308.08252`). -/
def IsCanonicalSubst (H : Set (ELXConcept NC NR NX)) (θ : NX → ELXConcept NC NR NX) : Prop :=
  ∀ X : NX, θ X ∈ H

/-- The canonical substitution `θ_η` determined by a singleton valuation `η` on the canonical
interpretation `I(G, H)` (Definition 8 of `arXiv:2308.08252`). -/
noncomputable def canonicalSubst {G : ELXOntology NC NR NX} {H : Set (ELXConcept NC NR NX)}
    {hH : H.Nonempty} (η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX)
    (hη : IsSingletonValuation η) : NX → ELXConcept NC NR NX :=
  fun X => canonicalConcept (Classical.choose (hη X))

theorem isCanonicalSubst_canonicalSubst {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty}
    (η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX) (hη : IsSingletonValuation η) :
    IsCanonicalSubst H (canonicalSubst η hη) :=
  fun X => canonicalConcept_mem (Classical.choose (hη X))

theorem canonicalSubst_mem {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty}
    (η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX) (hη : IsSingletonValuation η)
    (X : NX) : canonicalSubst η hη X ∈ H :=
  canonicalConcept_mem (Classical.choose (hη X))

theorem canonicalSubst_spec {G : ELXOntology NC NR NX} {H : Set (ELXConcept NC NR NX)}
    {hH : H.Nonempty} (η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX)
    (hη : IsSingletonValuation η) (X : NX) :
    η X = {(canonicalElem (G := G) (hH := hH) (canonicalSubst η hη X)
        (canonicalSubst_mem η hη X))} := by
  have heq : canonicalElem (G := G) (hH := hH) (canonicalSubst η hη X)
      (canonicalSubst_mem η hη X) = Classical.choose (hη X) :=
    Subtype.ext rfl
  rw [heq]
  exact Classical.choose_spec (hη X)

/-- Reflexivity of classical ground entailment: `G ⊨ C ⊑ C`. -/
theorem groundEntails_refl (G : ELXOntology NC NR NX) (C : ELXConcept NC NR NX) :
    GroundEntails.{u, v, w, d} G ⟨C, C⟩ :=
  groundEntails_iff.mpr fun _ _ => modelsGround_iff.mpr Set.Subset.rfl

/-- Transitivity of classical ground entailment. -/
theorem groundEntails_trans {G : ELXOntology NC NR NX} {C D E : ELXConcept NC NR NX}
    (hCD : GroundEntails.{u, v, w, d} G ⟨C, D⟩) (hDE : GroundEntails.{u, v, w, d} G ⟨D, E⟩) :
    GroundEntails.{u, v, w, d} G ⟨C, E⟩ :=
  groundEntails_iff.mpr fun I hI =>
    modelsGround_iff.mpr fun _ ha =>
      modelsGround_iff.mp (groundEntails_iff.mp hDE I hI)
        (modelsGround_iff.mp (groundEntails_iff.mp hCD I hI) ha)

/-- **Lemma 4, Part 1 (`lem:singletonInSaturation`, `main.tex:629-635`)**:
For the canonical interpretation `I = I(G, H)`, any `ELX` concept `F`, singleton valuation `η`,
and corresponding canonical substitution `θ = θ_η`,
`F^{I, η} ⊆ {x_D ∈ Δ^I | G ⊨ D ⊑ θ(F)}`. -/
theorem eval_canonicalInterp_subset {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty}
    (F : ELXConcept NC NR NX)
    (η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX) (hη : IsSingletonValuation η) :
    F.eval (canonicalInterp.{u, v, w, d} G H hH) η ⊆
      {x | GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, F.subst (canonicalSubst η hη)⟩} := by
  induction F with
  | top =>
    intro x _
    exact groundEntails_iff.mpr fun _ _ => modelsGround_iff.mpr fun _ _ => by simp
  | atom A =>
    intro x hx
    rw [ELXConcept.eval_atom] at hx
    exact mem_canonicalInterp_concept_iff.mp hx
  | var X =>
    intro x hx
    rw [ELXConcept.eval_var, canonicalSubst_spec η hη X, Set.mem_singleton_iff] at hx
    subst hx
    rw [Set.mem_ofPred_eq, ELXConcept.subst_var, canonicalConcept_canonicalElem]
    exact groundEntails_refl G (canonicalSubst η hη X)
  | existsR s E ih =>
    intro x hx
    simp only [ELXConcept.eval_existsR, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨y, hyE, hxy⟩
    have hD_sC : GroundEntails.{u, v, w, d} G
        ⟨canonicalConcept x, .existsR s (canonicalConcept y)⟩ :=
      mem_canonicalInterp_role_iff.mp hxy
    have hC_θE : GroundEntails.{u, v, w, d} G
        ⟨canonicalConcept y, E.subst (canonicalSubst η hη)⟩ := ih hyE
    refine groundEntails_iff.mpr fun I hI => modelsGround_iff.mpr fun a ha => ?_
    have hstep := modelsGround_iff.mp (groundEntails_iff.mp hD_sC I hI) ha
    simp only [ELXConcept.evalGround_existsR, Set.mem_ofPred_eq,
      ELXConcept.subst_existsR] at hstep ⊢
    rcases hstep with ⟨b, hb, hab⟩
    exact ⟨b, modelsGround_iff.mp (groundEntails_iff.mp hC_θE I hI) hb, hab⟩
  | and F₁ F₂ ih₁ ih₂ =>
    intro x hx
    simp only [ELXConcept.eval_and, Set.mem_inter_iff] at hx
    have h₁ := ih₁ hx.1
    have h₂ := ih₂ hx.2
    refine groundEntails_iff.mpr fun I hI => modelsGround_iff.mpr fun a ha => ?_
    simp only [ELXConcept.subst_and, ELXConcept.evalGround_and, Set.mem_inter_iff]
    exact ⟨modelsGround_iff.mp (groundEntails_iff.mp h₁ I hI) ha,
      modelsGround_iff.mp (groundEntails_iff.mp h₂ I hI) ha⟩

/-- **Lemma 4, Part 2 (`lem:singletonInSaturation`, `main.tex:636-641`)**:
If additionally `F` is a safe concept and `θ(D) ∈ H` for every `∃r.D ∈ sub(F)`, then
`{x_D ∈ Δ^I | G ⊨ D ⊑ θ(F)} ⊆ F^{I, η}`. -/
theorem subset_eval_canonicalInterp_of_isSafe {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty}
    {F : ELXConcept NC NR NX} (hsafe : F.IsSafe)
    (η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX) (hη : IsSingletonValuation η)
    (hclosed : ∀ r D, ELXConcept.existsR r D ∈ F.subconcepts →
      D.subst (canonicalSubst η hη) ∈ H) :
    {x | GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, F.subst (canonicalSubst η hη)⟩} ⊆
      F.eval (canonicalInterp.{u, v, w, d} G H hH) η := by
  induction hsafe with
  | top =>
    intro x _
    simp
  | atom A =>
    intro x hx
    rw [ELXConcept.eval_atom]
    exact mem_canonicalInterp_concept_iff.mpr hx
  | existsVar r X =>
    intro x hx
    simp only [ELXConcept.eval_existsR, Set.mem_ofPred_eq]
    let y := canonicalElem (G := G) (hH := hH) (canonicalSubst η hη X)
      (canonicalSubst_mem η hη X)
    refine ⟨y, ?_, ?_⟩
    · rw [ELXConcept.eval_var, canonicalSubst_spec η hη X]
      exact Set.mem_singleton y
    · exact mem_canonicalInterp_role_iff.mpr hx
  | @existsSafe s E hEsafe ih =>
    intro x hx
    simp only [ELXConcept.eval_existsR, Set.mem_ofPred_eq]
    have hθE_mem : E.subst (canonicalSubst η hη) ∈ H :=
      hclosed s E (ELXConcept.self_mem_subconcepts (.existsR s E))
    have hEclosed : ∀ r D, ELXConcept.existsR r D ∈ E.subconcepts →
        D.subst (canonicalSubst η hη) ∈ H :=
      fun r D hD => hclosed r D (by simp [hD])
    let y := canonicalElem (G := G) (hH := hH) (E.subst (canonicalSubst η hη)) hθE_mem
    have hyE : y ∈ E.eval (canonicalInterp.{u, v, w, d} G H hH) η :=
      ih hEclosed (Set.mem_ofPred_eq.mpr (groundEntails_refl G (E.subst (canonicalSubst η hη))))
    have hxy : (x, y) ∈ (canonicalInterp.{u, v, w, d} G H hH).role s :=
      mem_canonicalInterp_role_iff.mpr hx
    exact ⟨y, hyE, hxy⟩
  | @and F₁ F₂ _ _ ih₁ ih₂ =>
    intro x hx
    have h₁ : GroundEntails.{u, v, w, d} G
        ⟨canonicalConcept x, F₁.subst (canonicalSubst η hη)⟩ := by
      refine groundEntails_iff.mpr fun I hI => modelsGround_iff.mpr fun a ha => ?_
      have hab := modelsGround_iff.mp (groundEntails_iff.mp hx I hI) ha
      simp only [ELXConcept.subst_and, ELXConcept.evalGround_and, Set.mem_inter_iff] at hab
      exact hab.1
    have h₂ : GroundEntails.{u, v, w, d} G
        ⟨canonicalConcept x, F₂.subst (canonicalSubst η hη)⟩ := by
      refine groundEntails_iff.mpr fun I hI => modelsGround_iff.mpr fun a ha => ?_
      have hab := modelsGround_iff.mp (groundEntails_iff.mp hx I hI) ha
      simp only [ELXConcept.subst_and, ELXConcept.evalGround_and, Set.mem_inter_iff] at hab
      exact hab.2
    have hcl₁ : ∀ r D, ELXConcept.existsR r D ∈ F₁.subconcepts →
        D.subst (canonicalSubst η hη) ∈ H :=
      fun r D hD => hclosed r D (by simp [hD])
    have hcl₂ : ∀ r D, ELXConcept.existsR r D ∈ F₂.subconcepts →
        D.subst (canonicalSubst η hη) ∈ H :=
      fun r D hD => hclosed r D (by simp [hD])
    simp only [ELXConcept.eval_and, Set.mem_inter_iff]
    exact ⟨ih₁ hcl₁ h₁, ih₂ hcl₂ h₂⟩

/-- **Example 5 (`main.tex:673-679`)**: Safety is necessary in Lemma 4.
For `H = {A, B}` (`A ≠ B`), `G = {A ⊑ B}`, `F = X`, and `η(X) = {x_B}`, the inclusion
`F^{I, η} ⊂ {x_D ∈ Δ^I | G ⊨ D ⊑ B}` is strict (since `x_A` lies in the right-hand side
but not in `F^{I, η}`). -/
theorem example5_unsafe_canonical_strict {A B : NC} (hAB : A ≠ B) (X : NX) :
    let H : Set (ELXConcept NC NR NX) := {.atom A, .atom B}
    let hH : H.Nonempty := ⟨.atom A, Or.inl rfl⟩
    let G : ELXOntology NC NR NX := {⟨.atom A, .atom B⟩}
    let I := canonicalInterp.{u, v, w, d} G H hH
    let xA : I.Dom := canonicalElem (.atom A) (Or.inl rfl)
    let xB : I.Dom := canonicalElem (.atom B) (Or.inr rfl)
    let η : Valuation I NX := fun _ => {xB}
    xA ∈ {x : I.Dom | GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, .atom B⟩} ∧
      xA ∉ (ELXConcept.var X).eval I η := by
  intro H hH G I xA xB η
  refine ⟨?_, ?_⟩
  · exact groundEntails_iff.mpr fun J hJ =>
      modelsGroundOntology_iff.mp hJ ⟨.atom A, .atom B⟩ (Set.mem_singleton _)
  · intro hmem
    simp only [ELXConcept.eval_var, η, Set.mem_singleton_iff] at hmem
    have hEq : (ELXConcept.atom A : ELXConcept NC NR NX) = .atom B := congrArg canonicalConcept hmem
    exact hAB (ELXConcept.atom.inj hEq)

/-- **Corollary 1 (`cor:canonical:entail`, `main.tex:684-689`)**:
Let `I = I(G, H)` and `α = F ⊑ E` be a ground `EL` axiom such that `F ∈ H` and `D ∈ H` for every
`∃r.D ∈ sub(F)`. Then `I ⊨ α` implies `G ⊨ α`. -/
theorem groundEntails_of_models_canonicalInterp {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty}
    {α : ELXAxiom NC NR NX} (hα : α.IsGround)
    (hFmem : α.lhs ∈ H)
    (hFsub : ∀ r D, ELXConcept.existsR r D ∈ α.lhs.subconcepts → D ∈ H)
    (hmod : ModelsGround (canonicalInterp.{u, v, w, d} G H hH) α) :
    GroundEntails.{u, v, w, d} G α := by
  rw [ELXAxiom.isGround_iff] at hα
  let xF : (canonicalInterp.{u, v, w, d} G H hH).Dom := canonicalElem α.lhs hFmem
  let η : Valuation (canonicalInterp.{u, v, w, d} G H hH) NX := fun _ => {xF}
  have hη : IsSingletonValuation η := fun _ => ⟨xF, rfl⟩
  let θ := canonicalSubst η hη
  have hsubF : {x | GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, α.lhs.subst θ⟩} ⊆
      α.lhs.eval (canonicalInterp.{u, v, w, d} G H hH) η := by
    apply subset_eval_canonicalInterp_of_isSafe (ELXConcept.isSafe_of_isGround hα.1) η hη
    intro r D hD
    have hDground := ELXConcept.isGround_of_mem_subconcepts hα.1 hD
    rw [ELXConcept.subst_of_isGround ((ELXConcept.isGround_existsR_iff r D).mp hDground)]
    exact hFsub r D hD
  have hsubE := eval_canonicalInterp_subset (G := G) (H := H) (hH := hH) α.rhs η hη
  have hxF_in_F : xF ∈ α.lhs.evalGround (canonicalInterp.{u, v, w, d} G H hH) := by
    rw [← ELXConcept.eval_eq_evalGround hα.1 η]
    apply hsubF
    rw [Set.mem_ofPred_eq, ELXConcept.subst_of_isGround hα.1]
    exact groundEntails_refl G α.lhs
  have hxF_in_E : xF ∈ α.rhs.eval (canonicalInterp.{u, v, w, d} G H hH) η := by
    rw [ELXConcept.eval_eq_evalGround hα.2 η]
    exact modelsGround_iff.mp hmod hxF_in_F
  have hent := hsubE hxF_in_E
  rw [Set.mem_ofPred_eq, ELXConcept.subst_of_isGround hα.2] at hent
  exact hent

/-- **Corollary 2 (`cor:canonical:model`, `main.tex:702-707`)**:
Let `I = I(G, H)` and `β = F ⊑ E` be an `ELX_F1` axiom such that (1) `β_{↓ H} ⊆ G` and
(2) `D_{↓ H} ⊆ H` for every `∃r.D ∈ sub(E)`. Then `I ⊨² β`. -/
theorem modelsSO_canonicalInterp_of_isELXF1 {G : ELXOntology NC NR NX}
    {H : Set (ELXConcept NC NR NX)} {hH : H.Nonempty}
    {β : ELXAxiom NC NR NX} (hβ : β.IsELXF1)
    (hinst : β.instances H ⊆ G)
    (hclosed : ∀ r D, ELXConcept.existsR r D ∈ β.rhs.subconcepts → D.instances H ⊆ H) :
    ModelsSO (canonicalInterp.{u, v, w, d} G H hH) β := by
  rcases ELXAxiom.isELXF1_iff.mp hβ with ⟨hrr, hlin, hsafe⟩
  apply modelsSO_of_singleton hrr hlin
  intro η hη
  rw [modelsAt_iff]
  let θ := canonicalSubst η hη
  have hθH : IsCanonicalSubst H θ := isCanonicalSubst_canonicalSubst η hη
  have hF := eval_canonicalInterp_subset (G := G) (H := H) (hH := hH) β.lhs η hη
  have hE : {x | GroundEntails.{u, v, w, d} G ⟨canonicalConcept x, β.rhs.subst θ⟩} ⊆
      β.rhs.eval (canonicalInterp.{u, v, w, d} G H hH) η :=
    subset_eval_canonicalInterp_of_isSafe hsafe η hη fun r D hD =>
      hclosed r D hD (ELXConcept.subst_mem_instances fun X _ => hθH X)
  have hβθ_mem : β.subst θ ∈ G :=
    hinst (ELXAxiom.subst_mem_instances fun X _ => hθH X)
  have hβθ_ent : GroundEntails.{u, v, w, d} G ⟨β.lhs.subst θ, β.rhs.subst θ⟩ :=
    groundEntails_iff.mpr fun J hJ => modelsGroundOntology_iff.mp hJ (β.subst θ) hβθ_mem
  intro x hx
  exact hE (groundEntails_trans (hF hx) hβθ_ent)

end CanonicalInterpretation

/-! ### Expansion, Expansion Base, and Coincidence Theorems (Def 9, Lemma 5, Theorems 2–3) -/

section ExpansionAndCoincidence

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Initial concept base `H^0 = {F} ∪ {D | ∃r.D ∈ sub(F)}` for `α = F ⊑ E`
(Definition 9 / `def:expansionBase` of `arXiv:2308.08252`). -/
def expansionBaseZero (α : ELXAxiom NC NR NX) : Set (ELXConcept NC NR NX) :=
  insert α.lhs {D | ∃ r : NR, ELXConcept.existsR r D ∈ α.lhs.subconcepts}

/-- One expansion step `H ↦ H ∪ ⋃_{∃r.D ∈ sub^+(K)} D_{↓ H}`
(Definition 9 of `arXiv:2308.08252`). -/
def expansionBaseStep (K : ELXOntology NC NR NX) (H : Set (ELXConcept NC NR NX)) :
    Set (ELXConcept NC NR NX) :=
  H ∪ ⋃ (D : ELXConcept NC NR NX) (_ : ∃ r : NR, ELXConcept.existsR r D ∈ K.subPos),
    D.instances H

/-- Finite iteration `H^i` of the expansion base (Definition 9 of `arXiv:2308.08252`). -/
def expansionBaseIter (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    ℕ → Set (ELXConcept NC NR NX)
  | 0 => expansionBaseZero α
  | i + 1 => expansionBaseStep K (expansionBaseIter K α i)

/-- The expansion base `H^∞ = ⋃_{i ≥ 0} H^i` for `K` w.r.t. `α`
(Definition 9 / `def:expansionBase` of `arXiv:2308.08252`). -/
def expansionBase (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    Set (ELXConcept NC NR NX) :=
  ⋃ i : ℕ, expansionBaseIter K α i

/-- The expansion `K^∞ = K_{↓ H^∞}` of `K` w.r.t. `α`
(Definition 9 / `def:expansionBase` of `arXiv:2308.08252`). -/
def expansion (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    ELXOntology NC NR NX :=
  ELXOntology.instances (expansionBase K α) K

@[simp] theorem expansionBaseIter_zero (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    expansionBaseIter K α 0 = expansionBaseZero α := by rfl

@[simp] theorem expansionBaseIter_succ (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX)
    (i : ℕ) :
    expansionBaseIter K α (i + 1) = expansionBaseStep K (expansionBaseIter K α i) := by rfl

theorem mem_expansionBaseZero_iff {α : ELXAxiom NC NR NX} {C : ELXConcept NC NR NX} :
    C ∈ expansionBaseZero α ↔
      C = α.lhs ∨ ∃ r : NR, ELXConcept.existsR r C ∈ α.lhs.subconcepts := by rfl

theorem mem_expansionBaseStep_iff {K : ELXOntology NC NR NX} {H : Set (ELXConcept NC NR NX)}
    {C : ELXConcept NC NR NX} :
    C ∈ expansionBaseStep K H ↔
      C ∈ H ∨ ∃ (D : ELXConcept NC NR NX) (r : NR),
        ELXConcept.existsR r D ∈ K.subPos ∧ C ∈ D.instances H := by
  simp only [expansionBaseStep, Set.mem_union, Set.mem_iUnion, exists_prop]
  refine or_congr_right ?_
  constructor
  · rintro ⟨D, ⟨r, hr⟩, hC⟩; exact ⟨D, r, hr, hC⟩
  · rintro ⟨D, r, hr, hC⟩; exact ⟨D, ⟨r, hr⟩, hC⟩

theorem mem_expansionBase_iff {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX}
    {C : ELXConcept NC NR NX} :
    C ∈ expansionBase K α ↔ ∃ i : ℕ, C ∈ expansionBaseIter K α i := by
  simp only [expansionBase, Set.mem_iUnion]

theorem expansion_eq_instances (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    expansion K α = ELXOntology.instances (expansionBase K α) K := by rfl

/-- `H^i` is monotone in `i`. -/
theorem expansionBaseIter_mono (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    Monotone (expansionBaseIter K α) := by
  refine monotone_nat_of_le_succ fun i C hC => ?_
  exact mem_expansionBaseStep_iff.mpr (Or.inl hC)

/-- `H^0 ⊆ H^∞`, and in particular `α.lhs ∈ H^∞`. -/
theorem expansionBaseZero_subset_expansionBase (K : ELXOntology NC NR NX)
    (α : ELXAxiom NC NR NX) : expansionBaseZero α ⊆ expansionBase K α :=
  fun _ hC => mem_expansionBase_iff.mpr ⟨0, hC⟩

/-- The expansion base `H^∞` is always nonempty (it contains `α.lhs`). -/
theorem expansionBase_nonempty (K : ELXOntology NC NR NX) (α : ELXAxiom NC NR NX) :
    (expansionBase K α).Nonempty :=
  ⟨α.lhs, expansionBaseZero_subset_expansionBase K α (Or.inl rfl)⟩

/-- Every concept in `H^∞` is ground when `α` is a ground `EL` axiom. -/
theorem isGround_of_mem_expansionBase {K : ELXOntology NC NR NX} {α : ELXAxiom NC NR NX}
    (hα : α.IsGround) {C : ELXConcept NC NR NX} (hC : C ∈ expansionBase K α) :
    C.IsGround := by
  rw [ELXAxiom.isGround_iff] at hα
  have hiter : ∀ i : ℕ, ∀ E ∈ expansionBaseIter K α i, E.IsGround := by
    intro i
    induction i with
    | zero =>
      intro E hE
      rcases mem_expansionBaseZero_iff.mp hE with rfl | ⟨r, hr⟩
      · exact hα.1
      · exact (ELXConcept.isGround_existsR_iff r E).mp
          (ELXConcept.isGround_of_mem_subconcepts hα.1 hr)
    | succ i ih =>
      intro E hE
      rcases mem_expansionBaseStep_iff.mp hE with hprev | ⟨D, -, -, hinst⟩
      · exact ih E hprev
      · exact ELXConcept.isGround_of_mem_instances (fun F hF => ih F hF) hinst
  rcases mem_expansionBase_iff.mp hC with ⟨i, hi⟩
  exact hiter i C hi

/-- **Lemma 5 (`lem:Fixpoint`, `main.tex:736-740`)**:
For every `∃r.D ∈ sub^+(K)`, `D_{↓ H^∞} ⊆ H^∞`. -/
theorem conceptInstances_subset_expansionBase (K : ELXOntology NC NR NX)
    (α : ELXAxiom NC NR NX) {r : NR} {D : ELXConcept NC NR NX}
    (hD : ELXConcept.existsR r D ∈ K.subPos) :
    D.instances (expansionBase K α) ⊆ expansionBase K α := by
  classical
  rintro E hE
  rcases ELXConcept.mem_instances.mp hE with ⟨θ, hθ, rfl⟩
  have hfin : D.vars.Finite := D.vars_finite
  have hex : ∀ X ∈ D.vars, ∃ i : ℕ, θ X ∈ expansionBaseIter K α i :=
    fun X hX => mem_expansionBase_iff.mp (hθ X hX)
  choose idx hidx using hex
  let S : Finset ℕ := hfin.toFinset.attach.image fun X => idx X.1 (hfin.mem_toFinset.mp X.2)
  let N : ℕ := S.sup id
  have hθN : ∀ X ∈ D.vars, θ X ∈ expansionBaseIter K α N := by
    intro X hX
    have hXmem : X ∈ hfin.toFinset := hfin.mem_toFinset.mpr hX
    have hle : idx X hX ≤ N := by
      have hmemS : idx X hX ∈ S := Finset.mem_image.mpr ⟨⟨X, hXmem⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.le_sup (f := id) hmemS
    exact expansionBaseIter_mono K α hle (hidx X hX)
  refine mem_expansionBase_iff.mpr ⟨N + 1, ?_⟩
  exact mem_expansionBaseStep_iff.mpr (Or.inr ⟨D, r, hD, ELXConcept.subst_mem_instances hθN⟩)

/-- **Theorem 2 (`thm:canonicalModelK`, `main.tex:753-757`)**:
Let `K` be an `ELX_F1` ontology, `α` a ground `EL` axiom, and `K^∞` the expansion of `K` w.r.t.
`α`. Then `K ⊨² α` implies `K^∞ ⊨ α`. -/
theorem groundEntails_expansion_of_soEntails {K : ELXOntology NC NR NX}
    (hK : ELXOntology.IsELXF1 K) {α : ELXAxiom NC NR NX} (hα : α.IsGround)
    (hent : SOEntails.{u, v, w, max u v w d} K α) :
    GroundEntails.{u, v, w, d} (expansion K α) α := by
  let H := expansionBase K α
  have hHne : H.Nonempty := expansionBase_nonempty K α
  let I := canonicalInterp.{u, v, w, d} (expansion K α) H hHne
  have hIK : ModelsSOOntology I K := by
    rw [modelsSOOntology_iff]
    rintro ⟨F, E⟩ hβ
    apply modelsSO_canonicalInterp_of_isELXF1 (ELXOntology.isELXF1_iff.mp hK ⟨F, E⟩ hβ)
    · intro γ hγ
      exact ELXOntology.mem_instances.mpr ⟨⟨F, E⟩, hβ, hγ⟩
    · intro r D hD
      have hsub : ELXConcept.existsR r D ∈ K.subPos :=
        ELXOntology.mem_subPos_iff.mpr ⟨⟨F, E⟩, hβ, by simpa only [ELXAxiom.subPos_mk] using hD⟩
      exact conceptInstances_subset_expansionBase K α hsub
  have hIulift : ModelsSOOntology (Interp.ulift.{u, v, max u v w, d} I) K :=
    modelsSOOntology_ulift_iff.mpr hIK
  have hIuliftα : ModelsSO (Interp.ulift.{u, v, max u v w, d} I) α :=
    soEntails_iff.mp hent _ hIulift
  have hIα : ModelsGround I α :=
    (modelsSO_iff_modelsGround hα).mp (modelsSO_ulift_iff.mp hIuliftα)
  exact groundEntails_of_models_canonicalInterp hα
    (expansionBaseZero_subset_expansionBase K α (Or.inl rfl))
    (fun r D hD => expansionBaseZero_subset_expansionBase K α (Or.inr ⟨r, hD⟩))
    hIα

/-- **Theorem 3 (`thm:SemanticsCoincide`, `main.tex:772-775`)**:
For every `ELX_F1` ontology `K` and every ground `EL` axiom `α`, second-order entailment and
`EL`-schema entailment coincide: `K ⊨² α ↔ K ⊨*_EL α`. -/
theorem soEntails_iff_elSchemaEntails {K : ELXOntology NC NR NX}
    (hK : ELXOntology.IsELXF1 K) {α : ELXAxiom NC NR NX} (hα : α.IsGround) :
    SOEntails.{u, v, w, max u v w d} K α ↔ ELSchemaEntails.{u, v, w, max u v w d} K α := by
  constructor
  · intro hent
    rw [elSchemaEntails_iff, schemaEntails_iff]
    intro α' hα'
    have hαeq : α' = α := by
      rwa [ELXAxiom.instances_of_isGround _ hα, Set.mem_singleton_iff] at hα'
    rw [hαeq]
    have hexp := groundEntails_expansion_of_soEntails.{u, v, w, max u v w d} hK hα hent
    have hsub : expansion K α ⊆ ELXOntology.instances (ELXConcept.elConcepts NC NR NX) K :=
      ELXOntology.instances_mono_base
        (fun C hC => ELXConcept.mem_elConcepts.mpr (isGround_of_mem_expansionBase hα hC)) K
    exact groundEntails_iff.mpr fun I hI =>
      groundEntails_iff.mp hexp I (modelsGroundOntology_iff.mpr fun β hβ =>
        modelsGroundOntology_iff.mp hI β (hsub hβ))
  · intro h
    exact soEntails_of_schemaEntails hα (elSchemaEntails_iff.mp h)

end ExpansionAndCoincidence

/-! ### Non-Vacuity Witness for Theorems 1–3 -/

/-- Non-degenerate intended-domain witness for Theorems 1–3: the role-chain `ELX_F1` ontology
`K = {∃r.∃s.X ⊑ ∃t.X, A ⊑ ∃r.∃s.B}` genuinely entails `A ⊑ ∃t.B` under both second-order and
`EL`-schema semantics while NOT entailing the false axiom `A ⊑ B`. -/
theorem coincidence_nonvacuity_witness :
    let K : ELXOntology ℕ ℕ ℕ :=
      {⟨.existsR 0 (.existsR 1 (.var 0)), .existsR 2 (.var 0)⟩,
       ⟨.atom 0, .existsR 0 (.existsR 1 (.atom 1))⟩}
    let αTrue : ELXAxiom ℕ ℕ ℕ := ⟨.atom 0, .existsR 2 (.atom 1)⟩
    let αFalse : ELXAxiom ℕ ℕ ℕ := ⟨.atom 0, .atom 1⟩
    ELXOntology.IsELXF1 K ∧ αTrue.IsGround ∧ αFalse.IsGround ∧
      SOEntails.{0, 0, 0, 0} K αTrue ∧ ELSchemaEntails.{0, 0, 0, 0} K αTrue ∧
      ¬ SOEntails.{0, 0, 0, 0} K αFalse := by
  intro K αTrue αFalse
  have hK : ELXOntology.IsELXF1 K := by
    rw [ELXOntology.isELXF1_iff]
    intro β hβ
    rcases hβ with rfl | rfl
    · refine ELXAxiom.isELXF1_iff.mpr ⟨?_, ?_, ?_⟩
      · rw [ELXAxiom.isRangeRestricted_iff]
        intro X hX
        simpa only [ELXConcept.vars_existsR] using hX
      · simp
      · exact .existsVar 2 0
    · exact ELXAxiom.isELXF1_of_isGround
        ((ELXAxiom.isGround_iff _).mpr ⟨ELXConcept.isGround_atom 0,
          (ELXConcept.isGround_existsR_iff 0 _).mpr
            ((ELXConcept.isGround_existsR_iff 1 _).mpr (ELXConcept.isGround_atom 1))⟩)
  have hTrueG : αTrue.IsGround :=
    (ELXAxiom.isGround_iff _).mpr ⟨ELXConcept.isGround_atom 0,
      (ELXConcept.isGround_existsR_iff 2 _).mpr (ELXConcept.isGround_atom 1)⟩
  have hFalseG : αFalse.IsGround :=
    (ELXAxiom.isGround_iff _).mpr ⟨ELXConcept.isGround_atom 0, ELXConcept.isGround_atom 1⟩
  have hSOTrue : SOEntails.{0, 0, 0, 0} K αTrue := by
    rw [soEntails_iff]
    intro I hI
    rw [modelsSO_iff]
    intro η
    rw [modelsAt_iff]
    intro a ha
    have hstep := modelsAt_iff.mp
      (modelsSO_iff.mp (modelsSOOntology_iff.mp hI
        ⟨.atom 0, .existsR 0 (.existsR 1 (.atom 1))⟩ (Or.inr rfl)) η) ha
    simp only [ELXConcept.eval_existsR, ELXConcept.eval_atom, Set.mem_ofPred_eq] at hstep ⊢
    rcases hstep with ⟨b, ⟨c, hcB, hsbc⟩, hrab⟩
    have hchain := modelsAt_iff.mp
      (modelsSO_iff.mp (modelsSOOntology_iff.mp hI
        ⟨.existsR 0 (.existsR 1 (.var 0)), .existsR 2 (.var 0)⟩ (Or.inl rfl))
        (fun _ => I.concept 1))
      (by
        simp only [ELXConcept.eval_existsR, ELXConcept.eval_var, Set.mem_ofPred_eq]
        exact ⟨b, ⟨c, hcB, hsbc⟩, hrab⟩)
    simp only [ELXConcept.eval_existsR, ELXConcept.eval_var, Set.mem_ofPred_eq] at hchain
    simp only [αTrue, ELXConcept.eval_existsR, ELXConcept.eval_atom, Set.mem_ofPred_eq]
    exact hchain
  have hSchemaTrue : ELSchemaEntails.{0, 0, 0, 0} K αTrue :=
    (soEntails_iff_elSchemaEntails.{0, 0, 0, 0} hK hTrueG).mp hSOTrue
  have hNotFalse : ¬ SOEntails.{0, 0, 0, 0} K αFalse := by
    intro hEnt
    let I : Interp.{0, 0, 0} ℕ ℕ :=
      { Dom := Fin 2
        nonempty := ⟨0⟩
        concept := fun n => if n = 0 then {0} else if n = 1 then {1} else ∅
        role := fun r => if r = 0 then {(0, 1)} else if r = 1 then {(1, 1)}
          else if r = 2 then {(0, 1)} else ∅ }
    have hIK : ModelsSOOntology I K := by
      rw [modelsSOOntology_iff]
      intro β hβ
      rw [modelsSO_iff]
      intro η
      rw [modelsAt_iff]
      intro a ha
      rcases hβ with rfl | rfl
      · simp only [ELXConcept.eval_existsR, ELXConcept.eval_var, Set.mem_ofPred_eq] at ha ⊢
        rcases ha with ⟨b, ⟨c, hc, hsbc⟩, hrab⟩
        simp only [I, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Set.mem_singleton_iff,
          Prod.mk.injEq] at hrab hsbc
        rcases hrab with ⟨rfl, rfl⟩
        rcases hsbc with ⟨-, rfl⟩
        exact ⟨1, hc, by simp [I]⟩
      · simp only [ELXConcept.eval_atom, I, ↓reduceIte, Set.mem_singleton_iff] at ha
        subst ha
        simp only [ELXConcept.eval_existsR, ELXConcept.eval_atom, Set.mem_ofPred_eq]
        exact ⟨1, ⟨1, by simp [I], by simp [I]⟩, by simp [I]⟩
    have h0in1 := modelsAt_iff.mp (modelsSO_iff.mp (soEntails_iff.mp hEnt I hIK) (fun _ => ∅))
      (show (0 : Fin 2) ∈ (ELXConcept.atom 0 : ELXConcept ℕ ℕ ℕ).eval I (fun _ => ∅) by simp [I])
    simp only [αFalse, ELXConcept.eval_atom, I, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      Set.mem_singleton_iff] at h0in1
    exact absurd h0in1 (by decide)
  exact ⟨hK, hTrueG, hFalseG, hSOTrue, hSchemaTrue, hNotFalse⟩

end Papers.arxiv_2308_08252
