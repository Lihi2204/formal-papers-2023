module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08374.WeakUniversal
public import Papers.arxiv_2310_08374.ConsistencyBool
public import Papers.arxiv_2310_08374.RichModel
public import Papers.arxiv_2310_08374.Syntactic

/-!
# Consistency in the Implicational Setting and Henkin's Theorem for Doctrines

This module completes the main chain of results of Francesca Guffanti, "Rich doctrines and
Henkin's Theorem" (`arXiv:2310.08374v2`), proving Proposition `prop:coher` (Section 3.4) and the
two main theorems — Theorem `thm:mod_ex` and Theorem `thm:mod_ex_eq` (Section 4.2) — together with
their Boolean corollaries and concrete instantiations on syntactic Lindenbaum–Tarski doctrines and
the two-object Boolean existential doctrine.

## Main declarations

- **Proposition `prop:coher` (Section 3.4)**:
  - `richCompletion_isConsistent`: for any bounded implicational existential doctrine `P` with
    non-trivial fibers (and a small base category), `richCompletion P` is consistent.
- **Theorem `thm:mod_ex` (Section 4.2 — Henkin's Theorem for doctrines)**:
  - `exists_model_nonemptyPowerset`: every bounded implicational existential doctrine `P` with
    non-trivial fibers admits a bounded implicational existential model in
    `nonemptyPowersetDoctrine`.
  - `exists_model_nonemptyPowerset_boolean`: Boolean specialization preserving Boolean and
    universal structure as well.
- **Theorem `thm:mod_ex_eq` (Section 4.2 — Henkin's Theorem for elementary doctrines)**:
  - `exists_elemModel_nonemptyPowerset`: every bounded elementary implicational existential
    doctrine `P` with non-trivial fibers admits a bounded elementary implicational existential
    model in `nonemptyPowersetDoctrine`.
  - `exists_elemModel_nonemptyPowerset_boolean`: Boolean specialization preserving bounded,
    elementary, Boolean, existential, and universal structure.
- **Intended-domain instantiations and joint non-vacuity**:
  - `syntacticDoctrine_exists_elemModel`: instantiation of Theorem `thm:mod_ex_eq` on the
    Lindenbaum–Tarski doctrine `syntacticDoctrine L T` of any satisfiable first-order theory `T`.
  - `emptyLanguage_syntacticDoctrine_exists_elemModel`: closed witness on the empty theory in the
    empty first-order language.
  - `twoObjCounterexampleDoctrine_exists_model`: closed witness on `twoObjCounterexampleDoctrine`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u v w

/-! ### Proposition `prop:coher` (Section 3.4): Consistency for bounded implicational doctrines -/

section ConsistencyImplicational

/-- Let `P` be a bounded implicational existential
doctrine with non-trivial fibers (and a small base category). Then its rich completion
`richCompletion P` is consistent.

Following the paper's proof, we pass to the double-negation Booleanization `doubleNegDoctrine P`,
invoke the weak universal property `richWeakExtend` on the composite
`P → P_{¬¬} → richCompletion (P_{¬¬})` to obtain a bounded morphism
`richCompletion P → richCompletion (P_{¬¬})`, and reflect consistency from
`richCompletion_isConsistent_of_isBoolean`. -/
theorem richCompletion_isConsistent (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    IsConsistent (richCompletion P) := by
  let Q := doubleNegDoctrine P
  have hQ_nt : ∀ A : Q.C, Nontrivial (Q.fiber A) := fun A ↦
    @doubleNegDoctrine_nontrivial_fiber P _ _ A (hnt A)
  have hRQ_cons : IsConsistent (richCompletion Q) :=
    richCompletion_isConsistent_of_isBoolean Q hQ_nt
  have hRQ_rich : IsRich (richCompletion Q) := richCompletion_isRich Q
  let H : Doctrine.Hom P (richCompletion Q) :=
    (doubleNegHom P).comp (richCompletionHom Q)
  have hH_imp : H.IsImplicative :=
    (doubleNegHom_isImplicative P).comp (richCompletionHom_isImplicative Q)
  have hH_ex : H.IsExistential :=
    (doubleNegHom_isExistential P).comp (richCompletionHom_isExistential Q)
  have hH_bdd : H.IsBounded :=
    (doubleNegHom_isBounded P).comp (richCompletionHom_isBounded Q)
  let G : Doctrine.Hom (richCompletion P) (richCompletion Q) :=
    richWeakExtend P (richCompletion Q) hRQ_rich H hH_imp hH_ex
  have hG_bdd : G.IsBounded :=
    richWeakExtend_isBounded P (richCompletion Q) hRQ_rich H hH_imp hH_ex hH_bdd
  exact IsConsistent.of_hom G hG_bdd hRQ_cons

end ConsistencyImplicational

/-! ### Theorems `thm:mod_ex` and `thm:mod_ex_eq` (Section 4.2): Henkin's Theorem for doctrines -/

section HenkinTheorems

/-- Every bounded implicational
existential doctrine `P` with non-trivial fibers (and a small base category) admits a bounded
implicational existential model in the doctrine of subsets of non-empty sets
`nonemptyPowersetDoctrine`. -/
theorem exists_model_nonemptyPowerset (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ∃ M : Doctrine.Hom P nonemptyPowersetDoctrine.{max u v w},
      M.IsBounded ∧ M.IsImplicative ∧ M.IsExistential := by
  have hcons : IsConsistent (richCompletion P) := richCompletion_isConsistent P hnt
  have hrich : IsRich (richCompletion P) := richCompletion_isRich P
  obtain ⟨M', hM'_bdd, hM'_imp, hM'_ex⟩ := exists_richModel (richCompletion P) hcons hrich
  refine ⟨(richCompletionHom P).comp M', ?_, ?_, ?_⟩
  · exact (richCompletionHom_isBounded P).comp hM'_bdd
  · exact (richCompletionHom_isImplicative P).comp hM'_imp
  · exact (richCompletionHom_isExistential P).comp hM'_ex

/-- Boolean specialization of the corresponding result: every Boolean existential doctrine `P` with
non-trivial fibers admits a bounded Boolean existential universal model in
`nonemptyPowersetDoctrine`. -/
theorem exists_model_nonemptyPowerset_boolean (P : Doctrine.{u, v, w}) [P.IsBoolean]
    [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ∃ M : Doctrine.Hom P nonemptyPowersetDoctrine.{max u v w},
      M.IsBounded ∧ M.IsBoolean ∧ M.IsExistential ∧ M.IsUniversal := by
  have hcons : IsConsistent (richCompletion P) :=
    richCompletion_isConsistent_of_isBoolean P hnt
  have hrich : IsRich (richCompletion P) := richCompletion_isRich P
  obtain ⟨M', hM'_bdd, hM'_bool, hM'_ex, hM'_univ⟩ :=
    exists_richModel_boolean (richCompletion P) hcons hrich
  refine ⟨(richCompletionHom P).comp M', ?_, ?_, ?_, ?_⟩
  · exact (richCompletionHom_isBounded P).comp hM'_bdd
  · exact (richCompletionHom_isBoolean P).comp hM'_bool
  · exact (richCompletionHom_isExistential P).comp hM'_ex
  · exact (richCompletionHom_isUniversal P).comp hM'_univ

/-- Every bounded
elementary implicational existential doctrine `P` with non-trivial fibers (and a small base
category) admits a bounded elementary implicational existential model in the doctrine of subsets of
non-empty sets `nonemptyPowersetDoctrine`. -/
theorem exists_elemModel_nonemptyPowerset (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsElementary] [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ∃ M : Doctrine.Hom P nonemptyPowersetDoctrine.{max u v w},
      M.IsBounded ∧ M.IsElementary ∧ M.IsImplicative ∧ M.IsExistential := by
  have hcons : IsConsistent (richCompletion P) := richCompletion_isConsistent P hnt
  have hrich : IsRich (richCompletion P) := richCompletion_isRich P
  obtain ⟨M', hM'_bdd, hM'_imp, hM'_ex, hM'_elem⟩ :=
    exists_elemModel (richCompletion P) hcons hrich
  refine ⟨(richCompletionHom P).comp M', ?_, ?_, ?_, ?_⟩
  · exact (richCompletionHom_isBounded P).comp hM'_bdd
  · exact (richCompletionHom_isElementary P).comp hM'_elem
  · exact (richCompletionHom_isImplicative P).comp hM'_imp
  · exact (richCompletionHom_isExistential P).comp hM'_ex

/-- Boolean specialization of the corresponding result: every Boolean elementary existential
doctrine `P` with non-trivial fibers admits a bounded elementary Boolean existential universal
model in `nonemptyPowersetDoctrine`. -/
theorem exists_elemModel_nonemptyPowerset_boolean (P : Doctrine.{u, v, w}) [P.IsBoolean]
    [P.IsElementary] [P.IsExistential] (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ∃ M : Doctrine.Hom P nonemptyPowersetDoctrine.{max u v w},
      M.IsBounded ∧ M.IsElementary ∧ M.IsBoolean ∧ M.IsExistential ∧ M.IsUniversal := by
  have hcons : IsConsistent (richCompletion P) :=
    richCompletion_isConsistent_of_isBoolean P hnt
  have hrich : IsRich (richCompletion P) := richCompletion_isRich P
  obtain ⟨M', hM'_bdd, hM'_bool, hM'_ex, hM'_elem, hM'_univ⟩ :=
    exists_elemModel_boolean (richCompletion P) hcons hrich
  refine ⟨(richCompletionHom P).comp M', ?_, ?_, ?_, ?_, ?_⟩
  · exact (richCompletionHom_isBounded P).comp hM'_bdd
  · exact (richCompletionHom_isElementary P).comp hM'_elem
  · exact (richCompletionHom_isBoolean P).comp hM'_bool
  · exact (richCompletionHom_isExistential P).comp hM'_ex
  · exact (richCompletionHom_isUniversal P).comp hM'_univ

end HenkinTheorems

/-! ### Intended-domain instantiations and joint non-vacuity witnesses -/

section Instantiations

/-- Intended-domain instantiation of the corresponding result on the syntactic Lindenbaum–Tarski
doctrine `syntacticDoctrine L T` of any satisfiable first-order theory `T` in a one-sorted
language `L`. -/
theorem syntacticDoctrine_exists_elemModel (L : Language.{u, v}) (T : L.Theory)
    (hT : T.IsSatisfiable) :
    ∃ M : Doctrine.Hom (syntacticDoctrine L T) nonemptyPowersetDoctrine.{max u v},
      M.IsBounded ∧ M.IsElementary ∧ M.IsBoolean ∧ M.IsExistential ∧ M.IsUniversal := by
  have hnt : ∀ X : (syntacticDoctrine L T).C, Nontrivial ((syntacticDoctrine L T).fiber X) :=
    (syntacticDoctrine_nontrivial_fibers_iff L T).mpr hT
  exact exists_elemModel_nonemptyPowerset_boolean (syntacticDoctrine L T) hnt

/-- Closed joint non-vacuity witness on a genuine syntactic Lindenbaum–Tarski doctrine: the empty
theory in the empty first-order language satisfies every hypothesis of the corresponding result
(and its Boolean specialization), yielding a concrete bounded elementary Boolean existential
universal model in `nonemptyPowersetDoctrine`. -/
theorem emptyLanguage_syntacticDoctrine_exists_elemModel :
    ∃ M : Doctrine.Hom (syntacticDoctrine Language.empty ∅)
        nonemptyPowersetDoctrine.{0},
      M.IsBounded ∧ M.IsElementary ∧ M.IsBoolean ∧ M.IsExistential ∧ M.IsUniversal := by
  have hsat : (∅ : Language.empty.Theory).IsSatisfiable := by
    let _ : Language.empty.Structure Unit :=
      { funMap := fun f _ ↦ Empty.elim f
        RelMap := fun r _ ↦ Empty.elim r }
    have _ : Unit ⊨ (∅ : Language.empty.Theory) := ⟨fun _ h ↦ False.elim h⟩
    exact ⟨Theory.ModelType.of (∅ : Language.empty.Theory) Unit⟩
  exact syntacticDoctrine_exists_elemModel Language.empty ∅ hsat

/-- Closed joint non-vacuity witness on `twoObjCounterexampleDoctrine`: this two-object Boolean
existential doctrine with non-trivial fibers satisfies every hypothesis of the corresponding result
and the corresponding result, yielding a concrete bounded Boolean existential
universal model in `nonemptyPowersetDoctrine`. -/
theorem twoObjCounterexampleDoctrine_exists_model :
    ∃ M : Doctrine.Hom twoObjCounterexampleDoctrine nonemptyPowersetDoctrine.{0},
      M.IsBounded ∧ M.IsBoolean ∧ M.IsExistential ∧ M.IsUniversal := by
  obtain ⟨M, h1, h2, h3, h4⟩ :=
    exists_model_nonemptyPowerset_boolean twoObjCounterexampleDoctrine
      twoObjCounterexampleDoctrine_nontrivial_fiber
  exact ⟨M, h1, h2, h3, h4⟩

end Instantiations

end Papers.arxiv_2310_08374
