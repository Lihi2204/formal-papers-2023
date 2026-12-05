module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alen Docef, Radu Negulescu, and Mihai Prunescu, "Using Z3 to Verify Inferences in Fragments of
Linear Logic", EPTCS 389 (2023), pp. 11-25, doi:10.4204/EPTCS.389.2, arXiv:2309.13796,
https://arxiv.org/abs/2309.13796. Original paper copyright (c) 2023 A. Docef, R. Negulescu &
M. Prunescu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.ModelTheory.Satisfiability

/-!
# Generic First-Order Template for Sequent Inference Rules

Formalization of the generic first-order modeling template for Gentzen-style inference rules and
its illustrative two-rule fragment (identity and currying yielding linear modus ponens), following
Section 2 and Listing 1 of Docef, Negulescu, and Prunescu (*Using Z3 to Verify Inferences in
Fragments of Linear Logic*, EPTCS 389, 2023, `arXiv:2309.13796`).

## Main declarations

- General refutation and consistency principles for first-order theories:
  `Papers.arxiv_2309_13796.semanticallyModels_iff_not_isSatisfiable_union_not`,
  `Papers.arxiv_2309_13796.isSatisfiable_union_not_iff_exists_countermodel`,
  `Papers.arxiv_2309_13796.semanticallyModels_of_not_isSatisfiable`.
- Signature and sentences of the Section 2 / Listing 1 template:
  `Papers.arxiv_2309_13796.GenericFunc`, `Papers.arxiv_2309_13796.GenericRel`,
  `Papers.arxiv_2309_13796.genericLang`, `Papers.arxiv_2309_13796.genericAxiomId`,
  `Papers.arxiv_2309_13796.genericAxiomCurry`, `Papers.arxiv_2309_13796.genericTheory`,
  `Papers.arxiv_2309_13796.genericModusPonens`.
- Semantic realization lemmas and Section 2 verification theorems:
  `Papers.arxiv_2309_13796.realize_genericAxiomId`,
  `Papers.arxiv_2309_13796.realize_genericAxiomCurry`,
  `Papers.arxiv_2309_13796.realize_genericModusPonens`,
  `Papers.arxiv_2309_13796.model_genericTheory_iff`,
  `Papers.arxiv_2309_13796.instGenericLangStructureBool`,
  `Papers.arxiv_2309_13796.isSatisfiable_genericTheory`,
  `Papers.arxiv_2309_13796.genericTheory_models_modusPonens`,
  `Papers.arxiv_2309_13796.not_isSatisfiable_genericTheory_union_not_modusPonens`,
  `Papers.arxiv_2309_13796.not_genericTheory_models_all_entails`.

## Source correspondence

Corresponds to `main.tex` (Section 2 and `\label{lst:generic}`):
- Refutation and model-finding principle (Section 2):
  `semanticallyModels_iff_not_isSatisfiable_union_not`,
  `isSatisfiable_union_not_iff_exists_countermodel`,
  `semanticallyModels_of_not_isSatisfiable`.
- Generic two-rule MILL illustration and modus ponens verification (Section 2,
  `\label{lst:generic}`):
  `genericLang`, `genericAxiomId`, `genericAxiomCurry`, `genericTheory`, `genericModusPonens`,
  `isSatisfiable_genericTheory`, `genericTheory_models_modusPonens`,
  `not_isSatisfiable_genericTheory_union_not_modusPonens`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2309_13796

/-! ### General First-Order Refutation and Consistency Principles -/

section Refutation

universe u v

variable {L : Language.{u, v}}

/-- A first-order theory `T` semantically entails a sentence `φ` if and only if adjoining `¬φ`
yields an unsatisfiable theory. -/
theorem semanticallyModels_iff_not_isSatisfiable_union_not (T : L.Theory) (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ ¬(T ∪ {φ.not}).IsSatisfiable :=
  Theory.models_iff_not_satisfiable φ

/-- Adjoining `¬φ` to `T` is satisfiable if and only if there exists a nonempty `L`-structure
modeling `T` in which `φ` fails (a counterexample model). -/
theorem isSatisfiable_union_not_iff_exists_countermodel (T : L.Theory) (φ : L.Sentence) :
    (T ∪ {φ.not}).IsSatisfiable ↔
      ∃ (M : Type max u v) (_ : Nonempty M) (_ : L.Structure M), M ⊨ T ∧ ¬(M ⊨ φ) := by
  constructor
  · rintro ⟨M⟩
    have hUnion : (M : Type max u v) ⊨ (T ∪ {φ.not}) := M.is_model
    have hT : (M : Type max u v) ⊨ T :=
      Theory.Model.mono hUnion Set.subset_union_left
    have hNot : (M : Type max u v) ⊨ φ.not :=
      Theory.realize_sentence_of_mem (T ∪ {φ.not}) (Set.mem_union_right T rfl)
    refine ⟨M, M.nonempty', M.struc, hT, ?_⟩
    exact (Sentence.realize_not (M : Type max u v)).mp hNot
  · rintro ⟨M, hne, hstr, hT, hnot⟩
    have hSingle : M ⊨ ({φ.not} : L.Theory) := by
      rw [Theory.model_singleton_iff]
      exact (Sentence.realize_not M).mpr hnot
    have hUnion : M ⊨ (T ∪ {φ.not}) := Theory.Model.union hT hSingle
    exact Theory.Model.isSatisfiable M

/-- An unsatisfiable first-order theory semantically entails every sentence `φ` in the language
(ex falso quodlibet), motivating consistency checks prior to refutation tests. -/
theorem semanticallyModels_of_not_isSatisfiable {T : L.Theory}
    (hunsat : ¬T.IsSatisfiable) (φ : L.Sentence) : T ⊨ᵇ φ := by
  rw [semanticallyModels_iff_not_isSatisfiable_union_not]
  intro hsat
  exact hunsat (hsat.mono Set.subset_union_left)

end Refutation

/-! ### Section 2 Generic Signature, Sentences, and Semantics -/

/-- Function symbols for the generic inference-rule template: binary tensor (`⊗`) and binary
lollipop (`⊸`). -/
inductive GenericFunc : ℕ → Type
  /-- Binary tensor product connective `⊗`. -/
  | tensor : GenericFunc 2
  /-- Binary linear implication (lollipop) connective `⊸`. -/
  | lollipop : GenericFunc 2
  deriving DecidableEq

/-- Relation symbols for the generic inference-rule template: binary entailment (`⊢`). -/
inductive GenericRel : ℕ → Type
  /-- Binary entailment relation `⊢`. -/
  | entails : GenericRel 2
  deriving DecidableEq

/-- First-order language of the Section 2 generic sequent template with binary functions `tensor`
and `lollipop` and binary relation `entails`. -/
def genericLang : Language.{0, 0} where
  Functions := GenericFunc
  Relations := GenericRel

/-- Definitional characterization of `genericLang` function symbols. -/
@[simp] lemma genericLang_functions (n : ℕ) : genericLang.Functions n = GenericFunc n := rfl

/-- Definitional characterization of `genericLang` relation symbols. -/
@[simp] lemma genericLang_relations (n : ℕ) : genericLang.Relations n = GenericRel n := rfl

/-- Syntactic tensor term `t₁ ⊗ t₂` in `genericLang`. -/
def genericTensorTerm {α : Type*} (t₁ t₂ : genericLang.Term α) : genericLang.Term α :=
  Functions.apply₂ (L := genericLang) GenericFunc.tensor t₁ t₂

/-- Definitional expansion of `genericTensorTerm`. -/
lemma genericTensorTerm_def {α : Type*} (t₁ t₂ : genericLang.Term α) :
    genericTensorTerm t₁ t₂ = Functions.apply₂ (L := genericLang) GenericFunc.tensor t₁ t₂ := rfl

/-- Syntactic lollipop term `t₁ ⊸ t₂` in `genericLang`. -/
def genericLollipopTerm {α : Type*} (t₁ t₂ : genericLang.Term α) : genericLang.Term α :=
  Functions.apply₂ (L := genericLang) GenericFunc.lollipop t₁ t₂

/-- Definitional expansion of `genericLollipopTerm`. -/
lemma genericLollipopTerm_def {α : Type*} (t₁ t₂ : genericLang.Term α) :
    genericLollipopTerm t₁ t₂ =
      Functions.apply₂ (L := genericLang) GenericFunc.lollipop t₁ t₂ := rfl

/-- Atomic entailment formula `t₁ ⊢ t₂` in `genericLang`. -/
def genericEntailsFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : genericLang.Term (α ⊕ Fin n)) : genericLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := genericLang) GenericRel.entails t₁ t₂

/-- Definitional expansion of `genericEntailsFormula`. -/
lemma genericEntailsFormula_def {α : Type*} {n : ℕ}
    (t₁ t₂ : genericLang.Term (α ⊕ Fin n)) :
    genericEntailsFormula t₁ t₂ =
      Relations.boundedFormula₂ (L := genericLang) GenericRel.entails t₁ t₂ := rfl

/-- Semantic tensor operation of a `genericLang`-structure. -/
def genericTensor {M : Type*} [genericLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := genericLang) GenericFunc.tensor ![x, y]

/-- Definitional expansion of `genericTensor`. -/
lemma genericTensor_def {M : Type*} [genericLang.Structure M] (x y : M) :
    genericTensor x y = Structure.funMap (L := genericLang) GenericFunc.tensor ![x, y] := rfl

/-- Semantic lollipop operation of a `genericLang`-structure. -/
def genericLollipop {M : Type*} [genericLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := genericLang) GenericFunc.lollipop ![x, y]

/-- Definitional expansion of `genericLollipop`. -/
lemma genericLollipop_def {M : Type*} [genericLang.Structure M] (x y : M) :
    genericLollipop x y = Structure.funMap (L := genericLang) GenericFunc.lollipop ![x, y] := rfl

/-- Semantic entailment relation of a `genericLang`-structure. -/
def genericEntails {M : Type*} [genericLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := genericLang) GenericRel.entails ![x, y]

/-- Definitional expansion of `genericEntails`. -/
lemma genericEntails_def {M : Type*} [genericLang.Structure M] (x y : M) :
    genericEntails x y = Structure.RelMap (L := genericLang) GenericRel.entails ![x, y] := rfl

@[simp]
lemma realize_genericTensorTerm {α M : Type*} [genericLang.Structure M]
    (v : α → M) (t₁ t₂ : genericLang.Term α) :
    (genericTensorTerm t₁ t₂).realize v = genericTensor (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := genericLang) (f := GenericFunc.tensor)

@[simp]
lemma realize_genericLollipopTerm {α M : Type*} [genericLang.Structure M]
    (v : α → M) (t₁ t₂ : genericLang.Term α) :
    (genericLollipopTerm t₁ t₂).realize v = genericLollipop (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := genericLang) (f := GenericFunc.lollipop)

@[simp]
lemma realize_genericEntailsFormula {α M : Type*} [genericLang.Structure M] {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t₁ t₂ : genericLang.Term (α ⊕ Fin n)) :
    (genericEntailsFormula t₁ t₂).Realize v xs ↔
      genericEntails (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂ (L := genericLang) (R := GenericRel.entails)

/-- Identity axiom `(i)`: `∀ x, x ⊢ x`. -/
def genericAxiomId : genericLang.Sentence :=
  BoundedFormula.all (genericEntailsFormula (&0) (&0))

/-- Definitional expansion of `genericAxiomId`. -/
lemma genericAxiomId_def :
    genericAxiomId = BoundedFormula.all (genericEntailsFormula (&0) (&0)) := rfl

/-- Currying equivalence axiom `(c)`: `∀ x y z, (x ⊗ y ⊢ z) ↔ (y ⊢ x ⊸ z)`. -/
def genericAxiomCurry : genericLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (genericEntailsFormula (genericTensorTerm (&0) (&1)) (&2)).iff
      (genericEntailsFormula (&1) (genericLollipopTerm (&0) (&2)))

/-- Definitional expansion of `genericAxiomCurry`. -/
lemma genericAxiomCurry_def :
    genericAxiomCurry =
      BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
        ((genericEntailsFormula (genericTensorTerm (&0) (&1)) (&2)).iff
          (genericEntailsFormula (&1) (genericLollipopTerm (&0) (&2)))))) := rfl

/-- The two-rule illustrative first-order theory `{ (i), (c) }` of Section 2. -/
def genericTheory : genericLang.Theory :=
  {genericAxiomId, genericAxiomCurry}

/-- Definitional expansion of `genericTheory`. -/
lemma genericTheory_def : genericTheory = {genericAxiomId, genericAxiomCurry} := rfl

/-- Linear modus ponens sentence: `∀ x y, x ⊗ (x ⊸ y) ⊢ y`. -/
def genericModusPonens : genericLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    genericEntailsFormula (genericTensorTerm (&0) (genericLollipopTerm (&0) (&1))) (&1)

/-- Definitional expansion of `genericModusPonens`. -/
lemma genericModusPonens_def :
    genericModusPonens =
      BoundedFormula.all (BoundedFormula.all
        (genericEntailsFormula (genericTensorTerm (&0) (genericLollipopTerm (&0) (&1))) (&1))) :=
  rfl

/-- Universal entailment sentence `∀ x y, x ⊢ y`, used to witness non-degeneracy of
`genericTheory`. -/
def genericAllEntails : genericLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| genericEntailsFormula (&0) (&1)

/-- Definitional expansion of `genericAllEntails`. -/
lemma genericAllEntails_def :
    genericAllEntails =
      BoundedFormula.all (BoundedFormula.all (genericEntailsFormula (&0) (&1))) := rfl

/-- Realization of `genericAxiomId` in any `genericLang`-structure `M`. -/
@[simp]
theorem realize_genericAxiomId (M : Type*) [genericLang.Structure M] :
    M ⊨ genericAxiomId ↔ ∀ x : M, genericEntails x x := by
  simp [genericAxiomId_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Realization of `genericAxiomCurry` in any `genericLang`-structure `M`. -/
@[simp]
theorem realize_genericAxiomCurry (M : Type*) [genericLang.Structure M] :
    M ⊨ genericAxiomCurry ↔
      ∀ x y z : M, genericEntails (genericTensor x y) z ↔
        genericEntails y (genericLollipop x z) := by
  simp [genericAxiomCurry_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Realization of `genericModusPonens` in any `genericLang`-structure `M`. -/
@[simp]
theorem realize_genericModusPonens (M : Type*) [genericLang.Structure M] :
    M ⊨ genericModusPonens ↔
      ∀ x y : M, genericEntails (genericTensor x (genericLollipop x y)) y := by
  simp [genericModusPonens_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Realization of `genericAllEntails` in any `genericLang`-structure `M`. -/
@[simp]
theorem realize_genericAllEntails (M : Type*) [genericLang.Structure M] :
    M ⊨ genericAllEntails ↔ ∀ x y : M, genericEntails x y := by
  simp [genericAllEntails_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Characterization of models of `genericTheory`. -/
theorem model_genericTheory_iff (M : Type*) [genericLang.Structure M] :
    M ⊨ genericTheory ↔
      (∀ x : M, genericEntails x x) ∧
      (∀ x y z : M, genericEntails (genericTensor x y) z ↔
        genericEntails y (genericLollipop x z)) := by
  rw [genericTheory_def, Theory.model_iff]
  constructor
  · intro h
    exact ⟨(realize_genericAxiomId M).mp (h genericAxiomId (by simp)),
      (realize_genericAxiomCurry M).mp (h genericAxiomCurry (by simp))⟩
  · rintro ⟨hid, hcurry⟩ φ hφ
    rcases hφ with rfl | rfl
    · exact (realize_genericAxiomId M).mpr hid
    · exact (realize_genericAxiomCurry M).mpr hcurry

/-! ### Canonical Boolean Model, Consistency, and Verification of Modus Ponens -/

/-- Canonical two-element Boolean interpretation of `genericLang`, with `tensor = (&&)`,
`lollipop x y = (!x || y)`, and `entails = (· ≤ ·)`. -/
instance instGenericLangStructureBool : genericLang.Structure Bool where
  funMap
    | .tensor, v => v 0 && v 1
    | .lollipop, v => !v 0 || v 1
  RelMap
    | .entails, v => v 0 ≤ v 1

@[simp]
lemma genericTensor_bool (x y : Bool) : genericTensor x y = (x && y) := rfl

@[simp]
lemma genericLollipop_bool (x y : Bool) : genericLollipop x y = (!x || y) := rfl

@[simp]
lemma genericEntails_bool (x y : Bool) : genericEntails x y ↔ x ≤ y := Iff.rfl

/-- The two-element Boolean structure models `genericTheory`. -/
instance instModelGenericTheoryBool : Bool ⊨ genericTheory := by
  rw [model_genericTheory_iff]
  refine ⟨fun x ↦ le_rfl, fun x y z ↦ ?_⟩
  simp only [genericEntails_bool, genericTensor_bool, genericLollipop_bool]
  cases x <;> cases y <;> cases z <;> decide

/-- Consistency of the Section 2 two-rule theory: `genericTheory` is satisfiable (witnessed by the
nontrivial two-element Boolean structure). -/
theorem isSatisfiable_genericTheory : genericTheory.IsSatisfiable :=
  Theory.Model.isSatisfiable Bool

/-- Every model of `genericTheory` satisfies linear modus ponens `x ⊗ (x ⊸ y) ⊢ y`. -/
theorem realize_genericModusPonens_of_model (M : Type*) [genericLang.Structure M]
    [hM : M ⊨ genericTheory] : M ⊨ genericModusPonens := by
  obtain ⟨hid, hcurry⟩ := (model_genericTheory_iff M).mp hM
  rw [realize_genericModusPonens]
  intro x y
  exact (hcurry x (genericLollipop x y) y).mpr (hid (genericLollipop x y))

/-- Linear modus ponens is a semantic consequence of `genericTheory`. -/
theorem genericTheory_models_modusPonens : genericTheory ⊨ᵇ genericModusPonens := by
  rw [Theory.models_sentence_iff]
  intro M
  exact realize_genericModusPonens_of_model M

/-- Refutation form of Section 2 modus ponens verification: adjoining the negation of modus ponens
to `genericTheory` yields an unsatisfiable theory. -/
theorem not_isSatisfiable_genericTheory_union_not_modusPonens :
    ¬(genericTheory ∪ {genericModusPonens.not}).IsSatisfiable :=
  (semanticallyModels_iff_not_isSatisfiable_union_not genericTheory genericModusPonens).mp
    genericTheory_models_modusPonens

/-- Non-degeneracy check: `genericTheory` does not entail universal entailment `∀ x y, x ⊢ y`,
witnessed by the two-element Boolean model (`true ⊬ false`). -/
theorem not_genericTheory_models_all_entails : ¬(genericTheory ⊨ᵇ genericAllEntails) := by
  intro h
  have hBool : Bool ⊨ genericAllEntails := h.realize_sentence Bool
  have htf : (true : Bool) ≤ false := (realize_genericAllEntails Bool).mp hBool true false
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) htf)

end Papers.arxiv_2309_13796
