module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alen Docef, Radu Negulescu, and Mihai Prunescu, "Using Z3 to Verify Inferences in Fragments of
Linear Logic", EPTCS 389 (2023), pp. 11-25, doi:10.4204/EPTCS.389.2, arXiv:2309.13796,
https://arxiv.org/abs/2309.13796. Original paper copyright (c) 2023 A. Docef, R. Negulescu &
M. Prunescu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import Mathlib.ModelTheory.Satisfiability
public import Papers.arxiv_2309_13796.GenericTemplate

/-!
# First-Order Theory of MILL, Residuated-Lattice Semantics, and Independence

Formalization of Section 4 and Listing 3 (Multiplicative Intuitionistic Linear Logic, `MILL`) of
Docef, Negulescu, and Prunescu (*Using Z3 to Verify Inferences in Fragments of Linear Logic*,
EPTCS 389, 2023, `arXiv:2309.13796`).

Beyond proving consistency of `MILL` and all seven derived sequents in the main MILL theorem
(modus ponens, internal composition, double-dual introduction, `X⋆ ⅋ Y ⊢ X ⊸ Y`,
`X ⅋ Y ⊢ (X⋆ ⊗ Y⋆)⋆`, `X ⊢ X ⅋ I`, and self-duality `I⋆ ⊣⊢ I`), this module links `MILL`
canonically to commutative residuated lattices (`CommResiduatedLattice`) and formally resolves all
six sequents on which Z3 ran out of memory in Section 4 and Listing 3 by proving their full
independence (both consistency and unprovability) over `millTheory` using two canonical
residuated-lattice models (`Bool` and `Multiplicative ℤ`).

## Main declarations

- Signature and theories of MILL: `Papers.arxiv_2309_13796.MILLFunc`,
  `Papers.arxiv_2309_13796.MILLRel`, `Papers.arxiv_2309_13796.millLang`,
  `Papers.arxiv_2309_13796.millBaseTheory`, `Papers.arxiv_2309_13796.millTheory`,
  `model_millBaseTheory_iff`, `model_millTheory_iff`.
- Canonical algebraic semantics on commutative residuated lattices:
  `Papers.arxiv_2309_13796.millLangStructureOfCommResiduatedLattice`,
  `Papers.arxiv_2309_13796.model_millTheory_of_commResiduatedLattice`,
  `Papers.arxiv_2309_13796.instCommResiduatedLatticeBool`,
  `Papers.arxiv_2309_13796.isSatisfiable_millTheory`.
- Derived sequents of MILL:
  `Papers.arxiv_2309_13796.millModusPonens`, `Papers.arxiv_2309_13796.millInternalComp`,
  `Papers.arxiv_2309_13796.millDoubleDualIntro`, `Papers.arxiv_2309_13796.millDualParToLollipop`,
  `Papers.arxiv_2309_13796.millParToDualTensor`, `Papers.arxiv_2309_13796.millRightParUnitIntro`,
  `Papers.arxiv_2309_13796.millDualUnitLeft`, `Papers.arxiv_2309_13796.millDualUnitRight`,
  `Papers.arxiv_2309_13796.millUnitSelfDual`, `Papers.arxiv_2309_13796.millBase_models_modusPonens`,
  `Papers.arxiv_2309_13796.millBase_models_internalComp`,
  `Papers.arxiv_2309_13796.mill_derived_sequents`.
- Independence (consistency and unprovability) of the six out-of-memory sequents from Section 4
  and Listing 3:
  `Papers.arxiv_2309_13796.millDoubleDualElim`, `Papers.arxiv_2309_13796.millLollipopToDualPar`,
  `Papers.arxiv_2309_13796.millDualTensorToPar`, `Papers.arxiv_2309_13796.millRightParUnitElim`,
  `Papers.arxiv_2309_13796.millParTensorDistribLeft`,
  `Papers.arxiv_2309_13796.millParTensorDistribRight`,
  `Papers.arxiv_2309_13796.mill_oom_sequents_unprovable`,
  `Papers.arxiv_2309_13796.mill_oom_sequents_consistent`.

## Source correspondence

Corresponds to `main.tex` (Section 4 and `\label{lst:mill}`):
- Eight MILL rules `(i)`, `(o)`, `(⊗)`, `(a)`, `(l)`, `(r)`, `(b)`, `(c)` and definitions of
  dual and par: `millLang`, `millBaseTheory`, `millTheory`.
- Modus ponens `(ev)` and internal composition: `millBase_models_modusPonens`,
  `millBase_models_internalComp`.
- Main theorem of Section 4 (all seven derived sequents): `mill_derived_sequents` and the
  individual entailment and refutation theorems.
- Out-of-memory sequents in Section 4 and Listing 3: `mill_oom_sequents_unprovable` and
  `mill_oom_sequents_consistent`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2309_13796

/-! ### MILL Signature, Syntax, and Semantic Helpers -/

/-- Function symbols for the first-order theory of MILL: constant `unit` (`I`), unary `dual`
(`⋆`), and binary `tensor` (`⊗`), `lollipop` (`⊸`), and `par` (`⅋`). -/
inductive MILLFunc : ℕ → Type
  /-- Multiplicative unit constant `I`. -/
  | unit : MILLFunc 0
  /-- Linear dual `(-)⋆`. -/
  | dual : MILLFunc 1
  /-- Multiplicative conjunction `⊗` (tensor). -/
  | tensor : MILLFunc 2
  /-- Linear implication `⊸` (lollipop). -/
  | lollipop : MILLFunc 2
  /-- Multiplicative disjunction `⅋` (par). -/
  | par : MILLFunc 2
  deriving DecidableEq

/-- Relation symbols for the first-order theory of MILL: binary entailment (`⊢`). -/
inductive MILLRel : ℕ → Type
  /-- Binary entailment relation `⊢`. -/
  | entails : MILLRel 2
  deriving DecidableEq

/-- First-order language of MILL from Section 4 / Listing 3. -/
def millLang : Language.{0, 0} where
  Functions := MILLFunc
  Relations := MILLRel

@[simp] lemma millLang_functions (n : ℕ) : millLang.Functions n = MILLFunc n := rfl
@[simp] lemma millLang_relations (n : ℕ) : millLang.Relations n = MILLRel n := rfl

/-- Constant term `I` in `millLang`. -/
def millUnitTerm {α : Type*} : millLang.Term α :=
  Constants.term (L := millLang) MILLFunc.unit

/-- Unary dual term `t⋆` in `millLang`. -/
def millDualTerm {α : Type*} (t : millLang.Term α) : millLang.Term α :=
  Functions.apply₁ (L := millLang) MILLFunc.dual t

/-- Binary tensor term `t₁ ⊗ t₂` in `millLang`. -/
def millTensorTerm {α : Type*} (t₁ t₂ : millLang.Term α) : millLang.Term α :=
  Functions.apply₂ (L := millLang) MILLFunc.tensor t₁ t₂

/-- Binary lollipop term `t₁ ⊸ t₂` in `millLang`. -/
def millLollipopTerm {α : Type*} (t₁ t₂ : millLang.Term α) : millLang.Term α :=
  Functions.apply₂ (L := millLang) MILLFunc.lollipop t₁ t₂

/-- Binary par term `t₁ ⅋ t₂` in `millLang`. -/
def millParTerm {α : Type*} (t₁ t₂ : millLang.Term α) : millLang.Term α :=
  Functions.apply₂ (L := millLang) MILLFunc.par t₁ t₂

/-- Atomic entailment formula `t₁ ⊢ t₂` in `millLang`. -/
def millEntailsFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : millLang.Term (α ⊕ Fin n)) : millLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := millLang) MILLRel.entails t₁ t₂

/-- Semantic multiplicative unit `I` in a `millLang`-structure. -/
def millUnit (M : Type*) [millLang.Structure M] : M :=
  Structure.funMap (L := millLang) MILLFunc.unit default

/-- Semantic dual `(-)⋆` in a `millLang`-structure. -/
def millDual {M : Type*} [millLang.Structure M] (x : M) : M :=
  Structure.funMap (L := millLang) MILLFunc.dual ![x]

/-- Semantic tensor `⊗` in a `millLang`-structure. -/
def millTensor {M : Type*} [millLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := millLang) MILLFunc.tensor ![x, y]

/-- Semantic lollipop `⊸` in a `millLang`-structure. -/
def millLollipop {M : Type*} [millLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := millLang) MILLFunc.lollipop ![x, y]

/-- Semantic par `⅋` in a `millLang`-structure. -/
def millPar {M : Type*} [millLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := millLang) MILLFunc.par ![x, y]

/-- Semantic entailment relation `⊢` in a `millLang`-structure. -/
def millEntails {M : Type*} [millLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := millLang) MILLRel.entails ![x, y]

@[simp]
lemma realize_millUnitTerm {α M : Type*} [millLang.Structure M] (v : α → M) :
    (millUnitTerm : millLang.Term α).realize v = millUnit M :=
  Term.realize_constants (L := millLang) (c := MILLFunc.unit) (v := v)

@[simp]
lemma realize_millDualTerm {α M : Type*} [millLang.Structure M]
    (v : α → M) (t : millLang.Term α) :
    (millDualTerm t).realize v = millDual (t.realize v) :=
  Term.realize_functions_apply₁ (L := millLang) (f := MILLFunc.dual)

@[simp]
lemma realize_millTensorTerm {α M : Type*} [millLang.Structure M]
    (v : α → M) (t₁ t₂ : millLang.Term α) :
    (millTensorTerm t₁ t₂).realize v = millTensor (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := millLang) (f := MILLFunc.tensor)

@[simp]
lemma realize_millLollipopTerm {α M : Type*} [millLang.Structure M]
    (v : α → M) (t₁ t₂ : millLang.Term α) :
    (millLollipopTerm t₁ t₂).realize v = millLollipop (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := millLang) (f := MILLFunc.lollipop)

@[simp]
lemma realize_millParTerm {α M : Type*} [millLang.Structure M]
    (v : α → M) (t₁ t₂ : millLang.Term α) :
    (millParTerm t₁ t₂).realize v = millPar (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := millLang) (f := MILLFunc.par)

@[simp]
lemma realize_millEntailsFormula {α M : Type*} [millLang.Structure M] {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t₁ t₂ : millLang.Term (α ⊕ Fin n)) :
    (millEntailsFormula t₁ t₂).Realize v xs ↔
      millEntails (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂ (L := millLang) (R := MILLRel.entails)

/-! ### MILL Axioms and Theories -/

/-- Identity rule `(i)`: `∀ x, x ⊢ x`. -/
def millRuleId : millLang.Sentence :=
  BoundedFormula.all <| millEntailsFormula (&0) (&0)

/-- Composition / transitivity rule `(o)`: `∀ x y z, (x ⊢ y ∧ y ⊢ z) → x ⊢ z`. -/
def millRuleComp : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    ((millEntailsFormula (&0) (&1)) ⊓ (millEntailsFormula (&1) (&2))).imp
      (millEntailsFormula (&0) (&2))

/-- Tensor monotonicity rule `(⊗)`:
`∀ w x y z, (w ⊢ x ∧ y ⊢ z) → (w ⊗ y ⊢ x ⊗ z)`. -/
def millRuleTensor : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    ((millEntailsFormula (&0) (&1)) ⊓ (millEntailsFormula (&2) (&3))).imp
      (millEntailsFormula (millTensorTerm (&0) (&2)) (millTensorTerm (&1) (&3)))

/-- Associativity rule `(a)`: `∀ w x y z, (w ⊢ (x ⊗ y) ⊗ z) ↔ (w ⊢ x ⊗ (y ⊗ z))`. -/
def millRuleAssoc : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (millEntailsFormula (&0) (millTensorTerm (millTensorTerm (&1) (&2)) (&3))).iff
      (millEntailsFormula (&0) (millTensorTerm (&1) (millTensorTerm (&2) (&3))))

/-- Left unit rule `(l)`: `∀ x y, (x ⊢ I ⊗ y) ↔ (x ⊢ y)`. -/
def millRuleUnitLeft : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (millEntailsFormula (&0) (millTensorTerm millUnitTerm (&1))).iff
      (millEntailsFormula (&0) (&1))

/-- Right unit rule `(r)`: `∀ x y, (x ⊢ y ⊗ I) ↔ (x ⊢ y)`. -/
def millRuleUnitRight : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (millEntailsFormula (&0) (millTensorTerm (&1) millUnitTerm)).iff
      (millEntailsFormula (&0) (&1))

/-- Braiding / symmetry rule `(b)`: `∀ w x y, (w ⊢ x ⊗ y) ↔ (w ⊢ y ⊗ x)`. -/
def millRuleSymm : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (millEntailsFormula (&0) (millTensorTerm (&1) (&2))).iff
      (millEntailsFormula (&0) (millTensorTerm (&2) (&1)))

/-- Currying / residuation rule `(c)`: `∀ x y z, (x ⊗ y ⊢ z) ↔ (y ⊢ x ⊸ z)`. -/
def millRuleCurry : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (millEntailsFormula (millTensorTerm (&0) (&1)) (&2)).iff
      (millEntailsFormula (&1) (millLollipopTerm (&0) (&2)))

/-- Definitional axiom for dual: `∀ x, x⋆ = x ⊸ I`. -/
def millDefDual : millLang.Sentence :=
  BoundedFormula.all <| (millDualTerm (&0)).bdEqual (millLollipopTerm (&0) millUnitTerm)

/-- Definitional axiom for par: `∀ x y, x ⅋ y = x⋆ ⊸ y`. -/
def millDefPar : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (millParTerm (&0) (&1)).bdEqual (millLollipopTerm (millDualTerm (&0)) (&1))

/-- Base MILL theory consisting of the eight rules `(i)`, `(o)`, `(⊗)`, `(a)`, `(l)`, `(r)`,
`(b)`, and `(c)`. -/
def millBaseTheory : millLang.Theory :=
  {millRuleId, millRuleComp, millRuleTensor, millRuleAssoc,
   millRuleUnitLeft, millRuleUnitRight, millRuleSymm, millRuleCurry}

/-- Definitional expansion of `millBaseTheory`. -/
lemma millBaseTheory_def :
    millBaseTheory =
      {millRuleId, millRuleComp, millRuleTensor, millRuleAssoc,
       millRuleUnitLeft, millRuleUnitRight, millRuleSymm, millRuleCurry} := rfl

/-- Full Section 4 MILL theory extending `millBaseTheory` with the definitions of dual and par. -/
def millTheory : millLang.Theory :=
  millBaseTheory ∪ {millDefDual, millDefPar}

/-- Definitional expansion of `millTheory`. -/
lemma millTheory_def : millTheory = millBaseTheory ∪ {millDefDual, millDefPar} := rfl

@[simp]
theorem realize_millRuleId (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleId ↔ ∀ x : M, millEntails x x := by
  simp [millRuleId, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleComp (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleComp ↔
      ∀ x y z : M, (millEntails x y ∧ millEntails y z) → millEntails x z := by
  simp [millRuleComp, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleTensor (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleTensor ↔
      ∀ w x y z : M, (millEntails w x ∧ millEntails y z) →
        millEntails (millTensor w y) (millTensor x z) := by
  simp [millRuleTensor, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleAssoc (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleAssoc ↔
      ∀ w x y z : M,
        millEntails w (millTensor (millTensor x y) z) ↔
          millEntails w (millTensor x (millTensor y z)) := by
  simp [millRuleAssoc, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleUnitLeft (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleUnitLeft ↔
      ∀ x y : M, millEntails x (millTensor (millUnit M) y) ↔ millEntails x y := by
  simp [millRuleUnitLeft, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleUnitRight (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleUnitRight ↔
      ∀ x y : M, millEntails x (millTensor y (millUnit M)) ↔ millEntails x y := by
  simp [millRuleUnitRight, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleSymm (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleSymm ↔
      ∀ w x y : M, millEntails w (millTensor x y) ↔ millEntails w (millTensor y x) := by
  simp [millRuleSymm, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRuleCurry (M : Type*) [millLang.Structure M] :
    M ⊨ millRuleCurry ↔
      ∀ x y z : M, millEntails (millTensor x y) z ↔ millEntails y (millLollipop x z) := by
  simp [millRuleCurry, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millDefDual (M : Type*) [millLang.Structure M] :
    M ⊨ millDefDual ↔ ∀ x : M, millDual x = millLollipop x (millUnit M) := by
  simp [millDefDual, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millDefPar (M : Type*) [millLang.Structure M] :
    M ⊨ millDefPar ↔ ∀ x y : M, millPar x y = millLollipop (millDual x) y := by
  simp [millDefPar, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Explicit characterization of models of `millBaseTheory`. -/
theorem model_millBaseTheory_iff (M : Type*) [millLang.Structure M] :
    M ⊨ millBaseTheory ↔
      (∀ x : M, millEntails x x) ∧
      (∀ x y z : M, (millEntails x y ∧ millEntails y z) → millEntails x z) ∧
      (∀ w x y z : M, (millEntails w x ∧ millEntails y z) →
        millEntails (millTensor w y) (millTensor x z)) ∧
      (∀ w x y z : M,
        millEntails w (millTensor (millTensor x y) z) ↔
          millEntails w (millTensor x (millTensor y z))) ∧
      (∀ x y : M, millEntails x (millTensor (millUnit M) y) ↔ millEntails x y) ∧
      (∀ x y : M, millEntails x (millTensor y (millUnit M)) ↔ millEntails x y) ∧
      (∀ w x y : M, millEntails w (millTensor x y) ↔ millEntails w (millTensor y x)) ∧
      (∀ x y z : M, millEntails (millTensor x y) z ↔ millEntails y (millLollipop x z)) := by
  rw [millBaseTheory_def, Theory.model_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (realize_millRuleId M).mp (h millRuleId (by simp))
    · exact (realize_millRuleComp M).mp (h millRuleComp (by simp))
    · exact (realize_millRuleTensor M).mp (h millRuleTensor (by simp))
    · exact (realize_millRuleAssoc M).mp (h millRuleAssoc (by simp))
    · exact (realize_millRuleUnitLeft M).mp (h millRuleUnitLeft (by simp))
    · exact (realize_millRuleUnitRight M).mp (h millRuleUnitRight (by simp))
    · exact (realize_millRuleSymm M).mp (h millRuleSymm (by simp))
    · exact (realize_millRuleCurry M).mp (h millRuleCurry (by simp))
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ φ hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (realize_millRuleId M).mpr h1
    · exact (realize_millRuleComp M).mpr h2
    · exact (realize_millRuleTensor M).mpr h3
    · exact (realize_millRuleAssoc M).mpr h4
    · exact (realize_millRuleUnitLeft M).mpr h5
    · exact (realize_millRuleUnitRight M).mpr h6
    · exact (realize_millRuleSymm M).mpr h7
    · exact (realize_millRuleCurry M).mpr h8

/-- Explicit characterization of models of `millTheory`. -/
theorem model_millTheory_iff (M : Type*) [millLang.Structure M] :
    M ⊨ millTheory ↔
      M ⊨ millBaseTheory ∧
      (∀ x : M, millDual x = millLollipop x (millUnit M)) ∧
      (∀ x y : M, millPar x y = millLollipop (millDual x) y) := by
  rw [millTheory_def, Theory.model_union_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Theory.model_iff]
  constructor
  · intro h
    exact ⟨(realize_millDefDual M).mp (h millDefDual (by simp)),
      (realize_millDefPar M).mp (h millDefPar (by simp))⟩
  · rintro ⟨hd, hp⟩ φ hφ
    rcases hφ with rfl | rfl
    · exact (realize_millDefDual M).mpr hd
    · exact (realize_millDefPar M).mpr hp

/-! ### Canonical Bridge to Commutative Residuated Lattices -/

/-- Every commutative residuated lattice `L` carries a canonical `millLang`-structure interpreting
`I = 1`, `⊗ = (*)`, `⊸ = (⇨)`, `x⋆ = x ⇨ 1`, `x ⅋ y = (x ⇨ 1) ⇨ y`, and `⊢ = (≤)`. -/
@[instance_reducible]
def millLangStructureOfCommResiduatedLattice (L : Type*) [CommResiduatedLattice L] :
    millLang.Structure L where
  funMap
    | .unit, _ => (1 : L)
    | .dual, v => v 0 ⇨ (1 : L)
    | .tensor, v => v 0 * v 1
    | .lollipop, v => v 0 ⇨ v 1
    | .par, v => (v 0 ⇨ (1 : L)) ⇨ v 1
  RelMap
    | .entails, v => v 0 ≤ v 1

/-- Every commutative residuated lattice models the full MILL theory `millTheory`. -/
theorem model_millTheory_of_commResiduatedLattice (L : Type*) [CommResiduatedLattice L] :
    let : millLang.Structure L := millLangStructureOfCommResiduatedLattice L
    L ⊨ millTheory := by
  let : millLang.Structure L := millLangStructureOfCommResiduatedLattice L
  rw [model_millTheory_iff, model_millBaseTheory_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x; exact le_rfl
  · intro x y z ⟨h1, h2⟩; exact le_trans h1 h2
  · intro w x y z ⟨h1, h2⟩; exact ResiduatedLattice.mul_mono h1 h2
  · intro w x y z; change w ≤ (x * y) * z ↔ w ≤ x * (y * z); rw [mul_assoc]
  · intro x y; change x ≤ 1 * y ↔ x ≤ y; rw [one_mul]
  · intro x y; change x ≤ y * 1 ↔ x ≤ y; rw [mul_one]
  · intro w x y; change w ≤ x * y ↔ w ≤ y * x; rw [mul_comm]
  · intro x y z; exact CommResiduatedLattice.mul_le_iff_le_himp
  · intro x; rfl
  · intro x y; rfl

/-- The two-element Boolean algebra `Bool` is a commutative residuated lattice with `1 = true`,
`(*) = (&&)`, and `(⇨) = fun x y ↦ !x || y`. -/
instance instCommResiduatedLatticeBool : CommResiduatedLattice Bool where
  mul x y := x && y
  one := true
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  himp x y := !x || y
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Consistency of `millTheory`, witnessed by the two-element Boolean residuated lattice. -/
theorem isSatisfiable_millTheory : millTheory.IsSatisfiable := by
  let : millLang.Structure Bool := millLangStructureOfCommResiduatedLattice Bool
  have : Bool ⊨ millTheory := model_millTheory_of_commResiduatedLattice Bool
  exact Theory.Model.isSatisfiable Bool

/-! ### Derived Sequents of MILL (Section 4) -/

/-- Modus ponens `(ev)`: `∀ x y, x ⊗ (x ⊸ y) ⊢ y`. -/
def millModusPonens : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula (millTensorTerm (&0) (millLollipopTerm (&0) (&1))) (&1)

/-- Internal composition: `∀ x y z, (x ⊸ y) ⊗ (y ⊸ z) ⊢ (x ⊸ z)`. -/
def millInternalComp : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula
      (millTensorTerm (millLollipopTerm (&0) (&1)) (millLollipopTerm (&1) (&2)))
      (millLollipopTerm (&0) (&2))

/-- Double-dual introduction: `∀ x, x ⊢ x⋆⋆`. -/
def millDoubleDualIntro : millLang.Sentence :=
  BoundedFormula.all <| millEntailsFormula (&0) (millDualTerm (millDualTerm (&0)))

/-- Par-lollipop entailment: `∀ x y, x⋆ ⅋ y ⊢ x ⊸ y`. -/
def millDualParToLollipop : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula (millParTerm (millDualTerm (&0)) (&1)) (millLollipopTerm (&0) (&1))

/-- De Morgan half for par and tensor: `∀ x y, x ⅋ y ⊢ (x⋆ ⊗ y⋆)⋆`. -/
def millParToDualTensor : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula (millParTerm (&0) (&1))
      (millDualTerm (millTensorTerm (millDualTerm (&0)) (millDualTerm (&1))))

/-- Right par unit introduction: `∀ x, x ⊢ x ⅋ I`. -/
def millRightParUnitIntro : millLang.Sentence :=
  BoundedFormula.all <| millEntailsFormula (&0) (millParTerm (&0) millUnitTerm)

/-- Left half of unit self-duality: `I⋆ ⊢ I`. -/
def millDualUnitLeft : millLang.Sentence :=
  millEntailsFormula (millDualTerm millUnitTerm) millUnitTerm

/-- Right half of unit self-duality: `I ⊢ I⋆`. -/
def millDualUnitRight : millLang.Sentence :=
  millEntailsFormula millUnitTerm (millDualTerm millUnitTerm)

/-- Bidirectional unit self-duality `I⋆ ⊣⊢ I` expressed as `(I⋆ ⊢ I) ∧ (I ⊢ I⋆)`. -/
def millUnitSelfDual : millLang.Sentence :=
  millDualUnitLeft ⊓ millDualUnitRight

@[simp]
theorem realize_millModusPonens (M : Type*) [millLang.Structure M] :
    M ⊨ millModusPonens ↔
      ∀ x y : M, millEntails (millTensor x (millLollipop x y)) y := by
  simp [millModusPonens, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millInternalComp (M : Type*) [millLang.Structure M] :
    M ⊨ millInternalComp ↔
      ∀ x y z : M,
        millEntails (millTensor (millLollipop x y) (millLollipop y z)) (millLollipop x z) := by
  simp [millInternalComp, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millDoubleDualIntro (M : Type*) [millLang.Structure M] :
    M ⊨ millDoubleDualIntro ↔ ∀ x : M, millEntails x (millDual (millDual x)) := by
  simp [millDoubleDualIntro, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millDualParToLollipop (M : Type*) [millLang.Structure M] :
    M ⊨ millDualParToLollipop ↔
      ∀ x y : M, millEntails (millPar (millDual x) y) (millLollipop x y) := by
  simp [millDualParToLollipop, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millParToDualTensor (M : Type*) [millLang.Structure M] :
    M ⊨ millParToDualTensor ↔
      ∀ x y : M,
        millEntails (millPar x y) (millDual (millTensor (millDual x) (millDual y))) := by
  simp [millParToDualTensor, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRightParUnitIntro (M : Type*) [millLang.Structure M] :
    M ⊨ millRightParUnitIntro ↔ ∀ x : M, millEntails x (millPar x (millUnit M)) := by
  simp [millRightParUnitIntro, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millDualUnitLeft (M : Type*) [millLang.Structure M] :
    M ⊨ millDualUnitLeft ↔ millEntails (millDual (millUnit M)) (millUnit M) := by
  simp [millDualUnitLeft, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_millDualUnitRight (M : Type*) [millLang.Structure M] :
    M ⊨ millDualUnitRight ↔ millEntails (millUnit M) (millDual (millUnit M)) := by
  simp [millDualUnitRight, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_millUnitSelfDual (M : Type*) [millLang.Structure M] :
    M ⊨ millUnitSelfDual ↔
      millEntails (millDual (millUnit M)) (millUnit M) ∧
        millEntails (millUnit M) (millDual (millUnit M)) := by
  simp [millUnitSelfDual, millDualUnitLeft, millDualUnitRight, Sentence.Realize, Formula.Realize]

/-! ### Proofs of the Seven Derived Sequents in `millBaseTheory` and `millTheory` -/

private lemma mill_mp_in_model {M : Type*} [millLang.Structure M] [hM : M ⊨ millBaseTheory]
    (x y : M) : millEntails (millTensor x (millLollipop x y)) y := by
  obtain ⟨hid, _, _, _, _, _, _, hcurry⟩ := (model_millBaseTheory_iff M).mp hM
  exact (hcurry x (millLollipop x y) y).mpr (hid (millLollipop x y))

/-- Modus ponens `(ev)` is entailed by the base MILL theory `millBaseTheory`. -/
theorem millBase_models_modusPonens : millBaseTheory ⊨ᵇ millModusPonens := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_millModusPonens]
  intro x y
  exact mill_mp_in_model x y

/-- Modus ponens `(ev)` is entailed by `millTheory`. -/
theorem mill_models_modusPonens : millTheory ⊨ᵇ millModusPonens := by
  rw [Theory.models_sentence_iff]
  intro M
  have : (M : Type) ⊨ millBaseTheory := Theory.Model.mono M.is_model Set.subset_union_left
  exact millBase_models_modusPonens.realize_sentence M

/-- Internal composition is entailed by the base MILL theory `millBaseTheory`. -/
theorem millBase_models_internalComp : millBaseTheory ⊨ᵇ millInternalComp := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hid, hcomp, htensor, hassoc, _, _, _, hcurry⟩ :=
    (model_millBaseTheory_iff M).mp M.is_model
  rw [realize_millInternalComp]
  intro x y z
  rw [← hcurry]
  have h1 :
      millEntails (millTensor x (millTensor (millLollipop x y) (millLollipop y z)))
        (millTensor (millTensor x (millLollipop x y)) (millLollipop y z)) :=
    (hassoc _ x (millLollipop x y) (millLollipop y z)).mpr (hid _)
  have h2 :
      millEntails (millTensor (millTensor x (millLollipop x y)) (millLollipop y z))
        (millTensor y (millLollipop y z)) :=
    htensor _ y _ _ ⟨mill_mp_in_model x y, hid (millLollipop y z)⟩
  exact hcomp _ _ z ⟨hcomp _ _ _ ⟨h1, h2⟩, mill_mp_in_model y z⟩

/-- Internal composition is entailed by `millTheory`. -/
theorem mill_models_internalComp : millTheory ⊨ᵇ millInternalComp := by
  rw [Theory.models_sentence_iff]
  intro M
  have : (M : Type) ⊨ millBaseTheory := Theory.Model.mono M.is_model Set.subset_union_left
  exact millBase_models_internalComp.realize_sentence M

/-- Double-dual introduction `x ⊢ x⋆⋆` is entailed by `millTheory`. -/
theorem mill_models_doubleDualIntro : millTheory ⊨ᵇ millDoubleDualIntro := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hBase, hDual, _⟩ := (model_millTheory_iff M).mp M.is_model
  have : (M : Type) ⊨ millBaseTheory := hBase
  obtain ⟨hid, hcomp, _, _, _, _, hsymm, hcurry⟩ := (model_millBaseTheory_iff M).mp hBase
  rw [realize_millDoubleDualIntro]
  intro x
  rw [hDual (millDual x), ← hcurry]
  have hswap : millEntails (millTensor (millDual x) x) (millTensor x (millDual x)) :=
    (hsymm _ _ _).mpr (hid _)
  have hmp : millEntails (millTensor x (millDual x)) (millUnit M) := by
    rw [hDual x]
    exact mill_mp_in_model x (millUnit M)
  exact hcomp _ _ _ ⟨hswap, hmp⟩

/-- `x⋆ ⅋ y ⊢ x ⊸ y` is entailed by `millTheory`. -/
theorem mill_models_dualParToLollipop : millTheory ⊨ᵇ millDualParToLollipop := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hBase, _, hPar⟩ := (model_millTheory_iff M).mp M.is_model
  have : (M : Type) ⊨ millBaseTheory := hBase
  obtain ⟨hid, hcomp, htensor, _, _, _, _, hcurry⟩ := (model_millBaseTheory_iff M).mp hBase
  have hdd : ∀ x : M, millEntails x (millDual (millDual x)) :=
    (realize_millDoubleDualIntro M).mp (mill_models_doubleDualIntro.realize_sentence M)
  rw [realize_millDualParToLollipop]
  intro x y
  rw [hPar (millDual x) y, ← hcurry]
  have h1 :
      millEntails (millTensor x (millLollipop (millDual (millDual x)) y))
        (millTensor (millDual (millDual x)) (millLollipop (millDual (millDual x)) y)) :=
    htensor _ _ _ _ ⟨hdd x, hid _⟩
  exact hcomp _ _ _ ⟨h1, mill_mp_in_model (millDual (millDual x)) y⟩

/-- `x ⅋ y ⊢ (x⋆ ⊗ y⋆)⋆` is entailed by `millTheory`. -/
theorem mill_models_parToDualTensor : millTheory ⊨ᵇ millParToDualTensor := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hBase, hDual, hPar⟩ := (model_millTheory_iff M).mp M.is_model
  have : (M : Type) ⊨ millBaseTheory := hBase
  obtain ⟨hid, hcomp, htensor, hassoc, _, _, hsymm, hcurry⟩ :=
    (model_millBaseTheory_iff M).mp hBase
  rw [realize_millParToDualTensor]
  intro x y
  rw [hPar x y, hDual (millTensor (millDual x) (millDual y)), ← hcurry]
  have hswap1 :
      millEntails (millTensor (millTensor (millDual x) (millDual y)) (millLollipop (millDual x) y))
        (millTensor (millTensor (millDual y) (millDual x)) (millLollipop (millDual x) y)) :=
    htensor _ _ _ _ ⟨(hsymm _ _ _).mpr (hid _), hid _⟩
  have hassoc1 :
      millEntails (millTensor (millTensor (millDual y) (millDual x)) (millLollipop (millDual x) y))
        (millTensor (millDual y) (millTensor (millDual x) (millLollipop (millDual x) y))) :=
    (hassoc _ _ _ _).mp (hid _)
  have hmp1 :
      millEntails
        (millTensor (millDual y) (millTensor (millDual x) (millLollipop (millDual x) y)))
        (millTensor (millDual y) y) :=
    htensor _ _ _ _ ⟨hid _, mill_mp_in_model (millDual x) y⟩
  have hswap2 : millEntails (millTensor (millDual y) y) (millTensor y (millDual y)) :=
    (hsymm _ _ _).mpr (hid _)
  have hmp2 : millEntails (millTensor y (millDual y)) (millUnit M) := by
    rw [hDual y]
    exact mill_mp_in_model y (millUnit M)
  exact hcomp _ _ _ ⟨hswap1, hcomp _ _ _ ⟨hassoc1, hcomp _ _ _ ⟨hmp1, hcomp _ _ _ ⟨hswap2, hmp2⟩⟩⟩⟩

/-- `x ⊢ x ⅋ I` is entailed by `millTheory`. -/
theorem mill_models_rightParUnitIntro : millTheory ⊨ᵇ millRightParUnitIntro := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨_, hDual, hPar⟩ := (model_millTheory_iff M).mp M.is_model
  have hdd : ∀ x : M, millEntails x (millDual (millDual x)) :=
    (realize_millDoubleDualIntro M).mp (mill_models_doubleDualIntro.realize_sentence M)
  rw [realize_millRightParUnitIntro]
  intro x
  rw [hPar x (millUnit M), ← hDual (millDual x)]
  exact hdd x

/-- `I⋆ ⊢ I` is entailed by `millTheory`. -/
theorem mill_models_dualUnitLeft : millTheory ⊨ᵇ millDualUnitLeft := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hBase, hDual, _⟩ := (model_millTheory_iff M).mp M.is_model
  have : (M : Type) ⊨ millBaseTheory := hBase
  obtain ⟨hid, hcomp, _, _, hunitL, _, _, _⟩ := (model_millBaseTheory_iff M).mp hBase
  rw [realize_millDualUnitLeft, hDual (millUnit M)]
  have h1 :
      millEntails (millLollipop (millUnit M) (millUnit M))
        (millTensor (millUnit M) (millLollipop (millUnit M) (millUnit M))) :=
    (hunitL _ _).mpr (hid _)
  exact hcomp _ _ _ ⟨h1, mill_mp_in_model (millUnit M) (millUnit M)⟩

/-- `I ⊢ I⋆` is entailed by `millTheory`. -/
theorem mill_models_dualUnitRight : millTheory ⊨ᵇ millDualUnitRight := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hBase, hDual, _⟩ := (model_millTheory_iff M).mp M.is_model
  obtain ⟨hid, _, _, _, hunitL, _, _, hcurry⟩ := (model_millBaseTheory_iff M).mp hBase
  rw [realize_millDualUnitRight, hDual (millUnit M), ← hcurry]
  have h1 : millEntails (millTensor (millUnit M) (millUnit M)) (millUnit M) :=
    (hunitL (millTensor (millUnit M) (millUnit M)) (millUnit M)).mp (hid _)
  exact h1

/-- Unit self-duality `I⋆ ⊣⊢ I` is entailed by `millTheory`. -/
theorem mill_models_unitSelfDual : millTheory ⊨ᵇ millUnitSelfDual := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [realize_millUnitSelfDual]
  exact ⟨(realize_millDualUnitLeft M).mp (mill_models_dualUnitLeft.realize_sentence M),
    (realize_millDualUnitRight M).mp (mill_models_dualUnitRight.realize_sentence M)⟩

/-- Combined statement of all seven derived MILL sequents in Section 4. -/
theorem mill_derived_sequents :
    (millTheory ⊨ᵇ millModusPonens) ∧
    (millTheory ⊨ᵇ millInternalComp) ∧
    (millTheory ⊨ᵇ millDoubleDualIntro) ∧
    (millTheory ⊨ᵇ millDualParToLollipop) ∧
    (millTheory ⊨ᵇ millParToDualTensor) ∧
    (millTheory ⊨ᵇ millRightParUnitIntro) ∧
    (millTheory ⊨ᵇ millUnitSelfDual) :=
  ⟨mill_models_modusPonens, mill_models_internalComp, mill_models_doubleDualIntro,
   mill_models_dualParToLollipop, mill_models_parToDualTensor, mill_models_rightParUnitIntro,
   mill_models_unitSelfDual⟩

/-- Combined refutation (`unsat`) forms for all seven derived MILL sequents. -/
theorem not_isSatisfiable_mill_union_not_derived :
    ¬(millTheory ∪ {millModusPonens.not}).IsSatisfiable ∧
    ¬(millTheory ∪ {millInternalComp.not}).IsSatisfiable ∧
    ¬(millTheory ∪ {millDoubleDualIntro.not}).IsSatisfiable ∧
    ¬(millTheory ∪ {millDualParToLollipop.not}).IsSatisfiable ∧
    ¬(millTheory ∪ {millParToDualTensor.not}).IsSatisfiable ∧
    ¬(millTheory ∪ {millRightParUnitIntro.not}).IsSatisfiable ∧
    ¬(millTheory ∪ {millUnitSelfDual.not}).IsSatisfiable := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_modusPonens
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_internalComp
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_doubleDualIntro
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_dualParToLollipop
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_parToDualTensor
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_rightParUnitIntro
  · exact (semanticallyModels_iff_not_isSatisfiable_union_not _ _).mp mill_models_unitSelfDual

/-! ### Independence of the Six Out-of-Memory Sequents (Section 4 and Listing 3) -/

/-- Double-dual elimination: `∀ x, x⋆⋆ ⊢ x`. -/
def millDoubleDualElim : millLang.Sentence :=
  BoundedFormula.all <| millEntailsFormula (millDualTerm (millDualTerm (&0))) (&0)

/-- Converse par-lollipop entailment: `∀ x y, x ⊸ y ⊢ x⋆ ⅋ y`. -/
def millLollipopToDualPar : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula (millLollipopTerm (&0) (&1)) (millParTerm (millDualTerm (&0)) (&1))

/-- Converse De Morgan half: `∀ x y, (x⋆ ⊗ y⋆)⋆ ⊢ x ⅋ y`. -/
def millDualTensorToPar : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula
      (millDualTerm (millTensorTerm (millDualTerm (&0)) (millDualTerm (&1))))
      (millParTerm (&0) (&1))

/-- Right par unit elimination: `∀ x, x ⅋ I ⊢ x`. -/
def millRightParUnitElim : millLang.Sentence :=
  BoundedFormula.all <| millEntailsFormula (millParTerm (&0) millUnitTerm) (&0)

/-- Left par-tensor distributivity from Listing 3:
`∀ x y z, (x ⊗ y) ⅋ z ⊢ (x ⅋ z) ⊗ (y ⅋ z)`. -/
def millParTensorDistribLeft : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula
      (millParTerm (millTensorTerm (&0) (&1)) (&2))
      (millTensorTerm (millParTerm (&0) (&2)) (millParTerm (&1) (&2)))

/-- Right par-tensor distributivity from Listing 3:
`∀ x y z, (x ⅋ z) ⊗ (y ⅋ z) ⊢ (x ⊗ y) ⅋ z`. -/
def millParTensorDistribRight : millLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    millEntailsFormula
      (millTensorTerm (millParTerm (&0) (&2)) (millParTerm (&1) (&2)))
      (millParTerm (millTensorTerm (&0) (&1)) (&2))

@[simp]
theorem realize_millDoubleDualElim (M : Type*) [millLang.Structure M] :
    M ⊨ millDoubleDualElim ↔ ∀ x : M, millEntails (millDual (millDual x)) x := by
  simp [millDoubleDualElim, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millLollipopToDualPar (M : Type*) [millLang.Structure M] :
    M ⊨ millLollipopToDualPar ↔
      ∀ x y : M, millEntails (millLollipop x y) (millPar (millDual x) y) := by
  simp [millLollipopToDualPar, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millDualTensorToPar (M : Type*) [millLang.Structure M] :
    M ⊨ millDualTensorToPar ↔
      ∀ x y : M,
        millEntails (millDual (millTensor (millDual x) (millDual y))) (millPar x y) := by
  simp [millDualTensorToPar, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millRightParUnitElim (M : Type*) [millLang.Structure M] :
    M ⊨ millRightParUnitElim ↔ ∀ x : M, millEntails (millPar x (millUnit M)) x := by
  simp [millRightParUnitElim, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millParTensorDistribLeft (M : Type*) [millLang.Structure M] :
    M ⊨ millParTensorDistribLeft ↔
      ∀ x y z : M,
        millEntails (millPar (millTensor x y) z) (millTensor (millPar x z) (millPar y z)) := by
  simp [millParTensorDistribLeft, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_millParTensorDistribRight (M : Type*) [millLang.Structure M] :
    M ⊨ millParTensorDistribRight ↔
      ∀ x y z : M,
        millEntails (millTensor (millPar x z) (millPar y z)) (millPar (millTensor x y) z) := by
  simp [millParTensorDistribRight, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- `X⋆⋆ ⊢ X` is not entailed by `millTheory`, refuted in the two-element Boolean model
(`true ⊬ false`). -/
theorem not_mill_models_doubleDualElim : ¬(millTheory ⊨ᵇ millDoubleDualElim) := by
  intro h
  let : millLang.Structure Bool := millLangStructureOfCommResiduatedLattice Bool
  have : Bool ⊨ millTheory := model_millTheory_of_commResiduatedLattice Bool
  have hFalse : (true : Bool) ≤ false :=
    (realize_millDoubleDualElim Bool).mp (h.realize_sentence Bool) false
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hFalse)

/-- `X ⊸ Y ⊢ X⋆ ⅋ Y` is not entailed by `millTheory`, refuted in the two-element Boolean model. -/
theorem not_mill_models_lollipopToDualPar : ¬(millTheory ⊨ᵇ millLollipopToDualPar) := by
  intro h
  let : millLang.Structure Bool := millLangStructureOfCommResiduatedLattice Bool
  have : Bool ⊨ millTheory := model_millTheory_of_commResiduatedLattice Bool
  have hFalse : (true : Bool) ≤ false :=
    (realize_millLollipopToDualPar Bool).mp (h.realize_sentence Bool) false false
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hFalse)

/-- `(X⋆ ⊗ Y⋆)⋆ ⊢ X ⅋ Y` is not entailed by `millTheory`, refuted in the two-element Boolean
model. -/
theorem not_mill_models_dualTensorToPar : ¬(millTheory ⊨ᵇ millDualTensorToPar) := by
  intro h
  let : millLang.Structure Bool := millLangStructureOfCommResiduatedLattice Bool
  have : Bool ⊨ millTheory := model_millTheory_of_commResiduatedLattice Bool
  have hFalse : (true : Bool) ≤ false :=
    (realize_millDualTensorToPar Bool).mp (h.realize_sentence Bool) false false
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hFalse)

/-- `X ⅋ I ⊢ X` is not entailed by `millTheory`, refuted in the two-element Boolean model. -/
theorem not_mill_models_rightParUnitElim : ¬(millTheory ⊨ᵇ millRightParUnitElim) := by
  intro h
  let : millLang.Structure Bool := millLangStructureOfCommResiduatedLattice Bool
  have : Bool ⊨ millTheory := model_millTheory_of_commResiduatedLattice Bool
  have hFalse : (true : Bool) ≤ false :=
    (realize_millRightParUnitElim Bool).mp (h.realize_sentence Bool) false
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hFalse)

/-- `(X ⊗ Y) ⅋ Z ⊢ (X ⅋ Z) ⊗ (Y ⅋ Z)` is not entailed by `millTheory`, refuted in
`Multiplicative ℤ` at `(0, 0, -1)`. -/
theorem not_mill_models_parTensorDistribLeft : ¬(millTheory ⊨ᵇ millParTensorDistribLeft) := by
  intro h
  let : millLang.Structure (Multiplicative ℤ) :=
    millLangStructureOfCommResiduatedLattice (Multiplicative ℤ)
  have : (Multiplicative ℤ) ⊨ millTheory :=
    model_millTheory_of_commResiduatedLattice (Multiplicative ℤ)
  have hInst :
      ((Multiplicative.ofAdd (0 : ℤ) * Multiplicative.ofAdd (0 : ℤ)) ⇨ 1) ⇨
          Multiplicative.ofAdd (-1 : ℤ) ≤
        ((Multiplicative.ofAdd (0 : ℤ) ⇨ 1) ⇨ Multiplicative.ofAdd (-1 : ℤ)) *
          ((Multiplicative.ofAdd (0 : ℤ) ⇨ 1) ⇨ Multiplicative.ofAdd (-1 : ℤ)) :=
    (realize_millParTensorDistribLeft (Multiplicative ℤ)).mp (h.realize_sentence (Multiplicative ℤ))
      (Multiplicative.ofAdd (0 : ℤ))
      (Multiplicative.ofAdd (0 : ℤ))
      (Multiplicative.ofAdd (-1 : ℤ))
  have hOne : Multiplicative.ofAdd (1 : ℤ) ≤ (1 : Multiplicative ℤ) := by
    simpa [Multiplicative.himp_int_def] using hInst
  have hInt : (1 : ℤ) ≤ 0 := hOne
  omega

/-- `(X ⅋ Z) ⊗ (Y ⅋ Z) ⊢ (X ⊗ Y) ⅋ Z` is not entailed by `millTheory`, refuted in
`Multiplicative ℤ` at `(0, 0, 1)`. -/
theorem not_mill_models_parTensorDistribRight : ¬(millTheory ⊨ᵇ millParTensorDistribRight) := by
  intro h
  let : millLang.Structure (Multiplicative ℤ) :=
    millLangStructureOfCommResiduatedLattice (Multiplicative ℤ)
  have : (Multiplicative ℤ) ⊨ millTheory :=
    model_millTheory_of_commResiduatedLattice (Multiplicative ℤ)
  have hInst :
      ((Multiplicative.ofAdd (0 : ℤ) ⇨ 1) ⇨ Multiplicative.ofAdd (1 : ℤ)) *
          ((Multiplicative.ofAdd (0 : ℤ) ⇨ 1) ⇨ Multiplicative.ofAdd (1 : ℤ)) ≤
        ((Multiplicative.ofAdd (0 : ℤ) * Multiplicative.ofAdd (0 : ℤ)) ⇨ 1) ⇨
          Multiplicative.ofAdd (1 : ℤ) :=
    (realize_millParTensorDistribRight (Multiplicative ℤ)).mp
      (h.realize_sentence (Multiplicative ℤ))
      (Multiplicative.ofAdd (0 : ℤ))
      (Multiplicative.ofAdd (0 : ℤ))
      (Multiplicative.ofAdd (1 : ℤ))
  have hOne : Multiplicative.ofAdd (1 : ℤ) ≤ (1 : Multiplicative ℤ) := by
    simpa [Multiplicative.himp_int_def] using hInst
  have hInt : (1 : ℤ) ≤ 0 := hOne
  omega

/-- All six sequents on which Z3 ran out of memory in Section 4 and Listing 3 are unprovable in
`millTheory`. -/
theorem mill_oom_sequents_unprovable :
    ¬(millTheory ⊨ᵇ millDoubleDualElim) ∧
    ¬(millTheory ⊨ᵇ millLollipopToDualPar) ∧
    ¬(millTheory ⊨ᵇ millDualTensorToPar) ∧
    ¬(millTheory ⊨ᵇ millRightParUnitElim) ∧
    ¬(millTheory ⊨ᵇ millParTensorDistribLeft) ∧
    ¬(millTheory ⊨ᵇ millParTensorDistribRight) :=
  ⟨not_mill_models_doubleDualElim, not_mill_models_lollipopToDualPar,
   not_mill_models_dualTensorToPar, not_mill_models_rightParUnitElim,
   not_mill_models_parTensorDistribLeft, not_mill_models_parTensorDistribRight⟩

/-- All four Section 4 out-of-memory sequents hold simultaneously in the `Multiplicative ℤ` model
of `millTheory`, and both Listing 3 distributivity sequents hold in the `Bool` model of
`millTheory`; hence all six sequents are consistent with (and independent of) `millTheory`. -/
theorem mill_oom_sequents_consistent :
    (millTheory ∪ {millDoubleDualElim, millLollipopToDualPar,
      millDualTensorToPar, millRightParUnitElim}).IsSatisfiable ∧
    (millTheory ∪ {millParTensorDistribLeft, millParTensorDistribRight}).IsSatisfiable := by
  constructor
  · let : millLang.Structure (Multiplicative ℤ) :=
      millLangStructureOfCommResiduatedLattice (Multiplicative ℤ)
    have hBase : (Multiplicative ℤ) ⊨ millTheory :=
      model_millTheory_of_commResiduatedLattice (Multiplicative ℤ)
    have hExtra :
        (Multiplicative ℤ) ⊨ ({millDoubleDualElim, millLollipopToDualPar,
          millDualTensorToPar, millRightParUnitElim} : millLang.Theory) := by
      rw [Theory.model_iff]
      intro φ hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · rw [realize_millDoubleDualElim]
        intro x
        change ((x ⇨ (1 : Multiplicative ℤ)) ⇨ 1) ≤ x
        simp [Multiplicative.himp_int_def]
      · rw [realize_millLollipopToDualPar]
        intro x y
        change x ⇨ y ≤ ((x ⇨ (1 : Multiplicative ℤ)) ⇨ 1) ⇨ y
        simp [Multiplicative.himp_int_def]
      · rw [realize_millDualTensorToPar]
        intro x y
        change ((x ⇨ (1 : Multiplicative ℤ)) * (y ⇨ 1)) ⇨ 1 ≤ (x ⇨ 1) ⇨ y
        simp [Multiplicative.himp_int_def, mul_comm]
      · rw [realize_millRightParUnitElim]
        intro x
        change (x ⇨ (1 : Multiplicative ℤ)) ⇨ 1 ≤ x
        simp [Multiplicative.himp_int_def]
    have : (Multiplicative ℤ) ⊨
        (millTheory ∪ {millDoubleDualElim, millLollipopToDualPar,
          millDualTensorToPar, millRightParUnitElim}) :=
      Theory.Model.union hBase hExtra
    exact Theory.Model.isSatisfiable (Multiplicative ℤ)
  · let : millLang.Structure Bool := millLangStructureOfCommResiduatedLattice Bool
    have hBase : Bool ⊨ millTheory := model_millTheory_of_commResiduatedLattice Bool
    have hExtra :
        Bool ⊨ ({millParTensorDistribLeft, millParTensorDistribRight} : millLang.Theory) := by
      rw [Theory.model_iff]
      intro φ hφ
      rcases hφ with rfl | rfl
      · rw [realize_millParTensorDistribLeft]
        intro x y z
        change (((!(x && y) || true) == false) || z) ≤
          ((((!x || true) == false) || z) && (((!y || true) == false) || z))
        cases x <;> cases y <;> cases z <;> decide
      · rw [realize_millParTensorDistribRight]
        intro x y z
        change ((((!x || true) == false) || z) && (((!y || true) == false) || z)) ≤
          (((!(x && y) || true) == false) || z)
        cases x <;> cases y <;> cases z <;> decide
    have : Bool ⊨ (millTheory ∪ {millParTensorDistribLeft, millParTensorDistribRight}) :=
      Theory.Model.union hBase hExtra
    exact Theory.Model.isSatisfiable Bool

end Papers.arxiv_2309_13796
