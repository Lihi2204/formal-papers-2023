module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alen Docef, Radu Negulescu, and Mihai Prunescu, "Using Z3 to Verify Inferences in Fragments of
Linear Logic", EPTCS 389 (2023), pp. 11-25, doi:10.4204/EPTCS.389.2, arXiv:2309.13796,
https://arxiv.org/abs/2309.13796. Original paper copyright (c) 2023 A. Docef, R. Negulescu &
M. Prunescu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.ModelTheory.Satisfiability
public import Papers.arxiv_2309_13796.GenericTemplate

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# First-Order Theory of MLL+Mix and Its Extensions

Formalization of Section 3 and Listing 2 (`MLL+Mix`, `MLL+Mix+C`, and the empty-sequent extension
`MLL+Mix+(∅)`) of Docef, Negulescu, and Prunescu (*Using Z3 to Verify Inferences in Fragments of
Linear Logic*, EPTCS 389, 2023, `arXiv:2309.13796`).

## Main declarations

- Signature and theory of MLL+Mix: `Papers.arxiv_2309_13796.MLLMixFunc`,
  `Papers.arxiv_2309_13796.MLLMixRel`, `Papers.arxiv_2309_13796.mllMixLang`,
  `Papers.arxiv_2309_13796.mllMixTheory`, `Papers.arxiv_2309_13796.model_mllMixTheory_iff`.
- Consistency and countermodel separation on `Fin 3`:
  `Papers.arxiv_2309_13796.MLLMixSepCarrier`, `Papers.arxiv_2309_13796.isSatisfiable_mllMixTheory`.
- Derived and unprovable sequents of MLL+Mix:
  `Papers.arxiv_2309_13796.mllMix1`, `Papers.arxiv_2309_13796.mllMix2`,
  `Papers.arxiv_2309_13796.mllMix3`, `Papers.arxiv_2309_13796.mllOneEqBot`,
  `Papers.arxiv_2309_13796.mllDualBotParOne`, `Papers.arxiv_2309_13796.mllProvBot`,
  `Papers.arxiv_2309_13796.mllMix_models_mix1`, `Papers.arxiv_2309_13796.mllMix_models_mix2`,
  `mllMix_models_mix3`, `not_mllMix_models_oneEqBot`,
  `Papers.arxiv_2309_13796.not_mllMix_models_dualBotParOne`,
  `Papers.arxiv_2309_13796.not_mllMix_models_provBot`,
  `Papers.arxiv_2309_13796.mllMix_provability_classification`.
- Contraction extension `MLL+Mix+C`: `Papers.arxiv_2309_13796.mllRuleContraction`,
  `Papers.arxiv_2309_13796.mllMixCTheory`, `Papers.arxiv_2309_13796.isSatisfiable_mllMixCTheory`,
  `Papers.arxiv_2309_13796.mllMixC_models_provBot`,
  `Papers.arxiv_2309_13796.not_isSatisfiable_mllMixC_union_not_provBot`,
  `Papers.arxiv_2309_13796.mllMixC_strictly_stronger_than_mllMix`.
- Empty-sequent extension `MLL+Mix+(∅)`: `Papers.arxiv_2309_13796.MLLMixEmptyFunc`,
  `Papers.arxiv_2309_13796.mllMixEmptyLang`, `Papers.arxiv_2309_13796.mllMixEmptyTheory`,
  `Papers.arxiv_2309_13796.isSatisfiable_mllMixEmptyTheory`,
  `Papers.arxiv_2309_13796.mllMixEmpty_models_provBot`.

## Source correspondence

Corresponds to `main.tex` (Section 3 and `\label{lst:mllmix}`):
- MLL+Mix signature, axioms, and consistency: `mllMixLang`, `mllMixTheory`,
  `isSatisfiable_mllMixTheory`.
- First theorem of Section 3 (provability of `(mix1)`, `(mix2)`, `(mix3)` and unprovability of
  `1 = ⊥`, `⊢ ⊥⋆ ⅋ 1`, `⊢ ⊥`): `mllMix_models_mix1`, `mllMix_models_mix2`, `mllMix_models_mix3`,
  `not_mllMix_models_oneEqBot`, `not_mllMix_models_dualBotParOne`, `not_mllMix_models_provBot`,
  `mllMix_provability_classification`.
- Second theorem of Section 3 (consistency of MLL+Mix+C, derivation of `⊢ ⊥`, and strict
  strengthening): `mllMixCTheory`, `isSatisfiable_mllMixCTheory`, `mllMixC_models_provBot`,
  `mllMixC_strictly_stronger_than_mllMix`.
- Empty-sequent extension MLL+Mix+(∅) (end of Section 3): `mllMixEmptyLang`, `mllMixEmptyTheory`,
  `isSatisfiable_mllMixEmptyTheory`, `mllMixEmpty_models_provBot`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2309_13796

/-! ### MLL+Mix Signature, Syntax, and Semantic Helpers -/

/-- Function symbols for the first-order theory of MLL+Mix: constants `bot` and `one`, unary `dual`,
and binary `comma`, `par`, and `tensor`. -/
inductive MLLMixFunc : ℕ → Type
  /-- Falsum constant `⊥`. -/
  | bot : MLLMixFunc 0
  /-- Multiplicative truth constant `1`. -/
  | one : MLLMixFunc 0
  /-- Linear negation / dual `(-)⋆`. -/
  | dual : MLLMixFunc 1
  /-- Multiset union connective `,` (comma). -/
  | comma : MLLMixFunc 2
  /-- Multiplicative disjunction `⅋` (par). -/
  | par : MLLMixFunc 2
  /-- Multiplicative conjunction `⊗` (tensor). -/
  | tensor : MLLMixFunc 2
  deriving DecidableEq

/-- Relation symbols for the first-order theory of MLL+Mix: unary provability predicate `⊢`. -/
inductive MLLMixRel : ℕ → Type
  /-- Unary provability predicate representing one-sided sequents `⊢ Γ`. -/
  | provable : MLLMixRel 1
  deriving DecidableEq

/-- First-order language of MLL+Mix from Section 3 / Listing 2. -/
def mllMixLang : Language.{0, 0} where
  Functions := MLLMixFunc
  Relations := MLLMixRel

@[simp] lemma mllMixLang_functions (n : ℕ) : mllMixLang.Functions n = MLLMixFunc n := rfl
@[simp] lemma mllMixLang_relations (n : ℕ) : mllMixLang.Relations n = MLLMixRel n := rfl

/-- Constant term `⊥` in `mllMixLang`. -/
def mllBotTerm {α : Type*} : mllMixLang.Term α :=
  Constants.term (L := mllMixLang) MLLMixFunc.bot

/-- Constant term `1` in `mllMixLang`. -/
def mllOneTerm {α : Type*} : mllMixLang.Term α :=
  Constants.term (L := mllMixLang) MLLMixFunc.one

/-- Unary dual term `t⋆` in `mllMixLang`. -/
def mllDualTerm {α : Type*} (t : mllMixLang.Term α) : mllMixLang.Term α :=
  Functions.apply₁ (L := mllMixLang) MLLMixFunc.dual t

/-- Binary comma term `t₁, t₂` in `mllMixLang`. -/
def mllCommaTerm {α : Type*} (t₁ t₂ : mllMixLang.Term α) : mllMixLang.Term α :=
  Functions.apply₂ (L := mllMixLang) MLLMixFunc.comma t₁ t₂

/-- Binary par term `t₁ ⅋ t₂` in `mllMixLang`. -/
def mllParTerm {α : Type*} (t₁ t₂ : mllMixLang.Term α) : mllMixLang.Term α :=
  Functions.apply₂ (L := mllMixLang) MLLMixFunc.par t₁ t₂

/-- Binary tensor term `t₁ ⊗ t₂` in `mllMixLang`. -/
def mllTensorTerm {α : Type*} (t₁ t₂ : mllMixLang.Term α) : mllMixLang.Term α :=
  Functions.apply₂ (L := mllMixLang) MLLMixFunc.tensor t₁ t₂

/-- Atomic provability formula `⊢ t` in `mllMixLang`. -/
def mllProvableFormula {α : Type*} {n : ℕ}
    (t : mllMixLang.Term (α ⊕ Fin n)) : mllMixLang.BoundedFormula α n :=
  Relations.boundedFormula₁ (L := mllMixLang) MLLMixRel.provable t

/-- Semantic constant `⊥` in an `mllMixLang`-structure. -/
def mllBot (M : Type*) [mllMixLang.Structure M] : M :=
  Structure.funMap (L := mllMixLang) MLLMixFunc.bot default

/-- Semantic constant `1` in an `mllMixLang`-structure. -/
def mllOne (M : Type*) [mllMixLang.Structure M] : M :=
  Structure.funMap (L := mllMixLang) MLLMixFunc.one default

/-- Semantic dual operation `(-)⋆` in an `mllMixLang`-structure. -/
def mllDual {M : Type*} [mllMixLang.Structure M] (x : M) : M :=
  Structure.funMap (L := mllMixLang) MLLMixFunc.dual ![x]

/-- Semantic comma operation in an `mllMixLang`-structure. -/
def mllComma {M : Type*} [mllMixLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := mllMixLang) MLLMixFunc.comma ![x, y]

/-- Semantic par operation `⅋` in an `mllMixLang`-structure. -/
def mllPar {M : Type*} [mllMixLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := mllMixLang) MLLMixFunc.par ![x, y]

/-- Semantic tensor operation `⊗` in an `mllMixLang`-structure. -/
def mllTensor {M : Type*} [mllMixLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := mllMixLang) MLLMixFunc.tensor ![x, y]

/-- Semantic provability predicate `⊢` in an `mllMixLang`-structure. -/
def mllProvable {M : Type*} [mllMixLang.Structure M] (x : M) : Prop :=
  Structure.RelMap (L := mllMixLang) MLLMixRel.provable ![x]

@[simp]
lemma realize_mllBotTerm {α M : Type*} [mllMixLang.Structure M] (v : α → M) :
    (mllBotTerm : mllMixLang.Term α).realize v = mllBot M :=
  Term.realize_constants (L := mllMixLang) (c := MLLMixFunc.bot) (v := v)

@[simp]
lemma realize_mllOneTerm {α M : Type*} [mllMixLang.Structure M] (v : α → M) :
    (mllOneTerm : mllMixLang.Term α).realize v = mllOne M :=
  Term.realize_constants (L := mllMixLang) (c := MLLMixFunc.one) (v := v)

@[simp]
lemma realize_mllDualTerm {α M : Type*} [mllMixLang.Structure M]
    (v : α → M) (t : mllMixLang.Term α) :
    (mllDualTerm t).realize v = mllDual (t.realize v) :=
  Term.realize_functions_apply₁ (L := mllMixLang) (f := MLLMixFunc.dual)

@[simp]
lemma realize_mllCommaTerm {α M : Type*} [mllMixLang.Structure M]
    (v : α → M) (t₁ t₂ : mllMixLang.Term α) :
    (mllCommaTerm t₁ t₂).realize v = mllComma (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := mllMixLang) (f := MLLMixFunc.comma)

@[simp]
lemma realize_mllParTerm {α M : Type*} [mllMixLang.Structure M]
    (v : α → M) (t₁ t₂ : mllMixLang.Term α) :
    (mllParTerm t₁ t₂).realize v = mllPar (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := mllMixLang) (f := MLLMixFunc.par)

@[simp]
lemma realize_mllTensorTerm {α M : Type*} [mllMixLang.Structure M]
    (v : α → M) (t₁ t₂ : mllMixLang.Term α) :
    (mllTensorTerm t₁ t₂).realize v = mllTensor (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := mllMixLang) (f := MLLMixFunc.tensor)

@[simp]
lemma realize_mllProvableFormula {α M : Type*} [mllMixLang.Structure M] {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t : mllMixLang.Term (α ⊕ Fin n)) :
    (mllProvableFormula t).Realize v xs ↔ mllProvable (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₁ (L := mllMixLang) (R := MLLMixRel.provable)

/-! ### MLL+Mix Axioms and Theory -/

/-- Associativity axiom for comma: `∀ a b g, comma(a, comma(b, g)) = comma(comma(a, b), g)`. -/
def mllCommaAssoc : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (mllCommaTerm (&0) (mllCommaTerm (&1) (&2))).bdEqual
      (mllCommaTerm (mllCommaTerm (&0) (&1)) (&2))

/-- Commutativity axiom for comma: `∀ a b, comma(a, b) = comma(b, a)`. -/
def mllCommaComm : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (mllCommaTerm (&0) (&1)).bdEqual (mllCommaTerm (&1) (&0))

/-- Bottom weakening rule `(⊥)`: `∀ g, provable(g) → provable(comma(g, ⊥))`. -/
def mllRuleBot : mllMixLang.Sentence :=
  BoundedFormula.all <|
    (mllProvableFormula (&0)).imp (mllProvableFormula (mllCommaTerm (&0) mllBotTerm))

/-- Unit axiom `(1)`: `provable(1)`. -/
def mllRuleOne : mllMixLang.Sentence :=
  mllProvableFormula mllOneTerm

/-- Par rule `(⅋)`: `∀ g a b, provable(comma(comma(g, a), b)) → provable(comma(g, a ⅋ b))`. -/
def mllRulePar : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (mllProvableFormula (mllCommaTerm (mllCommaTerm (&0) (&1)) (&2))).imp
      (mllProvableFormula (mllCommaTerm (&0) (mllParTerm (&1) (&2))))

/-- Tensor rule `(⊗)`:
`∀ g a d b, (provable(comma(g, a)) ∧ provable(comma(d, b))) → provable(comma(g, comma(d, a ⊗ b)))`.
-/
def mllRuleTensor : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    ((mllProvableFormula (mllCommaTerm (&0) (&1))) ⊓
      (mllProvableFormula (mllCommaTerm (&2) (&3)))).imp
      (mllProvableFormula (mllCommaTerm (&0) (mllCommaTerm (&2) (mllTensorTerm (&1) (&3)))))

/-- Identity axiom `(ax)`: `∀ a, provable(comma(a, a⋆))`. -/
def mllRuleAx : mllMixLang.Sentence :=
  BoundedFormula.all <|
    mllProvableFormula (mllCommaTerm (&0) (mllDualTerm (&0)))

/-- Cut rule `(cut)`:
`∀ g d a, (provable(comma(g, a)) ∧ provable(comma(d, a⋆))) → provable(comma(g, d))`. -/
def mllRuleCut : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    ((mllProvableFormula (mllCommaTerm (&0) (&2))) ⊓
      (mllProvableFormula (mllCommaTerm (&1) (mllDualTerm (&2))))).imp
      (mllProvableFormula (mllCommaTerm (&0) (&1)))

/-- Mix rule `(mix)`: `∀ g d, (provable(g) ∧ provable(d)) → provable(comma(g, d))`. -/
def mllRuleMix : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    ((mllProvableFormula (&0)) ⊓ (mllProvableFormula (&1))).imp
      (mllProvableFormula (mllCommaTerm (&0) (&1)))

/-- The first-order theory of MLL+Mix comprising comma associativity and commutativity together with
rules `(⊥)`, `(1)`, `(⅋)`, `(⊗)`, `(ax)`, `(cut)`, and `(mix)`. -/
def mllMixTheory : mllMixLang.Theory :=
  {mllCommaAssoc, mllCommaComm, mllRuleBot, mllRuleOne, mllRulePar,
   mllRuleTensor, mllRuleAx, mllRuleCut, mllRuleMix}

/-- Definitional expansion of `mllMixTheory`. -/
lemma mllMixTheory_def :
    mllMixTheory =
      {mllCommaAssoc, mllCommaComm, mllRuleBot, mllRuleOne, mllRulePar,
       mllRuleTensor, mllRuleAx, mllRuleCut, mllRuleMix} := rfl

@[simp]
theorem realize_mllCommaAssoc (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllCommaAssoc ↔ ∀ a b g : M, mllComma a (mllComma b g) = mllComma (mllComma a b) g := by
  simp [mllCommaAssoc, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllCommaComm (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllCommaComm ↔ ∀ a b : M, mllComma a b = mllComma b a := by
  simp [mllCommaComm, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllRuleBot (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleBot ↔ ∀ g : M, mllProvable g → mllProvable (mllComma g (mllBot M)) := by
  simp [mllRuleBot, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllRuleOne (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleOne ↔ mllProvable (mllOne M) := by
  simp [mllRuleOne, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_mllRulePar (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRulePar ↔
      ∀ g a b : M, mllProvable (mllComma (mllComma g a) b) →
        mllProvable (mllComma g (mllPar a b)) := by
  simp [mllRulePar, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllRuleTensor (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleTensor ↔
      ∀ g a d b : M, (mllProvable (mllComma g a) ∧ mllProvable (mllComma d b)) →
        mllProvable (mllComma g (mllComma d (mllTensor a b))) := by
  simp [mllRuleTensor, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllRuleAx (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleAx ↔ ∀ a : M, mllProvable (mllComma a (mllDual a)) := by
  simp [mllRuleAx, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllRuleCut (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleCut ↔
      ∀ g d a : M, (mllProvable (mllComma g a) ∧ mllProvable (mllComma d (mllDual a))) →
        mllProvable (mllComma g d) := by
  simp [mllRuleCut, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllRuleMix (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleMix ↔
      ∀ g d : M, (mllProvable g ∧ mllProvable d) → mllProvable (mllComma g d) := by
  simp [mllRuleMix, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Explicit characterization of models of `mllMixTheory`. -/
theorem model_mllMixTheory_iff (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllMixTheory ↔
      (∀ a b g : M, mllComma a (mllComma b g) = mllComma (mllComma a b) g) ∧
      (∀ a b : M, mllComma a b = mllComma b a) ∧
      (∀ g : M, mllProvable g → mllProvable (mllComma g (mllBot M))) ∧
      mllProvable (mllOne M) ∧
      (∀ g a b : M, mllProvable (mllComma (mllComma g a) b) →
        mllProvable (mllComma g (mllPar a b))) ∧
      (∀ g a d b : M, (mllProvable (mllComma g a) ∧ mllProvable (mllComma d b)) →
        mllProvable (mllComma g (mllComma d (mllTensor a b)))) ∧
      (∀ a : M, mllProvable (mllComma a (mllDual a))) ∧
      (∀ g d a : M, (mllProvable (mllComma g a) ∧ mllProvable (mllComma d (mllDual a))) →
        mllProvable (mllComma g d)) ∧
      (∀ g d : M, (mllProvable g ∧ mllProvable d) → mllProvable (mllComma g d)) := by
  rw [mllMixTheory_def, Theory.model_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (realize_mllCommaAssoc M).mp (h mllCommaAssoc (by simp))
    · exact (realize_mllCommaComm M).mp (h mllCommaComm (by simp))
    · exact (realize_mllRuleBot M).mp (h mllRuleBot (by simp))
    · exact (realize_mllRuleOne M).mp (h mllRuleOne (by simp))
    · exact (realize_mllRulePar M).mp (h mllRulePar (by simp))
    · exact (realize_mllRuleTensor M).mp (h mllRuleTensor (by simp))
    · exact (realize_mllRuleAx M).mp (h mllRuleAx (by simp))
    · exact (realize_mllRuleCut M).mp (h mllRuleCut (by simp))
    · exact (realize_mllRuleMix M).mp (h mllRuleMix (by simp))
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ φ hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (realize_mllCommaAssoc M).mpr h1
    · exact (realize_mllCommaComm M).mpr h2
    · exact (realize_mllRuleBot M).mpr h3
    · exact (realize_mllRuleOne M).mpr h4
    · exact (realize_mllRulePar M).mpr h5
    · exact (realize_mllRuleTensor M).mpr h6
    · exact (realize_mllRuleAx M).mpr h7
    · exact (realize_mllRuleCut M).mpr h8
    · exact (realize_mllRuleMix M).mpr h9

/-! ### Target Sentences of MLL+Mix (Provable and Unprovable) -/

/-- Derived sequent `(mix1)`: `⊢ 1, ⊥`. -/
def mllMix1 : mllMixLang.Sentence :=
  mllProvableFormula (mllCommaTerm mllOneTerm mllBotTerm)

/-- Derived sequent `(mix2)`: `∀ a b, ⊢ (a ⊗ b), (a⋆ ⅋ b⋆)`. -/
def mllMix2 : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    mllProvableFormula
      (mllCommaTerm (mllTensorTerm (&0) (&1)) (mllParTerm (mllDualTerm (&0)) (mllDualTerm (&1))))

/-- Derived rule `(mix3)`:
`∀ a b g d l, (⊢ g, a ∧ ⊢ d, b ∧ ⊢ (l, a⋆), b⋆) → ⊢ (g, d), l`. -/
def mllMix3 : mllMixLang.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    BoundedFormula.all <| BoundedFormula.all <|
      (((mllProvableFormula (mllCommaTerm (&2) (&0))) ⊓
        (mllProvableFormula (mllCommaTerm (&3) (&1)))) ⊓
        (mllProvableFormula
          (mllCommaTerm (mllCommaTerm (&4) (mllDualTerm (&0))) (mllDualTerm (&1))))).imp
        (mllProvableFormula (mllCommaTerm (mllCommaTerm (&2) (&3)) (&4)))

/-- Candidate equivalence `1 = ⊥` (encoded as `one == bot` in Listing 2). -/
def mllOneEqBot : mllMixLang.Sentence :=
  (mllOneTerm : mllMixLang.Term (Empty ⊕ Fin 0)).bdEqual mllBotTerm

/-- Candidate sequent `⊢ ⊥⋆ ⅋ 1`. -/
def mllDualBotParOne : mllMixLang.Sentence :=
  mllProvableFormula (mllParTerm (mllDualTerm mllBotTerm) mllOneTerm)

/-- Candidate sequent `⊢ ⊥`. -/
def mllProvBot : mllMixLang.Sentence :=
  mllProvableFormula mllBotTerm

@[simp]
theorem realize_mllMix1 (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllMix1 ↔ mllProvable (mllComma (mllOne M) (mllBot M)) := by
  simp [mllMix1, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_mllMix2 (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllMix2 ↔
      ∀ a b : M, mllProvable (mllComma (mllTensor a b) (mllPar (mllDual a) (mllDual b))) := by
  simp [mllMix2, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllMix3 (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllMix3 ↔
      ∀ a b g d l : M,
        ((mllProvable (mllComma g a) ∧ mllProvable (mllComma d b)) ∧
          mllProvable (mllComma (mllComma l (mllDual a)) (mllDual b))) →
          mllProvable (mllComma (mllComma g d) l) := by
  simp [mllMix3, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllOneEqBot (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllOneEqBot ↔ mllOne M = mllBot M := by
  simp [mllOneEqBot, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_mllDualBotParOne (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllDualBotParOne ↔ mllProvable (mllPar (mllDual (mllBot M)) (mllOne M)) := by
  simp [mllDualBotParOne, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_mllProvBot (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllProvBot ↔ mllProvable (mllBot M) := by
  simp [mllProvBot, Sentence.Realize, Formula.Realize]

/-! ### Provability of `(mix1)`, `(mix2)`, and `(mix3)` in MLL+Mix -/

/-- `(mix1)` (`⊢ 1, ⊥`) is semantically entailed by `mllMixTheory`. -/
theorem mllMix_models_mix1 : mllMixTheory ⊨ᵇ mllMix1 := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨_, _, hBot, hOne, _, _, _, _, _⟩ := (model_mllMixTheory_iff M).mp M.is_model
  rw [realize_mllMix1]
  exact hBot (mllOne M) hOne

/-- Refutation form of `(mix1)` in `mllMixTheory`. -/
theorem not_isSatisfiable_mllMix_union_not_mix1 :
    ¬(mllMixTheory ∪ {mllMix1.not}).IsSatisfiable :=
  (semanticallyModels_iff_not_isSatisfiable_union_not mllMixTheory mllMix1).mp mllMix_models_mix1

/-- `(mix2)` (`∀ a b, ⊢ a ⊗ b, a⋆ ⅋ b⋆`) is semantically entailed by `mllMixTheory`. -/
theorem mllMix_models_mix2 : mllMixTheory ⊨ᵇ mllMix2 := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hAssoc, hComm, _, _, hPar, hTensor, hAx, _, _⟩ := (model_mllMixTheory_iff M).mp M.is_model
  rw [realize_mllMix2]
  intro a b
  have ha : mllProvable (mllComma (mllDual a) a) := by
    rw [hComm]
    exact hAx a
  have hb : mllProvable (mllComma (mllDual b) b) := by
    rw [hComm]
    exact hAx b
  have hTens : mllProvable (mllComma (mllDual a) (mllComma (mllDual b) (mllTensor a b))) :=
    hTensor (mllDual a) a (mllDual b) b ⟨ha, hb⟩
  have hRearr :
      mllComma (mllDual a) (mllComma (mllDual b) (mllTensor a b)) =
        mllComma (mllComma (mllTensor a b) (mllDual a)) (mllDual b) := by
    calc
      mllComma (mllDual a) (mllComma (mllDual b) (mllTensor a b))
          = mllComma (mllDual a) (mllComma (mllTensor a b) (mllDual b)) := by rw [hComm (mllDual b)]
      _ = mllComma (mllComma (mllDual a) (mllTensor a b)) (mllDual b) := hAssoc _ _ _
      _ = mllComma (mllComma (mllTensor a b) (mllDual a)) (mllDual b) := by rw [hComm (mllDual a)]
  rw [hRearr] at hTens
  exact hPar (mllTensor a b) (mllDual a) (mllDual b) hTens

/-- Refutation form of `(mix2)` in `mllMixTheory`. -/
theorem not_isSatisfiable_mllMix_union_not_mix2 :
    ¬(mllMixTheory ∪ {mllMix2.not}).IsSatisfiable :=
  (semanticallyModels_iff_not_isSatisfiable_union_not mllMixTheory mllMix2).mp mllMix_models_mix2

/-- `(mix3)` is semantically entailed by `mllMixTheory`. -/
theorem mllMix_models_mix3 : mllMixTheory ⊨ᵇ mllMix3 := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hAssoc, hComm, _, _, _, _, _, hCut, _⟩ := (model_mllMixTheory_iff M).mp M.is_model
  rw [realize_mllMix3]
  intro a b g d l ⟨⟨hga, hdb⟩, hlab⟩
  have hlab' : mllProvable (mllComma (mllComma l (mllDual b)) (mllDual a)) := by
    have heq :
        mllComma (mllComma l (mllDual a)) (mllDual b) =
          mllComma (mllComma l (mllDual b)) (mllDual a) := by
      rw [← hAssoc, hComm (mllDual a) (mllDual b), hAssoc]
    rwa [heq] at hlab
  have hcut1 : mllProvable (mllComma g (mllComma l (mllDual b))) :=
    hCut g (mllComma l (mllDual b)) a ⟨hga, hlab'⟩
  have hcut1' : mllProvable (mllComma (mllComma g l) (mllDual b)) := by
    rwa [hAssoc] at hcut1
  have hcut2 : mllProvable (mllComma d (mllComma g l)) :=
    hCut d (mllComma g l) b ⟨hdb, hcut1'⟩
  have heq2 : mllComma d (mllComma g l) = mllComma (mllComma g d) l := by
    rw [hAssoc, hComm d g]
  rwa [heq2] at hcut2

/-- Refutation form of `(mix3)` in `mllMixTheory`. -/
theorem not_isSatisfiable_mllMix_union_not_mix3 :
    ¬(mllMixTheory ∪ {mllMix3.not}).IsSatisfiable :=
  (semanticallyModels_iff_not_isSatisfiable_union_not mllMixTheory mllMix3).mp mllMix_models_mix3

/-! ### Three-Element Separating Model, Consistency, and Unprovability Results -/

/-- Three-element carrier witnessing consistency of `mllMixTheory` and simultaneously refuting
`1 = ⊥`, `⊢ ⊥⋆ ⅋ 1`, and `⊢ ⊥`. -/
abbrev MLLMixSepCarrier := Fin 3

/-- Explicit `mllMixLang`-structure on `Fin 3` with `⊥ = 0`, `1 = 1`, `provable x ↔ x = 1`,
`comma x y = 0` iff `x = 0 ∧ y = 0` (else `1`), `dual x = 1` iff `x = 0` (else `0`),
`tensor x y = 0` iff `x = 0 ∨ y = 0` (else `1`), and `par x y = 0` iff `x = 0 ∧ y = 0`
(else `2`). -/
instance instMLLMixLangStructureSep : mllMixLang.Structure MLLMixSepCarrier where
  funMap
    | .bot, _ => (0 : Fin 3)
    | .one, _ => (1 : Fin 3)
    | .dual, v => if v 0 = 0 then (1 : Fin 3) else (0 : Fin 3)
    | .comma, v => if v 0 = 0 ∧ v 1 = 0 then (0 : Fin 3) else (1 : Fin 3)
    | .par, v => if v 0 = 0 ∧ v 1 = 0 then (0 : Fin 3) else (2 : Fin 3)
    | .tensor, v => if v 0 = 0 ∨ v 1 = 0 then (0 : Fin 3) else (1 : Fin 3)
  RelMap
    | .provable, v => v 0 = (1 : Fin 3)

private lemma mllBot_sep : mllBot MLLMixSepCarrier = (0 : Fin 3) := rfl
private lemma mllOne_sep : mllOne MLLMixSepCarrier = (1 : Fin 3) := rfl
private lemma mllDual_sep (x : Fin 3) :
    mllDual x = if x = 0 then (1 : Fin 3) else (0 : Fin 3) := rfl
private lemma mllComma_sep (x y : Fin 3) :
    mllComma x y = if x = 0 ∧ y = 0 then (0 : Fin 3) else (1 : Fin 3) := rfl
private lemma mllPar_sep (x y : Fin 3) :
    mllPar x y = if x = 0 ∧ y = 0 then (0 : Fin 3) else (2 : Fin 3) := rfl
private lemma mllTensor_sep (x y : Fin 3) :
    mllTensor x y = if x = 0 ∨ y = 0 then (0 : Fin 3) else (1 : Fin 3) := rfl
private lemma mllProvable_sep (x : Fin 3) : mllProvable x ↔ x = (1 : Fin 3) := Iff.rfl

/-- The three-element separating structure is a model of `mllMixTheory`. -/
instance instModelMLLMixTheorySep : MLLMixSepCarrier ⊨ mllMixTheory := by
  rw [model_mllMixTheory_iff]
  simp only [mllComma_sep, mllBot_sep, mllOne_sep, mllPar_sep, mllTensor_sep, mllDual_sep,
    mllProvable_sep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b g; fin_cases a <;> fin_cases b <;> fin_cases g <;> rfl
  · intro a b; fin_cases a <;> fin_cases b <;> rfl
  · intro g; fin_cases g <;> decide
  · decide
  · intro g a b; fin_cases g <;> fin_cases a <;> fin_cases b <;> decide
  · intro g a d b; fin_cases g <;> fin_cases a <;> fin_cases d <;> fin_cases b <;> decide
  · intro a; fin_cases a <;> decide
  · intro g d a; fin_cases g <;> fin_cases d <;> fin_cases a <;> decide
  · intro g d; fin_cases g <;> fin_cases d <;> decide

/-- Consistency of `mllMixTheory`, witnessed by the three-element structure on `Fin 3`. -/
theorem isSatisfiable_mllMixTheory : mllMixTheory.IsSatisfiable :=
  Theory.Model.isSatisfiable MLLMixSepCarrier

/-- `1 = ⊥` is not semantically entailed by `mllMixTheory`. -/
theorem not_mllMix_models_oneEqBot : ¬(mllMixTheory ⊨ᵇ mllOneEqBot) := by
  intro h
  have hEq : (1 : Fin 3) = (0 : Fin 3) :=
    (realize_mllOneEqBot MLLMixSepCarrier).mp (h.realize_sentence MLLMixSepCarrier)
  exact absurd hEq (by decide)

/-- Adjoining `¬(1 = ⊥)` to `mllMixTheory` is satisfiable. -/
theorem isSatisfiable_mllMix_union_not_oneEqBot :
    (mllMixTheory ∪ {mllOneEqBot.not}).IsSatisfiable := by
  by_contra h
  exact not_mllMix_models_oneEqBot
    ((semanticallyModels_iff_not_isSatisfiable_union_not mllMixTheory mllOneEqBot).mpr h)

/-- `⊢ ⊥⋆ ⅋ 1` is not semantically entailed by `mllMixTheory`. -/
theorem not_mllMix_models_dualBotParOne : ¬(mllMixTheory ⊨ᵇ mllDualBotParOne) := by
  intro h
  have hProv : (2 : Fin 3) = (1 : Fin 3) :=
    (realize_mllDualBotParOne MLLMixSepCarrier).mp (h.realize_sentence MLLMixSepCarrier)
  exact absurd hProv (by decide)

/-- Adjoining `¬(⊢ ⊥⋆ ⅋ 1)` to `mllMixTheory` is satisfiable. -/
theorem isSatisfiable_mllMix_union_not_dualBotParOne :
    (mllMixTheory ∪ {mllDualBotParOne.not}).IsSatisfiable := by
  by_contra h
  exact not_mllMix_models_dualBotParOne
    ((semanticallyModels_iff_not_isSatisfiable_union_not mllMixTheory mllDualBotParOne).mpr h)

/-- `⊢ ⊥` is not semantically entailed by `mllMixTheory`. -/
theorem not_mllMix_models_provBot : ¬(mllMixTheory ⊨ᵇ mllProvBot) := by
  intro h
  have hProv : (0 : Fin 3) = (1 : Fin 3) :=
    (realize_mllProvBot MLLMixSepCarrier).mp (h.realize_sentence MLLMixSepCarrier)
  exact absurd hProv (by decide)

/-- Adjoining `¬(⊢ ⊥)` to `mllMixTheory` is satisfiable. -/
theorem isSatisfiable_mllMix_union_not_provBot :
    (mllMixTheory ∪ {mllProvBot.not}).IsSatisfiable := by
  by_contra h
  exact not_mllMix_models_provBot
    ((semanticallyModels_iff_not_isSatisfiable_union_not mllMixTheory mllProvBot).mpr h)

/-- Combined MLL+Mix provability and unprovability classification: `(mix1)`, `(mix2)`, and `(mix3)`
are semantically entailed by `mllMixTheory`, whereas `1 = ⊥`, `⊢ ⊥⋆ ⅋ 1`, and `⊢ ⊥` are not. -/
theorem mllMix_provability_classification :
    (mllMixTheory ⊨ᵇ mllMix1) ∧
    (mllMixTheory ⊨ᵇ mllMix2) ∧
    (mllMixTheory ⊨ᵇ mllMix3) ∧
    ¬(mllMixTheory ⊨ᵇ mllOneEqBot) ∧
    ¬(mllMixTheory ⊨ᵇ mllDualBotParOne) ∧
    ¬(mllMixTheory ⊨ᵇ mllProvBot) :=
  ⟨mllMix_models_mix1, mllMix_models_mix2, mllMix_models_mix3,
   not_mllMix_models_oneEqBot, not_mllMix_models_dualBotParOne, not_mllMix_models_provBot⟩

/-! ### Contraction Extension MLL+Mix+C -/

/-- Contraction subset rule `(C)`: `∀ a, provable(comma(1, a)) → provable(a)`. -/
def mllRuleContraction : mllMixLang.Sentence :=
  BoundedFormula.all <|
    (mllProvableFormula (mllCommaTerm mllOneTerm (&0))).imp (mllProvableFormula (&0))

@[simp]
theorem realize_mllRuleContraction (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllRuleContraction ↔
      ∀ a : M, mllProvable (mllComma (mllOne M) a) → mllProvable a := by
  simp [mllRuleContraction, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The extended theory `MLL+Mix+C` obtained by adjoining rule `(C)` to `mllMixTheory`. -/
def mllMixCTheory : mllMixLang.Theory :=
  mllMixTheory ∪ {mllRuleContraction}

/-- Definitional expansion of `mllMixCTheory`. -/
lemma mllMixCTheory_def : mllMixCTheory = mllMixTheory ∪ {mllRuleContraction} := rfl

/-- Characterization of models of `mllMixCTheory`. -/
theorem model_mllMixCTheory_iff (M : Type*) [mllMixLang.Structure M] :
    M ⊨ mllMixCTheory ↔
      M ⊨ mllMixTheory ∧ (∀ a : M, mllProvable (mllComma (mllOne M) a) → mllProvable a) := by
  rw [mllMixCTheory_def, Theory.model_union_iff, Theory.model_singleton_iff,
    realize_mllRuleContraction]

/-- Abelian-group interpretation of `mllMixLang` on `ZMod 3` with `bot = one = 0`,
`comma = par = tensor = (+)`, `dual x = -x`, and `provable x ↔ x = 0`, providing a non-degenerate
model of `MLL+Mix+C` (in which `1` and `2` are not provable). -/
instance instMLLMixLangStructureZMod3 : mllMixLang.Structure (ZMod 3) where
  funMap
    | .bot, _ => (0 : ZMod 3)
    | .one, _ => (0 : ZMod 3)
    | .dual, v => -v 0
    | .comma, v => v 0 + v 1
    | .par, v => v 0 + v 1
    | .tensor, v => v 0 + v 1
  RelMap
    | .provable, v => v 0 = (0 : ZMod 3)

private lemma mllBot_zmod3 : mllBot (ZMod 3) = (0 : ZMod 3) := rfl
private lemma mllOne_zmod3 : mllOne (ZMod 3) = (0 : ZMod 3) := rfl
private lemma mllDual_zmod3 (x : ZMod 3) : mllDual x = -x := rfl
private lemma mllComma_zmod3 (x y : ZMod 3) : mllComma x y = x + y := rfl
private lemma mllPar_zmod3 (x y : ZMod 3) : mllPar x y = x + y := rfl
private lemma mllTensor_zmod3 (x y : ZMod 3) : mllTensor x y = x + y := rfl
private lemma mllProvable_zmod3 (x : ZMod 3) : mllProvable x ↔ x = (0 : ZMod 3) := Iff.rfl

/-- The `ZMod 3` abelian-group structure models `mllMixCTheory`. -/
instance instModelMLLMixCTheoryZMod3 : (ZMod 3) ⊨ mllMixCTheory := by
  rw [model_mllMixCTheory_iff, model_mllMixTheory_iff]
  simp only [mllComma_zmod3, mllBot_zmod3, mllOne_zmod3, mllPar_zmod3, mllTensor_zmod3,
    mllDual_zmod3, mllProvable_zmod3]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b g; exact (add_assoc a b g).symm
  · intro a b; exact add_comm a b
  · intro g hg; rw [add_zero]; exact hg
  · trivial
  · intro g a b h; rw [← add_assoc]; exact h
  · intro g a d b ⟨h1, h2⟩
    calc
      g + (d + (a + b)) = (g + a) + (d + b) := by ring
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := by ring
  · intro a; exact add_neg_cancel a
  · intro g d a ⟨h1, h2⟩
    calc
      g + d = (g + a) + (d + (-a)) := by ring
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := by ring
  · intro g d ⟨h1, h2⟩; rw [h1, h2, add_zero]
  · intro a h; rw [zero_add] at h; exact h

/-- Consistency of `MLL+Mix+C`, witnessed by the non-degenerate `ZMod 3` structure (where `1` is
not provable). -/
theorem isSatisfiable_mllMixCTheory : mllMixCTheory.IsSatisfiable :=
  Theory.Model.isSatisfiable (ZMod 3)

/-- Non-degeneracy of the `ZMod 3` model of `MLL+Mix+C`: not every formula is provable. -/
theorem not_mllProvable_one_zmod3 : ¬mllProvable (1 : ZMod 3) := by
  rw [mllProvable_zmod3]
  decide

/-- The theory `MLL+Mix+C` proves the sequent `⊢ ⊥`: from `(1)` we get `⊢ 1`, from `(⊥)` we get
`⊢ 1, ⊥`, and from `(C)` we obtain `⊢ ⊥`. -/
theorem mllMixC_models_provBot : mllMixCTheory ⊨ᵇ mllProvBot := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨hBase, hC⟩ := (model_mllMixCTheory_iff M).mp M.is_model
  obtain ⟨_, _, hBot, hOne, _, _, _, _, _⟩ := (model_mllMixTheory_iff M).mp hBase
  rw [realize_mllProvBot]
  exact hC (mllBot M) (hBot (mllOne M) hOne)

/-- Refutation form: `MLL+Mix+C ∪ {¬(⊢ ⊥)}` is unsatisfiable. -/
theorem not_isSatisfiable_mllMixC_union_not_provBot :
    ¬(mllMixCTheory ∪ {mllProvBot.not}).IsSatisfiable :=
  (semanticallyModels_iff_not_isSatisfiable_union_not mllMixCTheory mllProvBot).mp
    mllMixC_models_provBot

/-- `MLL+Mix+C` is a consistent, strictly stronger extension of `MLL+Mix`: it contains
`mllMixTheory`, is satisfiable, and entails `⊢ ⊥` while `mllMixTheory` does not. -/
theorem mllMixC_strictly_stronger_than_mllMix :
    mllMixTheory ⊆ mllMixCTheory ∧
    mllMixCTheory.IsSatisfiable ∧
    (mllMixCTheory ⊨ᵇ mllProvBot) ∧
    ¬(mllMixTheory ⊨ᵇ mllProvBot) :=
  ⟨Set.subset_union_left, isSatisfiable_mllMixCTheory,
   mllMixC_models_provBot, not_mllMix_models_provBot⟩

/-! ### Empty-Sequent Extension MLL+Mix+(∅) -/

/-- Function symbols for the empty-sequent extension `MLL+Mix+(∅)`, extending `MLLMixFunc` with
a constant `emptySeq` for the empty context `∅`. -/
inductive MLLMixEmptyFunc : ℕ → Type
  /-- Falsum constant `⊥`. -/
  | bot : MLLMixEmptyFunc 0
  /-- Multiplicative truth constant `1`. -/
  | one : MLLMixEmptyFunc 0
  /-- Empty sequent / empty context constant `∅`. -/
  | emptySeq : MLLMixEmptyFunc 0
  /-- Linear negation / dual `(-)⋆`. -/
  | dual : MLLMixEmptyFunc 1
  /-- Multiset union connective `,` (comma). -/
  | comma : MLLMixEmptyFunc 2
  /-- Multiplicative disjunction `⅋` (par). -/
  | par : MLLMixEmptyFunc 2
  /-- Multiplicative conjunction `⊗` (tensor). -/
  | tensor : MLLMixEmptyFunc 2
  deriving DecidableEq

/-- First-order language of `MLL+Mix+(∅)`. -/
def mllMixEmptyLang : Language.{0, 0} where
  Functions := MLLMixEmptyFunc
  Relations := MLLMixRel

/-- Language inclusion embedding `mllMixLang` into `mllMixEmptyLang`. -/
def mllMixToEmptyLHom : mllMixLang →ᴸ mllMixEmptyLang where
  onFunction
    | _, .bot => .bot
    | _, .one => .one
    | _, .dual => .dual
    | _, .comma => .comma
    | _, .par => .par
    | _, .tensor => .tensor
  onRelation _ r := r

/-- Constant term `∅` in `mllMixEmptyLang`. -/
def mllEmptySeqTerm {α : Type*} : mllMixEmptyLang.Term α :=
  Constants.term (L := mllMixEmptyLang) MLLMixEmptyFunc.emptySeq

/-- Constant term `⊥` in `mllMixEmptyLang`. -/
def mllEmptyBotTerm {α : Type*} : mllMixEmptyLang.Term α :=
  Constants.term (L := mllMixEmptyLang) MLLMixEmptyFunc.bot

/-- Binary comma term in `mllMixEmptyLang`. -/
def mllEmptyCommaTerm {α : Type*} (t₁ t₂ : mllMixEmptyLang.Term α) : mllMixEmptyLang.Term α :=
  Functions.apply₂ (L := mllMixEmptyLang) MLLMixEmptyFunc.comma t₁ t₂

/-- Atomic provability formula in `mllMixEmptyLang`. -/
def mllEmptyProvableFormula {α : Type*} {n : ℕ}
    (t : mllMixEmptyLang.Term (α ⊕ Fin n)) : mllMixEmptyLang.BoundedFormula α n :=
  Relations.boundedFormula₁ (L := mllMixEmptyLang) MLLMixRel.provable t

/-- Semantic constant `∅` in an `mllMixEmptyLang`-structure. -/
def mllEmptySeq (M : Type*) [mllMixEmptyLang.Structure M] : M :=
  Structure.funMap (L := mllMixEmptyLang) MLLMixEmptyFunc.emptySeq default

/-- Semantic constant `⊥` in an `mllMixEmptyLang`-structure. -/
def mllEmptyBot (M : Type*) [mllMixEmptyLang.Structure M] : M :=
  Structure.funMap (L := mllMixEmptyLang) MLLMixEmptyFunc.bot default

/-- Semantic comma in an `mllMixEmptyLang`-structure. -/
def mllEmptyComma {M : Type*} [mllMixEmptyLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := mllMixEmptyLang) MLLMixEmptyFunc.comma ![x, y]

/-- Semantic provability in an `mllMixEmptyLang`-structure. -/
def mllEmptyProvable {M : Type*} [mllMixEmptyLang.Structure M] (x : M) : Prop :=
  Structure.RelMap (L := mllMixEmptyLang) MLLMixRel.provable ![x]

@[simp]
lemma realize_mllEmptySeqTerm {α M : Type*} [mllMixEmptyLang.Structure M] (v : α → M) :
    (mllEmptySeqTerm : mllMixEmptyLang.Term α).realize v = mllEmptySeq M :=
  Term.realize_constants (L := mllMixEmptyLang) (c := MLLMixEmptyFunc.emptySeq) (v := v)

@[simp]
lemma realize_mllEmptyBotTerm {α M : Type*} [mllMixEmptyLang.Structure M] (v : α → M) :
    (mllEmptyBotTerm : mllMixEmptyLang.Term α).realize v = mllEmptyBot M :=
  Term.realize_constants (L := mllMixEmptyLang) (c := MLLMixEmptyFunc.bot) (v := v)

@[simp]
lemma realize_mllEmptyCommaTerm {α M : Type*} [mllMixEmptyLang.Structure M]
    (v : α → M) (t₁ t₂ : mllMixEmptyLang.Term α) :
    (mllEmptyCommaTerm t₁ t₂).realize v = mllEmptyComma (t₁.realize v) (t₂.realize v) :=
  Term.realize_functions_apply₂ (L := mllMixEmptyLang) (f := MLLMixEmptyFunc.comma)

@[simp]
lemma realize_mllEmptyProvableFormula {α M : Type*} [mllMixEmptyLang.Structure M] {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t : mllMixEmptyLang.Term (α ⊕ Fin n)) :
    (mllEmptyProvableFormula t).Realize v xs ↔ mllEmptyProvable (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₁ (L := mllMixEmptyLang) (R := MLLMixRel.provable)

/-- Empty-sequent axiom `(∅)`: `⊢ ∅`. -/
def mllRuleEmptySeq : mllMixEmptyLang.Sentence :=
  mllEmptyProvableFormula mllEmptySeqTerm

/-- Left-identity convention for comma with the empty context: `∀ x, comma(∅, x) = x`. -/
def mllCommaEmptyLeft : mllMixEmptyLang.Sentence :=
  BoundedFormula.all <| (mllEmptyCommaTerm mllEmptySeqTerm (&0)).bdEqual (&0)

/-- The target sequent `⊢ ⊥` in `mllMixEmptyLang`. -/
def mllEmptyProvBot : mllMixEmptyLang.Sentence :=
  mllEmptyProvableFormula mllEmptyBotTerm

@[simp]
theorem realize_mllRuleEmptySeq (M : Type*) [mllMixEmptyLang.Structure M] :
    M ⊨ mllRuleEmptySeq ↔ mllEmptyProvable (mllEmptySeq M) := by
  simp [mllRuleEmptySeq, Sentence.Realize, Formula.Realize]

@[simp]
theorem realize_mllCommaEmptyLeft (M : Type*) [mllMixEmptyLang.Structure M] :
    M ⊨ mllCommaEmptyLeft ↔ ∀ x : M, mllEmptyComma (mllEmptySeq M) x = x := by
  simp [mllCommaEmptyLeft, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_mllEmptyProvBot (M : Type*) [mllMixEmptyLang.Structure M] :
    M ⊨ mllEmptyProvBot ↔ mllEmptyProvable (mllEmptyBot M) := by
  simp [mllEmptyProvBot, Sentence.Realize, Formula.Realize]

/-- The theory `MLL+Mix+(∅)` extending the translated `mllMixTheory` with rule `(∅)` and the
identity convention `∀ x, comma(∅, x) = x`. -/
def mllMixEmptyTheory : mllMixEmptyLang.Theory :=
  mllMixToEmptyLHom.onTheory mllMixTheory ∪ {mllRuleEmptySeq, mllCommaEmptyLeft}

/-- Definitional expansion of `mllMixEmptyTheory`. -/
lemma mllMixEmptyTheory_def :
    mllMixEmptyTheory =
      mllMixToEmptyLHom.onTheory mllMixTheory ∪ {mllRuleEmptySeq, mllCommaEmptyLeft} := rfl

/-- Abelian-group structure on `ZMod 3` interpreting `mllMixEmptyLang` with `emptySeq = 0`. -/
instance instMLLMixEmptyLangStructureZMod3 : mllMixEmptyLang.Structure (ZMod 3) where
  funMap
    | .bot, _ => (0 : ZMod 3)
    | .one, _ => (0 : ZMod 3)
    | .emptySeq, _ => (0 : ZMod 3)
    | .dual, v => -v 0
    | .comma, v => v 0 + v 1
    | .par, v => v 0 + v 1
    | .tensor, v => v 0 + v 1
  RelMap
    | .provable, v => v 0 = (0 : ZMod 3)

/-- Consistency of `MLL+Mix+(∅)`, witnessed by the `ZMod 3` model. -/
theorem isSatisfiable_mllMixEmptyTheory : mllMixEmptyTheory.IsSatisfiable := by
  have hBase : (ZMod 3) ⊨ mllMixToEmptyLHom.onTheory mllMixTheory := by
    let : mllMixLang.Structure (ZMod 3) := mllMixToEmptyLHom.reduct (ZMod 3)
    rw [LHom.onTheory_model, model_mllMixTheory_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b g; exact (add_assoc a b g).symm
    · intro a b; exact add_comm a b
    · intro g hg; change g + 0 = 0; rw [add_zero]; exact hg
    · rfl
    · intro g a b h; change g + (a + b) = 0; rw [← add_assoc]; exact h
    · intro g a d b ⟨h1, h2⟩
      change g + (d + (a + b)) = 0
      have h1' : g + a = 0 := h1
      have h2' : d + b = 0 := h2
      calc
        g + (d + (a + b)) = (g + a) + (d + b) := by ring
        _ = 0 + 0 := by rw [h1', h2']
        _ = 0 := by ring
    · intro a; exact add_neg_cancel a
    · intro g d a ⟨h1, h2⟩
      change g + d = 0
      have h1' : g + a = 0 := h1
      have h2' : d + (-a) = 0 := h2
      calc
        g + d = (g + a) + (d + (-a)) := by ring
        _ = 0 + 0 := by rw [h1', h2']
        _ = 0 := by ring
    · intro g d ⟨h1, h2⟩
      change g + d = 0
      have h1' : g = 0 := h1
      have h2' : d = 0 := h2
      rw [h1', h2', add_zero]
  have hExtra : (ZMod 3) ⊨ ({mllRuleEmptySeq, mllCommaEmptyLeft} : mllMixEmptyLang.Theory) := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | rfl
    · rw [realize_mllRuleEmptySeq]; rfl
    · rw [realize_mllCommaEmptyLeft]; intro x; exact zero_add x
  have : (ZMod 3) ⊨ mllMixEmptyTheory := by
    rw [mllMixEmptyTheory_def]
    exact Theory.Model.union hBase hExtra
  exact Theory.Model.isSatisfiable (ZMod 3)

/-- The empty-sequent extension `MLL+Mix+(∅)` entails `⊢ ⊥`: from `(∅)` we obtain `⊢ ∅`, from
`(⊥)` we obtain `⊢ ∅, ⊥`, and by `comma(∅, ⊥) = ⊥` we obtain `⊢ ⊥`. -/
theorem mllMixEmpty_models_provBot : mllMixEmptyTheory ⊨ᵇ mllEmptyProvBot := by
  rw [Theory.models_sentence_iff]
  intro M
  have hBase : (M : Type) ⊨ mllMixToEmptyLHom.onTheory mllMixTheory :=
    Theory.Model.mono M.is_model Set.subset_union_left
  let : mllMixLang.Structure M := mllMixToEmptyLHom.reduct M
  have hReduct : (M : Type) ⊨ mllMixTheory :=
    (LHom.onTheory_model mllMixToEmptyLHom mllMixTheory).mp hBase
  obtain ⟨_, _, hBot, _, _, _, _, _, _⟩ := (model_mllMixTheory_iff M).mp hReduct
  have hEmpty : mllEmptyProvable (mllEmptySeq M) :=
    (realize_mllRuleEmptySeq M).mp
      (Theory.realize_sentence_of_mem mllMixEmptyTheory (Set.mem_union_right _ (by simp)))
  have hIdL : ∀ x : M, mllEmptyComma (mllEmptySeq M) x = x :=
    (realize_mllCommaEmptyLeft M).mp
      (Theory.realize_sentence_of_mem mllMixEmptyTheory (Set.mem_union_right _ (by simp)))
  have hStep : mllEmptyProvable (mllEmptyComma (mllEmptySeq M) (mllEmptyBot M)) :=
    hBot (mllEmptySeq M) hEmpty
  rw [hIdL] at hStep
  exact (realize_mllEmptyProvBot M).mpr hStep

end Papers.arxiv_2309_13796
