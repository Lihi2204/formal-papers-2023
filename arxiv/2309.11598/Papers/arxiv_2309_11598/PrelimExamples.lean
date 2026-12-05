module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.Basic
public import PaperLib.ModelTheory.LinearOrder.DenseOrder
public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.ExistentialDomination
public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.QuantifierElimination

import all PaperLib.ModelTheory.Stability.MutualAlgebraicity.Basic

/-!
# Preliminary Section 2 Definitions, Theorems, and Examples

This module formalizes the Section 2 definitions, quantifier elimination theorems, and examples on
definitional equivalence, syntactic formula translation, mutual algebraicity, and quantifier
elimination from Patrick Lutz and James Walsh, *"A theory satisfying a strong version of
Tennenbaum's theorem"* (`arXiv:2309.11598v1`), under standard Lean axioms (the Section 5.1
bi-interpretability counterexample is formalized in
`Papers/arxiv_2309_11598/BiInterpretabilityExample.lean`):

1. **Definitional extension and equivalence (Definitions 2.1–2.2) & integer arithmetic
   (`intAddLang`, `intSubLang`, `intAddSubLang`, `intMulLang`, Example 2.3)**:
   `IsDefinitionalExtension`, `AreDefinitionallyEquivalent`, and proofs that
   $\mathrm{Th}(\mathbb{Z}, +, -)$ is a definitional extension of both $\mathrm{Th}(\mathbb{Z}, +)$
   and $\mathrm{Th}(\mathbb{Z}, -)$ while $\mathrm{Th}(\mathbb{Z}, +)$ and
   $\mathrm{Th}(\mathbb{Z}, \times)$ are not definitionally equivalent.
2. **Syntactic translation of nested function equations (`ffEqfSentence`, `ffEqfTargetSentence`,
   Example 2.4)**:
   under `Theory.mkDefinitionalInterp`, the syntactic translation of $\forall x, y\, (f(f(x)) =
   f(y))$ is logically equivalent to $\forall x, y\, \exists z_1, z_2, z_3\, (\phi_f(x, z_1) \land
   \phi_f(z_1, z_2) \land \phi_f(y, z_3) \land z_2 = z_3)$.
3. **Mutual algebraicity (Definitions 2.5, 2.7) vs. extra variables over $(\mathbb{N}, +)$
   (Example 2.6)**:
   `IsMutuallyAlgebraicFormula`, `IsMutuallyAlgebraicStructure`; $x_0 = x_1 + 5$
   (`eqAddFiveFormula`) is mutually algebraic with bound $1$, whereas $x_0 = (x_1 + x_2) + 5$
   (`eqAddTwoFiveFormula`) is not mutually algebraic over $(\mathbb{N}, +)$.
4. **$(\mathbb{N}, \mathrm{Succ})$ vs. $(\mathbb{Q}, \le)$ (Example 2.8) & quantifier elimination
   for mutually algebraic structures (Theorems 2.9–2.10, Lemmas 2.11–2.12)**:
   $(\mathbb{N}, \mathrm{Succ})$ eliminates quantifiers with $0$ or $\mathbb{N}$-parameters (failing
   parameter-free QE over bare `unarySuccLanguage`) and is mutually algebraic; $(\mathbb{Q}, \le)$
   has quantifier elimination, yet $x_0 \le x_1$ (`ratLeFormula`) is not equivalent to any Boolean
   combination of mutually algebraic formulas and $(\mathbb{Q}, \le)$ is not mutually algebraic;
   plus 1-to-1 recalls of Laskowski's existential QE theorem (`exists_isBCExistentialQFMA`),
   existential QF-MA domination (`exists_exQF_isMutuallyAlgebraic_of_imp`), Laskowski–Terry's
   disjoint-tuple conjunction lemma (`isMutuallyAlgebraic_posConj_of_pairwiseDisjoint`), and
   Laskowski's $\Delta$-system lemma (`exists_pairwiseDisjoint_of_infinite`).

## Source correspondence

- Source: `main.tex` (`arXiv:2309.11598v1`).
- §2.1 Definition 2.1 (`L240–251`): `IsDefinitionalExtension`.
- §2.1 Definition 2.2 (`L253–255`): `AreDefinitionallyEquivalent`.
- §2.1 Example 2.3 (`L259–261`): `areDefinitionallyEquivalent_thIntAdd_thIntSub`,
  `not_areDefinitionallyEquivalent_thIntAdd_thIntMul`.
- §2.1 Example 2.4 (`L277–279`): `realize_translateSentence_ffEqfSentence_iff`,
  `models_translatedSentence_ffEqfSentence_iff`.
- §2.2 Definition 2.5 (`L287–289`): `IsMutuallyAlgebraicFormula`.
- §2.2 Example 2.6 (`L293–295`): `isMutuallyAlgebraicWithBound_eqAddFive`,
  `not_isMutuallyAlgebraic_eqAddTwoFive`.
- §2.2 Definition 2.7 (`L297–299`): `IsMutuallyAlgebraicStructure`.
- §2.2 Example 2.8 (`L301–303`): `hasQuantifierElimination_nat_succ_zero`,
  `hasQuantifierElimination_nat_succ_params`, `isMutuallyAlgebraic_natSucc`,
  `hasQuantifierElimination_ratOrder`, `not_exists_isBC_ratLeFormula`,
  `not_isMutuallyAlgebraic_ratOrder`.
- §2.3 Theorem 2.9 (`\label{thm:qe2}`, `L314–317`): `exists_isBCExistentialQFMA`.
- §2.3 Theorem 2.10 (`\label{thm:qe1}`, `L319–322`): `exists_exQF_isMutuallyAlgebraic_of_imp`.
- §2.3 Lemma 2.11 (`\label{lemma:ma1}`, `L326–335`):
  `isMutuallyAlgebraic_posConj_of_pairwiseDisjoint`.
- §2.3 Lemma 2.12 (`\label{lemma:ma2}`, `L339–342`): `exists_pairwiseDisjoint_of_infinite`.

## Formalization notes

See `Papers/arxiv_2309_11598/README.md` (`## Formalization Notes`) for details on Example 2.4 and
Example 2.8 (`not_hasQuantifierElimination_nat_succ` vs.
`hasQuantifierElimination_nat_succ_zero` and `hasQuantifierElimination_nat_succ_params`).
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language

universe u v u' v' u'' v'' w u'''

/-! ### 0. Recalls of Section 2 Definitions and Theorems (`PaperLib`) -/

section Section2Recalls

/-- **Definition 2.1** (`main.tex` L240–251): `T'` is a definitional extension of `T` along
`ι : L →ᴸ L'`. -/
abbrev IsDefinitionalExtension {L : Language.{u, v}} {L' : Language.{u', v'}}
    (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) : Prop :=
  Theory.IsDefinitionalExtension ι T T'

/-- **Definition 2.2** (`main.tex` L253–255): `T₁` and `T₂` are definitionally equivalent. -/
abbrev AreDefinitionallyEquivalent {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  Theory.AreDefinitionallyEquivalent T₁ T₂

/-- **Definition 2.5** (`main.tex` L287–289): `φ` is mutually algebraic over `M`. -/
abbrev IsMutuallyAlgebraicFormula {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {α : Type u'''} (φ : L[[M]].Formula α) : Prop :=
  Formula.IsMutuallyAlgebraic M φ

/-- **Definition 2.7** (`main.tex` L297–299): `M` is a mutually algebraic `L`-structure. -/
abbrev IsMutuallyAlgebraicStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Structure.IsMutuallyAlgebraic L M

/-- **Theorem 2.9 (`\label{thm:qe2}`, Laskowski 2009 Theorem 4.2)**: every formula over a
mutually algebraic structure `M` is equivalent over `M` to a Boolean combination of existential
formulas with quantifier-free mutually algebraic matrices. -/
theorem exists_isBCExistentialQFMA {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hMA : Structure.IsMutuallyAlgebraic L M) {n : ℕ} (φ : L[[M]].Formula (Fin n)) :
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧ Formula.IsBCExistentialQFMA M ψ :=
  Structure.exists_isBCExistentialQFMA hMA φ

/-- **Theorem 2.10**: if `M` is mutually algebraic and `φ(x̄)` is mutually
algebraic over `M`, then `φ(x̄)` is implied over `M` by an existential formula `∃ ȳ, θ(x̄, ȳ)`
that is mutually algebraic over `M` and has quantifier-free matrix `θ`. -/
theorem exists_exQF_isMutuallyAlgebraic_of_imp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hMA : Structure.IsMutuallyAlgebraic L M) {n : ℕ} {φ : L[[M]].Formula (Fin n)}
    (hφ : Formula.IsMutuallyAlgebraic M φ) :
    ∃ (k : ℕ) (θ : L[[M]].Formula (Fin n ⊕ Fin k)),
      θ.IsQF ∧
      Formula.IsMutuallyAlgebraic M (θ.iExs (Fin k)) ∧
      (∀ a : Fin n → M, φ.Realize a → (θ.iExs (Fin k)).Realize a) :=
  Formula.exists_exQF_isMutuallyAlgebraic_of_imp hMA hφ

/-- **Lemma 2.11 (`\label{lemma:ma1}`, Laskowski–Terry Lemma A.1)**: dropping negated conjuncts
from a mutually algebraic conjunction whose satisfaction set contains an infinite pairwise
disjoint family of tuples leaves a mutually algebraic positive conjunction. -/
theorem isMutuallyAlgebraic_posConj_of_pairwiseDisjoint {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ}
    (pos neg : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n)))
    (hposMA : ∀ e ∈ pos, Formula.IsMutuallyAlgebraic M e.2.1)
    (hnegMA : ∀ e ∈ neg, Formula.IsMutuallyAlgebraic M e.2.1)
    (hfullMA : Formula.IsMutuallyAlgebraic M
      ((BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel e.2.2) :
          L[[M]].Formula (Fin n)) ⊓
       (BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel e.2.2)) :
          L[[M]].Formula (Fin n))))
    (hdisj : ∃ f : ℕ → (Fin n → M),
      (∀ t : ℕ, Formula.Realize
        ((BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel e.2.2) :
            L[[M]].Formula (Fin n)) ⊓
         (BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel e.2.2)) :
            L[[M]].Formula (Fin n))) (f t)) ∧
      ∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → ∀ i₁ i₂ : Fin n, f t₁ i₁ ≠ f t₂ i₂) :
    Formula.IsMutuallyAlgebraic M
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel e.2.2) :
        L[[M]].Formula (Fin n)) := by
  obtain ⟨f, hfSat, hfDisj⟩ := hdisj
  exact Formula.isMutuallyAlgebraic_posConj_of_pairwiseDisjoint
    pos neg hposMA hnegMA hfullMA f hfSat hfDisj

/-- **Lemma 2.12 (`\label{lemma:ma2}`, Laskowski 2009 Lemma 3.1)**: any mutually algebraic
formula with infinitely many realizations admits an infinite pairwise disjoint sequence of
realizing tuples. -/
theorem exists_pairwiseDisjoint_of_infinite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : Formula.IsMutuallyAlgebraic M φ)
    (hinf : {a : Fin n → M | φ.Realize a}.Infinite) :
    ∃ f : ℕ → (Fin n → M),
      (∀ t : ℕ, φ.Realize (f t)) ∧
      ∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → ∀ i₁ i₂ : Fin n, f t₁ i₁ ≠ f t₂ i₂ :=
  Formula.exists_pairwiseDisjoint_of_infinite hφ hinf

end Section2Recalls

/-! ### 1. Integer Arithmetic Signatures and Definitional Equivalence -/

/-- Function symbols of `intAddLang`: a single binary addition symbol. -/
inductive IntAddFunc : ℕ → Type
  /-- Binary addition symbol. -/
  | add : IntAddFunc 2
  deriving DecidableEq

/-- Function symbols of `intSubLang`: a single binary subtraction symbol. -/
inductive IntSubFunc : ℕ → Type
  /-- Binary subtraction symbol. -/
  | sub : IntSubFunc 2
  deriving DecidableEq

/-- Function symbols of `intMulLang`: a single binary multiplication symbol. -/
inductive IntMulFunc : ℕ → Type
  /-- Binary multiplication symbol. -/
  | mul : IntMulFunc 2
  deriving DecidableEq

/-- Function symbols of `intAddSubLang`: binary addition and subtraction symbols. -/
inductive IntAddSubFunc : ℕ → Type
  /-- Binary addition symbol. -/
  | add : IntAddSubFunc 2
  /-- Binary subtraction symbol. -/
  | sub : IntAddSubFunc 2
  deriving DecidableEq

/-- First-order language with a single binary function symbol for integer addition. -/
@[reducible, expose] def intAddLang : Language.{0, 0} := ⟨IntAddFunc, fun _ ↦ Empty⟩

/-- First-order language with a single binary function symbol for integer subtraction. -/
@[reducible, expose] def intSubLang : Language.{0, 0} := ⟨IntSubFunc, fun _ ↦ Empty⟩

/-- First-order language with a single binary function symbol for integer multiplication. -/
@[reducible, expose] def intMulLang : Language.{0, 0} := ⟨IntMulFunc, fun _ ↦ Empty⟩

/-- First-order language with binary function symbols for integer addition and subtraction. -/
@[reducible, expose] def intAddSubLang : Language.{0, 0} := ⟨IntAddSubFunc, fun _ ↦ Empty⟩

/-- Standard `intAddLang`-structure on `ℤ` interpreting `IntAddFunc.add` as `(· + ·)`. -/
instance instStructureIntAdd : intAddLang.Structure ℤ where
  funMap | .add, x => x 0 + x 1
  RelMap r := Empty.elim r

/-- Standard `intSubLang`-structure on `ℤ` interpreting `IntSubFunc.sub` as `(· - ·)`. -/
instance instStructureIntSub : intSubLang.Structure ℤ where
  funMap | .sub, x => x 0 - x 1
  RelMap r := Empty.elim r

/-- Standard `intMulLang`-structure on `ℤ` interpreting `IntMulFunc.mul` as `(· * ·)`. -/
instance instStructureIntMul : intMulLang.Structure ℤ where
  funMap | .mul, x => x 0 * x 1
  RelMap r := Empty.elim r

/-- Standard `intAddSubLang`-structure on `ℤ` interpreting `add` and `sub` as `+` and `-`. -/
instance instStructureIntAddSub : intAddSubLang.Structure ℤ where
  funMap
    | .add, x => x 0 + x 1
    | .sub, x => x 0 - x 1
  RelMap r := Empty.elim r

/-- Complete theory $\mathrm{Th}(\mathbb{Z}, +)$ of the integers with addition. -/
@[expose] def thIntAdd : intAddLang.Theory := intAddLang.completeTheory ℤ

/-- Complete theory $\mathrm{Th}(\mathbb{Z}, -)$ of the integers with subtraction. -/
@[expose] def thIntSub : intSubLang.Theory := intSubLang.completeTheory ℤ

/-- Complete theory $\mathrm{Th}(\mathbb{Z}, \times)$ of the integers with multiplication. -/
@[expose] def thIntMul : intMulLang.Theory := intMulLang.completeTheory ℤ

/-- Complete theory $\mathrm{Th}(\mathbb{Z}, +, -)$ of the integers with addition and
subtraction. -/
@[expose] def thIntAddSub : intAddSubLang.Theory := intAddSubLang.completeTheory ℤ

/-- Signature inclusion `intAddLang →ᴸ intAddSubLang`. -/
def intAddToAddSub : intAddLang →ᴸ intAddSubLang where
  onFunction {_} f := match f with | .add => IntAddSubFunc.add
  onRelation {_} r := Empty.elim r

/-- Signature inclusion `intSubLang →ᴸ intAddSubLang`. -/
def intSubToAddSub : intSubLang →ᴸ intAddSubLang where
  onFunction {_} f := match f with | .sub => IntAddSubFunc.sub
  onRelation {_} r := Empty.elim r

/-- `ℤ` under `instStructureIntAddSub` expands `instStructureIntAdd` along `intAddToAddSub`. -/
instance instIsExpansionOnIntAddToAddSub : intAddToAddSub.IsExpansionOn ℤ where
  map_onFunction f _ := by cases f; rfl
  map_onRelation r _ := Empty.elim r

/-- `ℤ` under `instStructureIntAddSub` expands `instStructureIntSub` along `intSubToAddSub`. -/
instance instIsExpansionOnIntSubToAddSub : intSubToAddSub.IsExpansionOn ℤ where
  map_onFunction f _ := by cases f; rfl
  map_onRelation r _ := Empty.elim r

private lemma completeTheory_models_sentence_iff {L : Language.{u, v}} (M : Type w)
    [L.Structure M] [Nonempty M] (σ : L.Sentence) :
    L.completeTheory M ⊨ᵇ σ ↔ M ⊨ σ :=
  ⟨fun h ↦ h.realize_sentence M,
    fun h ↦ Theory.models_sentence_of_mem (mem_completeTheory.mpr h)⟩

private def subDefInAdd : intAddLang.Formula (Fin 2 ⊕ Fin 1) :=
  (Term.func IntAddFunc.add ![Term.var (Sum.inl 1), Term.var (Sum.inr 0)]).equal
    (Term.var (Sum.inl 0))

private def subTerm {α : Type*} (t₁ t₂ : intSubLang.Term α) : intSubLang.Term α :=
  Term.func IntSubFunc.sub ![t₁, t₂]

private def addDefInSub : intSubLang.Formula (Fin 2 ⊕ Fin 1) :=
  (subTerm (Term.var (Sum.inl 0))
    (subTerm (subTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 0)))
      (Term.var (Sum.inl 1)))).equal (Term.var (Sum.inr 0))

/-- $\mathrm{Th}(\mathbb{Z}, +, -)$ is a definitional extension of $\mathrm{Th}(\mathbb{Z}, +)$
along `intAddToAddSub`, defining $x_0 - x_1 = y$ via $x_1 + y = x_0$. -/
theorem isDefinitionalExtension_intAdd_intAddSub :
    Theory.IsDefinitionalExtension intAddToAddSub thIntAdd thIntAddSub := by
  refine ⟨⟨fun {n} {f g} _ ↦ by cases f; cases g; rfl, fun {n} {r} ↦ Empty.elim r⟩, ?_, ?_, ?_,
    fun {n} r ↦ Empty.elim r⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    change intAddToAddSub.onSentence σ ∈ intAddSubLang.completeTheory ℤ
    rwa [mem_completeTheory, LHom.realize_onSentence]
  · intro σ
    change intAddSubLang.completeTheory ℤ ⊨ᵇ intAddToAddSub.onSentence σ ↔
      intAddLang.completeTheory ℤ ⊨ᵇ σ
    rw [completeTheory_models_sentence_iff, completeTheory_models_sentence_iff,
      LHom.realize_onSentence]
  · intro n f; match n, f with
    | 2, IntAddSubFunc.add =>
      refine ⟨funGraphFormula (L := intAddLang) IntAddFunc.add, ?_⟩
      change intAddSubLang.completeTheory ℤ ⊨ᵇ
        (funGraphFormula (L := intAddSubLang)
          (intAddToAddSub.onFunction (IntAddFunc.add : intAddLang.Functions 2))).iff
        (intAddToAddSub.onFormula (funGraphFormula (L := intAddLang) IntAddFunc.add))
      rw [← onFormula_funGraphFormula]
      exact Theory.models_formula_iff.2 fun _ _ ↦ by rw [Formula.realize_iff]
    | 2, IntAddSubFunc.sub =>
      refine ⟨subDefInAdd, Theory.models_formula_of_models_univCloseFinAddOne
        (Theory.models_sentence_of_mem ?_)⟩
      change univCloseFinAddOne ((funGraphFormula (L := intAddSubLang) IntAddSubFunc.sub).iff
        (intAddToAddSub.onFormula subDefInAdd)) ∈ intAddSubLang.completeTheory ℤ
      rw [mem_completeTheory, realize_univCloseFinAddOne]; intro x y
      rw [Formula.realize_iff, realize_funGraphFormula, LHom.realize_onFormula]
      have hsub : @Structure.funMap intAddSubLang ℤ _ 2 IntAddSubFunc.sub x = x 0 - x 1 := rfl
      have hadd : subDefInAdd.Realize (Sum.elim x fun _ ↦ y) ↔ x 1 + y = x 0 := by
        simp [subDefInAdd, Term.realize]; rfl
      rw [hsub, hadd]; omega

/-- $\mathrm{Th}(\mathbb{Z}, +, -)$ is a definitional extension of $\mathrm{Th}(\mathbb{Z}, -)$
along `intSubToAddSub`, defining $x_0 + x_1 = y$ via $x_0 - ((x_0 - x_0) - x_1) = y$. -/
theorem isDefinitionalExtension_intSub_intAddSub :
    Theory.IsDefinitionalExtension intSubToAddSub thIntSub thIntAddSub := by
  refine ⟨⟨fun {n} {f g} _ ↦ by cases f; cases g; rfl, fun {n} {r} ↦ Empty.elim r⟩, ?_, ?_, ?_,
    fun {n} r ↦ Empty.elim r⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    change intSubToAddSub.onSentence σ ∈ intAddSubLang.completeTheory ℤ
    rwa [mem_completeTheory, LHom.realize_onSentence]
  · intro σ
    change intAddSubLang.completeTheory ℤ ⊨ᵇ intSubToAddSub.onSentence σ ↔
      intSubLang.completeTheory ℤ ⊨ᵇ σ
    rw [completeTheory_models_sentence_iff, completeTheory_models_sentence_iff,
      LHom.realize_onSentence]
  · intro n f; match n, f with
    | 2, IntAddSubFunc.sub =>
      refine ⟨funGraphFormula (L := intSubLang) IntSubFunc.sub, ?_⟩
      change intAddSubLang.completeTheory ℤ ⊨ᵇ
        (funGraphFormula (L := intAddSubLang)
          (intSubToAddSub.onFunction (IntSubFunc.sub : intSubLang.Functions 2))).iff
        (intSubToAddSub.onFormula (funGraphFormula (L := intSubLang) IntSubFunc.sub))
      rw [← onFormula_funGraphFormula]
      exact Theory.models_formula_iff.2 fun _ _ ↦ by rw [Formula.realize_iff]
    | 2, IntAddSubFunc.add =>
      refine ⟨addDefInSub, Theory.models_formula_of_models_univCloseFinAddOne
        (Theory.models_sentence_of_mem ?_)⟩
      change univCloseFinAddOne ((funGraphFormula (L := intAddSubLang) IntAddSubFunc.add).iff
        (intSubToAddSub.onFormula addDefInSub)) ∈ intAddSubLang.completeTheory ℤ
      rw [mem_completeTheory, realize_univCloseFinAddOne]; intro x y
      rw [Formula.realize_iff, realize_funGraphFormula, LHom.realize_onFormula]
      have hadd : @Structure.funMap intAddSubLang ℤ _ 2 IntAddSubFunc.add x = x 0 + x 1 := rfl
      have hdef : addDefInSub.Realize (Sum.elim x fun _ ↦ y) ↔ x 0 - (x 0 - x 0 - x 1) = y := by
        simp only [addDefInSub, subTerm, Formula.Realize, Term.equal,
          BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
          Term.realize_func, Term.realize_var]; rfl
      rw [hadd, hdef]; omega

/-- $\mathrm{Th}(\mathbb{Z}, +)$ and $\mathrm{Th}(\mathbb{Z}, -)$ are definitionally equivalent. -/
theorem areDefinitionallyEquivalent_thIntAdd_thIntSub :
    Theory.AreDefinitionallyEquivalent thIntAdd thIntSub :=
  ⟨intAddSubLang, intAddToAddSub, intSubToAddSub, thIntAddSub,
    isDefinitionalExtension_intAdd_intAddSub, isDefinitionalExtension_intSub_intAddSub⟩

private def intAddNegEquiv : ℤ ≃[intAddLang] ℤ where
  toEquiv := Equiv.neg ℤ
  map_fun' {n} f x := by cases f; change -(x 0 + x 1) = -x 0 + -x 1; omega
  map_rel' {n} r := Empty.elim r

private def intMulZeroOneSentence : intMulLang.Sentence :=
  let mulT (a b : intMulLang.Term (Empty ⊕ Fin 3)) : intMulLang.Term (Empty ⊕ Fin 3) :=
    Term.func IntMulFunc.mul ![a, b]
  let ne01 : intMulLang.BoundedFormula Empty 2 :=
    ∼((&0 : intMulLang.Term (Empty ⊕ Fin 2)).bdEqual &1)
  let zeroAx : intMulLang.BoundedFormula Empty 2 :=
    ((mulT &0 &2).bdEqual &0 ⊓ (mulT &2 &0).bdEqual &0).all
  let oneAx : intMulLang.BoundedFormula Empty 2 :=
    ((mulT &1 &2).bdEqual &2 ⊓ (mulT &2 &1).bdEqual &2).all
  (ne01 ⊓ (zeroAx ⊓ oneAx)).ex.ex

private lemma realize_intMulZeroOneSentence {M : Type*} [intMulLang.Structure M] :
    M ⊨ intMulZeroOneSentence ↔
      ∃ z₀ e₁ : M, z₀ ≠ e₁ ∧
        (∀ x : M,
          Structure.funMap (L := intMulLang) IntMulFunc.mul ![z₀, x] = z₀ ∧
          Structure.funMap (L := intMulLang) IntMulFunc.mul ![x, z₀] = z₀) ∧
        (∀ x : M,
          Structure.funMap (L := intMulLang) IntMulFunc.mul ![e₁, x] = x ∧
          Structure.funMap (L := intMulLang) IntMulFunc.mul ![x, e₁] = x) := by
  simp only [intMulZeroOneSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize_func, Function.comp_apply, Term.realize_var,
    Sum.elim_inr]
  refine exists_congr fun z₀ ↦ exists_congr fun e₁ ↦ ?_
  have p2 (u v : intMulLang.Term (Empty ⊕ Fin 3)) (env : Empty ⊕ Fin 3 → M) :
      (fun i : Fin 2 ↦ Term.realize (L := intMulLang) env (![u, v] i)) =
        ![Term.realize (L := intMulLang) env u, Term.realize (L := intMulLang) env v] := by
    ext i; fin_cases i <;> rfl
  simp [p2, Fin.snoc]

/-- $\mathrm{Th}(\mathbb{Z}, +)$ and $\mathrm{Th}(\mathbb{Z}, \times)$ are not definitionally
equivalent: any parameter-free definition of a model of $\mathrm{Th}(\mathbb{Z}, \times)$ on
$(\mathbb{Z}, +)$ is invariant under $x \mapsto -x$, forcing both the multiplicative zero and
multiplicative identity to equal $0$. -/
theorem not_areDefinitionallyEquivalent_thIntAdd_thIntMul :
    ¬ Theory.AreDefinitionallyEquivalent thIntAdd thIntMul := by
  rintro ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩
  have hStd : ℤ ⊨ intMulZeroOneSentence :=
    realize_intMulZeroOneSentence.mpr ⟨0, 1, by decide,
      fun x ↦ ⟨Int.zero_mul x, Int.mul_zero x⟩, fun x ↦ ⟨Int.one_mul x, Int.mul_one x⟩⟩
  have _ : ℤ ⊨ thIntAdd := inferInstanceAs (ℤ ⊨ intAddLang.completeTheory ℤ)
  let S₂ : intMulLang.Structure ℤ := Theory.translatedStructure h₂ h₁ ℤ
  have hModMul : @Theory.Model intMulLang ℤ S₂ thIntMul := Theory.translatedStructure_models h₂ h₁ ℤ
  have hInterp := Theory.definitionalInterp_interprets h₂ h₁ ℤ
  let mulS₂ (a b : ℤ) : ℤ := @Structure.funMap intMulLang ℤ S₂ 2 IntMulFunc.mul ![a, b]
  have hNegHom (a b : ℤ) : mulS₂ (-a) (-b) = -(mulS₂ a b) := by
    let φ := (Theory.definitionalInterp h₂ h₁).funFormula IntMulFunc.mul
    have hy : Formula.Realize φ (Sum.elim ![a, b] fun _ ↦ mulS₂ a b) :=
      (hInterp.funFormula_iff IntMulFunc.mul ![a, b] (mulS₂ a b)
        (fun _ ↦ by simp) (by simp)).mpr rfl
    have hiff := StrongHomClass.realize_formula (g := intAddNegEquiv) φ
      (v := Sum.elim ![a, b] fun _ ↦ mulS₂ a b)
    have hneg := hiff.mpr hy
    have hcomp : (intAddNegEquiv ∘ Sum.elim ![a, b] fun _ : Fin 1 ↦ mulS₂ a b) =
        Sum.elim ![-a, -b] fun _ ↦ -(mulS₂ a b) := by
      ext u; rcases u with i | j
      · fin_cases i <;> rfl
      · rw [Fin.eq_zero j]; rfl
    rw [hcomp] at hneg
    simpa [mulS₂] using (hInterp.funFormula_iff IntMulFunc.mul ![-a, -b] (-(mulS₂ a b))
      (fun _ ↦ by simp) (by simp)).mp hneg
  have hS₂Sent : @Sentence.Realize intMulLang ℤ S₂ intMulZeroOneSentence :=
    (@realize_iff_of_model_completeTheory intMulLang ℤ ℤ instStructureIntMul S₂ hModMul
      intMulZeroOneSentence).mpr hStd
  obtain ⟨z₀, e₁, hne, hz, he⟩ := (@realize_intMulZeroOneSentence ℤ S₂).mp hS₂Sent
  have hz_eq : z₀ = 0 := by
    have h1 : mulS₂ (-z₀) z₀ = -z₀ := by simpa [mulS₂, (hz (-z₀)).1] using hNegHom z₀ (-z₀)
    have h2 : mulS₂ (-z₀) z₀ = z₀ := (hz (-z₀)).2
    omega
  have he_eq : e₁ = 0 := by
    have h1 : mulS₂ (-e₁) e₁ = e₁ := by simpa [mulS₂, (he (-e₁)).1] using hNegHom e₁ (-e₁)
    have h2 : mulS₂ (-e₁) e₁ = -e₁ := (he (-e₁)).2
    omega
  exact hne (hz_eq.trans he_eq.symm)

/-! ### 2. Syntactic Formula Translation of $\forall x, y\, (f(f(x)) = f(y))$ -/

section FormulaTranslation

/-- Sentence $\forall x, y\, (f(f(x)) = f(y))$ for a unary function symbol `f : L.Functions 1`. -/
@[expose] def ffEqfSentence {L : Language.{u, v}} (f : L.Functions 1) : L.Sentence :=
  (((Term.func f ![Term.func f ![&0] ]).bdEqual
    (Term.func f ![&1]) : L.BoundedFormula Empty 2).all).all

/-- Definitional unfolding of `ffEqfSentence`. -/
lemma ffEqfSentence_def {L : Language.{u, v}} (f : L.Functions 1) :
    ffEqfSentence f =
      (((Term.func f ![Term.func f ![&0] ]).bdEqual
        (Term.func f ![&1]) : L.BoundedFormula Empty 2).all).all := rfl

/-- Satisfaction of `ffEqfSentence f` in an `L`-structure `M`. -/
@[simp, grind =]
theorem realize_ffEqfSentence {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (f : L.Functions 1) :
    M ⊨ ffEqfSentence f ↔
      ∀ x y : M, Structure.funMap f ![Structure.funMap f ![x] ] = Structure.funMap f ![y] := by
  simp only [ffEqfSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize_func, Function.comp_apply]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  have eqVec (a : M) : (fun _ : Fin 1 ↦ a) = ![a] := by ext i; rw [Fin.eq_zero i]; rfl
  simp [Fin.snoc, eqVec]

/-- Explicit target sentence
$\forall x, y\, \exists z_1, z_2, z_3\, (\phi_f(x, z_1) \land \phi_f(z_1, z_2) \land
  \phi_f(y, z_3) \land z_2 = z_3)$ in `L'` associated to `φ_f : L'.Formula (Fin 1 ⊕ Fin 1)`. -/
@[expose] def ffEqfTargetSentence {L' : Language.{u', v'}} (φ_f : L'.Formula (Fin 1 ⊕ Fin 1)) :
    L'.Sentence :=
  let step (i j : Fin 5) : L'.BoundedFormula Empty 5 :=
    BoundedFormula.relabelVars (Sum.elim (fun _ ↦ Sum.inr i) (fun _ ↦ Sum.inr j)) φ_f
  let eq23 : L'.BoundedFormula Empty 5 := (&3 : L'.Term (Empty ⊕ Fin 5)).bdEqual &4
  (((((step 0 2 ⊓ step 2 3 ⊓ step 1 4 ⊓ eq23).ex).ex).ex).all).all

/-- Satisfaction of `ffEqfTargetSentence φ_f` in an `L'`-structure `M'`. -/
@[simp, grind =]
theorem realize_ffEqfTargetSentence {L' : Language.{u', v'}} {M' : Type w} [L'.Structure M']
    (φ_f : L'.Formula (Fin 1 ⊕ Fin 1)) :
    M' ⊨ ffEqfTargetSentence φ_f ↔
      ∀ x y : M', ∃ z₁ z₂ z₃ : M',
        φ_f.Realize (Sum.elim ![x] ![z₁]) ∧
        φ_f.Realize (Sum.elim ![z₁] ![z₂]) ∧
        φ_f.Realize (Sum.elim ![y] ![z₃]) ∧
        z₂ = z₃ := by
  simp only [ffEqfTargetSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_relabelVars, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  have tupEq (i j : Fin 5) (d : Empty → M') (v : Fin 5 → M') :
      (Sum.elim d v ∘
        Sum.elim (fun _ : Fin 1 ↦ (Sum.inr i : Empty ⊕ Fin 5)) (fun _ ↦ Sum.inr j)) =
      Sum.elim ![v i] ![v j] := by
    ext u; rcases u with a | b
    · rw [Fin.eq_zero a]; rfl
    · rw [Fin.eq_zero b]; rfl
  refine exists_congr fun z₁ ↦ exists_congr fun z₂ ↦ exists_congr fun z₃ ↦ ?_
  simp only [tupEq, Formula.boundedFormula_realize_eq_realize, Fin.snoc]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

private lemma mkDefInterp_termFormulaEx_var {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M' : Type w} [L'.Structure M']
    (funDef : ∀ {n : ℕ}, L.Functions n → L'.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L.Relations n → L'.Formula (Fin n))
    {γ : Type*} (u : γ) (env : γ → M') (w : M') (d : Fin 0 → M') :
    ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx (Term.var u)).Realize
      (Sum.elim env fun _ ↦ w) d ↔ env u = w := by
  rw [SyntacticInterpretation.termFormulaEx_var, BoundedFormula.realize_relabelVars]
  have hc : (Sum.elim (Sum.elim env fun _ : Fin 1 ↦ w) d ∘
      Fin.cases (Sum.inl (Sum.inl u)) (fun _ : Fin 1 ↦ Sum.inl (Sum.inr 0))) =
      Fin.cases (env u) (fun _ ↦ w) := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hc]
  simp [Theory.mkDefinitionalInterp_eqFormula, Term.realize,
    show (Fin.cases (env u) (fun _ : Fin 1 ↦ w) (1 : Fin 2) : M') = w from rfl]

private lemma mkDefInterp_termFormulaEx_unary {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M' : Type w} [L'.Structure M'] (f : L.Functions 1)
    (funDef : ∀ {n : ℕ}, L.Functions n → L'.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L.Relations n → L'.Formula (Fin n))
    {γ : Type*} (t : L.Term γ) (env : γ → M') (w : M') (d : Fin 0 → M') :
    ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx (Term.func f ![t])).Realize
      (Sum.elim env fun _ ↦ w) d ↔
      ∃ z : M',
        ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx t).Realize
          (Sum.elim env fun _ ↦ z) d ∧
        (funDef f).Realize (Sum.elim ![z] ![w]) := by
  rw [SyntacticInterpretation.termFormulaEx_func,
    Subsingleton.elim d default, Formula.boundedFormula_realize_eq_realize,
    BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_relabelVars,
    Theory.mkDefinitionalInterp_domFormula, Theory.mkDefinitionalInterp_funFormula,
    BoundedFormula.realize_top, true_and]
  have hcL (zs : Fin 1 → M') : (Sum.elim (Sum.elim env fun _ : Fin 1 ↦ w) zs ∘
      Sum.elim (fun x : γ ↦ Sum.inl (Sum.inl x)) (fun _ : Fin 1 ↦ Sum.inr 0)) =
      Sum.elim env fun _ ↦ zs 0 := by ext a; rcases a with _ | _ <;> rfl
  have hcR (zs : Fin 1 → M') : (Sum.elim (Sum.elim env fun _ : Fin 1 ↦ w) zs ∘
      Sum.elim (fun i : Fin 1 ↦ Sum.inr i) (fun _ : Fin 1 ↦ Sum.inl (Sum.inr 0))) =
      Sum.elim ![zs 0] ![w] := by
    ext a; rcases a with i | j
    · rw [Fin.eq_zero i]; rfl
    · rw [Fin.eq_zero j]; rfl
  constructor
  · rintro ⟨zs, ht, hf⟩
    have h0 := ht 0
    rw [hcL zs, Matrix.cons_val_zero] at h0
    rw [hcR zs, Formula.boundedFormula_realize_eq_realize] at hf
    exact ⟨zs 0, h0, hf⟩
  · rintro ⟨z, ht, hf⟩
    refine ⟨![z], fun i ↦ ?_, ?_⟩
    · rw [Fin.eq_zero i, Matrix.cons_val_zero, hcL ![z] ]; exact ht
    · rw [hcR ![z], Formula.boundedFormula_realize_eq_realize]; exact hf

/-- Under any full-domain identity-equality syntactic interpretation `Theory.mkDefinitionalInterp`,
the syntactic translation of $\forall x, y\, (f(f(x)) = f(y))$ holds in `M'` if and only if
`ffEqfTargetSentence (funDef f)` holds in `M'`. -/
theorem realize_translateSentence_ffEqfSentence_iff {L : Language.{u, v}} {L' : Language.{u', v'}}
    (f : L.Functions 1)
    (funDef : ∀ {n : ℕ}, L.Functions n → L'.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L.Relations n → L'.Formula (Fin n))
    (M' : Type w) [L'.Structure M'] :
    M' ⊨ (Theory.mkDefinitionalInterp funDef relDef).translateSentence (ffEqfSentence f) ↔
      M' ⊨ ffEqfTargetSentence (funDef f) := by
  rw [realize_ffEqfTargetSentence]
  simp only [SyntacticInterpretation.translateSentence_def, ffEqfSentence_def, Sentence.Realize,
    Formula.Realize, SyntacticInterpretation.translateFormula_all, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_relabelVars,
    Theory.mkDefinitionalInterp_domFormula, BoundedFormula.realize_top, forall_true_left,
    Term.bdEqual, SyntacticInterpretation.translateFormula_equal_false,
    SyntacticInterpretation.tupleFormulaEx_def, Function.comp_id]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [Formula.boundedFormula_realize_eq_realize, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_relabelVars]
  let env : Empty ⊕ Fin 2 → M' :=
    Sum.elim default (Fin.snoc (Fin.snoc (default : Fin 0 → M') x) y)
  have hcTup (zs : Fin 2 → M') (r : Fin 2) : (Sum.elim env zs ∘
      Sum.elim (Sum.inl : Empty ⊕ Fin 2 → (Empty ⊕ Fin 2) ⊕ Fin 2) (fun _ : Fin 1 ↦ Sum.inr r)) =
      Sum.elim env fun _ ↦ zs r := by ext a; rcases a with _ | _ <;> rfl
  have hcEq (zs : Fin 2 → M') :
      (Sum.elim env zs ∘ (Sum.inr : Fin 2 → (Empty ⊕ Fin 2) ⊕ Fin 2)) = zs := rfl
  have hEnv0 : env (Sum.inr 0) = x := by simp [env, Fin.snoc]
  have hEnv1 : env (Sum.inr 1) = y := by simp [env, Fin.snoc]
  have hfc1 : Fin.cases (Term.func f ![Term.func f ![&0] ])
      (fun _ : Fin 1 ↦ (Term.func f ![&1] : L.Term (Empty ⊕ Fin 2))) 1 = Term.func f ![&1] := rfl
  constructor
  · rintro ⟨zs, hts, heq⟩
    have ht0 := (hts 0).2; have ht1 := (hts 1).2
    rw [Fin.cases_zero, hcTup, mkDefInterp_termFormulaEx_unary] at ht0
    rw [hfc1, hcTup, mkDefInterp_termFormulaEx_unary] at ht1
    obtain ⟨z₁, hz₁, hf₂⟩ := ht0
    obtain ⟨z₀, hz₀, hf₃⟩ := ht1
    rw [mkDefInterp_termFormulaEx_unary] at hz₁
    obtain ⟨u₀, hu₀, hf₁⟩ := hz₁
    change ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx
      (Term.var (Sum.inr 0))).Realize _ _ at hu₀
    change ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx
      (Term.var (Sum.inr 1))).Realize _ _ at hz₀
    rw [mkDefInterp_termFormulaEx_var, hEnv0] at hu₀
    rw [mkDefInterp_termFormulaEx_var, hEnv1] at hz₀
    subst hu₀ hz₀
    rw [hcEq, Theory.mkDefinitionalInterp_eqFormula] at heq
    exact ⟨z₁, zs 0, zs 1, hf₁, hf₂, hf₃, by simpa [Term.realize] using heq⟩
  · rintro ⟨z₁, z₂, z₃, hf₁, hf₂, hf₃, h23⟩
    refine ⟨![z₂, z₃], fun i ↦ ⟨by simp, ?_⟩, ?_⟩
    · fin_cases i
      · rw [Fin.zero_eta, Fin.cases_zero, hcTup, Matrix.cons_val_zero,
          mkDefInterp_termFormulaEx_unary]
        refine ⟨z₁, (mkDefInterp_termFormulaEx_unary _ _ _ _ _ _ _).mpr ⟨x, ?_, hf₁⟩, hf₂⟩
        change ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx
          (Term.var (Sum.inr 0))).Realize _ _
        rw [mkDefInterp_termFormulaEx_var, hEnv0]
      · rw [Fin.mk_one, hfc1, hcTup, Matrix.cons_val_one, mkDefInterp_termFormulaEx_unary]
        refine ⟨y, ?_, hf₃⟩
        change ((Theory.mkDefinitionalInterp funDef relDef).termFormulaEx
          (Term.var (Sum.inr 1))).Realize _ _
        rw [mkDefInterp_termFormulaEx_var, hEnv1]
    · rw [hcEq, Theory.mkDefinitionalInterp_eqFormula]
      simpa [Term.realize] using h23

/-- For any definitional equivalence witnessed by `h₁` and `h₂`, `Theory.translatedSentence h₁ h₂`
maps `ffEqfSentence f` to a sentence logically equivalent in `T₂` to
`ffEqfTargetSentence (Theory.chosenFunDef h₁ h₂ f)`. -/
theorem models_translatedSentence_ffEqfSentence_iff {L₁ : Language.{u, v}}
    {L₂ : Language.{u', v'}} {L'' : Language.{u'', v''}}
    {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T'' : L''.Theory}
    (h₁ : Theory.IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : Theory.IsDefinitionalExtension ι₂ T₂ T'')
    (f : L₁.Functions 1) :
    T₂ ⊨ᵇ (Theory.translatedSentence h₁ h₂ (ffEqfSentence f)).iff
      (ffEqfTargetSentence (Theory.chosenFunDef h₁ h₂ f)) := by
  rw [Theory.models_sentence_iff]
  intro M
  rw [Sentence.Realize, Formula.realize_iff, Theory.translatedSentence_def,
    Theory.definitionalInterp_def]
  exact realize_translateSentence_ffEqfSentence_iff f (Theory.chosenFunDef h₁ h₂)
    (Theory.chosenRelDef h₁ h₂) M

end FormulaTranslation

/-! ### 3. Mutual Algebraicity over $(\mathbb{N}, +)$: $x = y + 5$ vs. $x = y + z + 5$ -/

/-- Function symbols of `natAddLang`: a single binary addition symbol on `ℕ`. -/
inductive NatAddFunc : ℕ → Type
  /-- Binary addition symbol on `ℕ`. -/
  | add : NatAddFunc 2
  deriving DecidableEq

/-- First-order language with a single binary function symbol for addition on `ℕ`. -/
@[expose] def natAddLang : Language.{0, 0} := ⟨NatAddFunc, fun _ ↦ Empty⟩

/-- Standard `natAddLang`-structure on `ℕ` interpreting `NatAddFunc.add` as `(· + ·)`. -/
instance instStructureNatAdd : natAddLang.Structure ℕ where
  funMap | .add, x => x 0 + x 1
  RelMap r := Empty.elim r

private def natAddTerm {α : Type*} (t₁ t₂ : natAddLang[[ℕ]].Term α) : natAddLang[[ℕ]].Term α :=
  Term.func ((natAddLang.lhomWithConstants ℕ).onFunction NatAddFunc.add) ![t₁, t₂]

/-- The binary `natAddLang[[ℕ]]`-formula $x_0 = x_1 + 5$. -/
def eqAddFiveFormula : natAddLang[[ℕ]].Formula (Fin 2) :=
  (Term.var 0).equal (natAddTerm (Term.var 1) (natAddLang.con (5 : ℕ)).term)

/-- Realization of `eqAddFiveFormula` on `a : Fin 2 → ℕ` is `a 0 = a 1 + 5`. -/
@[simp, grind =]
theorem realize_eqAddFiveFormula (a : Fin 2 → ℕ) :
    eqAddFiveFormula.Realize a ↔ a 0 = a 1 + 5 := by
  simp [eqAddFiveFormula, natAddTerm, Term.realize, Constants.term]; rfl

/-- The formula $x_0 = x_1 + 5$ is mutually algebraic with bound $1$ over $(\mathbb{N}, +)$. -/
theorem isMutuallyAlgebraicWithBound_eqAddFive :
    Formula.IsMutuallyAlgebraicWithBound ℕ eqAddFiveFormula 1 :=
  Formula.fin2_unique_isMutuallyAlgebraicWithBound (fun x ↦ x - 5) (fun y ↦ y + 5)
    (fun a ha ↦ by rw [realize_eqAddFiveFormula] at ha; omega)
    (fun a ha ↦ by rw [realize_eqAddFiveFormula] at ha; exact ha)

/-- The formula $x_0 = x_1 + 5$ is mutually algebraic over $(\mathbb{N}, +)$. -/
theorem isMutuallyAlgebraic_eqAddFive :
    Formula.IsMutuallyAlgebraic ℕ eqAddFiveFormula :=
  isMutuallyAlgebraicWithBound_eqAddFive.isMutuallyAlgebraic

/-- The ternary `natAddLang[[ℕ]]`-formula $x_0 = (x_1 + x_2) + 5$. -/
def eqAddTwoFiveFormula : natAddLang[[ℕ]].Formula (Fin 3) :=
  (Term.var 0).equal
    (natAddTerm (natAddTerm (Term.var 1) (Term.var 2)) (natAddLang.con (5 : ℕ)).term)

/-- Realization of `eqAddTwoFiveFormula` on `a : Fin 3 → ℕ` is `a 0 = a 1 + a 2 + 5`. -/
@[simp, grind =]
theorem realize_eqAddTwoFiveFormula (a : Fin 3 → ℕ) :
    eqAddTwoFiveFormula.Realize a ↔ a 0 = a 1 + a 2 + 5 := by
  simp [eqAddTwoFiveFormula, natAddTerm, Term.realize, Constants.term]; rfl

/-- The formula $x_0 = x_1 + x_2 + 5$ is not mutually algebraic over $(\mathbb{N}, +)$: fixing
$x_2 = 0$ leaves infinitely many solution pairs $(n + 5, n)$ on coordinates $\{0, 1\}$. -/
theorem not_isMutuallyAlgebraic_eqAddTwoFive :
    ¬ Formula.IsMutuallyAlgebraic ℕ eqAddTwoFiveFormula := by
  rintro ⟨k, hk⟩
  let S : Set (Fin 3) := {2}
  have hbound := hk S ⟨2, rfl⟩ ⟨0, by simp [S]⟩ (fun _ ↦ 0)
  let witness (n : ℕ) : ↥(Sᶜ : Set (Fin 3)) → ℕ := fun j ↦ if j.1 = 0 then n + 5 else n
  have hinj : Function.Injective witness := fun m n hmn ↦ by
    simpa [witness] using congrFun hmn ⟨1, by simp [S]⟩
  have hsub : Set.range witness ⊆
      {a₁ : ↥(Sᶜ : Set (Fin 3)) → ℕ |
        eqAddTwoFiveFormula.Realize (Formula.patchTuple S (fun _ ↦ 0) a₁)} := by
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, realize_eqAddTwoFiveFormula]
    have h0 : Formula.patchTuple S (fun _ ↦ 0) (witness n) 0 = n + 5 := by
      rw [Formula.patchTuple_of_notMem _ _ (by simp [S])]; rfl
    have h1 : Formula.patchTuple S (fun _ ↦ 0) (witness n) 1 = n := by
      rw [Formula.patchTuple_of_notMem _ _ (by simp [S])]; rfl
    have h2 : Formula.patchTuple S (fun _ ↦ 0) (witness n) 2 = 0 :=
      Formula.patchTuple_of_mem _ _ (show (2 : Fin 3) ∈ S from rfl)
    rw [h0, h1, h2]
  have htop : (⊤ : ℕ∞) ≤ k := by
    rw [← (Set.infinite_range_of_injective hinj).encard_eq]
    exact (Set.encard_mono hsub).trans hbound
  exact absurd htop (by simp)

/-! ### 4. $(\mathbb{N}, \mathrm{Succ})$ vs. $(\mathbb{Q}, \le)$ -/

/-- In the bare unary-function signature `unarySuccLanguage` (without $0$ or parameters),
$(\mathbb{N}, \mathrm{Succ})$ does not have quantifier elimination: $n \mapsto n + 1$ preserves
every quantifier-free unary formula between $0$ and $1$, whereas $\exists y\, (\mathrm{Succ}(y)
= x)$ holds at $1$ and fails at $0$. -/
theorem not_hasQuantifierElimination_nat_succ :
    ¬ Structure.HasQuantifierElimination unarySuccLanguage ℕ := by
  intro hQE
  let φ : unarySuccLanguage.BoundedFormula (Fin 1) 0 :=
    ((Term.func (L := unarySuccLanguage) (l := 1) PUnit.unit
      ![&0]).bdEqual (Term.var (Sum.inl 0))).ex
  obtain ⟨ψ, hψQF, hiff⟩ := hQE (Fin 1) 0 φ
  have hterm (t : unarySuccLanguage.Term (Fin 1 ⊕ Fin 0)) :
      t.realize (Sum.elim ![1] default) = t.realize (Sum.elim ![0] default) + 1 := by
    induction t with
    | var u => rcases u with i | j <;> [ (rw [Fin.eq_zero i]; rfl); exact j.elim0]
    | @func l f ts ih =>
      match l, f with
      | 0, f => exact PEmpty.elim f
      | 1, f =>
        have hf : f = PUnit.unit := rfl; subst hf
        change (ts 0).realize (Sum.elim ![1] default) + 1 =
          ((ts 0).realize (Sum.elim ![0] default) + 1) + 1
        rw [ih 0]
      | _ + 2, f => exact PEmpty.elim f
  have hqfInv {θ : unarySuccLanguage.BoundedFormula (Fin 1) 0} (hθ : θ.IsQF) :
      θ.Realize ![1] default ↔ θ.Realize ![0] default := by
    induction hθ with
    | falsum => exact Iff.rfl
    | of_isAtomic ha =>
      cases ha with
      | equal t₁ t₂ =>
        change t₁.realize (Sum.elim ![1] default) = t₂.realize (Sum.elim ![1] default) ↔
          t₁.realize (Sum.elim ![0] default) = t₂.realize (Sum.elim ![0] default)
        rw [hterm t₁, hterm t₂]; omega
      | rel r _ => exact PEmpty.elim r
    | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  have hφ1 : φ.Realize ![1] default := BoundedFormula.realize_ex.mpr ⟨0, rfl⟩
  have hφ0 : ¬ φ.Realize ![0] default := by
    rw [BoundedFormula.realize_ex]
    rintro ⟨y, hy⟩; change y + 1 = 0 at hy; omega
  exact hφ0 ((hiff ![0] default).mpr ((hqfInv hψQF).mp ((hiff ![1] default).mp hφ1)))

private def succPowGen {γ α : Type*} :
    ℕ → unarySuccLanguage[[γ]].Term α → unarySuccLanguage[[γ]].Term α
  | 0, t => t
  | k + 1, t =>
    Term.func ((unarySuccLanguage.lhomWithConstants γ).onFunction (n := 1) PUnit.unit)
      ![succPowGen k t]

private lemma realize_succPowGen {γ α : Type*} [(constantsOn γ).Structure ℕ] (k : ℕ)
    (t : unarySuccLanguage[[γ]].Term α) (v : α → ℕ) :
    (succPowGen k t).realize v = t.realize v + k := by
  induction k with
  | zero => simp [succPowGen]
  | succ k ih =>
    simp only [succPowGen, Term.realize_func]
    change (succPowGen k t).realize v + 1 = t.realize v + (k + 1)
    rw [ih]; omega

private lemma succLang_withConstants_term_cases {γ α : Type*} [(constantsOn γ).Structure ℕ]
    (t : unarySuccLanguage[[γ]].Term α) :
    (∃ (i : α) (k : ℕ), ∀ v : α → ℕ, t.realize v = v i + k) ∨
      (∃ c : ℕ, ∀ v : α → ℕ, t.realize v = c) := by
  induction t with
  | var i => exact Or.inl ⟨i, 0, fun _ ↦ by simp⟩
  | @func l f ts ih =>
    match l, f, ts, ih with
    | 0, f, ts, _ =>
      refine Or.inr ⟨Structure.funMap f ![], fun v ↦ ?_⟩
      simp only [Term.realize_func]; congr 1; ext j; exact j.elim0
    | 1, Sum.inl fL, ts, ih =>
      have hf : fL = PUnit.unit := rfl; subst hf
      have hmap (v : α → ℕ) :
          Structure.funMap
              ((unarySuccLanguage.lhomWithConstants γ).onFunction (n := 1) PUnit.unit)
              (fun j ↦ (ts j).realize v) = (ts 0).realize v + 1 := by
        rw [(unarySuccLanguage.lhomWithConstants γ).map_onFunction (n := 1) PUnit.unit]; rfl
      rcases ih 0 with ⟨i, k, hk⟩ | ⟨c, hc⟩
      · refine Or.inl ⟨i, k + 1, fun v ↦ ?_⟩
        change Structure.funMap
          ((unarySuccLanguage.lhomWithConstants γ).onFunction (n := 1) PUnit.unit) _ = _
        rw [hmap v, hk v]; omega
      · refine Or.inr ⟨c + 1, fun v ↦ ?_⟩
        change Structure.funMap
          ((unarySuccLanguage.lhomWithConstants γ).onFunction (n := 1) PUnit.unit) _ = _
        rw [hmap v, hc v]
    | 1, Sum.inr fC, _, _ => exact PEmpty.elim fC
    | _ + 2, Sum.inl fL, _, _ => exact PEmpty.elim fL
    | _ + 2, Sum.inr fC, _, _ => exact PEmpty.elim fC

private lemma succ_split_literals {γ : Type} [(constantsOn γ).Structure ℕ] (z₀ : γ)
    (hz₀ : ((unarySuccLanguage.con z₀ : (unarySuccLanguage[[γ]]).Constants) : ℕ) = 0) (m : ℕ)
    (lits : List (unarySuccLanguage[[γ]].Formula (Fin m ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits, ∃ ψ : unarySuccLanguage[[γ]].Formula (Fin m ⊕ Fin 1),
      ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ)) :
    ∃ (freeF : unarySuccLanguage[[γ]].Formula (Fin m))
      (eqs neqs : List (ℕ × unarySuccLanguage[[γ]].Term (Fin m))),
      freeF.IsQF ∧
      ∀ (a : Fin m → ℕ) (y : ℕ),
        Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y) ↔
          freeF.Realize a ∧
          (∀ p ∈ eqs, y + p.1 = p.2.realize a) ∧
          (∀ p ∈ neqs, y + p.1 ≠ p.2.realize a) := by
  let natConst (r : ℕ) : unarySuccLanguage[[γ]].Term (Fin m) :=
    succPowGen r (unarySuccLanguage.con z₀).term
  have hnatConst (r : ℕ) (v : Fin m → ℕ) : (natConst r).realize v = r := by
    simp [natConst, realize_succPowGen, hz₀]
  have hdrop {α : Type} (t : unarySuccLanguage[[γ]].Term (α ⊕ Fin 0)) (v : α → ℕ)
      (d : Fin 0 → ℕ) :
      t.realize (Sum.elim v d) = (t.relabel (Sum.elim _root_.id Fin.elim0)).realize v := by
    rw [Term.realize_relabel]; congr 1; ext x; rcases x with _ | j <;> [rfl; exact j.elim0]
  have hterm (t : unarySuccLanguage[[γ]].Term (Fin m ⊕ Fin 1)) :
      (∃ k : ℕ, ∀ (a : Fin m → ℕ) (y : ℕ), t.realize (Sum.elim a fun _ ↦ y) = y + k) ∨
      (∃ u : unarySuccLanguage[[γ]].Term (Fin m),
        ∀ (a : Fin m → ℕ) (y : ℕ), t.realize (Sum.elim a fun _ ↦ y) = u.realize a) := by
    rcases succLang_withConstants_term_cases t with ⟨i | _, k, hk⟩ | ⟨c, hc⟩
    · exact Or.inr ⟨succPowGen k (Term.var i), fun _ _ ↦ by rw [hk, realize_succPowGen]; rfl⟩
    · exact Or.inl ⟨k, fun _ _ ↦ hk _⟩
    · exact Or.inr ⟨natConst c, fun _ _ ↦ by rw [hc, hnatConst]⟩
  have hatom (ψ : unarySuccLanguage[[γ]].Formula (Fin m ⊕ Fin 1)) (hψ : ψ.IsAtomic) :
      (∃ f : unarySuccLanguage[[γ]].Formula (Fin m), f.IsQF ∧
        ∀ (a : Fin m → ℕ) (y : ℕ), ψ.Realize (Sum.elim a fun _ ↦ y) ↔ f.Realize a) ∨
      (∃ p : ℕ × unarySuccLanguage[[γ]].Term (Fin m),
        ∀ (a : Fin m → ℕ) (y : ℕ), ψ.Realize (Sum.elim a fun _ ↦ y) ↔ y + p.1 = p.2.realize a) := by
    cases hψ with
    | equal t₁ t₂ =>
      rcases hterm (t₁.relabel (Sum.elim _root_.id Fin.elim0)) with ⟨k₁, hk₁⟩ | ⟨u₁, hu₁⟩ <;>
        rcases hterm (t₂.relabel (Sum.elim _root_.id Fin.elim0)) with ⟨k₂, hk₂⟩ | ⟨u₂, hu₂⟩
      · by_cases hkk : k₁ = k₂
        · exact Or.inl ⟨⊤, BoundedFormula.IsQF.top,
            fun a y ↦ by simp [Formula.Realize, hdrop t₁, hdrop t₂, hk₁, hk₂, hkk]⟩
        · exact Or.inl ⟨⊥, BoundedFormula.isQF_bot,
            fun a y ↦ by simp [Formula.Realize, hdrop t₁, hdrop t₂, hk₁, hk₂]; omega⟩
      · exact Or.inr ⟨(k₁, u₂), fun a y ↦ by simp [Formula.Realize, hdrop t₁, hdrop t₂, hk₁, hu₂]⟩
      · exact Or.inr ⟨(k₂, u₁),
          fun a y ↦ by simp [Formula.Realize, hdrop t₁, hdrop t₂, hu₁, hk₂, eq_comm]⟩
      · exact Or.inl ⟨u₁.equal u₂, (BoundedFormula.IsAtomic.equal _ _).isQF,
          fun a y ↦ by simp [Formula.Realize, Term.equal, hdrop t₁, hdrop t₂, hu₁, hu₂]⟩
    | rel R _ =>
      rcases R with rL | rC <;> [exact PEmpty.elim rL; exact IsEmpty.elim inferInstance rC]
  induction lits with
  | nil =>
    exact ⟨⊤, [], [], BoundedFormula.IsQF.top,
      fun _ _ ↦ by rw [BoundedFormula.listInf_nil]; simp [Formula.Realize]⟩
  | cons l ls ih =>
    obtain ⟨freeF, eqs, neqs, hQF, hiff⟩ := ih (fun x hx ↦ hlits x (List.mem_cons_of_mem l hx))
    obtain ⟨ψ, hψ, hpol⟩ := hlits l List.mem_cons_self
    have hcons (a : Fin m → ℕ) (y : ℕ) :
        Formula.Realize (BoundedFormula.listInf (l :: ls)) (Sum.elim a fun _ ↦ y) ↔
          l.Realize (Sum.elim a fun _ ↦ y) ∧
            Formula.Realize (BoundedFormula.listInf ls) (Sum.elim a fun _ ↦ y) := by
      rw [BoundedFormula.listInf_cons]; simp only [Formula.Realize, BoundedFormula.realize_inf]
    rcases hatom ψ hψ with ⟨f, hfQF, hf⟩ | ⟨p, hp⟩ <;> rcases hpol with rfl | rfl
    · refine ⟨f ⊓ freeF, eqs, neqs, hfQF.inf hQF, fun a y ↦ ?_⟩
      rw [hcons, hf, hiff]; simp only [Formula.Realize, BoundedFormula.realize_inf]; tauto
    · refine ⟨∼f ⊓ freeF, eqs, neqs, hfQF.not.inf hQF, fun a y ↦ ?_⟩
      rw [hcons]; simp only [Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_not]
      change ¬ ψ.Realize _ ∧ Formula.Realize (BoundedFormula.listInf ls) _ ↔ _
      rw [hf, hiff]; tauto
    · refine ⟨freeF, p :: eqs, neqs, hQF, fun a y ↦ ?_⟩
      rw [hcons, hp, hiff]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
    · refine ⟨freeF, eqs, p :: neqs, hQF, fun a y ↦ ?_⟩
      rw [hcons]; change ¬ ψ.Realize _ ∧ Formula.Realize (BoundedFormula.listInf ls) _ ↔ _
      rw [hp, hiff]; simp only [List.mem_cons, forall_eq_or_imp]; tauto

private theorem hasQuantifierElimination_succLang_of_zero {γ : Type}
    [(constantsOn γ).Structure ℕ] (z₀ : γ)
    (hz₀ : ((unarySuccLanguage.con z₀ : (unarySuccLanguage[[γ]]).Constants) : ℕ) = 0) :
    Structure.HasQuantifierElimination (unarySuccLanguage[[γ]]) ℕ := by
  have helim (m : ℕ) (lits : List (unarySuccLanguage[[γ]].Formula (Fin m ⊕ Fin 1)))
      (hlits : ∀ lit ∈ lits, ∃ ψ : unarySuccLanguage[[γ]].Formula (Fin m ⊕ Fin 1),
        ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ)) :
      ∃ χ : unarySuccLanguage[[γ]].Formula (Fin m), χ.IsQF ∧
        ∀ a : Fin m → ℕ,
          (∃ y : ℕ, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
            χ.Realize a := by
    let natConst (r : ℕ) : unarySuccLanguage[[γ]].Term (Fin m) :=
      succPowGen r (unarySuccLanguage.con z₀).term
    have hnatConst (r : ℕ) (v : Fin m → ℕ) : (natConst r).realize v = r := by
      simp [natConst, realize_succPowGen, hz₀]
    obtain ⟨freeF, eqs, neqs, hFreeQF, hmaster⟩ := succ_split_literals z₀ hz₀ m lits hlits
    cases heqs : eqs with
    | nil =>
      refine ⟨freeF, hFreeQF, fun a ↦ ⟨fun ⟨y, hy⟩ ↦ ((hmaster a y).mp hy).1, fun hf ↦ ?_⟩⟩
      let Mmax := (neqs.map fun p ↦ p.2.realize a).foldr max 0 + 1
      refine ⟨Mmax, (hmaster a Mmax).mpr ⟨hf, fun p hp ↦ by simp [heqs] at hp, fun p hp ↦ ?_⟩⟩
      have hle : p.2.realize a ≤ (neqs.map fun q ↦ q.2.realize a).foldr max 0 := by
        have hmem := List.mem_map_of_mem (f := fun q : ℕ × unarySuccLanguage[[γ]].Term (Fin m) ↦
          q.2.realize a) hp
        clear hmaster hp; induction neqs with
        | nil => simp at hmem
        | cons q qs ih =>
          rcases List.mem_cons.mp hmem with hq | hqs
          · rw [hq]; exact le_max_left _ _
          · exact (ih hqs).trans (le_max_right _ _)
      omega
    | cons p₀ _ =>
      let geCond := BoundedFormula.listInf
        ((List.range p₀.1).map fun r ↦ ∼(p₀.2.equal (natConst r)))
      let eqCond := BoundedFormula.listInf
        (eqs.map fun p ↦ (succPowGen p.1 p₀.2).equal (succPowGen p₀.1 p.2))
      let neqCond := BoundedFormula.listInf
        (neqs.map fun p ↦ ∼((succPowGen p.1 p₀.2).equal (succPowGen p₀.1 p.2)))
      have hQF : (freeF ⊓ (geCond ⊓ (eqCond ⊓ neqCond))).IsQF :=
        hFreeQF.inf ((BoundedFormula.IsQF.listInf fun _ h ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
            exact (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
          ((BoundedFormula.IsQF.listInf fun _ h ↦ by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
              exact (BoundedFormula.IsAtomic.equal _ _).isQF).inf
            (BoundedFormula.IsQF.listInf fun _ h ↦ by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
              exact (BoundedFormula.IsAtomic.equal _ _).isQF.not)))
      refine ⟨freeF ⊓ (geCond ⊓ (eqCond ⊓ neqCond)), hQF, fun a ↦ ?_⟩
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨hf, heqP, hneqP⟩ := (hmaster a y).mp hy
        have hy0 : y + p₀.1 = p₀.2.realize a := heqP p₀ (by simp [heqs])
        simp only [Formula.Realize, BoundedFormula.realize_inf, geCond, eqCond, neqCond,
          BoundedFormula.realize_listInf, List.mem_map, List.mem_range]
        refine ⟨hf, ?_, ?_, ?_⟩
        · rintro _ ⟨r, hr, rfl⟩
          simp only [BoundedFormula.realize_not, Term.equal, BoundedFormula.realize_bdEqual,
            Term.realize_relabel, Sum.elim_comp_inl, hnatConst]; omega
        · rintro _ ⟨p, hp, rfl⟩; have hp' := heqP p hp
          simp only [Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
            Sum.elim_comp_inl, realize_succPowGen]; omega
        · rintro _ ⟨p, hp, rfl⟩; have hp' := hneqP p hp
          simp only [BoundedFormula.realize_not, Term.equal, BoundedFormula.realize_bdEqual,
            Term.realize_relabel, Sum.elim_comp_inl, realize_succPowGen]; omega
      · intro hchi
        simp only [Formula.Realize, BoundedFormula.realize_inf, geCond, eqCond, neqCond,
          BoundedFormula.realize_listInf, List.mem_map, List.mem_range] at hchi
        rcases hchi with ⟨hf, hge, heqC, hneqC⟩
        have hk0 : p₀.1 ≤ p₀.2.realize a := by
          by_contra hlt
          have hc := hge _ ⟨p₀.2.realize a, Nat.lt_of_not_ge hlt, rfl⟩
          simp only [BoundedFormula.realize_not, Term.equal, BoundedFormula.realize_bdEqual,
            Term.realize_relabel, Sum.elim_comp_inl, hnatConst, not_true_eq_false] at hc
        refine ⟨p₀.2.realize a - p₀.1, (hmaster a _).mpr ⟨hf, fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
        · have hc := heqC _ ⟨p, hp, rfl⟩
          simp only [Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel,
            Sum.elim_comp_inl, realize_succPowGen] at hc; omega
        · have hc := hneqC _ ⟨p, hp, rfl⟩
          simp only [BoundedFormula.realize_not, Term.equal, BoundedFormula.realize_bdEqual,
            Term.realize_relabel, Sum.elim_comp_inl, realize_succPowGen] at hc; omega
  rw [Structure.hasQuantifierElimination_iff_fin]
  intro k n φ
  obtain ⟨ψ, hψQF, hψeq⟩ := exists_qf_of_elim_literal_conj (L := unarySuccLanguage[[γ]]) (M := ℕ)
    helim k n φ
  refine ⟨BoundedFormula.relabelVars _root_.id ψ, BoundedFormula.IsQF.relabelVars hψQF,
    fun v xs ↦ ?_⟩
  rw [BoundedFormula.realize_relabelVars, Function.comp_id,
    Formula.boundedFormula_realize_eq_realize, ← hψeq v xs]

/-- $(\mathbb{N}, \mathrm{Succ}, 0)$ (on `unarySuccLanguage[[({0} : Set ℕ)]]`) has quantifier
elimination. -/
theorem hasQuantifierElimination_nat_succ_zero :
    Structure.HasQuantifierElimination (unarySuccLanguage[[({0} : Set ℕ)]]) ℕ :=
  hasQuantifierElimination_succLang_of_zero ⟨0, rfl⟩ rfl

/-- $(\mathbb{N}, \mathrm{Succ})$ with parameters from $\mathbb{N}$ (`unarySuccLanguage[[ℕ]]`)
has quantifier elimination. -/
theorem hasQuantifierElimination_nat_succ_params :
    Structure.HasQuantifierElimination (unarySuccLanguage[[ℕ]]) ℕ :=
  hasQuantifierElimination_succLang_of_zero (0 : ℕ) rfl

/-- Every binary shift equation $\mathrm{Succ}^k(x_0) = \mathrm{Succ}^l(x_1)$ over $(\mathbb{N},
\mathrm{Succ})$ is mutually algebraic with bound $1$. -/
theorem isMutuallyAlgebraicWithBound_succPow_eq (k l : ℕ) :
    Formula.IsMutuallyAlgebraicWithBound ℕ
      ((succPow k (Term.var 0)).equal (succPow l (Term.var 1)) :
        unarySuccLanguage[[ℕ]].Formula (Fin 2)) 1 := by
  have heq (m : ℕ) (t : unarySuccLanguage[[ℕ]].Term (Fin 2)) : succPow m t = succPowGen m t := by
    induction m with
    | zero => exact succPow.eq_1 t
    | succ m ih => rw [succPow.eq_2, ih]; rfl
  rw [heq k, heq l]
  have hsol (a : Fin 2 → ℕ)
      (ha : ((succPowGen k (Term.var 0)).equal (succPowGen l (Term.var 1)) :
        unarySuccLanguage[[ℕ]].Formula (Fin 2)).Realize a) : a 0 + k = a 1 + l := by
    have h : (succPowGen k (Term.var (0 : Fin 2) : unarySuccLanguage[[ℕ]].Term (Fin 2))).realize a =
        (succPowGen l (Term.var (1 : Fin 2) : unarySuccLanguage[[ℕ]].Term (Fin 2))).realize a := by
      simpa [Formula.Realize, Term.equal] using ha
    simp only [realize_succPowGen, Term.realize_var] at h; omega
  exact Formula.fin2_unique_isMutuallyAlgebraicWithBound (fun x ↦ x + k - l) (fun y ↦ y + l - k)
    (fun a ha ↦ by have := hsol a ha; omega) (fun a ha ↦ by have := hsol a ha; omega)

/-- Every atomic formula of `unarySuccLanguage[[ℕ]]` is equivalent over `ℕ` to a Boolean
combination of mutually algebraic formulas. -/
theorem exists_isBC_of_isAtomic_natSucc {n : ℕ} (φ : unarySuccLanguage[[ℕ]].Formula (Fin n))
    (hφ : φ.IsAtomic) :
    ∃ ψ : unarySuccLanguage[[ℕ]].Formula (Fin n),
      (∀ a : Fin n → ℕ, φ.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic ℕ ψ :=
  Structure.isMutuallyAlgebraic_iff_atomic.mp Structure.isMutuallyAlgebraic_nat_succ n φ hφ

/-- The structure $(\mathbb{N}, \mathrm{Succ})$ is mutually algebraic. -/
theorem isMutuallyAlgebraic_natSucc :
    Structure.IsMutuallyAlgebraic unarySuccLanguage ℕ :=
  Structure.isMutuallyAlgebraic_nat_succ

/-- $(\mathbb{Q}, \le)$ has quantifier elimination in `Language.order`. -/
theorem hasQuantifierElimination_ratOrder :
    @Structure.HasQuantifierElimination Language.order ℚ (Language.orderStructure ℚ) :=
  Rat.hasQuantifierElimination_order

/-- The binary order formula $x_0 \le x_1$ over `Language.order[[ℚ]]`. -/
def ratLeFormula : Language.order[[ℚ]].Formula (Fin 2) :=
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  (Language.order.lhomWithConstants ℚ).onFormula
    (Language.leSymb.formula ![Term.var 0, Term.var 1])

/-- Realization of `ratLeFormula` on `a : Fin 2 → ℚ` is `a 0 ≤ a 1`. -/
@[simp, grind =]
theorem realize_ratLeFormula (a : Fin 2 → ℚ) :
    @Formula.Realize (Language.order[[ℚ]]) ℚ
      (@Language.withConstantsSelfStructure Language.order ℚ (Language.orderStructure ℚ))
      (Fin 2) ratLeFormula a ↔ a 0 ≤ a 1 := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  simp [ratLeFormula]

private lemma order_withConstants_term_cases {n : ℕ}
    (t : Language.order[[ℚ]].Term (Fin n ⊕ Fin 0)) :
    (∃ i : Fin n, t = Term.var (Sum.inl i)) ∨ (∃ c : ℚ, t = (Language.order.con c).term) := by
  cases t with
  | var u => rcases u with i | j <;> [exact Or.inl ⟨i, rfl⟩; exact j.elim0]
  | @func l f ts =>
    match l, f, ts with
    | 0, Sum.inl fL, _ => exact Empty.elim fL
    | 0, Sum.inr c, ts => exact Or.inr ⟨c, (funext fun j ↦ j.elim0 : ts = ![]) ▸ rfl⟩
    | _ + 1, Sum.inl fL, _ => exact Empty.elim fL
    | _ + 1, Sum.inr fC, _ => exact PEmpty.elim fC

/-- The binary formula $x_0 \le x_1$ (`ratLeFormula`) is not equivalent over $(\mathbb{Q}, \le)$ to
any Boolean combination of mutually algebraic formulas. -/
theorem not_exists_isBC_ratLeFormula :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    ¬ ∃ ψ : Language.order[[ℚ]].Formula (Fin 2),
      (∀ a : Fin 2 → ℚ, ratLeFormula.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic ℚ ψ := by
  dsimp only
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  rintro ⟨ψ_le, hψ_le_eq, hψ_le_bc⟩
  refine Structure.not_isMutuallyAlgebraic_rat_order
    (Structure.isMutuallyAlgebraic_of_atomic fun n φ hφ ↦ ?_)
  let emb1 (idx : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ ↦ idx, fun a b _ ↦ Subsingleton.elim a b⟩
  have unaryBC (idx : Fin n) (θ : Language.order[[ℚ]].Formula (Fin 1)) :
      Formula.IsBooleanCombinationOfMutuallyAlgebraic ℚ (θ.relabel (emb1 idx)) :=
    Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel
      (Formula.isMutuallyAlgebraic_of_subsingleton θ) (emb1 idx)
  cases hφ with
  | equal t₁ t₂ =>
    rcases order_withConstants_term_cases t₁ with ⟨i, rfl⟩ | ⟨c₁, rfl⟩ <;>
      rcases order_withConstants_term_cases t₂ with ⟨j, rfl⟩ | ⟨c₂, rfl⟩
    · refine ⟨((Term.var 0 : Language.order[[ℚ]].Term (Fin 2)).equal (Term.var 1)).relabel ![i, j],
        fun a ↦ by rw [Formula.realize_relabel]; simp [Formula.Realize, Term.equal],
        Formula.eq_fin2_isMutuallyAlgebraicWithBound.isMutuallyAlgebraic |>
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_isMutuallyAlgebraic |>.relabel ![i, j]⟩
    · refine ⟨((Term.var 0 : Language.order[[ℚ]].Term (Fin 1)).equal
          (Language.order.con c₂).term).relabel (emb1 i),
        fun a ↦ by rw [Formula.realize_relabel]; simp [Formula.Realize, Term.equal]; rfl,
        unaryBC i _⟩
    · refine ⟨(((Language.order.con c₁).term : Language.order[[ℚ]].Term (Fin 1)).equal
          (Term.var 0)).relabel (emb1 j),
        fun a ↦ by rw [Formula.realize_relabel]; simp [Formula.Realize, Term.equal]; rfl,
        unaryBC j _⟩
    · by_cases hcc : c₁ = c₂
      · exact ⟨⊤, fun _ ↦ by simp [Formula.Realize, hcc], .top⟩
      · exact ⟨⊥, fun _ ↦ by simp only [Formula.Realize, BoundedFormula.realize_bdEqual,
          BoundedFormula.realize_bot, iff_false, Term.realize_constants]; exact hcc, .bot⟩
  | rel R ts =>
    rcases R with rL | rC
    · refine (Language.order.forall_relations (P := fun l rL ↦
        ∀ ts : Fin l → Language.order[[ℚ]].Term (Fin n ⊕ Fin 0),
          ∃ ψ : Language.order[[ℚ]].Formula (Fin n),
            (∀ a : Fin n → ℚ,
              Formula.Realize (Relations.boundedFormula (Sum.inl rL) ts) a ↔ ψ.Realize a) ∧
            Formula.IsBooleanCombinationOfMutuallyAlgebraic ℚ ψ)).mpr (fun ts ↦ ?_) rL ts
      let leSym : Language.order[[ℚ]].Relations 2 :=
        (Language.order.lhomWithConstants ℚ).onRelation Language.leSymb
      have hleSym (v : Fin 2 → ℚ) : Structure.RelMap leSym v ↔ v 0 ≤ v 1 := by
        rw [(Language.order.lhomWithConstants ℚ).map_onRelation Language.leSymb v]; simp
      change ∃ ψ : Language.order[[ℚ]].Formula (Fin n),
        (∀ a : Fin n → ℚ, Formula.Realize (Relations.boundedFormula leSym ts) a ↔ ψ.Realize a) ∧
          Formula.IsBooleanCombinationOfMutuallyAlgebraic ℚ ψ
      rcases order_withConstants_term_cases (ts 0) with ⟨i, hi⟩ | ⟨c₁, hc₁⟩ <;>
        rcases order_withConstants_term_cases (ts 1) with ⟨j, hj⟩ | ⟨c₂, hc₂⟩
      · refine ⟨ψ_le.relabel ![i, j], fun a ↦ ?_, hψ_le_bc.relabel ![i, j]⟩
        rw [Formula.realize_relabel, ← hψ_le_eq (a ∘ ![i, j]), realize_ratLeFormula,
          Formula.Realize, BoundedFormula.realize_rel, hleSym, hi, hj]; rfl
      · refine ⟨Formula.relabel (emb1 i) (Relations.boundedFormula leSym
            ![Term.var (Sum.inl 0), (Language.order.con c₂).term]),
          fun a ↦ ?_, unaryBC i _⟩
        rw [Formula.realize_relabel, Formula.Realize, BoundedFormula.realize_rel, Formula.Realize,
          BoundedFormula.realize_rel, hleSym, hleSym, hi, hc₂]; rfl
      · refine ⟨Formula.relabel (emb1 j) (Relations.boundedFormula leSym
            ![(Language.order.con c₁).term, Term.var (Sum.inl 0)]),
          fun a ↦ ?_, unaryBC j _⟩
        rw [Formula.realize_relabel, Formula.Realize, BoundedFormula.realize_rel, Formula.Realize,
          BoundedFormula.realize_rel, hleSym, hleSym, hc₁, hj]; rfl
      · by_cases hcc : c₁ ≤ c₂
        · refine ⟨⊤, fun _ ↦ ?_, .top⟩
          rw [Formula.Realize, BoundedFormula.realize_rel, hleSym, hc₁, hc₂]
          simp only [Formula.Realize, BoundedFormula.realize_top, iff_true, Term.realize_constants]
          exact hcc
        · refine ⟨⊥, fun _ ↦ ?_, .bot⟩
          rw [Formula.Realize, BoundedFormula.realize_rel, hleSym, hc₁, hc₂]
          simp only [Formula.Realize, BoundedFormula.realize_bot, iff_false, Term.realize_constants]
          exact hcc
    · exact IsEmpty.elim inferInstance rC

/-- $(\mathbb{Q}, \le)$ in `Language.order` is not mutually algebraic. -/
theorem not_isMutuallyAlgebraic_ratOrder :
    ¬ @Structure.IsMutuallyAlgebraic Language.order ℚ (Language.orderStructure ℚ) :=
  Structure.not_isMutuallyAlgebraic_rat_order

end Papers.arxiv_2309_11598
