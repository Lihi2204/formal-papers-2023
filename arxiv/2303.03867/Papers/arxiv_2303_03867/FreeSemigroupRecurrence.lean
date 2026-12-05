module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Boccali, Andrea Laretto, Fosco
   Loregian, Stefano Luneia, "Completeness for categories of generalized automata",
   arXiv:2303.03867, https://arxiv.org/abs/2303.03867, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.20. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Papers.arxiv_2303_03867.Automata
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Free Monoid/Semigroup Recurrences and Machine Extensions (Section 3)

Formalization of equations `\eqref{mly_extension}` (`main-pearl.tex:263-266`),
`\eqref{mre_extension}` (`main-pearl.tex:267-269`), Footnote 2 (`main-pearl.tex:269`), and
Remark 3.1 (`main-pearl.tex:270-272`) of Guido Boccali, Andrea Laretto, Fosco Loregian, and
Stefano Luneia, *Completeness for categories of generalized automata* (`arXiv:2303.03867`,
`DOI:10.4230/LIPIcs.CALCO.2023.20`).

For an object `I` in a monoidal category `(K, ⊗, 𝟙_ K)` admitting countable coproducts preserved
by `I ⊗ ·`, we prove the sharp recurrence equations for the free monoid object
`I* = ∐_{n ≥ 0} I^n` and free semigroup object `I+ = ∐_{n ≥ 1} I^n` (with iterated tensor powers
reusing `TauCeti.tensorPow`):
- `freeMonoidObjIsoCoprod : freeMonoidObj I ≅ 𝟙_ K ⨿ freeSemigroupObj I`,
- `freeMonoidObjIsoRecurrence : freeMonoidObj I ≅ 𝟙_ K ⨿ (I ⊗ freeMonoidObj I)`,
- `freeSemigroupObjIsoRecurrence : freeSemigroupObj I ≅ I ⨿ (I ⊗ freeSemigroupObj I)`.

When `M.carrier ⊗ ·` preserves countable coproducts, we formalize the inductive extensions and
their functoriality:
- `MealyMachine.extendFreeSemigroup` and `MealyMachine.extendFreeSemigroupFunctor`: extending a
  Mealy machine `M : MealyMachine K I O` functorially to `MealyMachine K (freeSemigroupObj I) O`
  (`\eqref{mly_extension}`),
- `MooreMachine.extendFreeMonoid` and `MooreMachine.extendFreeMonoidFunctor`: extending a Moore
  machine `M : MooreMachine K I O` functorially to a Mealy machine
  `MealyMachine K (freeMonoidObj I) O` accepting the empty string
  (`\eqref{mre_extension}`, Remark 3.1).

We include a concrete non-degenerate witness (`boolParityMealy`, `boolParityMoore`,
`boolFreeExtendWitness`) in `Type 0` on the two-element object `Bool` jointly inhabiting the
recurrence isomorphisms and machine extension functors, as well as two counterexamples under
standard Lean axioms:
- `NatSetObj` refuting the unguarded Footnote 2 recurrence `I+ ≅ I ⊗ I+` (`main-pearl.tex:269`)
  where the initial `I` summand is omitted (`not_freeSemigroupObj_iso_tensor`),
- `ExtNatMonoid` (`not_exists_mealyExtension_of_tensorLeft_input_only`,
  `not_exists_mooreExtension_of_tensorLeft_input_only`) showing that assuming only that
  `I ⊗ ·` preserves countable coproducts (`main-pearl.tex:263-269`) does not suffice to extend
  arbitrary machines on carrier `E` without `E ⊗ ·` also preserving countable coproducts.

## Main declarations

- `Papers.arxiv_2303_03867.tensorPow`,
  `Papers.arxiv_2303_03867.freeMonoidObj`,
  `Papers.arxiv_2303_03867.freeSemigroupObj`: iterated tensor powers `I^n` (via
  `TauCeti.tensorPow`), free monoid object `I*`, and free semigroup object `I+`.
- `Papers.arxiv_2303_03867.freeMonoidObjIsoCoprod`,
  `Papers.arxiv_2303_03867.freeMonoidObjIsoRecurrence`,
  `Papers.arxiv_2303_03867.freeSemigroupObjIsoRecurrence`: sharp recurrence isomorphisms.
- `Papers.arxiv_2303_03867.MealyMachine.iterNext`,
  `Papers.arxiv_2303_03867.MealyMachine.iterOut`,
  `Papers.arxiv_2303_03867.MealyMachine.iterNext_natural`,
  `Papers.arxiv_2303_03867.MealyMachine.iterOut_natural`,
  `Papers.arxiv_2303_03867.MealyMachine.extendFreeSemigroup`,
  `Papers.arxiv_2303_03867.MealyMachine.extendFreeSemigroupMap`,
  `Papers.arxiv_2303_03867.MealyMachine.extendFreeSemigroupMap_hom`,
  `Papers.arxiv_2303_03867.MealyMachine.extendFreeSemigroupFunctor`: inductive components,
  naturality, and functorial free semigroup extension `\eqref{mly_extension}` of a Mealy machine.
- `Papers.arxiv_2303_03867.MooreMachine.iterNext0`,
  `Papers.arxiv_2303_03867.MooreMachine.iterOut0`,
  `Papers.arxiv_2303_03867.MooreMachine.iterNext0_natural`,
  `Papers.arxiv_2303_03867.MooreMachine.iterOut0_natural`,
  `Papers.arxiv_2303_03867.MooreMachine.extendFreeMonoid`,
  `Papers.arxiv_2303_03867.MooreMachine.extendFreeMonoidMap`,
  `Papers.arxiv_2303_03867.MooreMachine.extendFreeMonoidMap_hom`,
  `Papers.arxiv_2303_03867.MooreMachine.extendFreeMonoidFunctor`: inductive components,
  naturality, and functorial free monoid Mealy extension `\eqref{mre_extension}` of a Moore
  machine.
- `Papers.arxiv_2303_03867.boolParityMealy`,
  `Papers.arxiv_2303_03867.boolParityMoore`,
  `Papers.arxiv_2303_03867.boolFreeExtendWitness`: concrete two-state witness in `Type 0`
  jointly inhabiting the recurrence isomorphisms and machine extension functors.
- `Papers.arxiv_2303_03867.NatSetObj`,
  `Papers.arxiv_2303_03867.natSetUnitStep`,
  `Papers.arxiv_2303_03867.not_freeSemigroupObj_iso_tensor`: counterexample refuting
  `I+ ≅ I ⊗ I+` under standard Lean axioms.
- `Papers.arxiv_2303_03867.ExtNatMonoid`,
  `Papers.arxiv_2303_03867.extNatCounterexampleMealy`,
  `Papers.arxiv_2303_03867.extNatCounterexampleMoore`,
  `Papers.arxiv_2303_03867.not_exists_mealyExtension_of_tensorLeft_input_only`,
  `Papers.arxiv_2303_03867.not_exists_mooreExtension_of_tensorLeft_input_only`: counterexample
  refuting the literal `I ⊗ ·`-only hypothesis for `\eqref{mly_extension}` and
  `\eqref{mre_extension}` (`main-pearl.tex:263-269`).

## Source correspondence

- Section 3, `\eqref{mly_extension}` (`main-pearl.tex:263-266`):
  `MealyMachine.iterNext`, `MealyMachine.iterOut`, `MealyMachine.iterNext_natural`,
  `MealyMachine.iterOut_natural`, `MealyMachine.extendFreeSemigroup`,
  `MealyMachine.extendFreeSemigroupMap`, `MealyMachine.extendFreeSemigroupFunctor`,
  `not_exists_mealyExtension_of_tensorLeft_input_only`.
- Section 3, `\eqref{mre_extension}` and Remark 3.1 (`main-pearl.tex:267-272`):
  `MooreMachine.iterNext0`, `MooreMachine.iterOut0`, `MooreMachine.iterNext0_natural`,
  `MooreMachine.iterOut0_natural`, `MooreMachine.extendFreeMonoid`,
  `MooreMachine.extendFreeMonoidMap`, `MooreMachine.extendFreeMonoidFunctor`,
  `not_exists_mooreExtension_of_tensorLeft_input_only`.
- Section 3, Footnote 2 (`main-pearl.tex:269`): `tensorPow`, `freeMonoidObj`, `freeSemigroupObj`,
  `freeMonoidObjIsoCoprod`, `freeMonoidObjIsoRecurrence`, `freeSemigroupObjIsoRecurrence`,
  `not_freeSemigroupObj_iso_tensor`.

## Formalization notes

- Section 3 (`arXiv:2303.03867v1`, `main-pearl.tex:263-269`) states that countable coproducts
  preserved by `I ⊗ ·` suffice to extend every Mealy machine `(E, d, s)` to `(E, d⁺, s⁺)` and
  every Moore machine to `(E, d*, s*)`. Without additionally assuming that `E ⊗ ·` preserves
  countable coproducts, such extensions fail to exist in `ExtNatMonoid`
  (`not_exists_mealyExtension_of_tensorLeft_input_only`,
  `not_exists_mooreExtension_of_tensorLeft_input_only`).
- Section 3, Footnote 2 (`arXiv:2303.03867v1`, `main-pearl.tex:269`) states that the free semigroup
  object `I+ = ∐_{n ≥ 1} I^n` satisfies `I+ ≅ I ⊗ I+`. In general `I+ ≅ I ⨿ (I ⊗ I+)`
  (`freeSemigroupObjIsoRecurrence`), and `I+ ≅ I ⊗ I+` fails in `NatSetObj` for `I = {1}`
  (`not_freeSemigroupObj_iso_tensor`).
-/

public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u

section Footnote2Recurrences

section GeneralRecurrences

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

/-- `n`-fold right-nested tensor power `I ⊗ (I ⊗ ... ⊗ 𝟙_ K)` of an object `I : K`, reusing
`TauCeti.tensorPow` (Footnote 2, `main-pearl.tex:269`). -/
abbrev tensorPow (I : K) (n : ℕ) : K :=
  TauCeti.tensorPow I n

lemma tensorPow_zero (I : K) : tensorPow I 0 = 𝟙_ K :=
  rfl

lemma tensorPow_succ (I : K) (n : ℕ) : tensorPow I (n + 1) = I ⊗ tensorPow I n :=
  rfl

variable [HasCountableCoproducts K]

/-- Free monoid object `I* = ∐_{n ≥ 0} I^n` on `I` in a monoidal category with countable
coproducts (Footnote 2, `main-pearl.tex:269`). -/
@[expose] noncomputable def freeMonoidObj (I : K) : K :=
  ∐ fun n : ℕ ↦ tensorPow I n

/-- Free semigroup object `I+ = ∐_{n ≥ 1} I^n` on `I` in a monoidal category with countable
coproducts (Footnote 2, `main-pearl.tex:269`). -/
@[expose] noncomputable def freeSemigroupObj (I : K) : K :=
  ∐ fun n : ℕ ↦ tensorPow I (n + 1)

private noncomputable def freeMonoidToCoprod (I : K) :
    freeMonoidObj I ⟶ 𝟙_ K ⨿ freeSemigroupObj I :=
  Sigma.desc fun
    | 0 => coprod.inl
    | n + 1 => Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n ≫ coprod.inr

private noncomputable def coprodToFreeMonoid (I : K) :
    𝟙_ K ⨿ freeSemigroupObj I ⟶ freeMonoidObj I :=
  coprod.desc (Sigma.ι (fun k : ℕ ↦ tensorPow I k) 0)
    (Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ tensorPow I k) (n + 1))

private lemma sigma_ι_freeMonoidToCoprod_zero (I : K) :
    Sigma.ι (fun k : ℕ ↦ tensorPow I k) 0 ≫ freeMonoidToCoprod I =
      (coprod.inl : 𝟙_ K ⟶ 𝟙_ K ⨿ freeSemigroupObj I) :=
  Sigma.ι_comp_desc _ 0

private lemma sigma_ι_freeMonoidToCoprod_succ (I : K) (n : ℕ) :
    Sigma.ι (fun k : ℕ ↦ tensorPow I k) (n + 1) ≫ freeMonoidToCoprod I =
      Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n ≫ coprod.inr :=
  Sigma.ι_comp_desc _ (n + 1)

private lemma coprod_inl_coprodToFreeMonoid (I : K) :
    (coprod.inl : 𝟙_ K ⟶ 𝟙_ K ⨿ freeSemigroupObj I) ≫ coprodToFreeMonoid I =
      Sigma.ι (fun k : ℕ ↦ tensorPow I k) 0 :=
  coprod.inl_desc _ _

private lemma coprod_inr_coprodToFreeMonoid (I : K) :
    (coprod.inr : freeSemigroupObj I ⟶ 𝟙_ K ⨿ freeSemigroupObj I) ≫ coprodToFreeMonoid I =
      Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ tensorPow I k) (n + 1) :=
  coprod.inr_desc _ _

/-- Sharp Footnote 2 identity `I* ≅ 𝟙_ K ⨿ I+` splitting the degree-`0` unit summand off the
free monoid object `I*` (`main-pearl.tex:269`). -/
noncomputable def freeMonoidObjIsoCoprod (I : K) :
    freeMonoidObj I ≅ 𝟙_ K ⨿ freeSemigroupObj I where
  hom := freeMonoidToCoprod I
  inv := coprodToFreeMonoid I
  hom_inv_id := by
    apply Sigma.hom_ext
    intro n
    rcases n with _ | n
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coprodToFreeMonoid I) (sigma_ι_freeMonoidToCoprod_zero I)).trans
          ((coprod_inl_coprodToFreeMonoid I).trans (Category.comp_id _).symm))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coprodToFreeMonoid I) (sigma_ι_freeMonoidToCoprod_succ I n)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n ≫ ·)
              (coprod_inr_coprodToFreeMonoid I)).trans
              ((Sigma.ι_comp_desc _ n).trans (Category.comp_id _).symm))))
  inv_hom_id := by
    apply coprod.hom_ext
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ freeMonoidToCoprod I) (coprod_inl_coprodToFreeMonoid I)).trans
          ((sigma_ι_freeMonoidToCoprod_zero I).trans (Category.comp_id _).symm))
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ freeMonoidToCoprod I) (coprod_inr_coprodToFreeMonoid I)).trans ?_)
      apply Sigma.hom_ext
      intro n
      have h1 :
          Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n ≫
              (Sigma.desc fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I m) (k + 1)) =
            Sigma.ι (fun m : ℕ ↦ tensorPow I m) (n + 1) :=
        Sigma.ι_comp_desc _ n
      have h2 :
          Sigma.ι (fun m : ℕ ↦ tensorPow I m) (n + 1) ≫ freeMonoidToCoprod I =
            Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n ≫
              (coprod.inr ≫ 𝟙 (𝟙_ K ⨿ freeSemigroupObj I)) :=
        (sigma_ι_freeMonoidToCoprod_succ I n).trans
          (congrArg (Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n ≫ ·)
            (Category.comp_id _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ freeMonoidToCoprod I) h1).trans h2)

/-- Auxiliary isomorphism `I ⊗ I* ≅ I+` when `I ⊗ ·` preserves countable coproducts. -/
noncomputable def tensorLeftFreeMonoidIsoSemigroup (I : K)
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft I)] :
    I ⊗ freeMonoidObj I ≅ freeSemigroupObj I :=
  PreservesCoproduct.iso (tensorLeft I) (fun n : ℕ ↦ tensorPow I n) ≪≫
    ⟨Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n,
     Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ (tensorLeft I).obj (tensorPow I k)) n,
     by
       apply Sigma.hom_ext
       intro n
       exact (Category.assoc _ _ _).symm.trans
         ((congrArg (· ≫ Sigma.desc fun k ↦
             Sigma.ι (fun m : ℕ ↦ (tensorLeft I).obj (tensorPow I m)) k)
           (Sigma.ι_comp_desc (fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 1)) k) n)).trans
           ((Sigma.ι_comp_desc
             (fun k ↦ Sigma.ι (fun m : ℕ ↦ (tensorLeft I).obj (tensorPow I m)) k) n).trans
             (Category.comp_id _).symm)),
     by
       apply Sigma.hom_ext
       intro n
       exact (Category.assoc _ _ _).symm.trans
         ((congrArg (· ≫ Sigma.desc fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 1)) k)
           (Sigma.ι_comp_desc
             (fun k ↦ Sigma.ι (fun m : ℕ ↦ (tensorLeft I).obj (tensorPow I m)) k) n)).trans
           ((Sigma.ι_comp_desc (fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 1)) k) n).trans
             (Category.comp_id _).symm))⟩

/-- Sharp Footnote 2 recurrence equation `I* ≅ 𝟙_ K ⨿ (I ⊗ I*)` when `I ⊗ ·` preserves
countable coproducts (`main-pearl.tex:269`). -/
noncomputable def freeMonoidObjIsoRecurrence (I : K)
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft I)] :
    freeMonoidObj I ≅ 𝟙_ K ⨿ (I ⊗ freeMonoidObj I) :=
  freeMonoidObjIsoCoprod I ≪≫
    coprod.mapIso (Iso.refl (𝟙_ K)) (tensorLeftFreeMonoidIsoSemigroup I).symm

private noncomputable def tensorLeftFreeSemigroupIsoTail (I : K)
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft I)] :
    I ⊗ freeSemigroupObj I ≅ ∐ fun n : ℕ ↦ tensorPow I (n + 2) :=
  PreservesCoproduct.iso (tensorLeft I) (fun n : ℕ ↦ tensorPow I (n + 1)) ≪≫
    ⟨Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n,
     Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ (tensorLeft I).obj (tensorPow I (k + 1))) n,
     by
       apply Sigma.hom_ext
       intro n
       exact (Category.assoc _ _ _).symm.trans
         ((congrArg (· ≫ Sigma.desc fun k ↦
             Sigma.ι (fun m : ℕ ↦ (tensorLeft I).obj (tensorPow I (m + 1))) k)
           (Sigma.ι_comp_desc (fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 2)) k) n)).trans
           ((Sigma.ι_comp_desc
             (fun k ↦ Sigma.ι (fun m : ℕ ↦ (tensorLeft I).obj (tensorPow I (m + 1))) k) n).trans
             (Category.comp_id _).symm)),
     by
       apply Sigma.hom_ext
       intro n
       exact (Category.assoc _ _ _).symm.trans
         ((congrArg (· ≫ Sigma.desc fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 2)) k)
           (Sigma.ι_comp_desc
             (fun k ↦ Sigma.ι (fun m : ℕ ↦ (tensorLeft I).obj (tensorPow I (m + 1))) k) n)).trans
           ((Sigma.ι_comp_desc (fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 2)) k) n).trans
             (Category.comp_id _).symm))⟩

private noncomputable def semigroupToCoprodTail (I : K) :
    freeSemigroupObj I ⟶ I ⨿ (∐ fun n : ℕ ↦ tensorPow I (n + 2)) :=
  Sigma.desc fun
    | 0 => (rightUnitor I).hom ≫ coprod.inl
    | n + 1 => Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n ≫ coprod.inr

private noncomputable def coprodTailToSemigroup (I : K) :
    I ⨿ (∐ fun n : ℕ ↦ tensorPow I (n + 2)) ⟶ freeSemigroupObj I :=
  coprod.desc ((rightUnitor I).inv ≫ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) 0)
    (Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) (n + 1))

private lemma sigma_ι_semigroupToCoprodTail_zero (I : K) :
    Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) 0 ≫ semigroupToCoprodTail I =
      (rightUnitor I).hom ≫ coprod.inl :=
  Sigma.ι_comp_desc _ 0

private lemma sigma_ι_semigroupToCoprodTail_succ (I : K) (n : ℕ) :
    Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) (n + 1) ≫ semigroupToCoprodTail I =
      Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n ≫ coprod.inr :=
  Sigma.ι_comp_desc _ (n + 1)

private lemma coprod_inl_coprodTailToSemigroup (I : K) :
    (coprod.inl : I ⟶ I ⨿ (∐ fun n : ℕ ↦ tensorPow I (n + 2))) ≫ coprodTailToSemigroup I =
      (rightUnitor I).inv ≫ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) 0 :=
  coprod.inl_desc _ _

private lemma coprod_inr_coprodTailToSemigroup (I : K) :
    (coprod.inr : (∐ fun n : ℕ ↦ tensorPow I (n + 2)) ⟶
        I ⨿ (∐ fun n : ℕ ↦ tensorPow I (n + 2))) ≫ coprodTailToSemigroup I =
      Sigma.desc fun n ↦ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) (n + 1) :=
  coprod.inr_desc _ _

private noncomputable def semigroupIsoCoprodTail (I : K) :
    freeSemigroupObj I ≅ I ⨿ (∐ fun n : ℕ ↦ tensorPow I (n + 2)) where
  hom := semigroupToCoprodTail I
  inv := coprodTailToSemigroup I
  hom_inv_id := by
    apply Sigma.hom_ext
    intro n
    rcases n with _ | n
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coprodTailToSemigroup I) (sigma_ι_semigroupToCoprodTail_zero I)).trans ?_)
      exact (Category.assoc _ _ _).trans
        ((congrArg ((rightUnitor I).hom ≫ ·) (coprod_inl_coprodTailToSemigroup I)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) 0)
              (rightUnitor I).hom_inv_id).trans
              ((Category.id_comp _).trans (Category.comp_id _).symm))))
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coprodTailToSemigroup I) (sigma_ι_semigroupToCoprodTail_succ I n)).trans ?_)
      exact (Category.assoc _ _ _).trans
        ((congrArg (Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n ≫ ·)
          (coprod_inr_coprodTailToSemigroup I)).trans
          ((Sigma.ι_comp_desc _ n).trans (Category.comp_id _).symm))
  inv_hom_id := by
    apply coprod.hom_ext
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ semigroupToCoprodTail I) (coprod_inl_coprodTailToSemigroup I)).trans ?_)
      exact (Category.assoc _ _ _).trans
        ((congrArg ((rightUnitor I).inv ≫ ·) (sigma_ι_semigroupToCoprodTail_zero I)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ coprod.inl) (rightUnitor I).inv_hom_id).trans
              ((Category.id_comp _).trans (Category.comp_id _).symm))))
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ semigroupToCoprodTail I) (coprod_inr_coprodTailToSemigroup I)).trans ?_)
      apply Sigma.hom_ext
      intro n
      have h1 :
          Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n ≫
              (Sigma.desc fun k ↦ Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 1)) (k + 1)) =
            Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 1)) (n + 1) :=
        Sigma.ι_comp_desc _ n
      have h2 :
          Sigma.ι (fun m : ℕ ↦ tensorPow I (m + 1)) (n + 1) ≫ semigroupToCoprodTail I =
            Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n ≫
              (coprod.inr ≫ 𝟙 (I ⨿ ∐ fun m : ℕ ↦ tensorPow I (m + 2))) :=
        (sigma_ι_semigroupToCoprodTail_succ I n).trans
          (congrArg (Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 2)) n ≫ ·)
            (Category.comp_id _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ semigroupToCoprodTail I) h1).trans h2)

/-- Sharp Footnote 2 recurrence equation `I+ ≅ I ⨿ (I ⊗ I+)` correcting the missing `I ⨿`
summand in `main-pearl.tex:269` (`I+ ≅ I ⊗ I+`), assuming `I ⊗ ·` preserves countable
coproducts. -/
noncomputable def freeSemigroupObjIsoRecurrence (I : K)
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft I)] :
    freeSemigroupObj I ≅ I ⨿ (I ⊗ freeSemigroupObj I) :=
  semigroupIsoCoprodTail I ≪≫
    coprod.mapIso (Iso.refl I) (tensorLeftFreeSemigroupIsoTail I).symm

end GeneralRecurrences

section MachineExtensions

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

private lemma whiskerLeft_ι_comp_preservesCoproductIso_hom
    (X : K) (f : ℕ → K) [HasCountableCoproducts K]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)] (n : ℕ) :
    (X ◁ Sigma.ι f n) ≫ (PreservesCoproduct.iso (tensorLeft X) f).hom =
      Sigma.ι (fun k : ℕ ↦ X ⊗ f k) n := by
  have h : Sigma.ι (fun k : ℕ ↦ (tensorLeft X).obj (f k)) n ≫
      (PreservesCoproduct.iso (tensorLeft X) f).inv = (tensorLeft X).map (Sigma.ι f n) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  exact ((PreservesCoproduct.iso (tensorLeft X) f).comp_inv_eq.mp h).symm

private lemma whiskerRight_freeCoprod_ext {X Y Z : K} (f : X ⟶ Y) (F : ℕ → K)
    [HasCountableCoproducts K]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)]
    (g : Y ⊗ (∐ F) ⟶ Z) (h : X ⊗ (∐ F) ⟶ Z)
    (hcomp : ∀ n : ℕ, (f ▷ F n) ≫ (Y ◁ Sigma.ι F n) ≫ g = (X ◁ Sigma.ι F n) ≫ h) :
    (f ▷ (∐ F)) ≫ g = h := by
  let isoX := PreservesCoproduct.iso (tensorLeft X) F
  rw [← isoX.cancel_iso_inv_left]
  apply Sigma.hom_ext
  intro n
  have hι : Sigma.ι (fun k : ℕ ↦ (tensorLeft X).obj (F k)) n ≫ isoX.inv =
      X ◁ Sigma.ι F n := by
    dsimp only [isoX]
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
    rfl
  calc
    Sigma.ι (fun k : ℕ ↦ (tensorLeft X).obj (F k)) n ≫ isoX.inv ≫ (f ▷ (∐ F)) ≫ g
      = (Sigma.ι (fun k : ℕ ↦ (tensorLeft X).obj (F k)) n ≫ isoX.inv) ≫
          ((f ▷ (∐ F)) ≫ g) := by rw [Category.assoc]
    _ = ((X ◁ Sigma.ι F n) ≫ (f ▷ (∐ F))) ≫ g := by rw [hι, Category.assoc]
    _ = (f ▷ F n) ≫ (Y ◁ Sigma.ι F n) ≫ g := by rw [whisker_exchange, Category.assoc]
    _ = (X ◁ Sigma.ι F n) ≫ h := hcomp n
    _ = Sigma.ι (fun k : ℕ ↦ (tensorLeft X).obj (F k)) n ≫ isoX.inv ≫ h := by
          rw [← hι, Category.assoc]

namespace MealyMachine

section
variable {I O : K} (M : MealyMachine K I O)

/-- Inductive `(n + 1)`-step transition map `d_{n+1} : E ⊗ I^{n+1} ⟶ E` (`main-pearl.tex:265`). -/
@[expose] def iterNext : (n : ℕ) → (M.carrier ⊗ tensorPow I (n + 1) ⟶ M.carrier)
  | 0 => (M.carrier ◁ (ρ_ I).hom) ≫ M.next
  | n + 1 =>
    (α_ M.carrier I (tensorPow I (n + 1))).inv ≫ (M.next ▷ tensorPow I (n + 1)) ≫ iterNext n

@[simp] lemma iterNext_zero : M.iterNext 0 = (M.carrier ◁ (ρ_ I).hom) ≫ M.next := rfl
@[simp] lemma iterNext_succ (n : ℕ) : M.iterNext (n + 1) =
    (α_ M.carrier I (tensorPow I (n + 1))).inv ≫ (M.next ▷ tensorPow I (n + 1)) ≫ M.iterNext n :=
      rfl

/-- Inductive `(n + 1)`-step output map `s_{n+1} : E ⊗ I^{n+1} ⟶ O` (`main-pearl.tex:265`). -/
@[expose] def iterOut : (n : ℕ) → (M.carrier ⊗ tensorPow I (n + 1) ⟶ O)
  | 0 => (M.carrier ◁ (ρ_ I).hom) ≫ M.out
  | n + 1 =>
    (α_ M.carrier I (tensorPow I (n + 1))).inv ≫ (M.next ▷ tensorPow I (n + 1)) ≫ iterOut n

@[simp] lemma iterOut_zero : M.iterOut 0 = (M.carrier ◁ (ρ_ I).hom) ≫ M.out := rfl
@[simp] lemma iterOut_succ (n : ℕ) : M.iterOut (n + 1) =
    (α_ M.carrier I (tensorPow I (n + 1))).inv ≫ (M.next ▷ tensorPow I (n + 1)) ≫ M.iterOut n := rfl

section
variable [HasCountableCoproducts K] [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M.carrier)]

/-- Extension `(E, d⁺, s⁺) : MealyMachine K (freeSemigroupObj I) O` of a Mealy machine `(E, d, s)`
to the free semigroup object `I⁺ = ∐_{n ≥ 1} Iⁿ` (`\eqref{mly_extension}`, `main-pearl.tex:264`). -/
@[expose] noncomputable def extendFreeSemigroup : MealyMachine K (freeSemigroupObj I) O where
  carrier := M.carrier
  next := (PreservesCoproduct.iso (tensorLeft M.carrier) (fun n : ℕ ↦ tensorPow I (n + 1))).hom ≫
    Sigma.desc M.iterNext
  out := (PreservesCoproduct.iso (tensorLeft M.carrier) (fun n : ℕ ↦ tensorPow I (n + 1))).hom ≫
    Sigma.desc M.iterOut

lemma whiskerLeft_ι_comp_extendFreeSemigroup_next (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n) ≫ M.extendFreeSemigroup.next =
      M.iterNext n := by
  dsimp only [extendFreeSemigroup, freeSemigroupObj]
  rw [← Category.assoc, whiskerLeft_ι_comp_preservesCoproductIso_hom, Sigma.ι_comp_desc]
lemma whiskerLeft_ι_zero_comp_extendFreeSemigroup_next :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) 0) ≫ M.extendFreeSemigroup.next =
      (M.carrier ◁ (ρ_ I).hom) ≫ M.next := whiskerLeft_ι_comp_extendFreeSemigroup_next M 0
lemma whiskerLeft_ι_succ_comp_extendFreeSemigroup_next (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) (n + 1)) ≫
      M.extendFreeSemigroup.next = (α_ M.carrier I (tensorPow I (n + 1))).inv ≫
        (M.next ▷ tensorPow I (n + 1)) ≫ M.iterNext n :=
  whiskerLeft_ι_comp_extendFreeSemigroup_next M (n + 1)

lemma whiskerLeft_ι_comp_extendFreeSemigroup_out (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n) ≫ M.extendFreeSemigroup.out =
      M.iterOut n := by
  dsimp only [extendFreeSemigroup, freeSemigroupObj]
  rw [← Category.assoc, whiskerLeft_ι_comp_preservesCoproductIso_hom, Sigma.ι_comp_desc]
lemma whiskerLeft_ι_zero_comp_extendFreeSemigroup_out :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) 0) ≫ M.extendFreeSemigroup.out =
      (M.carrier ◁ (ρ_ I).hom) ≫ M.out := whiskerLeft_ι_comp_extendFreeSemigroup_out M 0
lemma whiskerLeft_ι_succ_comp_extendFreeSemigroup_out (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) (n + 1)) ≫
      M.extendFreeSemigroup.out = (α_ M.carrier I (tensorPow I (n + 1))).inv ≫
        (M.next ▷ tensorPow I (n + 1)) ≫ M.iterOut n :=
  whiskerLeft_ι_comp_extendFreeSemigroup_out M (n + 1)
end

end

variable {I O : K}

/-- Naturality of the iterated transition maps `iterNext` with respect to Mealy machine
morphisms `f : M ⟶ N` (`main-pearl.tex:264-265`). -/
lemma iterNext_natural {M N : MealyMachine K I O} (f : M ⟶ N) (n : ℕ) :
    (f.hom ▷ tensorPow I (n + 1)) ≫ N.iterNext n = M.iterNext n ≫ f.hom := by
  induction n with
  | zero =>
    dsimp only [iterNext, tensorPow]
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, f.next_comm, Category.assoc]
  | succ n ih =>
    dsimp only [iterNext]
    change (f.hom ▷ (I ⊗ tensorPow I (n + 1))) ≫
        (α_ N.carrier I (tensorPow I (n + 1))).inv ≫
        (N.next ▷ tensorPow I (n + 1)) ≫ N.iterNext n =
      ((α_ M.carrier I (tensorPow I (n + 1))).inv ≫
        (M.next ▷ tensorPow I (n + 1)) ≫ M.iterNext n) ≫ f.hom
    rw [← Category.assoc, associator_inv_naturality_left, Category.assoc]
    rw [← Category.assoc _ (N.next ▷ tensorPow I (n + 1)), ← comp_whiskerRight, f.next_comm]
    rw [comp_whiskerRight, Category.assoc, ih]
    simp only [Category.assoc]

/-- Naturality of the iterated output maps `iterOut` with respect to Mealy machine morphisms
`f : M ⟶ N` (`main-pearl.tex:264-265`). -/
lemma iterOut_natural {M N : MealyMachine K I O} (f : M ⟶ N) (n : ℕ) :
    (f.hom ▷ tensorPow I (n + 1)) ≫ N.iterOut n = M.iterOut n := by
  induction n with
  | zero =>
    dsimp only [iterOut, tensorPow]
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, f.out_comm]
  | succ n ih =>
    dsimp only [iterOut]
    change (f.hom ▷ (I ⊗ tensorPow I (n + 1))) ≫
        (α_ N.carrier I (tensorPow I (n + 1))).inv ≫
        (N.next ▷ tensorPow I (n + 1)) ≫ N.iterOut n =
      (α_ M.carrier I (tensorPow I (n + 1))).inv ≫
        (M.next ▷ tensorPow I (n + 1)) ≫ M.iterOut n
    rw [← Category.assoc, associator_inv_naturality_left, Category.assoc]
    rw [← Category.assoc _ (N.next ▷ tensorPow I (n + 1)), ← comp_whiskerRight, f.next_comm]
    rw [comp_whiskerRight, Category.assoc, ih]

/-- Functorial action of `extendFreeSemigroup` on a morphism `f : M ⟶ N` of Mealy machines
(`\eqref{mly_extension}`, `main-pearl.tex:264`). -/
@[expose] noncomputable def extendFreeSemigroupMap {M N : MealyMachine K I O}
    [HasCountableCoproducts K]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M.carrier)]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft N.carrier)]
    (f : M ⟶ N) :
    M.extendFreeSemigroup ⟶ N.extendFreeSemigroup where
  hom := f.hom
  next_comm := by
    refine whiskerRight_freeCoprod_ext (Z := N.carrier)
      (f.hom : M.carrier ⟶ N.carrier)
      (fun k : ℕ ↦ tensorPow I (k + 1))
      N.extendFreeSemigroup.next (M.extendFreeSemigroup.next ≫ f.hom) fun n ↦ ?_
    have hN : (N.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n) ≫
        (N.extendFreeSemigroup.next : N.carrier ⊗ freeSemigroupObj I ⟶ N.carrier) =
        N.iterNext n :=
      whiskerLeft_ι_comp_extendFreeSemigroup_next N n
    have hM : (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n) ≫
        (M.extendFreeSemigroup.next : M.carrier ⊗ freeSemigroupObj I ⟶ M.carrier) =
        M.iterNext n :=
      whiskerLeft_ι_comp_extendFreeSemigroup_next M n
    exact (congrArg ((f.hom ▷ tensorPow I (n + 1)) ≫ ·) hN).trans
      ((iterNext_natural f n).trans
        ((congrArg (· ≫ (f.hom : M.carrier ⟶ N.carrier)) hM.symm).trans
          (Category.assoc _ _ _)))
  out_comm := by
    refine whiskerRight_freeCoprod_ext (f.hom : M.carrier ⟶ N.carrier)
      (fun k : ℕ ↦ tensorPow I (k + 1))
      N.extendFreeSemigroup.out M.extendFreeSemigroup.out fun n ↦ ?_
    rw [whiskerLeft_ι_comp_extendFreeSemigroup_out, iterOut_natural,
      whiskerLeft_ι_comp_extendFreeSemigroup_out]

@[simp]
lemma extendFreeSemigroupMap_hom {M N : MealyMachine K I O}
    [HasCountableCoproducts K]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M.carrier)]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft N.carrier)]
    (f : M ⟶ N) :
    (extendFreeSemigroupMap f).hom = f.hom :=
  rfl

/-- Functorial extension `MealyMachine K I O ⥤ MealyMachine K (freeSemigroupObj I) O` sending
a Mealy machine `(E, d, s)` to `(E, d⁺, s⁺)` (`\eqref{mly_extension}`, `main-pearl.tex:264`). -/
@[expose] noncomputable def extendFreeSemigroupFunctor
    [HasCountableCoproducts K]
    [∀ X : K, PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)] :
    MealyMachine K I O ⥤ MealyMachine K (freeSemigroupObj I) O where
  obj M := M.extendFreeSemigroup
  map f := extendFreeSemigroupMap f
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end MealyMachine

namespace MooreMachine

section
variable {I O : K} (M : MooreMachine K I O)

/-- Inductive `n`-step transition map `d_n : E ⊗ Iⁿ ⟶ E` of a Moore machine (`main-pearl.tex:269`),
starting with `(ρ_ E).hom : E ⊗ 𝟙_ K ⟶ E` at `n = 0`. -/
@[expose] def iterNext0 : (n : ℕ) → (M.carrier ⊗ tensorPow I n ⟶ M.carrier)
  | 0 => (ρ_ M.carrier).hom
  | n + 1 => (α_ M.carrier I (tensorPow I n)).inv ≫ (M.next ▷ tensorPow I n) ≫ iterNext0 n

@[simp] lemma iterNext0_zero : M.iterNext0 0 = (ρ_ M.carrier).hom := rfl
@[simp] lemma iterNext0_succ (n : ℕ) : M.iterNext0 (n + 1) =
    (α_ M.carrier I (tensorPow I n)).inv ≫ (M.next ▷ tensorPow I n) ≫ M.iterNext0 n := rfl

/-- Inductive `n`-step output map `s_n = d_n ≫ s : E ⊗ Iⁿ ⟶ O` (`main-pearl.tex:269`). -/
@[expose] def iterOut0 (n : ℕ) : M.carrier ⊗ tensorPow I n ⟶ O := M.iterNext0 n ≫ M.out

@[simp] lemma iterOut0_zero : M.iterOut0 0 = (ρ_ M.carrier).hom ≫ M.out := rfl
lemma iterOut0_succ (n : ℕ) : M.iterOut0 (n + 1) = (α_ M.carrier I (tensorPow I n)).inv ≫
    (M.next ▷ tensorPow I n) ≫ M.iterOut0 n := by simp [iterOut0, Category.assoc]

section
variable [HasCountableCoproducts K] [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M.carrier)]

/-- Extension `(E, d*, s*) : MealyMachine K (freeMonoidObj I) O` of a Moore machine `(E, d, s)`
to the free monoid object `I* = ∐_{n ≥ 0} Iⁿ`, viewed as a Mealy machine accepting the empty
string `𝟙_ K` (`\eqref{mre_extension}` and Remark 3.1, `main-pearl.tex:268-272`). -/
@[expose] noncomputable def extendFreeMonoid : MealyMachine K (freeMonoidObj I) O where
  carrier := M.carrier
  next := (PreservesCoproduct.iso (tensorLeft M.carrier) (fun n : ℕ ↦ tensorPow I n)).hom ≫
    Sigma.desc M.iterNext0
  out := (PreservesCoproduct.iso (tensorLeft M.carrier) (fun n : ℕ ↦ tensorPow I n)).hom ≫
    Sigma.desc M.iterOut0

lemma whiskerLeft_ι_comp_extendFreeMonoid_next (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) n) ≫ M.extendFreeMonoid.next =
      M.iterNext0 n := by
  dsimp only [extendFreeMonoid, freeMonoidObj]
  rw [← Category.assoc, whiskerLeft_ι_comp_preservesCoproductIso_hom, Sigma.ι_comp_desc]
lemma whiskerLeft_ι_zero_comp_extendFreeMonoid_next :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) 0) ≫ M.extendFreeMonoid.next =
      (ρ_ M.carrier).hom := whiskerLeft_ι_comp_extendFreeMonoid_next M 0
lemma whiskerLeft_ι_succ_comp_extendFreeMonoid_next (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) (n + 1)) ≫ M.extendFreeMonoid.next =
      (α_ M.carrier I (tensorPow I n)).inv ≫ (M.next ▷ tensorPow I n) ≫ M.iterNext0 n :=
  whiskerLeft_ι_comp_extendFreeMonoid_next M (n + 1)

lemma whiskerLeft_ι_comp_extendFreeMonoid_out (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) n) ≫ M.extendFreeMonoid.out =
      M.iterOut0 n := by
  dsimp only [extendFreeMonoid, freeMonoidObj]
  rw [← Category.assoc, whiskerLeft_ι_comp_preservesCoproductIso_hom, Sigma.ι_comp_desc]
lemma whiskerLeft_ι_zero_comp_extendFreeMonoid_out :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) 0) ≫ M.extendFreeMonoid.out =
      (ρ_ M.carrier).hom ≫ M.out := whiskerLeft_ι_comp_extendFreeMonoid_out M 0
lemma whiskerLeft_ι_succ_comp_extendFreeMonoid_out (n : ℕ) :
    (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) (n + 1)) ≫ M.extendFreeMonoid.out =
      (α_ M.carrier I (tensorPow I n)).inv ≫ (M.next ▷ tensorPow I n) ≫ M.iterOut0 n :=
  (whiskerLeft_ι_comp_extendFreeMonoid_out M (n + 1)).trans (M.iterOut0_succ n)
end

end

variable {I O : K}

/-- Naturality of the iterated transition maps `iterNext0` with respect to Moore machine
morphisms `f : M ⟶ N` (`main-pearl.tex:268-269`). -/
lemma iterNext0_natural {M N : MooreMachine K I O} (f : M ⟶ N) (n : ℕ) :
    (f.hom ▷ tensorPow I n) ≫ N.iterNext0 n = M.iterNext0 n ≫ f.hom := by
  induction n with
  | zero =>
    dsimp only [iterNext0, tensorPow]
    rw [whiskerRight_id]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  | succ n ih =>
    dsimp only [iterNext0]
    change (f.hom ▷ (I ⊗ tensorPow I n)) ≫
        (α_ N.carrier I (tensorPow I n)).inv ≫
        (N.next ▷ tensorPow I n) ≫ N.iterNext0 n =
      ((α_ M.carrier I (tensorPow I n)).inv ≫
        (M.next ▷ tensorPow I n) ≫ M.iterNext0 n) ≫ f.hom
    rw [← Category.assoc, associator_inv_naturality_left, Category.assoc]
    rw [← Category.assoc _ (N.next ▷ tensorPow I n), ← comp_whiskerRight, f.next_comm]
    rw [comp_whiskerRight, Category.assoc, ih]
    simp only [Category.assoc]

/-- Naturality of the iterated output maps `iterOut0` with respect to Moore machine morphisms
`f : M ⟶ N` (`main-pearl.tex:268-269`). -/
lemma iterOut0_natural {M N : MooreMachine K I O} (f : M ⟶ N) (n : ℕ) :
    (f.hom ▷ tensorPow I n) ≫ N.iterOut0 n = M.iterOut0 n := by
  dsimp only [iterOut0]
  rw [← Category.assoc, iterNext0_natural, Category.assoc, f.out_comm]

/-- Functorial action of `extendFreeMonoid` on a morphism `f : M ⟶ N` of Moore machines
(`\eqref{mre_extension}`, `main-pearl.tex:268`). -/
@[expose] noncomputable def extendFreeMonoidMap {M N : MooreMachine K I O}
    [HasCountableCoproducts K]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M.carrier)]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft N.carrier)]
    (f : M ⟶ N) :
    M.extendFreeMonoid ⟶ N.extendFreeMonoid where
  hom := f.hom
  next_comm := by
    refine whiskerRight_freeCoprod_ext (Z := N.carrier)
      (f.hom : M.carrier ⟶ N.carrier)
      (fun k : ℕ ↦ tensorPow I k)
      N.extendFreeMonoid.next (M.extendFreeMonoid.next ≫ f.hom) fun n ↦ ?_
    have hN : (N.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) n) ≫
        (N.extendFreeMonoid.next : N.carrier ⊗ freeMonoidObj I ⟶ N.carrier) =
        N.iterNext0 n :=
      whiskerLeft_ι_comp_extendFreeMonoid_next N n
    have hM : (M.carrier ◁ Sigma.ι (fun k : ℕ ↦ tensorPow I k) n) ≫
        (M.extendFreeMonoid.next : M.carrier ⊗ freeMonoidObj I ⟶ M.carrier) =
        M.iterNext0 n :=
      whiskerLeft_ι_comp_extendFreeMonoid_next M n
    exact (congrArg ((f.hom ▷ tensorPow I n) ≫ ·) hN).trans
      ((iterNext0_natural f n).trans
        ((congrArg (· ≫ (f.hom : M.carrier ⟶ N.carrier)) hM.symm).trans
          (Category.assoc _ _ _)))
  out_comm := by
    refine whiskerRight_freeCoprod_ext (f.hom : M.carrier ⟶ N.carrier)
      (fun k : ℕ ↦ tensorPow I k)
      N.extendFreeMonoid.out M.extendFreeMonoid.out fun n ↦ ?_
    rw [whiskerLeft_ι_comp_extendFreeMonoid_out, iterOut0_natural,
      whiskerLeft_ι_comp_extendFreeMonoid_out]

@[simp]
lemma extendFreeMonoidMap_hom {M N : MooreMachine K I O}
    [HasCountableCoproducts K]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M.carrier)]
    [PreservesColimitsOfShape (Discrete ℕ) (tensorLeft N.carrier)]
    (f : M ⟶ N) :
    (extendFreeMonoidMap f).hom = f.hom :=
  rfl

/-- Functorial extension `MooreMachine K I O ⥤ MealyMachine K (freeMonoidObj I) O` sending
a Moore machine `(E, d, s)` to the empty-string-accepting Mealy machine `(E, d*, s*)`
(`\eqref{mre_extension}` and Remark 3.1, `main-pearl.tex:268-272`). -/
@[expose] noncomputable def extendFreeMonoidFunctor
    [HasCountableCoproducts K]
    [∀ X : K, PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)] :
    MooreMachine K I O ⥤ MealyMachine K (freeMonoidObj I) O where
  obj M := M.extendFreeMonoid
  map f := extendFreeMonoidMap f
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end MooreMachine

end MachineExtensions

section Counterexample

/-- Thin preorder category of subsets of `ℕ`, used to refute the unguarded Footnote 2 identity
`I+ ≅ I ⊗ I+` (`main-pearl.tex:269`) under standard Lean axioms. -/
@[ext]
structure NatSetObj where
  /-- Underlying subset of `ℕ`. -/
  carrier : Set ℕ

instance : PartialOrder NatSetObj where
  le A B := A.carrier ⊆ B.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ hx := h₂ (h₁ hx)
  le_antisymm _ _ h₁ h₂ := NatSetObj.ext (Set.Subset.antisymm h₁ h₂)

/-- Pointwise sum `A + B = {a + b | a ∈ A, b ∈ B}` of subsets of `ℕ`. -/
@[expose] def natSetTensorObj (A B : NatSetObj) : NatSetObj :=
  ⟨{n : ℕ | ∃ a ∈ A.carrier, ∃ b ∈ B.carrier, a + b = n}⟩

/-- Monoidal unit `{0} ⊆ ℕ` for pointwise addition in `NatSetObj`. -/
@[expose] def natSetTensorUnit : NatSetObj :=
  ⟨{0}⟩

theorem natSetTensor_mono {A₁ A₂ B₁ B₂ : NatSetObj} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    natSetTensorObj A₁ B₁ ≤ natSetTensorObj A₂ B₂ := by
  rintro n ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hA ha, b, hB hb, rfl⟩

theorem natSetTensor_assoc_le (A B C : NatSetObj) :
    natSetTensorObj (natSetTensorObj A B) C ≤ natSetTensorObj A (natSetTensorObj B C) := by
  rintro n ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
  exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (Nat.add_assoc a b c).symm⟩

theorem natSetTensor_assoc_ge (A B C : NatSetObj) :
    natSetTensorObj A (natSetTensorObj B C) ≤ natSetTensorObj (natSetTensorObj A B) C := by
  rintro n ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
  exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, Nat.add_assoc a b c⟩

theorem natSetTensor_leftUnitor_le (A : NatSetObj) :
    natSetTensorObj natSetTensorUnit A ≤ A := by
  rintro n ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_singleton_iff.mp ha with rfl
  simpa using hb

theorem natSetTensor_leftUnitor_ge (A : NatSetObj) :
    A ≤ natSetTensorObj natSetTensorUnit A := by
  intro n hn
  exact ⟨0, Set.mem_singleton 0, n, hn, Nat.zero_add n⟩

theorem natSetTensor_rightUnitor_le (A : NatSetObj) :
    natSetTensorObj A natSetTensorUnit ≤ A := by
  rintro n ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_singleton_iff.mp hb with rfl
  simpa using ha

theorem natSetTensor_rightUnitor_ge (A : NatSetObj) :
    A ≤ natSetTensorObj A natSetTensorUnit := by
  intro n hn
  exact ⟨n, hn, 0, Set.mem_singleton 0, Nat.add_zero n⟩

instance : MonoidalCategoryStruct NatSetObj where
  tensorObj := natSetTensorObj
  whiskerLeft X {_ _} h := homOfLE (natSetTensor_mono (le_refl X) (leOfHom h))
  whiskerRight h Y := homOfLE (natSetTensor_mono (leOfHom h) (le_refl Y))
  tensorHom f g := homOfLE (natSetTensor_mono (leOfHom f) (leOfHom g))
  tensorUnit := natSetTensorUnit
  associator A B C :=
    ⟨homOfLE (natSetTensor_assoc_le A B C), homOfLE (natSetTensor_assoc_ge A B C),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor A :=
    ⟨homOfLE (natSetTensor_leftUnitor_le A), homOfLE (natSetTensor_leftUnitor_ge A),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor A :=
    ⟨homOfLE (natSetTensor_rightUnitor_le A), homOfLE (natSetTensor_rightUnitor_ge A),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩

instance : MonoidalCategory NatSetObj :=
  MonoidalCategory.ofTensorHom

private def natSetCofan {β : Type} (f : β → NatSetObj) : Cofan f :=
  Cofan.mk ⟨⋃ b : β, (f b).carrier⟩
    (fun b ↦ homOfLE (Set.subset_iUnion (fun k ↦ (f k).carrier) b))

private def natSetCofanIsColimit {β : Type} (f : β → NatSetObj) : IsColimit (natSetCofan f) :=
  Cofan.IsColimit.mk (natSetCofan f)
    (fun s ↦ homOfLE (Set.iUnion_subset fun b ↦ leOfHom (s.inj b)))
    (fun _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

instance : HasCountableCoproducts NatSetObj where
  out J _ :=
    ⟨fun D ↦
      have _ : HasColimit (Discrete.functor (fun j : J ↦ D.obj ⟨j⟩)) :=
        ⟨⟨_, natSetCofanIsColimit (fun j : J ↦ D.obj ⟨j⟩)⟩⟩
      hasColimit_of_iso (F := Discrete.functor (fun j : J ↦ D.obj ⟨j⟩)) (G := D)
        (Discrete.natIsoFunctor (F := D))⟩

instance (I : NatSetObj) : PreservesColimitsOfShape (Discrete ℕ) (tensorLeft I) :=
  ⟨fun {K} ↦
    ⟨fun {c} hc ↦
      ⟨IsColimit.mk
        (fun s ↦ homOfLE (by
          rintro n ⟨a, ha, b, hb, rfl⟩
          let cNat : Cocone K :=
            { pt := (natSetCofan (fun k : ℕ ↦ K.obj ⟨k⟩)).pt
              ι := Discrete.natTrans fun j ↦
                homOfLE (Set.subset_iUnion (fun k ↦ (K.obj ⟨k⟩).carrier) j.as) }
          have hb' : b ∈ cNat.pt.carrier := leOfHom (hc.desc cNat) hb
          rcases Set.mem_iUnion.mp hb' with ⟨k, hk⟩
          exact leOfHom (s.ι.app ⟨k⟩) ⟨a, ha, b, hk, rfl⟩))
        (fun _ _ ↦ Subsingleton.elim _ _)
        (fun _ _ _ ↦ Subsingleton.elim _ _)⟩⟩⟩

/-- Singleton object `{1} ⊆ ℕ` witnessing the failure of `I+ ≅ I ⊗ I+` in `NatSetObj`. -/
@[expose] def natSetUnitStep : NatSetObj :=
  ⟨{1}⟩

@[simp]
lemma natSetUnitStep_carrier : natSetUnitStep.carrier = {1} :=
  rfl

lemma tensorPow_natSetUnitStep (n : ℕ) :
    (tensorPow natSetUnitStep n).carrier = {n} := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    ext k
    rw [tensorPow_succ]
    change k ∈ {m : ℕ | ∃ a ∈ natSetUnitStep.carrier,
      ∃ b ∈ (tensorPow natSetUnitStep n).carrier, a + b = m} ↔ k = n + 1
    rw [ih, natSetUnitStep_carrier]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl, b, rfl, rfl⟩
      omega
    · rintro rfl
      exact ⟨1, rfl, n, rfl, by omega⟩

private lemma mem_freeSemigroupObj_carrier (I : NatSetObj) (n : ℕ) :
    (tensorPow I (n + 1)).carrier ⊆ (freeSemigroupObj I).carrier :=
  leOfHom (Sigma.ι (fun k : ℕ ↦ tensorPow I (k + 1)) n)

private lemma freeSemigroupObj_natSet_subset (I : NatSetObj) :
    (freeSemigroupObj I).carrier ⊆ ⋃ n : ℕ, (tensorPow I (n + 1)).carrier := by
  have _ : HasCoproduct (fun k : ℕ ↦ tensorPow I (k + 1)) := inferInstance
  exact leOfHom (Sigma.desc (f := fun k : ℕ ↦ tensorPow I (k + 1))
    (P := (⟨⋃ n : ℕ, (tensorPow I (n + 1)).carrier⟩ : NatSetObj))
    fun n ↦ homOfLE (Set.subset_iUnion (fun k ↦ (tensorPow I (k + 1)).carrier) n))

/-- Counterexample to the unguarded Footnote 2 isomorphism `I+ ≅ I ⊗ I+` (`main-pearl.tex:269`):
in `NatSetObj` (which has all countable coproducts preserved by `I ⊗ ·`), for `I = {1}` we have
`I+ = {1, 2, 3, ...}` whereas `I ⊗ I+ = {2, 3, 4, ...}`, so `1 ∈ I+` and `1 ∉ I ⊗ I+`. -/
theorem not_freeSemigroupObj_iso_tensor :
    IsEmpty (freeSemigroupObj natSetUnitStep ≅ natSetUnitStep ⊗ freeSemigroupObj natSetUnitStep) :=
  ⟨fun e ↦ by
    have hmem0 : (1 : ℕ) ∈ (tensorPow natSetUnitStep 1).carrier := by
      rw [tensorPow_natSetUnitStep]
      exact Set.mem_singleton 1
    have hmemPlus : (1 : ℕ) ∈ (freeSemigroupObj natSetUnitStep).carrier :=
      mem_freeSemigroupObj_carrier natSetUnitStep 0 hmem0
    have hmemTensor :
        (1 : ℕ) ∈ {m : ℕ | ∃ a ∈ natSetUnitStep.carrier,
          ∃ b ∈ (freeSemigroupObj natSetUnitStep).carrier, a + b = m} :=
      leOfHom e.hom hmemPlus
    rcases hmemTensor with ⟨a, ha, b, hb, hab⟩
    rcases Set.mem_singleton_iff.mp ha with rfl
    rcases Set.mem_iUnion.mp (freeSemigroupObj_natSet_subset natSetUnitStep hb) with ⟨k, hk⟩
    rw [tensorPow_natSetUnitStep] at hk
    rcases Set.mem_singleton_iff.mp hk with rfl
    omega⟩

/-- Thin linearly ordered monoidal category `ℕ ∪ {∞, *, **}` with
`.nat 0 < .nat 1 < ... < .infty < .star < .dstar`, used to refute the literal `I ⊗ ·`-only
hypothesis of `\eqref{mly_extension}` and `\eqref{mre_extension}` (`main-pearl.tex:263-269`). -/
inductive ExtNatMonoid : Type
  | nat (n : ℕ)
  | infty
  | star
  | dstar
  deriving DecidableEq

/-- Order relation `.nat 0 < .nat 1 < ... < .infty < .star < .dstar` on `ExtNatMonoid`. -/
@[expose] def extNatLE : ExtNatMonoid → ExtNatMonoid → Prop
  | .nat a, .nat b => a ≤ b
  | .nat _, .infty => True
  | .nat _, .star => True
  | .nat _, .dstar => True
  | .infty, .infty => True
  | .infty, .star => True
  | .infty, .dstar => True
  | .star, .star => True
  | .star, .dstar => True
  | .dstar, .dstar => True
  | _, _ => False

instance : PartialOrder ExtNatMonoid where
  le := extNatLE
  le_refl x := by cases x <;> simp [extNatLE]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [extNatLE]
    omega
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [extNatLE]
    omega

/-- Monoidal tensor product on `ExtNatMonoid`: `.nat a ⊗ .nat b = .nat (a + b)`, `.infty` absorbs
`.nat` and `.infty`, `.star` absorbs `.nat`, and `.star ⊗ .infty = .star ⊗ .star = .dstar`. -/
@[expose] def extNatTensorObj : ExtNatMonoid → ExtNatMonoid → ExtNatMonoid
  | .nat a, .nat b => .nat (a + b)
  | .nat _, .infty => .infty
  | .infty, .nat _ => .infty
  | .infty, .infty => .infty
  | .nat _, .star => .star
  | .star, .nat _ => .star
  | _, _ => .dstar

theorem extNatTensor_mono {A₁ A₂ B₁ B₂ : ExtNatMonoid} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    extNatTensorObj A₁ B₁ ≤ extNatTensorObj A₂ B₂ := by
  change extNatLE A₁ A₂ at hA
  change extNatLE B₁ B₂ at hB
  change extNatLE (extNatTensorObj A₁ B₁) (extNatTensorObj A₂ B₂)
  cases A₁ <;> cases A₂ <;> cases B₁ <;> cases B₂ <;>
    simp_all [extNatLE, extNatTensorObj]
  omega

theorem extNatTensor_assoc (A B C : ExtNatMonoid) :
    extNatTensorObj (extNatTensorObj A B) C = extNatTensorObj A (extNatTensorObj B C) := by
  cases A <;> cases B <;> cases C <;> simp [extNatTensorObj, Nat.add_assoc]

theorem extNatTensor_leftUnitor (A : ExtNatMonoid) :
    extNatTensorObj (.nat 0) A = A := by
  cases A <;> simp [extNatTensorObj]

theorem extNatTensor_rightUnitor (A : ExtNatMonoid) :
    extNatTensorObj A (.nat 0) = A := by
  cases A <;> simp [extNatTensorObj]

instance : MonoidalCategoryStruct ExtNatMonoid where
  tensorObj := extNatTensorObj
  whiskerLeft X {_ _} h := homOfLE (extNatTensor_mono (le_refl X) (leOfHom h))
  whiskerRight h Y := homOfLE (extNatTensor_mono (leOfHom h) (le_refl Y))
  tensorHom f g := homOfLE (extNatTensor_mono (leOfHom f) (leOfHom g))
  tensorUnit := .nat 0
  associator A B C :=
    ⟨homOfLE (le_of_eq (extNatTensor_assoc A B C)),
      homOfLE (le_of_eq (extNatTensor_assoc A B C).symm),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor A :=
    ⟨homOfLE (le_of_eq (extNatTensor_leftUnitor A)),
      homOfLE (le_of_eq (extNatTensor_leftUnitor A).symm),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor A :=
    ⟨homOfLE (le_of_eq (extNatTensor_rightUnitor A)),
      homOfLE (le_of_eq (extNatTensor_rightUnitor A).symm),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩

instance : MonoidalCategory ExtNatMonoid :=
  MonoidalCategory.ofTensorHom

private noncomputable def extNatSup {β : Type} (f : β → ExtNatMonoid) : ExtNatMonoid := by
  classical
  exact if ∃ b, f b = .dstar then .dstar
    else if ∃ b, f b = .star then .star
    else if ∃ b, f b = .infty then .infty
    else if h : ∃ N : ℕ, ∀ b, ∃ n ≤ N, f b = .nat n then .nat (Nat.find h)
    else .infty

private lemma le_extNatSup {β : Type} (f : β → ExtNatMonoid) (b : β) : f b ≤ extNatSup f := by
  classical
  dsimp only [extNatSup]
  split_ifs with h1 h2 h3 h4
  · change extNatLE (f b) .dstar
    cases f b <;> simp [extNatLE]
  · change extNatLE (f b) .star
    cases hb : f b with
    | dstar => exact absurd ⟨b, hb⟩ h1
    | _ => simp [extNatLE]
  · change extNatLE (f b) .infty
    cases hb : f b with
    | dstar => exact absurd ⟨b, hb⟩ h1
    | star => exact absurd ⟨b, hb⟩ h2
    | _ => simp [extNatLE]
  · rcases Nat.find_spec h4 b with ⟨n, hn, hfb⟩
    rw [hfb]
    exact hn
  · change extNatLE (f b) .infty
    cases hb : f b with
    | dstar => exact absurd ⟨b, hb⟩ h1
    | star => exact absurd ⟨b, hb⟩ h2
    | infty => exact absurd ⟨b, hb⟩ h3
    | nat _ => simp [extNatLE]

private lemma extNatSup_le {β : Type} (f : β → ExtNatMonoid) (X : ExtNatMonoid)
    (hX : ∀ b, f b ≤ X) : extNatSup f ≤ X := by
  classical
  dsimp only [extNatSup]
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨b, hb⟩
    simpa [hb] using hX b
  · rcases h2 with ⟨b, hb⟩
    simpa [hb] using hX b
  · rcases h3 with ⟨b, hb⟩
    simpa [hb] using hX b
  · cases hm : Nat.find h4 with
    | zero =>
      change extNatLE (.nat 0) X
      cases X <;> simp [extNatLE]
    | succ k =>
      have hmin : ¬ ∀ b, ∃ n ≤ k, f b = .nat n := by
        have hk : k < Nat.find h4 := by omega
        exact Nat.find_min h4 hk
      push Not at hmin
      rcases hmin with ⟨b, hb⟩
      rcases Nat.find_spec h4 b with ⟨n, hn, hfb⟩
      have hnk : n = k + 1 := by
        have hne := hb n
        by_contra hnot
        have hle : n ≤ k := by omega
        exact hne hle hfb
      have hxb := hX b
      rwa [hfb, hnk] at hxb
  · change extNatLE .infty X
    cases X with
    | nat M =>
      exfalso
      apply h4
      refine ⟨M, fun b ↦ ?_⟩
      have hxb := hX b
      change extNatLE (f b) (.nat M) at hxb
      cases hb : f b with
      | nat n =>
        rw [hb] at hxb
        exact ⟨n, hxb, rfl⟩
      | infty => exact absurd ⟨b, hb⟩ h3
      | star => exact absurd ⟨b, hb⟩ h2
      | dstar => exact absurd ⟨b, hb⟩ h1
    | infty => trivial
    | star => trivial
    | dstar => trivial

private noncomputable def extNatCofan {β : Type} (f : β → ExtNatMonoid) : Cofan f :=
  Cofan.mk (extNatSup f) (fun b ↦ homOfLE (le_extNatSup f b))

private noncomputable def extNatCofanIsColimit {β : Type} (f : β → ExtNatMonoid) :
    IsColimit (extNatCofan f) :=
  Cofan.IsColimit.mk (extNatCofan f)
    (fun s ↦ homOfLE (extNatSup_le f s.pt fun b ↦ leOfHom (s.inj b)))
    (fun _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

instance : HasCountableCoproducts ExtNatMonoid where
  out J _ :=
    ⟨fun D ↦
      have _ : HasColimit (Discrete.functor (fun j : J ↦ D.obj ⟨j⟩)) :=
        ⟨⟨_, extNatCofanIsColimit (fun j : J ↦ D.obj ⟨j⟩)⟩⟩
      hasColimit_of_iso (F := Discrete.functor (fun j : J ↦ D.obj ⟨j⟩)) (G := D)
        (Discrete.natIsoFunctor (F := D))⟩

instance : PreservesColimitsOfShape (Discrete ℕ) (tensorLeft (ExtNatMonoid.nat 1)) :=
  ⟨fun {K} ↦
    ⟨fun {c} hc ↦
      ⟨IsColimit.mk
        (fun s ↦ homOfLE (by
          let f : ℕ → ExtNatMonoid := fun k ↦ K.obj ⟨k⟩
          let cExt : Cocone K :=
            { pt := extNatSup f
              ι := Discrete.natTrans fun j ↦ homOfLE (le_extNatSup f j.as) }
          have hc_le : c.pt ≤ extNatSup f := leOfHom (hc.desc cExt)
          have hmono : extNatTensorObj (.nat 1) c.pt ≤ extNatTensorObj (.nat 1) (extNatSup f) :=
            extNatTensor_mono (le_refl _) hc_le
          refine le_trans hmono ?_
          have hs : ∀ k : ℕ, extNatTensorObj (.nat 1) (f k) ≤ s.pt := fun k ↦
            leOfHom (s.ι.app ⟨k⟩)
          cases hspt : s.pt with
          | dstar =>
            change extNatLE (extNatTensorObj (.nat 1) (extNatSup f)) .dstar
            cases extNatTensorObj (.nat 1) (extNatSup f) <;> trivial
          | star =>
            have hsup : extNatSup f ≤ .star := extNatSup_le f .star fun k ↦ by
              have hk := hs k
              rw [hspt] at hk
              change extNatLE (extNatTensorObj (.nat 1) (f k)) .star at hk
              change extNatLE (f k) .star
              cases hfk : f k <;> simp_all [extNatLE, extNatTensorObj]
            simpa [extNatTensorObj] using extNatTensor_mono (le_refl (.nat 1)) hsup
          | infty =>
            have hsup : extNatSup f ≤ .infty := extNatSup_le f .infty fun k ↦ by
              have hk := hs k
              rw [hspt] at hk
              change extNatLE (extNatTensorObj (.nat 1) (f k)) .infty at hk
              change extNatLE (f k) .infty
              cases hfk : f k <;> simp_all [extNatLE, extNatTensorObj]
            simpa [extNatTensorObj] using extNatTensor_mono (le_refl (.nat 1)) hsup
          | nat M =>
            have hsup : extNatSup f ≤ .nat (M - 1) := extNatSup_le f (.nat (M - 1)) fun k ↦ by
              have hk := hs k
              rw [hspt] at hk
              change extNatLE (extNatTensorObj (.nat 1) (f k)) (.nat M) at hk
              change extNatLE (f k) (.nat (M - 1))
              cases hfk : f k <;> simp_all [extNatLE, extNatTensorObj]
              omega
            have hle := extNatTensor_mono (le_refl (.nat 1)) hsup
            have hnat : extNatTensorObj (.nat 1) (.nat (M - 1)) ≤ .nat M := by
              have hM1 : 1 ≤ M := by
                have hk := hs 0
                rw [hspt] at hk
                change extNatLE (extNatTensorObj (.nat 1) (f 0)) (.nat M) at hk
                cases hf0 : f 0 <;> simp_all [extNatLE, extNatTensorObj]
                omega
              change extNatLE (extNatTensorObj (.nat 1) (.nat (M - 1))) (.nat M)
              simp only [extNatTensorObj, extNatLE]
              omega
            exact le_trans hle hnat))
        (fun _ _ ↦ Subsingleton.elim _ _)
        (fun _ _ _ ↦ Subsingleton.elim _ _)⟩⟩⟩

lemma tensorPow_extNat_one (n : ℕ) :
    tensorPow (ExtNatMonoid.nat 1) n = .nat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tensorPow_succ]
    change extNatTensorObj (.nat 1) (tensorPow (.nat 1) n) = .nat (n + 1)
    rw [ih]
    simp [extNatTensorObj, Nat.add_comm]

lemma freeSemigroupObj_extNat_one :
    freeSemigroupObj (ExtNatMonoid.nat 1) = .infty := by
  have hle : freeSemigroupObj (ExtNatMonoid.nat 1) ≤ .infty :=
    leOfHom (Sigma.desc (f := fun k : ℕ ↦ tensorPow (ExtNatMonoid.nat 1) (k + 1))
      (P := ExtNatMonoid.infty) fun n ↦ homOfLE (by
        rw [tensorPow_extNat_one]
        trivial))
  have hge : ∀ M : ℕ, ExtNatMonoid.nat (M + 1) ≤ freeSemigroupObj (ExtNatMonoid.nat 1) := by
    intro M
    have hι : tensorPow (ExtNatMonoid.nat 1) (M + 1) ≤ freeSemigroupObj (ExtNatMonoid.nat 1) :=
      leOfHom (Sigma.ι (fun k : ℕ ↦ tensorPow (ExtNatMonoid.nat 1) (k + 1)) M)
    rwa [tensorPow_extNat_one] at hι
  cases h : freeSemigroupObj (ExtNatMonoid.nat 1) with
  | nat M =>
    have hM := hge M
    rw [h] at hM
    have hlt : M + 1 ≤ M := hM
    omega
  | infty => rfl
  | star =>
    rw [h] at hle
    cases hle
  | dstar =>
    rw [h] at hle
    cases hle

lemma freeMonoidObj_extNat_one :
    freeMonoidObj (ExtNatMonoid.nat 1) = .infty := by
  have hle : freeMonoidObj (ExtNatMonoid.nat 1) ≤ .infty :=
    leOfHom (Sigma.desc (f := fun k : ℕ ↦ tensorPow (ExtNatMonoid.nat 1) k)
      (P := ExtNatMonoid.infty) fun n ↦ homOfLE (by
        rw [tensorPow_extNat_one]
        trivial))
  have hge : ∀ M : ℕ, ExtNatMonoid.nat (M + 1) ≤ freeMonoidObj (ExtNatMonoid.nat 1) := by
    intro M
    have hι : tensorPow (ExtNatMonoid.nat 1) (M + 1) ≤ freeMonoidObj (ExtNatMonoid.nat 1) :=
      leOfHom (Sigma.ι (fun k : ℕ ↦ tensorPow (ExtNatMonoid.nat 1) k) (M + 1))
    rwa [tensorPow_extNat_one] at hι
  cases h : freeMonoidObj (ExtNatMonoid.nat 1) with
  | nat M =>
    have hM := hge M
    rw [h] at hM
    have hlt : M + 1 ≤ M := hM
    omega
  | infty => rfl
  | star =>
    rw [h] at hle
    cases hle
  | dstar =>
    rw [h] at hle
    cases hle

/-- Concrete Mealy machine `(ExtNatMonoid.star, id, id)` with input `.nat 1` and output `.star`
in `ExtNatMonoid`, where `.nat 1 ⊗ ·` preserves countable coproducts while `.star ⊗ ·` does not
(`main-pearl.tex:263-266`). -/
def extNatCounterexampleMealy : MealyMachine ExtNatMonoid (.nat 1) .star where
  carrier := .star
  next := homOfLE (by change extNatLE (extNatTensorObj .star (.nat 1)) .star; trivial)
  out := homOfLE (by change extNatLE (extNatTensorObj .star (.nat 1)) .star; trivial)

/-- Concrete Moore machine `(ExtNatMonoid.star, id, id)` with input `.nat 1` and output `.star`
in `ExtNatMonoid`, where `.nat 1 ⊗ ·` preserves countable coproducts while `.star ⊗ ·` does not
(`main-pearl.tex:267-269`). -/
def extNatCounterexampleMoore : MooreMachine ExtNatMonoid (.nat 1) .star where
  carrier := .star
  next := homOfLE (by change extNatLE (extNatTensorObj .star (.nat 1)) .star; trivial)
  out := 𝟙 ExtNatMonoid.star

/-- Counterexample refuting the literal `I ⊗ ·`-only hypothesis for `\eqref{mly_extension}`
(`main-pearl.tex:263-266`): in `ExtNatMonoid`, `I = .nat 1` has `I ⊗ ·` preserving countable
coproducts, yet `extNatCounterexampleMealy` admits no Mealy machine extension to
`freeSemigroupObj (.nat 1) = .infty` on carrier `.star` because `.star ⊗ .infty = .dstar > .star`.
-/
theorem not_exists_mealyExtension_of_tensorLeft_input_only :
    IsEmpty { M' : MealyMachine ExtNatMonoid (freeSemigroupObj (ExtNatMonoid.nat 1))
        ExtNatMonoid.star //
      M'.carrier = ExtNatMonoid.star } :=
  ⟨fun ⟨M', hcarrier⟩ ↦ by
    have hnext : M'.carrier ⊗ freeSemigroupObj (.nat 1) ≤ M'.carrier := leOfHom M'.next
    change extNatLE (extNatTensorObj M'.carrier (freeSemigroupObj (.nat 1))) M'.carrier at hnext
    rw [hcarrier, freeSemigroupObj_extNat_one] at hnext
    cases hnext⟩

/-- Counterexample refuting the literal `I ⊗ ·`-only hypothesis for `\eqref{mre_extension}`
(`main-pearl.tex:267-269`): in `ExtNatMonoid`, `I = .nat 1` has `I ⊗ ·` preserving countable
coproducts, yet `extNatCounterexampleMoore` admits no Mealy machine extension to
`freeMonoidObj (.nat 1) = .infty` on carrier `.star` because `.star ⊗ .infty = .dstar > .star`. -/
theorem not_exists_mooreExtension_of_tensorLeft_input_only :
    IsEmpty { M' : MealyMachine ExtNatMonoid (freeMonoidObj (ExtNatMonoid.nat 1))
        ExtNatMonoid.star //
      M'.carrier = ExtNatMonoid.star } :=
  ⟨fun ⟨M', hcarrier⟩ ↦ by
    have hnext : M'.carrier ⊗ freeMonoidObj (.nat 1) ≤ M'.carrier := leOfHom M'.next
    change extNatLE (extNatTensorObj M'.carrier (freeMonoidObj (.nat 1))) M'.carrier at hnext
    rw [hcarrier, freeMonoidObj_extNat_one] at hnext
    cases hnext⟩

end Counterexample

section NonVacuityWitness

/-- Concrete two-state Mealy machine in `Type 0` with carrier `Bool`, input `Bool`, and output
`Bool`, updating state and emitting output by Boolean `xor`. -/
@[expose] def boolParityMealy : MealyMachine Type Bool Bool where
  carrier := Bool
  next := TypeCat.ofHom fun p ↦ xor p.1 p.2
  out := TypeCat.ofHom fun p ↦ xor p.1 p.2

/-- Concrete two-state Moore machine in `Type 0` with carrier `Bool`, input `Bool`, and output
`Bool`, updating state by Boolean `xor` and emitting the current state. -/
@[expose] def boolParityMoore : MooreMachine Type Bool Bool where
  carrier := Bool
  next := TypeCat.ofHom fun p ↦ xor p.1 p.2
  out := TypeCat.ofHom id

/-- Non-vacuity witness in `Type 0`: the category `Type 0` with Cartesian monoidal structure
and non-trivial object `Bool` (`false ≠ true`) jointly inhabits the hypotheses of
`freeMonoidObjIsoCoprod`, `freeMonoidObjIsoRecurrence`, `freeSemigroupObjIsoRecurrence`,
`MealyMachine.extendFreeSemigroupFunctor`, and `MooreMachine.extendFreeMonoidFunctor`,
verified on the two-state machines `boolParityMealy` and `boolParityMoore`. -/
theorem boolFreeExtendWitness :
    Nonempty (freeMonoidObj (K := Type) Bool ≅ 𝟙_ Type ⨿ freeSemigroupObj (K := Type) Bool) ∧
      Nonempty (freeMonoidObj (K := Type) Bool ≅
        𝟙_ Type ⨿ (Bool ⊗ freeMonoidObj (K := Type) Bool)) ∧
      Nonempty (freeSemigroupObj (K := Type) Bool ≅
        Bool ⨿ (Bool ⊗ freeSemigroupObj (K := Type) Bool)) ∧
      Nonempty (MealyMachine Type Bool Bool ⥤
        MealyMachine Type (freeSemigroupObj (K := Type) Bool) Bool) ∧
      Nonempty (MooreMachine Type Bool Bool ⥤
        MealyMachine Type (freeMonoidObj (K := Type) Bool) Bool) ∧
      boolParityMealy.next (false, false) ≠ boolParityMealy.next (false, true) ∧
      boolParityMealy.out (false, false) ≠ boolParityMealy.out (false, true) ∧
      boolParityMoore.out false ≠ boolParityMoore.out true := by
  let _ : ∀ X : Type, PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X) :=
    fun _ ↦ inferInstance
  refine ⟨⟨freeMonoidObjIsoCoprod Bool⟩, ⟨freeMonoidObjIsoRecurrence Bool⟩,
    ⟨freeSemigroupObjIsoRecurrence Bool⟩, ⟨MealyMachine.extendFreeSemigroupFunctor⟩,
    ⟨MooreMachine.extendFreeMonoidFunctor⟩, ?_, ?_, ?_⟩
  · dsimp only [boolParityMealy]
    decide
  · dsimp only [boolParityMealy]
    decide
  · dsimp only [boolParityMoore]
    decide

end NonVacuityWitness

end Footnote2Recurrences

end Papers.arxiv_2303_03867
