module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fritz, Fabio Gadducci, Paolo
   Perrone, Davide Trotta, "Weakly Markov categories and weakly affine monads",
   arXiv:2303.14049, https://arxiv.org/abs/2303.14049, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.16. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.14049/README.md.
-/

public import Papers.arxiv_2303_14049.Background
public import Papers.arxiv_2303_14049.CopyDiscard
public import Papers.arxiv_2303_14049.CommutativeMonad
public import Papers.arxiv_2303_14049.ConcreteMonads
import Mathlib.Algebra.Group.Pi.Units

/-!
# Concrete Examples of Markov, Weakly Markov, and Weakly Affine Monads

This module formalizes the concrete examples of gs-monoidal, Markov, weakly Markov, and weakly
affine structures from Sections 2.1, 3.1, and 3.3 of Tobias Fritz, Fabio Gadducci, Paolo Perrone,
and Davide Trotta, *Weakly Markov categories and weakly affine monads* (`arXiv:2303.14049`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.14049».instIsCommutativeMonadMeasureMonad`,
  `Papers.«arxiv-2303.14049».instIsCommutativeMonadDistMonad`,
  `Papers.«arxiv-2303.14049».instIsCommutativeMonadNonZeroMeasureMonad`,
  `Papers.«arxiv-2303.14049».instIsCommutativeMonadActionMonad`,
  `Papers.«arxiv-2303.14049».instIsCommutativeMonadFreeAbelianGroupMonad`: commutative monad
  instances for `measureMonad`, `distMonad`, `nonZeroMeasureMonad`, `actionMonad A`, and
  `freeAbelianGroupMonad`.
* `Papers.«arxiv-2303.14049».relCat_isCopyable_iff`,
  `Papers.«arxiv-2303.14049».relCat_isDiscardable_iff`,
  `Papers.«arxiv-2303.14049».not_isWeaklyMarkov_relCat`,
  `Papers.«arxiv-2303.14049».not_markovCategory_relCat`,
  `Papers.«arxiv-2303.14049».not_cartesian_relCat`: copyable and discardable relations in
  `RelCat`, and proofs that `RelCat` is neither weakly Markov, Markov, nor cartesian monoidal.
* `Papers.«arxiv-2303.14049».kleisliMeasureMatrixEquiv_tensorHom`,
  `Papers.«arxiv-2303.14049».kleisliDistMatrixEquiv_tensorHom`,
  `Papers.«arxiv-2303.14049».kleisliMeasureMatrixEquiv_comul_entry`,
  `Papers.«arxiv-2303.14049».kleisliMeasureMatrixEquiv_counit_entry`,
  `Papers.«arxiv-2303.14049».kleisliDistMatrixEquiv_comul_entry`,
  `Papers.«arxiv-2303.14049».kleisliDistMatrixEquiv_counit_entry`: tensor products, copy maps, and
  discard maps on Kleisli matrices for `measureMonad` and `distMonad`.
* `Papers.«arxiv-2303.14049».isAffineMonad_distMonad`,
  `Papers.«arxiv-2303.14049».markovCategoryKleisliDistMonad`,
  `Papers.«arxiv-2303.14049».not_isAffineMonad_measureMonad`,
  `Papers.«arxiv-2303.14049».not_markovCategory_kleisli_measureMonad`: `distMonad` is affine (so
  `Kleisli distMonad` is Markov), whereas `measureMonad` is not affine.
* `Papers.«arxiv-2303.14049».kleisliTypeHomUnitEquiv`,
  `Papers.«arxiv-2303.14049».kleisliEffectUnitMulEquiv`,
  `Papers.«arxiv-2303.14049».kleisliMeasureEffectMulEquiv`,
  `Papers.«arxiv-2303.14049».kleisliMeasure_smul_apply`,
  `Papers.«arxiv-2303.14049».kleisliMeasure_mass_apply`: pointwise formulas for effects, scaling,
  and mass in `Kleisli measureMonad`.
* `Papers.«arxiv-2303.14049».effectCartesianMulEquiv`,
  `Papers.«arxiv-2303.14049».effectPrecompMonoidHomOfCartesian`,
  `Papers.«arxiv-2303.14049».effect_precomp_isMonoidHom_of_cartesian`,
  `Papers.«arxiv-2303.14049».exists_precomp_ne_one_nonZeroMeasure`,
  `Papers.«arxiv-2303.14049».exists_precomp_mul_ne_nonZeroMeasure`,
  `Papers.«arxiv-2303.14049».exists_precomp_ne_one_relCat`,
  `Papers.«arxiv-2303.14049».exists_precomp_mul_ne_relCat`: positive cartesian monoidality of
  effect precomposition versus non-cartesian counterexamples in `Kleisli nonZeroMeasureMonad` and
  `RelCat`.
* `Papers.«arxiv-2303.14049».not_isAffineMonad_nonZeroMeasureMonad`,
  `Papers.«arxiv-2303.14049».isWeaklyAffineMonad_nonZeroMeasureMonad`,
  `Papers.«arxiv-2303.14049».isWeaklyMarkov_kleisli_nonZeroMeasureMonad`,
  `Papers.«arxiv-2303.14049».kleisliNonZeroMeasureEffectMulEquiv`,
  `Papers.«arxiv-2303.14049».kleisliNonZeroMeasure_effect_inv_apply`,
  `Papers.«arxiv-2303.14049».not_isWeaklyAffineMonad_measureMonad`,
  `Papers.«arxiv-2303.14049».not_isWeaklyMarkov_kleisli_measureMonad`: `nonZeroMeasureMonad` is
  weakly affine (not affine), while `measureMonad` is not weakly affine.
* `Papers.«arxiv-2303.14049».kleisliActionEffectMulEquiv`,
  `Papers.«arxiv-2303.14049».isWeaklyAffineMonad_actionMonad_iff`,
  `Papers.«arxiv-2303.14049».isWeaklyAffineMonad_actionMonad_iff_exists_group`,
  `Papers.«arxiv-2303.14049».isWeaklyMarkov_kleisli_actionMonad_iff`,
  `Papers.«arxiv-2303.14049».isAffineMonad_actionMonad_iff`: characterizations of when the action
  monad `actionMonad A` is weakly affine or affine.
* `Papers.«arxiv-2303.14049».not_isWeaklyAffineMonad_freeAbelianGroupMonad`,
  `Papers.«arxiv-2303.14049».not_isWeaklyMarkov_kleisli_freeAbelianGroupMonad`: the free abelian
  group monad is not weakly affine.

## Source correspondence

* Section 2.1, Example 2.6: `relCat_isCopyable_iff`, `relCat_isDiscardable_iff`,
  `not_isWeaklyMarkov_relCat`, `not_markovCategory_relCat`, `not_cartesian_relCat`.
* Section 2.1, Example 2.9 (`\label{kleisliM}`): `kleisliMeasureMatrixEquiv_tensorHom`,
  `kleisliDistMatrixEquiv_tensorHom`, `kleisliMeasureMatrixEquiv_comul_entry`,
  `kleisliMeasureMatrixEquiv_counit_entry`, `kleisliDistMatrixEquiv_comul_entry`,
  `kleisliDistMatrixEquiv_counit_entry`.
* Section 2.1, Example 2.13: `isAffineMonad_distMonad`, `markovCategoryKleisliDistMonad`,
  `not_isAffineMonad_measureMonad`, `not_markovCategory_kleisli_measureMonad`.
* Section 3.1 (`\label{monoids}`), Remark 3.1: `kleisliTypeHomUnitEquiv`,
  `kleisliEffectUnitMulEquiv`, `kleisliMeasureEffectMulEquiv`, `kleisliMeasure_smul_apply`,
  `kleisliMeasure_mass_apply`, `effectCartesianMulEquiv`, `effectPrecompMonoidHomOfCartesian`,
  `effect_precomp_isMonoidHom_of_cartesian`, `exists_precomp_ne_one_nonZeroMeasure`,
  `exists_precomp_mul_ne_nonZeroMeasure`, `exists_precomp_ne_one_relCat`,
  `exists_precomp_mul_ne_relCat`.
* Section 3.3, Example 3.7 (`\label{ex:nonzero_measures}`):
  `not_isAffineMonad_nonZeroMeasureMonad`, `isWeaklyAffineMonad_nonZeroMeasureMonad`,
  `isWeaklyMarkov_kleisli_nonZeroMeasureMonad`, `kleisliNonZeroMeasureEffectMulEquiv`,
  `kleisliNonZeroMeasure_effect_inv_apply`, `not_isWeaklyAffineMonad_measureMonad`,
  `not_isWeaklyMarkov_kleisli_measureMonad`.
* Section 3.3, Example 3.8 (`\label{ex:abelian_group}`):
  `kleisliActionEffectMulEquiv`, `isWeaklyAffineMonad_actionMonad_iff`,
  `isWeaklyAffineMonad_actionMonad_iff_exists_group`, `isWeaklyMarkov_kleisli_actionMonad_iff`,
  `isAffineMonad_actionMonad_iff`.
* Section 3.3, Example 3.9 (`\label{ex:nonexample}`):
  `not_isWeaklyAffineMonad_freeAbelianGroupMonad`,
  `not_isWeaklyMarkov_kleisli_freeAbelianGroupMonad`.
-/

public section

universe w v u

namespace Papers.arxiv_2303_14049

open scoped Papers.arxiv_2303_14049
open CategoryTheory MonoidalCategory CartesianMonoidalCategory ComonObj SetRel
open scoped NNReal CategoryTheory.Obj CategoryTheory.MonObj

private theorem subsingleton_typeUnit : Subsingleton (𝟙_ (Type u)) := by
  rw [types_tensorUnit_def]
  infer_instance

private theorem injective_of_iso_type {X Y : Type u} (e : X ≅ Y) :
    Function.Injective e.hom := fun x y hxy ↦ by
  have hx := congrArg (fun f : X ⟶ X ↦ f x) e.hom_inv_id
  have hy := congrArg (fun f : X ⟶ X ↦ f y) e.hom_inv_id
  exact hx.symm.trans ((congrArg e.inv hxy).trans hy)

/-! ### 1. Commutative Monad Instances for Concrete Monads -/

/-- The finitely supported `[0, ∞)`-valued measure monad `measureMonad` is commutative. -/
scoped instance instIsCommutativeMonadMeasureMonad :
    IsCommutativeMonad measureMonad.{u} :=
  ⟨inferInstance, inferInstance⟩

/-- The finitely supported probability distribution monad `distMonad` is commutative. -/
scoped instance instIsCommutativeMonadDistMonad :
    IsCommutativeMonad distMonad.{u} :=
  ⟨inferInstance, inferInstance⟩

/-- The non-zero finitely supported measure monad `nonZeroMeasureMonad` is commutative. -/
scoped instance instIsCommutativeMonadNonZeroMeasureMonad :
    IsCommutativeMonad nonZeroMeasureMonad.{u} :=
  ⟨inferInstance, inferInstance⟩

/-- For any commutative monoid `A`, the action (writer) monad `actionMonad A` is commutative. -/
scoped instance instIsCommutativeMonadActionMonad (A : Type u) [CommMonoid A] :
    IsCommutativeMonad (actionMonad A) :=
  ⟨inferInstance, inferInstance⟩

/-- The free abelian group monad `freeAbelianGroupMonad` is commutative. -/
scoped instance instIsCommutativeMonadFreeAbelianGroupMonad :
    IsCommutativeMonad freeAbelianGroupMonad.{u} :=
  ⟨inferInstance, inferInstance⟩

/-! ### 2. Example 2.6: `RelCat` Copyable, Discardable, and Negative Witness Theorems -/

section RelCatExamples

/-- In `RelCat`, a binary relation `r : X ⟶ Y` is copyable if and only if it is single-valued (a
partial function). -/
theorem relCat_isCopyable_iff {X Y : RelCat.{u}} (r : X ⟶ Y) :
    IsCopyable r ↔ ∀ x y₁ y₂, x ~[r.rel] y₁ → x ~[r.rel] y₂ → y₁ = y₂ :=
  (isCopyable_iff r).trans (relCat_copyable_iff r)

/-- In `RelCat`, a binary relation `r : X ⟶ Y` is discardable if and only if it is total. -/
theorem relCat_isDiscardable_iff {X Y : RelCat.{u}} (r : X ⟶ Y) :
    IsDiscardable r ↔ ∀ x, ∃ y, x ~[r.rel] y :=
  (isDiscardable_iff r).trans (relCat_discardable_iff r)

/-- `RelCat` is not weakly Markov: the empty relation `𝟙_ RelCat ⟶ 𝟙_ RelCat` is not a unit in
`Effect (𝟙_ RelCat)`. -/
theorem not_isWeaklyMarkov_relCat : ¬ IsWeaklyMarkov RelCat.{u} := by
  intro hwm
  let e : Effect (𝟙_ RelCat.{u}) := ⟨RelCat.Hom.ofRel ∅⟩
  obtain ⟨u, hu⟩ := hwm.isUnit_effect e
  have hmul : (e * u.inv).hom = (1 : Effect (𝟙_ RelCat.{u})).hom := by
    rw [← hu, Units.val_inv]
  have hmem : (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})) ~[(1 : Effect (𝟙_ RelCat.{u})).hom.rel]
      PUnit.unit := by
    rw [Effect.one_hom, relCat_counit_rel]
    trivial
  rw [← hmul, Effect.mul_hom] at hmem
  rcases hmem with ⟨p, _, ⟨q, ⟨hq₁, -⟩, -⟩⟩
  cases hq₁

/-- `RelCat` does not extend to a `MarkovCategory` with its canonical `CopyDiscardCategory`
structure. -/
theorem not_markovCategory_relCat :
    ¬ ∃ m : MarkovCategory RelCat.{u},
      m.toCopyDiscardCategory = instCopyDiscardCategoryRelCat := by
  rw [exists_markovCategory_iff_forall_isDiscardable]
  intro h
  let r : 𝟙_ RelCat.{u} ⟶ 𝟙_ RelCat.{u} := RelCat.Hom.ofRel ∅
  obtain ⟨_, hy⟩ :=
    (relCat_isDiscardable_iff r).mp (h r) (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u}))
  exact hy

/-- `RelCat` is not cartesian monoidal with respect to its product-of-relations monoidal
structure. -/
theorem not_cartesian_relCat :
    ¬ ∃ cart : CartesianMonoidalCategory.{u} RelCat.{u},
      cart.toMonoidalCategory = (inferInstance : MonoidalCategory RelCat.{u}) := by
  rintro ⟨cart, hcart⟩
  let r : 𝟙_ RelCat.{u} ⟶ 𝟙_ RelCat.{u} := RelCat.Hom.ofRel ∅
  have hd : IsDiscardable r :=
    (isCopyable_and_isDiscardable_of_cartesianMonoidalCategory cart hcart r).2
  obtain ⟨_, hy⟩ :=
    (relCat_isDiscardable_iff r).mp hd (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u}))
  exact hy

end RelCatExamples

/-! ### 3. Example 2.9: Kleisli gs-Monoidal Matrices -/

section KleisliMatrices

/-- Tensor product of morphisms in `Kleisli measureMonad` corresponds to the Kronecker product of
column-finitely-supported matrices. -/
@[simp, grind =]
theorem kleisliMeasureMatrixEquiv_tensorHom {X₁ Y₁ X₂ Y₂ : Type u}
    (f₁ : Kleisli.mk measureMonad.{u} X₁ ⟶ Kleisli.mk measureMonad.{u} Y₁)
    (f₂ : Kleisli.mk measureMonad.{u} X₂ ⟶ Kleisli.mk measureMonad.{u} Y₂) :
    kleisliMeasureMatrixEquiv (X₁ × X₂) (Y₁ × Y₂) (f₁ ⊗ₘ f₂) =
      kroneckerColMatrix (kleisliMeasureMatrixEquiv X₁ Y₁ f₁)
        (kleisliMeasureMatrixEquiv X₂ Y₂ f₂) := by
  refine ColFinsuppMatrix.ext fun ⟨y₁, y₂⟩ ⟨x₁, x₂⟩ ↦ ?_
  exact measureProd_apply (f₁.of x₁) (f₂.of x₂) (y₁, y₂)

/-- Tensor product of morphisms in `Kleisli distMonad` corresponds to the Kronecker product of
column-stochastic matrices. -/
@[simp, grind =]
theorem kleisliDistMatrixEquiv_tensorHom {X₁ Y₁ X₂ Y₂ : Type u}
    (f₁ : Kleisli.mk distMonad.{u} X₁ ⟶ Kleisli.mk distMonad.{u} Y₁)
    (f₂ : Kleisli.mk distMonad.{u} X₂ ⟶ Kleisli.mk distMonad.{u} Y₂) :
    kleisliDistMatrixEquiv (X₁ × X₂) (Y₁ × Y₂) (f₁ ⊗ₘ f₂) =
      StochasticColMatrix.kronecker (kleisliDistMatrixEquiv X₁ Y₁ f₁)
        (kleisliDistMatrixEquiv X₂ Y₂ f₂) := by
  refine StochasticColMatrix.ext (ColFinsuppMatrix.ext fun ⟨y₁, y₂⟩ ⟨x₁, x₂⟩ ↦ ?_)
  exact measureProd_apply (f₁.of x₁).val (f₂.of x₂).val (y₁, y₂)

/-- Matrix entries of the Kleisli copy map `Δ[X]` in `Kleisli measureMonad`. -/
theorem kleisliMeasureMatrixEquiv_comul_entry {X : Type u} [DecidableEq X] (y₁ y₂ x : X) :
    (kleisliMeasureMatrixEquiv X (X × X) Δ[Kleisli.mk measureMonad.{u} X]).entry (y₁, y₂) x =
      if x = y₁ ∧ x = y₂ then 1 else 0 := by
  rw [kleisliMeasureMatrixEquiv_apply_entry, kleisli_comul_of]
  change (Finsupp.single (x, x) (1 : ℝ≥0)) (y₁, y₂) = _
  simp [Finsupp.single_apply, Prod.mk.injEq]

/-- Matrix entries of the Kleisli discard map `ε[X]` in `Kleisli measureMonad`. -/
theorem kleisliMeasureMatrixEquiv_counit_entry (X : Type u) (x : X) :
    (kleisliMeasureMatrixEquiv X PUnit.{u + 1} ε[Kleisli.mk measureMonad.{u} X]).entry
        PUnit.unit x = 1 := by
  rw [kleisliMeasureMatrixEquiv_apply_entry, kleisli_counit_of]
  change (Finsupp.single (PUnit.unit : 𝟙_ (Type u)) (1 : ℝ≥0)) PUnit.unit = 1
  exact Finsupp.single_eq_same

/-- Matrix entries of the Kleisli copy map `Δ[X]` in `Kleisli distMonad`. -/
theorem kleisliDistMatrixEquiv_comul_entry {X : Type u} [DecidableEq X] (y₁ y₂ x : X) :
    (kleisliDistMatrixEquiv X (X × X) Δ[Kleisli.mk distMonad.{u} X]).val.entry (y₁, y₂) x =
      if x = y₁ ∧ x = y₂ then 1 else 0 := by
  rw [kleisliDistMatrixEquiv_apply_entry, kleisli_comul_of]
  change (Finsupp.single (x, x) (1 : ℝ≥0)) (y₁, y₂) = _
  simp [Finsupp.single_apply, Prod.mk.injEq]

/-- Matrix entries of the Kleisli discard map `ε[X]` in `Kleisli distMonad`. -/
theorem kleisliDistMatrixEquiv_counit_entry (X : Type u) (x : X) :
    (kleisliDistMatrixEquiv X PUnit.{u + 1} ε[Kleisli.mk distMonad.{u} X]).val.entry
        PUnit.unit x = 1 := by
  rw [kleisliDistMatrixEquiv_apply_entry, kleisli_counit_of]
  change (Finsupp.single (PUnit.unit : 𝟙_ (Type u)) (1 : ℝ≥0)) PUnit.unit = 1
  exact Finsupp.single_eq_same

end KleisliMatrices

/-! ### 4. Example 2.13: `distMonad` is Affine/Markov; `measureMonad` is Not -/

section AffineExamples

/-- The finitely supported probability distribution monad `distMonad` is affine (`D(1) ≅ 1`). -/
theorem isAffineMonad_distMonad : IsAffineMonad distMonad.{u} := by
  rw [isAffineMonad_iff_toUnit_comp_eta]
  apply ConcreteCategory.hom_ext
  intro p
  exact Subsingleton.elim _ _

/-- `Kleisli distMonad` is canonically a `MarkovCategory`. -/
noncomputable scoped instance markovCategoryKleisliDistMonad :
    MarkovCategory (Kleisli distMonad.{u}) :=
  markovCategoryKleisliOfIsAffineMonad distMonad.{u} isAffineMonad_distMonad

/-- The finitely supported `[0, ∞)`-valued measure monad `measureMonad` is not affine. -/
theorem not_isAffineMonad_measureMonad : ¬ IsAffineMonad measureMonad.{u} := by
  rw [isAffineMonad_def]
  rintro ⟨e⟩
  have : Subsingleton (𝟙_ (Type u)) := subsingleton_typeUnit
  have hinj := injective_of_iso_type e
  have h01 : measureMonadUnitMulEquiv.{u}.symm 0 = measureMonadUnitMulEquiv.{u}.symm 1 :=
    hinj (Subsingleton.elim _ _)
  have hval := congrArg measureMonadUnitMulEquiv.{u} h01
  simp only [MulEquiv.apply_symm_apply] at hval
  exact zero_ne_one hval

/-- `Kleisli measureMonad` does not admit a `MarkovCategory` structure compatible with its
canonical `CopyDiscardCategory` structure. -/
theorem not_markovCategory_kleisli_measureMonad :
    ¬ ∃ m : MarkovCategory (Kleisli measureMonad.{u}),
      m.toCopyDiscardCategory = instCopyDiscardCategoryKleisli measureMonad.{u} := by
  rw [kleisli_markovCategory_iff_isAffineMonad]
  exact not_isAffineMonad_measureMonad

end AffineExamples

/-! ### 5. Section 3.1 Concrete Measure Formulas and Remark 3.1 -/

section Section3_1

/-- Given a lax monoidal endofunctor `T.toFunctor` on `Type u` and a multiplicative equivalence
`T(1) ≃* A`, morphisms `X ⟶ T(1)` identify multiplicatively with functions `X → A`. -/
@[expose]
def kleisliTypeHomUnitEquiv (T : Monad (Type u)) [T.toFunctor.LaxMonoidal]
    {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u) :
    (X ⟶ T.obj (𝟙_ (Type u))) ≃* (X → A) where
  toFun f x := e (f x)
  invFun φ := ↾fun x ↦ e.symm (φ x)
  left_inv f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact e.symm_apply_apply (f x)
  right_inv φ := funext fun x ↦ e.apply_symm_apply (φ x)
  map_mul' f g := funext fun x ↦ by
    change e ((lift f g ≫ μ[T.obj (𝟙_ (Type u))]) x) = e (f x) * e (g x)
    have hmul : (lift f g ≫ μ[T.obj (𝟙_ (Type u))]) x =
        ((f x) * (g x) : T.obj (𝟙_ (Type u))) := rfl
    rw [hmul, map_mul]

theorem kleisliTypeHomUnitEquiv_def (T : Monad (Type u)) [T.toFunctor.LaxMonoidal]
    {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u) :
    kleisliTypeHomUnitEquiv T e X =
      MulEquiv.mk
        ⟨fun f x ↦ e (f x), fun φ ↦ ↾fun x ↦ e.symm (φ x),
          (kleisliTypeHomUnitEquiv T e X).left_inv, (kleisliTypeHomUnitEquiv T e X).right_inv⟩
        (kleisliTypeHomUnitEquiv T e X).map_mul' :=
  rfl

@[simp, grind =]
theorem kleisliTypeHomUnitEquiv_apply (T : Monad (Type u)) [T.toFunctor.LaxMonoidal]
    {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u)
    (f : X ⟶ T.obj (𝟙_ (Type u))) (x : X) :
    kleisliTypeHomUnitEquiv T e X f x = e (f x) :=
  rfl

@[simp, grind =]
theorem kleisliTypeHomUnitEquiv_symm_apply (T : Monad (Type u)) [T.toFunctor.LaxMonoidal]
    {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u) (φ : X → A) (x : X) :
    (kleisliTypeHomUnitEquiv T e X).symm φ x = e.symm (φ x) :=
  rfl

/-- Multiplicative equivalence identifying `Effect (Kleisli.mk T X)` with `X → A` from any
identification `T(1) ≃* A` for a commutative monad `T` on `Type u`. -/
@[expose]
def kleisliEffectUnitMulEquiv (T : Monad (Type u)) [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u) :
    Effect (Kleisli.mk T X) ≃* (X → A) :=
  (kleisliEffectMulEquiv T X).trans (kleisliTypeHomUnitEquiv T e X)

theorem kleisliEffectUnitMulEquiv_def (T : Monad (Type u)) [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u) :
    kleisliEffectUnitMulEquiv T e X =
      (kleisliEffectMulEquiv T X).trans (kleisliTypeHomUnitEquiv T e X) :=
  rfl

@[simp, grind =]
theorem kleisliEffectUnitMulEquiv_apply (T : Monad (Type u)) [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u)
    (a : Effect (Kleisli.mk T X)) (x : X) :
    kleisliEffectUnitMulEquiv T e X a x = e (a.hom.of x) :=
  rfl

@[grind =]
theorem kleisliEffectUnitMulEquiv_symm_apply (T : Monad (Type u)) [T.toFunctor.LaxBraided]
    [IsCommutativeMonad T] {A : Type w} [Mul A] (e : T.obj (𝟙_ (Type u)) ≃* A) (X : Type u)
    (φ : X → A) (x : X) :
    ((kleisliEffectUnitMulEquiv T e X).symm φ).hom.of x = e.symm (φ x) :=
  rfl

/-- In `Kleisli measureMonad`, effects on `X` are multiplicatively isomorphic to functions
`X → ℝ≥0` under pointwise multiplication and constant-1 unit. -/
@[expose]
noncomputable def kleisliMeasureEffectMulEquiv (X : Type u) :
    Effect (Kleisli.mk measureMonad.{u} X) ≃* (X → ℝ≥0) :=
  kleisliEffectUnitMulEquiv measureMonad.{u} measureMonadUnitMulEquiv X

theorem kleisliMeasureEffectMulEquiv_def (X : Type u) :
    kleisliMeasureEffectMulEquiv X =
      kleisliEffectUnitMulEquiv measureMonad.{u} measureMonadUnitMulEquiv X :=
  rfl

@[simp, grind =]
theorem kleisliMeasureEffectMulEquiv_apply (X : Type u)
    (a : Effect (Kleisli.mk measureMonad.{u} X)) (x : X) :
    kleisliMeasureEffectMulEquiv X a x = (dsimp% a.hom.of x) PUnit.unit :=
  rfl

@[grind =]
theorem kleisliMeasureEffectMulEquiv_symm_apply_of (X : Type u) (φ : X → ℝ≥0) (x : X) :
    (((kleisliMeasureEffectMulEquiv X).symm φ).hom.of x : PUnit.{u + 1} →₀ ℝ≥0) =
      Finsupp.single PUnit.unit (φ x) :=
  rfl

/-- Scaling a Kleisli morphism `f : X ⟶ Y` in `Kleisli measureMonad` by an effect `a : Effect X`
rescales each measure `f(x)` pointwise by `a(x)`. -/
@[grind =]
theorem kleisliMeasure_smul_apply {X Y : Type u}
    (a : Effect (Kleisli.mk measureMonad.{u} X))
    (f : Kleisli.mk measureMonad.{u} X ⟶ Kleisli.mk measureMonad.{u} Y) (x : X) (y : Y) :
    (dsimp% (a • f).of x) y = kleisliMeasureEffectMulEquiv X a x * (dsimp% f.of x) y := by
  rw [kleisli_smul_of]
  let e : (PUnit.{u + 1} × Y) ≃ Y := Equiv.punitProd Y
  change Finsupp.mapDomain e (measureProd (a.hom.of x) (f.of x)) y = _
  rw [Finsupp.mapDomain_equiv_apply]
  simp [e]

/-- The mass of a morphism `f : X ⟶ Y` in `Kleisli measureMonad` evaluates at `x` to the total
mass of the measure `f(x)`. -/
@[grind =]
theorem kleisliMeasure_mass_apply {X Y : Type u}
    (f : Kleisli.mk measureMonad.{u} X ⟶ Kleisli.mk measureMonad.{u} Y) (x : X) :
    kleisliMeasureEffectMulEquiv X (mass f) x = totalMass (dsimp% f.of x) := by
  have hm := congrArg (fun g : X ⟶ measureMonad.{u}.obj (𝟙_ (Type u)) ↦
      measureMonadUnitMulEquiv (g x)) (kleisli_mass_of measureMonad.{u} f)
  change kleisliMeasureEffectMulEquiv X (mass f) x =
    measureMonadUnitMulEquiv (Finsupp.mapDomain (toUnit Y) (dsimp% f.of x)) at hm
  rw [hm]
  change (Finsupp.mapDomain (toUnit Y) (dsimp% f.of x)) PUnit.unit = totalMass (dsimp% f.of x)
  rw [← totalMass_mapDomain (toUnit Y) (dsimp% f.of x)]
  let m : PUnit.{u + 1} →₀ ℝ≥0 := Finsupp.mapDomain (toUnit Y) (dsimp% f.of x)
  change m PUnit.unit = totalMass m
  rw [totalMass_fintype, Fintype.sum_unique]

/-- Positive half of Remark 3.1: in any cartesian monoidal copy-discard category, `Effect X` is
multiplicatively isomorphic to `X ⟶ 𝟙_ C` equipped with the Yoneda hom-monoid from
`MonObj (𝟙_ C)`. -/
@[expose]
def effectCartesianMulEquiv {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] (X : C) :
    Effect X ≃* (X ⟶ 𝟙_ C) where
  toFun a := a.hom
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    change Δ[X] ≫ (a.hom ⊗ₘ b.hom) ≫ (λ_ (𝟙_ C)).hom = lift a.hom b.hom ≫ μ[𝟙_ C]
    rw [copy_eq_lift_id_of_cartesian, lift_map_assoc, Category.id_comp, Category.id_comp]
    rfl

theorem effectCartesianMulEquiv_def {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] (X : C) :
    effectCartesianMulEquiv X =
      MulEquiv.mk ⟨fun a ↦ a.hom, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        (effectCartesianMulEquiv X).map_mul' :=
  rfl

@[simp, grind =]
theorem effectCartesianMulEquiv_apply {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X : C} (a : Effect X) :
    effectCartesianMulEquiv X a = a.hom :=
  rfl

@[simp, grind =]
theorem effectCartesianMulEquiv_symm_apply {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X : C} (f : X ⟶ 𝟙_ C) :
    (effectCartesianMulEquiv X).symm f = ⟨f⟩ :=
  rfl

/-- Bundled monoid homomorphism `Effect.precomp f : Effect Y →* Effect X` in a cartesian monoidal
copy-discard category. -/
@[expose]
def effectPrecompMonoidHomOfCartesian {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y) :
    Effect Y →* Effect X :=
  Effect.precompMonoidHom f (isCopyable_of_cartesian f) (isDiscardable_of_cartesian f)

theorem effectPrecompMonoidHomOfCartesian_def {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y) :
    effectPrecompMonoidHomOfCartesian f =
      Effect.precompMonoidHom f (isCopyable_of_cartesian f) (isDiscardable_of_cartesian f) :=
  rfl

@[simp, grind =]
theorem effectPrecompMonoidHomOfCartesian_apply {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y)
    (a : Effect Y) :
    effectPrecompMonoidHomOfCartesian f a = Effect.precomp f a :=
  rfl

/-- Positive half of Remark 3.1: in a cartesian monoidal copy-discard category, precomposition
with any morphism `f : X ⟶ Y` is a monoid homomorphism `Effect Y → Effect X`. -/
theorem effect_precomp_isMonoidHom_of_cartesian {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y) :
    Effect.precomp f 1 = 1 ∧
      ∀ a b : Effect Y, Effect.precomp f (a * b) = Effect.precomp f a * Effect.precomp f b :=
  ⟨(effectPrecompMonoidHomOfCartesian f).map_one,
    fun a b ↦ (effectPrecompMonoidHomOfCartesian f).map_mul a b⟩

private noncomputable def nzEffectVal {X : Type u}
    (a : Effect (Kleisli.mk nonZeroMeasureMonad.{u} X)) (x : X) : ℝ≥0 :=
  (kleisliEffectUnitMulEquiv nonZeroMeasureMonad.{u} nonZeroMeasureMonadUnitMulEquiv X a x : ℝ≥0)

private theorem nzEffectVal_mul {X : Type u}
    (a b : Effect (Kleisli.mk nonZeroMeasureMonad.{u} X)) (x : X) :
    nzEffectVal (a * b) x = nzEffectVal a x * nzEffectVal b x := by
  let e := kleisliEffectUnitMulEquiv nonZeroMeasureMonad.{u} nonZeroMeasureMonadUnitMulEquiv X
  have h := congrArg (fun φ : X → ℝ≥0ˣ ↦ (φ x : ℝ≥0)) (e.map_mul a b)
  rw [Pi.mul_apply, Units.val_mul] at h
  exact h

private theorem nzEffectVal_precomp {X Y : Type u}
    (f : Kleisli.mk nonZeroMeasureMonad.{u} X ⟶ Kleisli.mk nonZeroMeasureMonad.{u} Y)
    (a : Effect (Kleisli.mk nonZeroMeasureMonad.{u} Y)) (x : X) :
    nzEffectVal (Effect.precomp f a) x =
      (f.of x : NonZeroMeasureCarrier Y).val.sum fun y r ↦ r * nzEffectVal a y := by
  have hjoin :
      ((Effect.precomp f a).hom.of x : NonZeroMeasureCarrier (𝟙_ (Type u))).val =
        (f.of x : NonZeroMeasureCarrier Y).val.sum fun y r ↦ r • (a.hom.of y).val := by
    rw [Effect.precomp_hom]
    change (NonZeroMeasureCarrier.join (NonZeroMeasureCarrier.map a.hom.of (f.of x))).val = _
    rw [NonZeroMeasureCarrier.val_join, NonZeroMeasureCarrier.val_map,
      Finsupp.sum_mapDomain_index (fun m ↦ zero_smul ℝ≥0 m.val)
        (fun m r₁ r₂ ↦ add_smul r₁ r₂ m.val)]
  have hev := congrArg (fun m : 𝟙_ (Type u) →₀ ℝ≥0 ↦ m PUnit.unit) hjoin
  change nzEffectVal (Effect.precomp f a) x = _ at hev
  rw [hev, Finsupp.sum_apply]
  exact Finsupp.sum_congr fun _ _ ↦ rfl

/-- Negative Remark 3.1 counterexample (1a): in `Kleisli nonZeroMeasureMonad`, precomposition with
scaling by `2` on `PUnit` fails to preserve the unit effect `1`. -/
theorem exists_precomp_ne_one_nonZeroMeasure :
    ∃ (X Y : Kleisli nonZeroMeasureMonad.{u}) (f : X ⟶ Y), Effect.precomp f 1 ≠ 1 := by
  let X : Kleisli nonZeroMeasureMonad.{u} := Kleisli.mk nonZeroMeasureMonad.{u} PUnit.{u + 1}
  let m₂ : NonZeroMeasureCarrier PUnit.{u + 1} :=
    nonZeroMeasureMonadUnitMulEquiv.{u}.symm (Units.mk0 2 two_ne_zero)
  let f : X ⟶ X := Kleisli.Hom.mk (↾fun _ ↦ m₂)
  refine ⟨X, X, f, fun h ↦ ?_⟩
  have heq := congrArg (fun e : Effect X ↦ nzEffectVal e PUnit.unit) h
  have hL : nzEffectVal (Effect.precomp f 1) PUnit.unit = 2 := by
    rw [nzEffectVal_precomp]
    have h1 : nzEffectVal (1 : Effect X) PUnit.unit = 1 := by
      change ((1 : Effect X).hom.of PUnit.unit).val PUnit.unit = 1
      change (NonZeroMeasureCarrier.dirac (PUnit.unit : 𝟙_ (Type u))).val PUnit.unit = 1
      simp
    have hm2 : (f.of PUnit.unit : NonZeroMeasureCarrier PUnit.{u + 1}).val =
        Finsupp.single PUnit.unit (2 : ℝ≥0) := rfl
    rw [hm2, Finsupp.sum_single_index (zero_mul _), h1, mul_one]
  have hR : nzEffectVal (1 : Effect X) PUnit.unit = 1 := by
    change (NonZeroMeasureCarrier.dirac (PUnit.unit : 𝟙_ (Type u))).val PUnit.unit = 1
    simp
  rw [hL, hR] at heq
  norm_num at heq

/-- Negative Remark 3.1 counterexample (1b): in `Kleisli nonZeroMeasureMonad`, precomposition with
`δ_true + δ_false : PUnit ⟶ Bool` fails to preserve effect multiplication (`5 ≠ 9`). -/
theorem exists_precomp_mul_ne_nonZeroMeasure :
    ∃ (X Y : Kleisli nonZeroMeasureMonad.{u}) (f : X ⟶ Y) (a b : Effect Y),
      Effect.precomp f (a * b) ≠ Effect.precomp f a * Effect.precomp f b := by
  let B := ULift.{u} Bool
  let X : Kleisli nonZeroMeasureMonad.{u} := Kleisli.mk nonZeroMeasureMonad.{u} PUnit.{u + 1}
  let Y : Kleisli nonZeroMeasureMonad.{u} := Kleisli.mk nonZeroMeasureMonad.{u} B
  let mF : NonZeroMeasureCarrier B :=
    ⟨Finsupp.single (ULift.up true) 1 + Finsupp.single (ULift.up false) 1, fun h0 ↦ by
      have hv := congrArg (fun m : B →₀ ℝ≥0 ↦ m (ULift.up true)) h0
      simp [Finsupp.single_apply] at hv⟩
  let f : X ⟶ Y := Kleisli.Hom.mk (↾fun _ ↦ mF)
  let c₂ : NonZeroMeasureCarrier (𝟙_ (Type u)) :=
    nonZeroMeasureMonadUnitMulEquiv.{u}.symm (Units.mk0 2 two_ne_zero)
  let c₁ : NonZeroMeasureCarrier (𝟙_ (Type u)) := NonZeroMeasureCarrier.dirac PUnit.unit
  let a : Effect Y := ⟨Kleisli.Hom.mk (↾fun y : B ↦ if y.down then c₂ else c₁)⟩
  refine ⟨X, Y, f, a, a, fun h ↦ ?_⟩
  have heq := congrArg (fun e : Effect X ↦ nzEffectVal e PUnit.unit) h
  have hpre : ∀ e : Effect Y,
      nzEffectVal (Effect.precomp f e) PUnit.unit =
        nzEffectVal e (ULift.up true) + nzEffectVal e (ULift.up false) := fun e ↦ by
    rw [nzEffectVal_precomp]
    have hmF : (f.of PUnit.unit : NonZeroMeasureCarrier B).val =
        Finsupp.single (ULift.up true) 1 + Finsupp.single (ULift.up false) 1 := rfl
    rw [hmF, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      one_mul, one_mul]
  have hc2 : nzEffectVal a (ULift.up true) = 2 := by
    change c₂.val PUnit.unit = 2
    exact Finsupp.single_eq_same
  have hc1 : nzEffectVal a (ULift.up false) = 1 := by
    change c₁.val PUnit.unit = 1
    exact Finsupp.single_eq_same
  have hL : nzEffectVal (Effect.precomp f (a * a)) PUnit.unit = 5 := by
    rw [hpre, nzEffectVal_mul, nzEffectVal_mul, hc2, hc1]
    norm_num
  have hR : nzEffectVal (Effect.precomp f a * Effect.precomp f a) PUnit.unit = 9 := by
    rw [nzEffectVal_mul, hpre, hc2, hc1]
    norm_num
  rw [hL, hR] at heq
  norm_num at heq

/-- Negative Remark 3.1 counterexample (2a): in `RelCat`, precomposition with the empty relation
`𝟙_ RelCat ⟶ 𝟙_ RelCat` fails to preserve the unit effect `1`. -/
theorem exists_precomp_ne_one_relCat :
    ∃ (X Y : RelCat.{u}) (f : X ⟶ Y), Effect.precomp f 1 ≠ 1 := by
  let f : 𝟙_ RelCat.{u} ⟶ 𝟙_ RelCat.{u} := RelCat.Hom.ofRel ∅
  refine ⟨𝟙_ RelCat.{u}, 𝟙_ RelCat.{u}, f, fun h ↦ ?_⟩
  have hmem :
      (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})) ~[(1 : Effect (𝟙_ RelCat.{u})).hom.rel]
        PUnit.unit := by
    rw [Effect.one_hom, relCat_counit_rel]
    trivial
  rw [← h] at hmem
  rcases hmem with ⟨_, hf, _⟩
  exact hf

/-- Negative Remark 3.1 counterexample (2b): in `RelCat`, precomposition with the total relation
`𝟙_ RelCat ⟶ Bool` fails to preserve effect multiplication. -/
theorem exists_precomp_mul_ne_relCat :
    ∃ (X Y : RelCat.{u}) (f : X ⟶ Y) (a b : Effect Y),
      Effect.precomp f (a * b) ≠ Effect.precomp f a * Effect.precomp f b := by
  let B := ULift.{u} Bool
  let X : RelCat.{u} := 𝟙_ RelCat.{u}
  let Y : RelCat.{u} := RelCat.graphFunctor.obj B
  let f : X ⟶ Y := RelCat.Hom.ofRel Set.univ
  let a : Effect Y := ⟨RelCat.Hom.ofRel { p | p.1 = ULift.up true }⟩
  let b : Effect Y := ⟨RelCat.Hom.ofRel { p | p.1 = ULift.up false }⟩
  refine ⟨X, Y, f, a, b, fun h ↦ ?_⟩
  have ha : (PUnit.unit : (X : RelCat.{u})) ~[(Effect.precomp f a).hom.rel]
      (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})) :=
    ⟨(ULift.up true : B), trivial, rfl⟩
  have hb : (PUnit.unit : (X : RelCat.{u})) ~[(Effect.precomp f b).hom.rel]
      (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})) :=
    ⟨(ULift.up false : B), trivial, rfl⟩
  have hmul : (PUnit.unit : (X : RelCat.{u})) ~[(Effect.precomp f a * Effect.precomp f b).hom.rel]
      (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})) := by
    rw [Effect.mul_hom]
    refine ⟨((PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})),
        (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u}))), ⟨rfl, rfl⟩,
      ⟨((PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u})),
        (PUnit.unit : (𝟙_ RelCat.{u} : RelCat.{u}))), ⟨ha, hb⟩, rfl⟩⟩
  rw [← h] at hmul
  rcases hmul with ⟨y, -, hcomp⟩
  rw [Effect.mul_hom] at hcomp
  rcases hcomp with ⟨p, ⟨hp₁, hp₂⟩, ⟨_, ⟨hq₁, hq₂⟩, _⟩⟩
  have htrue : p.1 = ULift.up true := hq₁
  have hfalse : p.2 = ULift.up false := hq₂
  have hy₁ : p.1 = y := hp₁
  have hy₂ : p.2 = y := hp₂
  have htf : (ULift.up true : B) = ULift.up false :=
    htrue.symm.trans (hy₁.trans (hy₂.symm.trans hfalse))
  cases htf

end Section3_1

/-! ### 6. Examples 3.7–3.9: Non-Zero Measures, Action Monads, and Free Abelian Groups -/

section Examples3_7_to_3_9

/-- Example 3.7 (`ex:nonzero_measures`): `nonZeroMeasureMonad` is not affine, since
`M*(1) ≃* ℝ≥0ˣ` is nontrivial. -/
theorem not_isAffineMonad_nonZeroMeasureMonad : ¬ IsAffineMonad nonZeroMeasureMonad.{u} := by
  rw [isAffineMonad_def]
  rintro ⟨e⟩
  have : Subsingleton (𝟙_ (Type u)) := subsingleton_typeUnit
  have hinj := injective_of_iso_type e
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (nonZeroMeasureMonad.{u}.obj (𝟙_ (Type u)))
  exact hxy (hinj (Subsingleton.elim _ _))

/-- Example 3.7 (`ex:nonzero_measures`): `nonZeroMeasureMonad` is weakly affine, since every
morphism `X ⟶ M*(1)` takes values in the multiplicative group `ℝ≥0ˣ`. -/
theorem isWeaklyAffineMonad_nonZeroMeasureMonad :
    IsWeaklyAffineMonad nonZeroMeasureMonad.{u} := by
  rw [isWeaklyAffineMonad_iff_forall_hom_isUnit]
  intro X f
  let e := kleisliTypeHomUnitEquiv nonZeroMeasureMonad.{u} nonZeroMeasureMonadUnitMulEquiv X
  simpa using (Group.isUnit (e f)).map e.symm

/-- `Kleisli nonZeroMeasureMonad` is a weakly Markov category (not Markov). -/
scoped instance isWeaklyMarkov_kleisli_nonZeroMeasureMonad :
    IsWeaklyMarkov (Kleisli nonZeroMeasureMonad.{u}) :=
  isWeaklyAffineMonad_nonZeroMeasureMonad.isWeaklyMarkov_kleisli

/-- Effects on `X` in `Kleisli nonZeroMeasureMonad` form the commutative group `X → ℝ≥0ˣ` under
pointwise multiplication. -/
@[expose]
noncomputable def kleisliNonZeroMeasureEffectMulEquiv (X : Type u) :
    Effect (Kleisli.mk nonZeroMeasureMonad.{u} X) ≃* (X → ℝ≥0ˣ) :=
  kleisliEffectUnitMulEquiv nonZeroMeasureMonad.{u} nonZeroMeasureMonadUnitMulEquiv X

theorem kleisliNonZeroMeasureEffectMulEquiv_def (X : Type u) :
    kleisliNonZeroMeasureEffectMulEquiv X =
      kleisliEffectUnitMulEquiv nonZeroMeasureMonad.{u} nonZeroMeasureMonadUnitMulEquiv X :=
  rfl

@[simp, grind =]
theorem kleisliNonZeroMeasureEffectMulEquiv_apply (X : Type u)
    (a : Effect (Kleisli.mk nonZeroMeasureMonad.{u} X)) (x : X) :
    (kleisliNonZeroMeasureEffectMulEquiv X a x : ℝ≥0) =
      (a.hom.of x : NonZeroMeasureCarrier (𝟙_ (Type u))).val PUnit.unit :=
  rfl

@[grind =]
theorem kleisliNonZeroMeasureEffectMulEquiv_symm_apply_of (X : Type u) (φ : X → ℝ≥0ˣ) (x : X) :
    (((kleisliNonZeroMeasureEffectMulEquiv X).symm φ).hom.of x :
        NonZeroMeasureCarrier (𝟙_ (Type u))).val =
      Finsupp.single PUnit.unit (φ x : ℝ≥0) :=
  rfl

/-- Explicit pointwise inversion formula for effects in `Kleisli nonZeroMeasureMonad`. -/
@[grind =]
theorem kleisliNonZeroMeasure_effect_inv_apply {X : Type u}
    (a : Effect (Kleisli.mk nonZeroMeasureMonad.{u} X)) (x : X) :
    ((a⁻¹).hom.of x : NonZeroMeasureCarrier (𝟙_ (Type u))).val PUnit.unit =
      ((a.hom.of x : NonZeroMeasureCarrier (𝟙_ (Type u))).val PUnit.unit)⁻¹ := by
  have h := congrArg (fun φ : X → ℝ≥0ˣ ↦ (φ x : ℝ≥0))
    ((kleisliNonZeroMeasureEffectMulEquiv X).map_inv a)
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val] at h
  exact h

/-- Example 3.7 (`ex:nonzero_measures`): `measureMonad` (including the zero measure) is not weakly
affine, since `M(1) ≃* ℝ≥0` is not a group. -/
theorem not_isWeaklyAffineMonad_measureMonad : ¬ IsWeaklyAffineMonad measureMonad.{u} := by
  rw [isWeaklyAffineMonad_iff_forall_hom_isUnit]
  intro h
  let e := kleisliTypeHomUnitEquiv measureMonad.{u} measureMonadUnitMulEquiv PUnit.{u + 1}
  have hu : IsUnit (fun _ : PUnit.{u + 1} ↦ (0 : ℝ≥0)) := by
    simpa [e] using (h PUnit.{u + 1} (e.symm 0)).map e
  obtain ⟨u, hu⟩ := hu
  have hmul := congrArg (fun φ : PUnit.{u + 1} → ℝ≥0 ↦ φ PUnit.unit) u.mul_inv
  have hval := congrArg (fun φ : PUnit.{u + 1} → ℝ≥0 ↦ φ PUnit.unit) hu
  change (u.val PUnit.unit) * (u.inv PUnit.unit) = 1 at hmul
  rw [hval, zero_mul] at hmul
  exact zero_ne_one hmul

/-- `Kleisli measureMonad` is not a weakly Markov category. -/
theorem not_isWeaklyMarkov_kleisli_measureMonad :
    ¬ IsWeaklyMarkov (Kleisli measureMonad.{u}) := by
  rw [isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad]
  exact not_isWeaklyAffineMonad_measureMonad

/-- Effects on `X` in `Kleisli (actionMonad A)` identify multiplicatively with `X → A`. -/
@[expose]
def kleisliActionEffectMulEquiv (A : Type u) [CommMonoid A] (X : Type u) :
    Effect (Kleisli.mk (actionMonad A) X) ≃* (X → A) :=
  kleisliEffectUnitMulEquiv (actionMonad A) (actionMonadUnitMulEquiv A) X

theorem kleisliActionEffectMulEquiv_def (A : Type u) [CommMonoid A] (X : Type u) :
    kleisliActionEffectMulEquiv A X =
      kleisliEffectUnitMulEquiv (actionMonad A) (actionMonadUnitMulEquiv A) X :=
  rfl

@[simp, grind =]
theorem kleisliActionEffectMulEquiv_apply (A : Type u) [CommMonoid A] (X : Type u)
    (a : Effect (Kleisli.mk (actionMonad A) X)) (x : X) :
    kleisliActionEffectMulEquiv A X a x = (a.hom.of x : A × 𝟙_ (Type u)).1 :=
  rfl

@[grind =]
theorem kleisliActionEffectMulEquiv_symm_apply_of (A : Type u) [CommMonoid A] (X : Type u)
    (φ : X → A) (x : X) :
    ((kleisliActionEffectMulEquiv A X).symm φ).hom.of x =
      ((φ x, PUnit.unit) : A × 𝟙_ (Type u)) :=
  rfl

/-- Example 3.8 (`ex:abelian_group`): the action monad `actionMonad A` for a commutative monoid
`A` is weakly affine if and only if every element of `A` is a unit. -/
theorem isWeaklyAffineMonad_actionMonad_iff (A : Type u) [CommMonoid A] :
    IsWeaklyAffineMonad (actionMonad A) ↔ ∀ a : A, IsUnit a := by
  rw [isWeaklyAffineMonad_iff_forall_hom_isUnit]
  constructor
  · intro h a
    let e := kleisliTypeHomUnitEquiv (actionMonad A) (actionMonadUnitMulEquiv A) PUnit.{u + 1}
    have hu : IsUnit (fun _ : PUnit.{u + 1} ↦ a) := by
      simpa [e] using (h PUnit.{u + 1} (e.symm (fun _ ↦ a))).map e
    exact Pi.isUnit_iff.mp hu PUnit.unit
  · intro h X f
    let e := kleisliTypeHomUnitEquiv (actionMonad A) (actionMonadUnitMulEquiv A) X
    have hu : IsUnit (e f) := Pi.isUnit_iff.mpr fun x ↦ h (e f x)
    simpa using hu.map e.symm

/-- Example 3.8 (`ex:abelian_group`): `actionMonad A` is weakly affine if and only if the
commutative monoid `A` extends to a `Group` structure. -/
theorem isWeaklyAffineMonad_actionMonad_iff_exists_group (A : Type u) [CommMonoid A] :
    IsWeaklyAffineMonad (actionMonad A) ↔ ∃ g : Group A, g.toMonoid = ‹CommMonoid A›.toMonoid :=
  (isWeaklyAffineMonad_actionMonad_iff A).trans exists_group_eq_toMonoid_iff_forall_isUnit.symm

/-- Example 3.8 (`ex:abelian_group`): `Kleisli (actionMonad A)` is weakly Markov if and only if
every element of `A` is a unit. -/
theorem isWeaklyMarkov_kleisli_actionMonad_iff (A : Type u) [CommMonoid A] :
    IsWeaklyMarkov (Kleisli (actionMonad A)) ↔ ∀ a : A, IsUnit a :=
  (isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad (actionMonad A)).trans
    (isWeaklyAffineMonad_actionMonad_iff A)

/-- Example 3.8 (`ex:abelian_group`): the action monad `actionMonad A` is affine if and only if
`A` is a subsingleton (trivial monoid). -/
theorem isAffineMonad_actionMonad_iff (A : Type u) [CommMonoid A] :
    IsAffineMonad (actionMonad A) ↔ Subsingleton A := by
  constructor
  · rw [isAffineMonad_def]
    rintro ⟨e⟩
    have : Subsingleton (𝟙_ (Type u)) := subsingleton_typeUnit
    have hinj := injective_of_iso_type e
    refine ⟨fun a₁ a₂ ↦ ?_⟩
    have hpair : (actionMonadUnitMulEquiv A).symm a₁ = (actionMonadUnitMulEquiv A).symm a₂ :=
      hinj (Subsingleton.elim _ _)
    exact (actionMonadUnitMulEquiv A).symm.injective hpair
  · intro _
    rw [isAffineMonad_iff_toUnit_comp_eta]
    apply ConcreteCategory.hom_ext
    rintro ⟨a, u⟩
    cases u
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-- Example 3.9 (`ex:nonexample`): the free abelian group monad `freeAbelianGroupMonad` is not
weakly affine, since the induced multiplication on `F(1) ≃* ℤ` is integer multiplication. -/
theorem not_isWeaklyAffineMonad_freeAbelianGroupMonad :
    ¬ IsWeaklyAffineMonad freeAbelianGroupMonad.{u} := by
  rw [isWeaklyAffineMonad_iff_forall_hom_isUnit]
  intro h
  let e := kleisliTypeHomUnitEquiv freeAbelianGroupMonad.{u}
    freeAbelianGroupMonadUnitMulEquiv PUnit.{u + 1}
  have hu : IsUnit (fun _ : PUnit.{u + 1} ↦ (2 : ℤ)) := by
    simpa [e] using (h PUnit.{u + 1} (e.symm (fun _ ↦ (2 : ℤ)))).map e
  have h2 : IsUnit (2 : ℤ) := Pi.isUnit_iff.mp hu PUnit.unit
  rcases Int.isUnit_iff.mp h2 with hpos | hneg <;> norm_num at *

/-- `Kleisli freeAbelianGroupMonad` is not a weakly Markov category. -/
theorem not_isWeaklyMarkov_kleisli_freeAbelianGroupMonad :
    ¬ IsWeaklyMarkov (Kleisli freeAbelianGroupMonad.{u}) := by
  rw [isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad]
  exact not_isWeaklyAffineMonad_freeAbelianGroupMonad

end Examples3_7_to_3_9

end Papers.arxiv_2303_14049
