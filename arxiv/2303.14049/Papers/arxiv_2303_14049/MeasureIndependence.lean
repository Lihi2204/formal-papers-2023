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

public import Papers.arxiv_2303_14049.CommutativeMonad
public import Papers.arxiv_2303_14049.ConditionalIndependence
public import Papers.arxiv_2303_14049.MeasureMonad
import Papers.arxiv_2303_14049.ConcreteMonads

/-!
# Measure-Theoretic Independence Examples and Localised Independence

This module formalizes the concrete measure-theoretic and distribution examples from Section 4 of
Tobias Fritz, Fabio Gadducci, Paolo Perrone, and Davide Trotta, *Weakly Markov categories and
weakly affine monads* (`arXiv:2303.14049`), under standard Lean axioms.

Specifically, it establishes:
* Binary conditional independence in the Markov Kleisli category of the distribution monad `D`
  as pointwise equality with the product of marginals (Example 4.2).
* Conditional independence of the zero morphism in the Kleisli category of the measure monad `M`,
  together with the failure of uniqueness of factorizations relative to marginals and the boundary
  case `n = 0` (Example 4.4).
* Failure of the associativity square of the measure monad `M` to be a pullback square (Example
  4.9).
* Verification that `Kleisli measureMonad` nevertheless satisfies the localised independence
  property `HasLocalisedIndependence`, separating localised independence from the associativity
  pullback condition (Remark 4.10).

## Main declarations

* `Papers.«arxiv-2303.14049».kleisliDist_marginalFst_apply`,
  `Papers.«arxiv-2303.14049».kleisliDist_marginalSnd_apply`,
  `Papers.«arxiv-2303.14049».exhibitsCondIndep₂_kleisli_distMonad_iff`,
  `Papers.«arxiv-2303.14049».exhibitsCondIndep₂_kleisli_distMonad_iff_apply`: marginal formulas
  and product-of-marginals characterization of binary conditional independence in
  `Kleisli distMonad`.
* `Papers.«arxiv-2303.14049».zeroMeasureKleisli`,
  `Papers.«arxiv-2303.14049».exhibitsCondIndep_zeroMeasureKleisli`,
  `Papers.«arxiv-2303.14049».zeroMeasureKleisli_pair_eq_copyProd_any`,
  `Papers.«arxiv-2303.14049».marginalFst_zeroMeasureKleisli`,
  `Papers.«arxiv-2303.14049».marginalSnd_zeroMeasureKleisli`: the zero-measure morphism in
  `Kleisli measureMonad` exhibits conditional independence for every `n ≥ 1`, while admitting
  arbitrary non-marginal factors.
* `Papers.«arxiv-2303.14049».measureMonad_assoc_zero_right_eq`,
  `Papers.«arxiv-2303.14049».measureMonad_assoc_no_common_preimage`,
  `Papers.«arxiv-2303.14049».not_isPullback_measureMonad_assoc`: failure of the associativity
  square of `measureMonad` to be a pullback.
* `Papers.«arxiv-2303.14049».kleisliMeasure_marginalFst_apply`,
  `Papers.«arxiv-2303.14049».kleisliMeasure_marginalSnd_apply`,
  `Papers.«arxiv-2303.14049».measureProd_eq_ternary_of_bipartite`,
  `Papers.«arxiv-2303.14049».hasLocalisedIndependence_kleisli_measureMonad`: marginal pushforward
  formulas, algebraic factorization of bipartite-factoring `ℝ≥0`-measures, and proof that
  `Kleisli measureMonad` satisfies `HasLocalisedIndependence`.

## Source correspondence

Formalizes material from Tobias Fritz, Fabio Gadducci, Paolo Perrone, and Davide Trotta,
*Weakly Markov categories and weakly affine monads*, `arXiv:2303.14049`:
* Section 4, Example 4.2 (lines 628–630): `kleisliDist_marginalFst_apply`,
  `kleisliDist_marginalSnd_apply`, `exhibitsCondIndep₂_kleisli_distMonad_iff`,
  `exhibitsCondIndep₂_kleisli_distMonad_iff_apply`.
* Section 4, Example 4.4 (`\label{zeromeasure}`, lines 656–659): `zeroMeasureKleisli`,
  `exhibitsCondIndep_zeroMeasureKleisli`, `not_exhibitsCondIndep_zero_zeroMeasure`,
  `zeroMeasureKleisli_pair_eq_copyProd_any`, `marginalFst_zeroMeasureKleisli`,
  `marginalSnd_zeroMeasureKleisli`.
* Section 4, Example 4.9 (lines 809–819): `measureMonad_assoc_zero_right_eq`,
  `measureMonad_assoc_no_common_preimage`, `not_isPullback_measureMonad_assoc`.
* Section 4, Remark 4.10 (lines 820–826): `kleisliMeasure_marginalFst_apply`,
  `kleisliMeasure_marginalSnd_apply`, `measureProd_eq_ternary_of_bipartite`,
  `hasLocalisedIndependence_kleisli_measureMonad`.
-/

public section

universe u

namespace Papers.arxiv_2303_14049

open scoped Papers.arxiv_2303_14049
open CategoryTheory MonoidalCategory CartesianMonoidalCategory ComonObj
open scoped NNReal

attribute [local simp] types_tensorObj_def types_tensorUnit_def

local instance instLocalIsCommutativeMonadMeasure :
    IsCommutativeMonad measureMonad.{u} where

local instance instLocalIsCommutativeMonadDist :
    IsCommutativeMonad distMonad.{u} where

private theorem types_fst_apply {X Y : Type u} (p : X ⊗ Y) :
    dsimp% fst X Y p = p.1 := by
  rw [SemiCartesianMonoidalCategory.fst_def]
  change ((X ◁ toUnit Y) ≫ (ρ_ X).hom) p = p.1
  rfl

private theorem types_snd_apply {X Y : Type u} (p : X ⊗ Y) :
    dsimp% snd X Y p = p.2 := by
  rw [SemiCartesianMonoidalCategory.snd_def]
  change ((toUnit X ▷ Y) ≫ (λ_ Y).hom) p = p.2
  rfl

/-! ### Example 4.2: Binary conditional independence in `Kleisli distMonad` -/

private theorem isAffineMonad_distMonad : IsAffineMonad distMonad.{u} := by
  rw [isAffineMonad_iff_toUnit_comp_eta]
  apply ConcreteCategory.hom_ext
  intro p
  exact Subsingleton.elim _ _

/-- First marginal of a morphism `f : A ⟶ X ⊗ Y` in `Kleisli distMonad` as a pushforward along
`Prod.fst`. -/
@[grind =]
theorem kleisliDist_marginalFst_apply {A X Y : Type u}
    (f : Kleisli.mk distMonad.{u} A ⟶ Kleisli.mk distMonad.{u} X ⊗ Kleisli.mk distMonad.{u} Y)
    (a : A) :
    (dsimp% (marginalFst f).of a).val = Finsupp.mapDomain Prod.fst (dsimp% f.of a).val := by
  rw [kleisli_marginalFst_of]
  change (DistCarrier.map (⇑(fst X Y)) (dsimp% f.of a)).val = _
  rw [DistCarrier.val_map]
  have hfst : (⇑(fst X Y) : X × Y → X) = Prod.fst := funext types_fst_apply
  rw [hfst]

/-- Pointwise fiber-sum formula for the first marginal in `Kleisli distMonad`. -/
theorem kleisliDist_marginalFst_apply_sum {A X Y : Type u} [DecidableEq X]
    (f : Kleisli.mk distMonad.{u} A ⟶ Kleisli.mk distMonad.{u} X ⊗ Kleisli.mk distMonad.{u} Y)
    (a : A) (x : X) :
    (dsimp% (marginalFst f).of a).val x =
      (dsimp% f.of a).val.sum fun p r ↦ if p.1 = x then r else 0 := by
  rw [kleisliDist_marginalFst_apply, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  exact Finsupp.single_apply

/-- Second marginal of a morphism `f : A ⟶ X ⊗ Y` in `Kleisli distMonad` as a pushforward along
`Prod.snd`. -/
@[grind =]
theorem kleisliDist_marginalSnd_apply {A X Y : Type u}
    (f : Kleisli.mk distMonad.{u} A ⟶ Kleisli.mk distMonad.{u} X ⊗ Kleisli.mk distMonad.{u} Y)
    (a : A) :
    (dsimp% (marginalSnd f).of a).val = Finsupp.mapDomain Prod.snd (dsimp% f.of a).val := by
  rw [kleisli_marginalSnd_of]
  change (DistCarrier.map (⇑(snd X Y)) (dsimp% f.of a)).val = _
  rw [DistCarrier.val_map]
  have hsnd : (⇑(snd X Y) : X × Y → Y) = Prod.snd := funext types_snd_apply
  rw [hsnd]

/-- Pointwise fiber-sum formula for the second marginal in `Kleisli distMonad`. -/
theorem kleisliDist_marginalSnd_apply_sum {A X Y : Type u} [DecidableEq Y]
    (f : Kleisli.mk distMonad.{u} A ⟶ Kleisli.mk distMonad.{u} X ⊗ Kleisli.mk distMonad.{u} Y)
    (a : A) (y : Y) :
    (dsimp% (marginalSnd f).of a).val y =
      (dsimp% f.of a).val.sum fun p r ↦ if p.2 = y then r else 0 := by
  rw [kleisliDist_marginalSnd_apply, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  exact Finsupp.single_apply

/-- Example 4.2: in `Kleisli distMonad`, a morphism `f : A ⟶ X ⊗ Y` exhibits conditional
independence if and only if at every `a : A` its value equals the product of its two marginals.
-/
theorem exhibitsCondIndep₂_kleisli_distMonad_iff {A X Y : Type u}
    (f : Kleisli.mk distMonad.{u} A ⟶ Kleisli.mk distMonad.{u} X ⊗ Kleisli.mk distMonad.{u} Y) :
    ExhibitsCondIndep₂ f ↔
      ∀ a : A, (dsimp% f.of a).val =
        measureProd (dsimp% (marginalFst f).of a).val (dsimp% (marginalSnd f).of a).val := by
  let _ : MarkovCategory (Kleisli distMonad.{u}) :=
    markovCategoryKleisliOfIsAffineMonad distMonad.{u} isAffineMonad_distMonad
  rw [exhibitsCondIndep₂_iff_eq_copyProd_marginals, Kleisli.hom_ext_iff,
    ConcreteCategory.hom_ext_iff]
  constructor
  · intro h a
    have ha := congrArg (Subtype.val : DistCarrier (X × Y) → _) (h a)
    rw [kleisli_copyProd_of] at ha
    simpa [lift_apply] using ha
  · intro h a
    refine DistCarrier.ext ?_
    rw [kleisli_copyProd_of]
    simpa [lift_apply] using h a

/-- Pointwise coordinate form of Example 4.2 for `Kleisli distMonad`. -/
theorem exhibitsCondIndep₂_kleisli_distMonad_iff_apply {A X Y : Type u}
    (f : Kleisli.mk distMonad.{u} A ⟶ Kleisli.mk distMonad.{u} X ⊗ Kleisli.mk distMonad.{u} Y) :
    ExhibitsCondIndep₂ f ↔
      ∀ (a : A) (x : X) (y : Y),
        (dsimp% f.of a).val (x, y) =
          (dsimp% (marginalFst f).of a).val x * (dsimp% (marginalSnd f).of a).val y := by
  rw [exhibitsCondIndep₂_kleisli_distMonad_iff]
  constructor
  · intro h a x y
    rw [h a, measureProd_apply]
  · intro h a
    refine Finsupp.ext fun ⟨x, y⟩ ↦ ?_
    rw [measureProd_apply]
    exact h a x y

/-! ### Example 4.4: Zero measure in `Kleisli measureMonad` -/

/-- The zero-measure morphism `A ⟶ Y` in `Kleisli measureMonad`, sending every `a : A` to the
zero measure on `Y.of`. -/
noncomputable def zeroMeasureKleisli (A : Type u) (Y : Kleisli measureMonad.{u}) :
    Kleisli.mk measureMonad.{u} A ⟶ Y :=
  Kleisli.Hom.mk (↾fun _ ↦ (0 : Y.of →₀ ℝ≥0))

/-- Unfolding equation for `zeroMeasureKleisli`. -/
theorem zeroMeasureKleisli_def (A : Type u) (Y : Kleisli measureMonad.{u}) :
    zeroMeasureKleisli A Y = Kleisli.Hom.mk (↾fun _ ↦ (0 : Y.of →₀ ℝ≥0)) := by
  unfold zeroMeasureKleisli
  rfl

@[simp, grind =]
theorem zeroMeasureKleisli_of_apply (A : Type u) (Y : Kleisli measureMonad.{u}) (a : A) :
    dsimp% (zeroMeasureKleisli A Y).of a = (0 : Y.of →₀ ℝ≥0) := by
  unfold zeroMeasureKleisli
  rfl

/-- Taking the copy-product of a zero-measure morphism on the left with any morphism on the right
yields the zero-measure morphism on the tensor product. -/
theorem zeroMeasureKleisli_copyProd_left (A : Type u) {Y₁ Y₂ : Kleisli measureMonad.{u}}
    (g₂ : Kleisli.mk measureMonad.{u} A ⟶ Y₂) :
    copyProd (zeroMeasureKleisli A Y₁) g₂ = zeroMeasureKleisli A (Y₁ ⊗ Y₂) := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.hom_ext
  intro a
  rw [kleisli_copyProd_of]
  change measureProd (dsimp% (zeroMeasureKleisli A Y₁).of a) (dsimp% g₂.of a) = 0
  simp

/-- Any `n`-ary copy-product of zero-measure morphisms with `n ≥ 1` equals the zero-measure
morphism into the `n`-ary tensor product. -/
theorem copyProdTuple_zeroMeasureKleisli :
    ∀ {n : ℕ} [NeZero n] (A : Type u) (X : Fin n → Type u),
      copyProdTuple (C := Kleisli measureMonad.{u})
          (fun i ↦ zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} (X i))) =
        zeroMeasureKleisli A
          (tensorTuple (C := Kleisli measureMonad.{u})
            (fun i ↦ Kleisli.mk measureMonad.{u} (X i)))
  | 0, _, _, _ => absurd (rfl : (0 : ℕ) = 0) (NeZero.ne (0 : ℕ))
  | 1, _, _, _ => rfl
  | m + 2, _, A, X => by
      have ih := copyProdTuple_zeroMeasureKleisli (n := m + 1) A (fun j ↦ X j.succ)
      change copyProd (zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} (X 0)))
          (copyProdTuple (C := Kleisli measureMonad.{u})
            (fun j ↦ zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} (X j.succ)))) =
        zeroMeasureKleisli A
          (Kleisli.mk measureMonad.{u} (X 0) ⊗
            tensorTuple (C := Kleisli measureMonad.{u})
              (fun j ↦ Kleisli.mk measureMonad.{u} (X j.succ)))
      rw [ih, zeroMeasureKleisli_copyProd_left]

/-- Example 4.4 (`\label{zeromeasure}`): for any `n ≥ 1`, any input `A`, and any output family
`X`, the zero-measure morphism exhibits conditional independence of its outputs given `A`. -/
theorem exhibitsCondIndep_zeroMeasureKleisli {n : ℕ} [NeZero n] (A : Type u)
    (X : Fin n → Type u) :
    ExhibitsCondIndep (C := Kleisli measureMonad.{u})
      (X := fun i ↦ Kleisli.mk measureMonad.{u} (X i))
      (zeroMeasureKleisli A _) :=
  ⟨fun i ↦ zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} (X i)),
    (copyProdTuple_zeroMeasureKleisli A X).symm⟩

/-- Boundary remark for `n = 0`: when `A` is nonempty, the zero-measure morphism `A ⟶ 𝟙` does
not exhibit conditional independence, because the empty `copyProdTuple` is the unit-mass discard
morphism `ε[A]`. -/
theorem not_exhibitsCondIndep_zero_zeroMeasure (A : Type u) [Nonempty A] (X : Fin 0 → Type u) :
    ¬ ExhibitsCondIndep (C := Kleisli measureMonad.{u})
        (X := fun i ↦ Kleisli.mk measureMonad.{u} (X i))
        (zeroMeasureKleisli A _) := by
  rintro ⟨g, hg⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  have ha := congrArg (fun k : Kleisli.mk measureMonad.{u} A ⟶ 𝟙_ (Kleisli measureMonad.{u}) ↦
    dsimp% k.of a) hg
  change (0 : PUnit →₀ ℝ≥0) = (ε[Kleisli.mk measureMonad.{u} A]).of a at ha
  rw [kleisli_counit_of] at ha
  have h0 : (0 : PUnit →₀ ℝ≥0) PUnit.unit =
      (Finsupp.single (PUnit.unit : 𝟙_ (Type u)) (1 : ℝ≥0)) PUnit.unit :=
    congrArg (fun μ : PUnit →₀ ℝ≥0 ↦ μ PUnit.unit) ha
  simp at h0

/-- Explicit binary form of Example 4.4 at `A = 𝟙_ (Type u)`: the zero measure on `X × Y` equals
the product of the zero measure on `X` with any measure `m` on `Y`. -/
theorem zeroMeasureKleisli_pair_eq_copyProd_any (X Y : Type u) (m : Y →₀ ℝ≥0) :
    zeroMeasureKleisli (𝟙_ (Type u))
        (Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y) =
      copyProd (zeroMeasureKleisli (𝟙_ (Type u)) (Kleisli.mk measureMonad.{u} X))
        (Kleisli.Hom.mk (↾fun _ ↦ m)) :=
  (zeroMeasureKleisli_copyProd_left (𝟙_ (Type u)) (Kleisli.Hom.mk (↾fun _ ↦ m))).symm

/-- Both marginals of a zero-measure morphism are zero: first marginal. -/
@[simp, grind =]
theorem marginalFst_zeroMeasureKleisli (A X Y : Type u) :
    marginalFst
        (zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)) =
      zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} X) := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.hom_ext
  intro a
  rw [kleisli_marginalFst_of]
  change Finsupp.mapDomain (⇑(fst X Y)) (0 : X × Y →₀ ℝ≥0) = 0
  exact Finsupp.mapDomain_zero

/-- Both marginals of a zero-measure morphism are zero: second marginal. -/
@[simp, grind =]
theorem marginalSnd_zeroMeasureKleisli (A X Y : Type u) :
    marginalSnd
        (zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)) =
      zeroMeasureKleisli A (Kleisli.mk measureMonad.{u} Y) := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.hom_ext
  intro a
  rw [kleisli_marginalSnd_of]
  change Finsupp.mapDomain (⇑(snd X Y)) (0 : X × Y →₀ ℝ≥0) = 0
  exact Finsupp.mapDomain_zero

/-- Any Dirac measure `δ_{y₀}` on `Y` gives a valid second factor in
`zeroMeasureKleisli_pair_eq_copyProd_any` that differs from the second marginal `0`. -/
theorem zeroMeasureKleisli_dirac_factor_ne_marginalSnd (X Y : Type u) (y₀ : Y) :
    (Kleisli.Hom.mk (↾fun _ : 𝟙_ (Type u) ↦ Finsupp.single y₀ (1 : ℝ≥0)) :
        Kleisli.mk measureMonad.{u} (𝟙_ (Type u)) ⟶ Kleisli.mk measureMonad.{u} Y) ≠
      marginalSnd (zeroMeasureKleisli (𝟙_ (Type u))
        (Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)) := by
  intro h
  rw [marginalSnd_zeroMeasureKleisli] at h
  have hp := congrArg (fun k : Kleisli.mk measureMonad.{u} (𝟙_ (Type u)) ⟶
      Kleisli.mk measureMonad.{u} Y ↦
    (dsimp% k.of PUnit.unit) y₀) h
  simp only [types_tensorUnit_def] at hp
  rw [zeroMeasureKleisli_of_apply] at hp
  simp at hp

/-! ### Example 4.9: Failure of the associativity pullback for `measureMonad` -/

/-- Along the cospan of the associativity square of `measureMonad`, both `(0, p)` in
`MX × M(Y × Z)` and `(q, 0)` in `M(X × Y) × MZ` map to the zero measure in `M(X × (Y × Z))`. -/
theorem measureMonad_assoc_zero_right_eq {X Y Z : Type u}
    (p : Y × Z →₀ ℝ≥0) (q : X × Y →₀ ℝ≥0) :
    dsimp% Functor.LaxMonoidal.μ measureMonad.toFunctor X (Y ⊗ Z) ((0 : X →₀ ℝ≥0), p) =
        (0 : X × (Y × Z) →₀ ℝ≥0) ∧
      dsimp% (Functor.LaxMonoidal.μ measureMonad.toFunctor (X ⊗ Y) Z ≫
          measureMonad.map (α_ X Y Z).hom) (q, (0 : Z →₀ ℝ≥0)) =
        (0 : X × (Y × Z) →₀ ℝ≥0) := by
  constructor
  · simp
  · change Finsupp.mapDomain (⇑(α_ X Y Z).hom) (measureProd q (0 : Z →₀ ℝ≥0)) = 0
    simp

/-- No triple `(mX, mY, mZ)` in `MX × MY × MZ` can map simultaneously to `(0, p)` and `(q, 0)`
when `p ≠ 0` and `q ≠ 0`. -/
theorem measureMonad_assoc_no_common_preimage {X Y Z : Type u}
    {p : Y × Z →₀ ℝ≥0} {q : X × Y →₀ ℝ≥0} (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ ∃ (mX : X →₀ ℝ≥0) (mY : Y →₀ ℝ≥0) (mZ : Z →₀ ℝ≥0),
      mX = 0 ∧ measureProd mY mZ = p ∧ measureProd mX mY = q ∧ mZ = 0 := by
  rintro ⟨mX, mY, mZ, rfl, hp', hq', rfl⟩
  have hp0 : totalMass p = 0 := by rw [← hp', measureProd_zero_right, totalMass_zero]
  have hq0 : totalMass q = 0 := by rw [← hq', measureProd_zero_left, totalMass_zero]
  have hmul : totalMass p * totalMass q = 0 := by rw [hp0, hq0, mul_zero]
  exact mul_ne_zero (totalMass_ne_zero.mpr hp) (totalMass_ne_zero.mpr hq) hmul

/-- Example 4.9: for any nonempty types `X`, `Y`, `Z`, the associativity square of `measureMonad`
fails to be a pullback square. -/
theorem not_isPullback_measureMonad_assoc (X Y Z : Type u)
    [Nonempty X] [Nonempty Y] [Nonempty Z] :
    ¬ IsPullback
        (measureMonad.obj X ◁ Functor.LaxMonoidal.μ measureMonad.toFunctor Y Z)
        ((α_ (measureMonad.obj X) (measureMonad.obj Y) (measureMonad.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ measureMonad.toFunctor X Y ▷ measureMonad.obj Z))
        (Functor.LaxMonoidal.μ measureMonad.toFunctor X (Y ⊗ Z))
        (Functor.LaxMonoidal.μ measureMonad.toFunctor (X ⊗ Y) Z ≫
          measureMonad.map (α_ X Y Z).hom) := by
  intro hpb
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let p : Y × Z →₀ ℝ≥0 := Finsupp.single (y₀, z₀) 1
  let q : X × Y →₀ ℝ≥0 := Finsupp.single (x₀, y₀) 1
  have hp : p ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hq : q ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  let fstCone : PUnit ⟶ measureMonad.obj X ⊗ measureMonad.obj (Y ⊗ Z) :=
    ↾fun _ ↦ ((0 : X →₀ ℝ≥0), p)
  let sndCone : PUnit ⟶ measureMonad.obj (X ⊗ Y) ⊗ measureMonad.obj Z :=
    ↾fun _ ↦ (q, (0 : Z →₀ ℝ≥0))
  have hcomm :
      fstCone ≫ Functor.LaxMonoidal.μ measureMonad.toFunctor X (Y ⊗ Z) =
        sndCone ≫ (Functor.LaxMonoidal.μ measureMonad.toFunctor (X ⊗ Y) Z ≫
          measureMonad.map (α_ X Y Z).hom) := by
    apply ConcreteCategory.hom_ext
    intro u
    cases u
    have heq := measureMonad_assoc_zero_right_eq p q
    exact heq.1.trans heq.2.symm
  let c : Limits.PullbackCone
      (Functor.LaxMonoidal.μ measureMonad.toFunctor X (Y ⊗ Z))
      (Functor.LaxMonoidal.μ measureMonad.toFunctor (X ⊗ Y) Z ≫
        measureMonad.map (α_ X Y Z).hom) :=
    Limits.PullbackCone.mk fstCone sndCone hcomm
  let l : PUnit ⟶ measureMonad.obj X ⊗ (measureMonad.obj Y ⊗ measureMonad.obj Z) :=
    hpb.isLimit.lift c
  have hl_top : l ≫ (measureMonad.obj X ◁ Functor.LaxMonoidal.μ measureMonad.toFunctor Y Z) =
      fstCone :=
    hpb.isLimit.fac c .left
  have hl_left :
      l ≫ ((α_ (measureMonad.obj X) (measureMonad.obj Y) (measureMonad.obj Z)).inv ≫
          (Functor.LaxMonoidal.μ measureMonad.toFunctor X Y ▷ measureMonad.obj Z)) =
        sndCone :=
    hpb.isLimit.fac c .right
  have htop_pt := congrArg
    (fun k : PUnit ⟶ measureMonad.obj X ⊗ measureMonad.obj (Y ⊗ Z) ↦ k PUnit.unit) hl_top
  have hleft_pt := congrArg
    (fun k : PUnit ⟶ measureMonad.obj (X ⊗ Y) ⊗ measureMonad.obj Z ↦ k PUnit.unit) hl_left
  rcases hlt : l PUnit.unit with ⟨mX, mY, mZ⟩
  have htop_pair : (mX, measureProd mY mZ) = ((0 : X →₀ ℝ≥0), p) := by
    change (measureMonad.obj X ◁ Functor.LaxMonoidal.μ measureMonad.toFunctor Y Z)
        (l PUnit.unit) = ((0 : X →₀ ℝ≥0), p) at htop_pt
    rw [whiskerLeft_apply, hlt] at htop_pt
    exact htop_pt
  have hleft_pair : (measureProd mX mY, mZ) = (q, (0 : Z →₀ ℝ≥0)) := by
    change (Functor.LaxMonoidal.μ measureMonad.toFunctor X Y ▷ measureMonad.obj Z)
        ((α_ (measureMonad.obj X) (measureMonad.obj Y) (measureMonad.obj Z)).inv (l PUnit.unit)) =
      (q, (0 : Z →₀ ℝ≥0)) at hleft_pt
    rw [hlt, associator_inv_apply, whiskerRight_apply] at hleft_pt
    exact hleft_pt
  exact measureMonad_assoc_no_common_preimage hp hq
    ⟨mX, mY, mZ,
      congrArg Prod.fst htop_pair, congrArg Prod.snd htop_pair,
      congrArg Prod.fst hleft_pair, congrArg Prod.snd hleft_pair⟩

/-! ### Remark 4.10: Localised independence for `Kleisli measureMonad` -/

/-- First marginal of a morphism `f : A ⟶ X ⊗ Y` in `Kleisli measureMonad` as a pushforward along
`Prod.fst`. -/
@[grind =]
theorem kleisliMeasure_marginalFst_apply {A X Y : Type u}
    (f : Kleisli.mk measureMonad.{u} A ⟶
      Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)
    (a : A) :
    dsimp% (marginalFst f).of a = Finsupp.mapDomain Prod.fst (dsimp% f.of a) := by
  rw [kleisli_marginalFst_of]
  change Finsupp.mapDomain (⇑(fst X Y)) (dsimp% f.of a) = _
  have hfst : (⇑(fst X Y) : X × Y → X) = Prod.fst := funext types_fst_apply
  rw [hfst]

/-- Pointwise fiber-sum formula for the first marginal in `Kleisli measureMonad`. -/
theorem kleisliMeasure_marginalFst_apply_sum {A X Y : Type u} [DecidableEq X]
    (f : Kleisli.mk measureMonad.{u} A ⟶
      Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)
    (a : A) (x : X) :
    (dsimp% (marginalFst f).of a) x =
      (dsimp% f.of a).sum fun p r ↦ if p.1 = x then r else 0 := by
  rw [kleisliMeasure_marginalFst_apply, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  exact Finsupp.single_apply

/-- Second marginal of a morphism `f : A ⟶ X ⊗ Y` in `Kleisli measureMonad` as a pushforward along
`Prod.snd`. -/
@[grind =]
theorem kleisliMeasure_marginalSnd_apply {A X Y : Type u}
    (f : Kleisli.mk measureMonad.{u} A ⟶
      Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)
    (a : A) :
    dsimp% (marginalSnd f).of a = Finsupp.mapDomain Prod.snd (dsimp% f.of a) := by
  rw [kleisli_marginalSnd_of]
  change Finsupp.mapDomain (⇑(snd X Y)) (dsimp% f.of a) = _
  have hsnd : (⇑(snd X Y) : X × Y → Y) = Prod.snd := funext types_snd_apply
  rw [hsnd]

/-- Pointwise fiber-sum formula for the second marginal in `Kleisli measureMonad`. -/
theorem kleisliMeasure_marginalSnd_apply_sum {A X Y : Type u} [DecidableEq Y]
    (f : Kleisli.mk measureMonad.{u} A ⟶
      Kleisli.mk measureMonad.{u} X ⊗ Kleisli.mk measureMonad.{u} Y)
    (a : A) (y : Y) :
    (dsimp% (marginalSnd f).of a) y =
      (dsimp% f.of a).sum fun p r ↦ if p.2 = y then r else 0 := by
  rw [kleisliMeasure_marginalSnd_apply, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  exact Finsupp.single_apply

/-- Middle marginal `marginalFst (marginalSnd f)` of a ternary morphism in
`Kleisli measureMonad` as a pushforward onto the `Y` coordinate. -/
theorem kleisliMeasure_marginalFst_marginalSnd_apply {A X Y Z : Type u}
    (f : Kleisli.mk measureMonad.{u} A ⟶
      Kleisli.mk measureMonad.{u} X ⊗
        (Kleisli.mk measureMonad.{u} Y ⊗ Kleisli.mk measureMonad.{u} Z))
    (a : A) :
    dsimp% (marginalFst (marginalSnd f)).of a =
      Finsupp.mapDomain (fun p : X × Y × Z ↦ p.2.1) (dsimp% f.of a) := by
  rw [kleisliMeasure_marginalFst_apply, kleisliMeasure_marginalSnd_apply,
    ← Finsupp.mapDomain_comp]
  rfl

/-- Third marginal `(marginalSnd (marginalSnd f))` of a ternary morphism in `Kleisli measureMonad`
as a pushforward onto the `Z` coordinate. -/
theorem kleisliMeasure_marginalSnd_marginalSnd_apply {A X Y Z : Type u}
    (f : Kleisli.mk measureMonad.{u} A ⟶
      Kleisli.mk measureMonad.{u} X ⊗
        (Kleisli.mk measureMonad.{u} Y ⊗ Kleisli.mk measureMonad.{u} Z))
    (a : A) :
    dsimp% (marginalSnd (marginalSnd f)).of a =
      Finsupp.mapDomain (fun p : X × Y × Z ↦ p.2.2) (dsimp% f.of a) := by
  rw [kleisliMeasure_marginalSnd_apply, kleisliMeasure_marginalSnd_apply,
    ← Finsupp.mapDomain_comp]
  rfl

private theorem measureProd_smul_left {X Y : Type u} (c : ℝ≥0)
    (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) :
    measureProd (c • m₁) m₂ = c • measureProd m₁ m₂ := by
  ext ⟨x, y⟩
  simp [mul_assoc]

private theorem measureProd_smul_right {X Y : Type u} (c : ℝ≥0)
    (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) :
    measureProd m₁ (c • m₂) = c • measureProd m₁ m₂ := by
  ext ⟨x, y⟩
  simp [mul_left_comm]

/-- Pushing forward a product measure `measureProd u v` along `Prod.fst` scales `u` by the total
mass of `v`. -/
theorem mapDomain_fst_measureProd {X Y : Type u} (u : X →₀ ℝ≥0) (v : Y →₀ ℝ≥0) :
    Finsupp.mapDomain Prod.fst (measureProd u v) = totalMass v • u := by
  have h1 : Finsupp.mapDomain Prod.fst (measureProd u v) =
      u.sum fun x r₁ ↦ Finsupp.mapDomain Prod.fst
        (v.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) := by
    rw [measureProd_def]
    exact map_finsuppSum (Finsupp.mapDomain.addMonoidHom Prod.fst) u _
  have h2 : ∀ (x : X) (r₁ : ℝ≥0),
      Finsupp.mapDomain Prod.fst (v.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) =
        totalMass v • Finsupp.single x r₁ := fun x r₁ ↦ by
    have hs : Finsupp.mapDomain Prod.fst (v.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) =
        v.sum fun y r₂ ↦ Finsupp.single x (r₁ * r₂) := by
      simpa [Finsupp.mapDomain_single] using
        map_finsuppSum (Finsupp.mapDomain.addMonoidHom Prod.fst) v
          (fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂))
    have hsum : (v.sum fun _ r₂ ↦ Finsupp.single x (r₁ * r₂)) =
        Finsupp.single x (v.sum fun _ r₂ ↦ r₁ * r₂) :=
      (map_finsuppSum (Finsupp.singleAddHom x) v (fun _ r₂ ↦ r₁ * r₂)).symm
    rw [hs, hsum, ← Finsupp.mul_sum, ← totalMass_def, mul_comm, Finsupp.smul_single, smul_eq_mul]
  rw [h1]
  simp_rw [h2]
  rw [Finsupp.sum, ← Finset.smul_sum]
  exact congrArg (totalMass v • ·) (Finsupp.sum_single u)

/-- Pushing forward a product measure `measureProd u v` along `Prod.snd` scales `v` by the total
mass of `u`. -/
theorem mapDomain_snd_measureProd {X Y : Type u} (u : X →₀ ℝ≥0) (v : Y →₀ ℝ≥0) :
    Finsupp.mapDomain Prod.snd (measureProd u v) = totalMass u • v := by
  have h1 : Finsupp.mapDomain Prod.snd (measureProd u v) =
      u.sum fun x r₁ ↦ Finsupp.mapDomain Prod.snd
        (v.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) := by
    rw [measureProd_def]
    exact map_finsuppSum (Finsupp.mapDomain.addMonoidHom Prod.snd) u _
  have h2 : ∀ (x : X) (r₁ : ℝ≥0),
      Finsupp.mapDomain Prod.snd (v.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) =
        r₁ • v := fun x r₁ ↦ by
    have hs : Finsupp.mapDomain Prod.snd (v.sum fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂)) =
        v.sum fun y r₂ ↦ Finsupp.single y (r₁ * r₂) := by
      simpa [Finsupp.mapDomain_single] using
        map_finsuppSum (Finsupp.mapDomain.addMonoidHom Prod.snd) v
          (fun y r₂ ↦ Finsupp.single (x, y) (r₁ * r₂))
    rw [hs]
    simp_rw [← smul_eq_mul, ← Finsupp.smul_single]
    rw [Finsupp.sum, ← Finset.smul_sum]
    exact congrArg (r₁ • ·) (Finsupp.sum_single v)
  rw [h1]
  simp_rw [h2]
  ext y
  simp [totalMass_def, Finsupp.sum, Finset.sum_mul]

private theorem measureProd_marginals_of_eq {X Y : Type u} {m : X × Y →₀ ℝ≥0}
    {g₁ : X →₀ ℝ≥0} {g₂ : Y →₀ ℝ≥0} (h : m = measureProd g₁ g₂) :
    measureProd (Finsupp.mapDomain Prod.fst m) (Finsupp.mapDomain Prod.snd m) =
      totalMass m • m := by
  subst h
  rw [mapDomain_fst_measureProd, mapDomain_snd_measureProd, measureProd_smul_left,
    measureProd_smul_right, smul_smul, totalMass_measureProd, mul_comm]

/-- Algebraic core of Remark 4.10: if a finitely supported `ℝ≥0`-measure `m` on `X × (Y × Z)`
factors as a product across `X | (Y × Z)` and its reassociation factors across `(X × Y) | Z`, then
`m` factors as a ternary product `measureProd m₁ (measureProd m₂ m₃)`. -/
theorem measureProd_eq_ternary_of_bipartite {X Y Z : Type u} (m : X × (Y × Z) →₀ ℝ≥0)
    {g₁ : X →₀ ℝ≥0} {g₂₃ : Y × Z →₀ ℝ≥0} {g₁₂ : X × Y →₀ ℝ≥0} {g₃ : Z →₀ ℝ≥0}
    (h1 : m = measureProd g₁ g₂₃)
    (h2 : Finsupp.mapDomain (Equiv.prodAssoc X Y Z).symm m = measureProd g₁₂ g₃) :
    ∃ (m₁ : X →₀ ℝ≥0) (m₂ : Y →₀ ℝ≥0) (m₃ : Z →₀ ℝ≥0),
      m = measureProd m₁ (measureProd m₂ m₃) := by
  by_cases hm : m = 0
  · exact ⟨0, 0, 0, by simp [hm]⟩
  · let M : ℝ≥0 := totalMass m
    have hM : M ≠ 0 := totalMass_ne_zero.mpr hm
    let mX : X →₀ ℝ≥0 := Finsupp.mapDomain Prod.fst m
    let mYZ : Y × Z →₀ ℝ≥0 := Finsupp.mapDomain Prod.snd m
    let mY : Y →₀ ℝ≥0 := Finsupp.mapDomain Prod.fst mYZ
    let mZ : Z →₀ ℝ≥0 := Finsupp.mapDomain Prod.snd mYZ
    have hX_YZ : measureProd mX mYZ = M • m :=
      measureProd_marginals_of_eq h1
    have hm_assoc : m = Finsupp.mapDomain (Equiv.prodAssoc X Y Z) (measureProd g₁₂ g₃) := by
      rw [← h2, ← Finsupp.mapDomain_comp]
      simp
    have hmYZ_prod : mYZ = measureProd (Finsupp.mapDomain Prod.snd g₁₂) g₃ := by
      dsimp [mYZ]
      rw [hm_assoc, ← Finsupp.mapDomain_comp]
      have hcomp : Prod.snd ∘ Equiv.prodAssoc X Y Z = Prod.map Prod.snd id := rfl
      rw [hcomp, measureProd_mapDomain, Finsupp.mapDomain_id]
    have hY_Z : measureProd mY mZ = M • mYZ := by
      simpa [M, mYZ, totalMass_mapDomain] using measureProd_marginals_of_eq hmYZ_prod
    refine ⟨mX, (M⁻¹ * M⁻¹) • mY, mZ, ?_⟩
    rw [measureProd_smul_left, measureProd_smul_right, hY_Z, measureProd_smul_right, hX_YZ,
      smul_smul, smul_smul]
    have hunit : (M⁻¹ * M⁻¹) * M * M = 1 := by
      calc
        (M⁻¹ * M⁻¹) * M * M = M⁻¹ * (M⁻¹ * M) * M := by ring
        _ = M⁻¹ * 1 * M := by rw [inv_mul_cancel₀ hM]
        _ = M⁻¹ * M := by ring
        _ = 1 := inv_mul_cancel₀ hM
    rw [hunit, one_smul]

/-- Remark 4.10: the Kleisli category of `measureMonad` satisfies `HasLocalisedIndependence`, even
though the associativity square of `measureMonad` is not a pullback (Example 4.9). -/
theorem hasLocalisedIndependence_kleisli_measureMonad :
    HasLocalisedIndependence (Kleisli measureMonad.{u}) := by
  rw [hasLocalisedIndependence_iff]
  intro A X Y Z f hXY_Z hX_YZ
  have h1' : ExhibitsCondIndep₂ (C := Kleisli measureMonad.{u})
      (f ≫ (α_ (Kleisli.mk measureMonad.{u} X.of)
        (Kleisli.mk measureMonad.{u} Y.of)
        (Kleisli.mk measureMonad.{u} Z.of)).inv) := hXY_Z
  have h2' : ExhibitsCondIndep₂ (C := Kleisli measureMonad.{u})
      (X := Kleisli.mk measureMonad.{u} X.of)
      (Y := Kleisli.mk measureMonad.{u} Y.of ⊗ Kleisli.mk measureMonad.{u} Z.of) f := hX_YZ
  rw [exhibitsCondIndep₂_kleisli_iff] at h1' h2'
  obtain ⟨g₁₂, g₃, hg12⟩ := h1'
  obtain ⟨g₁, g₂₃, hg23⟩ := h2'
  have hcomp :
      (f ≫ (α_ (Kleisli.mk measureMonad.{u} X.of)
        (Kleisli.mk measureMonad.{u} Y.of)
        (Kleisli.mk measureMonad.{u} Z.of)).inv).of =
      f.of ≫ measureMonad.map (α_ X.of Y.of Z.of).inv :=
    kleisli_comp_toKleisli_map_of measureMonad f (α_ X.of Y.of Z.of).inv
  rw [hcomp] at hg12
  have hpoint : ∀ a : A.of,
      ∃ (m₁ : X.of →₀ ℝ≥0) (m₂ : Y.of →₀ ℝ≥0) (m₃ : Z.of →₀ ℝ≥0),
        (dsimp% f.of a) = measureProd m₁ (measureProd m₂ m₃) := by
    intro a
    have h1a : dsimp% f.of a = measureProd (dsimp% g₁ a) (dsimp% g₂₃ a) := by
      have ha := congrArg (fun k : A.of ⟶ measureMonad.obj (X.of ⊗ (Y.of ⊗ Z.of)) ↦
        dsimp% k a) hg23
      simpa [lift_apply] using ha
    have h2a : Finsupp.mapDomain (Equiv.prodAssoc X.of Y.of Z.of).symm (dsimp% f.of a) =
        measureProd (dsimp% g₁₂ a) (dsimp% g₃ a) := by
      have ha := congrArg (fun k : A.of ⟶ measureMonad.obj ((X.of ⊗ Y.of) ⊗ Z.of) ↦
        dsimp% k a) hg12
      have hassoc : (⇑(α_ X.of Y.of Z.of).inv :
          X.of × (Y.of × Z.of) → (X.of × Y.of) × Z.of) =
          (Equiv.prodAssoc X.of Y.of Z.of).symm := funext fun _ ↦ rfl
      simpa [hassoc, lift_apply] using ha
    exact measureProd_eq_ternary_of_bipartite (dsimp% f.of a) h1a h2a
  choose m₁ m₂ m₃ hm using hpoint
  change ExhibitsCondIndep₃ (C := Kleisli measureMonad.{u})
    (X := Kleisli.mk measureMonad.{u} X.of)
    (Y := Kleisli.mk measureMonad.{u} Y.of)
    (Z := Kleisli.mk measureMonad.{u} Z.of) f
  rw [exhibitsCondIndep₃_kleisli_iff]
  refine ⟨↾m₁, ↾m₂, ↾m₃, ?_⟩
  apply ConcreteCategory.hom_ext
  intro a
  simpa [lift_apply] using hm a

end Papers.arxiv_2303_14049
