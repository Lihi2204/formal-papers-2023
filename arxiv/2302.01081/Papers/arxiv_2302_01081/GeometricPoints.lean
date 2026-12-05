module

/- Source paper attribution (adapted work):
   Author: Amartya Goswami.
   Title: "$k$-spaces of non-domain-valued geometric points", arXiv:2302.01081 (v1),
   https://arxiv.org/abs/2302.01081v1 (Applied General Topology 25(2) (2024), 375-383).
   Copyright © 2023 Amartya Goswami. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5, Disclaimer of Warranties).
   Adaptation: this Lean 4 module is an AI-generated formalization adapted and modified from
   the source paper; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Papers.arxiv_2302_01081.TableOne

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Field-Valued Geometric Points, Affine Solution Functors, and `PrimeSpectrum`

This module formalizes Section 1 (Introduction) of Amartya Goswami,
*"$k$-spaces of non-domain-valued geometric points"* (`arXiv:2302.01081v1`).
(Example 2.1 and Table 1 over `ℤ/4ℤ` are formalized in `Papers.arxiv_2302_01081.TableOne` and
re-exported here.)

Given a commutative base ring `k`, Section 1 recalls Grothendieck's functorial passage from
systems of multivariate polynomial equations over `k` to affine algebraic `k`-spaces, field-valued
geometric points, their equivalence classes (loci), and the prime spectrum `PrimeSpectrum A`:

* Solutions in a commutative `k`-algebra `B` of a polynomial system `p : J → MvPolynomial I k`
  (or polynomial set `S : Set (MvPolynomial I k)`) correspond naturally to `k`-algebra morphisms
  from the quotient algebra `(MvPolynomial I k ⧸ Ideal.span (Set.range p))` (or
  `(MvPolynomial I k ⧸ Ideal.span S)`) into `B`.
* On `CommAlgCat.{u} k`, the solution functor `Algebra.solutionFunctor p` is naturally isomorphic
  to the affine space functor `Algebra.affineSpaceFunctor A := CategoryTheory.coyoneda.obj (.op A)`
  for the quotient algebra `A`, and conversely every corepresentable covariant functor
  `F : CommAlgCat.{u} k ⥤ Type u` is naturally isomorphic to `Algebra.solutionFunctor p` for a
  tautological polynomial system indexed by `A`. Morphisms between affine space functors
  correspond bijectively to contravariant `k`-algebra morphisms `A' ⟶ A` via
  `Algebra.affineInducedMap`.
* Two field-valued geometric points `f₁ : A →ₐ[k] K₁` and `f₂ : A →ₐ[k] K₂` in arbitrary
  universes admit a common field-valued extension if and only if
  `RingHom.ker f₁ = RingHom.ker f₂` (`Algebra.exists_common_field_extension_iff_ker_eq`), yielding
  a canonical bijection `Algebra.FieldValuedLocus k A ≃ PrimeSpectrum A` that identifies vanishing
  loci of subsets of `A` and of polynomial sets `S : Set (MvPolynomial I k)` with
  `PrimeSpectrum.zeroLocus`.

## Main declarations

* `Algebra.IsPolySystemSolution`, `Algebra.IsPolySetSolution`: solutions of indexed families and
  sets of multivariate polynomials in a `k`-algebra.
* `Algebra.polySystemSolutionEquivAlgHom`, `Algebra.polySetSolutionEquivAlgHom`: representability
  equivalences between solutions of `p` or `S` in `B` and `k`-algebra homomorphisms from the
  corresponding quotient polynomial algebra into `B`, together with naturality in `B`.
* `Algebra.algHomEquivCanonicalPolySolution`, `Algebra.algHomEquivCanonicalPolySystemSolution`:
  converse representability between `A →ₐ[k] B` and solutions of the tautological kernel relations
  `ker(aeval id)` in `MvPolynomial A k`.
* `Algebra.affineInducedMap`, `Algebra.solutionFunctor`, `Algebra.affineSpaceFunctor`,
  `Algebra.solutionFunctorNatIso`, `Algebra.exists_solutionFunctor_iso_iff_isRepresentable`,
  `Algebra.affineSpaceNatTransEquiv`: functorial representability and morphisms in `Aff_k`.
* `Algebra.ValuedPoint`, `Algebra.FieldValuedPoint`: `A'`-valued points `A →ₐ[k] A'` and
  field-valued geometric points `A →ₐ[k] K`, together with `kerIdeal`, `toPrimeSpectrum`,
  `ofPrimeSpectrum`, and the amalgamated-extension equivalence relation
  `FieldValuedPoint.Equiv`.
* `Algebra.FieldValuedPoint.equiv_iff_kerIdeal_eq`,
  `Algebra.exists_common_field_extension_iff_ker_eq`: equivalence of field-valued geometric points
  holds if and only if their kernel ideals in `A` coincide, across arbitrary target universes.
* `Algebra.FieldValuedLocus`, `Algebra.fieldValuedLocusEquivPrimeSpectrum`,
  `Algebra.image_fieldValuedLocus_vanishing_eq_zeroLocus`,
  `Algebra.image_fieldValuedLocus_polySet_vanishing_eq_zeroLocus`: quotient type of loci,
  canonical bijection with `PrimeSpectrum A`, and identification of vanishing loci with
  `PrimeSpectrum.zeroLocus`.
* `Algebra.nonempty_fieldValuedPoint_of_nontrivial`,
  `Algebra.nonempty_fieldValuedLocus_of_nontrivial`, `Algebra.nonempty_fieldValuedPoint_zmod_four`,
  `Algebra.exists_polySystemSolution_zmod_four`: non-vacuity witnesses.

## Source correspondence

* Section 1, lines 70–74 (polynomial systems, representability of `𝒱_S`, converse representability
  of `ℛ_A`, and category `Aff_k` with induced maps `μ(f)`): `Algebra.IsPolySystemSolution`,
  `Algebra.IsPolySetSolution`, `Algebra.polySystemSolutionEquivAlgHom`,
  `Algebra.polySetSolutionEquivAlgHom`, `Algebra.algHomEquivCanonicalPolySolution`,
  `Algebra.algHomEquivCanonicalPolySystemSolution`, `Algebra.affineInducedMap`,
  `Algebra.solutionFunctor`, `Algebra.affineSpaceFunctor`, `Algebra.solutionFunctorNatIso`,
  `Algebra.exists_solutionFunctor_iso_iff_isRepresentable`, `Algebra.affineSpaceNatTransEquiv`.
* Section 1, lines 75–92 and equation `\label{com1}` (`A'`-valued points, field-valued geometric
  points, equivalence relation, equality of kernels across universes, loci, and bijection with
  `Spec A`): `Algebra.ValuedPoint`, `Algebra.FieldValuedPoint`, `Algebra.FieldValuedPoint.Equiv`,
  `Algebra.FieldValuedPoint.equiv_iff_kerIdeal_eq`,
  `Algebra.exists_common_field_extension_iff_ker_eq`, `Algebra.FieldValuedLocus`,
  `Algebra.fieldValuedLocusEquivPrimeSpectrum`.
* Section 1, lines 96–100 (vanishing locus `𝒱(S)` in `Spec A`):
  `Algebra.image_fieldValuedLocus_vanishing_eq_zeroLocus`,
  `Algebra.image_fieldValuedLocus_polySet_vanishing_eq_zeroLocus`.

## Formalization Notes

* Section 1 (`arXiv:2302.01081v1`, lines 96–100): `S` is introduced as a family of polynomials in
  `P_I`, while the evaluation `f_i(u) = u(f_i)` at `u : A →ₐ[k] A'` and the prime-ideal inclusion
  `S ⊆ p` for `p ∈ Spec A` treat `S` as a subset of `A`. Both forms are formalized:
  `Algebra.image_fieldValuedLocus_vanishing_eq_zeroLocus` for `S : Set A`, and
  `Algebra.image_fieldValuedLocus_polySet_vanishing_eq_zeroLocus` for `S : Set (MvPolynomial I k)`
  evaluated via a presentation `π : MvPolynomial I k →ₐ[k] A`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2302_01081

namespace Algebra

/-! ### Polynomial systems and affine solution functors -/

section PolySolutions

/-- A tuple `a : I → A` in a commutative `k`-algebra `A` is a solution of the indexed polynomial
system `p : J → MvPolynomial I k` if `p j` evaluates to `0` at `a` for every `j : J`. -/
def IsPolySystemSolution {k I J A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    (p : J → MvPolynomial I k) (a : I → A) : Prop :=
  ∀ j, MvPolynomial.aeval a (p j) = 0

theorem isPolySystemSolution_def {k I J A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    (p : J → MvPolynomial I k) (a : I → A) :
    IsPolySystemSolution p a = (∀ j, MvPolynomial.aeval a (p j) = 0) :=
  rfl

@[simp, grind =]
theorem isPolySystemSolution_iff {k I J A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    {p : J → MvPolynomial I k} {a : I → A} :
    IsPolySystemSolution p a ↔ ∀ j, MvPolynomial.aeval a (p j) = 0 :=
  Iff.rfl

/-- Pushforward of a solution of an indexed polynomial system along a `k`-algebra morphism. -/
theorem IsPolySystemSolution.comp_algHom {k I J B B' : Type*} [CommRing k]
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    {p : J → MvPolynomial I k} {a : I → B} (ha : IsPolySystemSolution p a) (ψ : B →ₐ[k] B') :
    IsPolySystemSolution p (ψ ∘ a) := by
  intro j
  have hcomp : MvPolynomial.aeval (ψ ∘ a) = ψ.comp (MvPolynomial.aeval a) := by
    ext i
    simp
  rw [DFunLike.congr_fun hcomp (p j), AlgHom.comp_apply, ha j, map_zero]

/-- A tuple `a : I → A` in a commutative `k`-algebra `A` is a solution of a set
`S : Set (MvPolynomial I k)` of multivariate polynomials if every `f ∈ S` evaluates to `0` at
`a`. -/
def IsPolySetSolution {k I A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    (S : Set (MvPolynomial I k)) (a : I → A) : Prop :=
  ∀ f ∈ S, MvPolynomial.aeval a f = 0

theorem isPolySetSolution_def {k I A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    (S : Set (MvPolynomial I k)) (a : I → A) :
    IsPolySetSolution S a = (∀ f ∈ S, MvPolynomial.aeval a f = 0) :=
  rfl

@[simp, grind =]
theorem isPolySetSolution_iff {k I A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    {S : Set (MvPolynomial I k)} {a : I → A} :
    IsPolySetSolution S a ↔ ∀ f ∈ S, MvPolynomial.aeval a f = 0 :=
  Iff.rfl

/-- Solving an indexed family `p : J → MvPolynomial I k` is equivalent to solving `Set.range p`. -/
theorem isPolySystemSolution_iff_isPolySetSolution_range
    {k I J A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    {p : J → MvPolynomial I k} {a : I → A} :
    IsPolySystemSolution p a ↔ IsPolySetSolution (Set.range p) a := by
  simp [IsPolySystemSolution, IsPolySetSolution]

/-- Pushforward of a solution of a polynomial set along a `k`-algebra morphism. -/
theorem IsPolySetSolution.comp_algHom {k I B B' : Type*} [CommRing k]
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    {S : Set (MvPolynomial I k)} {a : I → B} (ha : IsPolySetSolution S a) (ψ : B →ₐ[k] B') :
    IsPolySetSolution S (ψ ∘ a) := by
  intro f hf
  have hcomp : MvPolynomial.aeval (ψ ∘ a) = ψ.comp (MvPolynomial.aeval a) := by
    ext i
    simp
  rw [DFunLike.congr_fun hcomp f, AlgHom.comp_apply, ha f hf, map_zero]

/-- Representability of the polynomial solution functor: solutions in `B` of a system
`p : J → MvPolynomial I k` correspond bijectively to `k`-algebra homomorphisms from the quotient
algebra `MvPolynomial I k ⧸ Ideal.span (Set.range p)` into `B`. -/
noncomputable def polySystemSolutionEquivAlgHom {k I J : Type*} [CommRing k]
    (p : J → MvPolynomial I k) (B : Type*) [CommRing B] [_root_.Algebra k B] :
    {a : I → B // IsPolySystemSolution p a} ≃
      ((MvPolynomial I k ⧸ Ideal.span (Set.range p)) →ₐ[k] B) where
  toFun x :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range p)) (MvPolynomial.aeval x.1) (by
      intro f hf
      have hle : Ideal.span (Set.range p) ≤ RingHom.ker (MvPolynomial.aeval x.1).toRingHom := by
        rw [Ideal.span_le]
        rintro g ⟨j, rfl⟩
        exact x.2 j
      exact hle hf)
  invFun φ :=
    ⟨fun i ↦ φ (Ideal.Quotient.mk (Ideal.span (Set.range p)) (MvPolynomial.X i)), by
      intro j
      have hcomp :
          MvPolynomial.aeval
              (fun i ↦ φ (Ideal.Quotient.mk (Ideal.span (Set.range p)) (MvPolynomial.X i))) =
            φ.comp (Ideal.Quotient.mkₐ k (Ideal.span (Set.range p))) := by
        ext i
        simp
      rw [DFunLike.congr_fun hcomp (p j), AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]⟩
  left_inv x := by
    ext i
    exact MvPolynomial.aeval_X x.1 i
  right_inv φ := by
    apply Ideal.Quotient.algHom_ext k
    ext i
    exact MvPolynomial.aeval_X _ i

@[simp, grind =]
theorem polySystemSolutionEquivAlgHom_apply_mk {k I J : Type*} [CommRing k]
    (p : J → MvPolynomial I k) (B : Type*) [CommRing B] [_root_.Algebra k B]
    (x : {a : I → B // IsPolySystemSolution p a}) (f : MvPolynomial I k) :
    polySystemSolutionEquivAlgHom p B x (Ideal.Quotient.mk (Ideal.span (Set.range p)) f) =
      MvPolynomial.aeval x.1 f :=
  rfl

@[simp, grind =]
theorem polySystemSolutionEquivAlgHom_symm_apply_coe {k I J : Type*} [CommRing k]
    (p : J → MvPolynomial I k) (B : Type*) [CommRing B] [_root_.Algebra k B]
    (φ : (MvPolynomial I k ⧸ Ideal.span (Set.range p)) →ₐ[k] B) (i : I) :
    ((polySystemSolutionEquivAlgHom p B).symm φ).1 i =
      φ (Ideal.Quotient.mk (Ideal.span (Set.range p)) (MvPolynomial.X i)) :=
  rfl

/-- Naturality of `polySystemSolutionEquivAlgHom` with respect to `k`-algebra homomorphisms
`ψ : B →ₐ[k] B'`. -/
theorem polySystemSolutionEquivAlgHom_naturality {k I J B B' : Type*} [CommRing k]
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    (p : J → MvPolynomial I k) (ψ : B →ₐ[k] B')
    (x : {a : I → B // IsPolySystemSolution p a}) :
    polySystemSolutionEquivAlgHom p B' ⟨ψ ∘ x.1, x.2.comp_algHom ψ⟩ =
      ψ.comp (polySystemSolutionEquivAlgHom p B x) := by
  apply Ideal.Quotient.algHom_ext k
  ext i
  change polySystemSolutionEquivAlgHom p B' ⟨ψ ∘ x.1, x.2.comp_algHom ψ⟩
      (Ideal.Quotient.mk (Ideal.span (Set.range p)) (MvPolynomial.X i)) =
    ψ (polySystemSolutionEquivAlgHom p B x
      (Ideal.Quotient.mk (Ideal.span (Set.range p)) (MvPolynomial.X i)))
  simp

/-- Naturality of `(polySystemSolutionEquivAlgHom p ·).symm` with respect to `ψ : B →ₐ[k] B'`. -/
theorem polySystemSolutionEquivAlgHom_symm_naturality {k I J B B' : Type*} [CommRing k]
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    (p : J → MvPolynomial I k) (ψ : B →ₐ[k] B')
    (φ : (MvPolynomial I k ⧸ Ideal.span (Set.range p)) →ₐ[k] B) :
    ((polySystemSolutionEquivAlgHom p B').symm (ψ.comp φ)).1 =
      ψ ∘ ((polySystemSolutionEquivAlgHom p B).symm φ).1 :=
  rfl

/-- Converse representability: for every commutative `k`-algebra `A`, the representable functor
`B ↦ (A →ₐ[k] B)` is canonically isomorphic to the solution functor of the tautological polynomial
set `ker(aeval id) ⊆ MvPolynomial A k`. -/
def algHomEquivCanonicalPolySolution {k : Type*} (A B : Type*) [CommRing k]
    [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B] :
    (A →ₐ[k] B) ≃
      {a : A → B //
        IsPolySetSolution
          (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
            Set (MvPolynomial A k)) a} where
  toFun φ :=
    ⟨⇑φ, by
      intro f hf
      have hcomp :
          MvPolynomial.aeval (R := k) (⇑φ : A → B) =
            φ.comp (MvPolynomial.aeval (R := k) (_root_.id : A → A)) := by
        ext a
        simp
      have hf0 : MvPolynomial.aeval (R := k) (_root_.id : A → A) f = 0 := hf
      rw [DFunLike.congr_fun hcomp f, AlgHom.comp_apply, hf0, map_zero]⟩
  invFun x :=
    { toFun := x.1
      map_one' := by
        have hmem :
            (MvPolynomial.X (1 : A) - 1 : MvPolynomial A k) ∈
              (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
                Set (MvPolynomial A k)) := by
          change MvPolynomial.aeval (R := k) (_root_.id : A → A) (MvPolynomial.X (1 : A) - 1) = 0
          simp
        have hx := x.2 _ hmem
        simp only [map_sub, MvPolynomial.aeval_X, map_one, sub_eq_zero] at hx
        exact hx
      map_mul' a₁ a₂ := by
        have hmem :
            (MvPolynomial.X (a₁ * a₂) - MvPolynomial.X a₁ * MvPolynomial.X a₂ :
                MvPolynomial A k) ∈
              (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
                Set (MvPolynomial A k)) := by
          change MvPolynomial.aeval (R := k) (_root_.id : A → A)
            (MvPolynomial.X (a₁ * a₂) - MvPolynomial.X a₁ * MvPolynomial.X a₂) = 0
          simp
        have hx := x.2 _ hmem
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, sub_eq_zero] at hx
        exact hx
      map_zero' := by
        have hmem :
            (MvPolynomial.X (0 : A) : MvPolynomial A k) ∈
              (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
                Set (MvPolynomial A k)) := by
          change MvPolynomial.aeval (R := k) (_root_.id : A → A) (MvPolynomial.X (0 : A)) = 0
          simp
        have hx := x.2 _ hmem
        simpa using hx
      map_add' a₁ a₂ := by
        have hmem :
            (MvPolynomial.X (a₁ + a₂) - (MvPolynomial.X a₁ + MvPolynomial.X a₂) :
                MvPolynomial A k) ∈
              (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
                Set (MvPolynomial A k)) := by
          change MvPolynomial.aeval (R := k) (_root_.id : A → A)
            (MvPolynomial.X (a₁ + a₂) - (MvPolynomial.X a₁ + MvPolynomial.X a₂)) = 0
          simp
        have hx := x.2 _ hmem
        simp only [map_sub, map_add, MvPolynomial.aeval_X, sub_eq_zero] at hx
        exact hx
      commutes' r := by
        have hmem :
            (MvPolynomial.X (algebraMap k A r) - MvPolynomial.C r : MvPolynomial A k) ∈
              (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
                Set (MvPolynomial A k)) := by
          change MvPolynomial.aeval (R := k) (_root_.id : A → A)
            (MvPolynomial.X (algebraMap k A r) - MvPolynomial.C r) = 0
          simp
        have hx := x.2 _ hmem
        simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at hx
        exact hx }
  left_inv φ := by
    ext a
    rfl
  right_inv x := by
    ext a
    rfl

@[simp, grind =]
theorem algHomEquivCanonicalPolySolution_apply_coe {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B]
    (φ : A →ₐ[k] B) :
    (algHomEquivCanonicalPolySolution (k := k) A B φ).1 = ⇑φ :=
  rfl

@[simp, grind =]
theorem algHomEquivCanonicalPolySolution_symm_apply {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B]
    (x : {a : A → B //
      IsPolySetSolution
        (RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) :
          Set (MvPolynomial A k)) a})
    (a : A) :
    (algHomEquivCanonicalPolySolution (k := k) A B).symm x a = x.1 a :=
  rfl

/-- Naturality of `algHomEquivCanonicalPolySolution` with respect to `k`-algebra morphisms
`ψ : B →ₐ[k] B'`. -/
theorem algHomEquivCanonicalPolySolution_naturality {k : Type*} (A : Type*) {B B' : Type*}
    [CommRing k] [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B]
    [CommRing B'] [_root_.Algebra k B'] (ψ : B →ₐ[k] B') (φ : A →ₐ[k] B) :
    algHomEquivCanonicalPolySolution (k := k) A B' (ψ.comp φ) =
      ⟨ψ ∘ (algHomEquivCanonicalPolySolution (k := k) A B φ).1,
        (algHomEquivCanonicalPolySolution (k := k) A B φ).2.comp_algHom ψ⟩ :=
  rfl

/-- The contravariant map `μ(f) : (A →ₐ[k] B) → (A' →ₐ[k] B)` between affine algebraic spaces
induced by a `k`-algebra homomorphism `f : A' →ₐ[k] A`. -/
def affineInducedMap {k A A' : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    [CommRing A'] [_root_.Algebra k A'] (f : A' →ₐ[k] A) (B : Type*) [CommRing B]
    [_root_.Algebra k B]
    (g : A →ₐ[k] B) : A' →ₐ[k] B :=
  g.comp f

theorem affineInducedMap_def {k A A' : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    [CommRing A'] [_root_.Algebra k A'] (f : A' →ₐ[k] A) (B : Type*) [CommRing B]
    [_root_.Algebra k B]
    (g : A →ₐ[k] B) :
    affineInducedMap f B g = g.comp f :=
  rfl

@[simp, grind =]
theorem affineInducedMap_apply {k A A' : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    [CommRing A'] [_root_.Algebra k A'] (f : A' →ₐ[k] A) (B : Type*) [CommRing B]
    [_root_.Algebra k B]
    (g : A →ₐ[k] B) (a' : A') :
    affineInducedMap f B g a' = g (f a') :=
  rfl

@[simp, grind =]
theorem affineInducedMap_id {k A : Type*} [CommRing k] [CommRing A] [_root_.Algebra k A]
    (B : Type*) [CommRing B] [_root_.Algebra k B] (g : A →ₐ[k] B) :
    affineInducedMap (AlgHom.id k A) B g = g :=
  AlgHom.comp_id g

@[simp, grind =]
theorem affineInducedMap_comp {k A A' A'' : Type*} [CommRing k]
    [CommRing A] [_root_.Algebra k A] [CommRing A'] [_root_.Algebra k A'] [CommRing A'']
    [_root_.Algebra k A'']
    (f₁ : A' →ₐ[k] A) (f₂ : A'' →ₐ[k] A') (B : Type*) [CommRing B] [_root_.Algebra k B]
    (g : A →ₐ[k] B) :
    affineInducedMap (f₁.comp f₂) B g = affineInducedMap f₂ B (affineInducedMap f₁ B g) :=
  AlgHom.comp_assoc g f₁ f₂

/-- Naturality of `affineInducedMap f` with respect to `k`-algebra morphisms `ψ : B →ₐ[k] B'`. -/
theorem affineInducedMap_naturality {k A A' B B' : Type*} [CommRing k]
    [CommRing A] [_root_.Algebra k A] [CommRing A'] [_root_.Algebra k A']
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    (f : A' →ₐ[k] A) (ψ : B →ₐ[k] B') (g : A →ₐ[k] B) :
    ψ.comp (affineInducedMap f B g) = affineInducedMap f B' (ψ.comp g) :=
  (AlgHom.comp_assoc ψ g f).symm

end PolySolutions

/-! ### Field-valued geometric points, loci, and `PrimeSpectrum` -/

/-- A field-valued geometric point of a commutative `k`-algebra `A`, consisting of a target field
`carrier` equipped with a `k`-algebra structure and a `k`-algebra homomorphism `A →ₐ[k] carrier`. -/
structure FieldValuedPoint (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [_root_.Algebra k A] :
    Type (max u (v + 1)) where
  /-- The target field extension over `k`. -/
  carrier : Type v
  /-- Field structure on `carrier`. -/
  [instField : Field carrier]
  /-- `k`-algebra structure on `carrier`. -/
  [instAlgebra : _root_.Algebra k carrier]
  /-- The `k`-algebra homomorphism `A →ₐ[k] carrier`. -/
  hom : A →ₐ[k] carrier

/-- Field instance on the target carrier of a field-valued geometric point. -/
scoped instance instFieldCarrier {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [_root_.Algebra k A] (x : FieldValuedPoint k A) : Field x.carrier :=
  x.instField

/-- `k`-algebra instance on the target carrier of a field-valued geometric point. -/
scoped instance instAlgebraCarrier {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [_root_.Algebra k A] (x : FieldValuedPoint k A) : _root_.Algebra k x.carrier :=
  x.instAlgebra

namespace FieldValuedPoint

section Basic

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [_root_.Algebra k A]

/-- The kernel ideal `ker(x.hom)` in `A` of a field-valued geometric point `x`. -/
def kerIdeal (x : FieldValuedPoint k A) : Ideal A :=
  RingHom.ker x.hom.toRingHom

theorem kerIdeal_def (x : FieldValuedPoint k A) :
    x.kerIdeal = RingHom.ker x.hom.toRingHom :=
  rfl

@[simp, grind =]
theorem mem_kerIdeal_iff {x : FieldValuedPoint k A} {a : A} :
    a ∈ x.kerIdeal ↔ x.hom a = 0 :=
  RingHom.mem_ker

/-- The kernel ideal of any field-valued geometric point is prime. -/
theorem isPrime_kerIdeal (x : FieldValuedPoint k A) : x.kerIdeal.IsPrime :=
  RingHom.ker_isPrime x.hom.toRingHom

/-- The prime ideal in `PrimeSpectrum A` cut out as the kernel of a field-valued geometric point. -/
def toPrimeSpectrum (x : FieldValuedPoint k A) : PrimeSpectrum A :=
  ⟨x.kerIdeal, x.isPrime_kerIdeal⟩

theorem toPrimeSpectrum_def (x : FieldValuedPoint k A) :
    x.toPrimeSpectrum = ⟨x.kerIdeal, x.isPrime_kerIdeal⟩ :=
  rfl

@[simp, grind =]
theorem asIdeal_toPrimeSpectrum (x : FieldValuedPoint k A) :
    x.toPrimeSpectrum.asIdeal = x.kerIdeal :=
  rfl

end Basic

section OfPrimeSpectrum

/-- The canonical residue-field geometric point `A →ₐ[k] FractionRing (A ⧸ p.asIdeal)` associated
to a prime ideal `p : PrimeSpectrum A`. -/
noncomputable def ofPrimeSpectrum (k : Type u) {A : Type v} [CommRing k] [CommRing A]
    [_root_.Algebra k A] (p : PrimeSpectrum A) : FieldValuedPoint k A :=
  let hdom : IsDomain (A ⧸ p.asIdeal) := (Ideal.Quotient.isDomain_iff_prime p.asIdeal).mpr p.isPrime
  { carrier := FractionRing (A ⧸ p.asIdeal)
    instField := @FractionRing.field (A ⧸ p.asIdeal) _ hdom
    instAlgebra := inferInstance
    hom := (IsScalarTower.toAlgHom k (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
      (Ideal.Quotient.mkₐ k p.asIdeal) }

@[simp, grind =]
theorem kerIdeal_ofPrimeSpectrum (k : Type u) {A : Type v} [CommRing k] [CommRing A]
    [_root_.Algebra k A] (p : PrimeSpectrum A) :
    (ofPrimeSpectrum k p).kerIdeal = p.asIdeal := by
  have hdom : IsDomain (A ⧸ p.asIdeal) :=
    (Ideal.Quotient.isDomain_iff_prime p.asIdeal).mpr p.isPrime
  ext a
  simp only [mem_kerIdeal_iff, ofPrimeSpectrum, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    IsScalarTower.coe_toAlgHom']
  rw [map_eq_zero_iff (algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal)))
    (IsFractionRing.injective (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))),
    Ideal.Quotient.eq_zero_iff_mem]

@[simp, grind =]
theorem toPrimeSpectrum_ofPrimeSpectrum (k : Type u) {A : Type v} [CommRing k] [CommRing A]
    [_root_.Algebra k A] (p : PrimeSpectrum A) :
    (ofPrimeSpectrum k p).toPrimeSpectrum = p :=
  PrimeSpectrum.ext (kerIdeal_ofPrimeSpectrum k p)

end OfPrimeSpectrum

section Basic

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [_root_.Algebra k A]

/-- Equivalence of two field-valued geometric points `x, y` of `A`: there exists a
third field-valued geometric point `z` together with `k`-algebra homomorphisms
`g₁ : x.carrier →ₐ[k] z.carrier` and `g₂ : y.carrier →ₐ[k] z.carrier` such that
`z.hom = g₁.comp x.hom = g₂.comp y.hom`. -/
def Equiv (x y : FieldValuedPoint k A) : Prop :=
  ∃ (z : FieldValuedPoint k A) (g₁ : x.carrier →ₐ[k] z.carrier)
    (g₂ : y.carrier →ₐ[k] z.carrier),
    z.hom = g₁.comp x.hom ∧ z.hom = g₂.comp y.hom

theorem equiv_def (x y : FieldValuedPoint k A) :
    x.Equiv y =
      ∃ (z : FieldValuedPoint k A) (g₁ : x.carrier →ₐ[k] z.carrier)
        (g₂ : y.carrier →ₐ[k] z.carrier),
        z.hom = g₁.comp x.hom ∧ z.hom = g₂.comp y.hom :=
  rfl

private lemma exists_common_point_of_tower {Q L₁ L₂ : Type v}
    [CommRing Q] [_root_.Algebra k Q]
    [Field L₁] [_root_.Algebra k L₁] [_root_.Algebra Q L₁] [IsScalarTower k Q L₁]
    [Field L₂] [_root_.Algebra k L₂] [_root_.Algebra Q L₂] [IsScalarTower k Q L₂]
    (qMap : A →ₐ[k] Q)
    (h₁ : Function.Injective (algebraMap Q L₁))
    (h₂ : Function.Injective (algebraMap Q L₂)) :
    ∃ (z : FieldValuedPoint k A)
      (g₁ : L₁ →ₐ[k] z.carrier) (g₂ : L₂ →ₐ[k] z.carrier),
      z.hom = g₁.comp ((IsScalarTower.toAlgHom k Q L₁).comp qMap) ∧
        z.hom = g₂.comp ((IsScalarTower.toAlgHom k Q L₂).comp qMap) := by
  have hNontriv : Nontrivial (TensorProduct Q L₁ L₂) :=
    _root_.Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain Q L₁ L₂ h₁ h₂
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct Q L₁ L₂)
  let K₁ : Type v := TensorProduct Q L₁ L₂ ⧸ m
  let instFieldK₁ : Field K₁ := @Ideal.Quotient.field _ _ m hm
  let π : TensorProduct Q L₁ L₂ →ₐ[k] K₁ := Ideal.Quotient.mkₐ k m
  let i₁ : L₁ →ₐ[k] TensorProduct Q L₁ L₂ := _root_.Algebra.TensorProduct.includeLeft
  let i₂ : L₂ →ₐ[k] TensorProduct Q L₁ L₂ :=
    (_root_.Algebra.TensorProduct.includeRight : L₂ →ₐ[Q] TensorProduct Q L₁ L₂).restrictScalars k
  let g₁ : L₁ →ₐ[k] K₁ := π.comp i₁
  let g₂ : L₂ →ₐ[k] K₁ := π.comp i₂
  let z : FieldValuedPoint k A :=
    { carrier := K₁
      instField := instFieldK₁
      instAlgebra := inferInstance
      hom := g₁.comp ((IsScalarTower.toAlgHom k Q L₁).comp qMap) }
  refine ⟨z, g₁, g₂, rfl, ?_⟩
  ext a
  change π (i₁ (algebraMap Q L₁ (qMap a))) = π (i₂ (algebraMap Q L₂ (qMap a)))
  congr 1
  change (algebraMap Q L₁ (qMap a)) ⊗ₜ[Q] (1 : L₂) =
    (1 : L₁) ⊗ₜ[Q] (algebraMap Q L₂ (qMap a))
  rw [_root_.Algebra.algebraMap_eq_smul_one, _root_.Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

/-- Two field-valued geometric points of `A` are equivalent via `\label{com1}` if and only if they
have the same kernel prime ideal in `A`. -/
@[simp, grind =]
theorem equiv_iff_kerIdeal_eq {x y : FieldValuedPoint k A} :
    x.Equiv y ↔ x.kerIdeal = y.kerIdeal := by
  constructor
  · rintro ⟨z, g₁, g₂, hz₁, hz₂⟩
    ext a
    simp only [mem_kerIdeal_iff]
    rw [← map_eq_zero_iff g₁ g₁.toRingHom.injective,
      ← map_eq_zero_iff g₂ g₂.toRingHom.injective]
    have h₁ : g₁ (x.hom a) = z.hom a := by rw [hz₁]; rfl
    have h₂ : g₂ (y.hom a) = z.hom a := by rw [hz₂]; rfl
    rw [h₁, h₂]
  · intro hker
    let p : Ideal A := x.kerIdeal
    let fx : (A ⧸ p) →ₐ[k] x.carrier :=
      Ideal.Quotient.liftₐ p x.hom (fun a ha ↦ ha)
    let fy : (A ⧸ p) →ₐ[k] y.carrier :=
      Ideal.Quotient.liftₐ p y.hom (fun a ha ↦ by
        have ha' : a ∈ y.kerIdeal := hker ▸ ha
        exact ha')
    have hfx_inj : Function.Injective fx := by
      rw [← RingHom.coe_coe, RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hq
    have hfy_inj : Function.Injective fy := by
      rw [← RingHom.coe_coe, RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hy : y.hom a = 0 := hq
      have hx : a ∈ p := by
        change a ∈ x.kerIdeal
        rw [hker]
        exact hy
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    let alg₁ : Algebra (A ⧸ p) x.carrier := fx.toRingHom.toAlgebra
    let alg₂ : Algebra (A ⧸ p) y.carrier := fy.toRingHom.toAlgebra
    have tow₁ : @IsScalarTower k (A ⧸ p) x.carrier _ alg₁.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq' k (A ⧸ p) x.carrier _ _ _ _ alg₁ _ fx.comp_algebraMap.symm
    have tow₂ : @IsScalarTower k (A ⧸ p) y.carrier _ alg₂.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq' k (A ⧸ p) y.carrier _ _ _ _ alg₂ _ fy.comp_algebraMap.symm
    obtain ⟨z, g₁, g₂, hz₁, hz₂⟩ :=
      @exists_common_point_of_tower k A _ _ _ (A ⧸ p) x.carrier y.carrier _ _
        _ _ alg₁ tow₁ _ _ alg₂ tow₂ (Ideal.Quotient.mkₐ k p) hfx_inj hfy_inj
    refine ⟨z, g₁, g₂, ?_, ?_⟩
    · convert hz₁ using 2
      ext a
      rfl
    · convert hz₂ using 2
      ext a
      rfl

/-- Reflexivity of `FieldValuedPoint.Equiv`. -/
theorem Equiv.refl (x : FieldValuedPoint k A) : x.Equiv x :=
  equiv_iff_kerIdeal_eq.mpr rfl

/-- Symmetry of `FieldValuedPoint.Equiv`. -/
theorem Equiv.symm {x y : FieldValuedPoint k A} (h : x.Equiv y) : y.Equiv x :=
  equiv_iff_kerIdeal_eq.mpr (equiv_iff_kerIdeal_eq.mp h).symm

/-- Transitivity of `FieldValuedPoint.Equiv`. -/
theorem Equiv.trans {x y z : FieldValuedPoint k A} (hxy : x.Equiv y) (hyz : y.Equiv z) :
    x.Equiv z :=
  equiv_iff_kerIdeal_eq.mpr ((equiv_iff_kerIdeal_eq.mp hxy).trans (equiv_iff_kerIdeal_eq.mp hyz))

/-- The equivalence relation `FieldValuedPoint.Equiv` as a `Setoid` on `FieldValuedPoint k A`. -/
instance instSetoid : Setoid (FieldValuedPoint k A) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

@[simp, grind =]
theorem setoid_equiv_iff {x y : FieldValuedPoint k A} :
    (x ≈ y) ↔ x.kerIdeal = y.kerIdeal :=
  equiv_iff_kerIdeal_eq

end Basic

end FieldValuedPoint

/-- The type of field-valued loci of a commutative `k`-algebra `A`, defined as the quotient of
`FieldValuedPoint k A` by `FieldValuedPoint.Equiv`. -/
def FieldValuedLocus (k : Type u) (A : Type v) [CommRing k] [CommRing A] [_root_.Algebra k A] :
    Type (max u (v + 1)) :=
  Quotient (FieldValuedPoint.instSetoid (k := k) (A := A))

/-- Canonical bijection between the equivalence classes of field-valued geometric points
(`FieldValuedLocus k A`) and the prime spectrum `PrimeSpectrum A`. -/
noncomputable def fieldValuedLocusEquivPrimeSpectrum {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [_root_.Algebra k A] :
    FieldValuedLocus k A ≃ PrimeSpectrum A where
  toFun := Quotient.lift FieldValuedPoint.toPrimeSpectrum fun _ _ h ↦
    PrimeSpectrum.ext (FieldValuedPoint.equiv_iff_kerIdeal_eq.mp h)
  invFun p := ⟦FieldValuedPoint.ofPrimeSpectrum k p⟧
  left_inv := Quotient.ind fun x ↦
    Quotient.sound (FieldValuedPoint.equiv_iff_kerIdeal_eq.mpr
      (FieldValuedPoint.kerIdeal_ofPrimeSpectrum k x.toPrimeSpectrum))
  right_inv p := FieldValuedPoint.toPrimeSpectrum_ofPrimeSpectrum k p

@[simp, grind =]
theorem fieldValuedLocusEquivPrimeSpectrum_apply_mk {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [_root_.Algebra k A] (x : FieldValuedPoint k A) :
    fieldValuedLocusEquivPrimeSpectrum (⟦x⟧ : FieldValuedLocus k A) = x.toPrimeSpectrum :=
  rfl

@[simp, grind =]
theorem fieldValuedLocusEquivPrimeSpectrum_symm_apply {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [_root_.Algebra k A] (p : PrimeSpectrum A) :
    (fieldValuedLocusEquivPrimeSpectrum (k := k) (A := A)).symm p =
      ⟦FieldValuedPoint.ofPrimeSpectrum k p⟧ :=
  rfl

/-- Under `fieldValuedLocusEquivPrimeSpectrum`, the set of loci of field-valued geometric points on
which every element of `S : Set A` vanishes coincides with `PrimeSpectrum.zeroLocus S`. -/
theorem image_fieldValuedLocus_vanishing_eq_zeroLocus {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [_root_.Algebra k A] (S : Set A) :
    fieldValuedLocusEquivPrimeSpectrum (k := k) ''
        {q : FieldValuedLocus k A | ∃ x : FieldValuedPoint k A, ⟦x⟧ = q ∧ ∀ s ∈ S, x.hom s = 0} =
      PrimeSpectrum.zeroLocus S := by
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus]
  constructor
  · rintro ⟨_, ⟨x, rfl, hx⟩, rfl⟩ s hs
    exact FieldValuedPoint.mem_kerIdeal_iff.mpr (hx s hs)
  · intro hp
    refine ⟨⟦FieldValuedPoint.ofPrimeSpectrum k p⟧,
      ⟨FieldValuedPoint.ofPrimeSpectrum k p, rfl, ?_⟩,
      FieldValuedPoint.toPrimeSpectrum_ofPrimeSpectrum k p⟩
    intro s hs
    rw [← FieldValuedPoint.mem_kerIdeal_iff, FieldValuedPoint.kerIdeal_ofPrimeSpectrum]
    exact hp hs

/-! ### Polynomial-set representability, category `Aff_k`, and `ValuedPoint` -/

section CategoricalRepresentability

open CategoryTheory

/-- Representability of the polynomial-set solution functor: solutions in `B` of a polynomial set
`S : Set (MvPolynomial I k)` correspond bijectively to `k`-algebra homomorphisms from the
quotient algebra `MvPolynomial I k ⧸ Ideal.span S` into `B`. -/
noncomputable def polySetSolutionEquivAlgHom {k I : Type*} [CommRing k]
    (S : Set (MvPolynomial I k)) (B : Type*) [CommRing B] [_root_.Algebra k B] :
    {a : I → B // IsPolySetSolution S a} ≃
      ((MvPolynomial I k ⧸ Ideal.span S) →ₐ[k] B) where
  toFun x :=
    Ideal.Quotient.liftₐ (Ideal.span S) (MvPolynomial.aeval x.1) (by
      intro f hf
      have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval x.1).toRingHom := by
        rw [Ideal.span_le]
        intro g hg
        exact x.2 g hg
      exact hle hf)
  invFun φ :=
    ⟨fun i ↦ φ (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i)), by
      intro f hf
      have hcomp :
          MvPolynomial.aeval
              (fun i ↦ φ (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i))) =
            φ.comp (Ideal.Quotient.mkₐ k (Ideal.span S)) := by
        ext i
        simp
      rw [DFunLike.congr_fun hcomp f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf), map_zero]⟩
  left_inv x := by
    ext i
    exact MvPolynomial.aeval_X x.1 i
  right_inv φ := by
    apply Ideal.Quotient.algHom_ext k
    ext i
    exact MvPolynomial.aeval_X _ i

@[simp, grind =]
theorem polySetSolutionEquivAlgHom_apply_mk {k I : Type*} [CommRing k]
    (S : Set (MvPolynomial I k)) (B : Type*) [CommRing B] [_root_.Algebra k B]
    (x : {a : I → B // IsPolySetSolution S a}) (f : MvPolynomial I k) :
    polySetSolutionEquivAlgHom S B x (Ideal.Quotient.mk (Ideal.span S) f) =
      MvPolynomial.aeval x.1 f :=
  rfl

@[simp, grind =]
theorem polySetSolutionEquivAlgHom_symm_apply_coe {k I : Type*} [CommRing k]
    (S : Set (MvPolynomial I k)) (B : Type*) [CommRing B] [_root_.Algebra k B]
    (φ : (MvPolynomial I k ⧸ Ideal.span S) →ₐ[k] B) (i : I) :
    ((polySetSolutionEquivAlgHom S B).symm φ).1 i =
      φ (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i)) :=
  rfl

/-- Naturality of `polySetSolutionEquivAlgHom` with respect to `k`-algebra homomorphisms
`ψ : B →ₐ[k] B'`. -/
theorem polySetSolutionEquivAlgHom_naturality {k I B B' : Type*} [CommRing k]
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    (S : Set (MvPolynomial I k)) (ψ : B →ₐ[k] B')
    (x : {a : I → B // IsPolySetSolution S a}) :
    polySetSolutionEquivAlgHom S B' ⟨ψ ∘ x.1, x.2.comp_algHom ψ⟩ =
      ψ.comp (polySetSolutionEquivAlgHom S B x) := by
  apply Ideal.Quotient.algHom_ext k
  ext i
  change polySetSolutionEquivAlgHom S B' ⟨ψ ∘ x.1, x.2.comp_algHom ψ⟩
      (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i)) =
    ψ (polySetSolutionEquivAlgHom S B x
      (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i)))
  simp

/-- Naturality of `(polySetSolutionEquivAlgHom S ·).symm` with respect to `ψ : B →ₐ[k] B'`. -/
theorem polySetSolutionEquivAlgHom_symm_naturality {k I B B' : Type*} [CommRing k]
    [CommRing B] [_root_.Algebra k B] [CommRing B'] [_root_.Algebra k B']
    (S : Set (MvPolynomial I k)) (ψ : B →ₐ[k] B')
    (φ : (MvPolynomial I k ⧸ Ideal.span S) →ₐ[k] B) :
    ((polySetSolutionEquivAlgHom S B').symm (ψ.comp φ)).1 =
      ψ ∘ ((polySetSolutionEquivAlgHom S B).symm φ).1 :=
  rfl

/-- Indexed-system converse representability: for every commutative `k`-algebra `A`, the functor
`B ↦ (A →ₐ[k] B)` is canonically isomorphic to the solution functor of the tautological
polynomial system indexed by `ker(aeval id)` in `MvPolynomial A k`. -/
def algHomEquivCanonicalPolySystemSolution {k : Type*} (A B : Type*) [CommRing k]
    [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B] :
    (A →ₐ[k] B) ≃
      {a : A → B //
        IsPolySystemSolution
          (Subtype.val :
            RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) →
              MvPolynomial A k) a} :=
  (algHomEquivCanonicalPolySolution (k := k) A B).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      rw [isPolySystemSolution_iff_isPolySetSolution_range, Subtype.range_coe])

@[simp, grind =]
theorem algHomEquivCanonicalPolySystemSolution_apply_coe {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B]
    (φ : A →ₐ[k] B) :
    (algHomEquivCanonicalPolySystemSolution (k := k) A B φ).1 = ⇑φ :=
  rfl

@[simp, grind =]
theorem algHomEquivCanonicalPolySystemSolution_symm_apply {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [_root_.Algebra k A] [CommRing B] [_root_.Algebra k B]
    (x : {a : A → B //
      IsPolySystemSolution
        (Subtype.val :
          RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) →
            MvPolynomial A k) a})
    (a : A) :
    (algHomEquivCanonicalPolySystemSolution (k := k) A B).symm x a = x.1 a :=
  rfl

/-- The covariant solution functor `𝒱_p : CommAlgCat.{u} k ⥤ Type u` sending a `k`-algebra `B` to
the set of solutions in `B` of the polynomial system `p : J → MvPolynomial I k`. -/
noncomputable def solutionFunctor {k I J : Type u} [CommRing k] (p : J → MvPolynomial I k) :
    CommAlgCat.{u} k ⥤ Type u where
  obj B := {a : I → B // IsPolySystemSolution p a}
  map {B B'} ψ := TypeCat.ofHom fun x ↦ ⟨ψ.hom ∘ x.1, x.2.comp_algHom ψ.hom⟩
  map_id _ := by
    ext x i
    rfl
  map_comp _ _ := by
    ext x i
    rfl

theorem solutionFunctor_obj {k I J : Type u} [CommRing k] (p : J → MvPolynomial I k)
    (B : CommAlgCat.{u} k) :
    (solutionFunctor p).obj B = {a : I → B // IsPolySystemSolution p a} :=
  rfl

@[simp, grind =]
theorem solutionFunctor_map_coe {k I J : Type u} [CommRing k] (p : J → MvPolynomial I k)
    {B B' : CommAlgCat.{u} k} (ψ : B ⟶ B') (x : {a : I → B // IsPolySystemSolution p a}) :
    ((solutionFunctor p).map ψ x).1 = ψ.hom ∘ x.1 :=
  rfl

/-- The affine algebraic `k`-space functor `ℛ_A : CommAlgCat.{u} k ⥤ Type u` represented by
`A : CommAlgCat.{u} k`, defined via `CategoryTheory.coyoneda.obj (Opposite.op A)`. -/
def affineSpaceFunctor {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) :
    CommAlgCat.{u} k ⥤ Type u :=
  CategoryTheory.coyoneda.obj (Opposite.op A)

theorem affineSpaceFunctor_def {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) :
    affineSpaceFunctor A = CategoryTheory.coyoneda.obj (Opposite.op A) :=
  rfl

theorem affineSpaceFunctor_obj {k : Type u} [CommRing k] (A B : CommAlgCat.{u} k) :
    (affineSpaceFunctor A).obj B = (A ⟶ B) :=
  rfl

@[simp, grind =]
theorem affineSpaceFunctor_map_apply {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
    {B B' : CommAlgCat.{u} k} (ψ : B ⟶ B') (g : A ⟶ B) :
    (affineSpaceFunctor A).map ψ g = g ≫ ψ :=
  rfl

/-- Natural isomorphism `𝒱_p ≅ ℛ_{k[x_i] / (p_j)}` representing the solution functor of a
polynomial system `p : J → MvPolynomial I k`. -/
noncomputable def solutionFunctorNatIso {k I J : Type u} [CommRing k]
    (p : J → MvPolynomial I k) :
    solutionFunctor p ≅
      affineSpaceFunctor (CommAlgCat.of k (MvPolynomial I k ⧸ Ideal.span (Set.range p))) :=
  NatIso.ofComponents
    (fun B ↦
      Equiv.toIso
        ((polySystemSolutionEquivAlgHom p B).trans
          { toFun := CommAlgCat.ofHom
            invFun := CommAlgCat.Hom.hom
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }))
    (fun {B B'} ψ ↦ by
      ext x
      apply CommAlgCat.hom_ext
      exact polySystemSolutionEquivAlgHom_naturality p ψ.hom x)

@[simp, grind =]
theorem solutionFunctorNatIso_hom_app {k I J : Type u} [CommRing k]
    (p : J → MvPolynomial I k) (B : CommAlgCat.{u} k)
    (x : {a : I → B // IsPolySystemSolution p a}) :
    (solutionFunctorNatIso p).hom.app B x =
      CommAlgCat.ofHom (polySystemSolutionEquivAlgHom p B x) :=
  rfl

@[simp, grind =]
theorem solutionFunctorNatIso_inv_app_coe {k I J : Type u} [CommRing k]
    (p : J → MvPolynomial I k) (B : CommAlgCat.{u} k)
    (g : CommAlgCat.of k (MvPolynomial I k ⧸ Ideal.span (Set.range p)) ⟶ B) :
    ((solutionFunctorNatIso p).inv.app B g).1 =
      ((polySystemSolutionEquivAlgHom p B).symm g.hom).1 :=
  rfl

/-- A covariant functor `F : CommAlgCat.{u} k ⥤ Type u` is naturally isomorphic to the solution
functor `solutionFunctor p` of some polynomial system `p` if and only if `F` is corepresentable
(i.e. representable as a covariant functor `CommAlgCat.{u} k ⥤ Type u`). -/
theorem exists_solutionFunctor_iso_iff_isRepresentable {k : Type u} [CommRing k]
    (F : CommAlgCat.{u} k ⥤ Type u) :
    (∃ (I J : Type u) (p : J → MvPolynomial I k), Nonempty (F ≅ solutionFunctor p)) ↔
      F.IsCorepresentable := by
  constructor
  · rintro ⟨I, J, p, ⟨e⟩⟩
    exact Functor.IsCorepresentable.mk' (e ≪≫ solutionFunctorNatIso p).symm
  · intro hF
    let A : CommAlgCat.{u} k := Functor.coreprX F
    let p :
        RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)) →
          MvPolynomial A k :=
      Subtype.val
    refine ⟨A, RingHom.ker ↑(MvPolynomial.aeval (R := k) (_root_.id : A → A)), p, ⟨?_⟩⟩
    have eCoyoneda : affineSpaceFunctor A ≅ F :=
      (Functor.corepresentableBy F).toIso
    have eCan : affineSpaceFunctor A ≅ solutionFunctor p :=
      NatIso.ofComponents
        (fun B ↦
          Equiv.toIso
            ({ toFun := fun g ↦ algHomEquivCanonicalPolySystemSolution A B g.hom
               invFun := fun x ↦
                 CommAlgCat.ofHom ((algHomEquivCanonicalPolySystemSolution A B).symm x)
               left_inv := fun g ↦ by
                 apply CommAlgCat.hom_ext
                 exact (algHomEquivCanonicalPolySystemSolution A B).left_inv g.hom
               right_inv := fun x ↦
                 (algHomEquivCanonicalPolySystemSolution A B).right_inv x }))
        (fun {B B'} ψ ↦ by
          ext g
          rfl)
    exact eCoyoneda.symm ≪≫ eCan

/-- Converse representability for any `A : CommAlgCat.{u} k`: the affine algebraic space functor
`affineSpaceFunctor A` is naturally isomorphic to `solutionFunctor p` for the tautological
polynomial system `p` of kernel relations in `MvPolynomial A k`. -/
theorem exists_affineSpaceFunctor_iso_solutionFunctor {k : Type u} [CommRing k]
    (A : CommAlgCat.{u} k) :
    ∃ (I J : Type u) (p : J → MvPolynomial I k),
      Nonempty (affineSpaceFunctor A ≅ solutionFunctor p) :=
  (exists_solutionFunctor_iso_iff_isRepresentable (affineSpaceFunctor A)).mpr
    (Functor.IsCorepresentable.mk' (Iso.refl (affineSpaceFunctor A)))

/-- Yoneda / coyoneda equivalence for morphisms in the category `Aff_k` of affine algebraic
`k`-spaces: natural transformations `affineSpaceFunctor A ⟶ affineSpaceFunctor A'` correspond
bijectively to contravariant morphisms `A' ⟶ A` in `CommAlgCat.{u} k`. -/
def affineSpaceNatTransEquiv {k : Type u} [CommRing k] (A A' : CommAlgCat.{u} k) :
    (affineSpaceFunctor A ⟶ affineSpaceFunctor A') ≃ (A' ⟶ A) :=
  CategoryTheory.coyonedaEquiv

@[simp, grind =]
theorem affineSpaceNatTransEquiv_apply {k : Type u} [CommRing k] (A A' : CommAlgCat.{u} k)
    (η : affineSpaceFunctor A ⟶ affineSpaceFunctor A') :
    affineSpaceNatTransEquiv A A' η = η.app A (𝟙 A) :=
  rfl

@[simp, grind =]
theorem affineSpaceNatTransEquiv_symm_app {k : Type u} [CommRing k] (A A' : CommAlgCat.{u} k)
    (f : A' ⟶ A) (B : CommAlgCat.{u} k) (g : A ⟶ B) :
    ((affineSpaceNatTransEquiv A A').symm f).app B g =
      CommAlgCat.ofHom (affineInducedMap f.hom B g.hom) :=
  rfl

@[simp, grind =]
theorem affineSpaceNatTransEquiv_symm_app_hom {k : Type u} [CommRing k] (A A' : CommAlgCat.{u} k)
    (f : A' ⟶ A) (B : CommAlgCat.{u} k) (g : A ⟶ B) :
    (((affineSpaceNatTransEquiv A A').symm f).app B g).hom =
      affineInducedMap f.hom B g.hom :=
  rfl

/-- An `A'`-valued point of a commutative `k`-algebra `A` is a `k`-algebra homomorphism
`A →ₐ[k] A'`. -/
abbrev ValuedPoint (k A A' : Type*) [CommRing k] [CommRing A] [_root_.Algebra k A]
    [CommRing A'] [_root_.Algebra k A'] :=
  A →ₐ[k] A'

end CategoricalRepresentability

/-! ### Arbitrary-universe amalgamation, polynomial vanishing loci, and non-vacuity -/

section AmalgamationAndWitnesses

universe w₁ w₂

private def uliftAlgHom {k : Type*} (K : Type*) [CommRing k] [CommRing K]
    [_root_.Algebra k K] : K →ₐ[k] ULift.{v} K where
  toFun := ULift.up
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma isDomain_ulift_of_field (K : Type*) [Field K] : IsDomain (ULift.{v} K) := by
  have hnt : Nontrivial (ULift.{v} K) :=
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩⟩
  have hnzd : NoZeroDivisors (ULift.{v} K) :=
    ⟨fun {a b} h ↦
      (mul_eq_zero.mp (congrArg ULift.down h)).imp
        (fun h0 ↦ ULift.ext h0)
        (fun h0 ↦ ULift.ext h0)⟩
  exact NoZeroDivisors.to_isDomain (ULift.{v} K)

private lemma exists_common_field_extension_of_tower {k : Type u} {A : Type v}
    {Q : Type v} {L₁ L₂ : Type w₁} [CommRing k] [CommRing A] [_root_.Algebra k A]
    [CommRing Q] [_root_.Algebra k Q]
    [CommRing L₁] [IsDomain L₁] [_root_.Algebra k L₁] [_root_.Algebra Q L₁]
    [IsScalarTower k Q L₁]
    [CommRing L₂] [IsDomain L₂] [_root_.Algebra k L₂] [_root_.Algebra Q L₂]
    [IsScalarTower k Q L₂]
    (qMap : A →ₐ[k] Q)
    (h₁ : Function.Injective (algebraMap Q L₁))
    (h₂ : Function.Injective (algebraMap Q L₂)) :
    ∃ (K₃ : Type w₁) (_ : Field K₃) (_ : _root_.Algebra k K₃)
      (g₁ : L₁ →ₐ[k] K₃) (g₂ : L₂ →ₐ[k] K₃),
      g₁.comp ((IsScalarTower.toAlgHom k Q L₁).comp qMap) =
        g₂.comp ((IsScalarTower.toAlgHom k Q L₂).comp qMap) := by
  have hNontriv : Nontrivial (TensorProduct Q L₁ L₂) :=
    _root_.Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain Q L₁ L₂ h₁ h₂
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct Q L₁ L₂)
  let K₃ : Type w₁ := TensorProduct Q L₁ L₂ ⧸ m
  let instFieldK₃ : Field K₃ := @Ideal.Quotient.field _ _ m hm
  let π : TensorProduct Q L₁ L₂ →ₐ[k] K₃ := Ideal.Quotient.mkₐ k m
  let i₁ : L₁ →ₐ[k] TensorProduct Q L₁ L₂ := _root_.Algebra.TensorProduct.includeLeft
  let i₂ : L₂ →ₐ[k] TensorProduct Q L₁ L₂ :=
    (_root_.Algebra.TensorProduct.includeRight : L₂ →ₐ[Q] TensorProduct Q L₁ L₂).restrictScalars k
  let g₁ : L₁ →ₐ[k] K₃ := π.comp i₁
  let g₂ : L₂ →ₐ[k] K₃ := π.comp i₂
  refine ⟨K₃, instFieldK₃, inferInstance, g₁, g₂, ?_⟩
  ext a
  change π (i₁ (algebraMap Q L₁ (qMap a))) = π (i₂ (algebraMap Q L₂ (qMap a)))
  congr 1
  change (algebraMap Q L₁ (qMap a)) ⊗ₜ[Q] (1 : L₂) =
    (1 : L₁) ⊗ₜ[Q] (algebraMap Q L₂ (qMap a))
  rw [_root_.Algebra.algebraMap_eq_smul_one, _root_.Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

/-- Arbitrary-universe amalgamation criterion: two field-valued geometric points
`f₁ : A →ₐ[k] K₁` and `f₂ : A →ₐ[k] K₂` in arbitrary target universes `w₁, w₂` extend to a common
field `K₃ : Type (max v w₁ w₂)` if and only if `RingHom.ker f₁ = RingHom.ker f₂`. -/
theorem exists_common_field_extension_iff_ker_eq {k : Type u} {A : Type v}
    {K₁ : Type w₁} {K₂ : Type w₂} [CommRing k] [CommRing A] [_root_.Algebra k A]
    [Field K₁] [_root_.Algebra k K₁] [Field K₂] [_root_.Algebra k K₂]
    (f₁ : A →ₐ[k] K₁) (f₂ : A →ₐ[k] K₂) :
    (∃ (K₃ : Type (max v w₁ w₂)) (_ : Field K₃) (_ : _root_.Algebra k K₃)
        (g₁ : K₁ →ₐ[k] K₃) (g₂ : K₂ →ₐ[k] K₃), g₁.comp f₁ = g₂.comp f₂) ↔
      RingHom.ker f₁ = RingHom.ker f₂ := by
  constructor
  · rintro ⟨K₃, instF₃, instA₃, g₁, g₂, hcomm⟩
    ext a
    simp only [RingHom.mem_ker]
    rw [← map_eq_zero_iff g₁ g₁.toRingHom.injective,
      ← map_eq_zero_iff g₂ g₂.toRingHom.injective]
    have h1 : g₁ (f₁ a) = (g₁.comp f₁) a := rfl
    have h2 : g₂ (f₂ a) = (g₂.comp f₂) a := rfl
    rw [h1, h2, hcomm]
  · intro hker
    let p : Ideal A := RingHom.ker f₁
    let L₁ : Type (max v w₁ w₂) := ULift.{max v w₂} K₁
    let L₂ : Type (max v w₁ w₂) := ULift.{max v w₁} K₂
    let u₁ : K₁ →ₐ[k] L₁ := uliftAlgHom (k := k) K₁
    let u₂ : K₂ →ₐ[k] L₂ := uliftAlgHom (k := k) K₂
    let fx : (A ⧸ p) →ₐ[k] L₁ :=
      u₁.comp (Ideal.Quotient.liftₐ p f₁ (fun _ ha ↦ ha))
    let fy : (A ⧸ p) →ₐ[k] L₂ :=
      u₂.comp (Ideal.Quotient.liftₐ p f₂ (fun a ha ↦ by
        have ha' : a ∈ RingHom.ker f₂ := hker ▸ ha
        exact ha'))
    have hfx_inj : Function.Injective fx := by
      rw [← RingHom.coe_coe, RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h0 : f₁ a = 0 := congrArg ULift.down hq
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr h0
    have hfy_inj : Function.Injective fy := by
      rw [← RingHom.coe_coe, RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hy : f₂ a = 0 := congrArg ULift.down hq
      have hx : a ∈ p := by
        change a ∈ RingHom.ker f₁
        rw [hker]
        exact hy
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    let alg₁ : _root_.Algebra (A ⧸ p) L₁ := fx.toRingHom.toAlgebra
    let alg₂ : _root_.Algebra (A ⧸ p) L₂ := fy.toRingHom.toAlgebra
    have dom₁ : IsDomain L₁ := isDomain_ulift_of_field K₁
    have dom₂ : IsDomain L₂ := isDomain_ulift_of_field K₂
    have tow₁ : @IsScalarTower k (A ⧸ p) L₁ _ alg₁.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq' k (A ⧸ p) L₁ _ _ _ _ alg₁ _ fx.comp_algebraMap.symm
    have tow₂ : @IsScalarTower k (A ⧸ p) L₂ _ alg₂.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq' k (A ⧸ p) L₂ _ _ _ _ alg₂ _ fy.comp_algebraMap.symm
    obtain ⟨K₃, instF₃, instA₃, g₁', g₂', hcomm⟩ :=
      @exists_common_field_extension_of_tower k A (A ⧸ p) L₁ L₂ _ _ _ _ _
        _ dom₁ _ alg₁ tow₁ _ dom₂ _ alg₂ tow₂ (Ideal.Quotient.mkₐ k p) hfx_inj hfy_inj
    refine ⟨K₃, instF₃, instA₃, g₁'.comp u₁, g₂'.comp u₂, ?_⟩
    ext a
    exact DFunLike.congr_fun hcomm a

/-- Under `fieldValuedLocusEquivPrimeSpectrum`, for any presentation `π : MvPolynomial I k →ₐ[k] A`
and polynomial set `S : Set (MvPolynomial I k)`, the set of loci of field-valued geometric points
at which every `f ∈ S` vanishes coincides with `PrimeSpectrum.zeroLocus (π '' S)`. -/
theorem image_fieldValuedLocus_polySet_vanishing_eq_zeroLocus {k : Type u} {A : Type v} {I : Type*}
    [CommRing k] [CommRing A] [_root_.Algebra k A]
    (π : MvPolynomial I k →ₐ[k] A) (S : Set (MvPolynomial I k)) :
    fieldValuedLocusEquivPrimeSpectrum (k := k) ''
        {q : FieldValuedLocus k A | ∃ x : FieldValuedPoint k A, ⟦x⟧ = q ∧
          ∀ f ∈ S, MvPolynomial.aeval (x.hom ∘ π ∘ MvPolynomial.X) f = 0} =
      PrimeSpectrum.zeroLocus (π '' S) := by
  have heq :
      {q : FieldValuedLocus k A | ∃ x : FieldValuedPoint k A, ⟦x⟧ = q ∧
        ∀ f ∈ S, MvPolynomial.aeval (x.hom ∘ π ∘ MvPolynomial.X) f = 0} =
      {q : FieldValuedLocus k A | ∃ x : FieldValuedPoint k A, ⟦x⟧ = q ∧
        ∀ s ∈ π '' S, x.hom s = 0} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ ?_
    have hcomp :
        MvPolynomial.aeval (x.hom ∘ π ∘ MvPolynomial.X) = x.hom.comp π := by
      ext i
      simp
    rw [DFunLike.congr_fun hcomp f, AlgHom.comp_apply]
  rw [heq, image_fieldValuedLocus_vanishing_eq_zeroLocus]

/-- Every nontrivial commutative `k`-algebra `A` admits a field-valued geometric point. -/
theorem nonempty_fieldValuedPoint_of_nontrivial (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [_root_.Algebra k A] [Nontrivial A] :
    Nonempty (FieldValuedPoint k A) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  exact ⟨FieldValuedPoint.ofPrimeSpectrum k ⟨m, hm.isPrime⟩⟩

/-- Every nontrivial commutative `k`-algebra `A` has nonempty field-valued locus space. -/
theorem nonempty_fieldValuedLocus_of_nontrivial (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [_root_.Algebra k A] [Nontrivial A] :
    Nonempty (FieldValuedLocus k A) := by
  obtain ⟨x⟩ := nonempty_fieldValuedPoint_of_nontrivial k A
  exact ⟨⟦x⟧⟩

/-- Explicit non-vacuity witness for `FieldValuedPoint`: the canonical quotient homomorphism
`ZMod 4 →ₐ[ZMod 4] ZMod 2` constructed via `ZMod.castHom`. -/
theorem nonempty_fieldValuedPoint_zmod_four :
    Nonempty (FieldValuedPoint (ZMod 4) (ZMod 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hcast : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let instAlg : _root_.Algebra (ZMod 4) (ZMod 2) := hcast.toAlgebra
  exact ⟨{ carrier := ZMod 2
           instField := inferInstance
           instAlgebra := instAlg
           hom := _root_.Algebra.ofId (ZMod 4) (ZMod 2) }⟩

/-- Explicit non-vacuity witness for `IsPolySystemSolution`: `3 : ZMod 4` solves `X ^ 2 - 1 = 0`
in `ZMod 4`. -/
theorem exists_polySystemSolution_zmod_four :
    ∃ a : Unit → ZMod 4,
      IsPolySystemSolution (k := ZMod 4)
        (fun _ : Unit ↦ (MvPolynomial.X () ^ 2 - 1 : MvPolynomial Unit (ZMod 4))) a := by
  refine ⟨fun _ ↦ 3, fun _ ↦ ?_⟩
  simp only [map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  decide

end AmalgamationAndWitnesses

end Algebra

end Papers.arxiv_2302_01081
