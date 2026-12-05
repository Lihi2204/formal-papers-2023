module

public import PaperLib.Algebra.Lie.WittAlgebra.GeneralizedWitt
public import Papers.arxiv_2302_00403.WittTypeAlgebra

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Witt Algebras and Classification of Their Transposed Poisson Structures

This module formalizes Section 2 and Theorem A of
Kaygorodov and Khrypchenko, *Transposed Poisson structures on generalized Witt algebras and Block
Lie algebras* (`arXiv:2302.00403`).

Using the canonical generalized Witt Lie algebra carrier `LieAlgebra.GenWitt pair` and its basic
API from `PaperLib.Algebra.Lie.WittAlgebra.GeneralizedWitt`, we recall the Section 2.1 setup
(non-degeneracy, torsion-freeness and infinitude of `A`, Lie bracket axioms on `FA ⊗[F] V`,
non-abelianity, and the rank-1 Lie isomorphism to `LieAlgebra.WittType`), prove the rank > 1
linear-independence lemma and homogeneous $\frac{1}{2}$-derivation classification, and derive
Theorem A on `LieAlgebra.GenWitt pair`.

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.GenWitt`:

* `isNondegenerate_iff`, `isAddTorsionFree_of_isNondegenerate`, `infinite_of_isNondegenerate`,
  `genWittBracket_skew`, `genWittBracket_self`, `genWittBracket_jacobi`, `not_isLieAbelian`,
  `wittTypeEquivOfBasisVec_genElem`, `exists_wittType_lieEquiv_of_rank_eq_one`:
  1-to-1 recalls of the Section 2.1 generalized Witt algebra API from
  `PaperLib.Algebra.Lie.WittAlgebra.GeneralizedWitt`.
* `exists_linearIndependent_pair_apply_ne_zero`, `gradeCoeff`, `gradeCoeff_def`,
  `gradeCoeff_apply`, `mkHomogEnd`, `mkHomogEnd_def`, `mkHomogEnd_genElem`, `homogComponent`,
  `homogComponent_def`, `homogComponent_genElem`, `homogCoeffMap`, `homogCoeffMap_def`,
  `homogCoeffMap_genElem`, `isDeltaDerivation_iff_genElem`,
  `isDeltaDerivation_iff_forall_homogComponent`, `isDeltaDerivation_inv_two_iff_coeff`:
  rank > 1 linear-independence lemma and homogeneous decomposition of $\delta$-derivations.
* `eq_zero_of_isDeltaDerivation_homog_of_ne_zero`,
  `exists_eq_smul_id_of_isDeltaDerivation_homog_zero`,
  `deltaDerivationSubmodule_eq_span_id_of_one_lt_rank`,
  `eq_zero_of_isTransposedPoissonMul_of_one_lt_rank`,
  `not_exists_isTransposedPoissonAlgebra_of_one_lt_rank`, `unitBasisMul`, `unitBasisMul_def`,
  `unitBasisMul_genElem_self`, `eq_unitBasisMul_of_genElem_self`,
  `isTransposedPoissonMul_iff_exists_mutationMul_of_span`,
  `isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul_of_span`,
  `isTransposedPoissonMul_of_rank_eq_one`: $\frac{1}{2}$-derivations and Theorem A.
* `isNondegenerate_stdDotPair`, `not_isLieAbelian_stdDotPair`,
  `deltaDerivationSubmodule_stdDotPair`, `eq_zero_of_isTransposedPoissonMul_stdDotPair`,
  `not_exists_isTransposedPoissonAlgebra_stdDotPair`, `isNondegenerate_stdMulPair`,
  `not_isLieAbelian_stdMulPair`, `stdUnitMul`, `stdUnitMul_def`,
  `isTransposedPoissonAlgebra_stdUnitMul`, `isTransposedPoissonAlgebra_mutation_stdUnitMul`:
  concrete non-vacuity witnesses.

## Source correspondence

From `main.tex` (Theorem A and Section 2 ):
* , ,
  , : `isNondegenerate_iff`,
  `isAddTorsionFree_of_isNondegenerate`, `infinite_of_isNondegenerate`, `genWittBracket_skew`,
  `genWittBracket_self`, `genWittBracket_jacobi`, `not_isLieAbelian`.
* : `wittTypeEquivOfBasisVec_genElem`,
  `exists_wittType_lieEquiv_of_rank_eq_one`.
* : `exists_linearIndependent_pair_apply_ne_zero`.
* , ,
  : `gradeCoeff`, `mkHomogEnd`, `homogComponent`,
  `homogCoeffMap`, `isDeltaDerivation_iff_genElem`, `isDeltaDerivation_iff_forall_homogComponent`,
  `isDeltaDerivation_inv_two_iff_coeff`.
* , , :
  `eq_zero_of_isDeltaDerivation_homog_of_ne_zero`,
  `exists_eq_smul_id_of_isDeltaDerivation_homog_zero`,
  `deltaDerivationSubmodule_eq_span_id_of_one_lt_rank`.
* Theorem A: `eq_zero_of_isTransposedPoissonMul_of_one_lt_rank`,
  `not_exists_isTransposedPoissonAlgebra_of_one_lt_rank`, `unitBasisMul`,
  `unitBasisMul_genElem_self`, `eq_unitBasisMul_of_genElem_self`,
  `isTransposedPoissonMul_iff_exists_mutationMul_of_span`,
  `isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul_of_span`,
  `isTransposedPoissonMul_of_rank_eq_one`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2302_00403

namespace GenWitt

open scoped TensorProduct
open LieAlgebra LieAlgebra.GenWitt Prelim

/-! ### 1. Recalls on Section 2.1 Generalized Witt Algebras -/

section Recalls

/-- Characterization of non-degeneracy of `pair` (`1`-to-`1` recall of
`LieAlgebra.GenWitt.isNondegenerate_iff`). -/
theorem isNondegenerate_iff {F A V : Type*} [Semiring F] [AddZeroClass A] [AddCommMonoid V]
    [Module F V] {pair : A →+ (V →ₗ[F] F)} :
    IsNondegenerate pair ↔ ∀ a : A, pair a = 0 ↔ a = 0 :=
  LieAlgebra.GenWitt.isNondegenerate_iff

/-- Non-degeneracy of `pair` over a characteristic-zero integral domain implies `A` is
torsion-free (`1`-to-`1` recall of `LieAlgebra.GenWitt.IsNondegenerate.isAddTorsionFree`). -/
theorem isAddTorsionFree_of_isNondegenerate {F A V : Type*} [CommRing F] [IsDomain F]
    [CharZero F] [AddCommGroup A] [AddCommMonoid V] [Module F V] {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) : IsAddTorsionFree A :=
  LieAlgebra.GenWitt.IsNondegenerate.isAddTorsionFree hpnd

/-- If `A` is nontrivial and admits a non-degenerate pairing over a characteristic-zero integral
domain `F`, then `A` is infinite (`1`-to-`1` recall of
`LieAlgebra.GenWitt.IsNondegenerate.infinite`). -/
theorem infinite_of_isNondegenerate {F A V : Type*} [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup A] [AddCommMonoid V] [Module F V] [Nontrivial A] {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) : Infinite A :=
  LieAlgebra.GenWitt.IsNondegenerate.infinite hpnd

/-- `genWittBracket pair` is skew-symmetric (`1`-to-`1` recall of
`LieAlgebra.GenWitt.genWittBracket_skew`). -/
theorem genWittBracket_skew {F A V : Type*} [CommRing F] [AddCommMonoid A] [AddCommGroup V]
    [Module F V] (pair : A →+ (V →ₗ[F] F)) (x y : AddMonoidAlgebra F A ⊗[F] V) :
    genWittBracket pair x y = -genWittBracket pair y x :=
  LieAlgebra.GenWitt.genWittBracket_skew pair x y

/-- `genWittBracket pair` is alternating (`1`-to-`1` recall of
`LieAlgebra.GenWitt.genWittBracket_self`). -/
theorem genWittBracket_self {F A V : Type*} [CommRing F] [AddCommMonoid A] [AddCommGroup V]
    [Module F V] (pair : A →+ (V →ₗ[F] F)) (x : AddMonoidAlgebra F A ⊗[F] V) :
    genWittBracket pair x x = 0 :=
  LieAlgebra.GenWitt.genWittBracket_self pair x

/-- `genWittBracket pair` satisfies the cyclic Jacobi identity (`1`-to-`1` recall of
`LieAlgebra.GenWitt.genWittBracket_jacobi`). -/
theorem genWittBracket_jacobi {F A V : Type*} [CommRing F] [AddCommMonoid A] [AddCommGroup V]
    [Module F V] (pair : A →+ (V →ₗ[F] F)) (x y z : AddMonoidAlgebra F A ⊗[F] V) :
    genWittBracket pair x (genWittBracket pair y z) +
      genWittBracket pair y (genWittBracket pair z x) +
      genWittBracket pair z (genWittBracket pair x y) = 0 :=
  LieAlgebra.GenWitt.genWittBracket_jacobi pair x y z

/-- Over a field `F`, whenever `A` is nontrivial and `pair` is non-degenerate,
`LieAlgebra.GenWitt pair` is not Lie abelian (`1`-to-`1` recall of
`LieAlgebra.GenWitt.not_isLieAbelian`). -/
theorem not_isLieAbelian {F A V : Type*} [Field F] [AddCommGroup A] [AddCommGroup V]
    [Module F V] {pair : A →+ (V →ₗ[F] F)} [Nontrivial A] (hpnd : IsNondegenerate pair) :
    ¬IsLieAbelian (LieAlgebra.GenWitt pair) :=
  LieAlgebra.GenWitt.not_isLieAbelian hpnd

/-- Action of `wittTypeEquivOfBasisVec` on generators `genElem a u` (`1`-to-`1` recall of
`LieAlgebra.GenWitt.wittTypeEquivOfBasisVec_genElem`). -/
theorem wittTypeEquivOfBasisVec_genElem {F A V : Type*} [Field F] [AddCommGroup A]
    [AddCommGroup V] [Module F V] (pair : A →+ (V →ₗ[F] F)) (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) (a : A) (u : V) :
    wittTypeEquivOfBasisVec pair v hv hspan (genElem a u) =
      coordOfSpan v hv hspan u • LieAlgebra.WittType.e a :=
  LieAlgebra.GenWitt.wittTypeEquivOfBasisVec_genElem pair v hv hspan a u

/-- Rank-1 isomorphism of `LieAlgebra.GenWitt pair` to a Witt-type Lie algebra
`LieAlgebra.WittType f` (`1`-to-`1` recall of
`LieAlgebra.GenWitt.exists_wittType_lieEquiv_of_rank_eq_one`). -/
theorem exists_wittType_lieEquiv_of_rank_eq_one {F A V : Type*} [Field F] [CharZero F]
    [AddCommGroup A] [AddCommGroup V] [Module F V] [Nontrivial A] {pair : A →+ (V →ₗ[F] F)}
    (hrank : Module.rank F V = 1) (hpnd : IsNondegenerate pair) :
    ∃ f : A →+ F, Function.Injective f ∧ Set.Infinite (Set.range f) ∧
      Nonempty (LieAlgebra.GenWitt pair ≃ₗ⁅F⁆ LieAlgebra.WittType f) :=
  LieAlgebra.GenWitt.exists_wittType_lieEquiv_of_rank_eq_one hrank hpnd

end Recalls

/-! ### 2. Rank > 1 Linear-Independence Lemma -/

section RankGtOne

variable {F A V : Type*} [Field F] [AddCommGroup A] [AddCommGroup V] [Module F V]

/-- When `1 < Module.rank F V`, `pair` is non-degenerate, and `a ≠ 0`, there exist linearly
independent `v', v'' : V` such that `pair a v' ≠ 0` and `pair a v'' ≠ 0` (without assuming
`V` is finite-dimensional). -/
theorem exists_linearIndependent_pair_apply_ne_zero {pair : A →+ (V →ₗ[F] F)}
    (hrank : 1 < Module.rank F V) (hpnd : IsNondegenerate pair) {a : A} (ha : a ≠ 0) :
    ∃ v' v'' : V, LinearIndependent F ![v', v''] ∧ pair a v' ≠ 0 ∧ pair a v'' ≠ 0 := by
  classical
  obtain ⟨v', hv'⟩ := hpnd.exists_apply_ne_zero ha
  have hv'_ne : v' ≠ 0 := fun h0 ↦ hv' (by rw [h0, map_zero])
  by_cases hker : LinearMap.ker (pair a) = ⊥
  · obtain ⟨v'', hv''⟩ := exists_linearIndependent_pair_of_one_lt_rank hrank hv'_ne
    have hv''_ne : v'' ≠ 0 := fun h0 ↦
      one_ne_zero ((LinearIndependent.pair_iff.mp hv'') 0 1 (by simp [h0])).2
    have hv''_pair : pair a v'' ≠ 0 := fun h0 ↦ by
      have hmem : v'' ∈ LinearMap.ker (pair a) := h0
      rw [hker, Submodule.mem_bot] at hmem; exact hv''_ne hmem
    exact ⟨v', v'', hv'', hv', hv''_pair⟩
  · have hex : ∃ v₀ : V, v₀ ∈ LinearMap.ker (pair a) ∧ v₀ ≠ 0 := by
      by_contra! hbot; apply hker; ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ hbot x hx, fun hx ↦ by subst hx; exact Submodule.zero_mem _⟩
    obtain ⟨v₀, hv₀ker, hv₀ne⟩ := hex
    have hv₀_pair : pair a v₀ = 0 := hv₀ker
    have hli : LinearIndependent F ![v', v' + v₀] := by
      rw [LinearIndependent.pair_iff]; intro c d hcd
      have hp := congrArg (pair a) hcd
      simp only [map_add, map_smul, smul_eq_mul, hv₀_pair, add_zero, map_zero] at hp
      have hcd_sum : (c + d) * pair a v' = 0 := by
        calc (c + d) * pair a v' = c * pair a v' + d * pair a v' := by ring
          _ = 0 := hp
      have hcd0 : c + d = 0 := (mul_eq_zero.mp hcd_sum).resolve_right hv'
      have hd_smul : d • v₀ = 0 := by
        calc d • v₀ = (c + d) • v' + d • v₀ := by rw [hcd0, zero_smul, zero_add]
          _ = c • v' + d • (v' + v₀) := by rw [add_smul, smul_add]; abel
          _ = 0 := hcd
      have hd0 : d = 0 := (smul_eq_zero.mp hd_smul).resolve_right hv₀ne
      exact ⟨by rw [hd0, add_zero] at hcd0; exact hcd0, hd0⟩
    exact ⟨v', v' + v₀, hli, hv', by simp [hv', hv₀_pair]⟩

end RankGtOne

/-! ### 3. Homogeneous Components and $\frac{1}{2}$-Derivation Criterion -/

section HomogeneousDelta

variable {F A V : Type*} [CommRing F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- The degree-`a` coefficient operator `gradeCoeff φ a b : V →ₗ[F] V` of an `F`-linear
endomorphism `φ` of `LieAlgebra.GenWitt pair`, sending `v` to
`toFinsuppEquiv (φ (genElem b v)) (a + b)`. -/
noncomputable def gradeCoeff
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a b : A) : V →ₗ[F] V where
  toFun v := toFinsuppEquiv (φ (genElem b v)) (a + b)
  map_add' v w := by simp [genElem_add]
  map_smul' r v := by simp [genElem_smul]

/-- Definitional unfolding of `gradeCoeff`. -/
theorem gradeCoeff_def
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a b : A) :
    gradeCoeff φ a b =
      { toFun := fun v ↦ toFinsuppEquiv (φ (genElem b v)) (a + b)
        map_add' := fun v w ↦ by simp [genElem_add]
        map_smul' := fun r v ↦ by simp [genElem_smul] } := by
  rw [gradeCoeff]

/-- Pointwise evaluation of `gradeCoeff`. -/
@[simp, grind =]
theorem gradeCoeff_apply
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a b : A) (v : V) :
    gradeCoeff φ a b v = toFinsuppEquiv (φ (genElem b v)) (a + b) := by
  rw [gradeCoeff]
  rfl

/-- Construct the degree-`a` homogeneous linear endomorphism of `LieAlgebra.GenWitt pair` sending
`genElem b v` to `genElem (a + b) (d b v)`. -/
noncomputable def mkHomogEnd (a : A) (d : A → V →ₗ[F] V) :
    LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair :=
  (TensorProduct.lift
    ((AddMonoidAlgebra.basis A F).constr F fun b ↦
      (genElemLinear (a + b) : V →ₗ[F] LieAlgebra.GenWitt pair).comp (d b))).comp
    (toAlgEquiv : LieAlgebra.GenWitt pair ≃ₗ[F] (AddMonoidAlgebra F A ⊗[F] V)).toLinearMap

/-- Definitional unfolding of `mkHomogEnd`. -/
theorem mkHomogEnd_def (a : A) (d : A → V →ₗ[F] V) :
    (mkHomogEnd a d : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) =
      (TensorProduct.lift
        ((AddMonoidAlgebra.basis A F).constr F fun b ↦
          (genElemLinear (a + b) : V →ₗ[F] LieAlgebra.GenWitt pair).comp (d b))).comp
        (toAlgEquiv : LieAlgebra.GenWitt pair ≃ₗ[F] (AddMonoidAlgebra F A ⊗[F] V)).toLinearMap := by
  rw [mkHomogEnd]

/-- Evaluation of `mkHomogEnd` on generators `genElem b v`. -/
@[simp, grind =]
theorem mkHomogEnd_genElem (a : A) (d : A → V →ₗ[F] V) (b : A) (v : V) :
    (mkHomogEnd a d : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (genElem b v) =
      genElem (a + b) (d b v) := by
  rw [mkHomogEnd_def, LinearMap.comp_apply, LinearEquiv.coe_coe, toAlgEquiv_apply, toAlg_genElem,
    ← AddMonoidAlgebra.basis_apply (R := A) F b, TensorProduct.lift.tmul,
    Module.Basis.constr_basis, LinearMap.comp_apply, genElemLinear_apply]

/-- The degree-`a` homogeneous component `homogComponent φ a` of `φ`. -/
noncomputable def homogComponent
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a : A) :
    LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair :=
  mkHomogEnd a (gradeCoeff φ a)

/-- Definitional unfolding of `homogComponent`. -/
theorem homogComponent_def
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a : A) :
    homogComponent φ a = mkHomogEnd a (gradeCoeff φ a) := by
  rw [homogComponent]

/-- Evaluation of `homogComponent` on generators `genElem b v`. -/
@[simp, grind =]
theorem homogComponent_genElem
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a b : A) (v : V) :
    homogComponent φ a (genElem b v) = genElem (a + b) (gradeCoeff φ a b v) :=
  mkHomogEnd_genElem a (gradeCoeff φ a) b v

/-- The degree-`a` coefficient map `d_a : LieAlgebra.GenWitt pair →ₗ[F] V` associated to `φ`. -/
noncomputable def homogCoeffMap
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a : A) :
    LieAlgebra.GenWitt pair →ₗ[F] V :=
  (TensorProduct.lift
    ((AddMonoidAlgebra.basis A F).constr F fun b ↦ gradeCoeff φ a b)).comp toAlgEquiv.toLinearMap

/-- Definitional unfolding of `homogCoeffMap`. -/
theorem homogCoeffMap_def
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a : A) :
    homogCoeffMap φ a = (TensorProduct.lift
      ((AddMonoidAlgebra.basis A F).constr F fun b ↦ gradeCoeff φ a b)).comp
      toAlgEquiv.toLinearMap := by
  rw [homogCoeffMap]

/-- Evaluation of `homogCoeffMap` on generators `genElem b v`. -/
@[simp, grind =]
theorem homogCoeffMap_genElem
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a b : A) (v : V) :
    homogCoeffMap φ a (genElem b v) = gradeCoeff φ a b v := by
  rw [homogCoeffMap_def, LinearMap.comp_apply, LinearEquiv.coe_coe, toAlgEquiv_apply,
    toAlg_genElem, ← AddMonoidAlgebra.basis_apply (R := A) F b, TensorProduct.lift.tmul,
    Module.Basis.constr_basis]

/-- Relation `φ_a(v_b) = d_a(v_b)_{a+b}` between `homogComponent` and `homogCoeffMap`. -/
theorem homogComponent_genElem_eq_homogCoeffMap
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a b : A) (v : V) :
    homogComponent φ a (genElem b v) = genElem (a + b) (homogCoeffMap φ a (genElem b v)) := by
  simp

private lemma toFinsuppEquiv_lie_genElem_right_add (z : LieAlgebra.GenWitt pair) (a b : A)
    (w : V) :
    toFinsuppEquiv ⁅z, (genElem b w : LieAlgebra.GenWitt pair)⁆ (a + b) =
      pair b (toFinsuppEquiv z a) • w - pair a w • toFinsuppEquiv z a := by
  classical
  let lhs : LieAlgebra.GenWitt pair →ₗ[F] V :=
    { toFun := fun y ↦ toFinsuppEquiv ⁅y, (genElem b w : LieAlgebra.GenWitt pair)⁆ (a + b)
      map_add' := fun _ _ ↦ by simp [add_lie]
      map_smul' := fun _ _ ↦ by simp [smul_lie] }
  let rhs : LieAlgebra.GenWitt pair →ₗ[F] V :=
    { toFun := fun y ↦ pair b (toFinsuppEquiv y a) • w - pair a w • toFinsuppEquiv y a
      map_add' := fun _ _ ↦ by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul, smul_add]; abel
      map_smul' := fun r _ ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
        rw [smul_assoc, smul_comm (pair a w) r, ← smul_sub] }
  change lhs z = rhs z
  exact DFunLike.congr_fun (linearMap_ext_genElem fun c u ↦ by
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, lie_genElem_genElem,
      toFinsuppEquiv_genElem]
    by_cases hca : c = a
    · subst hca; simp
    · have hcab : c + b ≠ a + b := fun h ↦ hca (add_right_cancel h)
      rw [Finsupp.single_eq_of_ne (Ne.symm hca), Finsupp.single_eq_of_ne (Ne.symm hcab)]; simp) z

private lemma bilinear_ext_genElem {M : Type*} [AddCommMonoid M] [Module F M]
    {B₁ B₂ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] M}
    (h : ∀ (a b : A) (v w : V),
      B₁ (genElem a v) (genElem b w) = B₂ (genElem a v) (genElem b w)) : B₁ = B₂ :=
  linearMap_ext_genElem fun a v ↦ linearMap_ext_genElem fun b w ↦ h a b v w

/-- An `F`-linear endomorphism `φ` of `LieAlgebra.GenWitt pair` is a `δ`-derivation iff the
`δ`-derivation identity holds on all pairs of generators `(genElem x v, genElem y w)`. -/
theorem isDeltaDerivation_iff_genElem {δ : F}
    {φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair} :
    LieAlgebra.IsDeltaDerivation δ φ ↔
      ∀ (x y : A) (v w : V),
        φ ⁅(genElem x v : LieAlgebra.GenWitt pair), genElem y w⁆ =
          δ • (⁅φ (genElem x v), genElem y w⁆ +
            ⁅(genElem x v : LieAlgebra.GenWitt pair), φ (genElem y w)⁆) := by
  rw [LieAlgebra.isDeltaDerivation_iff]
  refine ⟨fun h x y v w ↦ h (genElem x v) (genElem y w), fun h ↦ ?_⟩
  let B₁ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F]
      LieAlgebra.GenWitt pair :=
    LinearMap.mk₂ F (fun p q ↦ φ ⁅p, q⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  let B₂ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F]
      LieAlgebra.GenWitt pair :=
    LinearMap.mk₂ F (fun p q ↦ δ • (⁅φ p, q⁆ + ⁅p, φ q⁆))
      (fun _ _ _ ↦ by simp [add_lie, smul_add]; abel)
      (fun r _ _ ↦ by simp only [map_smul, smul_lie, ← smul_add, smul_comm δ r])
      (fun _ _ _ ↦ by simp [lie_add, smul_add]; abel)
      (fun r _ _ ↦ by simp only [map_smul, lie_smul, ← smul_add, smul_comm δ r])
  have heq : B₁ = B₂ := bilinear_ext_genElem fun x y v w ↦ h x y v w
  intro p q; exact DFunLike.congr_fun (DFunLike.congr_fun heq p) q

private lemma toFinsuppEquiv_homog_match
    (φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) (a x y : A) (v w : V) :
    toFinsuppEquiv (φ ⁅(genElem x v : LieAlgebra.GenWitt pair), genElem y w⁆) (a + x + y) =
      toFinsuppEquiv
        (homogComponent φ a ⁅(genElem x v : LieAlgebra.GenWitt pair), genElem y w⁆)
        (a + x + y) ∧
    toFinsuppEquiv
        (⁅φ (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ +
          ⁅(genElem x v : LieAlgebra.GenWitt pair), φ (genElem y w)⁆) (a + x + y) =
      toFinsuppEquiv
        (⁅homogComponent φ a (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ +
          ⁅(genElem x v : LieAlgebra.GenWitt pair), homogComponent φ a (genElem y w)⁆)
        (a + x + y) := by
  have hgrade : ∀ (b : A) (u : V), gradeCoeff (homogComponent φ a) a b u = gradeCoeff φ a b u :=
    fun b u ↦ by simp [gradeCoeff_apply]
  have hL : ∀ ψ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair,
      toFinsuppEquiv (ψ ⁅(genElem x v : LieAlgebra.GenWitt pair), genElem y w⁆) (a + x + y) =
        gradeCoeff ψ a (x + y) (pair y v • w - pair x w • v) := fun ψ ↦ by
    have hadd : a + (x + y) = a + x + y := (add_assoc a x y).symm; simp [hadd]
  have hR1 : ∀ ψ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair,
      toFinsuppEquiv ⁅ψ (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ (a + x + y) =
        pair y (gradeCoeff ψ a x v) • w - pair (a + x) w • gradeCoeff ψ a x v := fun ψ ↦ by
    simpa [gradeCoeff_apply] using
      toFinsuppEquiv_lie_genElem_right_add (ψ (genElem x v)) (a + x) y w
  have hR2 : ∀ ψ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair,
      toFinsuppEquiv ⁅(genElem x v : LieAlgebra.GenWitt pair), ψ (genElem y w)⁆ (a + x + y) =
        -(pair x (gradeCoeff ψ a y w) • v - pair (a + y) v • gradeCoeff ψ a y w) := fun ψ ↦ by
    have hcomm : a + y + x = a + x + y := by abel
    rw [← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply, ← hcomm,
      toFinsuppEquiv_lie_genElem_right_add (ψ (genElem y w)) (a + y) x v, gradeCoeff_apply]
  refine ⟨by rw [hL φ, hL (homogComponent φ a), hgrade (x + y)], ?_⟩
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, hR1, hR2, hgrade x v, hgrade y w]

/-- An `F`-linear endomorphism `φ` of `LieAlgebra.GenWitt pair` is a `δ`-derivation iff every
homogeneous component `homogComponent φ a` (`a : A`) is a `δ`-derivation. -/
theorem isDeltaDerivation_iff_forall_homogComponent {δ : F}
    {φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair} :
    LieAlgebra.IsDeltaDerivation δ φ ↔
      ∀ a : A, LieAlgebra.IsDeltaDerivation δ (homogComponent φ a) := by
  classical
  simp_rw [isDeltaDerivation_iff_genElem]
  constructor
  · intro hφ a x y v w
    apply ext_coeff; intro c
    by_cases hc : c = a + x + y
    · subst hc
      obtain ⟨hL, hR⟩ := toFinsuppEquiv_homog_match φ a x y v w
      have hRc : toFinsuppEquiv
            (δ • (⁅φ (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ +
              ⁅(genElem x v : LieAlgebra.GenWitt pair), φ (genElem y w)⁆)) (a + x + y) =
          toFinsuppEquiv
            (δ • (⁅homogComponent φ a (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ +
              ⁅(genElem x v : LieAlgebra.GenWitt pair), homogComponent φ a (genElem y w)⁆))
            (a + x + y) := by simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, hR]
      rw [← hL, ← hRc, hφ x y v w]
    · have hadd : a + (x + y) ≠ c := by rw [← add_assoc]; exact Ne.symm hc
      have h1 : a + x + y ≠ c := Ne.symm hc
      have h2 : x + (a + y) ≠ c := fun h ↦ hc (by rw [← h]; abel)
      simp only [lie_genElem_genElem, homogComponent_genElem, map_smul, map_add,
        toFinsuppEquiv_genElem, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply]
      rw [Finsupp.single_eq_of_ne hadd.symm, Finsupp.single_eq_of_ne h1.symm,
        Finsupp.single_eq_of_ne h2.symm]; simp
  · intro hφ x y v w
    apply ext_coeff; intro c
    obtain ⟨hL, hR⟩ := toFinsuppEquiv_homog_match φ (c - x - y) x y v w
    have hc : c - x - y + x + y = c := by abel
    rw [hc] at hL hR
    have hRc : toFinsuppEquiv
          (δ • (⁅φ (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ +
            ⁅(genElem x v : LieAlgebra.GenWitt pair), φ (genElem y w)⁆)) c =
        toFinsuppEquiv
          (δ • (⁅homogComponent φ (c - x - y) (genElem x v),
                (genElem y w : LieAlgebra.GenWitt pair)⁆ +
            ⁅(genElem x v : LieAlgebra.GenWitt pair),
                homogComponent φ (c - x - y) (genElem y w)⁆)) c := by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, hR]
    rw [hL, hRc, hφ (c - x - y) x y v w]

end HomogeneousDelta

section HalfDerivationField

/-- Homogeneous $\frac{1}{2}$-derivation criterion on `LieAlgebra.GenWitt pair`. -/
theorem isDeltaDerivation_inv_two_iff_coeff {F A V : Type*} [Field F] [AddCommGroup A]
    [AddCommGroup V] [Module F V] (h2 : (2 : F) ≠ 0) {pair : A →+ (V →ₗ[F] F)} {a : A}
    {φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair} {d : A → V →ₗ[F] V}
    (hφ : ∀ (b : A) (v : V), φ (genElem b v) = genElem (a + b) (d b v)) :
    LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ ↔
      ∀ (x y : A) (v w : V),
        (2 : F) • d (x + y) (pair y v • w - pair x w • v) =
          pair y (d x v) • w - pair (a + x) w • d x v +
            pair (a + y) v • d y w - pair x (d y w) • v := by
  rw [isDeltaDerivation_iff_genElem]
  refine forall₄_congr fun x y v w ↦ ?_
  have hxy : x + (a + y) = a + x + y := by abel
  have hassoc : a + (x + y) = a + x + y := (add_assoc a x y).symm
  have hlhs : φ ⁅(genElem x v : LieAlgebra.GenWitt pair), (genElem y w : LieAlgebra.GenWitt pair)⁆ =
      genElem (a + x + y) (d (x + y) (pair y v • w - pair x w • v)) := by
    rw [lie_genElem_genElem, hφ (x + y), hassoc]
  have hrhs : (2 : F)⁻¹ • (⁅φ (genElem x v), (genElem y w : LieAlgebra.GenWitt pair)⁆ +
        ⁅(genElem x v : LieAlgebra.GenWitt pair), φ (genElem y w)⁆) =
      genElem (a + x + y) ((2 : F)⁻¹ • (pair y (d x v) • w - pair (a + x) w • d x v +
        pair (a + y) v • d y w - pair x (d y w) • v)) := by
    rw [hφ x v, hφ y w, lie_genElem_genElem, lie_genElem_genElem, hxy, ← genElem_add,
      ← genElem_smul]; congr 2; abel
  rw [hlhs, hrhs]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hcoeff := genElem_injective_right (a + x + y) heq
    rw [hcoeff, smul_smul, mul_inv_cancel₀ h2, one_smul]
  · congr 1; rw [← heq, smul_smul, inv_mul_cancel₀ h2, one_smul]

end HalfDerivationField

/-! ### 4. Vanishing of Nonzero-Degree Components and Degree-0 Characterization -/

section LinearIndepHelper
variable {F A V : Type*} [Field F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

private lemma eq_zero_of_smul_eq_of_linearIndependent {v' v'' u : V}
    (hli : LinearIndependent F ![v', v'']) {c' c'' s : F} (hc' : c' ≠ 0) (hc'' : c'' ≠ 0)
    (h1 : c' • u = s • v') (h2 : c'' • u = s • v'') : u = 0 := by
  have hcomb : (c'' * s) • v' + (-(c' * s)) • v'' = 0 := by
    calc (c'' * s) • v' + (-(c' * s)) • v''
        = c'' • (s • v') + -(c' • (s • v'')) := by rw [smul_smul, neg_smul, smul_smul]
      _ = c'' • (c' • u) + -(c' • (c'' • u)) := by rw [h1, h2]
      _ = 0 := by rw [smul_smul, smul_smul, mul_comm c'' c', add_neg_cancel]
  have hs0 : s = 0 := (mul_eq_zero.mp
    ((LinearIndependent.pair_iff.mp hli) (c'' * s) (-(c' * s)) hcomb).1).resolve_left hc''
  rw [hs0, zero_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left hc'

private lemma coeff_y_zero_step {a : A} {d : A → V →ₗ[F] V}
    (hc : ∀ (x y : A) (v w : V),
      (2 : F) • d (x + y) (pair y v • w - pair x w • v) =
        pair y (d x v) • w - pair (a + x) w • d x v +
          pair (a + y) v • d y w - pair x (d y w) • v)
    (x : A) (v w : V) :
    pair (a - x) w • d x v = pair a v • d 0 w - pair x (d 0 w) • v := by
  have h0 := hc x 0 v w
  simp only [add_zero, map_zero, LinearMap.zero_apply, zero_smul, zero_sub, map_neg,
    smul_neg, map_smul, smul_smul] at h0
  have hneg : (2 * pair x w) • d x v =
      pair (a + x) w • d x v - pair a v • d 0 w + pair x (d 0 w) • v := by
    calc (2 * pair x w) • d x v = -(-((2 * pair x w) • d x v)) := (neg_neg _).symm
      _ = -(-(pair (a + x) w • d x v) + pair a v • d 0 w - pair x (d 0 w) • v) := by rw [h0]
      _ = pair (a + x) w • d x v - pair a v • d 0 w + pair x (d 0 w) • v := by abel
  have hpax : pair (a + x) w = pair a w + pair x w := by simp
  have hpamx : pair (a - x) w = pair a w - pair x w := by simp
  rw [hpax, add_smul] at hneg; rw [hpamx, sub_smul]
  calc pair a w • d x v - pair x w • d x v
      = (pair a w • d x v + pair x w • d x v) - (2 * pair x w) • d x v := by
        rw [two_mul, add_smul]; abel
    _ = pair a v • d 0 w - pair x (d 0 w) • v := by rw [hneg]; abel

end LinearIndepHelper

section ClassificationHelpers

variable {F A V : Type*} [Field F] [CharZero F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- When `1 < Module.rank F V`, `pair` is non-degenerate, `char F = 0`, and `a ≠ 0`, every
degree-`a` homogeneous `2⁻¹`-derivation of `LieAlgebra.GenWitt pair` is zero. -/
theorem eq_zero_of_isDeltaDerivation_homog_of_ne_zero (hrank : 1 < Module.rank F V)
    (hpnd : IsNondegenerate pair) {a : A} (ha : a ≠ 0)
    {φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair} {d : A → V →ₗ[F] V}
    (hφ : ∀ (b : A) (v : V), φ (genElem b v) = genElem (a + b) (d b v))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ) : φ = 0 := by
  have hc := (isDeltaDerivation_inv_two_iff_coeff two_ne_zero hφ).mp hΔ
  have hy0 := coeff_y_zero_step hc
  obtain ⟨v', v'', hli, hv', hv''⟩ := exists_linearIndependent_pair_apply_ne_zero hrank hpnd ha
  have hd0 : ∀ w : V, d 0 w = 0 := fun w ↦ by
    have hrel : ∀ v : V, pair a v • d 0 w = pair a (d 0 w) • v := fun v ↦ by
      have h := hy0 a v w
      rw [sub_self, map_zero, LinearMap.zero_apply, zero_smul] at h
      exact sub_eq_zero.mp h.symm
    exact eq_zero_of_smul_eq_of_linearIndependent hli hv' hv'' (hrel v') (hrel v'')
  have hd_ne : ∀ {x : A}, x ≠ a → ∀ v : V, d x v = 0 := fun {x} hxa v ↦ by
    obtain ⟨w, hw⟩ := hpnd.exists_apply_ne_zero (sub_ne_zero.mpr hxa.symm)
    have h := hy0 x v w
    rw [hd0 w, map_zero, smul_zero, zero_smul, sub_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hw
  have hda : ∀ v : V, d a v = 0 := fun v ↦ by
    have _ : IsAddTorsionFree A := hpnd.isAddTorsionFree
    have hna : -a ≠ a := fun heq ↦ ha (IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
      (Nat.succ_ne_zero 1) (add_comm a 0) (by
        rw [two_nsmul, smul_zero]; nth_rw 1 [← heq]; exact neg_add_cancel a))
    have hrel : ∀ w : V, (2 * pair a w) • d a v = (-pair a (d a v)) • w := fun w ↦ by
      have h := hc a (-a) v w
      rw [add_neg_cancel, hd0 _, hd_ne hna w] at h
      simp only [LinearMap.zero_apply, zero_smul, smul_zero, map_zero, add_zero, sub_zero, map_neg,
        LinearMap.neg_apply, neg_smul, map_add, LinearMap.add_apply, ← two_mul] at h
      calc (2 * pair a w) • d a v
          = (2 * pair a w) • d a v + (-(pair a (d a v) • w) - (2 * pair a w) • d a v) := by
            rw [← h, add_zero]
        _ = (-pair a (d a v)) • w := by rw [neg_smul]; abel
    exact eq_zero_of_smul_eq_of_linearIndependent hli
      (mul_ne_zero two_ne_zero hv') (mul_ne_zero two_ne_zero hv'') (hrel v') (hrel v'')
  refine linearMap_ext_genElem fun b v ↦ ?_
  rw [LinearMap.zero_apply, hφ b v]
  by_cases hba : b = a
  · subst hba; simp [hda v]
  · simp [hd_ne hba v]

/-- When `A` is nontrivial, `pair` is non-degenerate, and `char F = 0`, every degree-`0`
homogeneous `2⁻¹`-derivation of `LieAlgebra.GenWitt pair` is a scalar multiple of
`LinearMap.id`. -/
theorem exists_eq_smul_id_of_isDeltaDerivation_homog_zero [Nontrivial A]
    (hpnd : IsNondegenerate pair) {φ : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair}
    {d : A → V →ₗ[F] V}
    (hφ : ∀ (b : A) (v : V), φ (genElem b v) = genElem b (d b v))
    (hΔ : LieAlgebra.IsDeltaDerivation ((2 : F)⁻¹) φ) :
    ∃ k : F, φ = k • (LinearMap.id : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair) := by
  have hc := (isDeltaDerivation_inv_two_iff_coeff (a := (0 : A)) two_ne_zero
    (fun b v ↦ by rw [zero_add]; exact hφ b v)).mp hΔ
  have hy0 : ∀ (x : A) (v w : V), pair x w • d x v = pair x (d 0 w) • v := fun x v w ↦ by
    have h := coeff_y_zero_step hc x v w
    simp only [zero_sub, map_neg, LinearMap.neg_apply, neg_smul, map_zero,
      LinearMap.zero_apply, zero_smul] at h
    exact neg_inj.mp h
  have hneg : ∀ {x : A}, x ≠ 0 → ∀ v : V, d (-x) v = d x v := fun {x} hx v ↦ by
    obtain ⟨w, hw⟩ := hpnd.exists_apply_ne_zero hx
    have h1 := hy0 (-x) v w; have h2 := hy0 x v w
    simp only [map_neg, LinearMap.neg_apply, neg_smul] at h1
    have hdiff : pair x w • (d (-x) v - d x v) = 0 := by
      have heq : -(pair x w • d (-x) v) = -(pair x w • d x v) := by rw [h1, ← h2]
      rw [smul_sub, neg_inj.mp heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hw)
  have hfixed : ∀ {x : A}, x ≠ 0 → ∃ kx : F, (∀ v : V, d x v = kx • v) ∧
      ∀ v : V, d 0 v = kx • v := fun {x} hx ↦ by
    obtain ⟨w, hw⟩ := hpnd.exists_apply_ne_zero hx
    let kx : F := pair x (d 0 w) / pair x w
    have hdx : ∀ v : V, d x v = kx • v := fun v ↦ by
      have h := hy0 x v w
      rw [show pair x (d 0 w) • v = pair x w • (kx • v) by
        rw [smul_smul, mul_div_cancel₀ _ hw]] at h
      have hdiff : pair x w • (d x v - kx • v) = 0 := by rw [smul_sub, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hw)
    have h0neg : ∀ v w' : V,
        d 0 (pair x v • w' + pair x w' • v) = kx • (pair x v • w' + pair x w' • v) := by
      intro v w'
      have h := hc x (-x) v w'
      rw [add_neg_cancel, zero_add, zero_add] at h
      have hp1 : pair (-x) v = -pair x v := by simp
      have hp2 : pair (-x) (d x v) = -pair x (d x v) := by simp
      rw [hp1, hp2, hneg hx w', hdx v, hdx w'] at h
      have harg : -pair x v • w' - pair x w' • v = -(pair x v • w' + pair x w' • v) := by
        rw [neg_smul]; abel
      have hlhs : (2 : F) • d 0 (-pair x v • w' - pair x w' • v) =
          -((2 : F) • d 0 (pair x v • w' + pair x w' • v)) := by
        rw [harg, map_neg, smul_neg]
      have hrhs : (-pair x (kx • v)) • w' - pair x w' • (kx • v) + (-pair x v) • (kx • w') -
          pair x (kx • w') • v = -((2 * kx) • (pair x v • w' + pair x w' • v)) := by
        simp only [map_smul, smul_eq_mul, neg_smul, neg_mul, smul_smul, smul_add, two_mul, add_mul,
          add_smul]
        rw [mul_comm (pair x v) kx, mul_comm (pair x w') kx]; abel
      rw [hlhs, hrhs, neg_inj, ← smul_smul (2 : F) kx] at h
      have hdiff : (2 : F) • (d 0 (pair x v • w' + pair x w' • v) -
          kx • (pair x v • w' + pair x w' • v)) = 0 := by rw [smul_sub, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left two_ne_zero)
    have hd0 : ∀ v : V, d 0 v = kx • v := fun v ↦ by
      by_cases hv : pair x v = 0
      · have h := h0neg v w; rw [hv, zero_smul, zero_add, map_smul] at h
        have hdiff : pair x w • (d 0 v - kx • v) = 0 := by rw [smul_sub, h, smul_comm, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hw)
      · have h := h0neg v v; rw [← two_smul F (pair x v • v), smul_smul, map_smul] at h
        have hdiff : (2 * pair x v) • (d 0 v - kx • v) = 0 := by
          rw [smul_sub, h, smul_comm, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hv))
    exact ⟨kx, hdx, hd0⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : A)
  obtain ⟨w₀, hw₀⟩ := hpnd.exists_apply_ne_zero hx₀
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀ (by rw [h0, map_zero])
  obtain ⟨k, _, hd0⟩ := hfixed hx₀
  have hd_all : ∀ (b : A) (v : V), d b v = k • v := fun b v ↦ by
    by_cases hb : b = 0
    · subst hb; exact hd0 v
    · obtain ⟨kb, hdb, hd0b⟩ := hfixed hb
      have hkb : kb = k := by
        have hdiff : (kb - k) • w₀ = 0 := by rw [sub_smul, ← hd0b w₀, hd0 w₀, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hw₀_ne)
      rw [hdb v, hkb]
  refine ⟨k, linearMap_ext_genElem fun b v ↦ ?_⟩
  rw [hφ b v, hd_all b v, genElem_smul, LinearMap.smul_apply, LinearMap.id_apply]

end ClassificationHelpers

/-! ### 5. Full $\frac{1}{2}$-Derivation Description and Theorem A Classification -/

section ClassificationRankGtOne

variable {F A V : Type*} [Field F] [CharZero F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- When `1 < Module.rank F V`, `char F = 0`, `A` is nontrivial, and `pair` is non-degenerate,
the submodule of `2⁻¹`-derivations of `LieAlgebra.GenWitt pair` equals
`Submodule.span F {LinearMap.id}`. -/
theorem deltaDerivationSubmodule_eq_span_id_of_one_lt_rank [Nontrivial A]
    (hrank : 1 < Module.rank F V) (hpnd : IsNondegenerate pair) :
    LieAlgebra.deltaDerivationSubmodule F (LieAlgebra.GenWitt pair) ((2 : F)⁻¹) =
      Submodule.span F
        {(LinearMap.id : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair)} := by
  rw [Prelim.deltaDerivationSubmodule_inv_two_eq_span_id_iff two_ne_zero]
  intro φ hφ
  have hcomp := isDeltaDerivation_iff_forall_homogComponent.mp hφ
  have hne : ∀ {a : A}, a ≠ 0 → homogComponent φ a = 0 := fun ha ↦
    eq_zero_of_isDeltaDerivation_homog_of_ne_zero hrank hpnd ha
      (homogComponent_genElem φ _) (hcomp _)
  obtain ⟨k, hk⟩ := exists_eq_smul_id_of_isDeltaDerivation_homog_zero (d := gradeCoeff φ 0) hpnd
    (fun b v ↦ by have h := homogComponent_genElem φ 0 b v; rwa [zero_add] at h) (hcomp 0)
  refine ⟨k, linearMap_ext_genElem fun b v ↦ ?_⟩
  apply ext_coeff; intro c
  have hcb : toFinsuppEquiv (φ (genElem b v)) c = gradeCoeff φ (c - b) b v := by
    simp [gradeCoeff_apply]
  rw [hcb]
  rcases eq_or_ne c b with rfl | hne_cb
  · have h0 := congrArg (fun x : LieAlgebra.GenWitt pair ↦ toFinsuppEquiv x c)
      (DFunLike.congr_fun hk (genElem c v))
    simpa [homogComponent_genElem, genElem_smul] using h0
  · have hsub : c - b ≠ 0 := sub_ne_zero.mpr hne_cb
    have h0 := congrArg (fun x : LieAlgebra.GenWitt pair ↦ toFinsuppEquiv x c)
      (DFunLike.congr_fun (hne hsub) (genElem b v))
    simp only [homogComponent_genElem, sub_add_cancel, LinearMap.zero_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply, toFinsuppEquiv_genElem, Finsupp.single_eq_same] at h0
    rw [h0]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, toFinsuppEquiv_genElem,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne hne_cb, smul_zero]

/-- **Theorem A(i) (transposed Poisson vanishing)**: when `1 < Module.rank F V`, `char F = 0`,
`A` is nontrivial, and `pair` is non-degenerate, every transposed Poisson multiplication on
`LieAlgebra.GenWitt pair` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_one_lt_rank [Nontrivial A]
    (hrank : 1 < Module.rank F V) (hpnd : IsNondegenerate pair)
    {mul : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  Prelim.eq_zero_of_isTransposedPoissonMul_of_not_isLieAbelian two_ne_zero
    (not_isLieAbelian hpnd) (deltaDerivationSubmodule_eq_span_id_of_one_lt_rank hrank hpnd).le
    hmul

/-- **Theorem A(i) (absence of nontrivial transposed Poisson algebra structures)**: when
`1 < Module.rank F V`, `char F = 0`, `A` is nontrivial, and `pair` is non-degenerate,
`LieAlgebra.GenWitt pair` admits no nontrivial transposed Poisson algebra structure. -/
theorem not_exists_isTransposedPoissonAlgebra_of_one_lt_rank [Nontrivial A]
    (hrank : 1 < Module.rank F V) (hpnd : IsNondegenerate pair) :
    ¬∃ mul : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F]
        LieAlgebra.GenWitt pair,
      LieAlgebra.IsTransposedPoissonAlgebra mul := by
  rintro ⟨mul, hmul⟩
  exact hmul.mul_ne_zero
    (eq_zero_of_isTransposedPoissonMul_of_one_lt_rank hrank hpnd hmul.isTransposedPoissonMul)

end ClassificationRankGtOne

section UnitBasisMul
variable {F A V : Type*} [Field F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- The canonical group-algebra multiplication on `LieAlgebra.GenWitt pair` determined by a
nonzero spanning vector `v : V`, pulled back from `LieAlgebra.WittType.groupMul` along
`wittTypeEquivOfBasisVec` so that
`unitBasisMul v hv hspan (genElem a v) (genElem b v) = genElem (a + b) v`. -/
noncomputable def unitBasisMul (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair :=
  LieAlgebra.conjMul (wittTypeEquivOfBasisVec pair v hv hspan).symm
    LieAlgebra.WittType.groupMul

/-- Definitional unfolding of `unitBasisMul`. -/
theorem unitBasisMul_def (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    (unitBasisMul (pair := pair) v hv hspan) =
      LieAlgebra.conjMul (wittTypeEquivOfBasisVec pair v hv hspan).symm
        LieAlgebra.WittType.groupMul := by
  rw [unitBasisMul]

/-- Evaluation of `unitBasisMul` on arbitrary generators `genElem a u` and `genElem b w`. -/
@[simp, grind =]
theorem unitBasisMul_genElem_genElem (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) (a b : A) (u w : V) :
    unitBasisMul (pair := pair) v hv hspan (genElem a u) (genElem b w) =
      (coordOfSpan v hv hspan u * coordOfSpan v hv hspan w) • genElem (a + b) v := by
  rw [unitBasisMul_def, LieAlgebra.conjMul_apply]
  simp [LieAlgebra.WittType.groupMul_e_e, smul_smul, mul_comm]

/-- Evaluation `unitBasisMul v hv hspan (genElem a v) (genElem b v) = genElem (a + b) v`. -/
theorem unitBasisMul_genElem_self (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u)
    (a b : A) :
    unitBasisMul (pair := pair) v hv hspan (genElem a v) (genElem b v) = genElem (a + b) v := by
  simp

/-- Uniqueness of `unitBasisMul`: any `F`-bilinear map satisfying
`mul (genElem a v) (genElem b v) = genElem (a + b) v` for all `a, b : A` equals
`unitBasisMul v hv hspan`. -/
theorem eq_unitBasisMul_of_genElem_self (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u)
    {mul : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair}
    (hmul : ∀ a b : A, mul (genElem a v) (genElem b v) = genElem (a + b) v) :
    mul = unitBasisMul v hv hspan := by
  refine bilinear_ext_genElem fun a b u w ↦ ?_
  have hu : u = coordOfSpan v hv hspan u • v := (coordOfSpan_smul_self v hv hspan u).symm
  have hw : w = coordOfSpan v hv hspan w • v := (coordOfSpan_smul_self v hv hspan w).symm
  calc mul (genElem a u) (genElem b w)
      = mul (coordOfSpan v hv hspan u • genElem a v)
          (coordOfSpan v hv hspan w • genElem b v) := by
        rw [← genElem_smul, ← genElem_smul, ← hu, ← hw]
    _ = (coordOfSpan v hv hspan u * coordOfSpan v hv hspan w) •
          mul (genElem a v) (genElem b v) := by
        simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    _ = (coordOfSpan v hv hspan u * coordOfSpan v hv hspan w) • genElem (a + b) v := by
        rw [hmul a b]
    _ = unitBasisMul v hv hspan (genElem a u) (genElem b w) := by
        rw [unitBasisMul_genElem_genElem]

/-- Left identity `genElem 0 v` for `unitBasisMul v hv hspan`. -/
@[simp, grind =]
theorem unitBasisMul_genElem_zero_left (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) (x : LieAlgebra.GenWitt pair) :
    unitBasisMul (pair := pair) v hv hspan (genElem (0 : A) v) x = x := by
  rw [unitBasisMul_def, LieAlgebra.conjMul_apply]
  have he0 : ((wittTypeEquivOfBasisVec pair v hv hspan).symm).symm (genElem (0 : A) v) =
      LieAlgebra.WittType.e (0 : A) := by simp
  rw [he0, LieAlgebra.WittType.groupMul_e_zero_left]
  exact (wittTypeEquivOfBasisVec pair v hv hspan).symm_apply_apply x

/-- Right identity `genElem 0 v` for `unitBasisMul v hv hspan`. -/
@[simp, grind =]
theorem unitBasisMul_genElem_zero_right (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) (x : LieAlgebra.GenWitt pair) :
    unitBasisMul (pair := pair) v hv hspan x (genElem (0 : A) v) = x := by
  rw [unitBasisMul_def, LieAlgebra.conjMul_apply]
  have he0 : ((wittTypeEquivOfBasisVec pair v hv hspan).symm).symm (genElem (0 : A) v) =
      LieAlgebra.WittType.e (0 : A) := by simp
  rw [he0, LieAlgebra.WittType.groupMul_e_zero_right]
  exact (wittTypeEquivOfBasisVec pair v hv hspan).symm_apply_apply x

end UnitBasisMul

section Classification
variable {F A V : Type*} [Field F] [CharZero F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- **Theorem A(ii) (rank-1 classification for a chosen spanning vector)**: when `char F = 0`,
`pair` is non-degenerate, and `v : V` is a nonzero spanning vector of `V`, a bilinear product `mul`
on `LieAlgebra.GenWitt pair` is a transposed Poisson multiplication if and only if it is a
mutation of `unitBasisMul v hv hspan`. -/
theorem isTransposedPoissonMul_iff_exists_mutationMul_of_span (hpnd : IsNondegenerate pair)
    (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u)
    {mul : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair} :
    LieAlgebra.IsTransposedPoissonMul mul ↔
      ∃ w : LieAlgebra.GenWitt pair, mul = LieAlgebra.mutationMul (unitBasisMul v hv hspan) w := by
  let e := wittTypeEquivOfBasisVec pair v hv hspan
  have hf : Function.Injective (evalVec pair v) := evalVec_injective_of_span hpnd hspan
  rw [← LieAlgebra.isTransposedPoissonMul_conjMul_iff e,
    Papers.arxiv_2302_00403.WittType.isTransposedPoissonMul_iff_exists_mutationMul hf]
  constructor
  · rintro ⟨w', hw'⟩
    refine ⟨e.symm w', ?_⟩
    have hconj := congrArg (LieAlgebra.conjMul e.symm) hw'
    rw [LieAlgebra.conjMul_symm_conjMul, LieAlgebra.conjMul_mutationMul] at hconj
    exact hconj
  · rintro ⟨w, rfl⟩
    refine ⟨e w, ?_⟩
    rw [unitBasisMul_def, LieAlgebra.conjMul_mutationMul, LieAlgebra.conjMul_conjMul_symm]

/-- **Theorem A(ii) (rank-1 classification of nontrivial transposed Poisson algebra structures)**:
when `char F = 0`, `A` is nontrivial, `pair` is non-degenerate, and `v : V` is a nonzero spanning
vector of `V`, `mul` defines a nontrivial transposed Poisson algebra structure on
`LieAlgebra.GenWitt pair` iff `mul` is a mutation of `unitBasisMul v hv hspan` by some nonzero
`w : LieAlgebra.GenWitt pair`. -/
theorem isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul_of_span [Nontrivial A]
    (hpnd : IsNondegenerate pair) (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u)
    {mul : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair} :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔
      ∃ w : LieAlgebra.GenWitt pair, w ≠ 0 ∧
        mul = LieAlgebra.mutationMul (unitBasisMul v hv hspan) w := by
  rw [Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian,
    isTransposedPoissonMul_iff_exists_mutationMul_of_span hpnd v hv hspan]
  constructor
  · rintro ⟨hmul0, _, w, rfl⟩
    exact ⟨w, fun hw0 ↦ hmul0 (by subst hw0; simp), rfl⟩
  · rintro ⟨w, hw0, rfl⟩
    refine ⟨fun h0 ↦ hw0 ?_, not_isLieAbelian hpnd, w, rfl⟩
    simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (genElem (0 : A) v)) (genElem (0 : A) v)

/-- **Theorem A(ii) (rank-1 form using `Module.rank F V = 1`)**: when `Module.rank F V = 1`,
`char F = 0`, and `pair` is non-degenerate, there exists a nonzero spanning vector `v : V` such
that the transposed Poisson algebra structures on `LieAlgebra.GenWitt pair` are precisely
mutations of `unitBasisMul v hv hspan`. -/
theorem isTransposedPoissonMul_of_rank_eq_one (hrank : Module.rank F V = 1)
    (hpnd : IsNondegenerate pair) :
    ∃ (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u),
      ∀ mul : LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair →ₗ[F] LieAlgebra.GenWitt pair,
        LieAlgebra.IsTransposedPoissonMul mul ↔
          ∃ w : LieAlgebra.GenWitt pair,
            mul = LieAlgebra.mutationMul (unitBasisMul v hv hspan) w := by
  obtain ⟨v, hv, hspan⟩ := rank_eq_one_iff.mp hrank
  exact ⟨v, hv, hspan,
    fun _ ↦ isTransposedPoissonMul_iff_exists_mutationMul_of_span hpnd v hv hspan⟩

end Classification

/-! ### 6. Concrete Intended-Domain Non-Vacuity Witnesses -/

section SanityChecks

/-- `stdDotPair` is non-degenerate on `(ℤ × ℤ, Fin 2 → ℚ)` (`1`-to-`1` recall of
`LieAlgebra.GenWitt.isNondegenerate_stdDotPair`). -/
theorem isNondegenerate_stdDotPair : IsNondegenerate stdDotPair :=
  LieAlgebra.GenWitt.isNondegenerate_stdDotPair

/-- Non-vacuity witness (`dim V > 1`): `LieAlgebra.GenWitt stdDotPair` is non-abelian (`1`-to-`1`
recall of `LieAlgebra.GenWitt.not_isLieAbelian_stdDotPair`). -/
theorem not_isLieAbelian_stdDotPair : ¬IsLieAbelian (LieAlgebra.GenWitt stdDotPair) :=
  LieAlgebra.GenWitt.not_isLieAbelian_stdDotPair

private lemma one_lt_rank_fin2_rat : 1 < Module.rank ℚ (Fin 2 → ℚ) := by
  rw [rank_fin_fun]; norm_num

/-- Non-vacuity witness (`dim V > 1`):
`Δ(LieAlgebra.GenWitt stdDotPair) = span {LinearMap.id}`. -/
theorem deltaDerivationSubmodule_stdDotPair :
    LieAlgebra.deltaDerivationSubmodule ℚ (LieAlgebra.GenWitt stdDotPair) ((2 : ℚ)⁻¹) =
      Submodule.span ℚ
        {(LinearMap.id : LieAlgebra.GenWitt stdDotPair →ₗ[ℚ] LieAlgebra.GenWitt stdDotPair)} :=
  deltaDerivationSubmodule_eq_span_id_of_one_lt_rank one_lt_rank_fin2_rat
    isNondegenerate_stdDotPair

/-- Non-vacuity witness (`dim V > 1`): every transposed Poisson multiplication on
`LieAlgebra.GenWitt stdDotPair` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_stdDotPair
    (mul : LieAlgebra.GenWitt stdDotPair →ₗ[ℚ] LieAlgebra.GenWitt stdDotPair →ₗ[ℚ]
      LieAlgebra.GenWitt stdDotPair)
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  eq_zero_of_isTransposedPoissonMul_of_one_lt_rank one_lt_rank_fin2_rat
    isNondegenerate_stdDotPair hmul

/-- Non-vacuity witness (`dim V > 1`): `LieAlgebra.GenWitt stdDotPair` admits no nontrivial
transposed Poisson algebra structure. -/
theorem not_exists_isTransposedPoissonAlgebra_stdDotPair :
    ¬∃ mul : LieAlgebra.GenWitt stdDotPair →ₗ[ℚ] LieAlgebra.GenWitt stdDotPair →ₗ[ℚ]
        LieAlgebra.GenWitt stdDotPair,
      LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_exists_isTransposedPoissonAlgebra_of_one_lt_rank one_lt_rank_fin2_rat
    isNondegenerate_stdDotPair

/-- `stdMulPair` is non-degenerate on `(ℤ, ℚ)` (`1`-to-`1` recall of
`LieAlgebra.GenWitt.isNondegenerate_stdMulPair`). -/
theorem isNondegenerate_stdMulPair : IsNondegenerate stdMulPair :=
  LieAlgebra.GenWitt.isNondegenerate_stdMulPair

/-- Non-vacuity witness (`dim V = 1`): `LieAlgebra.GenWitt stdMulPair` is non-abelian (`1`-to-`1`
recall of `LieAlgebra.GenWitt.not_isLieAbelian_stdMulPair`). -/
theorem not_isLieAbelian_stdMulPair : ¬IsLieAbelian (LieAlgebra.GenWitt stdMulPair) :=
  LieAlgebra.GenWitt.not_isLieAbelian_stdMulPair

/-- Standard unit-basis product on the rank-1 generalized Witt algebra
`LieAlgebra.GenWitt stdMulPair`. -/
noncomputable def stdUnitMul :
    LieAlgebra.GenWitt stdMulPair →ₗ[ℚ] LieAlgebra.GenWitt stdMulPair →ₗ[ℚ]
      LieAlgebra.GenWitt stdMulPair :=
  unitBasisMul (1 : ℚ) one_ne_zero (fun u ↦ ⟨u, by simp⟩)

/-- Definitional unfolding of `stdUnitMul`. -/
theorem stdUnitMul_def :
    stdUnitMul = unitBasisMul (pair := stdMulPair) (1 : ℚ) one_ne_zero (fun u ↦ ⟨u, by simp⟩) := by
  rw [stdUnitMul]

/-- Non-vacuity witness (`dim V = 1`): `stdUnitMul` defines a genuine nonzero transposed Poisson
algebra structure on `LieAlgebra.GenWitt stdMulPair`. -/
theorem isTransposedPoissonAlgebra_stdUnitMul :
    LieAlgebra.IsTransposedPoissonAlgebra stdUnitMul := by
  refine (isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul_of_span
    isNondegenerate_stdMulPair (1 : ℚ) one_ne_zero (fun u ↦ ⟨u, by simp⟩)).mpr ?_
  refine ⟨genElem (0 : ℤ) (1 : ℚ), genElem_ne_zero one_ne_zero, ?_⟩
  ext x y
  rw [stdUnitMul_def]
  simp

/-- Non-vacuity witness (`dim V = 1`): mutating `stdUnitMul` by `genElem (1 : ℤ) (1 : ℚ)` yields
a second nonzero transposed Poisson algebra structure on `LieAlgebra.GenWitt stdMulPair`. -/
theorem isTransposedPoissonAlgebra_mutation_stdUnitMul :
    LieAlgebra.IsTransposedPoissonAlgebra
      (LieAlgebra.mutationMul stdUnitMul (genElem (1 : ℤ) (1 : ℚ))) :=
  (isTransposedPoissonAlgebra_iff_exists_ne_zero_mutationMul_of_span
    isNondegenerate_stdMulPair (1 : ℚ) one_ne_zero (fun u ↦ ⟨u, by simp⟩)).mpr
    ⟨genElem (1 : ℤ) (1 : ℚ), genElem_ne_zero one_ne_zero, rfl⟩

end SanityChecks

end GenWitt

end Papers.arxiv_2302_00403
