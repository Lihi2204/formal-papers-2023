module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henan Wu, Wenting Zhang, "Transposed
   Poisson Structures on the planar Galilean conformal algebra", arXiv:2310.03282,
   https://arxiv.org/abs/2310.03282v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2310_03282.HalfDerivations

/-!
# Triviality of Transposed Poisson Structures on the Planar Galilean Conformal Algebra

Triviality of all transposed Poisson structures on the planar Galilean conformal algebra
`PlanarGalileanConformal K` over any field `K` of characteristic zero and over $\mathbb{C}$,
together with equivalent formulations via `LieAlgebra.IsTransposedPoissonMul`,
`LieAlgebra.IsTransposedPoissonAlgebra`, and `LinearMap.IsTransposedPoissonBracket`, as well as
non-vacuity witnesses on `PlanarGalileanConformal ℂ`.

## Main declarations

* `Papers.arxiv_2310_03282.eq_zero_of_isTransposedPoissonMul`: every
  `LieAlgebra.IsTransposedPoissonMul` on `PlanarGalileanConformal K` vanishes identically.
* `Papers.arxiv_2310_03282.isTransposedPoissonMul_iff`: characterization
  `LieAlgebra.IsTransposedPoissonMul mul ↔ mul = 0`.
* `Papers.arxiv_2310_03282.not_isTransposedPoissonAlgebra`: absence of nontrivial transposed
  Poisson algebra structures on `PlanarGalileanConformal K`.
* `Papers.arxiv_2310_03282.mul_eq_zero_of_isTransposedPoissonBracket`,
  `Papers.arxiv_2310_03282.not_exists_mul_ne_zero_of_isTransposedPoissonBracket`: vanishing of
  multiplication on any `NonUnitalCommRing` `K`-algebra equipped with a
  `LinearMap.IsTransposedPoissonBracket` Lie-isomorphic to `PlanarGalileanConformal K`.
* `Papers.arxiv_2310_03282.exists_eq_smul_id_of_isDeltaDerivation_inv_two_complex`,
  `Papers.arxiv_2310_03282.eq_zero_of_isTransposedPoissonMul_complex`,
  `Papers.arxiv_2310_03282.not_isTransposedPoissonAlgebra_complex`: complex-field specializations
  over $\mathbb{C}$.
* `Papers.arxiv_2310_03282.nonvacuity_planarGalileanConformal_complex`: simultaneous non-vacuity
  and intended-domain witness on `PlanarGalileanConformal ℂ`.

## Source correspondence

From Section 3 of `planar.tex` (`arXiv:2310.03282v1`):
* Summary of Section 3 (triviality of transposed Poisson structures on $\mathcal{W}$):
  `Papers.arxiv_2310_03282.eq_zero_of_isTransposedPoissonMul`,
  `Papers.arxiv_2310_03282.isTransposedPoissonMul_iff`,
  `Papers.arxiv_2310_03282.not_isTransposedPoissonAlgebra`,
  `Papers.arxiv_2310_03282.mul_eq_zero_of_isTransposedPoissonBracket`,
  `Papers.arxiv_2310_03282.not_exists_mul_ne_zero_of_isTransposedPoissonBracket`,
  `Papers.arxiv_2310_03282.exists_eq_smul_id_of_isDeltaDerivation_inv_two_complex`,
  `Papers.arxiv_2310_03282.eq_zero_of_isTransposedPoissonMul_complex`,
  `Papers.arxiv_2310_03282.not_isTransposedPoissonAlgebra_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03282

/-! ### Triviality over characteristic-zero fields -/

/-- Every transposed Poisson multiplication on `PlanarGalileanConformal K` over a field `K` of
characteristic zero vanishes identically. -/
theorem eq_zero_of_isTransposedPoissonMul
    {K : Type*} [Field K] [CharZero K]
    (mul : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K →ₗ[K]
      PlanarGalileanConformal K)
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    mul = 0 :=
  hmul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id
    (by norm_num) (exists_lie_ne_zero K)
    (fun _ hφ ↦ exists_eq_smul_id_of_isDeltaDerivation_inv_two hφ)

/-- A bilinear multiplication on `PlanarGalileanConformal K` over a field `K` of characteristic
zero defines a transposed Poisson structure if and only if it is identically zero. -/
theorem isTransposedPoissonMul_iff
    {K : Type*} [Field K] [CharZero K]
    (mul : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K →ₗ[K]
      PlanarGalileanConformal K) :
    LieAlgebra.IsTransposedPoissonMul mul ↔ mul = 0 :=
  ⟨eq_zero_of_isTransposedPoissonMul mul, fun h ↦ h ▸ LieAlgebra.isTransposedPoissonMul_zero⟩

/-- `PlanarGalileanConformal K` over a field `K` of characteristic zero admits no nontrivial
transposed Poisson algebra structure. -/
theorem not_isTransposedPoissonAlgebra
    {K : Type*} [Field K] [CharZero K]
    (mul : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K →ₗ[K]
      PlanarGalileanConformal K) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  LieAlgebra.not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id
    (by norm_num) (fun _ hφ ↦ exists_eq_smul_id_of_isDeltaDerivation_inv_two hφ) mul

/-! ### Carrier-independent transposed Poisson bracket formulation -/

/-- On any `NonUnitalCommRing` `K`-algebra `A` with a `LinearMap.IsTransposedPoissonBracket` `B`
isomorphic as a Lie algebra to `PlanarGalileanConformal K`, multiplication vanishes
identically. -/
theorem mul_eq_zero_of_isTransposedPoissonBracket
    {K : Type*} [Field K] [CharZero K]
    {A : Type*} [NonUnitalCommRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (B : A →ₗ[K] A →ₗ[K] A) (hB : B.IsTransposedPoissonBracket)
    (e : PlanarGalileanConformal K ≃ₗ[K] A)
    (hlie : ∀ u v : PlanarGalileanConformal K, e ⁅u, v⁆ = B (e u) (e v)) :
    ∀ x y : A, x * y = 0 := by
  let mulW : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K →ₗ[K]
      PlanarGalileanConformal K :=
    LinearMap.mk₂ K (fun u v ↦ e.symm (e u * e v))
      (fun u₁ u₂ v ↦ by rw [map_add, right_distrib, map_add])
      (fun r u v ↦ by rw [map_smul, smul_mul_assoc, map_smul])
      (fun u v₁ v₂ ↦ by rw [map_add, left_distrib, map_add])
      (fun r u v ↦ by rw [map_smul, mul_smul_comm, map_smul])
  have hmulW : LieAlgebra.IsTransposedPoissonMul mulW := by
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
    · change e.symm (e u * e v) = e.symm (e v * e u)
      rw [mul_comm]
    · change e.symm (e (e.symm (e u * e v)) * e w) = e.symm (e u * e (e.symm (e v * e w)))
      rw [e.apply_symm_apply, e.apply_symm_apply, mul_assoc]
    · apply e.injective
      rw [map_nsmul, map_add, hlie, hlie]
      change (2 : ℕ) • (e (e.symm (e w * e ⁅u, v⁆))) =
        B (e (e.symm (e w * e u))) (e v) + B (e u) (e (e.symm (e w * e v)))
      rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, hlie u v]
      exact hB.transposedLeibniz (e u) (e v) (e w)
  have h0 : mulW = 0 := eq_zero_of_isTransposedPoissonMul mulW hmulW
  intro x y
  calc x * y = e (e.symm x) * e (e.symm y) := by rw [e.apply_symm_apply, e.apply_symm_apply]
    _ = e (mulW (e.symm x) (e.symm y)) := (e.apply_symm_apply _).symm
    _ = e 0 := by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
    _ = 0 := map_zero e

/-- No `NonUnitalCommRing` `K`-algebra endowed with a `LinearMap.IsTransposedPoissonBracket`
Lie-isomorphic to `PlanarGalileanConformal K` has a nonzero product. -/
theorem not_exists_mul_ne_zero_of_isTransposedPoissonBracket
    {K : Type*} [Field K] [CharZero K]
    {A : Type*} [NonUnitalCommRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (B : A →ₗ[K] A →ₗ[K] A) (hB : B.IsTransposedPoissonBracket)
    (e : PlanarGalileanConformal K ≃ₗ[K] A)
    (hlie : ∀ u v : PlanarGalileanConformal K, e ⁅u, v⁆ = B (e u) (e v)) :
    ¬ ∃ x y : A, x * y ≠ 0 := by
  rintro ⟨x, y, hxy⟩
  exact hxy (mul_eq_zero_of_isTransposedPoissonBracket B hB e hlie x y)

/-! ### Complex-field specializations and non-vacuity witness -/

/-- Every $\frac{1}{2}$-derivation of the complex planar Galilean conformal algebra
`PlanarGalileanConformal ℂ` is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_of_isDeltaDerivation_inv_two_complex
    (D : PlanarGalileanConformal ℂ →ₗ[ℂ] PlanarGalileanConformal ℂ)
    (hD : LieAlgebra.IsDeltaDerivation ((2 : ℂ)⁻¹) D) :
    ∃ c : ℂ, D = c • LinearMap.id :=
  exists_eq_smul_id_of_isDeltaDerivation_inv_two hD

/-- Every transposed Poisson multiplication on `PlanarGalileanConformal ℂ` is identically zero. -/
theorem eq_zero_of_isTransposedPoissonMul_complex
    (mul : PlanarGalileanConformal ℂ →ₗ[ℂ] PlanarGalileanConformal ℂ →ₗ[ℂ]
      PlanarGalileanConformal ℂ)
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    mul = 0 :=
  eq_zero_of_isTransposedPoissonMul mul hmul

/-- `PlanarGalileanConformal ℂ` admits no nontrivial transposed Poisson algebra structure. -/
theorem not_isTransposedPoissonAlgebra_complex
    (mul : PlanarGalileanConformal ℂ →ₗ[ℂ] PlanarGalileanConformal ℂ →ₗ[ℂ]
      PlanarGalileanConformal ℂ) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_isTransposedPoissonAlgebra mul

/-- Non-vacuity and intended-domain witness for `PlanarGalileanConformal ℂ`: it is non-abelian,
infinite-dimensional (`LinearIndependent ℂ (fun m : ℤ ↦ genL ℂ m)`), admits `LinearMap.id` as a
nonzero $\frac{1}{2}$-derivation, and admits `0` as a transposed Poisson multiplication. -/
theorem nonvacuity_planarGalileanConformal_complex :
    (∃ x y : PlanarGalileanConformal ℂ, ⁅x, y⁆ ≠ 0) ∧
      LinearIndependent ℂ (fun m : ℤ ↦ genL ℂ m) ∧
      LieAlgebra.IsDeltaDerivation ((2 : ℂ)⁻¹)
        (LinearMap.id : Module.End ℂ (PlanarGalileanConformal ℂ)) ∧
      (LinearMap.id : Module.End ℂ (PlanarGalileanConformal ℂ)) ≠ 0 ∧
      LieAlgebra.IsTransposedPoissonMul
        (0 : PlanarGalileanConformal ℂ →ₗ[ℂ] PlanarGalileanConformal ℂ →ₗ[ℂ]
          PlanarGalileanConformal ℂ) := by
  refine ⟨exists_lie_ne_zero ℂ, ?_, ?_, ?_, LieAlgebra.isTransposedPoissonMul_zero⟩
  · exact (linearIndependent_basisGen ℂ).comp
      (fun m : ℤ ↦ (GeneratorKind.L, m)) (fun m n h ↦ (Prod.ext_iff.mp h).2)
  · simpa using LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one
      (L := PlanarGalileanConformal ℂ) (mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)) (1 : ℂ)
  · intro h
    exact genL_ne_zero ℂ 0 (LinearMap.congr_fun h (genL ℂ 0))

end Papers.arxiv_2310_03282
