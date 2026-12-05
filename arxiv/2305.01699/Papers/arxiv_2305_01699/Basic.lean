module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, "On the Growth of Lebesgue
   Constants for Degree One Fekete Points in terms of the Dimension", arXiv:2305.01699,
   https://arxiv.org/abs/2305.01699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Degree-One Vandermonde Determinants, Lagrange Polynomials, Fekete Points, and Fejér Sets

This module defines the foundational objects of degree-one multivariate polynomial interpolation on
`EuclideanSpace 𝕜 (Fin d)` (`𝕜 = ℝ` or `ℂ`) from the introduction of Len Bos, *"On the Growth of
Lebesgue Constants for Degree One Fekete Points in terms of the Dimension"* (`arXiv:2305.01699`):

## Main declarations

* `augVec`: the augmented coordinate vector `(1, x_0, ..., x_{d-1}) : Fin (d + 1) → 𝕜`.
* `vdmMatrix` and `vdmDet`: the degree-one Vandermonde matrix `[1, x_i]` and its determinant.
* `lagrangePoly`: the degree-one fundamental Lagrange polynomials `ℓ_i(x)` satisfying
  `ℓ_i(X_j) = δ_{ij}` and `∑ i, ℓ_i(x) = 1`.
* `lebesgueFunction` and `lebesgueConstant`: the Lebesgue function `Λ_1(x; X) = ∑ i, ‖ℓ_i(x)‖`
  and the Lebesgue constant `Λ_1(X; K) = sup_{x ∈ K} Λ_1(x; X)`.
* `IsFeketeSet` and `IsFejerSet`: degree-one Fekete and Fejér point sets in `K`.
* `IsFejerSet.isFeketeSet`: every Fejér set is a Fekete set (Bos 1983).
* `IsFejerSet.lebesgueConstant_le_sqrt`: every Fejér set satisfies `Λ_1(X; K) ≤ √(d + 1)`.
* `sum_sq_norm_lagrangePoly_of_mul_conjTranspose`: exact Fejér identity
  `∑ i, ‖ℓ_i(x)‖ ^ 2 = (1 + ‖x‖ ^ 2) / (d + 1)` whenever `V(X) * V(X)ᴴ = (d + 1) • 1`.

## Source correspondence

`Degree1.tex`:
* Introduction (`Degree1.tex:159-202`): `augVec`, `vdmMatrix`, `vdmDet`, `lagrangePoly`,
  `lebesgueFunction`, `lebesgueConstant`, `IsFeketeSet` (Definition 1, `Degree1.tex:181-183`),
  `IsFejerSet` (Definition 2, `Degree1.tex:185-187`), `IsFejerSet.isFeketeSet` (`Degree1.tex:189`),
  and `IsFejerSet.lebesgueConstant_le_sqrt` (`Degree1.tex:369, 492, 592`).
-/

@[expose] public section

namespace Papers.arxiv_2305_01699

open Finset Matrix
open scoped BigOperators InnerProductSpace

section AugmentedVector

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- The augmented degree-one monomial evaluation vector `(1, x_0, ..., x_{d-1})` at
`x : EuclideanSpace 𝕜 (Fin d)`. -/
def augVec (x : EuclideanSpace 𝕜 (Fin d)) : Fin (d + 1) → 𝕜 :=
  Fin.cases 1 (fun i ↦ x i)

/-- Definitional unfolding of `augVec`. -/
theorem augVec_def (x : EuclideanSpace 𝕜 (Fin d)) :
    augVec x = Fin.cases 1 (fun i ↦ x i) := rfl

/-- The `0`-th coordinate of `augVec x` is `1`. -/
@[simp]
theorem augVec_zero (x : EuclideanSpace 𝕜 (Fin d)) : augVec x 0 = 1 := rfl

/-- The `(i.succ)`-th coordinate of `augVec x` is `x i`. -/
@[simp]
theorem augVec_succ (x : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) : augVec x i.succ = x i := rfl

/-- The squared Euclidean norm of `augVec x` equals `1 + ‖x‖ ^ 2`. -/
theorem sum_sq_norm_augVec (x : EuclideanSpace 𝕜 (Fin d)) :
    ∑ j : Fin (d + 1), ‖augVec x j‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [Fin.sum_univ_succ, augVec_zero, norm_one]
  simp only [one_pow, augVec_succ, PiLp.norm_sq_eq_of_L2, RCLike.norm_sq_eq_def]

end AugmentedVector

section Vandermonde

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- The degree-one Vandermonde matrix `[1, X_i]` for `d + 1` points
`X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)`. -/
def vdmMatrix (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) 𝕜 :=
  Matrix.of fun i j ↦ augVec (X i) j

/-- Definitional unfolding of `vdmMatrix`. -/
theorem vdmMatrix_def (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) :
    vdmMatrix X = Matrix.of fun i j ↦ augVec (X i) j := rfl

/-- Entry evaluation of `vdmMatrix`. -/
@[simp]
theorem vdmMatrix_apply (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) (i j : Fin (d + 1)) :
    vdmMatrix X i j = augVec (X i) j := rfl

/-- The degree-one Vandermonde determinant `det [1, X_i]`. -/
def vdmDet (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) : 𝕜 :=
  (vdmMatrix X).det

/-- Definitional unfolding of `vdmDet`. -/
theorem vdmDet_def (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) :
    vdmDet X = (vdmMatrix X).det := rfl

/-- If the points `X` are not pairwise distinct, then `vdmDet X = 0`. -/
theorem vdmDet_eq_zero_of_not_injective {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hinj : ¬ Function.Injective X) : vdmDet X = 0 := by
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  rw [vdmDet_def]
  refine Matrix.det_zero_of_row_eq hne ?_
  ext k
  simp [hij]

/-- Non-vanishing of `vdmDet X` implies the `d + 1` points `X` are pairwise distinct. -/
theorem injective_of_vdmDet_ne_zero {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hX : vdmDet X ≠ 0) : Function.Injective X := by
  by_contra hinj
  exact hX (vdmDet_eq_zero_of_not_injective hinj)

end Vandermonde

section LagrangePolynomials

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- The `i`-th degree-one fundamental Lagrange polynomial associated with
`X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)`, defined by `[ℓ_0(x), ..., ℓ_d(x)] = [1, xᵀ] V(X)⁻¹`.
-/
noncomputable def lagrangePoly (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) (i : Fin (d + 1))
    (x : EuclideanSpace 𝕜 (Fin d)) : 𝕜 :=
  ∑ k : Fin (d + 1), augVec x k * (vdmMatrix X)⁻¹ k i

/-- Definitional unfolding of `lagrangePoly`. -/
theorem lagrangePoly_def (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) (i : Fin (d + 1))
    (x : EuclideanSpace 𝕜 (Fin d)) :
    lagrangePoly X i x = ∑ k : Fin (d + 1), augVec x k * (vdmMatrix X)⁻¹ k i := rfl

/-- Kronecker delta property `ℓ_i(X_j) = δ_{ij}` when `vdmDet X ≠ 0`. -/
@[simp]
theorem lagrangePoly_apply_node {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hX : vdmDet X ≠ 0) (i j : Fin (d + 1)) :
    lagrangePoly X i (X j) = if j = i then 1 else 0 := by
  have hmul : vdmMatrix X * (vdmMatrix X)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hX)
  have hentry := congrFun (congrFun hmul j) i
  simpa [lagrangePoly_def, Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Partition of unity `∑ i, ℓ_i(x) = 1` when `vdmDet X ≠ 0`. -/
theorem sum_lagrangePoly {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hX : vdmDet X ≠ 0) (x : EuclideanSpace 𝕜 (Fin d)) :
    ∑ i : Fin (d + 1), lagrangePoly X i x = 1 := by
  have hinv : (vdmMatrix X)⁻¹ * vdmMatrix X = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hX)
  have hcol : ∀ k : Fin (d + 1),
      ∑ i : Fin (d + 1), (vdmMatrix X)⁻¹ k i = if k = 0 then 1 else 0 := by
    intro k
    have h0 := congrFun (congrFun hinv k) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h0
  calc
    ∑ i : Fin (d + 1), lagrangePoly X i x
        = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), augVec x k * (vdmMatrix X)⁻¹ k i := rfl
    _ = ∑ k : Fin (d + 1), augVec x k * ∑ i : Fin (d + 1), (vdmMatrix X)⁻¹ k i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ k : Fin (d + 1), augVec x k * (if k = 0 then 1 else 0) := by
        simp_rw [hcol]
    _ = augVec x 0 := by simp
    _ = 1 := augVec_zero x

/-- Affine reproduction `∑ i, ℓ_i(x) • X_i = x` when `vdmDet X ≠ 0`. -/
theorem sum_lagrangePoly_smul_node {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hX : vdmDet X ≠ 0) (x : EuclideanSpace 𝕜 (Fin d)) :
    ∑ i : Fin (d + 1), lagrangePoly X i x • X i = x := by
  have hinv : (vdmMatrix X)⁻¹ * vdmMatrix X = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hX)
  ext r
  have hcol : ∀ k : Fin (d + 1),
      ∑ i : Fin (d + 1), (vdmMatrix X)⁻¹ k i * X i r = if k = r.succ then 1 else 0 := by
    intro k
    have hr := congrFun (congrFun hinv k) r.succ
    simpa [Matrix.mul_apply, Matrix.one_apply] using hr
  have hcoord : (∑ i : Fin (d + 1), lagrangePoly X i x • X i) r =
      ∑ i : Fin (d + 1), lagrangePoly X i x * X i r := by
    simp [smul_eq_mul]
  rw [hcoord]
  calc
    ∑ i : Fin (d + 1), lagrangePoly X i x * X i r
        = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
            augVec x k * ((vdmMatrix X)⁻¹ k i * X i r) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lagrangePoly_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin (d + 1), augVec x k *
          ∑ i : Fin (d + 1), (vdmMatrix X)⁻¹ k i * X i r := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ = augVec x r.succ := by simp [hcol]
    _ = x r := augVec_succ x r

/-- Characterization of the inverse Vandermonde matrix when `V(X) * V(X)ᴴ = (d + 1) • 1`:
`V(X)⁻¹ = ((d + 1 : 𝕜)⁻¹) • V(X)ᴴ`. -/
theorem vdmMatrix_inv_of_mul_conjTranspose {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hU : vdmMatrix X * (vdmMatrix X)ᴴ = ((d + 1 : ℕ) : 𝕜) • (1 : Matrix _ _ 𝕜)) :
    (vdmMatrix X)⁻¹ = (((d + 1 : ℕ) : 𝕜)⁻¹) • (vdmMatrix X)ᴴ := by
  have hd : ((d + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, hU, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Explicit formula for `lagrangePoly` when `V(X) * V(X)ᴴ = (d + 1) • 1`. -/
theorem lagrangePoly_of_mul_conjTranspose {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hU : vdmMatrix X * (vdmMatrix X)ᴴ = ((d + 1 : ℕ) : 𝕜) • (1 : Matrix _ _ 𝕜))
    (i : Fin (d + 1)) (x : EuclideanSpace 𝕜 (Fin d)) :
    lagrangePoly X i x =
      (((d + 1 : ℕ) : 𝕜)⁻¹) * ∑ k : Fin (d + 1), augVec x k * star (vdmMatrix X i k) := by
  rw [lagrangePoly_def, vdmMatrix_inv_of_mul_conjTranspose hU, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  ring

/-- Universal Fejér sum-of-squares identity when `V(X) * V(X)ᴴ = (d + 1) • 1`:
`∑ i, ‖ℓ_i(x)‖ ^ 2 = (1 + ‖x‖ ^ 2) / (d + 1)` for every `x : EuclideanSpace 𝕜 (Fin d)`. -/
theorem sum_sq_norm_lagrangePoly_of_mul_conjTranspose
    {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hU : vdmMatrix X * (vdmMatrix X)ᴴ = ((d + 1 : ℕ) : 𝕜) • (1 : Matrix _ _ 𝕜))
    (x : EuclideanSpace 𝕜 (Fin d)) :
    ∑ i : Fin (d + 1), ‖lagrangePoly X i x‖ ^ 2 = (1 + ‖x‖ ^ 2) / ((d + 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hd_ne : ((d + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have h_orth : (vdmMatrix X)ᴴ * vdmMatrix X = ((d + 1 : ℕ) : 𝕜) • (1 : Matrix _ _ 𝕜) := by
    have hleft : vdmMatrix X * ((((d + 1 : ℕ) : 𝕜)⁻¹) • (vdmMatrix X)ᴴ) = 1 := by
      rw [Matrix.mul_smul, hU, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
    have hright := mul_eq_one_comm.mp hleft
    rw [Matrix.smul_mul] at hright
    calc
      (vdmMatrix X)ᴴ * vdmMatrix X
          = ((d + 1 : ℕ) : 𝕜) • ((((d + 1 : ℕ) : 𝕜)⁻¹) • ((vdmMatrix X)ᴴ * vdmMatrix X)) := by
            rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
      _ = ((d + 1 : ℕ) : 𝕜) • (1 : Matrix _ _ 𝕜) := by rw [hright]
  have hnorm_inv : (((d + 1 : ℕ) : 𝕜)⁻¹) * star (((d + 1 : ℕ) : 𝕜)⁻¹) =
      RCLike.ofReal ((((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hcast : ((d + 1 : ℕ) : 𝕜) = RCLike.ofReal ((d + 1 : ℕ) : ℝ) := by simp
    rw [hcast, ← RCLike.ofReal_inv, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
    congr 1
    ring
  have hcomplex :
      (∑ i : Fin (d + 1), RCLike.ofReal (K := 𝕜) (‖lagrangePoly X i x‖ ^ 2)) =
        RCLike.ofReal ((1 + ‖x‖ ^ 2) / ((d + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ i : Fin (d + 1),
        RCLike.ofReal (K := 𝕜) (‖lagrangePoly X i x‖ ^ 2) =
          lagrangePoly X i x * star (lagrangePoly X i x) := fun i ↦ by
      rw [RCLike.ofReal_pow, RCLike.star_def, RCLike.mul_conj]
    simp_rw [hterm, lagrangePoly_of_mul_conjTranspose hU]
    calc
      ∑ i : Fin (d + 1),
          ((((d + 1 : ℕ) : 𝕜)⁻¹) * ∑ k, augVec x k * star (vdmMatrix X i k)) *
            star ((((d + 1 : ℕ) : 𝕜)⁻¹) * ∑ l, augVec x l * star (vdmMatrix X i l))
          = ((((d + 1 : ℕ) : 𝕜)⁻¹) * star (((d + 1 : ℕ) : 𝕜)⁻¹)) *
              ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
                augVec x k * star (augVec x l) * ((vdmMatrix X)ᴴ k i * vdmMatrix X i l) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [star_mul, star_sum, star_star, Matrix.conjTranspose_apply,
              mul_comm (vdmMatrix X i _)]
            have hprod :
                (∑ k : Fin (d + 1), augVec x k * star (vdmMatrix X i k)) *
                  (∑ l : Fin (d + 1), star (augVec x l) * vdmMatrix X i l) =
                ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
                  (augVec x k * star (vdmMatrix X i k)) * (star (augVec x l) * vdmMatrix X i l) :=
              Finset.sum_mul_sum _ _ _ _
            have hcomm :
                ((((d + 1 : ℕ) : 𝕜)⁻¹) * ∑ k, augVec x k * star (vdmMatrix X i k)) *
                  ((∑ l, star (augVec x l) * vdmMatrix X i l) * star (((d + 1 : ℕ) : 𝕜)⁻¹)) =
                ((((d + 1 : ℕ) : 𝕜)⁻¹) * star (((d + 1 : ℕ) : 𝕜)⁻¹)) *
                  ((∑ k, augVec x k * star (vdmMatrix X i k)) *
                    (∑ l, star (augVec x l) * vdmMatrix X i l)) := by ring
            rw [hcomm, hprod]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = RCLike.ofReal ((((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
            ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
              augVec x k * star (augVec x l) * (((vdmMatrix X)ᴴ * vdmMatrix X) k l) := by
            rw [hnorm_inv]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
      _ = RCLike.ofReal ((((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
            (((d + 1 : ℕ) : 𝕜) * ∑ k : Fin (d + 1), RCLike.ofReal (‖augVec x k‖ ^ 2)) := by
            congr 1
            simp only [h_orth, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
              mul_zero]
            have hdiag : ∀ k : Fin (d + 1),
                (∑ l : Fin (d + 1),
                  if k = l then augVec x k * star (augVec x l) * ((d + 1 : ℕ) : 𝕜) else 0) =
                  ((d + 1 : ℕ) : 𝕜) * RCLike.ofReal (‖augVec x k‖ ^ 2) := by
              intro k
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.ofReal_pow,
                RCLike.star_def, RCLike.mul_conj]
              ring
            simp_rw [hdiag, ← Finset.mul_sum]
      _ = RCLike.ofReal ((1 + ‖x‖ ^ 2) / ((d + 1 : ℕ) : ℝ)) := by
            have hsum_cast :
                (∑ k : Fin (d + 1), RCLike.ofReal (K := 𝕜) (‖augVec x k‖ ^ 2)) =
                  RCLike.ofReal (1 + ‖x‖ ^ 2) := by
              rw [← RCLike.ofReal_sum, sum_sq_norm_augVec]
            have hcast : ((d + 1 : ℕ) : 𝕜) = RCLike.ofReal ((d + 1 : ℕ) : ℝ) := by simp
            rw [hsum_cast, hcast, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
            congr 1
            field_simp [ne_of_gt hd_pos]
  exact RCLike.ofReal_injective (K := 𝕜) (by simpa only [RCLike.ofReal_sum] using hcomplex)

end LagrangePolynomials

section LebesgueAndFekete

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- The degree-one Lebesgue function `Λ_1(x; X) = ∑ i, ‖ℓ_i(x)‖`. -/
noncomputable def lebesgueFunction (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d))
    (x : EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  ∑ i : Fin (d + 1), ‖lagrangePoly X i x‖

/-- Definitional unfolding of `lebesgueFunction`. -/
theorem lebesgueFunction_def (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d))
    (x : EuclideanSpace 𝕜 (Fin d)) :
    lebesgueFunction X x = ∑ i : Fin (d + 1), ‖lagrangePoly X i x‖ := rfl

/-- The Lebesgue function is nonnegative everywhere. -/
theorem lebesgueFunction_nonneg (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d))
    (x : EuclideanSpace 𝕜 (Fin d)) :
    0 ≤ lebesgueFunction X x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The degree-one Lebesgue constant `Λ_1(X; K) = sup_{x ∈ K} Λ_1(x; X)`. -/
noncomputable def lebesgueConstant (K : Set (EuclideanSpace 𝕜 (Fin d)))
    (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) : ℝ :=
  sSup (lebesgueFunction X '' K)

/-- Definitional unfolding of `lebesgueConstant`. -/
theorem lebesgueConstant_def (K : Set (EuclideanSpace 𝕜 (Fin d)))
    (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) :
    lebesgueConstant K X = sSup (lebesgueFunction X '' K) := rfl

/-- Upper bound on `lebesgueConstant K X` from a pointwise bound on `K`. -/
theorem lebesgueConstant_le_of_forall {K : Set (EuclideanSpace 𝕜 (Fin d))}
    (hK : K.Nonempty) {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)} {C : ℝ}
    (hC : ∀ x ∈ K, lebesgueFunction X x ≤ C) :
    lebesgueConstant K X ≤ C := by
  rw [lebesgueConstant_def]
  refine csSup_le (hK.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hC x hx

/-- Lower bound on `lebesgueConstant K X` from evaluating at a point `x ∈ K`. -/
theorem le_lebesgueConstant_of_mem {K : Set (EuclideanSpace 𝕜 (Fin d))}
    {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)}
    (hbdd : BddAbove (lebesgueFunction X '' K)) {x : EuclideanSpace 𝕜 (Fin d)} (hx : x ∈ K) :
    lebesgueFunction X x ≤ lebesgueConstant K X :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- `X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)` is a set of degree-one Fekete points for `K`
(Definition 1, `Degree1.tex:181-183`) if its `d + 1` points lie in `K`, are distinct, and
maximize `‖vdmDet Y‖` over `Y ∈ K^(d + 1)`. -/
def IsFeketeSet (K : Set (EuclideanSpace 𝕜 (Fin d)))
    (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  (∀ i, X i ∈ K) ∧ Function.Injective X ∧
    ∀ Y : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d),
      (∀ i, Y i ∈ K) → ‖vdmDet Y‖ ≤ ‖vdmDet X‖

/-- Definitional unfolding of `IsFeketeSet`. -/
theorem isFeketeSet_def (K : Set (EuclideanSpace 𝕜 (Fin d)))
    (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) :
    IsFeketeSet K X = ((∀ i, X i ∈ K) ∧ Function.Injective X ∧
      ∀ Y : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d),
        (∀ i, Y i ∈ K) → ‖vdmDet Y‖ ≤ ‖vdmDet X‖) := rfl

/-- `X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)` is a degree-one Fejér set for `K`
(Definition 2, `Degree1.tex:185-187`) if its points lie in `K`, `vdmDet X ≠ 0`, and
`sup_{x ∈ K} ∑ i, ‖ℓ_i(x)‖ ^ 2 = 1`. -/
def IsFejerSet (K : Set (EuclideanSpace 𝕜 (Fin d)))
    (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  (∀ i, X i ∈ K) ∧ vdmDet X ≠ 0 ∧
    sSup ((fun x ↦ ∑ i : Fin (d + 1), ‖lagrangePoly X i x‖ ^ 2) '' K) = 1

/-- Definitional unfolding of `IsFejerSet`. -/
theorem isFejerSet_def (K : Set (EuclideanSpace 𝕜 (Fin d)))
    (X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)) :
    IsFejerSet K X = ((∀ i, X i ∈ K) ∧ vdmDet X ≠ 0 ∧
      sSup ((fun x ↦ ∑ i : Fin (d + 1), ‖lagrangePoly X i x‖ ^ 2) '' K) = 1) := rfl

/-- Pointwise characterization of `IsFejerSet K X`: `∑ i, ‖ℓ_i(x)‖ ^ 2 ≤ 1` for all `x ∈ K`. -/
theorem isFejerSet_iff_forall_sum_sq_le_one {K : Set (EuclideanSpace 𝕜 (Fin d))}
    {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)} :
    IsFejerSet K X ↔
      (∀ i, X i ∈ K) ∧ vdmDet X ≠ 0 ∧
        ∀ x ∈ K, ∑ i : Fin (d + 1), ‖lagrangePoly X i x‖ ^ 2 ≤ 1 := by
  refine ⟨fun ⟨hmem, hdet, hsup⟩ ↦ ⟨hmem, hdet, fun x hx ↦ ?_⟩,
    fun ⟨hmem, hdet, hle⟩ ↦ ⟨hmem, hdet, ?_⟩⟩
  · have hbdd : BddAbove ((fun y ↦ ∑ i : Fin (d + 1), ‖lagrangePoly X i y‖ ^ 2) '' K) := by
      by_contra hnbdd
      rw [Real.sSup_of_not_bddAbove hnbdd] at hsup
      norm_num at hsup
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans_eq hsup
  · refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨X 0, hmem 0, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hle x hx
    · have hat0 : ∑ i : Fin (d + 1), ‖lagrangePoly X i (X 0)‖ ^ 2 = 1 := by
        simp [lagrangePoly_apply_node hdet, apply_ite norm]
      have hbdd : BddAbove ((fun y ↦ ∑ i : Fin (d + 1), ‖lagrangePoly X i y‖ ^ 2) '' K) :=
        ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
      exact hat0 ▸ le_csSup hbdd ⟨X 0, hmem 0, rfl⟩

/-- **Bos (1983), cited at `Degree1.tex:189, 368, 487, 586`**: Every Fejér set is automatically a
Fekete set. Proved via Hadamard's determinant inequality on the Lagrange transition matrix
`L = V(Y) V(X)⁻¹`. -/
theorem IsFejerSet.isFeketeSet {K : Set (EuclideanSpace 𝕜 (Fin d))}
    {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)} (hX : IsFejerSet K X) :
    IsFeketeSet K X := by
  obtain ⟨hmem, hdet, hle⟩ := isFejerSet_iff_forall_sum_sq_le_one.mp hX
  refine ⟨hmem, injective_of_vdmDet_ne_zero hdet, fun Y hY ↦ ?_⟩
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) 𝕜 := vdmMatrix Y * (vdmMatrix X)⁻¹
  have hVY : vdmMatrix Y = L * vdmMatrix X := by
    dsimp [L]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.mul_one]
  have hdetY : ‖vdmDet Y‖ = ‖L.det‖ * ‖vdmDet X‖ := by
    rw [vdmDet_def, vdmDet_def, hVY, Matrix.det_mul, norm_mul]
  rw [hdetY]
  suffices hL : ‖L.det‖ ≤ 1 by
    simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (vdmDet X))
  let b := EuclideanSpace.basisFun (Fin (d + 1)) 𝕜
  let v : Fin (d + 1) → EuclideanSpace 𝕜 (Fin (d + 1)) :=
    fun i ↦ WithLp.toLp 2 (fun j ↦ L i j)
  have hbdet : b.toBasis.det v = L.det := by
    rw [← Matrix.det_transpose, Module.Basis.det_apply]
    congr 1
  have hhad := b.norm_det_le_prod_norm v
  rw [hbdet] at hhad
  have hrow_norm : ∀ i : Fin (d + 1), ‖v i‖ ≤ 1 := by
    intro i
    rw [← sq_le_one_iff₀ (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hLij : ∀ j : Fin (d + 1), L i j = lagrangePoly X j (Y i) := fun j ↦ by
      simp [L, Matrix.mul_apply, lagrangePoly_def]
    have hvi : ∀ j : Fin (d + 1), ‖v i j‖ ^ 2 = ‖lagrangePoly X j (Y i)‖ ^ 2 := fun j ↦ by
      rw [← hLij j]
    simp_rw [hvi]
    exact hle (Y i) (hY i)
  refine hhad.trans ?_
  have hprod_le : ∀ s : Finset (Fin (d + 1)), ∏ i ∈ s, ‖v i‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_mul_of_nonneg_right (hrow_norm a)
        (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)).trans (by simpa using ih)
  exact hprod_le Finset.univ

/-- Every Fejér set satisfies the uniform Lebesgue constant bound `Λ_1(X; K) ≤ √(d + 1)`
(`Degree1.tex:369, 492, 592`). -/
theorem IsFejerSet.lebesgueConstant_le_sqrt {K : Set (EuclideanSpace 𝕜 (Fin d))}
    {X : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)} (hX : IsFejerSet K X) :
    lebesgueConstant K X ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  obtain ⟨hmem, _, hle⟩ := isFejerSet_iff_forall_sum_sq_le_one.mp hX
  refine lebesgueConstant_le_of_forall ⟨X 0, hmem 0⟩ fun x hx ↦ ?_
  rw [lebesgueFunction_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lagrangePoly X i x‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i : Fin (d + 1), ‖lagrangePoly X i x‖) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) :=
    hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (hle x hx))
  exact Real.le_sqrt_of_sq_le hsq

end LebesgueAndFekete

end Papers.arxiv_2305_01699
