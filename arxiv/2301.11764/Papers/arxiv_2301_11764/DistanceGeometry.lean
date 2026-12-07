module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2301_11764.ContactModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Unambiguous Euclidean Distance Geometry and Classical Multidimensional Scaling

This module formalizes Euclidean distance geometry and classical multidimensional scaling (cMDS) in
the unambiguous setting from Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas,
*3D genome reconstruction from partially phased Hi-C data* (`arXiv:2301.11764v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.gramMatrix`, `Papers.arxiv_2301_11764.centroidPoint`,
  `Papers.arxiv_2301_11764.centeredPoints`, `Papers.arxiv_2301_11764.centeredGramMatrix`:
  Gram matrix `G = Z Zᵀ`, centroid `z̄`, origin-centered configuration `z̃_i = z_i - z̄`, and
  centered Gram matrix `G̃`.
* `Papers.arxiv_2301_11764.sqDistMatrix`, `Papers.arxiv_2301_11764.centeringMatrix`,
  `Papers.arxiv_2301_11764.centeredGramMatrix_eq_neg_half_centering_sqDist_centering`:
  squared Euclidean distance matrix `D`, geometric centering matrix `J = I_m - (1/m) 1 1ᵀ`, and
  double-centering identity `G̃ = -(1/2) J D J`.
* `Papers.arxiv_2301_11764.mul_transpose_self_eq_iff_exists_orthogonal`: orthogonal factor
  uniqueness `A Aᵀ = B Bᵀ ↔ ∃ Q ∈ O(d), A = B Q`.
* `Papers.arxiv_2301_11764.sortedEigenvalues`,
  `Papers.arxiv_2301_11764.sortedEigenvectorOrthogonal`,
  `Papers.arxiv_2301_11764.cmdsReconstruction`,
  `Papers.arxiv_2301_11764.exists_orthogonal_centeredPoints_eq_cmdsReconstruction`:
  sorted spectral decomposition, truncated square-root factor `Λ_3^{1/2}`, and noiseless cMDS
  recovery up to `O(3)`.
* `Papers.arxiv_2301_11764.forall_norm_sub_eq_iff_exists_isometryEquiv`: exact identifiability
  of `m` points in `ℝ³` from pairwise Euclidean distances up to rigid motions (`IsometryEquiv`).

## Source correspondence

* Section 3.1: double-centering formula, positive
  semidefiniteness and rank-3 bound, orthogonal factor uniqueness, cMDS, and rigid-motion recovery.

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11764

/-! ### §3.1 Euclidean distance geometry and classical multidimensional scaling -/

/-- The `m × m` Gram matrix `G = Z Zᵀ` with entries `G_{i,j} = ⟪z_i, z_j⟫_ℝ`. -/
noncomputable def gramMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ⟪z i, z j⟫

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    gramMatrix z = Matrix.of fun i j ↦ ⟪z i, z j⟫ := by rfl

@[simp, grind =] theorem gramMatrix_apply {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3))
    (i j : Fin m) : gramMatrix z i j = ⟪z i, z j⟫ := by rfl

/-- Factorization `G = Z Zᵀ` of the Gram matrix in terms of `beadCoordMatrix`. -/
theorem gramMatrix_eq_beadCoordMatrix_mul_transpose {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    gramMatrix z = beadCoordMatrix z * (beadCoordMatrix z)ᵀ := by
  ext i j; simp only [gramMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, beadCoordMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Centroid `z̄ = (1 / m) ∑_{i=1}^m z_i` of `m` points in `ℝ³`. -/
noncomputable def centroidPoint {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (m : ℝ)⁻¹ • ∑ i : Fin m, z i

/-- Definitional unfolding of `centroidPoint`. -/
theorem centroidPoint_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    centroidPoint z = (m : ℝ)⁻¹ • ∑ i : Fin m, z i := by rfl

/-- Origin-centered point configuration `z̃_i = z_i - z̄`. -/
noncomputable def centeredPoints {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) :
    EuclideanSpace ℝ (Fin 3) := z i - centroidPoint z

/-- Definitional unfolding of `centeredPoints`. -/
theorem centeredPoints_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) :
    centeredPoints z i = z i - centroidPoint z := by rfl

@[simp, grind =] theorem centeredPoints_apply {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3))
    (i : Fin m) : centeredPoints z i = z i - centroidPoint z := by rfl

/-- The origin-centered points `z̃_1, …, z̃_m` sum to zero. -/
theorem sum_centeredPoints_eq_zero {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin m, centeredPoints z i) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [Finset.sum_congr rfl fun i _ ↦ centeredPoints_apply z i, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      centroidPoint_def, smul_smul, mul_inv_cancel₀ hm0, one_smul, sub_self]

/-- Centered Gram matrix `G̃` of the origin-centered point configuration `z̃_1, …, z̃_m`. -/
noncomputable def centeredGramMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin m) (Fin m) ℝ := gramMatrix (centeredPoints z)

/-- Definitional unfolding of `centeredGramMatrix`. -/
theorem centeredGramMatrix_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    centeredGramMatrix z = gramMatrix (centeredPoints z) := by rfl

@[simp, grind =] theorem centeredGramMatrix_apply {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3))
    (i j : Fin m) : centeredGramMatrix z i j = ⟪centeredPoints z i, centeredPoints z j⟫ := by rfl

/-- Squared Euclidean distance matrix `D = (‖z_i - z_j‖^2)_{1 ≤ i, j ≤ m}`. -/
noncomputable def sqDistMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ‖z i - z j‖ ^ 2

/-- Definitional unfolding of `sqDistMatrix`. -/
theorem sqDistMatrix_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    sqDistMatrix z = Matrix.of fun i j ↦ ‖z i - z j‖ ^ 2 := by rfl

@[simp, grind =] theorem sqDistMatrix_apply {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3))
    (i j : Fin m) : sqDistMatrix z i j = ‖z i - z j‖ ^ 2 := by rfl

@[simp, grind =] theorem sqDistMatrix_centeredPoints {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) : sqDistMatrix (centeredPoints z) = sqDistMatrix z := by
  ext i j; simp [centeredPoints_apply, sub_sub_sub_cancel_right]

/-- Geometric centering matrix `J = I_m - (1 / m) 1 1ᵀ ∈ ℝ^{m × m}`. -/
noncomputable def centeringMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (m : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional unfolding of `centeringMatrix`. -/
theorem centeringMatrix_def (m : ℕ) :
    centeringMatrix m = 1 - (m : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp, grind =] theorem centeringMatrix_transpose (m : ℕ) :
    (centeringMatrix m)ᵀ = centeringMatrix m := by
  ext i j; simp only [centeringMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- Every row of `centeringMatrix m` sums to zero. -/
theorem sum_centeringMatrix_row {m : ℕ} (i : Fin m) :
    (∑ k : Fin m, centeringMatrix m i k) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  simp only [centeringMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hm0, sub_self]

/-- Every column of `centeringMatrix m` sums to zero. -/
theorem sum_centeringMatrix_col {m : ℕ} (j : Fin m) :
    (∑ k : Fin m, centeringMatrix m k j) = 0 := by
  convert sum_centeringMatrix_row j using 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [Matrix.transpose_apply] using
      congr_fun (congr_fun (centeringMatrix_transpose m) j) k

@[simp, grind =] theorem centeringMatrix_mul_self (m : ℕ) :
    centeringMatrix m * centeringMatrix m = centeringMatrix m := by
  ext i j
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  simp only [Matrix.mul_apply, centeringMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, mul_sub, Finset.sum_sub_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm0]; ring

/-- Left multiplication by `centeringMatrix m` centers the rows of `beadCoordMatrix z`. -/
theorem centeringMatrix_mul_beadCoordMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    centeringMatrix m * beadCoordMatrix z = beadCoordMatrix (centeredPoints z) := by
  ext i c
  simp only [Matrix.mul_apply, centeringMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    beadCoordMatrix_apply, centeredPoints_apply, centroidPoint_def, WithLp.ofLp_sub,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]

/-- Double-centering identity `G̃ = -(1 / 2) J D J` expressing the origin-centered Gram matrix in
terms of the squared Euclidean distance matrix `D` and the centering matrix `J`. -/
theorem centeredGramMatrix_eq_neg_half_centering_sqDist_centering {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    centeredGramMatrix z =
      -(1 / 2 : ℝ) • (centeringMatrix m * sqDistMatrix z * centeringMatrix m) := by
  have hJDG : centeringMatrix m * centeredGramMatrix z * centeringMatrix m =
      centeredGramMatrix z := by
    rw [centeredGramMatrix_def, gramMatrix_eq_beadCoordMatrix_mul_transpose,
      ← centeringMatrix_mul_beadCoordMatrix z, Matrix.transpose_mul, centeringMatrix_transpose]
    calc
      centeringMatrix m * (centeringMatrix m * beadCoordMatrix z *
          ((beadCoordMatrix z)ᵀ * centeringMatrix m)) * centeringMatrix m
        = (centeringMatrix m * centeringMatrix m) * beadCoordMatrix z *
            (beadCoordMatrix z)ᵀ * (centeringMatrix m * centeringMatrix m) := by
          simp only [Matrix.mul_assoc]
      _ = centeringMatrix m * beadCoordMatrix z *
            ((beadCoordMatrix z)ᵀ * centeringMatrix m) := by
          simp only [centeringMatrix_mul_self m, Matrix.mul_assoc]
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i _ ↦ ‖centeredPoints z i‖ ^ 2
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ j ↦ ‖centeredPoints z j‖ ^ 2
  have hD : sqDistMatrix z = R - (2 : ℝ) • centeredGramMatrix z + C := by
    rw [← sqDistMatrix_centeredPoints z]; ext i j
    simp only [sqDistMatrix_apply, R, C, centeredGramMatrix_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact norm_sub_sq_real (centeredPoints z i) (centeredPoints z j)
  have hRJ : R * centeringMatrix m = 0 := by
    ext i j; simp [Matrix.mul_apply, R, ← Finset.mul_sum, sum_centeringMatrix_col j]
  have hJC : centeringMatrix m * C = 0 := by
    ext i j; simp [Matrix.mul_apply, C, ← Finset.sum_mul, sum_centeringMatrix_row i]
  have hmul : centeringMatrix m * sqDistMatrix z * centeringMatrix m =
      -(2 : ℝ) • centeredGramMatrix z := by
    rw [hD]
    calc
      centeringMatrix m * (R - (2 : ℝ) • centeredGramMatrix z + C) * centeringMatrix m
        = centeringMatrix m * (R * centeringMatrix m) -
            (2 : ℝ) • (centeringMatrix m * centeredGramMatrix z * centeringMatrix m) +
            (centeringMatrix m * C) * centeringMatrix m := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = -(2 : ℝ) • centeredGramMatrix z := by
          rw [hRJ, hJC, hJDG, Matrix.mul_zero, Matrix.zero_mul, zero_sub, add_zero, neg_smul]
  rw [hmul, smul_smul]; norm_num

/-- Every Gram matrix `G = Z Zᵀ` is positive semidefinite. -/
theorem posSemidef_gramMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (gramMatrix z).PosSemidef := by
  rw [gramMatrix_eq_beadCoordMatrix_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (beadCoordMatrix z)

/-- Every centered Gram matrix `G̃` is positive semidefinite. -/
theorem posSemidef_centeredGramMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (centeredGramMatrix z).PosSemidef := posSemidef_gramMatrix (centeredPoints z)

/-- The Gram matrix of points in `ℝ³` has rank at most `3`. -/
theorem rank_gramMatrix_le_three {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (gramMatrix z).rank ≤ 3 := by
  rw [gramMatrix_eq_beadCoordMatrix_mul_transpose]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- The centered Gram matrix of points in `ℝ³` has rank at most `3`. -/
theorem rank_centeredGramMatrix_le_three {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (centeredGramMatrix z).rank ≤ 3 := rank_gramMatrix_le_three (centeredPoints z)

private theorem norm_sq_toEuclideanLin_transpose {m d : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin Mᵀ v‖ ^ 2 = dotProduct v.ofLp ((M * Mᵀ) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hlhs : (∑ c : Fin d, (Mᵀ *ᵥ v.ofLp) c ^ 2) =
      ∑ c : Fin d, ∑ i : Fin m, ∑ j : Fin m, v.ofLp i * M i c * M j c * v.ofLp j :=
    Finset.sum_congr rfl fun c _ ↦ by
      simp only [sq, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : dotProduct v.ofLp ((M * Mᵀ) *ᵥ v.ofLp) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin d, v.ofLp i * M i c * M j c * v.ofLp j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Two `m × d` real matrices `A, B` satisfy `A * Aᵀ = B * Bᵀ` if and only if `A = B * Q` for
some orthogonal `d × d` matrix `Q ∈ O(d)`. -/
theorem mul_transpose_self_eq_iff_exists_orthogonal {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    A * Aᵀ = B * Bᵀ ↔ ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ, A = B * Q.1 := by
  constructor
  · intro hAB
    let fA := Matrix.toEuclideanLin Aᵀ
    let fB := Matrix.toEuclideanLin Bᵀ
    have hnorm : ∀ v : EuclideanSpace ℝ (Fin m), ‖fA v‖ = ‖fB v‖ := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]; dsimp [fA, fB]
      rw [norm_sq_toEuclideanLin_transpose A v, norm_sq_toEuclideanLin_transpose B v, hAB]
    have hker : LinearMap.ker fB ≤ LinearMap.ker fA := fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢; rw [← norm_eq_zero, hnorm v, hv, norm_zero]
    let L_lin : LinearMap.range fB →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((LinearMap.ker fB).liftQ fA hker).comp fB.quotKerEquivRange.symm.toLinearMap
    have hL_apply : ∀ v : EuclideanSpace ℝ (Fin m),
        L_lin ⟨fB v, LinearMap.mem_range_self fB v⟩ = fA v := fun v ↦ by
      have hq : fB.quotKerEquivRange.symm ⟨fB v, LinearMap.mem_range_self fB v⟩ =
          Submodule.Quotient.mk v := fB.quotKerEquivRange.injective (by simp)
      simp [L_lin, hq]
    let L : LinearMap.range fB →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearMap := L_lin
        norm_map' := fun s ↦ by
          obtain ⟨v, hv⟩ := s.2
          rw [show s = ⟨fB v, LinearMap.mem_range_self fB v⟩ from Subtype.ext hv.symm, hL_apply v]
          exact hnorm v }
    let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      L.extend.toLinearIsometryEquiv rfl
    have hU : ∀ v : EuclideanSpace ℝ (Fin m), U (fB v) = fA v := fun v ↦ by
      change L.extend (⟨fB v, LinearMap.mem_range_self fB v⟩ : LinearMap.range fB) = fA v
      rw [LinearIsometry.extend_apply]; exact hL_apply v
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let M : Matrix (Fin d) (Fin d) ℝ := U.toLinearEquiv.toLinearMap.toMatrix b.toBasis b.toBasis
    refine ⟨⟨Mᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr (U.toMatrix_mem_unitaryGroup b b)⟩, ?_⟩
    have hMB : M * Bᵀ = Aᵀ := by
      apply Matrix.ext_of_mulVec_single; intro j
      let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
      have heq := congr_arg WithLp.ofLp (hU ej)
      have hU_mul : (U (fB ej)).ofLp = M *ᵥ (fB ej).ofLp :=
        (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
          U.toLinearEquiv.toLinearMap (fB ej)).symm
      rw [hU_mul] at heq
      simpa only [fA, fB, ej, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_mulVec] using heq
    rw [← Matrix.transpose_transpose A, ← hMB, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rintro ⟨Q, rfl⟩
    have hQQ : Q.1 * Q.1ᵀ = 1 := Q.2.2
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B Q.1 Q.1ᵀ, hQQ, Matrix.mul_one]

/-- Equivalence `Fin m ≃ Fin m` aligning `Matrix.IsHermitian.eigenvalues` with decreasingly sorted
`Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def spectralOrderEquiv (m : ℕ) : Fin m ≃ Fin m :=
  (finCongr (Fintype.card_fin m).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))

/-- Decreasingly ordered eigenvalues `λ_1 ≥ λ_2 ≥ … ≥ λ_m` of a symmetric `m × m` real matrix. -/
noncomputable def sortedEigenvalues {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : Fin m → ℝ :=
  hG.eigenvalues₀ ∘ finCongr (Fintype.card_fin m).symm

/-- Definitional unfolding of `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian) :
    sortedEigenvalues hG = hG.eigenvalues₀ ∘ finCongr (Fintype.card_fin m).symm := by rfl

/-- Alignment between `sortedEigenvalues` and `Matrix.IsHermitian.eigenvalues` via
`spectralOrderEquiv`. -/
theorem sortedEigenvalues_eq_eigenvalues_spectralOrderEquiv {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian) (k : Fin m) :
    sortedEigenvalues hG k = hG.eigenvalues (spectralOrderEquiv m k) := by
  simp [sortedEigenvalues, spectralOrderEquiv, Matrix.IsHermitian.eigenvalues]

/-- `sortedEigenvalues` is antitone (`λ_1 ≥ λ_2 ≥ … ≥ λ_m`). -/
theorem sortedEigenvalues_antitone {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : Antitone (sortedEigenvalues hG) := fun _ _ hij ↦
  hG.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp hij))

/-- Positive semidefiniteness implies nonnegativity of all `sortedEigenvalues`. -/
theorem sortedEigenvalues_nonneg {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (k : Fin m) : 0 ≤ sortedEigenvalues hG.isHermitian k := by
  rw [sortedEigenvalues_eq_eigenvalues_spectralOrderEquiv]; exact hG.eigenvalues_nonneg _

/-- For a positive semidefinite matrix of rank at most `3`, all sorted eigenvalues from index `3`
onward vanish. -/
theorem sortedEigenvalues_eq_zero_of_rank_le_three {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (hrank : G.rank ≤ 3) {k : Fin m} (hk : 3 ≤ k.1) :
    sortedEigenvalues hG.isHermitian k = 0 := by
  by_contra hne
  have hpos : 0 < sortedEigenvalues hG.isHermitian k :=
    lt_of_le_of_ne (sortedEigenvalues_nonneg hG k) (Ne.symm hne)
  let emb : Fin 4 ↪ {i : Fin m // hG.isHermitian.eigenvalues i ≠ 0} :=
    { toFun := fun j ↦
        let idx : Fin m := ⟨j.1, by omega⟩
        ⟨spectralOrderEquiv m idx, by
          rw [← sortedEigenvalues_eq_eigenvalues_spectralOrderEquiv]
          have hle : idx ≤ k := Fin.mk_le_mk.mpr (by omega)
          linarith [sortedEigenvalues_antitone hG.isHermitian hle]⟩
      inj' := fun _ _ hj ↦ Fin.ext (congr_arg (Fin.val (n := m))
        ((spectralOrderEquiv m).injective (Subtype.ext_iff.mp hj))) }
  have hcard : 4 ≤ Fintype.card {i : Fin m // hG.isHermitian.eigenvalues i ≠ 0} :=
    (Fintype.card_fin 4).symm.trans_le (Fintype.card_le_of_embedding emb)
  rw [← hG.isHermitian.rank_eq_card_non_zero_eigs] at hcard; omega

/-- Orthogonal `m × m` matrix of eigenvectors of `G` in decreasing eigenvalue order. -/
noncomputable def sortedEigenvectorMatrix {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : Matrix (Fin m) (Fin m) ℝ :=
  (hG.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).submatrix id (spectralOrderEquiv m)

/-- Row orthogonality `Q * Qᵀ = 1` of `sortedEigenvectorMatrix`. -/
theorem sortedEigenvectorMatrix_mul_transpose {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : sortedEigenvectorMatrix hG * (sortedEigenvectorMatrix hG)ᵀ = 1 := by
  let U : Matrix (Fin m) (Fin m) ℝ := hG.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hG.eigenvectorUnitary.2.2
  ext i j; rw [← congr_fun (congr_fun hUU i) j]
  simp only [sortedEigenvectorMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp (spectralOrderEquiv m) fun k ↦ U i k * U j k

/-- Bundled orthogonal `m × m` matrix `Q ∈ O(m)` ordered in decreasing eigenvalue order. -/
noncomputable def sortedEigenvectorOrthogonal {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨sortedEigenvectorMatrix hG, Matrix.mem_unitaryGroup_iff.mpr (by
    simpa [Matrix.star_eq_conjTranspose] using sortedEigenvectorMatrix_mul_transpose hG)⟩

/-- Ordered spectral decomposition `G = Q * diag(λ_1, …, λ_m) * Qᵀ` for a symmetric matrix `G`. -/
theorem spectral_decomposition_sorted {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian) :
    G = (sortedEigenvectorOrthogonal hG).1 *
      Matrix.diagonal (sortedEigenvalues hG) * (sortedEigenvectorOrthogonal hG).1ᵀ := by
  let U : Matrix (Fin m) (Fin m) ℝ := hG.eigenvectorUnitary
  let e := spectralOrderEquiv m
  have hspec : G = U * Matrix.diagonal hG.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hG.spectral_theorem
  ext i j; rw [congr_fun (congr_fun hspec i) j]
  change (∑ k : Fin m, (∑ r : Fin m, U i r * Matrix.diagonal hG.eigenvalues r k) * U j k) =
    ∑ k : Fin m,
      (∑ r : Fin m, U i (e r) * Matrix.diagonal (sortedEigenvalues hG) r k) * U j (e k)
  simp only [Matrix.diagonal_apply, sortedEigenvalues_eq_eigenvalues_spectralOrderEquiv,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (Equiv.sum_comp e fun k ↦ U i k * hG.eigenvalues k * U j k).symm

/-- Truncated `m × 3` square-root eigenvalue factor `Λ_3^{1/2}` placing `√λ_1, √λ_2, √λ_3` on the
leading `3 × 3` diagonal and `0` elsewhere. -/
noncomputable def cmdsTruncatedSqrtDiag {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun i c ↦ if i.1 = c.1 then Real.sqrt (sortedEigenvalues hG i) else 0

/-- Classical multidimensional scaling coordinate factor `Ẑ = Q Λ_3^{1/2}` of a symmetric `G`. -/
noncomputable def cmdsMatrix {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.IsHermitian) : Matrix (Fin m) (Fin 3) ℝ :=
  (sortedEigenvectorOrthogonal hG).1 * cmdsTruncatedSqrtDiag hG

/-- Classical multidimensional scaling reconstruction `Ẑ ∈ ℝ^{m × 3}` of `centeredPoints z`. -/
noncomputable def cmdsReconstruction {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin m) (Fin 3) ℝ :=
  cmdsMatrix (posSemidef_centeredGramMatrix z).isHermitian

/-- Definitional unfolding of `cmdsReconstruction`. -/
theorem cmdsReconstruction_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    cmdsReconstruction z = cmdsMatrix (posSemidef_centeredGramMatrix z).isHermitian := by rfl

/-- Exact Gram factorization `Ẑ Ẑᵀ = G` for any positive semidefinite matrix `G` of rank `≤ 3`. -/
theorem cmdsMatrix_mul_transpose_of_rank_le_three {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (hrank : G.rank ≤ 3) :
    cmdsMatrix hG.isHermitian * (cmdsMatrix hG.isHermitian)ᵀ = G := by
  have hL : cmdsTruncatedSqrtDiag hG.isHermitian * (cmdsTruncatedSqrtDiag hG.isHermitian)ᵀ =
      Matrix.diagonal (sortedEigenvalues hG.isHermitian) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cmdsTruncatedSqrtDiag, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      by_cases hi3 : i.1 < 3
      · rw [Finset.sum_eq_single (⟨i.1, hi3⟩ : Fin 3)]
        · simp [Real.mul_self_sqrt (sortedEigenvalues_nonneg hG i)]
        · intro c _ hc; simp [show i.1 ≠ c.1 from fun h ↦ hc (Fin.ext h.symm)]
        · simp
      · rw [sortedEigenvalues_eq_zero_of_rank_le_three hG hrank (by omega), Finset.sum_eq_zero]
        intro c _; simp [show i.1 ≠ c.1 by omega]
    · rw [Matrix.diagonal_apply_ne _ hij, Finset.sum_eq_zero]; intro c _
      by_cases hic : i.1 = c.1
      · simp [hic, show j.1 ≠ c.1 from fun h ↦ hij (Fin.ext (hic.trans h.symm))]
      · simp [hic]
  rw [cmdsMatrix, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (sortedEigenvectorOrthogonal hG.isHermitian).1, hL,
    ← spectral_decomposition_sorted hG.isHermitian]

@[simp, grind =] theorem cmdsReconstruction_mul_transpose {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    cmdsReconstruction z * (cmdsReconstruction z)ᵀ = centeredGramMatrix z :=
  cmdsMatrix_mul_transpose_of_rank_le_three (posSemidef_centeredGramMatrix z)
    (rank_centeredGramMatrix_le_three z)

/-- Noiseless cMDS exactness: `beadCoordMatrix (centeredPoints z) = cmdsReconstruction z * Q` for
some orthogonal matrix `Q ∈ O(3)`. -/
theorem exists_orthogonal_centeredPoints_eq_cmdsReconstruction {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    ∃ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
      beadCoordMatrix (centeredPoints z) = cmdsReconstruction z * Q.1 := by
  rw [← mul_transpose_self_eq_iff_exists_orthogonal,
    ← gramMatrix_eq_beadCoordMatrix_mul_transpose, ← centeredGramMatrix_def,
    cmdsReconstruction_mul_transpose]

/-- Action of an orthogonal `3 × 3` matrix `R ∈ O(3)` on `EuclideanSpace ℝ (Fin 3)`. -/
def orthogonalAction (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (R.1 *ᵥ v.ofLp)

/-- Definitional unfolding of `orthogonalAction`. -/
theorem orthogonalAction_def (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : orthogonalAction R v = WithLp.toLp 2 (R.1 *ᵥ v.ofLp) := by rfl

@[simp, grind =] theorem orthogonalAction_one (v : EuclideanSpace ℝ (Fin 3)) :
    orthogonalAction 1 v = v := by simp [orthogonalAction]

/-- Multiplicativity of `orthogonalAction`. -/
theorem orthogonalAction_mul (R₁ R₂ : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    orthogonalAction (R₁ * R₂) v = orthogonalAction R₁ (orthogonalAction R₂ v) := by
  simp [orthogonalAction, Matrix.mulVec_mulVec]

/-- `orthogonalAction` preserves the Euclidean norm on `ℝ³`. -/
theorem norm_orthogonalAction (R : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖orthogonalAction R v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hRR : R.1ᵀ * R.1 = 1 := R.2.1
  have hnorm := norm_sq_toEuclideanLin_transpose R.1ᵀ v
  simp only [Matrix.transpose_transpose, hRR, Matrix.one_mulVec] at hnorm
  change ‖Matrix.toEuclideanLin R.1 v‖ ^ 2 = ‖v‖ ^ 2
  rw [hnorm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

/-- Bundled linear isometric equivalence of `ℝ³` induced by `R ∈ O(3)`. -/
noncomputable def orthogonalLinearIsometryEquiv (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toLinearMap := Matrix.toEuclideanLin R.1
      invFun := Matrix.toEuclideanLin R⁻¹.1
      left_inv := fun v ↦ by
        change orthogonalAction R⁻¹ (orthogonalAction R v) = v
        rw [← orthogonalAction_mul, inv_mul_cancel, orthogonalAction_one]
      right_inv := fun v ↦ by
        change orthogonalAction R (orthogonalAction R⁻¹ v) = v
        rw [← orthogonalAction_mul, mul_inv_cancel, orthogonalAction_one] }
  norm_map' := norm_orthogonalAction R

@[simp, grind =] theorem orthogonalLinearIsometryEquiv_apply
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    orthogonalLinearIsometryEquiv R v = orthogonalAction R v := by rfl

/-- Unambiguous Euclidean distance identifiability: two `m`-point configurations in `ℝ³` have
identical pairwise distances if and only if they are related by a rigid transformation
(`IsometryEquiv`) of `ℝ³`. -/
theorem forall_norm_sub_eq_iff_exists_isometryEquiv {m : ℕ}
    (z w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (∀ i j : Fin m, ‖z i - z j‖ = ‖w i - w j‖) ↔
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3), ∀ i : Fin m, z i = g (w i) := by
  constructor
  · intro hd
    rcases Nat.eq_zero_or_pos m with rfl | _
    · exact ⟨IsometryEquiv.refl _, fun i ↦ i.elim0⟩
    · have hD : sqDistMatrix z = sqDistMatrix w := by ext i j; simp [sqDistMatrix_apply, hd i j]
      have hG : centeredGramMatrix z = centeredGramMatrix w := by
        rw [centeredGramMatrix_eq_neg_half_centering_sqDist_centering z,
          centeredGramMatrix_eq_neg_half_centering_sqDist_centering w, hD]
      rw [centeredGramMatrix_def, centeredGramMatrix_def,
        gramMatrix_eq_beadCoordMatrix_mul_transpose,
        gramMatrix_eq_beadCoordMatrix_mul_transpose] at hG
      obtain ⟨Q, hQ⟩ := (mul_transpose_self_eq_iff_exists_orthogonal _ _).mp hG
      let QT : Matrix.orthogonalGroup (Fin 3) ℝ :=
        ⟨Q.1ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr Q.2⟩
      refine ⟨(IsometryEquiv.vaddConst (-centroidPoint w)).trans
        ((orthogonalLinearIsometryEquiv QT).toIsometryEquiv.trans
          (IsometryEquiv.vaddConst (centroidPoint z))), fun i ↦ ?_⟩
      have hcenter : orthogonalAction QT (centeredPoints w i) = centeredPoints z i := by
        apply WithLp.ofLp_injective 2; ext c
        have hentry := congr_fun (congr_fun hQ i) c
        simp only [beadCoordMatrix_apply, Matrix.mul_apply] at hentry
        simp only [orthogonalAction_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, QT,
          Matrix.transpose_apply, hentry]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply, vadd_eq_add,
        LinearIsometryEquiv.coe_toIsometryEquiv, orthogonalLinearIsometryEquiv_apply]
      rw [show w i + -centroidPoint w = centeredPoints w i by
        rw [← sub_eq_add_neg, centeredPoints_apply], hcenter, centeredPoints_apply, sub_add_cancel]
  · rintro ⟨g, hg⟩ i j; rw [hg i, hg j, ← dist_eq_norm, ← dist_eq_norm, g.dist_eq]

end Papers.arxiv_2301_11764
