module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Exposedness of elementary
   positive maps between matrix algebras", arXiv:2301.05788 (v1),
   https://arxiv.org/abs/2301.05788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Copositive
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Basic Definitions for Exposedness of Elementary Positive Maps

This module defines the matrix pairings, elementary positive maps `Ad_s` and transpose `t`,
the Choi matrix correspondence (reusing `Matrix.choiMatrix`), adjoint maps, block-positive and
separable matrices, the cones of positive and superpositive maps, dual and bi-dual faces,
exposed positive maps, the embedding and compression maps `S` and `T`, and Woronowicz's
linear map `φ̂` and subspace `N_φ`, following Sections 1–4 of Kye (`arXiv:2301.05788v1`).
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder TensorProduct

noncomputable section

public section

/-- Continuous `ℂ`-linear maps between finite-dimensional complex matrix algebras `M_m` and `M_n`.
Every `ℂ`-linear map between finite-dimensional spaces is continuous, so this carries the
canonical real topological vector space structure used by `IsExposed`. -/
abbrev MatMap (m n : ℕ) := Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ

/-- The bilinear pairing `⟨a, b⟩ := Tr(a bᵀ)` on `m × n` complex matrices (Section 2, eq. (1)). -/
def matrixPairing {m n : Type*} [Fintype m] [Fintype n]
    (a b : Matrix m n ℂ) : ℂ :=
  (a * bᵀ).trace

lemma matrixPairing_def {m n : Type*} [Fintype m] [Fintype n]
    (a b : Matrix m n ℂ) :
    matrixPairing a b = (a * bᵀ).trace := by
  rfl

lemma matrixPairing_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (a b : Matrix m n ℂ) :
    matrixPairing a b = ∑ i : m, ∑ j : n, a i j * b i j := by
  simp [matrixPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma matrixPairing_comm {m n : Type*} [Fintype m] [Fintype n]
    (a b : Matrix m n ℂ) :
    matrixPairing a b = matrixPairing b a := by
  simp only [matrixPairing_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp]
lemma matrixPairing_zero_left {m n : Type*} [Fintype m] [Fintype n]
    (b : Matrix m n ℂ) :
    matrixPairing (0 : Matrix m n ℂ) b = 0 := by
  simp [matrixPairing_eq_sum]

@[simp]
lemma matrixPairing_zero_right {m n : Type*} [Fintype m] [Fintype n]
    (a : Matrix m n ℂ) :
    matrixPairing a (0 : Matrix m n ℂ) = 0 := by
  simp [matrixPairing_eq_sum]

lemma matrixPairing_add_left {m n : Type*} [Fintype m] [Fintype n]
    (a₁ a₂ b : Matrix m n ℂ) :
    matrixPairing (a₁ + a₂) b = matrixPairing a₁ b + matrixPairing a₂ b := by
  simp [matrixPairing_eq_sum, add_mul, Finset.sum_add_distrib]

lemma matrixPairing_add_right {m n : Type*} [Fintype m] [Fintype n]
    (a b₁ b₂ : Matrix m n ℂ) :
    matrixPairing a (b₁ + b₂) = matrixPairing a b₁ + matrixPairing a b₂ := by
  simp [matrixPairing_eq_sum, mul_add, Finset.sum_add_distrib]

lemma matrixPairing_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (a b : Matrix m n ℂ) :
    matrixPairing (c • a) b = c * matrixPairing a b := by
  simp [matrixPairing_eq_sum, Finset.mul_sum, mul_assoc]

lemma matrixPairing_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (a b : Matrix m n ℂ) :
    matrixPairing a (c • b) = c * matrixPairing a b := by
  simp [matrixPairing_eq_sum, Finset.mul_sum, mul_left_comm]

lemma matrixPairing_single_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (b : Matrix m n ℂ) :
    matrixPairing (Matrix.single i j (1 : ℂ)) b = b i j := by
  simp [matrixPairing_eq_sum, Matrix.single, ite_and]

lemma matrixPairing_single_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : Matrix m n ℂ) (i : m) (j : n) :
    matrixPairing a (Matrix.single i j (1 : ℂ)) = a i j := by
  rw [matrixPairing_comm, matrixPairing_single_left]

lemma matrixPairing_star_eq_of_isHermitian {m : Type*} [Fintype m]
    {a b : Matrix m m ℂ} (ha : a.IsHermitian) (hb : b.IsHermitian) :
    star (matrixPairing a b) = matrixPairing a b := by
  simp only [matrixPairing_eq_sum, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hai : star (a i j) = a j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun ha j) i
  have hbi : star (b i j) = b j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hb j) i
  rw [hai, hbi, mul_comm]

lemma matrixPairing_im_eq_zero_of_isHermitian {m : Type*} [Fintype m]
    {a b : Matrix m m ℂ} (ha : a.IsHermitian) (hb : b.IsHermitian) :
    (matrixPairing a b).im = 0 := by
  have h := matrixPairing_star_eq_of_isHermitian ha hb
  rw [Complex.star_def, Complex.conj_eq_iff_im] at h
  exact h

/-- The Choi matrix `C_Φ` of a linear map `Φ : M_m(R) → M_n(S)`. -/
def _root_.Matrix.choiMatrix {m n R S : Type*} [DecidableEq m] [Zero R] [One R]
    (Φ : Matrix m m R → Matrix n n S) : Matrix (m × n) (m × n) S :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 (1 : R)) p.2 q.2

@[simp]
lemma _root_.Matrix.choiMatrix_apply {m n R S : Type*} [DecidableEq m] [Zero R] [One R]
    (Φ : Matrix m m R → Matrix n n S) (p q : m × n) :
    Matrix.choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 (1 : R)) p.2 q.2 := by
  rfl

/-- Bilinear pairing `⟨ϱ, φ⟩₁ := ⟨ϱ, C_φ⟩` between `M_m ⊗ M_n` and `L(M_m, M_n)` (eq. (3)). -/
def tensorMapPairing {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (φ : MatMap m n) : ℂ :=
  matrixPairing ϱ (Matrix.choiMatrix φ)

lemma tensorMapPairing_def {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (φ : MatMap m n) :
    tensorMapPairing ϱ φ = matrixPairing ϱ (Matrix.choiMatrix φ) := by
  rfl

/-- Bilinear pairing `⟨ψ, φ⟩₂ := ⟨C_ψ, C_φ⟩` on `L(M_m, M_n)` (eq. (4)). -/
def mapPairing {m n : ℕ} (ψ φ : MatMap m n) : ℂ :=
  matrixPairing (Matrix.choiMatrix ψ) (Matrix.choiMatrix φ)

lemma mapPairing_def {m n : ℕ} (ψ φ : MatMap m n) :
    mapPairing ψ φ = matrixPairing (Matrix.choiMatrix ψ) (Matrix.choiMatrix φ) := by
  rfl

lemma mapPairing_comm {m n : ℕ} (ψ φ : MatMap m n) :
    mapPairing ψ φ = mapPairing φ ψ :=
  matrixPairing_comm _ _

lemma mapPairing_eq_tensorMapPairing {m n : ℕ} (ψ φ : MatMap m n) :
    mapPairing ψ φ = tensorMapPairing (Matrix.choiMatrix ψ) φ := by
  rfl

lemma matrix_eq_sum_single {m : ℕ} (a : Matrix (Fin m) (Fin m) ℂ) :
    a = ∑ i : Fin m, ∑ j : Fin m, a i j • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and]

/-- The Choi matrix pairing identity `⟨a ⊗ b, C_φ⟩ = ⟨b, φ(a)⟩` (Section 2, eq. (2)). -/
theorem choiMatrix_pairing_kronecker {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) ℂ) (b : Matrix (Fin n) (Fin n) ℂ) (φ : MatMap m n) :
    matrixPairing (Matrix.kronecker a b) (Matrix.choiMatrix φ) = matrixPairing b (φ a) := by
  conv_rhs => rw [matrix_eq_sum_single a]
  simp only [map_sum, map_smul, matrixPairing_eq_sum, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.choiMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  calc ∑ x : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin m, ∑ x_3 : Fin n,
          a x x_2 * b x_1 x_3 * φ (Matrix.single x x_2 1) x_1 x_3
      = ∑ x : Fin m, ∑ x_2 : Fin m, ∑ x_1 : Fin n, ∑ x_3 : Fin n,
          a x x_2 * b x_1 x_3 * φ (Matrix.single x x_2 1) x_1 x_3 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x_1 : Fin n, ∑ x_3 : Fin n, ∑ x : Fin m, ∑ x_2 : Fin m,
          b x_1 x_3 * (a x x_2 * φ (Matrix.single x x_2 1) x_1 x_3) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x_2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext x_1; rw [Finset.sum_comm]
          arg 2; ext x_2; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x_1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x_1 : Fin n, ∑ x_3 : Fin n,
          b x_1 x_3 * ∑ x : Fin m, ∑ x_2 : Fin m, a x x_2 * φ (Matrix.single x x_2 1) x_1 x_3 := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

theorem tensorMapPairing_kronecker {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) ℂ) (b : Matrix (Fin n) (Fin n) ℂ) (φ : MatMap m n) :
    tensorMapPairing (Matrix.kronecker a b) φ = matrixPairing b (φ a) :=
  choiMatrix_pairing_kronecker a b φ

/-- The inverse of the Choi isomorphism: reconstruct a continuous linear map from a matrix
`ϱ ∈ M_m ⊗ M_n` via `φ(a)_{k,l} = ∑ i j, a_{i,j} ϱ_{(i,k),(j,l)}`. -/
def ofChoiMatrix {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : MatMap m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ Matrix.of fun k l ↦ ∑ i : Fin m, ∑ j : Fin m, a i j * ϱ (i, k) (j, l)
      map_add' := fun a b ↦ by ext k l; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by ext k l; simp [mul_assoc, Finset.mul_sum] }

@[simp]
lemma ofChoiMatrix_apply {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (a : Matrix (Fin m) (Fin m) ℂ)
    (k l : Fin n) :
    ofChoiMatrix ϱ a k l = ∑ i : Fin m, ∑ j : Fin m, a i j * ϱ (i, k) (j, l) := by
  rfl

@[simp]
theorem choiMatrix_ofChoiMatrix {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix.choiMatrix (ofChoiMatrix ϱ) = ϱ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.choiMatrix_apply, Matrix.single, ite_and]

@[simp]
theorem ofChoiMatrix_choiMatrix {m n : ℕ} (φ : MatMap m n) :
    ofChoiMatrix (Matrix.choiMatrix φ) = φ := by
  ext a k l
  conv_rhs => rw [matrix_eq_sum_single a]
  simp only [ofChoiMatrix_apply, Matrix.choiMatrix_apply, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem choiMatrix_injective {m n : ℕ} :
    Function.Injective (fun φ : MatMap m n ↦ Matrix.choiMatrix φ) :=
  Function.LeftInverse.injective ofChoiMatrix_choiMatrix

lemma choiMatrix_add {m n : ℕ} (φ ψ : MatMap m n) :
    Matrix.choiMatrix (φ + ψ) = Matrix.choiMatrix φ + Matrix.choiMatrix ψ := by
  ext p q
  simp [Matrix.choiMatrix_apply]

lemma choiMatrix_smul {m n : ℕ} (c : ℂ) (φ : MatMap m n) :
    Matrix.choiMatrix (c • φ) = c • Matrix.choiMatrix φ := by
  ext p q
  simp [Matrix.choiMatrix_apply]

lemma choiMatrix_real_smul {m n : ℕ} (c : ℝ) (φ : MatMap m n) :
    Matrix.choiMatrix (c • φ) = (c : ℂ) • Matrix.choiMatrix φ := by
  ext p q
  simp [Matrix.choiMatrix_apply, Complex.real_smul]

lemma choiMatrix_zero {m n : ℕ} :
    Matrix.choiMatrix (0 : MatMap m n) = 0 := by
  ext p q
  simp [Matrix.choiMatrix_apply]

lemma choiMatrix_sum {ι : Type*} {m n : ℕ} (t : Finset ι) (f : ι → MatMap m n) :
    Matrix.choiMatrix (⇑(∑ x ∈ t, f x)) = ∑ x ∈ t, Matrix.choiMatrix (⇑(f x)) := by
  ext p q
  simp [Matrix.choiMatrix_apply, Matrix.sum_apply]

/-- The elementary positive linear map `Ad_s(x) = sᴴ x s` for `s ∈ M_{m × n}(ℂ)`. -/
def adMap {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) : MatMap m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ sᴴ * x * s
      map_add' := fun x y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }

@[simp]
lemma adMap_apply {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) (x : Matrix (Fin m) (Fin m) ℂ) :
    adMap s x = sᴴ * x * s := by
  rfl

lemma adMap_comp {m k n : ℕ}
    (s : Matrix (Fin m) (Fin k) ℂ) (t : Matrix (Fin k) (Fin n) ℂ) :
    (adMap t).comp (adMap s) = adMap (s * t) := by
  ext x i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp]
lemma adMap_one (m : ℕ) :
    adMap (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ _ := by
  ext x i j
  simp

@[simp]
lemma adMap_zero {m n : ℕ} :
    adMap (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  ext x i j
  simp

lemma choiMatrix_adMap {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ)
    (p q : Fin m × Fin n) :
    Matrix.choiMatrix (adMap s) p q = star (s p.1 p.2) * s q.1 q.2 := by
  simp [Matrix.choiMatrix_apply, Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply,
    ite_and]

/-- The transpose linear map `t : M_m → M_m`, `x ↦ xᵀ`. -/
def transposeMap (m : ℕ) : MatMap m m :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

@[simp]
lemma transposeMap_apply {m : ℕ} (x : Matrix (Fin m) (Fin m) ℂ) :
    transposeMap m x = xᵀ := by
  rfl

@[simp]
lemma transposeMap_comp_self (m : ℕ) :
    (transposeMap m).comp (transposeMap m) = ContinuousLinearMap.id ℂ _ := by
  ext x i j
  simp

/-- The adjoint linear map `φ* : M_n → M_m` characterized by `⟨a, φ*(b)⟩ = ⟨φ(a), b⟩` (L199). -/
def adjointMap {m n : ℕ} (φ : MatMap m n) : MatMap n m :=
  ofChoiMatrix (Matrix.of fun p q : Fin n × Fin m ↦ Matrix.choiMatrix φ (p.2, p.1) (q.2, q.1))

lemma choiMatrix_adjointMap {m n : ℕ} (φ : MatMap m n) (p q : Fin n × Fin m) :
    Matrix.choiMatrix (adjointMap φ) p q = Matrix.choiMatrix φ (p.2, p.1) (q.2, q.1) := by
  rw [adjointMap, choiMatrix_ofChoiMatrix]
  rfl

theorem matrixPairing_adjointMap {m n : ℕ} (φ : MatMap m n)
    (a : Matrix (Fin m) (Fin m) ℂ) (b : Matrix (Fin n) (Fin n) ℂ) :
    matrixPairing a (adjointMap φ b) = matrixPairing (φ a) b := by
  rw [← choiMatrix_pairing_kronecker b a (adjointMap φ), matrixPairing_comm (φ a) b,
    ← choiMatrix_pairing_kronecker a b φ]
  simp only [matrixPairing_eq_sum, Matrix.kronecker, Matrix.kroneckerMap_apply,
    choiMatrix_adjointMap, Fintype.sum_prod_type]
  calc ∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m,
          b k l * a i j * Matrix.choiMatrix φ (i, k) (j, l)
      = ∑ i : Fin m, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin m,
          b k l * a i j * Matrix.choiMatrix φ (i, k) (j, l) := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin n,
          a i j * b k l * Matrix.choiMatrix φ (i, k) (j, l) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
lemma adjointMap_adjointMap {m n : ℕ} (φ : MatMap m n) :
    adjointMap (adjointMap φ) = φ := by
  apply choiMatrix_injective
  dsimp only
  ext p q
  rw [choiMatrix_adjointMap, choiMatrix_adjointMap]

lemma adjointMap_add {m n : ℕ} (φ ψ : MatMap m n) :
    adjointMap (φ + ψ) = adjointMap φ + adjointMap ψ := by
  apply choiMatrix_injective
  dsimp only
  ext p q
  rw [choiMatrix_add, Matrix.add_apply, choiMatrix_adjointMap, choiMatrix_adjointMap,
    choiMatrix_adjointMap, choiMatrix_add, Matrix.add_apply]

lemma adjointMap_smul {m n : ℕ} (c : ℂ) (φ : MatMap m n) :
    adjointMap (c • φ) = c • adjointMap φ := by
  apply choiMatrix_injective
  dsimp only
  ext p q
  rw [choiMatrix_smul, Matrix.smul_apply, choiMatrix_adjointMap, choiMatrix_adjointMap,
    choiMatrix_smul, Matrix.smul_apply]

lemma adjointMap_comp {m k n : ℕ} (ψ : MatMap k n) (φ : MatMap m k) :
    adjointMap (ψ.comp φ) = (adjointMap φ).comp (adjointMap ψ) := by
  ext b i j
  have h := matrixPairing_adjointMap (ψ.comp φ) (Matrix.single i j 1) b
  rw [matrixPairing_single_left] at h
  rw [h, ContinuousLinearMap.comp_apply, ← matrixPairing_adjointMap ψ,
    ← matrixPairing_adjointMap φ, matrixPairing_single_left]
  rfl

/-- Product vector `|ξ⟩ ⊗ |η⟩ ∈ ℂ^m ⊗ ℂ^n`. -/
def kronVec {m n : Type*} (ξ : m → ℂ) (η : n → ℂ) : m × n → ℂ :=
  fun p ↦ ξ p.1 * η p.2

@[simp]
lemma kronVec_apply {m n : Type*} (ξ : m → ℂ) (η : n → ℂ) (p : m × n) :
    kronVec ξ η p = ξ p.1 * η p.2 := by
  rfl

/-- Rank-one positive semidefinite outer product `|ξ⟩⟨ξ|`. -/
def vecProj {m : Type*} (ξ : m → ℂ) : Matrix m m ℂ :=
  Matrix.vecMulVec ξ (star ξ)

@[simp]
lemma vecProj_apply {m : Type*} (ξ : m → ℂ) (i j : m) :
    vecProj ξ i j = ξ i * star (ξ j) := by
  rfl

lemma vecProj_posSemidef {m : Type*} [Finite m] (ξ : m → ℂ) :
    (vecProj ξ).PosSemidef := by
  simpa [vecProj] using Matrix.posSemidef_vecMulVec_self_star ξ

lemma matrixPairing_vecProj_star {m : Type*} [Fintype m] (η : m → ℂ) (a : Matrix m m ℂ) :
    matrixPairing (vecProj (star η)) a = star η ⬝ᵥ (a *ᵥ η) := by
  simp only [matrixPairing_eq_sum, vecProj_apply, Pi.star_apply, star_star,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- A linear map `φ : M_m → M_n` is positive if it maps PSD matrices to PSD matrices. -/
def IsPositiveMap {m n : ℕ} (φ : MatMap m n) : Prop :=
  ∀ a : Matrix (Fin m) (Fin m) ℂ, a.PosSemidef → (φ a).PosSemidef

lemma isPositiveMap_def {m n : ℕ} (φ : MatMap m n) :
    IsPositiveMap φ = ∀ a : Matrix (Fin m) (Fin m) ℂ, a.PosSemidef → (φ a).PosSemidef := by
  rfl

lemma IsPositiveMap.apply {m n : ℕ} {φ : MatMap m n} (hφ : IsPositiveMap φ)
    {a : Matrix (Fin m) (Fin m) ℂ} (ha : a.PosSemidef) :
    (φ a).PosSemidef :=
  hφ a ha

lemma isPositiveMap_adMap {m n : ℕ} (s : Matrix (Fin m) (Fin n) ℂ) :
    IsPositiveMap (adMap s) := by
  intro a ha
  simpa [adMap_apply] using ha.conjTranspose_mul_mul_same s

lemma isPositiveMap_transposeMap (m : ℕ) :
    IsPositiveMap (transposeMap m) := by
  intro a ha
  simpa [transposeMap_apply] using ha.transpose

lemma isPositiveMap_id (m : ℕ) :
    IsPositiveMap (ContinuousLinearMap.id ℂ (Matrix (Fin m) (Fin m) ℂ)) :=
  fun _ ha ↦ ha

lemma IsPositiveMap.comp {m k n : ℕ} {ψ : MatMap k n} {φ : MatMap m k}
    (hψ : IsPositiveMap ψ) (hφ : IsPositiveMap φ) :
    IsPositiveMap (ψ.comp φ) :=
  fun a ha ↦ hψ (φ a) (hφ a ha)

/-- The convex cone `ℙ₁[M_m, M_n]` of all positive linear maps from `M_m` to `M_n`. -/
def positiveMapCone (m n : ℕ) : ConvexCone ℝ (MatMap m n) where
  carrier := {φ | IsPositiveMap φ}
  smul_mem' c hc φ hφ a ha := by
    have h := (hφ a ha).smul (by exact_mod_cast hc.le : (0 : ℂ) ≤ (c : ℂ))
    simpa [Complex.real_smul] using h
  add_mem' φ hφ ψ hψ a ha := (hφ a ha).add (hψ a ha)

@[simp]
lemma mem_positiveMapCone_iff {m n : ℕ} {φ : MatMap m n} :
    φ ∈ positiveMapCone m n ↔ IsPositiveMap φ := by
  rfl

/-- A linear map `φ : M_m → M_n` is Hermiticity-preserving if `φ(aᴴ) = (φ(a))ᴴ` for all `a`. -/
def IsHermitianPreserving {m n : ℕ} (φ : MatMap m n) : Prop :=
  ∀ a : Matrix (Fin m) (Fin m) ℂ, φ aᴴ = (φ a)ᴴ

lemma isHermitianPreserving_def {m n : ℕ} (φ : MatMap m n) :
    IsHermitianPreserving φ = ∀ a : Matrix (Fin m) (Fin m) ℂ, φ aᴴ = (φ a)ᴴ := by
  rfl

lemma isHermitianPreserving_iff_choiMatrix_isHermitian {m n : ℕ} (φ : MatMap m n) :
    IsHermitianPreserving φ ↔ (Matrix.choiMatrix φ).IsHermitian := by
  constructor
  · intro h
    ext ⟨i, k⟩ ⟨j, l⟩
    have h1 := h (Matrix.single j i 1)
    have h2 : (Matrix.single j i (1 : ℂ))ᴴ = Matrix.single i j 1 := by
      ext r c
      simp [Matrix.conjTranspose_apply, Matrix.single, and_comm]
    rw [h2] at h1
    have h3 := congr_fun (congr_fun h1 k) l
    simpa [Matrix.conjTranspose_apply, Matrix.choiMatrix_apply] using h3.symm
  · intro h a
    conv_lhs => rw [matrix_eq_sum_single a]
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
      ext r c; simp [Matrix.conjTranspose_apply, Matrix.single, and_comm]
    rw [hsingle]
    congr 1
    ext k l
    have hkl := congr_fun (congr_fun h (j, k)) (i, l)
    simpa [Matrix.conjTranspose_apply, Matrix.choiMatrix_apply] using hkl.symm

/-- A matrix `ϱ ∈ M_m ⊗ M_n` is block-positive if `⟨ξ ⊗ η | ϱ | ξ ⊗ η⟩ ≥ 0` for all product
vectors `|ξ⟩ ⊗ |η⟩ ∈ ℂ^m ⊗ ℂ^n` (Section 2, L214–217). -/
def IsBlockPositive {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∀ (ξ : Fin m → ℂ) (η : Fin n → ℂ),
    0 ≤ star (kronVec ξ η) ⬝ᵥ (ϱ *ᵥ kronVec ξ η)

lemma isBlockPositive_def {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    IsBlockPositive ϱ = ∀ (ξ : Fin m → ℂ) (η : Fin n → ℂ),
      0 ≤ star (kronVec ξ η) ⬝ᵥ (ϱ *ᵥ kronVec ξ η) := by
  rfl

lemma dotProduct_mulVec_choiMatrix_kronVec {m n : ℕ} (φ : MatMap m n)
    (ξ : Fin m → ℂ) (η : Fin n → ℂ) :
    star (kronVec ξ η) ⬝ᵥ (Matrix.choiMatrix φ *ᵥ kronVec ξ η) =
      star η ⬝ᵥ (φ (vecProj (star ξ)) *ᵥ η) := by
  have h1 : Matrix.kronecker (vecProj (star ξ)) (vecProj (star η)) =
      vecProj (star (kronVec ξ η)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, vecProj_apply, kronVec_apply]
    ring
  rw [← matrixPairing_vecProj_star η (φ (vecProj (star ξ))),
    ← choiMatrix_pairing_kronecker (vecProj (star ξ)) (vecProj (star η)) φ,
    h1, matrixPairing_vecProj_star]

/-- A matrix `ϱ ∈ M_m ⊗ M_n` is separable if it is a finite sum of rank-one positive semidefinite
matrices onto product vectors `|ξ⟩ ⊗ |η⟩` (Section 2, L207–213). -/
def IsSeparableMatrix {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∃ (k : ℕ) (ξ : Fin k → Fin m → ℂ) (η : Fin k → Fin n → ℂ),
    ϱ = ∑ r : Fin k, vecProj (kronVec (ξ r) (η r))

lemma isSeparableMatrix_def {m n : ℕ}
    (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    IsSeparableMatrix ϱ =
      ∃ (k : ℕ) (ξ : Fin k → Fin m → ℂ) (η : Fin k → Fin n → ℂ),
        ϱ = ∑ r : Fin k, vecProj (kronVec (ξ r) (η r)) := by
  rfl

lemma choiMatrix_adMap_vecMulVec {m n : ℕ} (ξ : Fin m → ℂ) (η : Fin n → ℂ) :
    Matrix.choiMatrix (adMap (Matrix.vecMulVec (star ξ) (star η))) =
      vecProj (kronVec ξ η) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [choiMatrix_adMap]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star, vecProj_apply,
    kronVec_apply]

/-- The convex cone `𝕊ℙ₁[M_m, M_n]` of superpositive (entanglement-breaking) maps, generated as
nonnegative sums of elementary maps `Ad_s` with `rank s = 1` (Section 2, L208–213). -/
def superpositiveMapCone (m n : ℕ) : ConvexCone ℝ (MatMap m n) where
  carrier := {φ | IsSeparableMatrix (Matrix.choiMatrix φ)}
  smul_mem' c hc φ := by
    rintro ⟨k, ξ, η, hφ⟩
    refine ⟨k, fun r i ↦ (Real.sqrt c : ℂ) * ξ r i, η, ?_⟩
    rw [choiMatrix_real_smul, hφ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.smul_apply, vecProj_apply, kronVec_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) = (c : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc.le
    calc (c : ℂ) * (ξ r i * η r a * (starRingEnd ℂ (ξ r j) * starRingEnd ℂ (η r b)))
        = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
            (ξ r i * η r a * (starRingEnd ℂ (ξ r j) * starRingEnd ℂ (η r b))) := by rw [hsq]
      _ = (Real.sqrt c : ℂ) * ξ r i * η r a *
            ((Real.sqrt c : ℂ) * starRingEnd ℂ (ξ r j) * starRingEnd ℂ (η r b)) := by ring
  add_mem' φ hφ ψ hψ := by
    obtain ⟨k₁, ξ₁, η₁, h₁⟩ := hφ
    obtain ⟨k₂, ξ₂, η₂, h₂⟩ := hψ
    refine ⟨k₁ + k₂, Fin.append ξ₁ ξ₂, Fin.append η₁ η₂, ?_⟩
    rw [choiMatrix_add, h₁, h₂, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Fin.append_right]

@[simp]
lemma mem_superpositiveMapCone_iff {m n : ℕ} {φ : MatMap m n} :
    φ ∈ superpositiveMapCone m n ↔ IsSeparableMatrix (Matrix.choiMatrix φ) := by
  rfl

/-- The dual face `φ' = {ψ ∈ 𝕊ℙ₁ : ⟨φ, ψ⟩ = 0}` of a map `φ` (Section 2, L251). -/
def dualFace {m n : ℕ} (φ : MatMap m n) : Set (MatMap m n) :=
  {ψ | ψ ∈ superpositiveMapCone m n ∧ mapPairing φ ψ = 0}

lemma dualFace_def {m n : ℕ} (φ : MatMap m n) :
    dualFace φ = {ψ | ψ ∈ superpositiveMapCone m n ∧ mapPairing φ ψ = 0} := by
  rfl

@[simp]
lemma mem_dualFace_iff {m n : ℕ} {φ ψ : MatMap m n} :
    ψ ∈ dualFace φ ↔ ψ ∈ superpositiveMapCone m n ∧ mapPairing φ ψ = 0 := by
  rfl

/-- The bi-dual face `φ'' = {ψ ∈ ℙ₁ : ∀ ϱ ∈ φ', ⟨ϱ, ψ⟩ = 0}` (Section 2, L253–255). -/
def bidualFace {m n : ℕ} (φ : MatMap m n) : Set (MatMap m n) :=
  {ψ | ψ ∈ positiveMapCone m n ∧ ∀ ϱ ∈ dualFace φ, mapPairing ϱ ψ = 0}

lemma bidualFace_def {m n : ℕ} (φ : MatMap m n) :
    bidualFace φ = {ψ | ψ ∈ positiveMapCone m n ∧ ∀ ϱ ∈ dualFace φ, mapPairing ϱ ψ = 0} := by
  rfl

@[simp]
lemma mem_bidualFace_iff {m n : ℕ} {φ ψ : MatMap m n} :
    ψ ∈ bidualFace φ ↔ ψ ∈ positiveMapCone m n ∧ ∀ ϱ ∈ dualFace φ, mapPairing ϱ ψ = 0 := by
  rfl

/-- The nonnegative ray `{t • φ : t ≥ 0}` generated by `φ`. -/
def nonnegRay {m n : ℕ} (φ : MatMap m n) : Set (MatMap m n) :=
  {ψ | ∃ t : ℝ, 0 ≤ t ∧ ψ = t • φ}

lemma nonnegRay_def {m n : ℕ} (φ : MatMap m n) :
    nonnegRay φ = {ψ | ∃ t : ℝ, 0 ≤ t ∧ ψ = t • φ} := by
  rfl

@[simp]
lemma mem_nonnegRay_iff {m n : ℕ} {φ ψ : MatMap m n} :
    ψ ∈ nonnegRay φ ↔ ∃ t : ℝ, 0 ≤ t ∧ ψ = t • φ := by
  rfl

lemma zero_mem_nonnegRay {m n : ℕ} (φ : MatMap m n) :
    (0 : MatMap m n) ∈ nonnegRay φ :=
  ⟨0, le_rfl, (zero_smul ℝ φ).symm⟩

lemma self_mem_nonnegRay {m n : ℕ} (φ : MatMap m n) :
    φ ∈ nonnegRay φ :=
  ⟨1, zero_le_one, (one_smul ℝ φ).symm⟩

/-- A positive linear map `φ : M_m → M_n` is *exposed* when it generates an exposed ray
of the convex cone `ℙ₁[M_m, M_n]` (Section 1, L153–154). -/
def IsExposedPositiveMap {m n : ℕ} (φ : MatMap m n) : Prop :=
  φ ∈ positiveMapCone m n ∧ IsExposed ℝ (positiveMapCone m n : Set (MatMap m n)) (nonnegRay φ)

lemma isExposedPositiveMap_def {m n : ℕ} (φ : MatMap m n) :
    IsExposedPositiveMap φ =
      (φ ∈ positiveMapCone m n ∧
        IsExposed ℝ (positiveMapCone m n : Set (MatMap m n)) (nonnegRay φ)) := by
  rfl

/-- The upper-left block embedding `S : M_r → M_n` for `r ≤ n` (Section 2, eq. `ST-def`). -/
def embedMap {r n : ℕ} (_h : r ≤ n) : MatMap r n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ Matrix.of fun i j : Fin n ↦
        if hi : i.1 < r then if hj : j.1 < r then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
      map_add' := fun a b ↦ by ext i j; dsimp; split_ifs <;> simp
      map_smul' := fun c a ↦ by ext i j; dsimp; split_ifs <;> simp }

@[simp]
lemma embedMap_apply {r n : ℕ} (h : r ≤ n) (a : Matrix (Fin r) (Fin r) ℂ) (i j : Fin n) :
    embedMap h a i j =
      if hi : i.1 < r then if hj : j.1 < r then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by
  rfl

/-- The upper-left block compression `T : M_n → M_r` for `r ≤ n` (Section 2, eq. `ST-def`). -/
def compressMap {r n : ℕ} (h : r ≤ n) : MatMap n r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ Matrix.of fun i j : Fin r ↦ a (Fin.castLE h i) (Fin.castLE h j)
      map_add' := fun a b ↦ by ext i j; rfl
      map_smul' := fun c a ↦ by ext i j; rfl }

@[simp]
lemma compressMap_apply {r n : ℕ} (h : r ≤ n) (a : Matrix (Fin n) (Fin n) ℂ) (i j : Fin r) :
    compressMap h a i j = a (Fin.castLE h i) (Fin.castLE h j) := by
  rfl

lemma compressMap_comp_embedMap {r n : ℕ} (h : r ≤ n) :
    (compressMap h).comp (embedMap h) = ContinuousLinearMap.id ℂ _ := by
  ext a i j
  simp [Fin.castLE]

lemma adjointMap_embedMap {r n : ℕ} (h : r ≤ n) :
    adjointMap (embedMap h) = compressMap h := by
  ext a i j
  have h1 := matrixPairing_adjointMap (embedMap h) (Matrix.single i j 1) a
  rw [matrixPairing_single_left] at h1
  rw [h1]
  simp only [matrixPairing_eq_sum, embedMap_apply, Matrix.single]
  rw [Finset.sum_eq_single (Fin.castLE h i)]
  · rw [Finset.sum_eq_single (Fin.castLE h j)]
    · simp [Fin.castLE]
    · intro l _ hl
      by_cases hj : l.1 < r
      · have hne : j ≠ ⟨l.1, hj⟩ := fun he ↦
          hl (Fin.ext (show l.1 = (Fin.castLE h j).1 from (congr_arg Fin.val he).symm))
        simp [hj, hne]
      · simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : k.1 < r
    · have hne : i ≠ ⟨k.1, h1⟩ := fun he ↦
        hk (Fin.ext (show k.1 = (Fin.castLE h i).1 from (congr_arg Fin.val he).symm))
      by_cases h2 : l.1 < r
      · simp [h1, h2, hne]
      · simp [h1, h2]
    · simp [h1]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma isPositiveMap_embedMap {r n : ℕ} (h : r ≤ n) :
    IsPositiveMap (embedMap h) := by
  have heq : embedMap h = adMap (Matrix.of fun (i : Fin r) (j : Fin n) ↦
      if i.1 = j.1 then (1 : ℂ) else 0) := by
    ext a i j
    simp only [embedMap_apply, adMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    by_cases hi : i.1 < r
    · by_cases hj : j.1 < r
      · simp only [hi, hj, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_single (⟨j.1, hj⟩ : Fin r)]
        · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin r)]
          · simp
          · intro x _ hx
            have hne : x.1 ≠ i.1 := fun he ↦ hx (Fin.ext he)
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro y _ hy
          have hne : y.1 ≠ j.1 := fun he ↦ hy (Fin.ext he)
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp only [hi, hj, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : y.1 ≠ j.1 := by omega
        simp [hne]
    · simp only [hi, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have h0 : ∑ x : Fin r, star (if x.1 = i.1 then (1 : ℂ) else 0) * a x y = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : x.1 ≠ i.1 := by omega
        simp [hne]
      rw [h0, zero_mul]
  rw [heq]
  exact isPositiveMap_adMap _

lemma isPositiveMap_compressMap {r n : ℕ} (h : r ≤ n) :
    IsPositiveMap (compressMap h) := by
  intro a ha
  exact ha.submatrix (Fin.castLE h)

/-- Woronowicz's linear map `φ̂ : M_m ⊗_ℂ ℂ^n → ℂ^n`, `a ⊗ |η⟩ ↦ φ(a)|η⟩` (Section 4, L581–585). -/
def woronowiczHat {m n : ℕ} (φ : MatMap m n) :
    Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  TensorProduct.lift
    { toFun := fun a ↦ (φ a).mulVecLin
      map_add' := fun a b ↦ by ext η i; simp
      map_smul' := fun c a ↦ by ext η i; simp }

@[simp]
lemma woronowiczHat_tmul {m n : ℕ} (φ : MatMap m n)
    (a : Matrix (Fin m) (Fin m) ℂ) (η : Fin n → ℂ) :
    woronowiczHat φ (a ⊗ₜ[ℂ] η) = φ a *ᵥ η := by
  rfl

/-- Woronowicz's subspace `N_φ = span{a ⊗ |η⟩ : a ∈ M_m^+, φ(a)|η⟩ = 0}` (Section 4, L586–590). -/
def woronowiczSubspace {m n : ℕ} (φ : MatMap m n) :
    Submodule ℂ (Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] (Fin n → ℂ)) :=
  Submodule.span ℂ
    {t | ∃ (a : Matrix (Fin m) (Fin m) ℂ) (η : Fin n → ℂ),
      a.PosSemidef ∧ φ a *ᵥ η = 0 ∧ t = a ⊗ₜ[ℂ] η}

lemma woronowiczSubspace_def {m n : ℕ} (φ : MatMap m n) :
    woronowiczSubspace φ =
      Submodule.span ℂ
        {t | ∃ (a : Matrix (Fin m) (Fin m) ℂ) (η : Fin n → ℂ),
          a.PosSemidef ∧ φ a *ᵥ η = 0 ∧ t = a ⊗ₜ[ℂ] η} := by
  rfl

lemma woronowiczSubspace_le_ker_woronowiczHat {m n : ℕ} (φ : MatMap m n) :
    woronowiczSubspace φ ≤ LinearMap.ker (woronowiczHat φ) := by
  rw [woronowiczSubspace, Submodule.span_le]
  rintro t ⟨a, η, _, h0, rfl⟩
  simp [LinearMap.mem_ker, h0]

/-- A linear map `φ : M_m → M_n` is unital if `φ(I_m) = I_n`. -/
def IsUnitalMap {m n : ℕ} (φ : MatMap m n) : Prop :=
  φ 1 = 1

lemma isUnitalMap_def {m n : ℕ} (φ : MatMap m n) :
    IsUnitalMap φ = (φ 1 = 1) := by
  rfl

/-- A linear map `φ : M_m → M_n` is irreducible if the commutant of `range φ` consists solely of
scalar multiples of the identity matrix (Section 4, L613). -/
def IsIrreducibleMap {m n : ℕ} (φ : MatMap m n) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ a : Matrix (Fin m) (Fin m) ℂ, X * φ a = φ a * X) →
    ∃ c : ℂ, X = c • (1 : Matrix (Fin n) (Fin n) ℂ)

lemma isIrreducibleMap_def {m n : ℕ} (φ : MatMap m n) :
    IsIrreducibleMap φ =
      ∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ a : Matrix (Fin m) (Fin m) ℂ, X * φ a = φ a * X) →
        ∃ c : ℂ, X = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

end

end

end Papers.arxiv_2301_05788
