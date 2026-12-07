
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "An extended Gauss-Newton
   method for full waveform inversion", arXiv:2302.04124, https://arxiv.org/abs/2302.04124.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrix Identities and Inner Products for Extended Gauss-Newton FWI

This module formalizes Section 2 ("Notation and Preliminaries") of Ali Gholami,
*An extended Gauss-Newton method for full waveform inversion* (`arXiv:2302.04124v2`):

- Vector and Frobenius inner products and squared norms (`vecInner`, `vecNormSq`, `frobInner`,
  `frobNormSq`).
- **Equation (1)** (`diag_mul_diagonal_mul_transpose`, `diag_mul_diagonal_mul_conjTranspose`):
  the Hadamard–diagonal relation `[(A * diagonal u * Bᵀ)]_jj = [(A ⊙ B) *ᵥ u]_j`.
- **Equation (2)** (`guttman_identity`, `isUnit_sub_mul_inv_mul_iff`):
  Guttman's block-enlargement / push-through identity
  `(D - V * C⁻¹ * U)⁻¹ * V * C⁻¹ = D⁻¹ * V * (C - U * D⁻¹ * V)⁻¹`.
- **Equation (3)** (`guttman_push_through`, `inv_conjTranspose_mul_add_smul_mul_conjTranspose`):
  the damped push-through identity `(λ • 1 + V * U)⁻¹ * V = V * (λ • 1 + U * V)⁻¹`.
- Invertibility and positive-definiteness of damped Gramian matrices `Sᴴ * S + μ • 1` and
  `S * Sᴴ + μ • 1` for `μ > 0` (`posDef_mul_conjTranspose_add_smul_one`,
  `posDef_conjTranspose_mul_add_smul_one`, `isUnit_mul_conjTranspose_add_smul_one`,
  `isUnit_conjTranspose_mul_add_smul_one`).
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix
open scoped Matrix RCLike ComplexOrder

section InnerProducts

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-- Complex-conjugate Euclidean inner product `⟨u, v⟩ = uᴴ v` on finite-dimensional column
vectors (`EGN_final_2024.tex`, Section 2, line 130). -/
def vecInner (u v : n → 𝕜) : 𝕜 :=
  star u ⬝ᵥ v

/-- Squared Euclidean 2-norm `‖u‖₂² = ⟨u, u⟩` on finite-dimensional column vectors
(`EGN_final_2024.tex`, Section 2, line 130). -/
def vecNormSq (u : n → 𝕜) : ℝ :=
  ∑ i : n, ‖u i‖ ^ 2

/-- Frobenius inner product `⟨A, B⟩_F = trace(Aᴴ B)` on matrices
(`EGN_final_2024.tex`, Section 2, line 131). -/
def frobInner (A B : Matrix m n 𝕜) : 𝕜 :=
  (Aᴴ * B).trace

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i,j} ‖A i j‖²` on matrices
(`EGN_final_2024.tex`, Section 2, line 131). -/
def frobNormSq (A : Matrix m n 𝕜) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem vecInner_def (u v : n → 𝕜) :
    vecInner u v = star u ⬝ᵥ v := by
  unfold vecInner; rfl

@[simp]
theorem vecInner_apply (u v : n → 𝕜) :
    vecInner u v = ∑ i : n, star (u i) * v i := by
  unfold vecInner dotProduct; rfl

theorem vecInner_zero_left (v : n → 𝕜) :
    vecInner (0 : n → 𝕜) v = 0 := by
  simp [vecInner]

theorem vecInner_zero_right (u : n → 𝕜) :
    vecInner u (0 : n → 𝕜) = 0 := by
  simp [vecInner]

theorem vecInner_conj_symm (u v : n → 𝕜) :
    star (vecInner u v) = vecInner v u := by
  simp [vecInner, dotProduct, mul_comm]

theorem vecInner_self_eq_ofReal (u : n → 𝕜) :
    vecInner u u = ((vecNormSq u : ℝ) : 𝕜) := by
  simp only [vecInner_apply, vecNormSq, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_sum]

theorem vecNormSq_def (u : n → 𝕜) :
    vecNormSq u = ∑ i : n, ‖u i‖ ^ 2 := by
  unfold vecNormSq; rfl

theorem vecNormSq_nonneg (u : n → 𝕜) :
    0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSq_eq_zero_iff (u : n → 𝕜) :
    vecNormSq u = 0 ↔ u = 0 := by
  unfold vecNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [funext_iff]

theorem vecInner_add_left (u v w : n → 𝕜) :
    vecInner (u + v) w = vecInner u w + vecInner v w := by
  simp [vecInner, star_add, add_dotProduct]

theorem vecInner_add_right (u v w : n → 𝕜) :
    vecInner u (v + w) = vecInner u v + vecInner u w := by
  simp [vecInner, dotProduct_add]

theorem vecInner_sub_left (u v w : n → 𝕜) :
    vecInner (u - v) w = vecInner u w - vecInner v w := by
  simp [vecInner, star_sub, sub_dotProduct]

theorem vecInner_sub_right (u v w : n → 𝕜) :
    vecInner u (v - w) = vecInner u v - vecInner u w := by
  simp [vecInner, dotProduct_sub]

theorem vecInner_smul_left (c : 𝕜) (u v : n → 𝕜) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp [vecInner, star_smul, smul_dotProduct]

theorem vecInner_smul_right (c : 𝕜) (u v : n → 𝕜) :
    vecInner u (c • v) = c * vecInner u v := by
  simp [vecInner, dotProduct_smul]

theorem frobInner_def (A B : Matrix m n 𝕜) :
    frobInner A B = (Aᴴ * B).trace := by
  unfold frobInner; rfl

@[simp]
theorem frobInner_apply (A B : Matrix m n 𝕜) :
    frobInner A B = ∑ j : n, ∑ i : m, star (A i j) * B i j := by
  unfold frobInner
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem frobInner_zero_left (B : Matrix m n 𝕜) :
    frobInner (0 : Matrix m n 𝕜) B = 0 := by
  simp [frobInner]

theorem frobInner_zero_right (A : Matrix m n 𝕜) :
    frobInner A (0 : Matrix m n 𝕜) = 0 := by
  simp [frobInner]

theorem frobInner_conj_symm (A B : Matrix m n 𝕜) :
    star (frobInner A B) = frobInner B A := by
  simp only [frobInner_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

theorem frobInner_self_eq_ofReal (A : Matrix m n 𝕜) :
    frobInner A A = ((frobNormSq A : ℝ) : 𝕜) := by
  simp only [frobInner_apply, frobNormSq, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_sum]
  exact Finset.sum_comm

theorem frobNormSq_def (A : Matrix m n 𝕜) :
    frobNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  unfold frobNormSq; rfl

theorem frobNormSq_nonneg (A : Matrix m n 𝕜) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_eq_zero_iff (A : Matrix m n 𝕜) :
    frobNormSq A = 0 ↔ A = 0 := by
  unfold frobNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  simp only [Finset.mem_univ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    norm_eq_zero, forall_true_left]
  exact ⟨fun h => Matrix.ext h, fun h i j => by simp [h]⟩

theorem frobInner_add_left (A B C : Matrix m n 𝕜) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

theorem frobInner_add_right (A B C : Matrix m n 𝕜) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

theorem frobInner_sub_left (A B C : Matrix m n 𝕜) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem frobInner_sub_right (A B C : Matrix m n 𝕜) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

theorem frobInner_smul_left (c : 𝕜) (A B : Matrix m n 𝕜) :
    frobInner (c • A) B = star c * frobInner A B := by
  simp [frobInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]

theorem frobInner_smul_right (c : 𝕜) (A B : Matrix m n 𝕜) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Matrix.mul_smul, Matrix.trace_smul]

theorem frobInner_mul_left {k : Type*} [Fintype k] (S : Matrix k m 𝕜)
    (A : Matrix m n 𝕜) (B : Matrix k n 𝕜) :
    frobInner (S * A) B = frobInner A (Sᴴ * B) := by
  simp [frobInner, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem frobInner_mul_right {k : Type*} [Fintype k] (A : Matrix m n 𝕜)
    (U : Matrix k n 𝕜) (B : Matrix m k 𝕜) :
    frobInner (A * Uᵀ) B = frobInner A (B * U.map star) := by
  have hU : (Uᵀ)ᴴ = U.map star := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  simp only [frobInner, Matrix.conjTranspose_mul, hU]
  rw [Matrix.mul_assoc (U.map star) Aᴴ B, Matrix.trace_mul_comm (U.map star) (Aᴴ * B),
    ← Matrix.mul_assoc]

theorem frobNormSq_sub_eq (A B : Matrix m n 𝕜) :
    frobNormSq (A - B) =
      frobNormSq A - 2 * RCLike.re (frobInner A B) + frobNormSq B := by
  have h0 : ((frobNormSq (A - B) : ℝ) : 𝕜) =
      frobInner (A - B) (A - B) := (frobInner_self_eq_ofReal (A - B)).symm
  have h1 : frobInner (A - B) (A - B) =
      frobInner A A - frobInner A B - frobInner B A + frobInner B B := by
    simp only [frobInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.trace_sub]
    ring
  have hre := congrArg RCLike.re (h0.trans h1)
  simp only [RCLike.ofReal_re, map_add, map_sub, frobInner_self_eq_ofReal] at hre
  have hsym : RCLike.re (frobInner B A) = RCLike.re (frobInner A B) := by
    rw [← frobInner_conj_symm A B, RCLike.star_def, RCLike.conj_re]
  linarith

end InnerProducts

section HadamardDiagonal

variable {R m n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Equation (1)** (`EGN_final_2024.tex`, eq. `Hadamard_diag`, citing Horn & Johnson 1994,
p. 305): for `M × N` matrices `A, B` and an `N`-vector `u`, the `j`-th diagonal entry of
`A * diagonal u * Bᵀ` equals the `j`-th entry of `(A ⊙ B) *ᵥ u`. -/
theorem diag_mul_diagonal_mul_transpose (A B : Matrix m n R) (u : n → R) (j : m) :
    (A * Matrix.diagonal u * Bᵀ) j j = ((A ⊙ B) *ᵥ u) j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Matrix.hadamard_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Vector form of **Equation (1)** (`EGN_final_2024.tex`, eq. `Hadamard_diag`):
`Matrix.diag (A * diagonal u * Bᵀ) = (A ⊙ B) *ᵥ u`. -/
theorem diag_eq_hadamard_mulVec (A B : Matrix m n R) (u : n → R) :
    Matrix.diag (A * Matrix.diagonal u * Bᵀ) = (A ⊙ B) *ᵥ u := by
  ext j
  exact diag_mul_diagonal_mul_transpose A B u j

/-- Conjugate-transpose variant of **Equation (1)** over a `StarRing`:
`Matrix.diag (A * diagonal u * Bᴴ) = (A ⊙ B.map star) *ᵥ u`. -/
theorem diag_eq_hadamard_star_mulVec {S : Type*} [CommRing S] [StarRing S]
    (A B : Matrix m n S) (u : n → S) :
    Matrix.diag (A * Matrix.diagonal u * Bᴴ) = (A ⊙ B.map star) *ᵥ u := by
  have hBT : Bᴴ = (B.map star)ᵀ := by
    ext i k
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hBT]
  exact diag_eq_hadamard_mulVec A (B.map star) u

end HadamardDiagonal

section GuttmanIdentities

variable {R M N : Type*} [CommRing R] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Helper: `IsUnit` of `A⁻¹` when `IsUnit A` for matrices over a commutative ring. -/
private theorem isUnit_nonsing_inv_of_isUnit {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K R} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

/-- Bidirectional invertibility equivalence for Guttman's block-enlargement factors
(`EGN_final_2024.tex`, Section 2, line 149): when `C` and `D` are invertible,
`D - V * C⁻¹ * U` is invertible if and only if `C - U * D⁻¹ * V` is invertible. -/
theorem isUnit_sub_mul_inv_mul_iff {C : Matrix M M R} {D : Matrix N N R}
    (U : Matrix M N R) (V : Matrix N M R) (hC : IsUnit C) (hD : IsUnit D) :
    IsUnit (D - V * C⁻¹ * U) ↔ IsUnit (C - U * D⁻¹ * V) := by
  have h1 : D - V * C⁻¹ * U = D + (-V) * C⁻¹ * U := by
    rw [sub_eq_add_neg, Matrix.neg_mul, Matrix.neg_mul]
  have h2 : C - U * D⁻¹ * V = C + U * D⁻¹ * (-V) := by
    rw [sub_eq_add_neg, Matrix.mul_neg]
  rw [h1, h2]
  have hCinv : IsUnit C⁻¹ := isUnit_nonsing_inv_of_isUnit hC
  have hDinv : IsUnit D⁻¹ := isUnit_nonsing_inv_of_isUnit hD
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have heq := Matrix.isUnit_add_mul_mul_iff (-V) U hD hCinv
  rwa [Matrix.nonsing_inv_nonsing_inv C hCdet] at heq

/-- **Equation (2)** (`EGN_final_2024.tex`, eq. `Guttman_identity`, citing Guttman 1946):
for invertible `M × M` matrix `C` and `N × N` matrix `D` and rectangular matrices `U, V` such
that `D - V * C⁻¹ * U` and `C - U * D⁻¹ * V` are invertible,
`(D - V * C⁻¹ * U)⁻¹ * V * C⁻¹ = D⁻¹ * V * (C - U * D⁻¹ * V)⁻¹`. -/
theorem guttman_identity {C : Matrix M M R} {D : Matrix N N R}
    {U : Matrix M N R} {V : Matrix N M R}
    (hC : IsUnit C) (hD : IsUnit D)
    (hL : IsUnit (D - V * C⁻¹ * U)) (hR : IsUnit (C - U * D⁻¹ * V)) :
    (D - V * C⁻¹ * U)⁻¹ * V * C⁻¹ = D⁻¹ * V * (C - U * D⁻¹ * V)⁻¹ := by
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hLdet := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hRdet := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hmid : V * C⁻¹ * (C - U * D⁻¹ * V) = (D - V * C⁻¹ * U) * D⁻¹ * V := by
    calc V * C⁻¹ * (C - U * D⁻¹ * V)
        = V * (C⁻¹ * C) - V * C⁻¹ * U * D⁻¹ * V := by
            rw [Matrix.mul_sub, ← Matrix.mul_assoc V C⁻¹ C]
            simp only [Matrix.mul_assoc]
      _ = V - V * C⁻¹ * U * D⁻¹ * V := by
            rw [Matrix.nonsing_inv_mul C hCdet, Matrix.mul_one]
      _ = (D * D⁻¹) * V - V * C⁻¹ * U * D⁻¹ * V := by
            rw [Matrix.mul_nonsing_inv D hDdet, Matrix.one_mul]
      _ = (D - V * C⁻¹ * U) * D⁻¹ * V := by
            rw [Matrix.sub_mul, Matrix.sub_mul]
  calc (D - V * C⁻¹ * U)⁻¹ * V * C⁻¹
      = (D - V * C⁻¹ * U)⁻¹ * (V * C⁻¹ * ((C - U * D⁻¹ * V) * (C - U * D⁻¹ * V)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hRdet, Matrix.mul_one, Matrix.mul_assoc]
    _ = (D - V * C⁻¹ * U)⁻¹ * ((V * C⁻¹ * (C - U * D⁻¹ * V)) * (C - U * D⁻¹ * V)⁻¹) := by
          rw [Matrix.mul_assoc (V * C⁻¹)]
    _ = (D - V * C⁻¹ * U)⁻¹ * (((D - V * C⁻¹ * U) * D⁻¹ * V) * (C - U * D⁻¹ * V)⁻¹) := by
          rw [hmid]
    _ = ((D - V * C⁻¹ * U)⁻¹ * (D - V * C⁻¹ * U)) * (D⁻¹ * V * (C - U * D⁻¹ * V)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = D⁻¹ * V * (C - U * D⁻¹ * V)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hLdet, Matrix.one_mul]

/-- **Equation (3)** (`EGN_final_2024.tex`, eq. `Guttman_identity_sub`):
push-through identity `(λ • 1 + V * U)⁻¹ * V = V * (λ • 1 + U * V)⁻¹` for any invertible
scalar `λ : R` whenever `λ • 1 + V * U` and `λ • 1 + U * V` are invertible. -/
theorem guttman_push_through {U : Matrix M N R} {V : Matrix N M R} {lam : R}
    (hlam : IsUnit lam)
    (hL : IsUnit (lam • (1 : Matrix N N R) + V * U))
    (hR : IsUnit (lam • (1 : Matrix M M R) + U * V)) :
    (lam • (1 : Matrix N N R) + V * U)⁻¹ * V =
      V * (lam • (1 : Matrix M M R) + U * V)⁻¹ := by
  have hLdet := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hRdet := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have _ := hlam
  have hmid : V * (lam • (1 : Matrix M M R) + U * V) =
      (lam • (1 : Matrix N N R) + V * U) * V := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  calc (lam • (1 : Matrix N N R) + V * U)⁻¹ * V
      = (lam • (1 : Matrix N N R) + V * U)⁻¹ *
          (V * ((lam • (1 : Matrix M M R) + U * V) *
            (lam • (1 : Matrix M M R) + U * V)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hRdet, Matrix.mul_one]
    _ = (lam • (1 : Matrix N N R) + V * U)⁻¹ *
          ((V * (lam • (1 : Matrix M M R) + U * V)) *
            (lam • (1 : Matrix M M R) + U * V)⁻¹) := by
          rw [Matrix.mul_assoc V]
    _ = (lam • (1 : Matrix N N R) + V * U)⁻¹ *
          (((lam • (1 : Matrix N N R) + V * U) * V) *
            (lam • (1 : Matrix M M R) + U * V)⁻¹) := by
          rw [hmid]
    _ = ((lam • (1 : Matrix N N R) + V * U)⁻¹ * (lam • (1 : Matrix N N R) + V * U)) *
          (V * (lam • (1 : Matrix M M R) + U * V)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = V * (lam • (1 : Matrix M M R) + U * V)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hLdet, Matrix.one_mul]

end GuttmanIdentities

section PositiveDefiniteGramians

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}

/-- For `μ > 0`, the damped data-space Hessian `S * Sᴴ + (μ : 𝕜) • 1` is Hermitian
positive definite (`EGN_final_2024.tex`, Section 3.1, eq. `Hessians`). -/
theorem posDef_mul_conjTranspose_add_smul_one [Finite m] [Fintype n]
    [DecidableEq m] (S : Matrix m n 𝕜) {μ : ℝ} (hμ : 0 < μ) :
    (S * Sᴴ + (μ : 𝕜) • (1 : Matrix m m 𝕜)).PosDef := by
  classical
  have h1 : ((μ : 𝕜) • (1 : Matrix m m 𝕜) +
      ((1 : ℝ) : 𝕜) • (S * (1 : Matrix n n 𝕜) * Sᴴ)).PosDef :=
    Matrix.PosSemidef.posDef_smul_one_add_smul_mul_conjTranspose hμ zero_le_one
      Matrix.PosSemidef.one S
  simpa [add_comm] using h1

/-- For `μ > 0`, the damped normal-equation matrix `Sᴴ * S + (μ : 𝕜) • 1` is Hermitian
positive definite (`EGN_final_2024.tex`, Section 3.1, line 259). -/
theorem posDef_conjTranspose_mul_add_smul_one [Fintype m] [Finite n]
    [DecidableEq n] (S : Matrix m n 𝕜) {μ : ℝ} (hμ : 0 < μ) :
    (Sᴴ * S + (μ : 𝕜) • (1 : Matrix n n 𝕜)).PosDef := by
  simpa using posDef_mul_conjTranspose_add_smul_one Sᴴ hμ

/-- Invertibility (`IsUnit`) of `S * Sᴴ + (μ : 𝕜) • 1` for `μ > 0` (`[RCLike 𝕜]`). -/
theorem isUnit_mul_conjTranspose_add_smul_one [Fintype m] [Fintype n] [DecidableEq m]
    (S : Matrix m n 𝕜) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (S * Sᴴ + (μ : 𝕜) • (1 : Matrix m m 𝕜)) := by
  classical
  have h1 : IsUnit ((μ : 𝕜) • (1 : Matrix m m 𝕜) +
      ((1 : ℝ) : 𝕜) • (S * (1 : Matrix n n 𝕜) * Sᴴ)) :=
    Matrix.PosSemidef.isUnit_smul_one_add_smul_mul_conjTranspose hμ zero_le_one
      Matrix.PosSemidef.one S
  simpa [add_comm] using h1

/-- Invertibility (`IsUnit`) of `Sᴴ * S + (μ : 𝕜) • 1` for `μ > 0` (`[RCLike 𝕜]`). -/
theorem isUnit_conjTranspose_mul_add_smul_one [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m n 𝕜) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (Sᴴ * S + (μ : 𝕜) • (1 : Matrix n n 𝕜)) := by
  simpa using isUnit_mul_conjTranspose_add_smul_one Sᴴ hμ

/-- Right-to-left push-through for damped Gramians (`EGN_final_2024.tex`, eq. `Guttman_identity_sub`
applied in eq. `dm_ext` → `Delta_m`):
`(Sᴴ * S + (μ : 𝕜) • 1)⁻¹ * Sᴴ = Sᴴ * (S * Sᴴ + (μ : 𝕜) • 1)⁻¹`. -/
theorem inv_conjTranspose_mul_add_smul_mul_conjTranspose [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (S : Matrix m n 𝕜) {μ : ℝ} (hμ : 0 < μ) :
    (Sᴴ * S + (μ : 𝕜) • (1 : Matrix n n 𝕜))⁻¹ * Sᴴ =
      Sᴴ * (S * Sᴴ + (μ : 𝕜) • (1 : Matrix m m 𝕜))⁻¹ := by
  have hL : IsUnit ((μ : 𝕜) • (1 : Matrix n n 𝕜) + Sᴴ * S) := by
    rw [add_comm]; exact isUnit_conjTranspose_mul_add_smul_one S hμ
  have hR : IsUnit ((μ : 𝕜) • (1 : Matrix m m 𝕜) + S * Sᴴ) := by
    rw [add_comm]; exact isUnit_mul_conjTranspose_add_smul_one S hμ
  have hlam : IsUnit (μ : 𝕜) := Ne.isUnit (RCLike.ofReal_ne_zero.mpr hμ.ne')
  have hpt := guttman_push_through (U := S) (V := Sᴴ) hlam hL hR
  simpa [add_comm] using hpt

/-- Left-to-right push-through for damped Gramians (`EGN_final_2024.tex`, eq. `Guttman_identity_sub`
applied to `U` in eq. `dm_ext` → `Delta_m`):
`U * (Uᴴ * U + (μ : 𝕜) • 1)⁻¹ = (U * Uᴴ + (μ : 𝕜) • 1)⁻¹ * U`. -/
theorem mul_inv_conjTranspose_mul_add_smul [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix m n 𝕜) {μ : ℝ} (hμ : 0 < μ) :
    U * (Uᴴ * U + (μ : 𝕜) • (1 : Matrix n n 𝕜))⁻¹ =
      (U * Uᴴ + (μ : 𝕜) • (1 : Matrix m m 𝕜))⁻¹ * U := by
  have hL : IsUnit ((μ : 𝕜) • (1 : Matrix m m 𝕜) + U * Uᴴ) := by
    rw [add_comm]; exact isUnit_mul_conjTranspose_add_smul_one U hμ
  have hR : IsUnit ((μ : 𝕜) • (1 : Matrix n n 𝕜) + Uᴴ * U) := by
    rw [add_comm]; exact isUnit_conjTranspose_mul_add_smul_one U hμ
  have hlam : IsUnit (μ : 𝕜) := Ne.isUnit (RCLike.ofReal_ne_zero.mpr hμ.ne')
  have hpt := guttman_push_through (U := Uᴴ) (V := U) hlam hL hR
  simpa [add_comm] using hpt.symm

end PositiveDefiniteGramians

end Papers.arxiv_2302_04124
