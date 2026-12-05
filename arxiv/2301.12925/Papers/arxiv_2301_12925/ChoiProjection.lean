module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2301_12925.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Diamond-to-Choi Operator-Norm Reduction and Choi-State Projection (`arXiv:2301.12925`)

This module establishes:
1. Operator-norm inequalities for Kronecker products, density matrices, and Loewner order.
2. **Lemma 3.2 (`lem: diamond infty`, `main.tex:591-617`)** (`diamondDist_le_mul_choi_opNorm`):
   `diamondDist N₁ N₂ ≤ din * dout * ‖choiState N₁ - choiState N₂‖`.
3. Compactness of the Choi-state set and operator-norm projection `projectToChoiState`.
4. Measurable countable grid quantization `gridEncode` / `gridDecode` for measurable selection.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators MatrixOrder

section MatrixOpNormHelpers

/-- The `L2` operator norm of the identity matrix is at most `1`. -/
theorem opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix n n ℂ) v = v := by
    ext i; simp
  rw [h1, one_mul]

private theorem opNorm_kronecker_one_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) :
    ‖A ⊗ₖ (1 : Matrix β β ℂ)‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v‖ ^ 2 ≤
      (‖A‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type,
      Finset.sum_comm (f := fun a b ↦
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v).ofLp (a, b)‖ ^ 2),
      Finset.sum_comm (f := fun a b ↦ ‖v.ofLp (a, b)‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    let wb : EuclideanSpace ℂ α := WithLp.toLp 2 (fun a ↦ v.ofLp (a, b))
    have hmul : ∑ a : α, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix β β ℂ)) v).ofLp (a, b)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A wb‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2
      change ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v.ofLp) (a, b) = (A *ᵥ wb.ofLp) a
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, wb]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hwb : ∑ a : α, ‖v.ofLp (a, b)‖ ^ 2 = ‖wb‖ ^ 2 := (EuclideanSpace.norm_sq_eq wb).symm
    rw [hmul, hwb, ← mul_pow]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A wb‖ ≤ ‖A‖ * ‖wb‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ wb
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v),
    mul_nonneg (norm_nonneg A) (norm_nonneg v)]

private theorem opNorm_one_kronecker_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (B : Matrix β β ℂ) :
    ‖(1 : Matrix α α ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ B) v‖ ^ 2 ≤
      (‖B‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    let wa : EuclideanSpace ℂ β := WithLp.toLp 2 (fun b ↦ v.ofLp (a, b))
    have hmul : ∑ b : β, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((1 : Matrix α α ℂ) ⊗ₖ B) v).ofLp (a, b)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B wa‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 2
      change (((1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ v.ofLp) (a, b) = (B *ᵥ wa.ofLp) b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, wa]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hwa : ∑ b : β, ‖v.ofLp (a, b)‖ ^ 2 = ‖wa‖ ^ 2 := (EuclideanSpace.norm_sq_eq wa).symm
    rw [hmul, hwa, ← mul_pow]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B wa‖ ≤ ‖B‖ * ‖wa‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ wa
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ B) v),
    mul_nonneg (norm_nonneg B) (norm_nonneg v)]

/-- Submultiplicativity of the `L2` operator norm under Kronecker products. -/
theorem opNorm_kronecker_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have heq : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [heq]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (opNorm_kronecker_one_le A) (opNorm_one_kronecker_le B) (norm_nonneg _)
      (norm_nonneg _))

private theorem abs_eigenvalue_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : n) : |hH.eigenvalues k| ≤ ‖H‖ := by
  let v := hH.eigenvectorBasis k
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) H v = (hH.eigenvalues k : ℂ) • v := by
    ext i
    change (H *ᵥ v.ofLp) i = (hH.eigenvalues k : ℂ) * v.ofLp i
    have h := congrFun (hH.mulVec_eigenvectorBasis k) i
    simpa [v, Complex.real_smul] using h
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H v‖ ≤ ‖H‖ * ‖v‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm _ v
  rw [hmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one, mul_one] at hle
  exact hle

private theorem opNorm_hermitian_le_of_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (heig : ∀ k : n, |hH.eigenvalues k| ≤ M) : ‖H‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  let b := hH.eigenvectorBasis
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [mul_pow]
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H v‖ ^ 2 =
        ∑ k : n, ‖@inner ℂ _ _ (b k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H v)‖ ^ 2 := by
      simpa using (b.sum_sq_norm_inner_right (Matrix.toEuclideanCLM (𝕜 := ℂ) H v)).symm
    have hv : ‖v‖ ^ 2 = ∑ k : n, ‖@inner ℂ _ _ (b k) v‖ ^ 2 := by
      simpa using (b.sum_sq_norm_inner_right v).symm
    rw [hnorm, hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hinner : @inner ℂ _ _ (b k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H v) =
        (hH.eigenvalues k : ℂ) * @inner ℂ _ _ (b k) v := by
      have hadj : @inner ℂ _ _ (b k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H v) =
          @inner ℂ _ _ (Matrix.toEuclideanCLM (𝕜 := ℂ) H (b k)) v := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
        rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
          dotProduct_comm, hH.eq]
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) H (b k) = (hH.eigenvalues k : ℂ) • b k := by
        ext i
        change (H *ᵥ (b k).ofLp) i = (hH.eigenvalues k : ℂ) * (b k).ofLp i
        have h := congrFun (hH.mulVec_eigenvectorBasis k) i
        simpa [b, Complex.real_smul] using h
      rw [hadj, hmul, inner_smul_left]
      simp [Complex.conj_ofReal]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (heig k) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) H v), mul_nonneg hM (norm_nonneg v)]

/-- Every density matrix has `L2` operator norm at most `1`. -/
theorem opNorm_le_one_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : ‖ρ‖ ≤ 1 := by
  have hH := hρ.posSemidef.isHermitian
  have htr : ∑ k : n, hH.eigenvalues k = 1 := by
    have h := congrArg Complex.re hρ.trace_eq_one
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum, Complex.one_re] at h
    simpa using h
  refine opNorm_hermitian_le_of_eigenvalues_le hH zero_le_one fun k ↦ ?_
  have hnn := hρ.posSemidef.eigenvalues_nonneg k
  rw [abs_of_nonneg hnn, ← htr]
  exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k)

/-- Monotonicity of the `L2` operator norm on positive semidefinite matrices. -/
theorem opNorm_le_of_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hPQ : P ≤ Q) : ‖P‖ ≤ ‖Q‖ := by
  have hH := hP.isHermitian
  refine opNorm_hermitian_le_of_eigenvalues_le hH (norm_nonneg Q) fun k ↦ ?_
  have hnn := hP.eigenvalues_nonneg k
  rw [abs_of_nonneg hnn]
  let v := hH.eigenvectorBasis k
  have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  have hvdot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hre : (star v.ofLp ⬝ᵥ v.ofLp).re = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv1, one_pow] at h
      rw [h]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have him : (star v.ofLp ⬝ᵥ v.ofLp).im = 0 := by
      simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    exact Complex.ext (by rw [hre, Complex.one_re]) (by rw [him, Complex.one_im])
  have hPval : (star v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)).re = hH.eigenvalues k := by
    rw [hH.mulVec_eigenvectorBasis k, dotProduct_smul, hvdot, Complex.real_smul, mul_one,
      Complex.ofReal_re]
  have hdiff := (Matrix.le_iff.mp hPQ).re_dotProduct_nonneg v.ofLp
  simp only [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
  have hQval : (star v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)).re ≤ ‖Q‖ := by
    have h1 : (star v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)).re ≤ ‖star v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)‖ :=
      Complex.re_le_norm _
    have h2 : star v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) =
        @inner ℂ _ _ v (Matrix.toEuclideanCLM (𝕜 := ℂ) Q v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
    rw [h2] at h1
    have hcs : ‖@inner ℂ _ _ v (Matrix.toEuclideanCLM (𝕜 := ℂ) Q v)‖ ≤
        ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q v‖ := norm_inner_le_norm v _
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q v‖ ≤ ‖Q‖ * ‖v‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ v
    rw [hv1, one_mul] at hcs
    rw [hv1, mul_one] at hop
    rw [h2]
    exact h1.trans (hcs.trans hop)
  linarith

/-- Operator Cauchy–Schwarz bound `(A - B - C)² ≤ 3 (A² + B² + C²)` for Hermitian matrices. -/
theorem sq_sub_sub_le_three_sum_sq {n : Type*} [Fintype n]
    {A B C : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (A - B - C) * (A - B - C) ≤ (3 : ℝ) • (A * A + B * B + C * C) := by
  rw [Matrix.le_iff]
  have hident : (3 : ℝ) • (A * A + B * B + C * C) - (A - B - C) * (A - B - C) =
      (A + B) * (A + B)ᴴ + (A + C) * (A + C)ᴴ + (B - C) * (B - C)ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      hA.eq, hB.eq, hC.eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Complex.real_smul]
    have h1 : ∀ k : n,
        (3 : ℂ) * (A i k * A k j + B i k * B k j + C i k * C k j) -
          (A i k - B i k - C i k) * (A k j - B k j - C k j) =
        (A i k + B i k) * (A k j + B k j) + (A i k + C i k) * (A k j + C k j) +
          (B i k - C i k) * (B k j - C k j) := fun k ↦ by ring
    calc (3 : ℂ) * (∑ k, A i k * A k j + ∑ k, B i k * B k j + ∑ k, C i k * C k j) -
          ∑ k, (A i k - B i k - C i k) * (A k j - B k j - C k j)
        = ∑ k, ((3 : ℂ) * (A i k * A k j + B i k * B k j + C i k * C k j) -
            (A i k - B i k - C i k) * (A k j - B k j - C k j)) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ k, ((A i k + B i k) * (A k j + B k j) + (A i k + C i k) * (A k j + C k j) +
            (B i k - C i k) * (B k j - C k j)) := Finset.sum_congr rfl fun k _ ↦ h1 k
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [hident]
  exact ((Matrix.posSemidef_self_mul_conjTranspose (A + B)).add
    (Matrix.posSemidef_self_mul_conjTranspose (A + C))).add
    (Matrix.posSemidef_self_mul_conjTranspose (B - C))

end MatrixOpNormHelpers

section Lemma32AndProjection

private theorem tensorIdMap_mul_kronecker_one {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (A : Matrix (Fin din) (Fin din) ℂ)
    (X : Matrix (Fin din × Fin din) (Fin din × Fin din) ℂ) :
    tensorIdMap (Fin din) Φ
      ((A ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ)) * X *
        (Aᴴ ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ))) =
      (A ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)) * tensorIdMap (Fin din) Φ X *
        (Aᴴ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  have hblock : (Matrix.of fun r s : Fin din ↦
      ((A ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ)) * X *
        (Aᴴ ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ))) (a, r) (c, s)) =
      ∑ p : Fin din, ∑ q : Fin din,
        (A a p * star (A c q)) • Matrix.of (fun r s : Fin din ↦ X (p, r) (q, s)) := by
    ext r s
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [tensorIdMap_apply, hblock, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, tensorIdMap_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Lemma 3.2 (`lem: diamond infty`, `main.tex:591-617`)**:
for any two quantum channels `N₁, N₂ : QuantumChannel din dout`,
`diamondDist N₁ N₂ ≤ din * dout * ‖choiState N₁ - choiState N₂‖`. -/
theorem diamondDist_le_mul_choi_opNorm {din dout : ℕ}
    (N₁ N₂ : QuantumChannel din dout) :
    diamondDist N₁ N₂ ≤ (din : ℝ) * (dout : ℝ) * ‖choiState N₁ - choiState N₂‖ := by
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · have hEq : N₁ = N₂ := by
      ext ρ y y'
      have h0 : ρ = 0 := by ext i; exact Fin.elim0 i
      change N₁.toLinearMap ρ y y' = N₂.toLinearMap ρ y y'
      rw [h0, map_zero, map_zero]
    rw [hEq, diamondDist_self]; simp
  refine diamondDist_le_of_forall_pureState hdin N₁ N₂ fun φ hφ ↦ ?_
  let A : Matrix (Fin din) (Fin din) ℂ :=
    Matrix.of fun i j ↦ ((Real.sqrt (din : ℝ) : ℝ) : ℂ) * φ.ofLp (i, j)
  have hpure_eq : pureState φ =
      (A ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ)) * pureState (maxEntangled (Fin din)) *
        (Aᴴ ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ)) := by
    have hsq : ((Real.sqrt (din : ℝ) : ℝ) : ℂ) * (((Real.sqrt (din : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hdin)),
        Complex.ofReal_one]
    have hsq' : (((Real.sqrt (din : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (din : ℝ) : ℝ) : ℂ) = 1 := by
      rw [mul_comm, hsq]
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [pureState_apply, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, pureState_apply, maxEntangled_apply,
      Fintype.card_fin, apply_ite (starRingEnd ℂ), map_zero, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, A,
      Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_eq_single l]
    · simp only [ite_true]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      calc φ.ofLp (i, j) * (starRingEnd ℂ) (φ.ofLp (k, l))
          = (((Real.sqrt (din : ℝ) : ℝ) : ℂ) * (((Real.sqrt (din : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt (din : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (din : ℝ) : ℝ) : ℂ)) *
            (φ.ofLp (i, j) * (starRingEnd ℂ) (φ.ofLp (k, l))) := by
            rw [hsq, hsq', one_mul, one_mul]
        _ = _ := by ring
    · intro x _ hxl
      simp [hxl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htrAA : (A * Aᴴ).trace = (din : ℂ) := by
    rw [Matrix.trace]
    have hsum : ∑ i : Fin din, (A * Aᴴ) i i =
        (din : ℂ) * ∑ i : Fin din, ∑ j : Fin din, ((‖φ.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [A, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have hsq : ((Real.sqrt (din : ℝ) : ℝ) : ℂ) * ((Real.sqrt (din : ℝ) : ℝ) : ℂ) = (din : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      have hnorm : φ.ofLp (i, j) * (starRingEnd ℂ) (φ.ofLp (i, j)) =
          ((‖φ.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      calc ((Real.sqrt (din : ℝ) : ℝ) : ℂ) * φ.ofLp (i, j) *
            (((Real.sqrt (din : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (φ.ofLp (i, j)))
          = (((Real.sqrt (din : ℝ) : ℝ) : ℂ) * ((Real.sqrt (din : ℝ) : ℝ) : ℂ)) *
            (φ.ofLp (i, j) * (starRingEnd ℂ) (φ.ofLp (i, j))) := by ring
        _ = (din : ℂ) * ((‖φ.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hnorm]
    change ∑ i : Fin din, (A * Aᴴ) i i = (din : ℂ)
    rw [hsum]
    have hnorm1 : ∑ i : Fin din, ∑ j : Fin din, ((‖φ.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hp : ∑ i : Fin din, ∑ j : Fin din, ((‖φ.ofLp (i, j)‖ ^ 2 : ℝ) : ℂ) =
          ∑ p : Fin din × Fin din, ((‖φ.ofLp p‖ ^ 2 : ℝ) : ℂ) :=
        (Fintype.sum_prod_type fun p : Fin din × Fin din ↦ ((‖φ.ofLp p‖ ^ 2 : ℝ) : ℂ)).symm
      rw [hp, ← Complex.ofReal_sum]
      have hsq := EuclideanSpace.norm_sq_eq φ
      rw [hφ, one_pow] at hsq
      rw [← hsq, Complex.ofReal_one]
    rw [hnorm1, mul_one]
  let J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ := choiState N₁ - choiState N₂
  have hJ_herm : J.IsHermitian :=
    (isChoiState_choiState N₁).posSemidef.isHermitian.sub
      (isChoiState_choiState N₂).posSemidef.isHermitian
  let K : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
    A ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)
  have hrew : tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) (pureState φ) =
      K * J * Kᴴ := by
    rw [hpure_eq, tensorIdMap_mul_kronecker_one, tensorIdMap_sub]
    have hKH : Kᴴ = Aᴴ ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ) := by
      simp [K, Matrix.conjTranspose_kronecker]
    have hchoi : ∀ N : QuantumChannel din dout,
        choiState N = tensorIdMap (Fin din) N.toLinearMap (pureState (maxEntangled (Fin din))) := by
      intro N
      ext ⟨i, y⟩ ⟨j, y'⟩
      rw [choiState_eq_choiMatrix, choiMatrix_apply, tensorIdMap_apply]
      have hblk : (Matrix.of fun a b : Fin din ↦
          (pureState (maxEntangled (Fin din))) (i, a) (j, b)) =
          ((din : ℂ)⁻¹) • Matrix.single i j (1 : ℂ) := by
        have hsq' : (((Real.sqrt (din : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (din : ℝ))⁻¹ : ℝ) : ℂ) = (din : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_inv, Complex.ofReal_natCast]
        ext a b
        simp only [Matrix.of_apply, pureState_apply, maxEntangled_apply, Fintype.card_fin,
          Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Complex.star_def,
          apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
        by_cases hia : i = a <;> by_cases hjb : j = b
        · subst hia; subst hjb
          simp only [ite_true, and_self, mul_one]
          simpa [Complex.ofReal_inv] using hsq'
        · simp [hia, hjb]
        · simp [hia]
        · simp [hia]
      rw [hblk, map_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [K, J, hchoi N₁, hchoi N₂, hKH]
  rw [hrew]
  have hJ_decomp : J = ∑ k : Fin din × Fin dout,
      (hJ_herm.eigenvalues k : ℂ) • pureState (hJ_herm.eigenvectorBasis k) := by
    have hspec := hJ_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext p q
    have hpq := congrFun (congrFun hspec p) q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.sum_apply,
      Matrix.smul_apply, pureState_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hpq ⊢
    rw [hpq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
    change (hJ_herm.eigenvectorBasis k).ofLp p * (hJ_herm.eigenvalues k : ℂ) *
        star ((hJ_herm.eigenvectorBasis k).ofLp q) =
      (hJ_herm.eigenvalues k : ℂ) * ((hJ_herm.eigenvectorBasis k).ofLp p *
        star ((hJ_herm.eigenvectorBasis k).ofLp q))
    ring
  have hsum_proj : ∑ k : Fin din × Fin dout, pureState (hJ_herm.eigenvectorBasis k) = 1 := by
    have hU := Matrix.mem_unitaryGroup_iff.mp hJ_herm.eigenvectorUnitary.2
    ext p q
    have hpq := congrFun (congrFun hU p) q
    simp only [Matrix.sum_apply, pureState_apply, Matrix.mul_apply, Matrix.star_apply] at hpq ⊢
    rw [← hpq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hmul_decomp : K * J * Kᴴ = ∑ k : Fin din × Fin dout,
      (hJ_herm.eigenvalues k : ℂ) • (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ) := by
    conv_lhs => rw [hJ_decomp]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have htri : ∀ s : Finset (Fin din × Fin dout),
      (∑ k ∈ s, (hJ_herm.eigenvalues k : ℂ) •
        (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ)).traceNorm ≤
      ∑ k ∈ s, |hJ_herm.eigenvalues k| *
        (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ).traceNorm := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hpsd_term : ∀ k : Fin din × Fin dout,
      (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ).PosSemidef := fun k ↦
    (posSemidef_pureState (hJ_herm.eigenvectorBasis k)).mul_mul_conjTranspose_same K
  calc (K * J * Kᴴ).traceNorm
      ≤ ∑ k : Fin din × Fin dout, |hJ_herm.eigenvalues k| *
          (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ).traceNorm := by
        rw [hmul_decomp]; exact htri univ
    _ ≤ ∑ k : Fin din × Fin dout, ‖J‖ *
          (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ).traceNorm :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (abs_eigenvalue_le_opNorm hJ_herm k) (Matrix.traceNorm_nonneg _)
    _ = ‖J‖ * ∑ k : Fin din × Fin dout,
          (K * pureState (hJ_herm.eigenvectorBasis k) * Kᴴ).trace.re := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ posSemidef_traceNorm_eq_re_trace (hpsd_term k)
    _ = ‖J‖ * (K * Kᴴ).trace.re := by
        congr 1
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
          hsum_proj, Matrix.mul_one]
    _ = (din : ℝ) * (dout : ℝ) * ‖J‖ := by
        have hKK : K * Kᴴ = (A * Aᴴ) ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ) := by
          simp [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
        rw [hKK, Matrix.trace_kronecker, htrAA, Matrix.trace_one, Fintype.card_fin]
        simp [mul_comm]

private theorem cont_sum_choi {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isCompact_isChoiState (din dout : ℕ) :
    IsCompact {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ |
      IsChoiState din dout J} := by
  have hclosed_psd : IsClosed {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ |
      J.PosSemidef} := by
    have heq : {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ | J.PosSemidef} =
        {J | Jᴴ = J} ∩ ⋂ v : Fin din × Fin dout → ℂ, {J | 0 ≤ (star v ⬝ᵥ (J *ᵥ v)).re} := by
      ext J
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hJ
        refine ⟨hJ.isHermitian.eq, fun v ↦ ?_⟩
        simpa [RCLike.re_to_complex] using hJ.re_dotProduct_nonneg v
      · rintro ⟨hH, hv⟩
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hH, fun v ↦ ?_⟩
        rw [Complex.nonneg_iff]
        refine ⟨hv v, ?_⟩
        have him := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
        rw [RCLike.im_to_complex] at him
        exact him.symm
    rw [heq]
    have hcont_ct : Continuous (fun J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦ Jᴴ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    refine (isClosed_eq hcont_ct continuous_id).inter (isClosed_iInter fun v ↦ ?_)
    have hcont_v : Continuous (fun J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
        (star v ⬝ᵥ (J *ᵥ v)).re) := by
      have hdot : (fun J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
          star v ⬝ᵥ (J *ᵥ v)) = fun J ↦ ∑ i, ∑ j, star (v i) * (J i j * v j) := by
        funext J
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rfl
      refine Complex.continuous_re.comp ?_
      rw [hdot]
      refine cont_sum_choi univ _ fun i _ ↦ cont_sum_choi univ _ fun j _ ↦ ?_
      have hent : Continuous (fun J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦ J i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact continuous_const.mul (hent.mul continuous_const)
    exact isClosed_le continuous_const hcont_v
  have hclosed_pt : IsClosed {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ |
      partialTraceRight J = ((din : ℂ)⁻¹) • (1 : Matrix (Fin din) (Fin din) ℂ)} := by
    have hcont_pt : Continuous (fun J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
        partialTraceRight J) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have hpt : (fun J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
          partialTraceRight J i j) = fun J ↦ ∑ y : Fin dout, J (i, y) (j, y) :=
        funext fun J ↦ partialTraceRight_apply J i j
      rw [hpt]
      exact cont_sum_choi (M := ℂ) univ _ fun y _ ↦
        (continuous_apply (j, y)).comp (continuous_apply (i, y))
    exact isClosed_eq hcont_pt continuous_const
  have hclosed : IsClosed {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ |
      IsChoiState din dout J} := by
    have heq : {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ | IsChoiState din dout J} =
        {J | J.PosSemidef} ∩
          {J | partialTraceRight J = ((din : ℂ)⁻¹) • (1 : Matrix (Fin din) (Fin din) ℂ)} := by
      ext J
      exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]
    exact hclosed_psd.inter hclosed_pt
  have hbdd : Bornology.IsBounded {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ |
      IsChoiState din dout J} := by
    rcases Nat.eq_zero_or_pos din with rfl | hdin
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨0, fun J _ ↦ ?_⟩
      have h0 : J = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
      simp [h0]
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun J hJ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact opNorm_le_one_of_isDensityMatrix (hJ.isDensityMatrix hdin)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private theorem exists_nearest_choiState {din dout : ℕ} (hdout : 0 < dout)
    (Jhat : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    ∃ J₀ ∈ {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ | IsChoiState din dout J},
      IsMinOn (fun J ↦ ‖J - Jhat‖)
        {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ | IsChoiState din dout J} J₀ :=
  (isCompact_isChoiState din dout).exists_isMinOn
    ⟨choiState (depolarizingChannel din dout hdout),
      isChoiState_choiState (depolarizingChannel din dout hdout)⟩
    (continuous_id.sub continuous_const).norm.continuousOn

/-- Nearest valid Choi state to an arbitrary matrix `Jhat` in operator norm
(`main.tex:640`). -/
noncomputable def projectToChoiState {din dout : ℕ} (hdout : 0 < dout)
    (Jhat : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  Classical.choose (exists_nearest_choiState hdout Jhat)

/-- `projectToChoiState hdout Jhat` is a valid Choi state. -/
theorem isChoiState_projectToChoiState {din dout : ℕ} (hdout : 0 < dout)
    (Jhat : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    IsChoiState din dout (projectToChoiState hdout Jhat) :=
  (Classical.choose_spec (exists_nearest_choiState hdout Jhat)).1

/-- Near-optimality of `projectToChoiState` in operator norm: `‖P(Jhat) - J‖ ≤ 2 ‖Jhat - J‖`. -/
theorem opNorm_projectToChoiState_sub_le {din dout : ℕ} (hdout : 0 < dout)
    (Jhat : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)
    {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ} (hJ : IsChoiState din dout J) :
    ‖projectToChoiState hdout Jhat - J‖ ≤ 2 * ‖Jhat - J‖ := by
  have hmin : ‖projectToChoiState hdout Jhat - Jhat‖ ≤ ‖J - Jhat‖ :=
    (Classical.choose_spec (exists_nearest_choiState hdout Jhat)).2 hJ
  have htri : ‖projectToChoiState hdout Jhat - J‖ ≤
      ‖projectToChoiState hdout Jhat - Jhat‖ + ‖Jhat - J‖ := by
    have : projectToChoiState hdout Jhat - J =
        (projectToChoiState hdout Jhat - Jhat) + (Jhat - J) := by abel
    rw [this]
    exact norm_add_le _ _
  have hsymm : ‖J - Jhat‖ = ‖Jhat - J‖ := norm_sub_rev J Jhat
  linarith

end Lemma32AndProjection

section GridQuantization

/-- Entrywise `η`-grid quantization of a complex matrix into `ℤ × ℤ`. -/
noncomputable def gridEncode {din dout : ℕ} (η : ℝ)
    (M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ :=
  fun p q ↦ (⌊(M p q).re / η⌋, ⌊(M p q).im / η⌋)

/-- Reconstruction of a complex matrix from its `η`-grid quantization. -/
noncomputable def gridDecode {din dout : ℕ} (η : ℝ)
    (g : Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  Matrix.of fun p q ↦ ⟨((g p q).1 : ℝ) * η, ((g p q).2 : ℝ) * η⟩

/-- Operator-norm approximation error of `η`-grid quantization. -/
theorem opNorm_gridDecode_gridEncode_sub_le {din dout : ℕ} {η : ℝ} (hη : 0 < η)
    (M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) :
    ‖gridDecode η (gridEncode η M) - M‖ ≤ 2 * (din : ℝ) * (dout : ℝ) * η := by
  refine (opNorm_le_frobNorm _).trans ?_
  rw [frobNorm_eq_sqrt_sum_normSq]
  have hsq : ∑ p : Fin din × Fin dout, ∑ q : Fin din × Fin dout,
      Complex.normSq ((gridDecode η (gridEncode η M) - M) p q) ≤
      (2 * (din : ℝ) * (dout : ℝ) * η) ^ 2 := by
    have hent : ∀ p q : Fin din × Fin dout,
        Complex.normSq ((gridDecode η (gridEncode η M) - M) p q) ≤ 2 * η ^ 2 := fun p q ↦ by
      rw [Matrix.sub_apply, Complex.normSq_apply]
      have hre_le : |(gridDecode η (gridEncode η M) p q - M p q).re| ≤ η := by
        simp only [gridDecode, gridEncode, Matrix.of_apply, Complex.sub_re]
        have h1 : ((⌊(M p q).re / η⌋ : ℝ)) ≤ (M p q).re / η := Int.floor_le _
        have h2 : (M p q).re / η < (⌊(M p q).re / η⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h1' : (⌊(M p q).re / η⌋ : ℝ) * η ≤ (M p q).re := (le_div_iff₀ hη).mp h1
        have h2' : (M p q).re < ((⌊(M p q).re / η⌋ : ℝ) + 1) * η := (div_lt_iff₀ hη).mp h2
        rw [abs_le]
        constructor <;> linarith
      have him_le : |(gridDecode η (gridEncode η M) p q - M p q).im| ≤ η := by
        simp only [gridDecode, gridEncode, Matrix.of_apply, Complex.sub_im]
        have h1 : ((⌊(M p q).im / η⌋ : ℝ)) ≤ (M p q).im / η := Int.floor_le _
        have h2 : (M p q).im / η < (⌊(M p q).im / η⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h1' : (⌊(M p q).im / η⌋ : ℝ) * η ≤ (M p q).im := (le_div_iff₀ hη).mp h1
        have h2' : (M p q).im < ((⌊(M p q).im / η⌋ : ℝ) + 1) * η := (div_lt_iff₀ hη).mp h2
        rw [abs_le]
        constructor <;> linarith
      have hre_sq : (gridDecode η (gridEncode η M) p q - M p q).re ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have him_sq : (gridDecode η (gridEncode η M) p q - M p q).im ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
      nlinarith
    calc ∑ p : Fin din × Fin dout, ∑ q : Fin din × Fin dout,
            Complex.normSq ((gridDecode η (gridEncode η M) - M) p q)
        ≤ ∑ _p : Fin din × Fin dout, ∑ _q : Fin din × Fin dout, (2 * η ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hent p q
      _ = ((din : ℝ) * (dout : ℝ)) ^ 2 * (2 * η ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ (2 * (din : ℝ) * (dout : ℝ) * η) ^ 2 := by
          nlinarith [sq_nonneg ((din : ℝ) * (dout : ℝ) * η)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Measurability of `gridEncode η` into the discrete `⊤` measurable space. -/
theorem measurable_gridEncode {din dout : ℕ} (η : ℝ) :
    @Measurable (Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)
      (Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ) _ ⊤ (gridEncode η) := by
  have htop : (⊤ : MeasurableSpace (Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ)) =
      MeasurableSpace.pi := by
    refine le_antisymm ?_ le_top
    intro s _
    have hsing : ∀ x : Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ,
        MeasurableSet[MeasurableSpace.pi] ({x} : Set _) := fun x ↦ by
      have heq : ({x} : Set (Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ)) =
          Set.univ.pi fun p ↦ Set.univ.pi fun q ↦ {x p q} := by
        ext y; simp [funext_iff]
      rw [heq]
      exact MeasurableSet.univ_pi fun p ↦ MeasurableSet.univ_pi fun q ↦ measurableSet_singleton _
    rw [← Set.biUnion_of_singleton s]
    exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ hsing x
  rw [htop]
  refine measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun q ↦ ?_
  have hent : Measurable (fun M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦ M p q) :=
    (measurable_pi_apply q).comp (measurable_pi_apply p)
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]
    rw [hpre]
    exact measurableSet_Ico
  have hre : Measurable (fun M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
      ⌊(M p q).re / η⌋) :=
    hfloor.comp ((Complex.continuous_re.measurable.comp hent).div_const η)
  have him : Measurable (fun M : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
      ⌊(M p q).im / η⌋) :=
    hfloor.comp ((Complex.continuous_im.measurable.comp hent).div_const η)
  exact hre.prodMk him


end GridQuantization

end Papers.arxiv_2301_12925
