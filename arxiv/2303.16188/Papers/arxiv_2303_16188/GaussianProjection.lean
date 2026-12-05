module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import TauCeti.Probability.Distributions.MatrixNormal.Rank

/-!
# Gaussian Random Projection Moments and Rank Properties

This module formalizes the almost-sure rank properties and exact projection expectations of
standard $d \times k$ Gaussian direction blocks from Section 3 (Lemma 3.4(a)) and Appendix A
(Lemma A.1) of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188`.

## Main declarations

- **Almost-sure full column rank**:
  - `Papers.arxiv_2303_16188.ae_rank_eq_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.ae_isUnit_transpose_mul_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.ae_mulVec_injective_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.ae_isUnit_stdGaussianMatrix`:
    almost-sure full column rank and invertibility of $U^\top U$ under `stdGaussianMatrix d k`
    when $k \le d$.
- **Gaussian orthogonal projection moments (Lemma 3.4(a))**:
  - `Papers.arxiv_2303_16188.measurable_proj`,
    `Papers.arxiv_2303_16188.integrable_proj_apply`,
    `Papers.arxiv_2303_16188.integrable_proj_stdGaussianMatrix`:
    measurability and Bochner integrability of $U \mapsto U (U^\top U)^{-1} U^\top$.
  - `Papers.arxiv_2303_16188.integral_proj_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.integral_trace_proj_mul_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.integral_trace_mul_proj_stdGaussianMatrix`:
    $\mathbb{E}[U (U^\top U)^{-1} U^\top] = (k / d) I_d$ and
    $\mathbb{E}[\mathrm{tr}(U (U^\top U)^{-1} U^\top R)] = (k / d) \mathrm{tr}(R)$.
- **Normalized rank-one Gaussian projection moment (Appendix A, Lemma A.1)**:
  - `Papers.arxiv_2303_16188.integral_normProj_matrixNormalMeasure`,
    `Papers.arxiv_2303_16188.integral_normProj_vec_stdGaussianMatrix`:
    $\mathbb{E}[v v^\top / (v^\top v)] = (1 / k) P P^\top$ for $v \sim \mathcal{N}(0, P P^\top)$
    with column-orthonormal $P \in \mathbb{R}^{d \times k}$.

## Source correspondence

- Section 3 (`main.tex`, lines 505–536):
  - Lemma 3.4(a):
    `Papers.arxiv_2303_16188.integral_proj_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.integral_trace_proj_mul_stdGaussianMatrix`,
    `Papers.arxiv_2303_16188.integral_trace_mul_proj_stdGaussianMatrix`.
- Appendix A (`main.tex`, lines 1311–1396):
  - Lemma A.1:
    `Papers.arxiv_2303_16188.integral_normProj_matrixNormalMeasure`,
    `Papers.arxiv_2303_16188.integral_normProj_vec_stdGaussianMatrix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_16188

/-- Almost-sure maximal rank of a standard `d × k` Gaussian matrix:
`U.rank = min d k` almost surely under `stdGaussianMatrix d k`. -/
theorem ae_rank_eq_stdGaussianMatrix (d k : ℕ) :
    ∀ᵐ U ∂stdGaussianMatrix d k, U.rank = min d k := by
  simpa only [stdGaussianMatrix_def, Fintype.card_fin] using
    ae_rank_eq_min_matrixNormalMeasure_of_posDef
      (0 : Matrix (Fin d) (Fin k) ℝ) (Matrix.PosDef.one (n := Fin d))
      (Matrix.PosDef.one (n := Fin k))

/-- When `k ≤ d`, a standard `d × k` Gaussian matrix `U` almost surely has invertible Gram matrix
`Uᵀ * U`. -/
theorem ae_isUnit_transpose_mul_stdGaussianMatrix {d k : ℕ} (hkd : k ≤ d) :
    ∀ᵐ U ∂stdGaussianMatrix d k, IsUnit (Uᵀ * U) := by
  filter_upwards [ae_rank_eq_stdGaussianMatrix d k] with U hU
  have hrank : U.rank = k := hU.trans (Nat.min_eq_right hkd)
  simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card U).mpr
      (hrank.trans (Fintype.card_fin k).symm)

/-- When `k ≤ d`, a standard `d × k` Gaussian matrix `U` almost surely has injective `U.mulVec`. -/
theorem ae_mulVec_injective_stdGaussianMatrix {d k : ℕ} (hkd : k ≤ d) :
    ∀ᵐ U ∂stdGaussianMatrix d k, Function.Injective U.mulVec := by
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mp
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)

/-- A square standard `d × d` Gaussian matrix is nonsingular (`IsUnit U`) almost surely. -/
theorem ae_isUnit_stdGaussianMatrix (d : ℕ) :
    ∀ᵐ U ∂stdGaussianMatrix d d, IsUnit U := by
  filter_upwards [ae_mulVec_injective_stdGaussianMatrix (le_rfl : d ≤ d)] with U hU
  exact (Matrix.mulVec_injective_iff_isUnit).mp hU

/-- Mathlib's totalized nonsingular inverse of a singular square real matrix vanishes. -/
private lemma inv_eq_zero_of_not_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ¬ IsUnit A) :
    A⁻¹ = 0 := by
  have hdet0 : A.det = 0 := by
    by_contra hne
    exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hne))
  rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]

/-- For every `U : Matrix (Fin d) (Fin k) ℝ`, the matrix `P = U * (Uᵀ * U)⁻¹ * Uᵀ` satisfies
`|P i j| ≤ 1` for all `i, j`. -/
private lemma norm_proj_entry_le_one {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ) (i j : Fin d) :
    |(U * (Uᵀ * U)⁻¹ * Uᵀ) i j| ≤ 1 := by
  set P : Matrix (Fin d) (Fin d) ℝ := U * (Uᵀ * U)⁻¹ * Uᵀ
  by_cases hU : IsUnit (Uᵀ * U)
  · have hdet : IsUnit (Uᵀ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
    have hsymm_inv : ((Uᵀ * U)⁻¹)ᵀ = (Uᵀ * U)⁻¹ := by
      rw [transpose_nonsing_inv]
      simp only [transpose_mul, transpose_transpose]
    have hPsymm : P.IsHermitian := by
      rw [isHermitian_iff_isSymm]
      dsimp only [IsSymm, P]
      simp only [transpose_mul, transpose_transpose, hsymm_inv, Matrix.mul_assoc]
    have hPidem : P * P = P := by
      calc P * P
          = U * ((Uᵀ * U)⁻¹ * (Uᵀ * U)) * (Uᵀ * U)⁻¹ * Uᵀ := by
            simp only [P, Matrix.mul_assoc]
        _ = P := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one]
    have hQ : (1 - P).PosSemidef := by
      have h1P_herm : (1 - P).IsHermitian := isHermitian_one.sub hPsymm
      have h1P_sq : (1 - P)ᴴ * (1 - P) = 1 - P := by
        rw [h1P_herm.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.one_mul, hPidem, sub_self, sub_zero]
      rw [← h1P_sq]
      exact posSemidef_conjTranspose_mul_self (1 - P)
    have hdiag_le (a : Fin d) : P a a ≤ 1 := by
      have h0 : 0 ≤ (1 - P) a a := by simpa using hQ.dotProduct_mulVec_nonneg (Pi.single a 1)
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h0
      linarith
    have hsum_sq : ∑ l : Fin d, (P i l) ^ 2 = P i i := by
      have hij := congrFun (congrFun hPidem i) i
      rw [Matrix.mul_apply] at hij
      simpa only [hPsymm.isSymm.apply, sq] using hij
    have hsq_le : (P i j) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg (P i l)) (Finset.mem_univ j)).trans
        (hsum_sq.trans_le (hdiag_le i))
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa only [sq] using hsq_le)
  · simp [P, inv_eq_zero_of_not_isUnit hU]

/-- Borel measurability of the projection map `U ↦ U * (Uᵀ * U)⁻¹ * Uᵀ`. -/
theorem measurable_proj {d k : ℕ} :
    Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ U * (Uᵀ * U)⁻¹ * Uᵀ) := by
  have hmUt := (continuous_id (X := Matrix (Fin d) (Fin k) ℝ)).matrix_transpose.measurable
  have hmInv := TauCeti.measurable_matrix_inv.comp
    ((continuous_id (X := Matrix (Fin d) (Fin k) ℝ)).matrix_transpose.matrix_mul
      continuous_id).measurable
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hmInv)).prodMk hmUt)

/-- Entrywise Bochner integrability of `U ↦ (U * (Uᵀ * U)⁻¹ * Uᵀ) i j` under any finite measure
`μ` on `Matrix (Fin d) (Fin k) ℝ`. -/
theorem integrable_proj_apply {d k : ℕ} (μ : Measure (Matrix (Fin d) (Fin k) ℝ))
    [IsFiniteMeasure μ] (i j : Fin d) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (U * (Uᵀ * U)⁻¹ * Uᵀ) i j) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_proj).aestronglyMeasurable
    (ae_of_all μ fun U ↦ (Real.norm_eq_abs _).trans_le (norm_proj_entry_le_one U i j))

/-- Bochner integrability of `U ↦ U * (Uᵀ * U)⁻¹ * Uᵀ` in `Matrix (Fin d) (Fin d) ℝ` (equipped
with the `L²` operator norm) under `stdGaussianMatrix d k`. -/
theorem integrable_proj_stdGaussianMatrix (d k : ℕ) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ U * (Uᵀ * U)⁻¹ * Uᵀ)
      (stdGaussianMatrix d k) := by
  refine (integrable_const (d : ℝ)).mono' measurable_proj.aestronglyMeasurable ?_
  refine ae_of_all _ fun U ↦ ?_
  set P : Matrix (Fin d) (Fin d) ℝ := U * (Uᵀ * U)⁻¹ * Uᵀ
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun x ↦ ?_
  have hsq : ‖toEuclideanCLM (𝕜 := ℝ) P x‖ ^ 2 ≤ ((d : ℝ) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin d) :
        ‖(toEuclideanCLM (𝕜 := ℝ) P x).ofLp i‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      rw [ofLp_toEuclideanCLM, mulVec, dotProduct, Real.norm_eq_abs]
      have hcs : (∑ j : Fin d, P i j * x.ofLp j) ^ 2 ≤
          (∑ j : Fin d, (P i j) ^ 2) * (∑ j : Fin d, (x.ofLp j) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ P i j) (fun j ↦ x.ofLp j)
      have hPsum : ∑ j : Fin d, (P i j) ^ 2 ≤ (d : ℝ) := by
        calc ∑ j : Fin d, (P i j) ^ 2
            ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have h1 := norm_proj_entry_le_one U i j
              nlinarith [abs_le.mp h1]
          _ = (d : ℝ) := by simp
      have hxsum : ∑ j : Fin d, (x.ofLp j) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [sq_abs]
      exact hcs.trans (by rw [hxsum]; exact mul_le_mul_of_nonneg_right hPsum (sq_nonneg ‖x‖))
    calc ∑ i : Fin d, ‖(toEuclideanCLM (𝕜 := ℝ) P x) i‖ ^ 2
        ≤ ∑ _i : Fin d, (d : ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((d : ℝ) * ‖x‖) ^ 2 := by simp; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Evaluating an entry of a matrix Bochner integral commutes with integration. -/
private lemma matrix_integral_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {F : Ω → Matrix (Fin m) (Fin n) ℝ} (hF : Integrable F μ) (i : Fin m) (j : Fin n) :
    (∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ := by
  let evalCLM : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace.single j (1 : ℝ))).comp
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap)
  have heval (M : Matrix (Fin m) (Fin n) ℝ) : evalCLM M = M i j := by
    simp [evalCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  simpa only [heval] using (evalCLM.integral_comp_comm hF).symm

/-- **Expected Gaussian orthogonal projection (Lemma 3.4(a)).**
For `k ≤ d` and `U ~ stdGaussianMatrix d k`,
`∫ U, U * (Uᵀ * U)⁻¹ * Uᵀ ∂(stdGaussianMatrix d k) = ((k : ℝ) / (d : ℝ)) • 1`. -/
theorem integral_proj_stdGaussianMatrix {d k : ℕ} (hkd : k ≤ d) :
    ∫ U, U * (Uᵀ * U)⁻¹ * Uᵀ ∂(stdGaussianMatrix d k) =
      ((k : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set μ : Measure (Matrix (Fin d) (Fin k) ℝ) := stdGaussianMatrix d k
  set P : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun U ↦ U * (Uᵀ * U)⁻¹ * Uᵀ
  have hInt : Integrable P μ := integrable_proj_stdGaussianMatrix d k
  have hconj {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (U : Matrix (Fin d) (Fin k) ℝ) :
      P (Q * U) = Q * P U * Qᵀ := by
    calc P (Q * U)
        = Q * U * (Uᵀ * (Qᵀ * Q) * U)⁻¹ * (Uᵀ * Qᵀ) := by
          simp only [P, transpose_mul, Matrix.mul_assoc]
      _ = Q * P U * Qᵀ := by
          rw [hQ, Matrix.mul_one]
          simp only [P, Matrix.mul_assoc]
  have hint_ortho {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (i j : Fin d) :
      ∫ U, P U i j ∂μ = ∫ U, (Q * P U * Qᵀ) i j ∂μ := by
    have hmp := measurePreserving_mul_left_stdGaussianMatrix (n := k) hQ
    have hmeas_g : AEStronglyMeasurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ P U i j)
        (stdGaussianMatrix d k) :=
      (integrable_proj_apply (stdGaussianMatrix d k) i j).aestronglyMeasurable
    have hmap_eq : (stdGaussianMatrix d k).map (fun G ↦ Q * G) = stdGaussianMatrix d k :=
      hmp.map_eq
    have hcomp : ∫ U, P U i j ∂(stdGaussianMatrix d k) =
        ∫ U, P (Q * U) i j ∂(stdGaussianMatrix d k) := by
      have h1 := integral_map hmp.measurable.aemeasurable (hmap_eq ▸ hmeas_g)
      rwa [hmap_eq] at h1
    simpa only [μ, hconj hQ] using hcomp
  have hoff {i j : Fin d} (hij : i ≠ j) : ∫ U, P U i j ∂μ = 0 := by
    let s : Fin d → ℝ := fun a ↦ if a = i then -1 else 1
    let Q : Matrix (Fin d) (Fin d) ℝ := diagonal s
    have hQ : Qᵀ * Q = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; by_cases hai : a = i <;> simp [s, hai]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have hQPQ (U : Matrix (Fin d) (Fin k) ℝ) : (Q * P U * Qᵀ) i j = -(P U i j) := by
      rw [diagonal_transpose]
      simp [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, s, hij.symm]
    have heq := hint_ortho hQ i j
    simp_rw [hQPQ, integral_neg] at heq
    linarith
  have hdiag_eq (i j : Fin d) : ∫ U, P U i i ∂μ = ∫ U, P U j j ∂μ := by
    let σ : Equiv.Perm (Fin d) := Equiv.swap i j
    let Q : Matrix (Fin d) (Fin d) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ).submatrix σ id
    have hQ : Qᵀ * Q = 1 := by
      have hQt : Qᵀ = (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id σ := by
        ext a b; simp [Q, Matrix.one_apply, eq_comm]
      rw [hQt]
      simpa only [Matrix.mul_one, submatrix_id_id] using
        submatrix_mul_equiv (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) id σ id
    have hQPQ (U : Matrix (Fin d) (Fin k) ℝ) : (Q * P U * Qᵀ) i i = P U j j := by
      simp [Q, σ, Matrix.mul_apply, Matrix.one_apply]
    have heq := hint_ortho hQ i i
    simpa only [hQPQ] using heq
  have hsum_diag : ∑ i : Fin d, ∫ U, P U i i ∂μ =
      ∫ U, (P U).trace ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact (integral_finsetSum Finset.univ fun i _ ↦ integrable_proj_apply μ i i).symm
  by_cases hd0 : d = 0
  · subst hd0
    ext i; exact Fin.elim0 i
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have htrace_ae : ∀ᵐ U ∂μ, (P U).trace = (k : ℝ) := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    have hdet : IsUnit (Uᵀ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
    calc (P U).trace
        = ((Uᵀ * U)⁻¹ * (Uᵀ * U)).trace := by
          dsimp only [P]
          rw [Matrix.mul_assoc U (Uᵀ * U)⁻¹ Uᵀ, trace_mul_comm U ((Uᵀ * U)⁻¹ * Uᵀ),
            Matrix.mul_assoc]
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).trace := by rw [nonsing_inv_mul _ hdet]
      _ = (k : ℝ) := by simp
  have htrace_int : ∫ U, (P U).trace ∂μ = (k : ℝ) := by
    rw [integral_congr_ae htrace_ae, integral_const]
    simp [μ]
  have hdiag_val (i : Fin d) : ∫ U, P U i i ∂μ = (k : ℝ) / (d : ℝ) := by
    have hconst : ∑ j : Fin d, ∫ U, P U j j ∂μ = (d : ℝ) * ∫ U, P U i i ∂μ := by
      calc ∑ j : Fin d, ∫ U, P U j j ∂μ
          = ∑ _j : Fin d, ∫ U, P U i i ∂μ := Finset.sum_congr rfl fun j _ ↦ (hdiag_eq j i)
        _ = (d : ℝ) * ∫ U, P U i i ∂μ := by simp
    have hd_eq : (d : ℝ) * ∫ U, P U i i ∂μ = (k : ℝ) := by
      rw [← hconst, hsum_diag, htrace_int]
    exact eq_div_of_mul_eq hd_pos.ne' (by linarith)
  ext i j
  rw [matrix_integral_apply hInt i j]
  by_cases hij : i = j
  · subst hij
    simp [hdiag_val i]
  · simp [hoff hij, Matrix.one_apply_ne hij]

/-- Integrability of `U ↦ (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace` under `stdGaussianMatrix d k` for any
matrix `R : Matrix (Fin d) (Fin d) ℝ`. -/
theorem integrable_trace_proj_mul_stdGaussianMatrix (d k : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace)
      (stdGaussianMatrix d k) := by
  have heq : (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace) =
      fun U ↦ ∑ i : Fin d, ∑ j : Fin d, (U * (Uᵀ * U)⁻¹ * Uᵀ) i j * R j i := by
    funext U
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_proj_apply (stdGaussianMatrix d k) i j).mul_const (R j i)

/-- **Expected projected trace (Lemma 3.4(a)).**
For `k ≤ d` and any matrix `R : Matrix (Fin d) (Fin d) ℝ` (not necessarily symmetric or positive
semidefinite),
`∫ U, (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ∂(stdGaussianMatrix d k) =
  ((k : ℝ) / (d : ℝ)) * R.trace`. -/
theorem integral_trace_proj_mul_stdGaussianMatrix {d k : ℕ} (hkd : k ≤ d)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    ∫ U, (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace ∂(stdGaussianMatrix d k) =
      ((k : ℝ) / (d : ℝ)) * R.trace := by
  set μ : Measure (Matrix (Fin d) (Fin k) ℝ) := stdGaussianMatrix d k
  have hInt := integrable_proj_stdGaussianMatrix d k
  have heq : (fun U : Matrix (Fin d) (Fin k) ℝ ↦ (U * (Uᵀ * U)⁻¹ * Uᵀ * R).trace) =
      fun U ↦ ∑ i : Fin d, ∑ j : Fin d, (U * (Uᵀ * U)⁻¹ * Uᵀ) i j * R j i := by
    funext U
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_proj_apply μ i j).mul_const (R j i)]
  have hrow (i : Fin d) :
      ∫ U, (∑ j : Fin d, (U * (Uᵀ * U)⁻¹ * Uᵀ) i j * R j i) ∂μ =
        ((k : ℝ) / (d : ℝ)) * R i i := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_proj_apply μ i j).mul_const (R j i)]
    have hentry (j : Fin d) :
        ∫ U, (U * (Uᵀ * U)⁻¹ * Uᵀ) i j * R j i ∂μ =
          ((k : ℝ) / (d : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * R j i := by
      rw [integral_mul_const, ← matrix_integral_apply hInt i j,
        integral_proj_stdGaussianMatrix hkd]
      rfl
    simp_rw [hentry, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hrow, ← Finset.mul_sum]
  rfl

/-- **Expected projected trace (left-multiplied form).** For `k ≤ d` and any
`R : Matrix (Fin d) (Fin d) ℝ`,
`∫ U, (R * (U * (Uᵀ * U)⁻¹ * Uᵀ)).trace ∂(stdGaussianMatrix d k) =
  ((k : ℝ) / (d : ℝ)) * R.trace`. -/
theorem integral_trace_mul_proj_stdGaussianMatrix {d k : ℕ} (hkd : k ≤ d)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    ∫ U, (R * (U * (Uᵀ * U)⁻¹ * Uᵀ)).trace ∂(stdGaussianMatrix d k) =
      ((k : ℝ) / (d : ℝ)) * R.trace := by
  simp_rw [trace_mul_comm R]
  exact integral_trace_proj_mul_stdGaussianMatrix hkd R

private lemma map_mul_stdGaussianMatrix_one {d k : ℕ} (P : Matrix (Fin d) (Fin k) ℝ) :
    (stdGaussianMatrix k 1).map (fun w : Matrix (Fin k) (Fin 1) ℝ ↦ P * w) =
      matrixNormalMeasure 0 (P * Pᵀ) 1 := by
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hfn : (fun w : Matrix (Fin k) (Fin 1) ℝ ↦ P * w) =
      fun w ↦ P * w * I₁ + 0 := by funext w; simp [I₁]
  rw [stdGaussianMatrix_def, hfn,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one P I₁ 0]
  simp [I₁]

/-- **Normalized rank-one Gaussian projection moment (Lemma A.1,
matrix-normal form).**
For any column-orthonormal `P : Matrix (Fin d) (Fin k) ℝ` (`Pᵀ * P = 1`), if
`v ~ matrixNormalMeasure 0 (P * Pᵀ) 1` on `Matrix (Fin d) (Fin 1) ℝ`, then
`∫ v, v * (vᵀ * v)⁻¹ * vᵀ ∂(matrixNormalMeasure 0 (P * Pᵀ) 1) = (1 / (k : ℝ)) • (P * Pᵀ)`. -/
theorem integral_normProj_matrixNormalMeasure {d k : ℕ}
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : Pᵀ * P = 1) :
    ∫ v : Matrix (Fin d) (Fin 1) ℝ, v * (vᵀ * v)⁻¹ * vᵀ
      ∂(matrixNormalMeasure 0 (P * Pᵀ) 1) =
        (1 / (k : ℝ)) • (P * Pᵀ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hmul_meas : Measurable (fun w : Matrix (Fin k) (Fin 1) ℝ ↦ P * w) :=
    (continuous_const.matrix_mul continuous_id).measurable
  rw [← map_mul_stdGaussianMatrix_one P,
    integral_map hmul_meas.aemeasurable measurable_proj.aestronglyMeasurable]
  have hident (w : Matrix (Fin k) (Fin 1) ℝ) :
      (P * w) * ((P * w)ᵀ * (P * w))⁻¹ * (P * w)ᵀ = P * (w * (wᵀ * w)⁻¹ * wᵀ) * Pᵀ := by
    calc (P * w) * ((P * w)ᵀ * (P * w))⁻¹ * (P * w)ᵀ
        = P * w * (wᵀ * (Pᵀ * P) * w)⁻¹ * (wᵀ * Pᵀ) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = P * (w * (wᵀ * w)⁻¹ * wᵀ) * Pᵀ := by
          rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp_rw [hident]
  let T : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ P * M * Pᵀ
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let TCLM : Matrix (Fin k) (Fin k) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { T with cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  change ∫ w, TCLM (w * (wᵀ * w)⁻¹ * wᵀ) ∂(stdGaussianMatrix k 1) = _
  rw [TCLM.integral_comp_comm (integrable_proj_stdGaussianMatrix k 1),
    integral_proj_stdGaussianMatrix hk_pos]
  simp [TCLM, T]

/-- **Normalized rank-one Gaussian projection moment (Lemma A.1,
vector outer-product form).**
For any column-orthonormal `P : Matrix (Fin d) (Fin k) ℝ` (`Pᵀ * P = 1`), writing
`v w := P *ᵥ (fun j ↦ w j 0)` for `w ~ stdGaussianMatrix k 1`,
`∫ w, (1 / (v w ⬝ᵥ v w)) • vecMulVec (v w) (v w) ∂(stdGaussianMatrix k 1) =
  (1 / (k : ℝ)) • (P * Pᵀ)`. -/
theorem integral_normProj_vec_stdGaussianMatrix {d k : ℕ}
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : Pᵀ * P = 1) :
    ∫ w : Matrix (Fin k) (Fin 1) ℝ,
      (1 / ((P *ᵥ fun j ↦ w j 0) ⬝ᵥ (P *ᵥ fun j ↦ w j 0))) •
        vecMulVec (P *ᵥ fun j ↦ w j 0) (P *ᵥ fun j ↦ w j 0) ∂(stdGaussianMatrix k 1) =
      (1 / (k : ℝ)) • (P * Pᵀ) := by
  have hcol_eq (v : Matrix (Fin d) (Fin 1) ℝ) :
      (1 / ((fun i ↦ v i 0) ⬝ᵥ (fun i ↦ v i 0))) •
          vecMulVec (fun i ↦ v i 0) (fun i ↦ v i 0) = v * (vᵀ * v)⁻¹ * vᵀ := by
    let c : ℝ := (fun i ↦ v i 0) ⬝ᵥ (fun i ↦ v i 0)
    have hvv : vᵀ * v = Matrix.of (fun _ _ : Fin 1 ↦ c) := by
      ext a b; fin_cases a; fin_cases b; simp [c, Matrix.mul_apply, dotProduct]
    have hinv : (vᵀ * v)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ c⁻¹) := by
      rw [hvv]; ext a b; fin_cases a; fin_cases b
      by_cases hc : c = 0
      · rw [hc]
        have hnu : ¬ IsUnit (Matrix.of (fun _ _ : Fin 1 ↦ (0 : ℝ))) := by
          rw [Matrix.isUnit_iff_isUnit_det, det_fin_one]; simp
        rw [inv_eq_zero_of_not_isUnit hnu]; simp
      · have hdet : (Matrix.of (fun _ _ : Fin 1 ↦ c)).det = c := by simp
        rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv']; simp [adjugate_fin_one]
    ext i j; rw [hinv]; simp [Matrix.mul_apply, vecMulVec_apply, one_div]; ring
  have hPw (w : Matrix (Fin k) (Fin 1) ℝ) :
      (fun i ↦ (P * w) i 0) = P *ᵥ fun j ↦ w j 0 := by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  have hfun : (fun w : Matrix (Fin k) (Fin 1) ℝ ↦
      (1 / ((P *ᵥ fun j ↦ w j 0) ⬝ᵥ (P *ᵥ fun j ↦ w j 0))) •
        vecMulVec (P *ᵥ fun j ↦ w j 0) (P *ᵥ fun j ↦ w j 0)) =
      fun w ↦ (P * w) * ((P * w)ᵀ * (P * w))⁻¹ * (P * w)ᵀ := by
    funext w; simpa only [hPw w] using hcol_eq (P * w)
  have hmul_meas : Measurable (fun w : Matrix (Fin k) (Fin 1) ℝ ↦ P * w) :=
    (continuous_const.matrix_mul continuous_id).measurable
  rw [hfun, ← integral_normProj_matrixNormalMeasure hP, ← map_mul_stdGaussianMatrix_one P,
    integral_map hmul_meas.aemeasurable measurable_proj.aestronglyMeasurable]

end Papers.arxiv_2303_16188
