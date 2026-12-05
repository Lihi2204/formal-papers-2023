module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import Papers.arxiv_2304_12248.Defs

/-!
# Mean And Covariance (MAC): Single-Step Affine Identities and Fresh-Batch Contraction

This module formalizes the single-step affine softmax identities, Frobenius covariance contraction,
and deterministic contraction-chain convergence proof of the Mean And Covariance (MAC) stochastic
optimization method (`arXiv:2304.12248v1`) under standard Lean axioms.

## Main declarations

- `softminPoint_affine_eq`, `softmaxCovariance_affine_eq`,
  `frobenius_norm_sq_softmaxCovarianceSqrt_affine_le`,
  `frobenius_norm_sq_softmaxCovarianceSqrt_affine_le_mul`: single-step affine transformation
  identities and Frobenius contraction for Gibbs–Boltzmann empirical mean and covariance square
  root.
- `macSamplePoints_one_apply`, `macMean_one_sub_eq`, `macCovMatrix_one_eq`,
  `frobenius_norm_sq_macCovSqrt_one_le`: step-1 specialization for cumulative MAC.
- `macStepFresh`, `macStateFresh`, `macMeanFresh`, `macCovSqrtFresh`, `macCovMatrixFresh`:
  fresh-batch MAC trajectory and its positive-semidefiniteness and step-1 coincidence API.
- `macMeanFresh_succ_sub_eq`, `macCovMatrixFresh_succ_eq`,
  `frobenius_norm_sq_macCovSqrtFresh_succ_le`, `frobenius_norm_macCovSqrtFresh_le`,
  `opNorm_toEuclideanCLM_macCovSqrtFresh_le`, `norm_macMeanFresh_succ_sub_le`,
  `norm_macMeanFresh_sub_le`, `norm_macMeanFresh_sub_one_le`, `exists_limit_macMeanFresh`,
  `macMeanFresh_eq_add_sum`, `bounded_macMeanFresh_of_ball`, `bounded_macCovSqrtFresh_of_ball`,
  `tendsto_macMeanFresh_of_stepOne`, `tendsto_macCovSqrtFresh_atTop`,
  `tendsto_macCovSqrtFresh_of_stepOne`: contraction chain, Cauchy convergence rate, boundedness,
  and reduction to step-1 convergence.

## Source correspondence

- Section 2.1 (Remark: `bounded_macMeanFresh_of_ball`, `bounded_macCovSqrtFresh_of_ball`) and
  Section 2.2 (Proof of Theorem `\ref{thm:convbounded}`, Eqs. `\ref{eq:varestim}`,
  `\ref{eq:varestim1}`, `\ref{eq:expiter2}`, `\ref{eq:cauchy}`, `\ref{eq:convestim}`,
  `\ref{eq:expiterexpand}`) of `arXiv:2304.12248v1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

section SingleStepAffine

variable {d N : ℕ}

private lemma frobenius_norm_vecMulVec_self (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v v‖ = ‖v‖ ^ 2 := by
  have hsq : ‖Matrix.vecMulVec v v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      EuclideanSpace.norm_sq_eq]
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
    have hrew : ∀ a b : Fin d,
        v.ofLp a * v.ofLp b * (v.ofLp a * v.ofLp b) =
          (v.ofLp a * v.ofLp a) * (v.ofLp b * v.ofLp b) := fun a b ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hsq

private lemma norm_sub_weightedMean_sq_le (w : Fin N → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin N, w i = 1) {T : ℝ} (hT : 0 ≤ T)
    {ξ : Fin N → EuclideanSpace ℝ (Fin d)} (hball : ∀ i : Fin N, ξ i ∈ macBall d T)
    (i : Fin N) :
    ‖ξ i - WeightedCovariance.weightedMean w ξ‖ ^ 2 ≤ (4 * T) * (1 - w i) := by
  have hdiff : ξ i - WeightedCovariance.weightedMean w ξ =
      ∑ j ∈ Finset.univ.erase i, w j • (ξ i - ξ j) := by
    rw [WeightedCovariance.weightedMean_def]
    have hsum : ∑ j : Fin N, w j • (ξ i - ξ j) = ξ i - ∑ j : Fin N, w j • ξ j := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    rw [← hsum, ← Finset.add_sum_erase Finset.univ (fun j ↦ w j • (ξ i - ξ j))
      (Finset.mem_univ i), sub_self, smul_zero, zero_add]
  have hw_le : w i ≤ 1 := by
    rw [← hw_sum]
    exact Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i)
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by
    linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hw_sum]
  have hnorm_elem : ∀ j : Fin N, ‖ξ i - ξ j‖ ≤ 2 * Real.sqrt T := fun j ↦ by
    have hi : ‖ξ i‖ ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (mem_macBall_iff.mp (hball i))
    have hj : ‖ξ j‖ ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (mem_macBall_iff.mp (hball j))
    exact (norm_sub_le (ξ i) (ξ j)).trans (by linarith)
  have hnorm_le :
      ‖ξ i - WeightedCovariance.weightedMean w ξ‖ ≤ (1 - w i) * (2 * Real.sqrt T) := by
    calc
      ‖ξ i - WeightedCovariance.weightedMean w ξ‖
        = ‖∑ j ∈ Finset.univ.erase i, w j • (ξ i - ξ j)‖ := by rw [hdiff]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖w j • (ξ i - ξ j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, w j * ‖ξ i - ξ j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg j)]
      _ ≤ ∑ j ∈ Finset.univ.erase i, w j * (2 * Real.sqrt T) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hnorm_elem j) (hw_nonneg j)
      _ = (1 - w i) * (2 * Real.sqrt T) := by rw [← Finset.sum_mul, hsum_erase]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq_eq : ((1 - w i) * (2 * Real.sqrt T)) ^ 2 = (4 * T) * (1 - w i) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hT]; ring
  have h1w : (1 - w i) ^ 2 ≤ 1 - w i := by
    have h0 : 0 ≤ 1 - w i := sub_nonneg.mpr hw_le
    nlinarith [hw_nonneg i]
  exact hsq.trans (hsq_eq ▸ mul_le_mul_of_nonneg_left h1w (by positivity))

/-- Affine transformation identity for `ConsensusBased.softminPoint` under `x ↦ u + U x`. -/
theorem softminPoint_affine_eq [NeZero N] (Q : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ConsensusBased.softminPoint Q ρ
        (fun i : Fin N ↦ u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i)) =
      u + Matrix.toEuclideanCLM (𝕜 := ℝ) U
        (WeightedCovariance.weightedMean
          (fun i ↦ Finset.univ.softmax
            (fun j ↦ -(ρ * Q (u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ j)))) i) ξ) := by
  have hw_sum : ∑ i : Fin N, Finset.univ.softmax
      (fun j ↦ -(ρ * Q (u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ j)))) i = 1 :=
    Finset.sum_softmax Finset.univ_nonempty _
  rw [ConsensusBased.softminPoint_def, WeightedCovariance.weightedMean_def]
  simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul, map_sum,
    map_smul]

/-- Affine transformation identity for `WeightedCovariance.softmaxCovariance` under
`x ↦ u + U x`. -/
theorem softmaxCovariance_affine_eq (Q : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin d)) :
    WeightedCovariance.softmaxCovariance Q ρ
        (fun i : Fin N ↦ u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i)) =
      U * WeightedCovariance.weightedCovariance
        (fun i ↦ Finset.univ.softmax
           (fun j ↦ -(ρ * Q (u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ j)))) i) ξ * Uᵀ := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext a b
    simp [WeightedCovariance.softmaxCovariance_def, WeightedCovariance.weightedCovariance_apply,
      Matrix.mul_apply]
  · let _ : NeZero N := ⟨hN⟩
    let p : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i)
    let w : Fin N → ℝ := fun i ↦ Finset.univ.softmax (fun j ↦ -(ρ * Q (p j))) i
    have hmean : WeightedCovariance.weightedMean w p =
        u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (WeightedCovariance.weightedMean w ξ) := by
      rw [WeightedCovariance.weightedMean_softmax_eq_softminPoint]
      exact softminPoint_affine_eq Q ρ u U ξ
    have hcoord (i : Fin N) (k : Fin d) :
        p i k - WeightedCovariance.weightedMean w p k =
          ∑ c : Fin d, U k c * (ξ i c - WeightedCovariance.weightedMean w ξ c) := by
      rw [hmean]
      have hdiff : (p i - (u + Matrix.toEuclideanCLM (𝕜 := ℝ) U
          (WeightedCovariance.weightedMean w ξ))) k =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i - WeightedCovariance.weightedMean w ξ)) k := by
        simp only [p, add_sub_add_left_eq_sub, ← map_sub]
      simpa only [PiLp.sub_apply, Matrix.toEuclideanCLM_apply_apply] using hdiff
    ext a b
    rw [WeightedCovariance.softmaxCovariance_def, WeightedCovariance.weightedCovariance_apply]
    change ∑ i : Fin N, w i * (p i a - WeightedCovariance.weightedMean w p a) *
        (p i b - WeightedCovariance.weightedMean w p b) =
      (U * WeightedCovariance.weightedCovariance w ξ * Uᵀ) a b
    simp_rw [hcoord, Matrix.mul_apply, Matrix.transpose_apply,
      WeightedCovariance.weightedCovariance_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Squared Frobenius norm contraction for `WeightedCovariance.softmaxCovarianceSqrt` applied to an
affine image `u + U ξ` of points inside `macBall d T`. -/
theorem frobenius_norm_sq_softmaxCovarianceSqrt_affine_le (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ i : Fin N, ξ i ∈ macBall d T) :
    ‖WeightedCovariance.softmaxCovarianceSqrt Q ρ
        (fun i : Fin N ↦ u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i))‖ ^ 2 ≤
      (4 * T) * ‖U‖ ^ 2 *
        (1 - ∑ i : Fin N, (Finset.univ.softmax
          (fun j ↦ -(ρ * Q (u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ j)))) i) ^ 2) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
      WeightedCovariance.softmaxCovariance_def, WeightedCovariance.trace_weightedCovariance]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, mul_one]
    positivity
  · let _ : NeZero N := ⟨hN⟩
    let p : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i)
    let w : Fin N → ℝ := fun i ↦ Finset.univ.softmax (fun j ↦ -(ρ * Q (p j))) i
    let m : EuclideanSpace ℝ (Fin d) := WeightedCovariance.weightedMean w ξ
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ Finset.univ.softmax_nonneg _ i
    have hw_sum : ∑ i : Fin N, w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
    have htrace_eq : ‖WeightedCovariance.softmaxCovarianceSqrt Q ρ p‖ ^ 2 =
        (WeightedCovariance.weightedCovariance w ξ * (Uᵀ * U)).trace := by
      rw [WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
        softmaxCovariance_affine_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
    have hsum_eq : (WeightedCovariance.weightedCovariance w ξ * (Uᵀ * U)).trace =
        ∑ i : Fin N, w i *
          (Matrix.vecMulVec (ξ i - m).ofLp (ξ i - m).ofLp * (Uᵀ * U)).trace := by
      rw [WeightedCovariance.weightedCovariance_def, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hterm (i : Fin N) :
        (Matrix.vecMulVec (ξ i - m).ofLp (ξ i - m).ofLp * (Uᵀ * U)).trace ≤
          (4 * T) * (1 - w i) * ‖U‖ ^ 2 := by
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec (ξ i - m).ofLp (ξ i - m).ofLp
      have hM_herm : Mᴴ = M := by
        ext a b; simp [M, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hcs : (M * (Uᵀ * U)).trace ≤ ‖M‖ * ‖Uᵀ * U‖ := by
        calc
          (M * (Uᵀ * U)).trace = (Mᴴ * (Uᵀ * U)).trace := by rw [hM_herm]
          _ = ⟪M, Uᵀ * U⟫ := (Matrix.frobenius_inner_eq_trace_conjTranspose_mul M (Uᵀ * U)).symm
          _ ≤ ‖M‖ * ‖Uᵀ * U‖ := real_inner_le_norm M (Uᵀ * U)
      have hU_norm : ‖Uᵀ * U‖ ≤ ‖U‖ ^ 2 :=
        (Matrix.frobenius_norm_mul Uᵀ U).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
      have h1w : 0 ≤ (4 * T) * (1 - w i) := mul_nonneg (by positivity)
        (sub_nonneg.mpr (Finset.univ.softmax_le_one _ (Finset.mem_univ i)))
      calc
        (M * (Uᵀ * U)).trace ≤ ‖M‖ * ‖Uᵀ * U‖ := hcs
        _ = ‖ξ i - m‖ ^ 2 * ‖Uᵀ * U‖ := by rw [frobenius_norm_vecMulVec_self (ξ i - m)]
        _ ≤ ((4 * T) * (1 - w i)) * ‖U‖ ^ 2 :=
              mul_le_mul (norm_sub_weightedMean_sq_le w hw_nonneg hw_sum hT hball i)
                hU_norm (norm_nonneg _) h1w
    have hsum_w : ∑ i : Fin N, w i * (1 - w i) = 1 - ∑ i : Fin N, w i ^ 2 := by
      have hrew : ∀ i : Fin N, w i * (1 - w i) = w i - w i ^ 2 := fun i ↦ by ring
      simp_rw [hrew, Finset.sum_sub_distrib, hw_sum]
    calc
      ‖WeightedCovariance.softmaxCovarianceSqrt Q ρ p‖ ^ 2
        = ∑ i : Fin N, w i * (Matrix.vecMulVec (ξ i - m).ofLp (ξ i - m).ofLp * (Uᵀ * U)).trace :=
            htrace_eq.trans hsum_eq
      _ ≤ ∑ i : Fin N, w i * ((4 * T) * (1 - w i) * ‖U‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (hw_nonneg i)
      _ = (4 * T) * ‖U‖ ^ 2 * (1 - ∑ i : Fin N, w i ^ 2) := by
            rw [← hsum_w, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Unfactored squared Frobenius norm contraction for `WeightedCovariance.softmaxCovarianceSqrt`
under `x ↦ u + U x` on `macBall d T`. -/
theorem frobenius_norm_sq_softmaxCovarianceSqrt_affine_le_mul (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ i : Fin N, ξ i ∈ macBall d T) :
    ‖WeightedCovariance.softmaxCovarianceSqrt Q ρ
        (fun i : Fin N ↦ u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ i))‖ ^ 2 ≤
      (4 * T) * ‖U‖ ^ 2 := by
  have h1 : 1 - ∑ i : Fin N, (Finset.univ.softmax (fun j ↦
      -(ρ * Q (u + Matrix.toEuclideanCLM (𝕜 := ℝ) U (ξ j)))) i) ^ 2 ≤ 1 :=
    sub_le_self 1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (frobenius_norm_sq_softmaxCovarianceSqrt_affine_le Q ρ u U ξ hT hball).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma opNorm_toEuclideanCLM_le_frobenius (U : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U)
    (WeightedCovariance.norm_toEuclideanCLM_le_frobenius U)

/-- Step-1 specialization of `macSamplePoints`: when `α 0 = 0`, `macSamplePoints ... 1 i` equals
`u₀ + U₀ (ξ i)`. -/
theorem macSamplePoints_one_apply (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ}
    (hα0 : α 0 = 0) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    macSamplePoints Q α γ u₀ U₀ ξ 1 i = u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ i) := by
  rw [macSamplePoints_succ, hα0, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt_zero i)),
    macMean_zero, macCovSqrt_zero]

private lemma macSamplePoints_one_fin (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ}
    (hα0 : α 0 = 0) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (fun i : Fin (α 1) ↦ macSamplePoints Q α γ u₀ U₀ ξ 1 i) =
      fun i : Fin (α 1) ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ i) :=
  funext fun i ↦ macSamplePoints_one_apply Q hα0 γ u₀ U₀ ξ i

/-- Step-1 difference equation for cumulative MAC when `α 0 = 0` and `0 < α 1`. -/
theorem macMean_one_sub_eq (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ} (hα0 : α 0 = 0)
    [NeZero (α 1)] (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    macMean Q α γ u₀ U₀ ξ 1 - u₀ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) U₀
        (∑ i : Fin (α 1), Finset.univ.softmax (fun j : Fin (α 1) ↦
          -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ j)))) i • ξ i) := by
  rw [macMean_succ, macSamplePoints_one_fin Q hα0, softminPoint_affine_eq,
    WeightedCovariance.weightedMean_def, add_sub_cancel_left]

/-- Step-1 covariance matrix factorization for cumulative MAC when `α 0 = 0`. -/
theorem macCovMatrix_one_eq (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ} (hα0 : α 0 = 0)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    macCovMatrix Q α γ u₀ U₀ ξ 0 =
      U₀ * WeightedCovariance.weightedCovariance
        (fun i : Fin (α 1) ↦ Finset.univ.softmax (fun j : Fin (α 1) ↦
          -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ j)))) i)
        (fun i : Fin (α 1) ↦ ξ i) * U₀ᵀ := by
  rw [macCovMatrix_def, macSamplePoints_one_fin Q hα0, softmaxCovariance_affine_eq]

/-- Step-1 squared Frobenius contraction for cumulative MAC when `α 0 = 0`. -/
theorem frobenius_norm_sq_macCovSqrt_one_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ}
    (hα0 : α 0 = 0) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ i : Fin (α 1), ξ i ∈ macBall d T) :
    ‖macCovSqrt Q α γ u₀ U₀ ξ 1‖ ^ 2 ≤
      (4 * T) * ‖U₀‖ ^ 2 *
        (1 - ∑ i : Fin (α 1), (Finset.univ.softmax (fun j : Fin (α 1) ↦
          -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ j)))) i) ^ 2) := by
  rw [macCovSqrt_succ, macSamplePoints_one_fin Q hα0]
  exact frobenius_norm_sq_softmaxCovarianceSqrt_affine_le Q (γ 1) u₀ U₀ (fun i ↦ ξ i) hT hball

end SingleStepAffine

/-! ### Fresh-batch MAC algorithm and step-1 coincidence -/

section FreshBatchAlgorithm

variable {d : ℕ}

/-- Single transition step of the fresh-batch MAC algorithm: draws a fresh sample batch
`ξ n : ℕ → EuclideanSpace ℝ (Fin d)` of size `α (n + 1)` transformed by `(uₙ, Uₙ)` and returns
the updated Gibbs–Boltzmann empirical mean `u_{n+1}` and covariance square root `U_{n+1}`. -/
noncomputable def macStepFresh (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  let pFin : Fin (α (n + 1)) → EuclideanSpace ℝ (Fin d) := fun i ↦
    st.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) st.2 (ξ n i)
  (ConsensusBased.softminPoint Q (γ (n + 1)) pFin,
    WeightedCovariance.softmaxCovarianceSqrt Q (γ (n + 1)) pFin)

/-- Definitional expansion of `macStepFresh`. -/
lemma macStepFresh_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
    macStepFresh Q α γ ξ n st =
      let pFin : Fin (α (n + 1)) → EuclideanSpace ℝ (Fin d) := fun i ↦
        st.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) st.2 (ξ n i)
      (ConsensusBased.softminPoint Q (γ (n + 1)) pFin,
        WeightedCovariance.softmaxCovarianceSqrt Q (γ (n + 1)) pFin) :=
  rfl

/-- Full trajectory `n ↦ (uₙ, Uₙ)` of the fresh-batch MAC algorithm starting from `(u₀, U₀)`. -/
noncomputable def macStateFresh (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (u₀, U₀)
  | n + 1 => macStepFresh Q α γ ξ n (macStateFresh Q α γ u₀ U₀ ξ n)

/-- Initial fresh-batch MAC state equals `(u₀, U₀)`. -/
@[simp]
lemma macStateFresh_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) : macStateFresh Q α γ u₀ U₀ ξ 0 = (u₀, U₀) :=
  rfl

/-- Recursive evaluation of `macStateFresh` at step `n + 1`. -/
lemma macStateFresh_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macStateFresh Q α γ u₀ U₀ ξ (n + 1) =
      macStepFresh Q α γ ξ n (macStateFresh Q α γ u₀ U₀ ξ n) :=
  rfl

/-- Empirical mean iterate `uₙ` of the fresh-batch MAC algorithm. -/
noncomputable def macMeanFresh (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (macStateFresh Q α γ u₀ U₀ ξ n).1

/-- Definitional expansion of `macMeanFresh`. -/
lemma macMeanFresh_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macMeanFresh Q α γ u₀ U₀ ξ n = (macStateFresh Q α γ u₀ U₀ ξ n).1 :=
  rfl

/-- Empirical covariance square-root iterate `Uₙ` of the fresh-batch MAC algorithm. -/
noncomputable def macCovSqrtFresh (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (macStateFresh Q α γ u₀ U₀ ξ n).2

/-- Definitional expansion of `macCovSqrtFresh`. -/
lemma macCovSqrtFresh_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovSqrtFresh Q α γ u₀ U₀ ξ n = (macStateFresh Q α γ u₀ U₀ ξ n).2 :=
  rfl

/-- Empirical covariance matrix `U_{n+1}^2` of the fresh-batch MAC algorithm at step `n + 1`. -/
noncomputable def macCovMatrixFresh (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  WeightedCovariance.softmaxCovariance Q (γ (n + 1))
    (fun i : Fin (α (n + 1)) ↦ macMeanFresh Q α γ u₀ U₀ ξ n +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n i))

/-- Initial fresh-batch empirical mean equals `u₀`. -/
@[simp]
lemma macMeanFresh_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) : macMeanFresh Q α γ u₀ U₀ ξ 0 = u₀ :=
  rfl

/-- Initial fresh-batch covariance square root equals `U₀`. -/
@[simp]
lemma macCovSqrtFresh_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) : macCovSqrtFresh Q α γ u₀ U₀ ξ 0 = U₀ :=
  rfl

/-- Recursive evaluation of `macMeanFresh` at step `n + 1`. -/
lemma macMeanFresh_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macMeanFresh Q α γ u₀ U₀ ξ (n + 1) =
      ConsensusBased.softminPoint Q (γ (n + 1))
        (fun i : Fin (α (n + 1)) ↦ macMeanFresh Q α γ u₀ U₀ ξ n +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n i)) :=
  rfl

/-- Recursive evaluation of `macCovSqrtFresh` at step `n + 1`. -/
lemma macCovSqrtFresh_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1) =
      WeightedCovariance.softmaxCovarianceSqrt Q (γ (n + 1))
        (fun i : Fin (α (n + 1)) ↦ macMeanFresh Q α γ u₀ U₀ ξ n +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n i)) :=
  rfl

/-- Definitional expansion of `macCovMatrixFresh`. -/
lemma macCovMatrixFresh_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovMatrixFresh Q α γ u₀ U₀ ξ n =
      WeightedCovariance.softmaxCovariance Q (γ (n + 1))
        (fun i : Fin (α (n + 1)) ↦ macMeanFresh Q α γ u₀ U₀ ξ n +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n i)) :=
  rfl

/-- Every positive-step fresh-batch covariance square root is positive semidefinite. -/
theorem macCovSqrtFresh_posSemidef (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1)).PosSemidef := by
  rw [macCovSqrtFresh_succ]
  exact WeightedCovariance.softmaxCovarianceSqrt_posSemidef _ _ _

/-- `macCovSqrtFresh ... (n + 1)` factors `macCovMatrixFresh ... n` as `U * Uᵀ`. -/
theorem macCovSqrtFresh_mul_transpose_self (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1) * (macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1))ᵀ =
      macCovMatrixFresh Q α γ u₀ U₀ ξ n := by
  rw [macCovSqrtFresh_succ, macCovMatrixFresh_def]
  exact WeightedCovariance.softmaxCovarianceSqrt_mul_transpose_self _ _ _

/-- When `α 0 = 0`, step 1 of fresh-batch MAC agrees with cumulative MAC fed batch `ξ 0`. -/
theorem macMeanFresh_one_eq_macMean_one (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ}
    (hα0 : α 0 = 0) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    macMeanFresh Q α γ u₀ U₀ ξ 1 = macMean Q α γ u₀ U₀ (ξ 0) 1 := by
  rw [macMeanFresh_succ, macMeanFresh_zero, macCovSqrtFresh_zero, macMean_succ,
    macSamplePoints_one_fin Q hα0]

/-- When `α 0 = 0`, step-1 covariance square root of fresh-batch MAC agrees with cumulative MAC fed
batch `ξ 0`. -/
theorem macCovSqrtFresh_one_eq_macCovSqrt_one (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ}
    (hα0 : α 0 = 0) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    macCovSqrtFresh Q α γ u₀ U₀ ξ 1 = macCovSqrt Q α γ u₀ U₀ (ξ 0) 1 := by
  rw [macCovSqrtFresh_succ, macMeanFresh_zero, macCovSqrtFresh_zero, macCovSqrt_succ,
    macSamplePoints_one_fin Q hα0]

end FreshBatchAlgorithm

/-! ### Fresh-batch MAC contraction chain and deterministic convergence -/

section FreshBatchContraction

variable {d : ℕ}

/-- Difference equation for fresh-batch MAC at step `n + 1`. -/
theorem macMeanFresh_succ_sub_eq (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) [NeZero (α (n + 1))] :
    macMeanFresh Q α γ u₀ U₀ ξ (n + 1) - macMeanFresh Q α γ u₀ U₀ ξ n =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n)
        (∑ i : Fin (α (n + 1)), Finset.univ.softmax (fun j : Fin (α (n + 1)) ↦
          -(γ (n + 1) * Q (macMeanFresh Q α γ u₀ U₀ ξ n +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n j)))) i •
          ξ n i) := by
  rw [macMeanFresh_succ, softminPoint_affine_eq, WeightedCovariance.weightedMean_def,
    add_sub_cancel_left]

/-- Covariance matrix factorization at step `n + 1` for fresh-batch MAC. -/
theorem macCovMatrixFresh_succ_eq (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovMatrixFresh Q α γ u₀ U₀ ξ n =
      macCovSqrtFresh Q α γ u₀ U₀ ξ n *
        WeightedCovariance.weightedCovariance
          (fun i : Fin (α (n + 1)) ↦ Finset.univ.softmax (fun j : Fin (α (n + 1)) ↦
            -(γ (n + 1) * Q (macMeanFresh Q α γ u₀ U₀ ξ n +
              Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n j)))) i)
          (fun i : Fin (α (n + 1)) ↦ ξ n i) *
        (macCovSqrtFresh Q α γ u₀ U₀ ξ n)ᵀ := by
  rw [macCovMatrixFresh_def, softmaxCovariance_affine_eq]

/-- Squared Frobenius contraction at step `n + 1` for fresh-batch MAC. -/
theorem frobenius_norm_sq_macCovSqrtFresh_succ_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ i : Fin (α (n + 1)), ξ n i ∈ macBall d T) :
    ‖macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1)‖ ^ 2 ≤
      (4 * T) * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ ^ 2 *
        (1 - ∑ i : Fin (α (n + 1)), (Finset.univ.softmax (fun j : Fin (α (n + 1)) ↦
          -(γ (n + 1) * Q (macMeanFresh Q α γ u₀ U₀ ξ n +
            Matrix.toEuclideanCLM (𝕜 := ℝ)
              (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n j)))) i) ^ 2) := by
  rw [macCovSqrtFresh_succ]
  exact frobenius_norm_sq_softmaxCovarianceSqrt_affine_le Q (γ (n + 1))
    (macMeanFresh Q α γ u₀ U₀ ξ n) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (fun i ↦ ξ n i) hT hball

/-- One-step Frobenius norm contraction `‖U_{n+1}‖ ≤ √(4 T) * ‖U_n‖`. -/
theorem frobenius_norm_macCovSqrtFresh_succ_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ i : Fin (α (n + 1)), ξ n i ∈ macBall d T) :
    ‖macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1)‖ ≤
      Real.sqrt (4 * T) * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ := by
  have hsq : ‖macCovSqrtFresh Q α γ u₀ U₀ ξ (n + 1)‖ ^ 2 ≤
      (Real.sqrt (4 * T) * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), macCovSqrtFresh_succ]
    exact frobenius_norm_sq_softmaxCovarianceSqrt_affine_le_mul Q (γ (n + 1))
      (macMeanFresh Q α γ u₀ U₀ ξ n) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (fun i ↦ ξ n i) hT hball
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Step-1 anchored Frobenius contraction `‖U_n‖ ≤ c ^ (n - 1) * ‖U_1‖` for `1 ≤ n`. -/
theorem frobenius_norm_macCovSqrtFresh_le_stepOne (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ n i, ξ n i ∈ macBall d T) {n : ℕ} (hn : 1 ≤ n) :
    ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ ≤
      Real.sqrt (4 * T) ^ (n - 1) * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | @succ k hk ih =>
      refine (frobenius_norm_macCovSqrtFresh_succ_le Q α γ u₀ U₀ ξ k hT
        (fun i ↦ hball k i)).trans ?_
      refine (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ']
      congr 2; omega

/-- Step-1-weighted Frobenius contraction for `1 ≤ n`. -/
theorem frobenius_norm_macCovSqrtFresh_le_sqrt (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ n i, ξ n i ∈ macBall d T) {n : ℕ} (hn : 1 ≤ n) :
    ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ ≤
      Real.sqrt (4 * T) ^ n * ‖U₀‖ *
        Real.sqrt (1 - ∑ i : Fin (α 1), (Finset.univ.softmax (fun j : Fin (α 1) ↦
          -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ 0 j)))) i) ^ 2) := by
  let w : Fin (α 1) → ℝ := fun i ↦ Finset.univ.softmax
    (fun j : Fin (α 1) ↦ -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ 0 j)))) i
  have h1w : 0 ≤ 1 - ∑ i : Fin (α 1), w i ^ 2 := by
    rcases eq_or_ne (α 1) 0 with h0 | hpos
    · simp [w, h0]
    · let _ : NeZero (α 1) := ⟨hpos⟩
      have hsum : ∑ i : Fin (α 1), w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
      have hsq_le : ∑ i : Fin (α 1), w i ^ 2 ≤ ∑ i : Fin (α 1), w i :=
        Finset.sum_le_sum fun i _ ↦ by
          have := Finset.univ.softmax_nonneg
            (fun j : Fin (α 1) ↦ -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ 0 j)))) i
          have := Finset.univ.softmax_le_one
            (fun j : Fin (α 1) ↦ -(γ 1 * Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ 0 j))))
            (Finset.mem_univ i)
          nlinarith
      linarith
  have hU1_sq : ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ ^ 2 ≤
      (Real.sqrt (4 * T) * ‖U₀‖ * Real.sqrt (1 - ∑ i : Fin (α 1), w i ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h1w]
    simpa only [macMeanFresh_zero, macCovSqrtFresh_zero] using
      frobenius_norm_sq_macCovSqrtFresh_succ_le Q α γ u₀ U₀ ξ 0 hT (fun i ↦ hball 0 i)
  have hU1 := le_of_sq_le_sq hU1_sq (by positivity)
  refine (frobenius_norm_macCovSqrtFresh_le_stepOne Q α γ u₀ U₀ ξ hT hball hn).trans ?_
  refine (mul_le_mul_of_nonneg_left hU1 (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-- Geometric Frobenius contraction `‖U_n‖ ≤ √(4 T) ^ n * ‖U₀‖` for all `n`. -/
theorem frobenius_norm_macCovSqrtFresh_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ n i, ξ n i ∈ macBall d T) (n : ℕ) :
    ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ ≤ Real.sqrt (4 * T) ^ n * ‖U₀‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
      refine (frobenius_norm_macCovSqrtFresh_succ_le Q α γ u₀ U₀ ξ k hT
        (fun i ↦ hball k i)).trans ?_
      refine (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← mul_assoc, ← pow_succ']

/-- Subordinate 2-norm bound for `macCovSqrtFresh`. -/
theorem opNorm_toEuclideanCLM_macCovSqrtFresh_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n)‖ ≤
      ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ :=
  opNorm_toEuclideanCLM_le_frobenius _

/-- One-step mean increment bound `‖u_{n+1} - u_n‖ ≤ (√(4 T) / 2) * ‖U_n‖`. -/
theorem norm_macMeanFresh_succ_sub_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) [NeZero (α (n + 1))] {T : ℝ}
    (hball : ∀ i : Fin (α (n + 1)), ξ n i ∈ macBall d T) :
    ‖macMeanFresh Q α γ u₀ U₀ ξ (n + 1) - macMeanFresh Q α γ u₀ U₀ ξ n‖ ≤
      (Real.sqrt (4 * T) / 2) * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ := by
  let w : Fin (α (n + 1)) → ℝ := fun i ↦ Finset.univ.softmax (fun j : Fin (α (n + 1)) ↦
    -(γ (n + 1) * Q (macMeanFresh Q α γ u₀ U₀ ξ n +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrtFresh Q α γ u₀ U₀ ξ n) (ξ n j)))) i
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ Finset.univ.softmax_nonneg _ i
  have hw_sum : ∑ i : Fin (α (n + 1)), w i = 1 := Finset.sum_softmax Finset.univ_nonempty _
  have hsqrt : Real.sqrt T = Real.sqrt (4 * T) / 2 := by
    rw [show (4 : ℝ) * T = 2 ^ 2 * T by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  have hsum_norm : ‖∑ i : Fin (α (n + 1)), w i • ξ n i‖ ≤ Real.sqrt (4 * T) / 2 := by
    calc
      ‖∑ i : Fin (α (n + 1)), w i • ξ n i‖
        ≤ ∑ i : Fin (α (n + 1)), ‖w i • ξ n i‖ := norm_sum_le _ _
      _ = ∑ i : Fin (α (n + 1)), w i * ‖ξ n i‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i)]
      _ ≤ ∑ i : Fin (α (n + 1)), w i * Real.sqrt T := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (mem_macBall_iff.mp (hball i)))
              (hw_nonneg i)
      _ = Real.sqrt (4 * T) / 2 := by rw [← Finset.sum_mul, hw_sum, one_mul, hsqrt]
  rw [macMeanFresh_succ_sub_eq]
  refine (WeightedCovariance.norm_toEuclideanCLM_le_frobenius _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hsum_norm (norm_nonneg _)

/-- Geometric mean increment bound `‖u_{n+1} - u_n‖ ≤ √(4 T) ^ (n + 1) * ‖U₀‖`. -/
theorem norm_macMeanFresh_succ_sub_le_pow (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) [NeZero (α (n + 1))] {T : ℝ} (hT : 0 ≤ T)
    (hball : ∀ k i, ξ k i ∈ macBall d T) :
    ‖macMeanFresh Q α γ u₀ U₀ ξ (n + 1) - macMeanFresh Q α γ u₀ U₀ ξ n‖ ≤
      Real.sqrt (4 * T) ^ (n + 1) * ‖U₀‖ := by
  refine (norm_macMeanFresh_succ_sub_le Q α γ u₀ U₀ ξ n (fun i ↦ hball n i)).trans ?_
  refine (mul_le_mul (half_le_self (Real.sqrt_nonneg _))
    (frobenius_norm_macCovSqrtFresh_le Q α γ u₀ U₀ ξ hT hball n)
    (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, ← pow_succ']

/-- Step-1 anchored mean increment bound `‖u_{n+1} - u_n‖ ≤ √(4 T) ^ n * ‖U_1‖` for `1 ≤ n`. -/
theorem norm_macMeanFresh_succ_sub_le_stepOne (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) [NeZero (α (n + 1))]
    {T : ℝ} (hT : 0 ≤ T) (hball : ∀ k i, ξ k i ∈ macBall d T) :
    ‖macMeanFresh Q α γ u₀ U₀ ξ (n + 1) - macMeanFresh Q α γ u₀ U₀ ξ n‖ ≤
      Real.sqrt (4 * T) ^ n * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ := by
  refine (norm_macMeanFresh_succ_sub_le Q α γ u₀ U₀ ξ n (fun i ↦ hball n i)).trans ?_
  refine (mul_le_mul (half_le_self (Real.sqrt_nonneg _))
    (frobenius_norm_macCovSqrtFresh_le_stepOne Q α γ u₀ U₀ ξ hT hball hn)
    (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

private lemma sum_Ico_sub_eq {E : Type*} [AddCommGroup E] (f : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    f n - f m = ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | @succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ← ih]; abel

private lemma sum_Ico_pow_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (m n : ℕ) :
    ∑ k ∈ Finset.Ico m n, c ^ k ≤ c ^ m / (1 - c) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← Finset.mul_sum]
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0 m)
  rw [geom_sum_eq hc1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hc0 _)) (sub_pos.mpr hc1).le

/-- Cauchy difference bound for fresh-batch MAC iterates: for `0 ≤ T < 1 / 4` and `m ≤ n`,
`‖u_n - u_m‖ ≤ ‖U₀‖ * (c ^ m / (1 - c))` where `c = √(4 T)`. -/
theorem norm_macMeanFresh_sub_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T) (hα : ∀ k, 1 ≤ k → 0 < α k) {m n : ℕ} (hmn : m ≤ n) :
    ‖macMeanFresh Q α γ u₀ U₀ ξ n - macMeanFresh Q α γ u₀ U₀ ξ m‖ ≤
      ‖U₀‖ * (Real.sqrt (4 * T) ^ m / (1 - Real.sqrt (4 * T))) := by
  set c : ℝ := Real.sqrt (4 * T)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hsum_le : ∑ k ∈ Finset.Ico m n, c ^ (k + 1) ≤ c ^ m / (1 - c) := by
    simp_rw [pow_succ', ← Finset.mul_sum]
    simpa only [one_mul] using mul_le_mul hc1.le (sum_Ico_pow_le hc0 hc1 m n)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hc0 _) zero_le_one
  calc
    ‖macMeanFresh Q α γ u₀ U₀ ξ n - macMeanFresh Q α γ u₀ U₀ ξ m‖
      = ‖∑ k ∈ Finset.Ico m n,
          (macMeanFresh Q α γ u₀ U₀ ξ (k + 1) - macMeanFresh Q α γ u₀ U₀ ξ k)‖ := by
          rw [sum_Ico_sub_eq (macMeanFresh Q α γ u₀ U₀ ξ) hmn]
    _ ≤ ∑ k ∈ Finset.Ico m n,
          ‖macMeanFresh Q α γ u₀ U₀ ξ (k + 1) - macMeanFresh Q α γ u₀ U₀ ξ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico m n, c ^ (k + 1) * ‖U₀‖ := Finset.sum_le_sum fun k _ ↦ by
          let _ : NeZero (α (k + 1)) := ⟨(hα (k + 1) (Nat.succ_pos k)).ne'⟩
          exact norm_macMeanFresh_succ_sub_le_pow Q α γ u₀ U₀ ξ k hT0 hball
    _ = ‖U₀‖ * ∑ k ∈ Finset.Ico m n, c ^ (k + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ‖U₀‖ * (c ^ m / (1 - c)) := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)

/-- Step-1 anchored Cauchy bound: for `0 ≤ T < 1 / 4` and `1 ≤ n`,
`‖u_n - u_1‖ ≤ ‖U_1‖ * (c / (1 - c))` where `c = √(4 T)`. -/
theorem norm_macMeanFresh_sub_one_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T) (hα : ∀ k, 1 ≤ k → 0 < α k) {n : ℕ} (hn : 1 ≤ n) :
    ‖macMeanFresh Q α γ u₀ U₀ ξ n - macMeanFresh Q α γ u₀ U₀ ξ 1‖ ≤
      ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ * (Real.sqrt (4 * T) / (1 - Real.sqrt (4 * T))) := by
  set c : ℝ := Real.sqrt (4 * T)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  calc
    ‖macMeanFresh Q α γ u₀ U₀ ξ n - macMeanFresh Q α γ u₀ U₀ ξ 1‖
      = ‖∑ k ∈ Finset.Ico 1 n,
          (macMeanFresh Q α γ u₀ U₀ ξ (k + 1) - macMeanFresh Q α γ u₀ U₀ ξ k)‖ := by
          rw [sum_Ico_sub_eq (macMeanFresh Q α γ u₀ U₀ ξ) hn]
    _ ≤ ∑ k ∈ Finset.Ico 1 n,
          ‖macMeanFresh Q α γ u₀ U₀ ξ (k + 1) - macMeanFresh Q α γ u₀ U₀ ξ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico 1 n, c ^ k * ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ :=
          Finset.sum_le_sum fun k hk ↦ by
            let _ : NeZero (α (k + 1)) := ⟨(hα (k + 1) (Nat.succ_pos k)).ne'⟩
            exact norm_macMeanFresh_succ_sub_le_stepOne Q α γ u₀ U₀ ξ
              (Finset.mem_Ico.mp hk).1 hT0 hball
    _ = ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ * ∑ k ∈ Finset.Ico 1 n, c ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ‖macCovSqrtFresh Q α γ u₀ U₀ ξ 1‖ * (c / (1 - c)) := mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using sum_Ico_pow_le hc0 hc1 1 n) (norm_nonneg _)

/-- Existence and uniform geometric convergence rate of the fresh-batch MAC limit `u_∞` for fixed
schedules `(α, γ)` when `0 ≤ T < 1 / 4`. -/
theorem exists_limit_macMeanFresh (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T) (hα : ∀ k, 1 ≤ k → 0 < α k) :
    ∃ uInf : EuclideanSpace ℝ (Fin d),
      Tendsto (macMeanFresh Q α γ u₀ U₀ ξ) atTop (𝓝 uInf) ∧
        ∀ n : ℕ, ‖macMeanFresh Q α γ u₀ U₀ ξ n - uInf‖ ≤
          (‖U₀‖ / (1 - Real.sqrt (4 * T))) * Real.sqrt (4 * T) ^ n := by
  set c : ℝ := Real.sqrt (4 * T)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have htend_bound : Tendsto (fun m : ℕ ↦ (‖U₀‖ / (1 - c)) * c ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul _
  have hcauchy : CauchySeq (macMeanFresh Q α γ u₀ U₀ ξ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := (htend_bound.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    have hdist {a b : ℕ} (hab : a ≤ b) (ha : M ≤ a) :
        dist (macMeanFresh Q α γ u₀ U₀ ξ a) (macMeanFresh Q α γ u₀ U₀ ξ b) < ε := by
      rw [dist_comm, dist_eq_norm]
      have h1 := norm_macMeanFresh_sub_le Q α γ u₀ U₀ ξ hT0 hT hball hα hab
      have h2 : (‖U₀‖ / (1 - c)) * c ^ a ≤ (‖U₀‖ / (1 - c)) * c ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1.le ha) (by positivity)
      linarith [hM M le_rfl, show ‖U₀‖ * (c ^ a / (1 - c)) = (‖U₀‖ / (1 - c)) * c ^ a by ring]
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hdist hmn hm
    · rw [dist_comm]; exact hdist hnm hn
  obtain ⟨uInf, huInf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨uInf, huInf, fun m ↦ le_of_tendsto (tendsto_const_nhds.sub huInf).norm ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hmn
  rw [norm_sub_rev]
  have h1 := norm_macMeanFresh_sub_le Q α γ u₀ U₀ ξ hT0 hT hball hα hmn
  linarith [show ‖U₀‖ * (c ^ m / (1 - c)) = (‖U₀‖ / (1 - c)) * c ^ m by ring]

/-- Telescoping expansion of fresh-batch MAC iterates for `1 ≤ n`. -/
theorem macMeanFresh_eq_add_sum (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    macMeanFresh Q α γ u₀ U₀ ξ n =
      u₀ + (macMeanFresh Q α γ u₀ U₀ ξ 1 - u₀) +
        ∑ j ∈ Finset.Ico 1 n,
          (macMeanFresh Q α γ u₀ U₀ ξ (j + 1) - macMeanFresh Q α γ u₀ U₀ ξ j) := by
  rw [← sum_Ico_sub_eq (macMeanFresh Q α γ u₀ U₀ ξ) hn]; abel

/-- Uniform boundedness of the fresh-batch MAC mean sequence on `macBall d T` for
`0 ≤ T < 1 / 4`. -/
theorem bounded_macMeanFresh_of_ball (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T) (hα : ∀ k, 1 ≤ k → 0 < α k) (n : ℕ) :
    ‖macMeanFresh Q α γ u₀ U₀ ξ n - u₀‖ ≤ ‖U₀‖ / (1 - Real.sqrt (4 * T)) := by
  simpa only [macMeanFresh_zero, pow_zero, mul_div_assoc', mul_one] using
    norm_macMeanFresh_sub_le Q α γ u₀ U₀ ξ hT0 hT hball hα (Nat.zero_le n)

/-- Uniform boundedness of the fresh-batch MAC covariance square-root sequence on `macBall d T` for
`0 ≤ T < 1 / 4`. -/
theorem bounded_macCovSqrtFresh_of_ball (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T) (n : ℕ) :
    ‖macCovSqrtFresh Q α γ u₀ U₀ ξ n‖ ≤ ‖U₀‖ := by
  have hc1 : Real.sqrt (4 * T) ≤ 1 := ((Real.sqrt_lt' one_pos).mpr (by linarith)).le
  refine (frobenius_norm_macCovSqrtFresh_le Q α γ u₀ U₀ ξ hT0 hball n).trans ?_
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_one₀ (Real.sqrt_nonneg _) hc1) (norm_nonneg U₀)

/-- Deterministic bridge from step-1 convergence `(u_1, U_1) → (xStar, 0)` as `(N, g) → +∞` to
joint convergence `u_n → xStar` as `(n, N, g) → +∞`. -/
theorem tendsto_macMeanFresh_of_stepOne (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β) (hα1 : 0 < α 1 (β 1))
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) (hball : ∀ n i, ξ n i ∈ macBall d T)
    (hu1 : Tendsto (fun p : ℕ × ℝ ↦
      macMeanFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1)
      (atTop ×ˢ atTop) (𝓝 xStar))
    (hU1 : Tendsto (fun p : ℕ × ℝ ↦
      macCovSqrtFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1)
      (atTop ×ˢ atTop) (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦
      macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 xStar) := by
  set c : ℝ := Real.sqrt (4 * T)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  set K : ℝ := c / (1 - c)
  have hK0 : 0 ≤ K := div_nonneg hc0 (sub_pos.mpr hc1).le
  have hK1 : 0 < K + 1 := by linarith
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hev_u : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ atTop,
      ‖macMeanFresh Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀ ξ 1 - xStar‖ < ε / 2 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hu1) (ε / 2) (half_pos hε)
  have hev_U : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ atTop,
      ‖macCovSqrtFresh Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀ ξ 1‖ <
        (ε / 2) / (K + 1) := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp hU1) ((ε / 2) / (K + 1)) (div_pos (half_pos hε) hK1)
  have hev_prod := hev_u.and hev_U
  rw [Filter.eventually_prod_iff] at hev_prod
  rcases hev_prod with ⟨p1, hp1, p2, hp2, hp12⟩
  obtain ⟨N₀, hN₀⟩ := hp1.exists_forall_of_atTop
  obtain ⟨g₀, hg₀⟩ := hp2.exists_forall_of_atTop
  refine Filter.mem_of_superset (Filter.prod_mem_prod (Filter.Ici_mem_atTop 1)
    (Filter.prod_mem_prod (Filter.Ici_mem_atTop (max 1 N₀)) (Filter.Ici_mem_atTop g₀))) ?_
  rintro ⟨n, N, g⟩ ⟨hn, hN, hg⟩
  have hαpos : ∀ k, 1 ≤ k → 0 < macAlpha α β N k := fun k hk ↦
    macAlpha_pos hsched ((le_max_left 1 N₀).trans hN) hα1 hk
  have hstep := norm_macMeanFresh_sub_one_le Q (macAlpha α β N) (macGamma γ β g)
    u₀ U₀ ξ hT0 hT hball hαpos hn
  have hpair := hp12 (hN₀ N ((le_max_right 1 N₀).trans hN)) (hg₀ g hg)
  have hU_lt : ‖macCovSqrtFresh Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1‖ * K < ε / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hpair.2 hK1).trans_eq (div_mul_cancel₀ (ε / 2) hK1.ne'))
  change dist (macMeanFresh Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ n) xStar < ε
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hstep.trans_lt hU_lt) hpair.1).trans_eq (add_halves ε))

/-- Direct convergence `U_n → 0` as `(n, N, g) → +∞` for `0 ≤ T < 1 / 4`, uniform in `(N, g)`. -/
theorem tendsto_macCovSqrtFresh_atTop (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℕ → ℕ) (γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T) :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦
      macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) := by
  set c : ℝ := Real.sqrt (4 * T)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ c ^ n * ‖U₀‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖U₀‖
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine Filter.mem_of_superset
    (Filter.prod_mem_prod (Filter.Ici_mem_atTop n₀) Filter.univ_mem) ?_
  rintro ⟨n, N, g⟩ ⟨hn, _⟩
  change dist (macCovSqrtFresh Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ n) 0 < ε
  rw [dist_zero_right]
  exact (frobenius_norm_macCovSqrtFresh_le Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ
    hT0 hball n).trans_lt (hn₀ n hn)

/-- Deterministic bridge from step-1 covariance convergence `U_1 → 0` as `(N, g) → +∞` to joint
convergence `U_n → 0` as `(n, N, g) → +∞` (holding even at the boundary `T ≤ 1 / 4`). -/
theorem tendsto_macCovSqrtFresh_of_stepOne (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (hball : ∀ n i, ξ n i ∈ macBall d T)
    (hU1 : Tendsto (fun p : ℕ × ℝ ↦
      macCovSqrtFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1)
      (atTop ×ˢ atTop) (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ × ℝ ↦
      macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) := by
  have hc1 : Real.sqrt (4 * T) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hev_U : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ atTop,
      ‖macCovSqrtFresh Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀ ξ 1‖ < ε := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hU1) ε hε
  rw [Filter.eventually_prod_iff] at hev_U
  rcases hev_U with ⟨p1, hp1, p2, hp2, hp12⟩
  obtain ⟨N₀, hN₀⟩ := hp1.exists_forall_of_atTop
  obtain ⟨g₀, hg₀⟩ := hp2.exists_forall_of_atTop
  refine Filter.mem_of_superset (Filter.prod_mem_prod (Filter.Ici_mem_atTop 1)
    (Filter.prod_mem_prod (Filter.Ici_mem_atTop N₀) (Filter.Ici_mem_atTop g₀))) ?_
  rintro ⟨n, N, g⟩ ⟨hn, hN, hg⟩
  have hbound :
      ‖macCovSqrtFresh Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ n‖ ≤
        ‖macCovSqrtFresh Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1‖ := by
    refine (frobenius_norm_macCovSqrtFresh_le_stepOne Q (macAlpha α β N) (macGamma γ β g)
      u₀ U₀ ξ hT0 hball hn).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (Real.sqrt_nonneg _) hc1) (norm_nonneg _)
  change dist (macCovSqrtFresh Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ n) 0 < ε
  rw [dist_zero_right]
  exact hbound.trans_lt (hp12 (hN₀ N hN) (hg₀ g hg))

end FreshBatchContraction

end Papers.arxiv_2304_12248
