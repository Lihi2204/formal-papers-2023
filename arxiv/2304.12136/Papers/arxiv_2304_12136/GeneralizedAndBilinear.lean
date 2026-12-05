module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.DecouplingAndDecorrelation

/-!
# Generalized StoSAG, Two-Sided and Mirrored Variants, and Exact Bilinear Analysis

This module formalizes Section 6 and Appendix D (`sec:linear_example`) of Raanes, Stordal, and
Lorentzen (*Review of ensemble gradients for robust optimisation*, `arXiv:2304.12136v1`):

- **Generalized StoSAG, pooling, hybrid estimator, two-point reduction, and mirroring**
  (Section 6, `generalizedStosagGrad_eq_avg_ratio`,
  `pooledCrossCov_mul_pooledCov_pinv_eq_pairedGrad`,
  `ensembleMean_pooledControlEnsemble_of_const_mean`,
  `pooledParamControlCrossCov_eq_zero_of_const_mean`,
  `pooledSampleCov_eq_scaled_sum_of_equal_mean`, `sampleCov_twoPointEnsemble`,
  `sum_twoPointSampleCov_eq`, `sampleCrossCov_twoPointEnsemble`, `sum_twoPointSampleCrossCov_eq`,
  `generalizedStosagGrad_twoPoint_eq`, `twoSidedGrad_mirrored_eq`,
  `mirroredGrad_eq_stosagGrad_of_midpoint_avg`): ratio-of-averages cancellation, pooling both
  covariances recovering `pairedGrad`, zero pooled parameter-control cross-covariance for
  equal-mean sub-ensembles, exact pooled covariance scaling under equal means, and for $N_m = 2$,
  simplification via `eq:pinv_identity` to `twoSidedGrad` (`eq:ensgrad_2s`), mirroring
  (`eq:ensgrad_mirrored`), and midpoint reflection (`eq:loss_mirrored`) recovering `stosagGrad`.
- **Exact linear / bilinear example** (Appendix C & Appendix D, `sec:linear_example`):
  for $\ell(\mathbf{x}, \mathbf{u}) = \mathbf{1}^{\mathsf{T}} (A \mathbf{x} + B \mathbf{u})$,
  exact formulas for the analytic gradient (`hasFDerivAt_bilinearLoss`), the paired gradient error
  $\mathbf{1}^{\mathsf{T}} A \mathbf{X} \tilde{\mathbf{U}}^+$ (`pairedGrad_bilinearLoss`,
  `pairedGrad_bilinearLoss_fullRank`), exact recovery by StoSAG (`stosagGrad_bilinearLoss`,
  `stosagGrad_bilinearLoss_fullRank`), generalized and hybrid StoSAG formulas
  (`generalizedStosagGrad_bilinearLoss`, `hybridStosagGrad_bilinearLoss`), exact recovery by
  two-sided and mirrored StoSAG (`twoSidedGrad_bilinearLoss_fullRank`,
  `mirroredGrad_bilinearLoss_fullRank`), and exact error elimination by decorrelation
  (`decorrelatedGrad_bilinearLoss_fullRank`), together with the concrete non-vacuity witness on
  $\mathbb{R}^2$ (`exists_bilinearLoss_fullRank_witness`).

## Main declarations

- `Papers.arxiv_2304_12136.generalizedStosagGrad_eq_avg_ratio`,
  `Papers.arxiv_2304_12136.pooledCrossCov_mul_pooledCov_pinv_eq_pairedGrad`,
  `Papers.arxiv_2304_12136.pooledParamControlCrossCov_eq_zero_of_const_mean`,
  `Papers.arxiv_2304_12136.pooledSampleCov_eq_scaled_sum_of_equal_mean`,
  `Papers.arxiv_2304_12136.sampleCov_twoPointEnsemble`,
  `Papers.arxiv_2304_12136.sum_twoPointSampleCov_eq`,
  `Papers.arxiv_2304_12136.sampleCrossCov_twoPointEnsemble`,
  `Papers.arxiv_2304_12136.sum_twoPointSampleCrossCov_eq`,
  `Papers.arxiv_2304_12136.generalizedStosagGrad_twoPoint_eq`,
  `Papers.arxiv_2304_12136.twoSidedGrad_mirrored_eq`,
  `Papers.arxiv_2304_12136.mirroredGrad_eq_stosagGrad_of_midpoint_avg`.
- `Papers.arxiv_2304_12136.bilinearLoss`, `Papers.arxiv_2304_12136.hasFDerivAt_bilinearLoss`,
  `Papers.arxiv_2304_12136.pairedGrad_bilinearLoss`,
  `Papers.arxiv_2304_12136.stosagGrad_bilinearLoss`,
  `Papers.arxiv_2304_12136.stosagGrad_bilinearLoss_fullRank`,
  `Papers.arxiv_2304_12136.generalizedStosagGrad_bilinearLoss`,
  `Papers.arxiv_2304_12136.hybridStosagGrad_bilinearLoss`,
  `Papers.arxiv_2304_12136.decorrelatedGrad_bilinearLoss_fullRank`,
  `Papers.arxiv_2304_12136.exists_bilinearLoss_fullRank_witness`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{sec:general_stosag}`, `\label{eq:loss_mirrored}` (Section 6):
  `generalizedStosagGrad_eq_avg_ratio`, `pooledCrossCov_mul_pooledCov_pinv_eq_pairedGrad`,
  `pooledParamControlCrossCov_eq_zero_of_const_mean`, `pooledSampleCov_eq_scaled_sum_of_equal_mean`,
  `sampleCov_twoPointEnsemble`, `sum_twoPointSampleCov_eq`, `sampleCrossCov_twoPointEnsemble`,
  `sum_twoPointSampleCrossCov_eq`, `generalizedStosagGrad_twoPoint_eq`, `twoSidedGrad_mirrored_eq`,
  `mirroredGrad_eq_stosagGrad_of_midpoint_avg`.
- `\label{eq:Loss_linear}`, `\label{sec:linear_example}`
  (Appendix D): `bilinearLoss`, `hasFDerivAt_bilinearLoss`, `pairedGrad_bilinearLoss`,
  `stosagGrad_bilinearLoss`, `stosagGrad_bilinearLoss_fullRank`,
  `generalizedStosagGrad_bilinearLoss`, `hybridStosagGrad_bilinearLoss`,
  `twoSidedGrad_bilinearLoss_fullRank`, `mirroredGrad_bilinearLoss_fullRank`,
  `decorrelatedGrad_bilinearLoss_fullRank`, `exists_bilinearLoss_fullRank_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Matrix Finset
open scoped Matrix

/-! ### Generalized StoSAG, pooling, two-point reduction, and mirroring (Section 6) -/

section TwoPointBasic

variable {dx du M : Type*}

/-- Two-point sub-ensemble matrix with columns `v` and `w` (`Fin 2` columns). -/
def twoPointEnsemble (v w : du → ℝ) : Matrix du (Fin 2) ℝ :=
  fun i k ↦ if k = 0 then v i else w i

theorem twoPointEnsemble_def (v w : du → ℝ) :
    twoPointEnsemble v w = fun i k ↦ if k = 0 then v i else w i := rfl

@[simp, grind =]
theorem twoPointEnsemble_apply_zero (v w : du → ℝ) (i : du) :
    twoPointEnsemble v w i 0 = v i := rfl

@[simp, grind =]
theorem twoPointEnsemble_apply_one (v w : du → ℝ) (i : du) :
    twoPointEnsemble v w i 1 = w i := rfl

/-- The sample mean of a two-point ensemble `{v, w}` is `(v + w) / 2`. -/
theorem ensembleMean_twoPointEnsemble (v w : du → ℝ) (i : du) :
    ensembleMean (twoPointEnsemble v w) i = (v i + w i) / 2 := by
  simp only [ensembleMean_apply, Fintype.card_fin, Fin.sum_univ_two, twoPointEnsemble_apply_zero,
    twoPointEnsemble_apply_one]
  ring

/-- The anomalies of a two-point ensemble `{v, w}` are symmetric about zero:
$\tilde{v} = (v - w)/2$ and $\tilde{w} = -(v - w)/2$ (Section 6.3). -/
theorem centeredMatrix_twoPointEnsemble_zero (v w : du → ℝ) (i : du) :
    centeredMatrix (twoPointEnsemble v w) i 0 = (v i - w i) / 2 := by
  rw [centeredMatrix_apply, twoPointEnsemble_apply_zero, ensembleMean_twoPointEnsemble]
  ring

theorem centeredMatrix_twoPointEnsemble_one (v w : du → ℝ) (i : du) :
    centeredMatrix (twoPointEnsemble v w) i 1 = -((v i - w i) / 2) := by
  rw [centeredMatrix_apply, twoPointEnsemble_apply_one, ensembleMean_twoPointEnsemble]
  ring

/-- Single-member two-point sample covariance (Section 6.3):
$\bar{C}_{u, m} = \frac{1}{2} (v_m - w_m)(v_m - w_m)^{\mathsf{T}}$. -/
theorem sampleCov_twoPointEnsemble (v w : du → ℝ) (i j : du) :
    sampleCov (twoPointEnsemble v w) i j = (2 : ℝ)⁻¹ * ((v i - w i) * (v j - w j)) := by
  simp only [sampleCov_apply, Fintype.card_fin, Fin.sum_univ_two,
    centeredMatrix_twoPointEnsemble_zero, centeredMatrix_twoPointEnsemble_one]
  norm_num
  ring

/-- **Sum of two-point sample covariances** (Section 6.3, `eq:mean_cov2`):
$\sum_m \bar{C}_{u, m} = \frac{1}{2} (V - W)(V - W)^{\mathsf{T}}$. -/
theorem sum_twoPointSampleCov_eq [Fintype M] (V W : Matrix du M ℝ) :
    (∑ m : M, sampleCov (twoPointEnsemble (fun i ↦ V i m) (fun i ↦ W i m))) =
      ((2 : ℝ)⁻¹) • ((V - W) * (V - W)ᵀ) := by
  ext i j
  simp only [Matrix.sum_apply, sampleCov_twoPointEnsemble, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]

/-- **Single-member two-point sample cross-covariance** (Section 6.3, `eq:crosscov_m`):
$\bar{\mathbf{c}}_m = \frac{1}{2} [\ell(x_m, v_m) - \ell(x_m, w_m)] (v_m - w_m)^{\mathsf{T}}$. -/
theorem sampleCrossCov_twoPointEnsemble (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (x : dx → ℝ) (v w : du → ℝ) (u : Unit) (i : du) :
    sampleCrossCov (fun z (_ : Unit) ↦ loss x z) (twoPointEnsemble v w) u i =
      (2 : ℝ)⁻¹ * ((loss x v - loss x w) * (v i - w i)) := by
  simp only [sampleCrossCov_apply, Fintype.card_fin, Fin.sum_univ_two,
    centeredMatrix_twoPointEnsemble_zero, centeredMatrix_twoPointEnsemble_one]
  have hv : (fun k ↦ twoPointEnsemble v w k 0) = v := rfl
  have hw : (fun k ↦ twoPointEnsemble v w k 1) = w := rfl
  rw [hv, hw]
  norm_num
  ring

/-- Sum of two-point sample cross-covariances in matrix form (Section 6.3):
$\sum_m \bar{\mathbf{c}}_m = \frac{1}{2} [\ell(X, V) - \ell(X, W)](V - W)^{\mathsf{T}}$. -/
theorem sum_twoPointSampleCrossCov_eq [Fintype M] (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (V W : Matrix du M ℝ) :
    (∑ m : M, sampleCrossCov (fun z (_ : Unit) ↦ loss (fun i ↦ X i m) z)
        (twoPointEnsemble (fun i ↦ V i m) (fun i ↦ W i m))) =
      ((2 : ℝ)⁻¹) • ((pairedRow loss X V - pairedRow loss X W) * (V - W)ᵀ) := by
  ext u i
  simp only [Matrix.sum_apply, sampleCrossCov_twoPointEnsemble, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, pairedRow_apply, smul_eq_mul,
    Finset.mul_sum]

end TwoPointBasic

section PooledEnsemble

variable {dx du M : Type*} [Fintype M]

/-- If every sub-ensemble `Us m` has the same sample mean `μ`, then the pooled control ensemble
also has sample mean `μ`. -/
theorem ensembleMean_pooledControlEnsemble_of_const_mean [Nonempty M]
    {Nm : M → Type*} [∀ m, Fintype (Nm m)] [∀ m, Nonempty (Nm m)]
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) (μ : du → ℝ)
    (hmean : ∀ m : M, ensembleMean (Us m) = μ) :
    ensembleMean (pooledControlEnsemble Us) = μ := by
  have hnonempty : Nonempty (Σ m : M, Nm m) :=
    let ⟨m₀⟩ := ‹Nonempty M›
    let ⟨k₀⟩ := ‹∀ m, Nonempty (Nm m)› m₀
    ⟨⟨m₀, k₀⟩⟩
  have hcard_tot : (Fintype.card (Σ m : M, Nm m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i
  rw [ensembleMean_apply, Fintype.sum_sigma]
  have hinner : ∀ m : M, ∑ k : Nm m, pooledControlEnsemble Us i ⟨m, k⟩ =
      (Fintype.card (Nm m) : ℝ) * μ i := fun m ↦ by
    have hcm : (Fintype.card (Nm m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hm := congrFun (hmean m) i
    simp only [ensembleMean_apply] at hm
    simp only [pooledControlEnsemble_apply]
    calc
      ∑ k : Nm m, Us m i k
          = (Fintype.card (Nm m) : ℝ) * ((Fintype.card (Nm m) : ℝ)⁻¹ * ∑ k : Nm m, Us m i k) := by
            field_simp [hcm]
      _ = (Fintype.card (Nm m) : ℝ) * μ i := by rw [hm]
  simp_rw [hinner, ← Finset.sum_mul]
  have hcard_eq : ∑ m : M, (Fintype.card (Nm m) : ℝ) = (Fintype.card (Σ m : M, Nm m) : ℝ) := by
    rw [Fintype.card_sigma]
    push_cast
    rfl
  rw [hcard_eq]
  field_simp [hcard_tot]

/-- **Zero pooled parameter-control cross-covariance under constant sub-ensemble mean**
(Section 6, lines 1105–1107 and 1125–1126): whenever every sub-ensemble `Us m` shares the same
mean `μ` (including nested grid sampling `Us m = U` and mirrored two-point ensembles
`{μ + ũ_m, μ - ũ_m}`), the pooled sample cross-covariance between `X` and `U` vanishes
identically. -/
theorem pooledParamControlCrossCov_eq_zero_of_const_mean [Nonempty M]
    {Nm : M → Type*} [∀ m, Fintype (Nm m)] [∀ m, Nonempty (Nm m)]
    (X : Matrix dx M ℝ) (Us : ∀ m : M, Matrix du (Nm m) ℝ) (μ : du → ℝ)
    (hmean : ∀ m : M, ensembleMean (Us m) = μ) :
    pooledParamEnsemble (Nm := Nm) X * (centeredMatrix (pooledControlEnsemble Us))ᵀ = 0 := by
  have hpool_mean := ensembleMean_pooledControlEnsemble_of_const_mean Us μ hmean
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    pooledParamEnsemble_apply, centeredMatrix_apply, hpool_mean]
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp only [pooledControlEnsemble_apply]
  rw [← Finset.mul_sum]
  have hzero : ∑ k : Nm m, (Us m j k - μ j) = 0 := by
    have h := sum_centeredMatrix_row (Us m) j
    simp only [centeredMatrix_apply, hmean m] at h
    exact h
  rw [hzero, mul_zero]

/-- **Pooled sample covariance scaling under equal sub-ensemble means and equal sizes**
(Section 6.2): when all sub-ensembles have common index type `N` (`2 ≤ card N`) and share the
same mean `μ`, the between-group variance vanishes and the pooled sample covariance equals
$\frac{M (N - 1)}{M N - 1}$ times the average covariance $\frac{1}{M} \sum_m \bar{C}_{u, m}$. -/
theorem pooledSampleCov_eq_scaled_sum_of_equal_mean [Nonempty M]
    {N : Type*} [Fintype N] [Nonempty N] (hN : 2 ≤ Fintype.card N)
    (Us : M → Matrix du N ℝ) (μ : du → ℝ)
    (hmean : ∀ m : M, ensembleMean (Us m) = μ) :
    sampleCov (pooledControlEnsemble Us) =
      (((Fintype.card M : ℝ) * ((Fintype.card N : ℝ) - 1)) /
        ((Fintype.card M : ℝ) * (Fintype.card N : ℝ) - 1)) •
        (((Fintype.card M : ℝ)⁻¹) • ∑ m : M, sampleCov (Us m)) := by
  have hpool_mean := ensembleMean_pooledControlEnsemble_of_const_mean Us μ hmean
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN1 : (Fintype.card N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  have hMN1 : (Fintype.card M : ℝ) * (Fintype.card N : ℝ) - 1 ≠ 0 := by
    have hM1 : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos (α := M)
    have hN2 : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    nlinarith
  have hcard_sigma : (Fintype.card (Σ _ : M, N) : ℝ) =
      (Fintype.card M : ℝ) * (Fintype.card N : ℝ) := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    push_cast
    rfl
  ext i j
  simp only [sampleCov_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hcard_sigma]
  rw [Fintype.sum_sigma]
  have hsum_eq :
      ∑ m : M, ∑ k : N,
          centeredMatrix (pooledControlEnsemble Us) i ⟨m, k⟩ *
            centeredMatrix (pooledControlEnsemble Us) j ⟨m, k⟩ =
        ∑ m : M, ∑ k : N, centeredMatrix (Us m) i k * centeredMatrix (Us m) j k := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [centeredMatrix_apply, pooledControlEnsemble_apply, hpool_mean, hmean m]
  rw [hsum_eq, ← Finset.mul_sum]
  field_simp [hM, hN1, hMN1]

end PooledEnsemble

section GeneralizedStosag

variable {dx du M : Type*} [Fintype du] [Fintype M]

/-- **Ratio-of-averages cancellation for generalized StoSAG** (Section 6.2, `eq:ensgrad_multiplex`):
for nonempty `M`, the common factor $1 / M$ cancels between the averaged cross-covariances and the
pseudoinverse of the averaged covariances. -/
theorem generalizedStosagGrad_eq_avg_ratio [Nonempty M] {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    (((Fintype.card M : ℝ)⁻¹) •
      ∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ loss (fun i ↦ X i m) u) (Us m)) *
      (((Fintype.card M : ℝ)⁻¹) • ∑ m : M, sampleCov (Us m)).pinv =
      generalizedStosagGrad loss X Us := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pinv_smul (inv_ne_zero hM), inv_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hM, one_smul, generalizedStosagGrad_def]

/-- **Pooling both cross-covariance and covariance recovers the paired gradient** (Section 6.2,
`sub:ratio_averages`): computing a single pooled cross-covariance and a single pooled covariance
across all sub-samples `Σ m : M, Nm m` (with at least 2 total points) equals `pairedGrad` on the
pooled ensembles. -/
theorem pooledCrossCov_mul_pooledCov_pinv_eq_pairedGrad {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    (hcard : 2 ≤ Fintype.card (Σ m : M, Nm m))
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (X : Matrix dx M ℝ)
    (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    pooledCrossCov loss X Us * (sampleCov (pooledControlEnsemble Us)).pinv =
      pairedGrad loss (pooledParamEnsemble X) (pooledControlEnsemble Us) := by
  have hden : (Fintype.card (Σ m : M, Nm m) : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card (Σ m : M, Nm m) := by exact_mod_cast hcard
    linarith
  rw [pooledCrossCov_def, sampleCov_def, pinv_smul (inv_ne_zero hden), inv_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hden, one_smul,
    Matrix.mul_assoc, transpose_mul_mul_transpose_pinv, pairedGrad_def]

/-- **Two-point reduction of generalized StoSAG** (Section 6.3, `eq:ensgrad_2s`):
for $N_m = 2$ with columns $v_m, w_m$, `generalizedStosagGrad` equals `twoSidedGrad`. -/
theorem generalizedStosagGrad_twoPoint_eq (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (V W : Matrix du M ℝ) :
    generalizedStosagGrad loss X (fun m ↦ twoPointEnsemble (fun i ↦ V i m) (fun i ↦ W i m)) =
      twoSidedGrad loss X V W := by
  rw [generalizedStosagGrad_def, sum_twoPointSampleCrossCov_eq, sum_twoPointSampleCov_eq,
    pinv_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0), inv_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, show ((2 : ℝ)⁻¹ * 2) = 1 by norm_num, one_smul,
    Matrix.mul_assoc, transpose_mul_mul_transpose_pinv, twoSidedGrad_def]

/-- **Mirrored specialization of two-sided StoSAG** (Section 6.4, `eq:ensgrad_mirrored`):
setting $V = \mu + \tilde{U}$ and $W = \mu - \tilde{U}$ yields `mirroredGrad`. -/
theorem twoSidedGrad_mirrored_eq (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) :
    twoSidedGrad loss X (Matrix.of fun i m ↦ μ i + centeredMatrix U i m)
      (Matrix.of fun i m ↦ μ i - centeredMatrix U i m) =
      mirroredGrad loss X U μ := by
  have hdiff : (Matrix.of fun i m ↦ μ i + centeredMatrix U i m) -
      (Matrix.of fun i m ↦ μ i - centeredMatrix U i m) =
      (2 : ℝ) • centeredMatrix U := by
    ext i m
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [twoSidedGrad_def, hdiff, pinv_smul (by norm_num : (2 : ℝ) ≠ 0), Matrix.mul_smul,
    mirroredGrad_def]

/-- **One-sided recovery of StoSAG via value mirroring** (Section 6.5, `eq:loss_mirrored`):
if the ensemble is centered at $\mu$ (i.e. $\bar{u} = \mu$, so $\mu + \tilde{U} = U$) and the
midpoint reflection identity $\ell(x_m, \mu) = \frac{1}{2}[\ell(x_m, \mu - \tilde{u}_m) +
\ell(x_m, \mu + \tilde{u}_m)]$ holds, then `mirroredGrad` equals `stosagGrad`. -/
theorem mirroredGrad_eq_stosagGrad_of_midpoint_avg (loss : (dx → ℝ) → (du → ℝ) → ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ)
    (hmean : ensembleMean U = μ)
    (hmid : ∀ m : M,
      loss (fun i ↦ X i m) μ =
        (2 : ℝ)⁻¹ * (loss (fun i ↦ X i m) (fun i ↦ μ i - centeredMatrix U i m) +
          loss (fun i ↦ X i m) (fun i ↦ μ i + centeredMatrix U i m))) :
    mirroredGrad loss X U μ = stosagGrad loss X U μ := by
  have hUplus : (Matrix.of fun i m ↦ μ i + centeredMatrix U i m) = U := by
    ext i m
    simp [← hmean, centeredMatrix_apply]
  rw [mirroredGrad_def, stosagGrad_def, ← Matrix.smul_mul]
  congr 1
  ext _ m
  simp only [Matrix.smul_apply, Matrix.sub_apply, pairedRow_apply, baseRow_apply, Matrix.of_apply,
    smul_eq_mul]
  have hm := hmid m
  have hplus_m : (fun i ↦ μ i + centeredMatrix U i m) = fun i ↦ U i m := by
    ext i; exact congrFun (congrFun hUplus i) m
  rw [hplus_m] at hm ⊢
  linarith

end GeneralizedStosag

/-! ### Exact linear / bilinear example (Appendix C & Appendix D, `sec:linear_example`) -/

section LinearExampleDefs

variable {dx du dy : Type*}

/-- The bilinear/linear conditional objective of Appendix D (`eq:Loss_linear`):
$\ell(\mathbf{x}, \mathbf{u}) = \sum_i (A \mathbf{x} + B \mathbf{u})_i =
\mathbf{1}^{\mathsf{T}} (A \mathbf{x} + B \mathbf{u})$. -/
def bilinearLoss [Fintype dx] [Fintype du] [Fintype dy]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (x : dx → ℝ) (u : du → ℝ) : ℝ :=
  ∑ i : dy, (A *ᵥ x + B *ᵥ u) i

theorem bilinearLoss_def [Fintype dx] [Fintype du] [Fintype dy]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) :
    bilinearLoss A B = fun x u ↦ ∑ i : dy, (A *ᵥ x + B *ᵥ u) i := rfl

@[simp, grind =]
theorem bilinearLoss_apply [Fintype dx] [Fintype du] [Fintype dy]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (x : dx → ℝ) (u : du → ℝ) :
    bilinearLoss A B x u = ∑ i : dy, (A *ᵥ x + B *ᵥ u) i := rfl

/-- Row-vector representation $\mathbf{1}^{\mathsf{T}} C \in \mathbb{R}^{1 \times d}$ of column
sums of `C : Matrix dy du ℝ`. -/
def onesRowMul [Fintype dy] (C : Matrix dy du ℝ) : Matrix Unit du ℝ :=
  (Matrix.of fun (_ : Unit) (_ : dy) ↦ (1 : ℝ)) * C

theorem onesRowMul_def [Fintype dy] (C : Matrix dy du ℝ) :
    onesRowMul C = (Matrix.of fun (_ : Unit) (_ : dy) ↦ (1 : ℝ)) * C := rfl

@[simp, grind =]
theorem onesRowMul_apply [Fintype dy] (C : Matrix dy du ℝ) (u : Unit) (j : du) :
    onesRowMul C u j = ∑ i : dy, C i j := by
  simp [onesRowMul_def, Matrix.mul_apply]

/-- Linear map `v ↦ (onesRowMul B *ᵥ v) ()` giving the exact partial derivative of
`bilinearLoss A B` with respect to `u`. -/
def bilinearLossGradMap [Fintype du] [Fintype dy] (B : Matrix dy du ℝ) : (du → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (onesRowMul B *ᵥ v) ()
  map_add' v₁ v₂ := by simp [Matrix.mulVec_add]
  map_smul' c v := by simp [Matrix.mulVec_smul]

/-- The partial Fréchet derivative of `bilinearLoss A B x` in `u` is constant and given by the
row vector $\mathbf{1}^{\mathsf{T}} B$ (Appendix D, below `eq:Loss_linear`). -/
theorem hasFDerivAt_bilinearLoss [Fintype dx] [Fintype du] [Fintype dy]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (x : dx → ℝ) (u : du → ℝ) :
    HasFDerivAt (fun v ↦ bilinearLoss A B x v)
      (LinearMap.toContinuousLinearMap (bilinearLossGradMap B)) u := by
  have hfun : (fun v ↦ bilinearLoss A B x v) =
      fun v ↦ (∑ i : dy, (A *ᵥ x) i) + (bilinearLossGradMap B) v := by
    ext v
    simp only [bilinearLoss_apply, bilinearLossGradMap, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, onesRowMul_apply,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  rw [hfun]
  have hlin := ContinuousLinearMap.hasFDerivAt
    (LinearMap.toContinuousLinearMap (bilinearLossGradMap B)) (x := u)
  simpa using hlin.const_add (∑ i : dy, (A *ᵥ x) i)

/-- Paired row expansion for `bilinearLoss A B`:
$\ell(X, U) = \mathbf{1}^{\mathsf{T}} A X + \mathbf{1}^{\mathsf{T}} B U$. -/
theorem pairedRow_bilinearLoss [Fintype dx] [Fintype du] [Fintype dy] {M : Type*}
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) (U : Matrix du M ℝ) :
    pairedRow (bilinearLoss A B) X U = onesRowMul A * X + onesRowMul B * U := by
  ext u m
  cases u
  simp only [pairedRow_apply, bilinearLoss_apply, Pi.add_apply, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.mul_apply, onesRowMul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  congr 1 <;> rw [Finset.sum_comm]

/-- Base row expansion for `bilinearLoss A B`:
$\ell(X, \mu) = \mathbf{1}^{\mathsf{T}} A X +
(\mathbf{1}^{\mathsf{T}} B \mu) \mathbf{1}^{\mathsf{T}}$. -/
theorem baseRow_bilinearLoss [Fintype dx] [Fintype du] [Fintype dy] {M : Type*}
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) (μ : du → ℝ) :
    baseRow (bilinearLoss A B) X μ =
      onesRowMul A * X + (Matrix.of fun (_ : Unit) (_ : M) ↦ ∑ i : dy, (B *ᵥ μ) i) := by
  ext u m
  cases u
  simp only [baseRow_apply, bilinearLoss_apply, Pi.add_apply, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, onesRowMul_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

end LinearExampleDefs

section LinearExample

variable {dx du dy M : Type*} [Fintype dx] [Fintype du] [Fintype dy] [Fintype M]

private lemma sampleCrossCov_bilinearLoss {N : Type*} [Fintype N] [Nonempty N]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (x : dx → ℝ) (U : Matrix du N ℝ) :
    sampleCrossCov (fun u (_ : Unit) ↦ bilinearLoss A B x u) U = onesRowMul B * sampleCov U := by
  have hfun : (fun u (_ : Unit) ↦ bilinearLoss A B x u) =
      fun u j ↦ (fun _ : Unit ↦ ∑ i : dy, (A *ᵥ x) i) j + (onesRowMul B *ᵥ u) j := by
    ext u j
    cases j
    simp only [bilinearLoss_apply, Pi.add_apply, Finset.sum_add_distrib, Matrix.mulVec, dotProduct,
      onesRowMul_apply, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  rw [hfun]
  exact sampleCrossCov_affine (fun _ : Unit ↦ ∑ i : dy, (A *ᵥ x) i) (onesRowMul B) U

/-- **Paired gradient formula for the bilinear objective** (`eq:ensgrad_loss_linear`):
$\bar{\nabla} \mathcal{L}_{\mathrm{Paired}} =
\mathbf{1}^{\mathsf{T}} A X \tilde{U}^+ + \mathbf{1}^{\mathsf{T}} B (\tilde{U} \tilde{U}^+)$. -/
theorem pairedGrad_bilinearLoss [Nonempty M] (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) :
    pairedGrad (bilinearLoss A B) X U =
      onesRowMul A * X * (centeredMatrix U).pinv +
        onesRowMul B * (centeredMatrix U * (centeredMatrix U).pinv) := by
  rw [pairedGrad_def, pairedRow_bilinearLoss, Matrix.add_mul,
    Matrix.mul_assoc (onesRowMul B), mul_pinv_centered_eq_centered_mul_pinv]

/-- When $\tilde{U}$ has full row rank, the paired gradient error is precisely the spurious
cross-correlation term $\mathbf{1}^{\mathsf{T}} A X \tilde{U}^+$ (Appendix D). -/
theorem pairedGrad_bilinearLoss_fullRank [Nonempty M]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) {U : Matrix du M ℝ}
    (hU : Function.Injective (centeredMatrix U).vecMul) :
    pairedGrad (bilinearLoss A B) X U - onesRowMul B =
      onesRowMul A * X * (centeredMatrix U).pinv := by
  classical
  rw [pairedGrad_bilinearLoss, mul_pinv_of_vecMul_injective hU, Matrix.mul_one,
    add_sub_cancel_right]

/-- **StoSAG formula for the bilinear objective** (Appendix C & Appendix D):
$\bar{\nabla} \mathcal{L}_{\mathrm{StoSAG}} = \mathbf{1}^{\mathsf{T}} B (\tilde{U} \tilde{U}^+)$,
completely independent of $X$ and $\mu$. -/
theorem stosagGrad_bilinearLoss [Nonempty M] (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ)
    (X : Matrix dx M ℝ) (U : Matrix du M ℝ) (μ : du → ℝ) :
    stosagGrad (bilinearLoss A B) X U μ =
      onesRowMul B * (centeredMatrix U * (centeredMatrix U).pinv) := by
  rw [stosagGrad_eq_pairedGrad_sub, pairedGrad_bilinearLoss, baseRow_bilinearLoss, Matrix.add_mul,
    constCols_mul_pinv_centered, add_zero, add_sub_cancel_left]

/-- **Exact gradient recovery by StoSAG on the bilinear objective** (Appendix D):
whenever $\tilde{U}$ has full row rank, $\bar{\nabla} \mathcal{L}_{\mathrm{StoSAG}} =
\mathbf{1}^{\mathsf{T}} B$ with zero error. -/
theorem stosagGrad_bilinearLoss_fullRank [Nonempty M]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) {U : Matrix du M ℝ}
    (μ : du → ℝ) (hU : Function.Injective (centeredMatrix U).vecMul) :
    stosagGrad (bilinearLoss A B) X U μ = onesRowMul B := by
  classical
  rw [stosagGrad_bilinearLoss, mul_pinv_of_vecMul_injective hU, Matrix.mul_one]

/-- **Generalized StoSAG formula on the bilinear objective** (Section 6.2 & Appendix D):
completely eliminates the dependence on $A$ and $X$. -/
theorem generalizedStosagGrad_bilinearLoss {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    [∀ m, Nonempty (Nm m)] (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ)
    (X : Matrix dx M ℝ) (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    generalizedStosagGrad (bilinearLoss A B) X Us =
      onesRowMul B * ((∑ m : M, sampleCov (Us m)) * (∑ m : M, sampleCov (Us m)).pinv) := by
  rw [generalizedStosagGrad_def]
  have hsum : (∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ bilinearLoss A B (fun i ↦ X i m) u)
      (Us m)) = onesRowMul B * ∑ m : M, sampleCov (Us m) := by
    simp_rw [sampleCrossCov_bilinearLoss]
    rw [Matrix.mul_sum]
  rw [hsum, Matrix.mul_assoc]

/-- **Hybrid generalized StoSAG formula on the bilinear objective** (Section 6.2 & Appendix D):
completely eliminates the dependence on $A$ and $X$. -/
theorem hybridStosagGrad_bilinearLoss {Nm : M → Type*} [∀ m, Fintype (Nm m)]
    [∀ m, Nonempty (Nm m)] (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ)
    (X : Matrix dx M ℝ) (Us : ∀ m : M, Matrix du (Nm m) ℝ) :
    hybridStosagGrad (bilinearLoss A B) X Us =
      onesRowMul B *
        ((((Fintype.card M : ℝ)⁻¹) • ∑ m : M, sampleCov (Us m)) *
          (sampleCov (pooledControlEnsemble Us)).pinv) := by
  rw [hybridStosagGrad_def]
  have hsum : (∑ m : M, sampleCrossCov (fun u (_ : Unit) ↦ bilinearLoss A B (fun i ↦ X i m) u)
      (Us m)) = onesRowMul B * ∑ m : M, sampleCov (Us m) := by
    simp_rw [sampleCrossCov_bilinearLoss]
    rw [Matrix.mul_sum]
  rw [hsum, ← Matrix.mul_smul, Matrix.mul_assoc]

/-- Exact gradient recovery by two-sided StoSAG on the bilinear objective whenever $V - W$ has
full row rank. -/
theorem twoSidedGrad_bilinearLoss_fullRank
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) {V W : Matrix du M ℝ}
    (hVW : Function.Injective (V - W).vecMul) :
    twoSidedGrad (bilinearLoss A B) X V W = onesRowMul B := by
  classical
  rw [twoSidedGrad_def, pairedRow_bilinearLoss, pairedRow_bilinearLoss]
  have hsub : (onesRowMul A * X + onesRowMul B * V) - (onesRowMul A * X + onesRowMul B * W) =
      onesRowMul B * (V - W) := by
    rw [Matrix.mul_sub]
    abel
  rw [hsub, Matrix.mul_assoc, mul_pinv_of_vecMul_injective hVW, Matrix.mul_one]

/-- Exact gradient recovery by mirrored StoSAG on the bilinear objective whenever $\tilde{U}$ has
full row rank. -/
theorem mirroredGrad_bilinearLoss_fullRank
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) {U : Matrix du M ℝ}
    (μ : du → ℝ) (hU : Function.Injective (centeredMatrix U).vecMul) :
    mirroredGrad (bilinearLoss A B) X U μ = onesRowMul B := by
  rw [← twoSidedGrad_mirrored_eq]
  have hdiff : (Matrix.of fun i m ↦ μ i + centeredMatrix U i m) -
      (Matrix.of fun i m ↦ μ i - centeredMatrix U i m) =
      (2 : ℝ) • centeredMatrix U := by
    ext i m
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine twoSidedGrad_bilinearLoss_fullRank A B X ?_
  rw [hdiff]
  intro v₁ v₂ hv
  apply hU
  have hsmul : (2 : ℝ) • (v₁ ᵥ* centeredMatrix U) = (2 : ℝ) • (v₂ ᵥ* centeredMatrix U) := by
    simpa [Matrix.vecMul_smul] using hv
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hsmul

/-- **Exact gradient recovery by decorrelation on the bilinear objective** (Appendix D, final
paragraph): when the centered base vector $\boldsymbol{\psi} = \mathbf{1}^{\mathsf{T}} A \tilde{X}$
is nonzero and the decorrelated anomaly matrix $\widetilde{\mathbf{U}'}$ has full row rank,
`decorrelatedGrad` equals $\mathbf{1}^{\mathsf{T}} B$ with zero error. -/
theorem decorrelatedGrad_bilinearLoss_fullRank [Nonempty M]
    (A : Matrix dy dx ℝ) (B : Matrix dy du ℝ) (X : Matrix dx M ℝ) {U : Matrix du M ℝ}
    (μ : du → ℝ)
    (hψ : centeredBaseVec (bilinearLoss A B) X μ ⬝ᵥ centeredBaseVec (bilinearLoss A B) X μ ≠ 0)
    (hU' : Function.Injective
      (centeredMatrix (decorrelateEnsemble U (centeredBaseVec (bilinearLoss A B) X μ))).vecMul) :
    decorrelatedGrad (bilinearLoss A B) X U μ = onesRowMul B := by
  rw [decorrelatedGrad_eq_stosagGrad_decorrelate (bilinearLoss A B) X U μ hψ]
  exact stosagGrad_bilinearLoss_fullRank A B X μ hU'

/-- Concrete non-vacuity and separation witness on $\mathbb{R}^2$ ($d_x = d_u = d_y = 2$, $M = 4$):
a bilinear objective and full-rank control ensemble where `pairedGrad` has strictly nonzero error,
while `stosagGrad`, `mirroredGrad`, and `decorrelatedGrad` all recover the exact gradient
$\mathbf{1}^{\mathsf{T}} B$, and `decorrelateEnsemble` preserves both row means and row sample
variances. -/
theorem exists_bilinearLoss_fullRank_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (X U : Matrix (Fin 2) (Fin 4) ℝ) (μ : Fin 2 → ℝ),
      Function.Injective (centeredMatrix U).vecMul ∧
      pairedGrad (bilinearLoss A B) X U ≠ onesRowMul B ∧
      stosagGrad (bilinearLoss A B) X U μ = onesRowMul B ∧
      mirroredGrad (bilinearLoss A B) X U μ = onesRowMul B ∧
      decorrelatedGrad (bilinearLoss A B) X U μ = onesRowMul B ∧
      (∀ i : Fin 2,
        sampleCov (decorrelateEnsemble U (centeredBaseVec (bilinearLoss A B) X μ)) i i =
          sampleCov U i i) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
  let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, -1, 0, 0], ![0, 0, 0, 0]]
  let U : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, -1, 1, -1], ![1, 1, -1, -1]]
  let μ : Fin 2 → ℝ := 0
  have hmeanU : ensembleMean U = 0 := by
    ext i
    fin_cases i <;> simp [ensembleMean_apply, U, Fin.sum_univ_four]
  have hUt : centeredMatrix U = U := by
    ext i m
    rw [centeredMatrix_apply, hmeanU]
    simp
  have hU_inj : Function.Injective (centeredMatrix U).vecMul := by
    rw [hUt]
    intro v₁ v₂ hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, U, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i
    · change v₁ 0 = v₂ 0; linarith
    · change v₁ 1 = v₂ 1; linarith
  have hU_orth : U * Uᵀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, U, Fin.sum_univ_four] <;> norm_num
  have hUt_pinv : (centeredMatrix U).pinv = ((4 : ℝ)⁻¹) • Uᵀ := by
    rw [hUt, ← transpose_mul_mul_transpose_pinv U, hU_orth,
      pinv_smul (by norm_num : (4 : ℝ) ≠ 0), Matrix.pinv_one, Matrix.mul_smul,
      Matrix.mul_one]
  have hpaired_ne : pairedGrad (bilinearLoss A B) X U ≠ onesRowMul B := by
    intro heq
    have herr : pairedGrad (bilinearLoss A B) X U - onesRowMul B = 0 := sub_eq_zero.mpr heq
    rw [pairedGrad_bilinearLoss_fullRank A B X hU_inj, hUt_pinv] at herr
    have h00 := congrFun (congrFun herr ()) 0
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, onesRowMul_apply, A, X, U, Fin.sum_univ_two, Fin.sum_univ_four,
      smul_eq_mul] at h00
    norm_num at h00
  have hpsi : centeredBaseVec (bilinearLoss A B) X μ = ![1, -1, 0, 0] := by
    ext m
    fin_cases m <;>
      simp [centeredBaseVec_apply, centeredMatrix_apply, ensembleMean_apply, baseRow_apply,
        bilinearLoss_apply, A, B, X, μ, Fin.sum_univ_two, Fin.sum_univ_four]
  have hpsi_dot : centeredBaseVec (bilinearLoss A B) X μ ⬝ᵥ
      centeredBaseVec (bilinearLoss A B) X μ = 2 := by
    rw [hpsi]
    simp [dotProduct, Fin.sum_univ_four]
    norm_num
  have hpsi_ne : centeredBaseVec (bilinearLoss A B) X μ ⬝ᵥ
      centeredBaseVec (bilinearLoss A B) X μ ≠ 0 := by
    rw [hpsi_dot]; norm_num
  have hUproj_val : decorrelateProject U (centeredBaseVec (bilinearLoss A B) X μ) =
      Matrix.of ![![0, 0, 1, -1], ![1, 1, -1, -1]] := by
    ext i m
    rw [decorrelateProject_apply, hpsi_dot, hpsi]
    fin_cases i <;> fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, U, Fin.sum_univ_four]
  have hmeanUproj :
      ensembleMean (decorrelateProject U (centeredBaseVec (bilinearLoss A B) X μ)) = 0 := by
    rw [hUproj_val]
    ext i
    fin_cases i <;> simp [ensembleMean_apply, Fin.sum_univ_four]
  have hcentUproj :
      centeredMatrix (decorrelateProject U (centeredBaseVec (bilinearLoss A B) X μ)) =
        Matrix.of ![![0, 0, 1, -1], ![1, 1, -1, -1]] := by
    ext i m
    rw [centeredMatrix_apply, hmeanUproj, hUproj_val]
    simp
  have hvar_ne : ∀ i : Fin 2,
      ∑ m : Fin 4,
        centeredMatrix (decorrelateProject U (centeredBaseVec (bilinearLoss A B) X μ)) i m ^ 2 ≠
        0 := by
    intro i
    rw [hcentUproj]
    fin_cases i <;> simp [Fin.sum_univ_four]; norm_num
  have hscale0 : decorrelateScale U (centeredBaseVec (bilinearLoss A B) X μ) 0 = Real.sqrt 2 := by
    rw [decorrelateScale_apply, hUt, hcentUproj]
    congr 1
    simp [U, Fin.sum_univ_four]
    norm_num
  have hscale1 : decorrelateScale U (centeredBaseVec (bilinearLoss A B) X μ) 1 = 1 := by
    rw [decorrelateScale_apply, hUt, hcentUproj]
    simp [U, Fin.sum_univ_four]
    norm_num
  have hU'_inj : Function.Injective
      (centeredMatrix (decorrelateEnsemble U (centeredBaseVec (bilinearLoss A B) X μ))).vecMul := by
    intro v₁ v₂ hv
    have h0 := congrFun hv 0
    have h2 := congrFun hv 2
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      centeredMatrix_decorrelateEnsemble_apply, hscale0, hscale1, hcentUproj,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h2
    have hv1 : v₁ 1 = v₂ 1 := by linarith
    have hv0_mul : v₁ 0 * Real.sqrt 2 = v₂ 0 * Real.sqrt 2 := by linarith
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hv0 : v₁ 0 = v₂ 0 := mul_right_cancel₀ hsqrt2 hv0_mul
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  exact ⟨A, B, X, U, μ, hU_inj, hpaired_ne,
    stosagGrad_bilinearLoss_fullRank A B X μ hU_inj,
    mirroredGrad_bilinearLoss_fullRank A B X μ hU_inj,
    decorrelatedGrad_bilinearLoss_fullRank A B X μ hpsi_ne hU'_inj,
    fun i ↦ sampleCov_decorrelateEnsemble_diag U _ i (hvar_ne i)⟩

end LinearExample

end Papers.arxiv_2304_12136
