module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasquale Cascarano, Alessandro Benfenati,
   Ulugbek S. Kamilov, and Xiaojian Xu, "Constrained Regularization by Denoising with Automatic
   Parameter Selection", arXiv:2311.03819, https://arxiv.org/abs/2311.03819. Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Evaluation Metrics, Discrepancy Scaling, and Experimental Settings (`arXiv:2311.03819`)

Formalization of the numerical evaluation metrics, noise standard deviation estimator, ADMM penalty
schedules, relative-difference stopping criterion, and baseline hyperparameter spaces from Section 3
(`num_res.tex`) of Cascarano, Benfenati, Kamilov, and Xu,
*Constrained Regularization by Denoising with Automatic Parameter Selection* (`arXiv:2311.03819`),
with a formal analysis of the linear-vs-squared discrepancy threshold between Sections 2 and 3.

## Main declarations

* **Noise estimator & discrepancy scaling**: `ConstrainedRED.noiseStdEstimator`,
  `ConstrainedRED.noiseStdEstimator_def`, `ConstrainedRED.noiseStdEstimator_nonneg`,
  `ConstrainedRED.noiseStdEstimator_apply_self`, `ConstrainedRED.noiseStdEstimator_eq_zero_iff`,
  `ConstrainedRED.noiseStdEstimator_sq`, `ConstrainedRED.noiseStdEstimator_eq_l2GridNorm_div_sqrt`,
  `ConstrainedRED.noiseStdEstimator_eq_mul_rootMeanSquareError`,
  `ConstrainedRED.noiseStdEstimator_le_of_sq_norm_le_linearThreshold`,
  `ConstrainedRED.errata_noiseStdEstimator_lt_one_of_set5`,
  `ConstrainedRED.errata_noiseStdEstimator_set5_witness`,
  `ConstrainedRED.noiseStdEstimator_eq_of_sq_norm_eq_sqThreshold`,
  `ConstrainedRED.noiseStdEstimator_eq_of_norm_eq_sqrt_sqThreshold`,
  `ConstrainedRED.tendsto_noiseStdEstimator_factor_one`.
* **Relative error (`RE`)**: `ConstrainedRED.relError`, `ConstrainedRED.relError_def`,
  `ConstrainedRED.relError_nonneg`, `ConstrainedRED.relError_self`,
  `ConstrainedRED.relError_zero_left`, `ConstrainedRED.relError_eq_zero_iff`,
  `ConstrainedRED.relError_pos_iff`, `ConstrainedRED.relError_eq_relativeL2Error_finOne`.
* **PSNR**: `ConstrainedRED.psnr`, `ConstrainedRED.psnr_def`, `ConstrainedRED.psnr_symm`,
  `ConstrainedRED.psnr_self`, `ConstrainedRED.psnr_eq_twenty_mul_logb`,
  `ConstrainedRED.psnr_lt_psnr_of_dist_lt`, `ConstrainedRED.psnr_pos_of_rmse_lt`,
  `ConstrainedRED.psnr_finTwo_pos_witness`.
* **SSIM**: `ConstrainedRED.ssim`, `ConstrainedRED.ssim_def`, `ConstrainedRED.ssim_symm`,
  `ConstrainedRED.ssim_self`, `ConstrainedRED.abs_ssim_le_one`,
  `ConstrainedRED.ssim_eq_one_iff`, `ConstrainedRED.ssim_finTwo_witness`,
  `ConstrainedRED.ssim_zero_const_degenerate_witness`.
* **Schedules, stopping criterion & parameter sets**: `ConstrainedRED.penaltySchedule`,
  `ConstrainedRED.penaltySchedule_def`, `ConstrainedRED.penaltySchedule_zero`,
  `ConstrainedRED.penaltySchedule_succ`, `ConstrainedRED.penaltySchedule_pos`,
  `ConstrainedRED.monotone_penaltySchedule`, `ConstrainedRED.relativeDiffStopping`,
  `ConstrainedRED.relativeDiffStopping_def`, `ConstrainedRED.relativeDiffStopping_iff`,
  `ConstrainedRED.relativeDiffStopping_self`, `ConstrainedRED.relativeDiffStopping_mono`,
  `ConstrainedRED.relativeDiffStopping_iff_div_le`, `ConstrainedRED.defaultMaxIter`,
  `ConstrainedRED.defaultMaxIter_def`, `ConstrainedRED.defaultMaxIter_pos`,
  `ConstrainedRED.defaultStopTol`, `ConstrainedRED.defaultStopTol_def`,
  `ConstrainedRED.defaultStopTol_pos`, `ConstrainedRED.defaultStopTol_lt_one`,
  `ConstrainedRED.standardTau`, `ConstrainedRED.standardTau_def`, `ConstrainedRED.standardTau_pos`,
  `ConstrainedRED.standardTau_mem_Icc`, `ConstrainedRED.credGammaValues`,
  `ConstrainedRED.credGammaValues_def`, `ConstrainedRED.mem_credGammaValues_iff`,
  `ConstrainedRED.credGammaValues_nonempty`, `ConstrainedRED.one_le_of_mem_credGammaValues`,
  `ConstrainedRED.pos_of_mem_credGammaValues`, `ConstrainedRED.defaultGamma_mem_credGammaValues`,
  `ConstrainedRED.credBetaInitValues`, `ConstrainedRED.credBetaInitValues_def`,
  `ConstrainedRED.mem_credBetaInitValues_iff`, `ConstrainedRED.credBetaInitValues_nonempty`,
  `ConstrainedRED.pos_of_mem_credBetaInitValues`,
  `ConstrainedRED.defaultBetaPair_mem_credBetaInitValues`,
  `ConstrainedRED.monotone_penaltySchedule_of_mem_cred`, `ConstrainedRED.redLambdaInterval`,
  `ConstrainedRED.redLambdaInterval_def`, `ConstrainedRED.mem_redLambdaInterval_iff`,
  `ConstrainedRED.redLambdaInterval_nonempty`, `ConstrainedRED.pos_of_mem_redLambdaInterval`,
  `ConstrainedRED.redProParamValues`, `ConstrainedRED.redProParamValues_def`,
  `ConstrainedRED.mem_redProParamValues_iff`, `ConstrainedRED.redProParamValues_nonempty`,
  `ConstrainedRED.pos_of_mem_redProParamValues`.

## Source correspondence

From `num_res.tex`:
* Section 3.1 (`lines 6–18`): `penaltySchedule`, `relativeDiffStopping`, `defaultStopTol`,
  `defaultMaxIter`, `psnr`, `ssim`, `noiseStdEstimator`.
* Section 3.2 (`lines 23–49`, Table 1): `standardTau`, `relError`, and discrepancy-vs-estimator
  theorems (`noiseStdEstimator_le_of_sq_norm_le_linearThreshold`,
  `errata_noiseStdEstimator_lt_one_of_set5`, `noiseStdEstimator_eq_of_norm_eq_sqrt_sqThreshold`,
  `tendsto_noiseStdEstimator_factor_one`).
* Section 3.3 (`lines 55–76`, Table 2): `credBetaInitValues`, `credGammaValues`.
* Section 3.4 (`lines 80–113`): `redLambdaInterval`, `redProParamValues`.

## Formalization Notes

* **Discrepancy threshold vs. noise estimator (`method.tex:6, 8` vs. `num_res.tex:16, 23, 31`)**:
  Section 2 uses $\lVert \mathbf{A}\mathbf{x} - \mathbf{b}\rVert_2^2 \le \delta$ with the linear
  bound $\delta := \tau\sqrt{n}\,\sigma_{\eta}$, whereas Section 3 states that
  $\sigma_{\mathbf{x}^\ast} = \lVert \mathbf{A}\mathbf{x}^\ast - \mathbf{b}\rVert_2 / \sqrt{n - 1}$
  approximates $\sigma_{\eta}$ at $\tau = 1$. At Set5 scale ($n = 65536$, $\tau = 1$,
  $\sigma_{\eta} = 25$), the unsquared bound forces $\sigma_{\mathbf{x}} < 1$
  (`errata_noiseStdEstimator_lt_one_of_set5`), while the squared bound
  $\lVert \mathbf{A}\mathbf{x} - \mathbf{b}\rVert_2^2 \le (\tau\sqrt{n}\,\sigma_{\eta})^2$ gives
  $\sigma_{\mathbf{x}} = \sqrt{n / (n - 1)}\,\sigma_{\eta}$
  (`noiseStdEstimator_eq_of_norm_eq_sqrt_sqThreshold`) with factor converging to $1$
  (`tendsto_noiseStdEstimator_factor_one`).
-/

@[expose] public section

namespace ConstrainedRED

open scoped Topology

section NoiseStdEstimator

private lemma norm_sub_eq_l2GridNorm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u - v‖ = NumericalAnalysis.l2GridNorm (u - v).ofLp := by
  rw [NumericalAnalysis.l2GridNorm_eq_norm_euclideanSpace]

private lemma rootMeanSquareError_eq_norm_div_sqrt {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp = ‖x - y‖ / Real.sqrt (n : ℝ) := by
  rw [NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card,
    Fintype.card_fin, ← show (y - x).ofLp = y.ofLp - x.ofLp from rfl,
    ← norm_sub_eq_l2GridNorm y x, norm_sub_rev]

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Unbiased residual noise standard deviation estimator
$\sigma_{\mathbf{x}} := \lVert \mathbf{A}\mathbf{x} - \mathbf{b}\rVert_2 / \sqrt{n - 1}$ from
Section 3.1 of the paper (`num_res.tex`). Requires `2 ≤ n` for nondegenerate normalization; for
`n ≤ 1`, real division by `Real.sqrt ((n : ℝ) - 1) = 0` totalizes to `0`. -/
noncomputable def noiseStdEstimator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Matrix.toEuclideanLin A x - b‖ / Real.sqrt ((n : ℝ) - 1)

/-- Definitional expansion of `ConstrainedRED.noiseStdEstimator`. -/
theorem noiseStdEstimator_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    noiseStdEstimator A b x =
      ‖Matrix.toEuclideanLin A x - b‖ / Real.sqrt ((n : ℝ) - 1) := rfl

/-- The noise standard deviation estimator is always nonnegative. -/
theorem noiseStdEstimator_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : 0 ≤ noiseStdEstimator A b x :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Exact-fit vanishing: when `b = Matrix.toEuclideanLin A x`, the noise estimator vanishes. -/
@[simp, grind =]
theorem noiseStdEstimator_apply_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    noiseStdEstimator A (Matrix.toEuclideanLin A x) x = 0 := by
  simp [noiseStdEstimator_def]

/-- For `2 ≤ n`, `noiseStdEstimator A b x` vanishes if and only if `A x = b`. -/
theorem noiseStdEstimator_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    noiseStdEstimator A b x = 0 ↔ Matrix.toEuclideanLin A x = b := by
  have hden : Real.sqrt ((n : ℝ) - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_one_pos_of_two_le hn)).ne'
  rw [noiseStdEstimator_def, div_eq_zero_iff, or_iff_left hden, norm_eq_zero, sub_eq_zero]

/-- Exact squared identity for `noiseStdEstimator` when `2 ≤ n`. -/
theorem noiseStdEstimator_sq {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    noiseStdEstimator A b x ^ 2 = ‖Matrix.toEuclideanLin A x - b‖ ^ 2 / ((n : ℝ) - 1) := by
  rw [noiseStdEstimator_def, div_pow, Real.sq_sqrt (sub_one_pos_of_two_le hn).le]

/-- Bridge expressing `noiseStdEstimator` directly via `NumericalAnalysis.l2GridNorm`. -/
theorem noiseStdEstimator_eq_l2GridNorm_div_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    noiseStdEstimator A b x =
      NumericalAnalysis.l2GridNorm (Matrix.toEuclideanLin A x - b).ofLp /
        Real.sqrt ((n : ℝ) - 1) := by
  rw [noiseStdEstimator_def, norm_sub_eq_l2GridNorm]

/-- Bridge expressing `noiseStdEstimator` as the Bessel-corrected multiple of
`NumericalAnalysis.rootMeanSquareError` when `2 ≤ n`. -/
theorem noiseStdEstimator_eq_mul_rootMeanSquareError {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    noiseStdEstimator A b x =
      Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) *
        NumericalAnalysis.rootMeanSquareError (Matrix.toEuclideanLin A x).ofLp b.ofLp := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hn)
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [noiseStdEstimator_def, rootMeanSquareError_eq_norm_div_sqrt,
    Real.sqrt_div hn_pos.le, div_mul_div_comm, mul_comm (Real.sqrt (n : ℝ)),
    mul_div_mul_right _ _ hsqrt_ne]

/-- Under the linear discrepancy threshold `‖A x - b‖^2 ≤ τ * √n * σ_η` from Section 2
(`method.tex`), `noiseStdEstimator A b x` is bounded above by `√(τ * √n * σ_η / (n - 1))`
whenever `2 ≤ n`, `0 ≤ τ`, and `0 ≤ σ_η`. -/
theorem noiseStdEstimator_le_of_sq_norm_le_linearThreshold {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x : EuclideanSpace ℝ (Fin n)} {τ σ_η : ℝ}
    (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ_η)
    (hbound : ‖Matrix.toEuclideanLin A x - b‖ ^ 2 ≤ τ * Real.sqrt (n : ℝ) * σ_η) :
    noiseStdEstimator A b x ≤ Real.sqrt (τ * Real.sqrt (n : ℝ) * σ_η / ((n : ℝ) - 1)) := by
  have hsub := (sub_one_pos_of_two_le hn).le
  have hrad : 0 ≤ τ * Real.sqrt (n : ℝ) * σ_η / ((n : ℝ) - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg hτ (Real.sqrt_nonneg _)) hσ) hsub
  refine (sq_le_sq₀ (noiseStdEstimator_nonneg A b x) (Real.sqrt_nonneg _)).mp ?_
  rw [noiseStdEstimator_sq hn, Real.sq_sqrt hrad]
  exact div_le_div_of_nonneg_right hbound hsub

/-- Set5-scale refutation of `σ_{x*} ≈ σ_η` under the unsquared discrepancy threshold (`n = 65536`
for a `256 × 256` image, `τ = 1`, `σ_η = 25`): every point satisfying
`‖A x - b‖^2 ≤ 1 * √65536 * 25` has `noiseStdEstimator A b x < 1` and therefore differs from
`σ_η = 25` by strictly more than `24`. -/
theorem errata_noiseStdEstimator_lt_one_of_set5
    (A : Matrix (Fin 65536) (Fin 65536) ℝ) (b x : EuclideanSpace ℝ (Fin 65536))
    (hbound : ‖Matrix.toEuclideanLin A x - b‖ ^ 2 ≤
      (1 : ℝ) * Real.sqrt (65536 : ℝ) * 25) :
    noiseStdEstimator A b x < 1 ∧ 24 < |noiseStdEstimator A b x - 25| := by
  have hle := noiseStdEstimator_le_of_sq_norm_le_linearThreshold
    (n := 65536) (by decide) (by norm_num) (by norm_num) hbound
  have hsqrt : Real.sqrt (65536 : ℝ) = 256 := by
    rw [show (65536 : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad_lt : (1 : ℝ) * Real.sqrt (65536 : ℝ) * 25 / ((65536 : ℝ) - 1) < 1 := by
    rw [hsqrt]; norm_num
  have hlt1 : noiseStdEstimator A b x < 1 := by
    calc noiseStdEstimator A b x
        ≤ Real.sqrt ((1 : ℝ) * Real.sqrt (65536 : ℝ) * 25 / ((65536 : ℝ) - 1)) := hle
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hrad_lt
      _ = 1 := Real.sqrt_one
  have habs : |noiseStdEstimator A b x - 25| = 25 - noiseStdEstimator A b x := by
    rw [abs_of_neg (by linarith)]; ring
  exact ⟨hlt1, by linarith⟩

/-- Non-vacuity witness on `Fin 65536` showing that the Set5 unsquared boundary
`‖A x - b‖^2 = 1 * √65536 * 25` is inhabited by a concrete nonzero residual (`A = 1`, `x = 0`,
`b = PiLp.single 2 0 80`) satisfying `noiseStdEstimator A b x < 1`. -/
theorem errata_noiseStdEstimator_set5_witness :
    ∃ (A : Matrix (Fin 65536) (Fin 65536) ℝ) (b x : EuclideanSpace ℝ (Fin 65536)),
      ‖Matrix.toEuclideanLin A x - b‖ ^ 2 = (1 : ℝ) * Real.sqrt (65536 : ℝ) * 25 ∧
      noiseStdEstimator A b x < 1 ∧ 24 < |noiseStdEstimator A b x - 25| := by
  let A : Matrix (Fin 65536) (Fin 65536) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 65536) := PiLp.single 2 (0 : Fin 65536) (80 : ℝ)
  let x : EuclideanSpace ℝ (Fin 65536) := 0
  have hnorm : ‖Matrix.toEuclideanLin A x - b‖ = 80 := by
    rw [map_zero, zero_sub, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hsqrt : Real.sqrt (65536 : ℝ) = 256 := by
    rw [show (65536 : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq : ‖Matrix.toEuclideanLin A x - b‖ ^ 2 = (1 : ℝ) * Real.sqrt (65536 : ℝ) * 25 := by
    rw [hnorm, hsqrt]; norm_num
  obtain ⟨hlt1, hgap⟩ := errata_noiseStdEstimator_lt_one_of_set5 A b x heq.le
  exact ⟨A, b, x, heq, hlt1, hgap⟩

/-- Repaired squared discrepancy identity (squared-norm form): when `2 ≤ n`, `0 ≤ σ_η`, and
`‖A x - b‖^2 = n * σ_η^2`, `noiseStdEstimator A b x = √(n / (n - 1)) * σ_η`. -/
theorem noiseStdEstimator_eq_of_sq_norm_eq_sqThreshold {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x : EuclideanSpace ℝ (Fin n)} {σ_η : ℝ}
    (hn : 2 ≤ n) (hσ : 0 ≤ σ_η)
    (hsq : ‖Matrix.toEuclideanLin A x - b‖ ^ 2 = (n : ℝ) * σ_η ^ 2) :
    noiseStdEstimator A b x = Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * σ_η := by
  have hfac : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg n) (sub_one_pos_of_two_le hn).le
  refine (sq_eq_sq₀ (noiseStdEstimator_nonneg A b x)
    (mul_nonneg (Real.sqrt_nonneg _) hσ)).mp ?_
  rw [noiseStdEstimator_sq hn, hsq, mul_pow, Real.sq_sqrt hfac, div_mul_eq_mul_div]

/-- Repaired squared discrepancy identity: when `2 ≤ n`, `0 ≤ σ_η`, and
`‖A x - b‖ = √n * σ_η`, `noiseStdEstimator A b x = √(n / (n - 1)) * σ_η`. -/
theorem noiseStdEstimator_eq_of_norm_eq_sqrt_sqThreshold {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x : EuclideanSpace ℝ (Fin n)} {σ_η : ℝ}
    (hn : 2 ≤ n) (hσ : 0 ≤ σ_η)
    (hnorm : ‖Matrix.toEuclideanLin A x - b‖ = Real.sqrt (n : ℝ) * σ_η) :
    noiseStdEstimator A b x = Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * σ_η := by
  have hsq : ‖Matrix.toEuclideanLin A x - b‖ ^ 2 = (n : ℝ) * σ_η ^ 2 := by
    rw [hnorm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact noiseStdEstimator_eq_of_sq_norm_eq_sqThreshold hn hσ hsq

/-- Asymptotic unit limit of the Bessel factor `√(n / (n - 1))` as `n → ∞`. -/
theorem tendsto_noiseStdEstimator_factor_one :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ)⁻¹)) Filter.atTop (𝓝 1) := by
    have hd : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ)⁻¹)) Filter.atTop
        (𝓝 ((1 : ℝ) / (1 - 0))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hinv (by norm_num)
    simpa only [sub_zero, div_one] using hd
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) Filter.atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    field_simp [hn_ne]
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hratio

end NoiseStdEstimator

section RelativeError

/-- Scalar relative error `|b - a| / |a|` between a reference value `a` and an estimate `b`
(Table 1 of `num_res.tex`). Meaningful normalization requires `a ≠ 0`; at `a = 0`, real division
totalizes to `0`. -/
noncomputable def relError (a b : ℝ) : ℝ := |b - a| / |a|

/-- Definitional expansion of `ConstrainedRED.relError`. -/
theorem relError_def (a b : ℝ) : relError a b = |b - a| / |a| := rfl

/-- The scalar relative error is always nonnegative. -/
theorem relError_nonneg (a b : ℝ) : 0 ≤ relError a b :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Reflexivity: the scalar relative error of a value against itself is zero. -/
@[simp, grind =]
theorem relError_self (a : ℝ) : relError a a = 0 := by
  rw [relError_def, sub_self, abs_zero, zero_div]

/-- Totalized behavior when the reference value is `0`. -/
@[simp, grind =]
theorem relError_zero_left (b : ℝ) : relError 0 b = 0 := by
  rw [relError_def, abs_zero, div_zero]

/-- On a nonzero reference value (`a ≠ 0`), `relError a b = 0` holds if and only if `b = a`. -/
theorem relError_eq_zero_iff {a b : ℝ} (ha : a ≠ 0) : relError a b = 0 ↔ b = a := by
  rw [relError_def, div_eq_zero_iff, or_iff_left (abs_ne_zero.mpr ha), abs_eq_zero, sub_eq_zero]

/-- On a nonzero reference value (`a ≠ 0`), `0 < relError a b` holds if and only if `b ≠ a`. -/
theorem relError_pos_iff {a b : ℝ} (ha : a ≠ 0) : 0 < relError a b ↔ b ≠ a := by
  rw [relError_def, div_pos_iff_of_pos_right (abs_pos.mpr ha), abs_pos, sub_ne_zero]

/-- Bridge identifying `relError a b` with `NumericalAnalysis.relativeL2Error` on `Fin 1 → ℝ`. -/
theorem relError_eq_relativeL2Error_finOne (a b : ℝ) :
    relError a b =
      NumericalAnalysis.relativeL2Error (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
  rw [relError_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def,
    Fin.sum_univ_one, Fin.sum_univ_one, Pi.sub_apply,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_sub_comm]

end RelativeError

section PSNR

/-- Peak Signal-to-Noise Ratio `10 * log₁₀(L^2 / MSE)` between two images `x, y` in
`EuclideanSpace ℝ (Fin n)` with peak dynamic range `L`. Meaningful when `0 < L`, `1 ≤ n`, and
`x ≠ y`; at `x = y` (or `L = 0` or `n = 0`), real division and `Real.logb 10 0 = 0` totalize
`psnr` to `0`. -/
noncomputable def psnr {n : ℕ} (L : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  10 * Real.logb 10 (L ^ 2 / (NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp) ^ 2)

/-- Definitional expansion of `ConstrainedRED.psnr`. -/
theorem psnr_def {n : ℕ} (L : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    psnr L x y =
      10 * Real.logb 10 (L ^ 2 / (NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp) ^ 2) :=
  rfl

/-- Symmetry of `ConstrainedRED.psnr`. -/
theorem psnr_symm {n : ℕ} (L : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    psnr L x y = psnr L y x := by
  rw [psnr_def, psnr_def, NumericalAnalysis.rootMeanSquareError_comm]

/-- Totalized diagonal behavior: `psnr L x x = 0` via `x / 0 = 0` and `Real.logb 10 0 = 0`. -/
@[simp, grind =]
theorem psnr_self {n : ℕ} (L : ℝ) (x : EuclideanSpace ℝ (Fin n)) : psnr L x x = 0 := by
  simp [psnr_def]

private lemma rmse_pos_of_ne {n : ℕ} (hn : 1 ≤ n) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : x ≠ y) : 0 < NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp := by
  rw [rootMeanSquareError_eq_norm_div_sqrt]
  exact div_pos (norm_sub_pos_iff.mpr hxy) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

/-- Twenty-log form of PSNR: when `0 < L`, `1 ≤ n`, and `x ≠ y`,
`psnr L x y = 20 * Real.logb 10 (L / RMSE x y)`. -/
theorem psnr_eq_twenty_mul_logb {n : ℕ} {L : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hn : 1 ≤ n) (hxy : x ≠ y) :
    psnr L x y = 20 * Real.logb 10 (L / NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp) := by
  have hratio : 0 < L / NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp :=
    div_pos hL (rmse_pos_of_ne hn hxy)
  rw [psnr_def, ← div_pow, ← Real.rpow_two (L / _),
    Real.logb_rpow_eq_mul_logb_of_pos hratio]
  ring

/-- Strict antitonicity of `psnr` with respect to the Euclidean distance `‖x - y‖` when
`0 < L`, `1 ≤ n`, `x₁ ≠ y₁`, and `x₂ ≠ y₂`. -/
theorem psnr_lt_psnr_of_dist_lt {n : ℕ} {L : ℝ}
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)} (hL : 0 < L) (hn : 1 ≤ n)
    (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) (hdist : ‖x₁ - y₁‖ < ‖x₂ - y₂‖) :
    psnr L x₂ y₂ < psnr L x₁ y₁ := by
  have hr₁ : 0 < NumericalAnalysis.rootMeanSquareError x₁.ofLp y₁.ofLp := rmse_pos_of_ne hn h₁
  have hr₂ : 0 < NumericalAnalysis.rootMeanSquareError x₂.ofLp y₂.ofLp := rmse_pos_of_ne hn h₂
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hrmse_lt :
      NumericalAnalysis.rootMeanSquareError x₁.ofLp y₁.ofLp <
        NumericalAnalysis.rootMeanSquareError x₂.ofLp y₂.ofLp := by
    rw [rootMeanSquareError_eq_norm_div_sqrt, rootMeanSquareError_eq_norm_div_sqrt]
    exact div_lt_div_of_pos_right hdist hsqrt
  have hsq_lt :
      NumericalAnalysis.rootMeanSquareError x₁.ofLp y₁.ofLp ^ 2 <
        NumericalAnalysis.rootMeanSquareError x₂.ofLp y₂.ofLp ^ 2 :=
    sq_lt_sq' (by linarith) hrmse_lt
  have harg_lt :
      L ^ 2 / NumericalAnalysis.rootMeanSquareError x₂.ofLp y₂.ofLp ^ 2 <
        L ^ 2 / NumericalAnalysis.rootMeanSquareError x₁.ofLp y₁.ofLp ^ 2 :=
    (div_lt_div_iff_of_pos_left (pow_pos hL 2) (pow_pos hr₂ 2) (pow_pos hr₁ 2)).mpr hsq_lt
  have hpos₂ : 0 < L ^ 2 / NumericalAnalysis.rootMeanSquareError x₂.ofLp y₂.ofLp ^ 2 :=
    div_pos (pow_pos hL 2) (pow_pos hr₂ 2)
  rw [psnr_def, psnr_def]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hpos₂ harg_lt) (by norm_num)

/-- Positivity of PSNR when the RMSE is strictly below the peak range `L`:
for `0 < L`, `1 ≤ n`, `x ≠ y`, and `rootMeanSquareError x.ofLp y.ofLp < L`, `0 < psnr L x y`. -/
theorem psnr_pos_of_rmse_lt {n : ℕ} {L : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hn : 1 ≤ n) (hxy : x ≠ y)
    (hlt : NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp < L) :
    0 < psnr L x y := by
  have hr : 0 < NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp := rmse_pos_of_ne hn hxy
  rw [psnr_eq_twenty_mul_logb hL hn hxy]
  exact mul_pos (by norm_num)
    (Real.logb_pos (by norm_num : (1 : ℝ) < 10) ((one_lt_div hr).mpr hlt))

/-- Non-vacuity witness on `Fin 2`: for `L = 10`, `x = !₂[0, 0]`, `y = !₂[1, 1]`,
`rootMeanSquareError = 1 < 10` and `psnr 10 x y = 20 > 0`. -/
theorem psnr_finTwo_pos_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ y ∧
      NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp = 1 ∧
      psnr 10 x y = 20 ∧ 0 < psnr 10 x y := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hrmse : NumericalAnalysis.rootMeanSquareError x.ofLp y.ofLp = 1 := by
    rw [NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x, y]
  have hne : x ≠ y := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x, y] at h0
  have hpsnr : psnr 10 x y = 20 := by
    rw [psnr_eq_twenty_mul_logb (by norm_num) (by decide) hne, hrmse, div_one,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
    norm_num
  exact ⟨x, y, hne, hrmse, hpsnr, by rw [hpsnr]; norm_num⟩

end PSNR

section SSIM

/-- Structural Similarity Index (`SSIM`) between two images `x, y` in `EuclideanSpace ℝ (Fin n)`
with positive stabilization constants `c₁, c₂`, defined using `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.sampleVariance`, and `ProbabilityTheory.sampleCovariance`. -/
noncomputable def ssim {n : ℕ} (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((2 * ProbabilityTheory.sampleMean x.ofLp * ProbabilityTheory.sampleMean y.ofLp + c₁) *
      (2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp + c₂)) /
    (((ProbabilityTheory.sampleMean x.ofLp) ^ 2 + (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁) *
      (ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp + c₂))

/-- Definitional expansion of `ConstrainedRED.ssim`. -/
theorem ssim_def {n : ℕ} (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ssim c₁ c₂ x y =
      ((2 * ProbabilityTheory.sampleMean x.ofLp * ProbabilityTheory.sampleMean y.ofLp + c₁) *
          (2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp + c₂)) /
        (((ProbabilityTheory.sampleMean x.ofLp) ^ 2 +
            (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁) *
          (ProbabilityTheory.sampleVariance x.ofLp +
            ProbabilityTheory.sampleVariance y.ofLp + c₂)) := rfl

private lemma ssim_den_pos {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 < (ProbabilityTheory.sampleMean x.ofLp) ^ 2 +
        (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁ ∧
    0 < ProbabilityTheory.sampleVariance x.ofLp +
        ProbabilityTheory.sampleVariance y.ofLp + c₂ ∧
    0 < ((ProbabilityTheory.sampleMean x.ofLp) ^ 2 +
        (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁) *
        (ProbabilityTheory.sampleVariance x.ofLp +
          ProbabilityTheory.sampleVariance y.ofLp + c₂) := by
  have h1 : 0 < (ProbabilityTheory.sampleMean x.ofLp) ^ 2 +
      (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁ := by
    nlinarith [sq_nonneg (ProbabilityTheory.sampleMean x.ofLp),
      sq_nonneg (ProbabilityTheory.sampleMean y.ofLp)]
  have h2 : 0 < ProbabilityTheory.sampleVariance x.ofLp +
      ProbabilityTheory.sampleVariance y.ofLp + c₂ := by
    linarith [ProbabilityTheory.sampleVariance_nonneg x.ofLp,
      ProbabilityTheory.sampleVariance_nonneg y.ofLp]
  exact ⟨h1, h2, mul_pos h1 h2⟩

private lemma ssim_lum_bounds {n : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |2 * ProbabilityTheory.sampleMean x.ofLp * ProbabilityTheory.sampleMean y.ofLp + c₁| ≤
      (ProbabilityTheory.sampleMean x.ofLp) ^ 2 + (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁ ∧
    0 < ((ProbabilityTheory.sampleMean x.ofLp) ^ 2 + (ProbabilityTheory.sampleMean y.ofLp) ^ 2 +
        c₁) +
      (2 * ProbabilityTheory.sampleMean x.ofLp * ProbabilityTheory.sampleMean y.ofLp + c₁) := by
  have hs1 : 0 ≤ (ProbabilityTheory.sampleMean x.ofLp +
      ProbabilityTheory.sampleMean y.ofLp) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (ProbabilityTheory.sampleMean x.ofLp -
      ProbabilityTheory.sampleMean y.ofLp) ^ 2 := sq_nonneg _
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

private lemma ssim_struct_bounds {n : ℕ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp + c₂| ≤
      ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp + c₂ ∧
    0 < (ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp + c₂) +
      (2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp + c₂) := by
  have hcov := ProbabilityTheory.abs_sampleCovariance_le x.ofLp y.ofLp
  have ham :
      2 * (ProbabilityTheory.sampleStdDev x.ofLp * ProbabilityTheory.sampleStdDev y.ofLp) ≤
        ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp := by
    rw [← ProbabilityTheory.sampleStdDev_sq x.ofLp, ← ProbabilityTheory.sampleStdDev_sq y.ofLp]
    nlinarith [sq_nonneg (ProbabilityTheory.sampleStdDev x.ofLp -
      ProbabilityTheory.sampleStdDev y.ofLp)]
  have h2cov :
      |2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp| ≤
        ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp := by
    rw [abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left hcov (by norm_num)).trans ham
  have hbd := abs_le.mp h2cov
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- Symmetry of `ConstrainedRED.ssim`. -/
theorem ssim_symm {n : ℕ} (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ssim c₁ c₂ x y = ssim c₁ c₂ y x := by
  rw [ssim_def, ssim_def, ProbabilityTheory.sampleCovariance_comm,
    mul_assoc 2, mul_comm (ProbabilityTheory.sampleMean x.ofLp), ← mul_assoc 2,
    add_comm ((ProbabilityTheory.sampleMean x.ofLp) ^ 2),
    add_comm (ProbabilityTheory.sampleVariance x.ofLp)]

/-- Unit normalization: for `0 < c₁` and `0 < c₂`, `ssim c₁ c₂ x x = 1`. -/
theorem ssim_self {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x : EuclideanSpace ℝ (Fin n)) : ssim c₁ c₂ x x = 1 := by
  obtain ⟨_, _, hden⟩ := ssim_den_pos hc₁ hc₂ x x
  rw [ssim_def, ProbabilityTheory.sampleCovariance_self]
  have hnum_eq :
      (2 * ProbabilityTheory.sampleMean x.ofLp * ProbabilityTheory.sampleMean x.ofLp + c₁) *
          (2 * ProbabilityTheory.sampleVariance x.ofLp + c₂) =
        ((ProbabilityTheory.sampleMean x.ofLp) ^ 2 +
            (ProbabilityTheory.sampleMean x.ofLp) ^ 2 + c₁) *
          (ProbabilityTheory.sampleVariance x.ofLp +
            ProbabilityTheory.sampleVariance x.ofLp + c₂) := by ring
  rw [hnum_eq, div_self hden.ne']

/-- Boundedness of `ssim`: for `0 < c₁` and `0 < c₂`, `|ssim c₁ c₂ x y| ≤ 1`. -/
theorem abs_ssim_le_one {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (x y : EuclideanSpace ℝ (Fin n)) : |ssim c₁ c₂ x y| ≤ 1 := by
  have hlum := (ssim_lum_bounds hc₁ x y).1
  have hstr := (ssim_struct_bounds hc₂ x y).1
  obtain ⟨hden₁, _, hden⟩ := ssim_den_pos hc₁ hc₂ x y
  rw [ssim_def, abs_div, abs_of_pos hden, div_le_one hden, abs_mul]
  exact mul_le_mul hlum hstr (abs_nonneg _) hden₁.le

/-- Identity of indiscernibles for `ssim`: for `0 < c₁`, `0 < c₂`, and `1 ≤ n`,
`ssim c₁ c₂ x y = 1 ↔ x = y`. -/
theorem ssim_eq_one_iff {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) : ssim c₁ c₂ x y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact ssim_self hc₁ hc₂ y⟩
  have hlum := ssim_lum_bounds hc₁ x y
  have hstr := ssim_struct_bounds hc₂ x y
  obtain ⟨_, _, hden⟩ := ssim_den_pos hc₁ hc₂ x y
  rw [ssim_def, div_eq_one_iff_eq hden.ne'] at h
  set A := 2 * ProbabilityTheory.sampleMean x.ofLp * ProbabilityTheory.sampleMean y.ofLp + c₁
  set B := (ProbabilityTheory.sampleMean x.ofLp) ^ 2 +
    (ProbabilityTheory.sampleMean y.ofLp) ^ 2 + c₁
  set C := 2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp + c₂
  set D := ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp + c₂
  have hid : (B - A) * (D + C) + (B + A) * (D - C) = 2 * (B * D - A * C) := by ring
  have hsum0 : (B - A) * (D + C) + (B + A) * (D - C) = 0 := by rw [hid, h, sub_self, mul_zero]
  have hp1_nn : 0 ≤ (B - A) * (D + C) :=
    mul_nonneg (sub_nonneg.mpr (abs_le.mp hlum.1).2) hstr.2.le
  have hp2_nn : 0 ≤ (B + A) * (D - C) :=
    mul_nonneg hlum.2.le (sub_nonneg.mpr (abs_le.mp hstr.1).2)
  have hAB : B - A = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hstr.2.ne'
  have hCD : D - C = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hlum.2.ne'
  have hmean_eq : ProbabilityTheory.sampleMean x.ofLp = ProbabilityTheory.sampleMean y.ofLp := by
    have hsq :
        (ProbabilityTheory.sampleMean x.ofLp - ProbabilityTheory.sampleMean y.ofLp) ^ 2 = 0 := by
      linarith [show B - A = (ProbabilityTheory.sampleMean x.ofLp -
        ProbabilityTheory.sampleMean y.ofLp) ^ 2 by dsimp only [A, B]; ring]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hvar_diff :
      ProbabilityTheory.sampleVariance x.ofLp + ProbabilityTheory.sampleVariance y.ofLp -
        2 * ProbabilityTheory.sampleCovariance x.ofLp y.ofLp = 0 := by
    dsimp only [C, D] at hCD; linarith
  have hcenter_sum_div :
      (∑ i : Fin n, (ProbabilityTheory.centerVec x.ofLp i -
        ProbabilityTheory.centerVec y.ofLp i) ^ 2) / (n : ℝ) = 0 := by
    rw [← hvar_diff, ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec,
      ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec,
      ProbabilityTheory.sampleCovariance_eq_sum_centerVec, Fintype.card_fin]
    have hsum_id :
        ∑ i : Fin n, (ProbabilityTheory.centerVec x.ofLp i -
            ProbabilityTheory.centerVec y.ofLp i) ^ 2 =
          ∑ i : Fin n, ProbabilityTheory.centerVec x.ofLp i ^ 2 +
            ∑ i : Fin n, ProbabilityTheory.centerVec y.ofLp i ^ 2 -
            2 * ∑ i : Fin n,
              ProbabilityTheory.centerVec x.ofLp i * ProbabilityTheory.centerVec y.ofLp i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_id]; ring
  have hcenter_sum :
      ∑ i : Fin n, (ProbabilityTheory.centerVec x.ofLp i -
        ProbabilityTheory.centerVec y.ofLp i) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hcenter_sum_div).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn))
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
    hcenter_sum i (Finset.mem_univ i)
  have hci : ProbabilityTheory.centerVec x.ofLp i = ProbabilityTheory.centerVec y.ofLp i :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [ProbabilityTheory.centerVec_apply, ProbabilityTheory.centerVec_apply, hmean_eq] at hci
  exact sub_left_inj.mp hci

/-- Non-vacuity witness on `Fin 2`: `x = !₂[0, 2]` and `y = !₂[2, 0]` attain `ssim 1 1 x y = -1/3`
with strict inequality `|ssim 1 1 x y| < 1`. -/
theorem ssim_finTwo_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2), ssim 1 1 x y = -1 / 3 ∧ |ssim 1 1 x y| < 1 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  have hmx : ProbabilityTheory.sampleMean x.ofLp = 1 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num [x]
  have hmy : ProbabilityTheory.sampleMean y.ofLp = 1 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num [y]
  have hvx : ProbabilityTheory.sampleVariance x.ofLp = 1 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hmx,
      Fin.sum_univ_two, Fintype.card_fin]; norm_num [x]
  have hvy : ProbabilityTheory.sampleVariance y.ofLp = 1 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hmy,
      Fin.sum_univ_two, Fintype.card_fin]; norm_num [y]
  have hcov : ProbabilityTheory.sampleCovariance x.ofLp y.ofLp = -1 := by
    rw [ProbabilityTheory.sampleCovariance_def, hmx, hmy, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x, y]
  have hssim : ssim 1 1 x y = -1 / 3 := by
    rw [ssim_def, hmx, hmy, hvx, hvy, hcov]; norm_num
  exact ⟨x, y, hssim, by rw [hssim]; norm_num⟩

/-- Guard sharpness witness for `0 < c₁`: when `c₁ = 0` and `x = !₂[-1, 1]` has zero sample mean,
totalized division gives `ssim 0 1 x x = 0 ≠ 1`. -/
theorem ssim_zero_const_degenerate_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2), ssim 0 1 x x = 0 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
  have hmx : ProbabilityTheory.sampleMean x.ofLp = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num [x]
  refine ⟨x, ?_⟩
  rw [ssim_def, hmx]; norm_num

end SSIM

section ProtocolAndParameters

/-- Geometric ADMM penalty continuation schedule $\beta^k := \beta_0 \gamma^k$ (`num_res.tex:9`). -/
noncomputable def penaltySchedule (β₀ γ : ℝ) (k : ℕ) : ℝ := β₀ * γ ^ k
theorem penaltySchedule_def (β₀ γ : ℝ) (k : ℕ) : penaltySchedule β₀ γ k = β₀ * γ ^ k := rfl
@[simp, grind =] theorem penaltySchedule_zero (β₀ γ : ℝ) : penaltySchedule β₀ γ 0 = β₀ := by
  rw [penaltySchedule_def, pow_zero, mul_one]

/-- One-step recurrence $\beta^{k+1} = \gamma\,\beta^k$. -/
theorem penaltySchedule_succ (β₀ γ : ℝ) (k : ℕ) :
    penaltySchedule β₀ γ (k + 1) = γ * penaltySchedule β₀ γ k := by
  rw [penaltySchedule_def, penaltySchedule_def, pow_succ']; ring

/-- Positivity of `penaltySchedule` when `0 < β₀` and `0 < γ`. -/
theorem penaltySchedule_pos {β₀ γ : ℝ} (hβ : 0 < β₀) (hγ : 0 < γ) (k : ℕ) :
    0 < penaltySchedule β₀ γ k :=
  mul_pos hβ (pow_pos hγ k)

/-- Monotonicity of `penaltySchedule β₀ γ` in the iteration index when `0 ≤ β₀` and `1 ≤ γ`. -/
theorem monotone_penaltySchedule {β₀ γ : ℝ} (hβ : 0 ≤ β₀) (hγ : 1 ≤ γ) :
    Monotone (penaltySchedule β₀ γ) := fun _ _ hab ↦
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hγ hab) hβ

/-- Relative-difference iterate stopping criterion `‖xCur - xPrev‖ ≤ tol * ‖xCur‖`
(`num_res.tex:12`). -/
def relativeDiffStopping {n : ℕ} (xPrev xCur : EuclideanSpace ℝ (Fin n)) (tol : ℝ) : Prop :=
  ‖xCur - xPrev‖ ≤ tol * ‖xCur‖
theorem relativeDiffStopping_def {n : ℕ} (xPrev xCur : EuclideanSpace ℝ (Fin n)) (tol : ℝ) :
    relativeDiffStopping xPrev xCur tol = (‖xCur - xPrev‖ ≤ tol * ‖xCur‖) := rfl
@[simp, grind =]
theorem relativeDiffStopping_iff {n : ℕ} (xPrev xCur : EuclideanSpace ℝ (Fin n)) (tol : ℝ) :
    relativeDiffStopping xPrev xCur tol ↔ ‖xCur - xPrev‖ ≤ tol * ‖xCur‖ := Iff.rfl

/-- A fixed point `xPrev = xCur` satisfies the stopping criterion for any `0 ≤ tol`. -/
theorem relativeDiffStopping_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {tol : ℝ}
    (htol : 0 ≤ tol) : relativeDiffStopping x x tol := by
  rw [relativeDiffStopping_iff, sub_self, norm_zero]
  exact mul_nonneg htol (norm_nonneg x)

/-- Monotonicity of `relativeDiffStopping` in the tolerance parameter `tol`. -/
theorem relativeDiffStopping_mono {n : ℕ} {xPrev xCur : EuclideanSpace ℝ (Fin n)}
    {tol₁ tol₂ : ℝ} (htol : tol₁ ≤ tol₂) (h : relativeDiffStopping xPrev xCur tol₁) :
    relativeDiffStopping xPrev xCur tol₂ :=
  h.trans (mul_le_mul_of_nonneg_right htol (norm_nonneg xCur))

/-- Equivalent ratio formulation `‖xCur - xPrev‖ / ‖xCur‖ ≤ tol` when `xCur ≠ 0`. -/
theorem relativeDiffStopping_iff_div_le {n : ℕ} {xPrev xCur : EuclideanSpace ℝ (Fin n)}
    (hx : xCur ≠ 0) (tol : ℝ) :
    relativeDiffStopping xPrev xCur tol ↔ ‖xCur - xPrev‖ / ‖xCur‖ ≤ tol :=
  (div_le_iff₀ (norm_pos_iff.mpr hx)).symm

/-- Default maximum number of iterations (`200`, `num_res.tex:12`). -/
def defaultMaxIter : ℕ := 200
theorem defaultMaxIter_def : defaultMaxIter = 200 := rfl
/-- `defaultMaxIter` is strictly positive. -/
theorem defaultMaxIter_pos : 0 < defaultMaxIter := by norm_num [defaultMaxIter_def]

/-- Default relative-difference stopping tolerance (`10^{-4}`, `num_res.tex:12`). -/
noncomputable def defaultStopTol : ℝ := (1e-4 : ℝ)
theorem defaultStopTol_def : defaultStopTol = (1e-4 : ℝ) := rfl
/-- `defaultStopTol` is strictly positive. -/
theorem defaultStopTol_pos : 0 < defaultStopTol := by norm_num [defaultStopTol_def]
/-- `defaultStopTol` lies strictly below `1`. -/
theorem defaultStopTol_lt_one : defaultStopTol < 1 := by norm_num [defaultStopTol_def]

/-- Standard realistic noise-level threshold multiplier `τ = 0.98` (`num_res.tex:31, 33`). -/
noncomputable def standardTau : ℝ := 0.98
theorem standardTau_def : standardTau = 0.98 := rfl
/-- `standardTau` is strictly positive. -/
theorem standardTau_pos : 0 < standardTau := by norm_num [standardTau_def]
/-- `standardTau` belongs to `[0, 1]`. -/
theorem standardTau_mem_Icc : standardTau ∈ Set.Icc (0 : ℝ) 1 := by norm_num [standardTau_def]

/-- Penalty growth multipliers `γ ∈ {1, 1.01, 1.05}` tested in Section 3.3 (Table 2). -/
noncomputable def credGammaValues : Set ℝ := {1, 1.01, 1.05}
theorem credGammaValues_def : credGammaValues = {1, 1.01, 1.05} := rfl
@[simp, grind =] theorem mem_credGammaValues_iff (γ : ℝ) :
    γ ∈ credGammaValues ↔ γ = 1 ∨ γ = 1.01 ∨ γ = 1.05 := Iff.rfl
/-- `credGammaValues` is nonempty. -/
theorem credGammaValues_nonempty : credGammaValues.Nonempty := ⟨1, by simp⟩
/-- Every multiplier in `credGammaValues` satisfies `1 ≤ γ`. -/
theorem one_le_of_mem_credGammaValues {γ : ℝ} (hγ : γ ∈ credGammaValues) : 1 ≤ γ := by
  rcases (mem_credGammaValues_iff γ).mp hγ with rfl | rfl | rfl <;> norm_num
/-- Every multiplier in `credGammaValues` is strictly positive. -/
theorem pos_of_mem_credGammaValues {γ : ℝ} (hγ : γ ∈ credGammaValues) : 0 < γ :=
  lt_of_lt_of_le zero_lt_one (one_le_of_mem_credGammaValues hγ)
/-- The fixed experiment multiplier `γ = 1.01` belongs to `credGammaValues`. -/
theorem defaultGamma_mem_credGammaValues : (1.01 : ℝ) ∈ credGammaValues := by simp

/-- Initial ADMM penalty grid `{0.2, 0.4, 0.6, 0.8, 1}^2` for `(β_r^0, β_t^0)`
(`num_res.tex:57`). -/
noncomputable def credBetaInitValues : Set (ℝ × ℝ) :=
  ({0.2, 0.4, 0.6, 0.8, 1} : Set ℝ) ×ˢ {0.2, 0.4, 0.6, 0.8, 1}
theorem credBetaInitValues_def :
    credBetaInitValues = ({0.2, 0.4, 0.6, 0.8, 1} : Set ℝ) ×ˢ {0.2, 0.4, 0.6, 0.8, 1} := rfl
@[simp, grind =] theorem mem_credBetaInitValues_iff (p : ℝ × ℝ) :
    p ∈ credBetaInitValues ↔
      (p.1 = 0.2 ∨ p.1 = 0.4 ∨ p.1 = 0.6 ∨ p.1 = 0.8 ∨ p.1 = 1) ∧
      (p.2 = 0.2 ∨ p.2 = 0.4 ∨ p.2 = 0.6 ∨ p.2 = 0.8 ∨ p.2 = 1) := Iff.rfl
/-- `credBetaInitValues` is nonempty. -/
theorem credBetaInitValues_nonempty : credBetaInitValues.Nonempty := ⟨(1, 1), by simp⟩
/-- Every initial penalty pair in `credBetaInitValues` has strictly positive components. -/
theorem pos_of_mem_credBetaInitValues {p : ℝ × ℝ} (hp : p ∈ credBetaInitValues) :
    0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨h1, h2⟩ := (mem_credBetaInitValues_iff p).mp hp
  constructor
  · rcases h1 with h | h | h | h | h <;> rw [h] <;> norm_num
  · rcases h2 with h | h | h | h | h <;> rw [h] <;> norm_num
/-- The fixed experiment pair `(β_r^0, β_t^0) = (1, 1)` belongs to `credBetaInitValues`. -/
theorem defaultBetaPair_mem_credBetaInitValues : ((1 : ℝ), (1 : ℝ)) ∈ credBetaInitValues := by
  simp
/-- For every `(β₀, β₁) ∈ credBetaInitValues` and `γ ∈ credGammaValues`, both penalty
schedules are monotone nondecreasing in the iteration index. -/
theorem monotone_penaltySchedule_of_mem_cred {β₀ β₁ γ : ℝ}
    (hβ : (β₀, β₁) ∈ credBetaInitValues) (hγ : γ ∈ credGammaValues) :
    Monotone (penaltySchedule β₀ γ) ∧ Monotone (penaltySchedule β₁ γ) := by
  obtain ⟨hp1, hp2⟩ := pos_of_mem_credBetaInitValues hβ
  have h1γ := one_le_of_mem_credGammaValues hγ
  exact ⟨monotone_penaltySchedule hp1.le h1γ, monotone_penaltySchedule hp2.le h1γ⟩

/-- Regularization parameter interval `[0.5, 5]` for the RED baseline (`num_res.tex:86`). -/
noncomputable def redLambdaInterval : Set ℝ := Set.Icc (0.5 : ℝ) 5
theorem redLambdaInterval_def : redLambdaInterval = Set.Icc (0.5 : ℝ) 5 := rfl
@[simp, grind =] theorem mem_redLambdaInterval_iff (lam : ℝ) :
    lam ∈ redLambdaInterval ↔ (0.5 : ℝ) ≤ lam ∧ lam ≤ 5 := Iff.rfl
/-- `redLambdaInterval` is nonempty. -/
theorem redLambdaInterval_nonempty : redLambdaInterval.Nonempty := ⟨1, by simp; norm_num⟩
/-- Every regularization parameter in `redLambdaInterval` is strictly positive. -/
theorem pos_of_mem_redLambdaInterval {lam : ℝ} (hlam : lam ∈ redLambdaInterval) : 0 < lam := by
  linarith [((mem_redLambdaInterval_iff lam).mp hlam).1]

/-- Configuration grid `{0.3, 0.4, 0.5, 0.6, 0.7}^2` for `(α, μ)` in the RED-PRO baseline
(`num_res.tex:87`). -/
noncomputable def redProParamValues : Set (ℝ × ℝ) :=
  ({0.3, 0.4, 0.5, 0.6, 0.7} : Set ℝ) ×ˢ {0.3, 0.4, 0.5, 0.6, 0.7}
theorem redProParamValues_def :
    redProParamValues = ({0.3, 0.4, 0.5, 0.6, 0.7} : Set ℝ) ×ˢ {0.3, 0.4, 0.5, 0.6, 0.7} := rfl
@[simp, grind =] theorem mem_redProParamValues_iff (p : ℝ × ℝ) :
    p ∈ redProParamValues ↔
      (p.1 = 0.3 ∨ p.1 = 0.4 ∨ p.1 = 0.5 ∨ p.1 = 0.6 ∨ p.1 = 0.7) ∧
      (p.2 = 0.3 ∨ p.2 = 0.4 ∨ p.2 = 0.5 ∨ p.2 = 0.6 ∨ p.2 = 0.7) := Iff.rfl
/-- `redProParamValues` is nonempty. -/
theorem redProParamValues_nonempty : redProParamValues.Nonempty := ⟨(0.5, 0.5), by simp⟩
/-- Every RED-PRO parameter pair `(α, μ)` in `redProParamValues` has strictly positive
components. -/
theorem pos_of_mem_redProParamValues {p : ℝ × ℝ} (hp : p ∈ redProParamValues) :
    0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨h1, h2⟩ := (mem_redProParamValues_iff p).mp hp
  constructor
  · rcases h1 with h | h | h | h | h <;> rw [h] <;> norm_num
  · rcases h2 with h | h | h | h | h <;> rw [h] <;> norm_num

end ProtocolAndParameters

end ConstrainedRED
