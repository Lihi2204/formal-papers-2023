module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoli Xu, Yong Zeng, "How Much Data is
   Needed for Channel Knowledge Map Construction?", arXiv:2312.06966 (v1),
   https://arxiv.org/abs/2312.06966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_06966/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2312_06966.SystemModel

/-!
# Random Channel Gain Map Nearest-Neighbor Distribution and Average MSE

This module formalizes the random Channel Gain Map (CGM) spatial prediction analysis from
Section III-B and Appendix A of Xu and Zeng, *How Much Data is Needed for Channel Knowledge Map
Construction?* (`arXiv:2312.06966v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06966.corrMatrix_fin_one_zero_zero`,
  `Papers.arxiv_2312_06966.obsCovMatrix_fin_one_zero_zero`,
  `Papers.arxiv_2312_06966.obsCovMatrix_fin_one_inv_zero_zero`, and
  `Papers.arxiv_2312_06966.estShadowing_fin_one`: exact $k = 1$ reduction of the shadowing
  correlation matrix $\mathbf{R}_Q = [\alpha]$, observation covariance matrix
  $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{1 \times 1} = [\alpha + \sigma^2]$, its matrix inverse, and
  the single-nearest-neighbor linear MMSE shadowing estimator
  $\tilde{v}(\mathbf{q}) = \frac{\alpha}{\alpha + \sigma^2}\exp(-d_{\min}/\beta)
  (\Upsilon_{\mathrm{dB}}(\mathbf{q}_1) - K_{\mathrm{dB}} - n_{\mathrm{PL}} h_1)$.
* `Papers.arxiv_2312_06966.estShadowingK1`, `Papers.arxiv_2312_06966.estShadowingK1Printed`,
  and `Papers.arxiv_2312_06966.benchmark_estShadowing_fin_one_ne_printed`: comparison and
  Section V benchmark counterexample between the exact $k = 1$ reduction with denominator
  $\alpha + \sigma^2$ and the printed display with denominator $1 + \sigma^2$.
* `Papers.arxiv_2312_06966.mseK1` and `Papers.arxiv_2312_06966.predictionMSE_fin_one`:
  single-nearest-neighbor MMSE formula
  $\xi_{\mathrm{dB}}(\mathbf{q})|_{(k=1)} = \alpha + \sigma^2 -
  \frac{\alpha^2}{\alpha + \sigma^2}\exp(-2 d_{\min}/\beta)$.
* `Papers.arxiv_2312_06966.pppNearestDistPdf`, `Papers.arxiv_2312_06966.pppNearestDistCdf`,
  `Papers.arxiv_2312_06966.hasDerivAt_pppNearestDistCdf`, and
  `Papers.arxiv_2312_06966.integral_Ioi_pppNearestDistPdf`: the two-dimensional homogeneous
  Poisson point process nearest-neighbor distance density
  $P_r(x) = 2\pi\lambda x \exp(-\pi\lambda x^2)$, its cumulative distribution function
  $F_r(x) = 1 - \exp(-\pi\lambda x^2)$, and its normalization
  $\int_0^\infty P_r(x)\,\mathrm{d}x = 1$.
* `Papers.arxiv_2312_06966.gaussErf`,
  `Papers.arxiv_2312_06966.one_sub_gaussErf_eq_integral_Ioi`,
  `Papers.arxiv_2312_06966.zetaRandom`, `Papers.arxiv_2312_06966.zetaRandomIntegral`,
  `Papers.arxiv_2312_06966.xiRandomIntegral`, and
  `Papers.arxiv_2312_06966.zetaRandomIntegral_eq_zetaRandom`: the Gauss error function
  $\Phi(x) = \frac{2}{\sqrt{\pi}}\int_0^x e^{-t^2}\,\mathrm{d}t$, the random CGM correlation factor
  $\zeta_r(\lambda, \beta)$, and the complete Appendix A proof of its closed-form evaluation.
* `Papers.arxiv_2312_06966.amseRandomK1` and
  `Papers.arxiv_2312_06966.integral_Ioi_mseK1_pppNearestDistPdf_eq_amseRandomK1`: the $k = 1$
  random CGM average MSE $\alpha + \sigma^2 - \frac{\alpha^2}{\alpha + \sigma^2}\zeta_r(\lambda)$.
* `Papers.arxiv_2312_06966.limitObsCovMatrix`, `Papers.arxiv_2312_06966.limitObsCovInv`,
  `Papers.arxiv_2312_06966.inv_limitObsCovMatrix`,
  `Papers.arxiv_2312_06966.limitObsCovInvPrinted`, and
  `Papers.arxiv_2312_06966.limitObsCovMatrix_mul_limitObsCovInvPrinted_ne_one`: Sherman-Morrison
  inversion of $\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$ and verification
  that the sign before the rank-one term is minus rather than plus.
* `Papers.arxiv_2312_06966.limitMSE`, `Papers.arxiv_2312_06966.predictionMSE_of_coincident`,
  `Papers.arxiv_2312_06966.mseClusteredK`, `Papers.arxiv_2312_06966.amseRandomApprox`,
  `Papers.arxiv_2312_06966.integral_Ioi_mseClusteredK_pppNearestDistPdf_eq_amseRandomApprox`, and
  `Papers.arxiv_2312_06966.hasDerivAt_amseRandomApproxReal_k`: the general-$k$ limiting MSE,
  approximate random CGM AMSE, tightness at $k = 1$, limit as $k \to \infty$, and derivative with
  respect to $k$.

## Source correspondence

* Section III-B (AMSE of Random CGM): $k = 1$ shadowing estimator and MSE, homogeneous PPP
  nearest-neighbor distance distribution $P_r(x)$, $k = 1$ random CGM AMSE, asymptotic rank-one
  covariance matrix inverse and limiting MSE, general-$k$ random CGM approximate AMSE, and partial
  derivative with respect to $k$.
* Appendix A: completion-of-the-square derivation of $\Xi(\lambda)$ and closed-form evaluation of
  $\zeta_r(\lambda)$.

## Formalization Notes

* In Section III-B, setting $k = 1$ in the general MMSE shadowing estimator yields
  $\mathbf{R}_Q = [\varepsilon(0)] = [\alpha]$ and denominator $\alpha + \sigma^2$, whereas the
  displayed $k = 1$ shadowing estimator writes $\mathbf{R}_Q = 1$ and denominator $1 + \sigma^2$.
  The immediately following $k = 1$ MSE formula in the paper uses the true denominator
  $\alpha + \sigma^2$. Both the exact reduction `estShadowing_fin_one` and a counterexample to
  `estShadowingK1Printed` at the Section V benchmark parameters ($\alpha = 8, \sigma^2 = 2$) are
  formalized below.
* In Appendix A, the final line parenthesizes $\Xi(\lambda)$ as
  $\frac{1}{2\pi\lambda}(1 - \frac{1}{\beta\sqrt{\lambda}}\exp(\frac{1}{\pi\lambda\beta^2}))
  (1 - \Phi(\frac{1}{\beta\sqrt{\pi\lambda}}))$, whereas the factor $1 - \Phi(\cdot)$ multiplies
  only the second term inside the outer parentheses, as stated in the main-text random CGM lemma in
  Section III-B.
* In Section III-B, the displayed inverse of
  $\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$ prints a plus sign before
  $\frac{\alpha}{\sigma^2(k\alpha + \sigma^2)}\mathbf{1}_{k \times k}$ instead of a minus sign.
  The subsequent limiting MSE formula $\alpha + \sigma^2 - \frac{k\alpha^2}{k\alpha + \sigma^2}$
  uses the true Sherman-Morrison inverse with a minus sign.
-/

@[expose] public section

namespace Papers.arxiv_2312_06966

open MeasureTheory Matrix intervalIntegral Filter Topology
open scoped BigOperators Matrix Real Topology

private theorem benchmarkAlpha_eq : benchmarkAlpha = 8 := rfl
private theorem benchmarkBeta_eq : benchmarkBeta = 30 := rfl
private theorem benchmarkSigmaSq_eq : benchmarkSigmaSq = 2 := rfl

/-! ### Section 1: Single-Nearest-Neighbor ($k = 1$) MMSE Shadowing Estimator and MSE -/

/-- For $k = 1$, the $1 \times 1$ shadowing correlation matrix $\mathbf{R}_Q$ has $(0, 0)$ entry
equal to the shadowing variance $\alpha$. -/
@[grind =]
theorem corrMatrix_fin_one_zero_zero (alpha beta : ℝ) (Q : Fin 1 → Location) :
    corrMatrix alpha beta Q 0 0 = alpha :=
  corrMatrix_diag alpha beta Q 0

/-- For $k = 1$, the $1 \times 1$ observation covariance matrix
$\mathbf{R}_Q + \sigma^2 \mathbf{I}_{1 \times 1}$ has $(0, 0)$ entry equal to
$\alpha + \sigma^2$. -/
@[grind =]
theorem obsCovMatrix_fin_one_zero_zero (alpha beta sigmaSq : ℝ) (Q : Fin 1 → Location) :
    obsCovMatrix alpha beta sigmaSq Q 0 0 = alpha + sigmaSq :=
  obsCovMatrix_diag alpha beta sigmaSq Q 0

/-- For $k = 1$, the $(0, 0)$ entry of $(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{1 \times 1})^{-1}$
equals $(\alpha + \sigma^2)^{-1}$. -/
@[grind =]
theorem obsCovMatrix_fin_one_inv_zero_zero (alpha beta sigmaSq : ℝ) (Q : Fin 1 → Location) :
    (obsCovMatrix alpha beta sigmaSq Q)⁻¹ 0 0 = (alpha + sigmaSq)⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one, Matrix.adjugate_fin_one,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, obsCovMatrix_fin_one_zero_zero, Ring.inverse_eq_inv']

/-- For $k = 1$, the single entry of the correlation vector $\phi_Q(\mathbf{q})$ is
$\alpha \exp(-\|\mathbf{q} - \mathbf{q}_1\| / \beta)$. -/
theorem corrVec_fin_one_zero (alpha beta : ℝ) (Q : Fin 1 → Location) (q : Location) :
    corrVec alpha beta Q q 0 = alpha * Real.exp (-‖q - Q 0‖ / beta) := rfl

/-- For $k = 1$, the single entry of the linear MMSE weight vector $\mathbf{w}(\mathbf{q})$ equals
$\frac{\alpha}{\alpha + \sigma^2} \exp(-\|\mathbf{q} - \mathbf{q}_1\| / \beta)$. -/
theorem mmseWeightVec_fin_one_zero (alpha beta sigmaSq : ℝ) (Q : Fin 1 → Location) (q : Location) :
    mmseWeightVec alpha beta sigmaSq Q q 0 =
      (alpha / (alpha + sigmaSq)) * Real.exp (-‖q - Q 0‖ / beta) := by
  rw [mmseWeightVec_def]
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_one]
  dsimp only
  rw [obsCovMatrix_fin_one_inv_zero_zero, corrVec_fin_one_zero]; ring

/-- Exact $k = 1$ reduction of the general linear MMSE shadowing estimator `estShadowing`:
$\tilde{v}(\mathbf{q}) = \frac{\alpha}{\alpha + \sigma^2}
\exp(-\|\mathbf{q} - \mathbf{q}_1\| / \beta) (y_{Q,1} - K_{\mathrm{dB}} - n_{\mathrm{PL}} h_1)$. -/
theorem estShadowing_fin_one (K_dB n_PL alpha beta sigmaSq : ℝ)
    (Q : Fin 1 → Location) (y_Q : Fin 1 → ℝ) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q =
      (alpha / (alpha + sigmaSq)) * Real.exp (-‖q - Q 0‖ / beta) *
        (y_Q 0 - K_dB - n_PL * distDbVec Q 0) := by
  rw [estShadowing_eq_mmseWeightVec_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_one, mmseWeightVec_fin_one_zero]

/-- Exact $k = 1$ reduction of `estShadowing` written directly with the decibel path-loss term
$+ 10 n_{\mathrm{PL}} \log_{10}(\|\mathbf{q}_1\|)$. -/
theorem estShadowing_fin_one_logb (K_dB n_PL alpha beta sigmaSq : ℝ)
    (Q : Fin 1 → Location) (y_Q : Fin 1 → ℝ) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q =
      (alpha / (alpha + sigmaSq)) * Real.exp (-‖q - Q 0‖ / beta) *
        (y_Q 0 - K_dB + 10 * n_PL * Real.logb 10 ‖Q 0‖) := by
  rw [estShadowing_fin_one, distDbVec_apply]; ring

/-- The true scalar $k = 1$ linear MMSE shadowing estimator
$\tilde{v}(\mathbf{q}) = \frac{\alpha}{\alpha + \sigma^2}\exp(-d_{\min}/\beta) v_{\mathbf{q}_1}$. -/
noncomputable def estShadowingK1 (alpha beta sigmaSq d_min v_q1 : ℝ) : ℝ :=
  (alpha / (alpha + sigmaSq)) * Real.exp (-d_min / beta) * v_q1

/-- The printed $k = 1$ shadowing estimator display in Section III-B, which substitutes
$\mathbf{R}_Q = 1$ instead of $\mathbf{R}_Q = [\alpha]$ and has denominator $1 + \sigma^2$. -/
noncomputable def estShadowingK1Printed (alpha beta sigmaSq d_min v_q1 : ℝ) : ℝ :=
  (alpha / (1 + sigmaSq)) * Real.exp (-d_min / beta) * v_q1

@[grind =]
theorem estShadowingK1_def (alpha beta sigmaSq d_min v_q1 : ℝ) :
    estShadowingK1 alpha beta sigmaSq d_min v_q1 =
      (alpha / (alpha + sigmaSq)) * Real.exp (-d_min / beta) * v_q1 := rfl

@[grind =]
theorem estShadowingK1Printed_def (alpha beta sigmaSq d_min v_q1 : ℝ) :
    estShadowingK1Printed alpha beta sigmaSq d_min v_q1 =
      (alpha / (1 + sigmaSq)) * Real.exp (-d_min / beta) * v_q1 := rfl

/-- The general MMSE shadowing estimator for $k = 1$ coincides with `estShadowingK1`. -/
theorem estShadowing_fin_one_eq_estShadowingK1 (K_dB n_PL alpha beta sigmaSq : ℝ)
    (Q : Fin 1 → Location) (y_Q : Fin 1 → ℝ) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q =
      estShadowingK1 alpha beta sigmaSq ‖q - Q 0‖ (y_Q 0 - K_dB - n_PL * distDbVec Q 0) :=
  estShadowing_fin_one K_dB n_PL alpha beta sigmaSq Q y_Q q

/-- When $\alpha = 1$, `estShadowingK1Printed` agrees with `estShadowingK1`. -/
theorem estShadowingK1_eq_printed_of_alpha_eq_one {alpha : ℝ} (beta sigmaSq d_min v_q1 : ℝ)
    (hAlpha : alpha = 1) :
    estShadowingK1 alpha beta sigmaSq d_min v_q1 =
      estShadowingK1Printed alpha beta sigmaSq d_min v_q1 := by
  unfold estShadowingK1 estShadowingK1Printed; rw [hAlpha]

/-- When $\alpha = 1$, the general $k = 1$ MMSE shadowing estimator agrees with
`estShadowingK1Printed`. -/
theorem estShadowing_fin_one_eq_printed_of_alpha_eq_one (K_dB n_PL : ℝ) {alpha : ℝ}
    (beta sigmaSq : ℝ) (Q : Fin 1 → Location) (y_Q : Fin 1 → ℝ) (q : Location)
    (hAlpha : alpha = 1) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q =
      estShadowingK1Printed alpha beta sigmaSq ‖q - Q 0‖
        (y_Q 0 - K_dB - n_PL * distDbVec Q 0) := by
  rw [estShadowing_fin_one_eq_estShadowingK1,
    estShadowingK1_eq_printed_of_alpha_eq_one _ _ _ _ hAlpha]

/-- Whenever $\alpha \ne 0$, $\alpha \ne 1$, $\alpha + \sigma^2 \ne 0$, $1 + \sigma^2 \ne 0$, and
$v_{\mathbf{q}_1} \ne 0$, the true $k = 1$ MMSE shadowing estimator differs from the printed
formula with denominator $1 + \sigma^2$. -/
theorem estShadowingK1_ne_printed {alpha beta sigmaSq d_min v_q1 : ℝ}
    (hAlpha0 : alpha ≠ 0) (hAlpha1 : alpha ≠ 1) (hDenom1 : alpha + sigmaSq ≠ 0)
    (hDenom2 : 1 + sigmaSq ≠ 0) (hV : v_q1 ≠ 0) :
    estShadowingK1 alpha beta sigmaSq d_min v_q1 ≠
      estShadowingK1Printed alpha beta sigmaSq d_min v_q1 := by
  unfold estShadowingK1 estShadowingK1Printed
  intro hEq
  have hExp : Real.exp (-d_min / beta) ≠ 0 := (Real.exp_pos _).ne'
  have hDiv : alpha / (alpha + sigmaSq) = alpha / (1 + sigmaSq) :=
    mul_right_cancel₀ hExp (mul_right_cancel₀ hV hEq)
  have hDenomEq : alpha + sigmaSq = 1 + sigmaSq :=
    (mul_left_cancel₀ hAlpha0 ((div_eq_div_iff hDenom1 hDenom2).mp hDiv)).symm
  exact hAlpha1 (by linarith)

/-- Under the Section V benchmark parameters ($\alpha = 8, \beta = 30, \sigma^2 = 2$) at
$d_{\min} = 0$ and $v_{\mathbf{q}_1} = 1$, the true $k = 1$ estimator evaluates to $4 / 5$. -/
theorem benchmark_estShadowingK1_zero_one :
    estShadowingK1 benchmarkAlpha benchmarkBeta benchmarkSigmaSq 0 1 = 4 / 5 := by
  rw [estShadowingK1_def, benchmarkAlpha_eq, benchmarkBeta_eq, benchmarkSigmaSq_eq]; norm_num

/-- Under the Section V benchmark parameters ($\alpha = 8, \beta = 30, \sigma^2 = 2$) at
$d_{\min} = 0$ and $v_{\mathbf{q}_1} = 1$, the printed $k = 1$ display evaluates to $8 / 3$. -/
theorem benchmark_estShadowingK1Printed_zero_one :
    estShadowingK1Printed benchmarkAlpha benchmarkBeta benchmarkSigmaSq 0 1 = 8 / 3 := by
  rw [estShadowingK1Printed_def, benchmarkAlpha_eq, benchmarkBeta_eq, benchmarkSigmaSq_eq]; norm_num

/-- Concrete Section V benchmark counterexample showing that the true $k = 1$ MMSE shadowing
estimator ($4 / 5$) and the printed display ($8 / 3$) do not coincide when $\alpha = 8 \ne 1$. -/
theorem benchmark_estShadowingK1_ne_printed :
    estShadowingK1 benchmarkAlpha benchmarkBeta benchmarkSigmaSq 0 1 ≠
      estShadowingK1Printed benchmarkAlpha benchmarkBeta benchmarkSigmaSq 0 1 := by
  rw [benchmark_estShadowingK1_zero_one, benchmark_estShadowingK1Printed_zero_one]; norm_num

/-- Concrete Section V benchmark counterexample directly on `estShadowing` for $k = 1$ at target
location $\mathbf{q} = \mathbf{q}_1$ with unit path-loss residual. -/
theorem benchmark_estShadowing_fin_one_ne_printed (q : Location) :
    estShadowing benchmarkKdB benchmarkNPL benchmarkAlpha benchmarkBeta benchmarkSigmaSq
        (fun _ : Fin 1 ↦ q)
        (fun _ : Fin 1 ↦ benchmarkKdB + benchmarkNPL * distDbVec (fun _ : Fin 1 ↦ q) 0 + 1) q ≠
      estShadowingK1Printed benchmarkAlpha benchmarkBeta benchmarkSigmaSq
        ‖q - (fun _ : Fin 1 ↦ q) 0‖ 1 := by
  rw [estShadowing_fin_one_eq_estShadowingK1, sub_self, norm_zero]
  have hRes :
      benchmarkKdB + benchmarkNPL * distDbVec (fun _ : Fin 1 ↦ q) 0 + 1 -
          benchmarkKdB - benchmarkNPL * distDbVec (fun _ : Fin 1 ↦ q) 0 = 1 := by ring
  rw [hRes]; exact benchmark_estShadowingK1_ne_printed

/-- The single-nearest-neighbor ($k = 1$) analytical MMSE
$\xi_{\mathrm{dB}}(\mathbf{q})|_{(k=1)} = \alpha + \sigma^2 -
\frac{\alpha^2}{\alpha + \sigma^2} \exp(-2 d_{\min} / \beta)$. -/
noncomputable def mseK1 (alpha beta sigmaSq d_min : ℝ) : ℝ :=
  alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * Real.exp (-2 * d_min / beta)

@[grind =]
theorem mseK1_def (alpha beta sigmaSq d_min : ℝ) :
    mseK1 alpha beta sigmaSq d_min =
      alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * Real.exp (-2 * d_min / beta) := rfl

/-- For $k = 1$ (`Q : Fin 1 → Location`) with $\alpha + \sigma^2 \ne 0$, the general analytical
prediction MSE `predictionMSE alpha beta sigmaSq Q q` reduces to
`mseK1 alpha beta sigmaSq ‖q - Q 0‖`. -/
theorem predictionMSE_fin_one {alpha : ℝ} (beta : ℝ) {sigmaSq : ℝ}
    (Q : Fin 1 → Location) (q : Location) (hDenom : alpha + sigmaSq ≠ 0) :
    predictionMSE alpha beta sigmaSq Q q = mseK1 alpha beta sigmaSq ‖q - Q 0‖ := by
  rw [predictionMSE_eq_sub_dotProduct_mmseWeightVec]
  unfold dotProduct mseK1
  rw [Fin.sum_univ_one, corrVec_fin_one_zero, mmseWeightVec_fin_one_zero]
  set d := ‖q - Q 0‖
  have hExp : Real.exp (-d / beta) * Real.exp (-d / beta) = Real.exp (-2 * d / beta) := by
    rw [← Real.exp_add]; congr 1; ring
  apply mul_right_cancel₀ hDenom
  calc
    (alpha + sigmaSq - alpha * Real.exp (-d / beta) *
        (alpha / (alpha + sigmaSq) * Real.exp (-d / beta))) * (alpha + sigmaSq)
      = (alpha + sigmaSq) ^ 2 - alpha ^ 2 * (Real.exp (-d / beta) * Real.exp (-d / beta)) := by
        field_simp [hDenom]
    _ = (alpha + sigmaSq - alpha ^ 2 / (alpha + sigmaSq) * Real.exp (-2 * d / beta)) *
          (alpha + sigmaSq) := by
        rw [hExp]; field_simp [hDenom]

/-- At zero separation distance $d_{\min} = 0$ with $\alpha + \sigma^2 \ne 0$, the $k = 1$ MMSE
equals $\sigma^2 + \frac{\alpha \sigma^2}{\alpha + \sigma^2}$. -/
theorem mseK1_zero {alpha : ℝ} (beta : ℝ) {sigmaSq : ℝ} (hDenom : alpha + sigmaSq ≠ 0) :
    mseK1 alpha beta sigmaSq 0 = sigmaSq + (alpha * sigmaSq) / (alpha + sigmaSq) := by
  unfold mseK1
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [hDenom]; ring

/-- The $k = 1$ MMSE `mseK1` is monotonically nondecreasing in $d_{\min}$ whenever
$\alpha + \sigma^2 > 0$ and $\beta > 0$. -/
theorem mseK1_mono {alpha beta sigmaSq d₁ d₂ : ℝ} (hDenom : 0 < alpha + sigmaSq)
    (hbeta : 0 < beta) (hd : d₁ ≤ d₂) :
    mseK1 alpha beta sigmaSq d₁ ≤ mseK1 alpha beta sigmaSq d₂ := by
  unfold mseK1
  have hCoeff : 0 ≤ alpha ^ 2 / (alpha + sigmaSq) := div_nonneg (sq_nonneg alpha) hDenom.le
  have hExp : Real.exp (-2 * d₂ / beta) ≤ Real.exp (-2 * d₁ / beta) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hbeta.le)
  linarith [mul_le_mul_of_nonneg_left hExp hCoeff]

/-- For $d_{\min} \ge 0$, $\alpha > 0$, $\beta > 0$, and $\sigma^2 \ge 0$, the $k = 1$ MMSE
satisfies $\sigma^2 + \frac{\alpha \sigma^2}{\alpha + \sigma^2} \le \xi_{\mathrm{dB}} <
\alpha + \sigma^2$. -/
theorem mseK1_bounds {alpha beta sigmaSq d_min : ℝ} (hAlpha : 0 < alpha) (hbeta : 0 < beta)
    (hSigma : 0 ≤ sigmaSq) (hd : 0 ≤ d_min) :
    sigmaSq + (alpha * sigmaSq) / (alpha + sigmaSq) ≤ mseK1 alpha beta sigmaSq d_min ∧
      mseK1 alpha beta sigmaSq d_min < alpha + sigmaSq := by
  have hDenom : 0 < alpha + sigmaSq := by linarith
  refine ⟨?_, ?_⟩
  · rw [← mseK1_zero beta hDenom.ne']; exact mseK1_mono hDenom hbeta hd
  · unfold mseK1
    have hPos : 0 < (alpha ^ 2 / (alpha + sigmaSq)) * Real.exp (-2 * d_min / beta) :=
      mul_pos (div_pos (sq_pos_of_pos hAlpha) hDenom) (Real.exp_pos _)
    linarith

/-! ### Section 2: Homogeneous PPP Nearest-Neighbor Distance Distribution -/

/-- The probability density function $P_r(x) = 2\pi\lambda x \exp(-\pi\lambda x^2)$ of the nearest
measurement distance $d_{\min}$ under a two-dimensional homogeneous Poisson point process of
spatial density $\lambda$. -/
noncomputable def pppNearestDistPdf (lam x : ℝ) : ℝ :=
  2 * Real.pi * lam * x * Real.exp (-Real.pi * lam * x ^ 2)

/-- The cumulative distribution function $F_r(x) = 1 - \exp(-\pi\lambda x^2)$ of the nearest
measurement distance $d_{\min}$ under a two-dimensional homogeneous PPP of density $\lambda$. -/
noncomputable def pppNearestDistCdf (lam x : ℝ) : ℝ :=
  1 - Real.exp (-Real.pi * lam * x ^ 2)

@[grind =]
theorem pppNearestDistPdf_def (lam x : ℝ) :
    pppNearestDistPdf lam x = 2 * Real.pi * lam * x * Real.exp (-Real.pi * lam * x ^ 2) := rfl

@[grind =]
theorem pppNearestDistCdf_def (lam x : ℝ) :
    pppNearestDistCdf lam x = 1 - Real.exp (-Real.pi * lam * x ^ 2) := rfl

@[simp]
theorem pppNearestDistPdf_zero (lam : ℝ) : pppNearestDistPdf lam 0 = 0 := by
  simp [pppNearestDistPdf]

@[simp]
theorem pppNearestDistCdf_zero (lam : ℝ) : pppNearestDistCdf lam 0 = 0 := by
  simp [pppNearestDistCdf]

/-- The PPP nearest-neighbor distance density $P_r(x)$ is nonnegative for $\lambda, x \ge 0$. -/
theorem pppNearestDistPdf_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ pppNearestDistPdf lam x := by
  unfold pppNearestDistPdf; positivity

/-- The PPP nearest-neighbor distance density $P_r(x)$ is strictly positive for $\lambda, x > 0$. -/
theorem pppNearestDistPdf_pos {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    0 < pppNearestDistPdf lam x := by
  unfold pppNearestDistPdf; positivity

/-- For $\lambda \ge 0$, the PPP nearest-neighbor CDF satisfies $0 \le F_r(x) < 1$. -/
theorem pppNearestDistCdf_bounds {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ pppNearestDistCdf lam x ∧ pppNearestDistCdf lam x < 1 := by
  unfold pppNearestDistCdf
  have hExpLe : Real.exp (-Real.pi * lam * x ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hNonneg : 0 ≤ Real.pi * lam * x ^ 2 := by positivity
    linarith
  have hExpPos : 0 < Real.exp (-Real.pi * lam * x ^ 2) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- The derivative of the PPP nearest-neighbor distance CDF $F_r(x) = 1 - \exp(-\pi\lambda x^2)$ is
the PDF $P_r(x) = 2\pi\lambda x \exp(-\pi\lambda x^2)$. -/
theorem hasDerivAt_pppNearestDistCdf (lam x : ℝ) :
    HasDerivAt (pppNearestDistCdf lam) (pppNearestDistPdf lam x) x := by
  unfold pppNearestDistCdf pppNearestDistPdf
  have hInner : HasDerivAt (fun t : ℝ ↦ -Real.pi * lam * t ^ 2)
      (-Real.pi * lam * (2 * x)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-Real.pi * lam)) using 1; ring
  convert (hasDerivAt_const x (1 : ℝ)).sub hInner.exp using 1; ring

/-- The definite integral of $P_r(t)$ over $[0, x]$ equals the CDF $F_r(x)$. -/
theorem intervalIntegral_pppNearestDistPdf (lam x : ℝ) :
    (∫ t in (0 : ℝ)..x, pppNearestDistPdf lam t) = pppNearestDistCdf lam x := by
  have hCont : Continuous (pppNearestDistPdf lam) := by unfold pppNearestDistPdf; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_pppNearestDistCdf lam t) (hCont.intervalIntegrable 0 x),
    pppNearestDistCdf_zero, sub_zero]

/-- As $x \to \infty$, the PPP nearest-neighbor CDF $F_r(x)$ converges to $1$ for $\lambda > 0$. -/
theorem tendsto_pppNearestDistCdf_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (pppNearestDistCdf lam) atTop (𝓝 1) := by
  unfold pppNearestDistCdf
  have hpi_lam : -Real.pi * lam < 0 := by
    have : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
    linarith
  have hExp : Tendsto (fun x : ℝ ↦ Real.exp (-Real.pi * lam * x ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg hpi_lam)
  simpa using tendsto_const_nhds.sub hExp

/-- For $\lambda > 0$, the PPP nearest-neighbor distance PDF $P_r(x)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_Ioi_pppNearestDistPdf {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (pppNearestDistPdf lam) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_pppNearestDistCdf lam x)
    (fun _ hx ↦ pppNearestDistPdf_nonneg hlam.le (le_of_lt hx))
    (tendsto_pppNearestDistCdf_atTop hlam)

/-- For $\lambda > 0$, the PPP nearest-neighbor distance PDF $P_r(x)$ integrates to $1$ over
$(0, \infty)$. -/
theorem integral_Ioi_pppNearestDistPdf {lam : ℝ} (hlam : 0 < lam) :
    (∫ x in Set.Ioi (0 : ℝ), pppNearestDistPdf lam x) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_pppNearestDistCdf lam x)
    (fun _ hx ↦ pppNearestDistPdf_nonneg hlam.le (le_of_lt hx))
    (tendsto_pppNearestDistCdf_atTop hlam),
    pppNearestDistCdf_zero, sub_zero]

/-! ### Section 3: Gauss Error Function, Appendix A Derivation, and $k = 1$ Random CGM AMSE -/

/-- The Gauss error function $\Phi(x) = \frac{2}{\sqrt{\pi}} \int_0^x e^{-t^2}\,\mathrm{d}t$. -/
noncomputable def gaussErf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

@[grind =]
theorem gaussErf_def (x : ℝ) :
    gaussErf x = (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := rfl

@[simp]
theorem gaussErf_zero : gaussErf 0 = 0 := by simp [gaussErf]

/-- The Gauss error function $\Phi(x)$ has derivative $\Phi'(x) = \frac{2}{\sqrt{\pi}} e^{-x^2}$. -/
theorem hasDerivAt_gaussErf (x : ℝ) :
    HasDerivAt gaussErf ((2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x := by
  unfold gaussErf
  have hCont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable 0 x)
    (hCont.stronglyMeasurableAtFilter volume (𝓝 x)) hCont.continuousAt).const_mul
      (2 / Real.sqrt Real.pi)

/-- For $x \ge 0$, the Gauss error function $\Phi(x)$ is nonnegative. -/
theorem gaussErf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussErf x := by
  unfold gaussErf
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hx (fun _ _ ↦ (Real.exp_pos _).le))

/-- For $x > 0$, the Gauss error function $\Phi(x)$ is strictly positive. -/
theorem gaussErf_pos {x : ℝ} (hx : 0 < x) : 0 < gaussErf x := by
  unfold gaussErf
  have hCont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  exact mul_pos (by positivity)
    (intervalIntegral.intervalIntegral_pos_of_pos (hCont.intervalIntegrable 0 x)
      (fun _ ↦ Real.exp_pos _) hx)

/-- The half-line standard Gaussian integral equals $\frac{\sqrt{\pi}}{2}$. -/
theorem integral_Ioi_zero_exp_neg_sq :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simpa only [neg_one_mul, div_one] using h

/-- Complementary error function tail-integral identity:
$1 - \Phi(x) = \frac{2}{\sqrt{\pi}} \int_x^\infty e^{-t^2}\,\mathrm{d}t$. -/
theorem one_sub_gaussErf_eq_integral_Ioi (x : ℝ) :
    1 - gaussErf x = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by
  have hInt : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  have hSplit :
      (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) + (∫ t in Set.Ioi x, Real.exp (-t ^ 2)) =
        Real.sqrt Real.pi / 2 := by
    rw [intervalIntegral.integral_interval_add_Ioi hInt.integrableOn hInt.integrableOn,
      integral_Ioi_zero_exp_neg_sq]
  have hSqrtPi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold gaussErf
  calc
    1 - (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)
      = (2 / Real.sqrt Real.pi) *
          (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) := by
        field_simp [hSqrtPi]
    _ = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by
        congr 1; linarith

/-- Tail Gaussian integral on $(x, \infty)$ in terms of $1 - \Phi(x)$. -/
theorem integral_Ioi_exp_neg_sq (x : ℝ) :
    (∫ t in Set.Ioi x, Real.exp (-t ^ 2)) = (Real.sqrt Real.pi / 2) * (1 - gaussErf x) := by
  have hSqrtPi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [one_sub_gaussErf_eq_integral_Ioi]; field_simp [hSqrtPi]

/-- The Gaussian tail integral $\int_x^\infty e^{-t^2}\,\mathrm{d}t$ is strictly positive. -/
theorem integral_Ioi_exp_neg_sq_pos (x : ℝ) :
    0 < ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by
  have hInt : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
  have hSplit :
      (∫ t in x..(x + 1), Real.exp (-t ^ 2)) + (∫ t in Set.Ioi (x + 1), Real.exp (-t ^ 2)) =
        ∫ t in Set.Ioi x, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_interval_add_Ioi hInt.integrableOn hInt.integrableOn
  have h1 : 0 < ∫ t in x..(x + 1), Real.exp (-t ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos hInt.intervalIntegrable
      (fun _ ↦ Real.exp_pos _) (by linarith)
  have h2 : 0 ≤ ∫ t in Set.Ioi (x + 1), Real.exp (-t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ (Real.exp_pos _).le)
  linarith

/-- The complementary error function $1 - \Phi(x)$ is strictly positive for all
$x \in \mathbb{R}$. -/
theorem one_sub_gaussErf_pos (x : ℝ) : 0 < 1 - gaussErf x := by
  rw [one_sub_gaussErf_eq_integral_Ioi]
  exact mul_pos (by positivity) (integral_Ioi_exp_neg_sq_pos x)

/-- The Gauss error function satisfies $\Phi(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem gaussErf_lt_one (x : ℝ) : gaussErf x < 1 :=
  sub_pos.mp (one_sub_gaussErf_pos x)

/-- Closed-form random CGM spatial correlation factor $\zeta_r(\lambda, \beta)$ from Section III-B:
$\zeta_r(\lambda) = 1 - \frac{1}{\beta \sqrt{\lambda}} \exp(\frac{1}{\pi \lambda \beta^2})
(1 - \Phi(\frac{1}{\beta \sqrt{\pi \lambda}}))$. -/
noncomputable def zetaRandom (lam beta : ℝ) : ℝ :=
  1 - (1 / (beta * Real.sqrt lam)) * Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
    (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam))))

/-- Integral definition of the random CGM correlation factor $\zeta_r(\lambda, \beta)$:
$\zeta_r(\lambda) = \int_0^\infty \exp(-2x/\beta) P_r(x)\,\mathrm{d}x$. -/
noncomputable def zetaRandomIntegral (lam beta : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * x / beta) * pppNearestDistPdf lam x

/-- The auxiliary integral $\Xi(\lambda)$ from Appendix A:
$\Xi(\lambda) = \int_0^\infty x \exp(-\pi \lambda x^2 - 2x/\beta)\,\mathrm{d}x$. -/
noncomputable def xiRandomIntegral (lam beta : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta)

@[grind =]
theorem zetaRandom_def (lam beta : ℝ) :
    zetaRandom lam beta =
      1 - (1 / (beta * Real.sqrt lam)) * Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
        (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam)))) := rfl

@[grind =]
theorem zetaRandomIntegral_def (lam beta : ℝ) :
    zetaRandomIntegral lam beta =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * x / beta) * pppNearestDistPdf lam x := rfl

@[grind =]
theorem xiRandomIntegral_def (lam beta : ℝ) :
    xiRandomIntegral lam beta =
      ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta) := rfl

/-- Pointwise factorization of the integrand of `zetaRandomIntegral` into $2\pi\lambda$ times the
integrand of `xiRandomIntegral`. -/
theorem exp_mul_pppNearestDistPdf_eq (lam beta x : ℝ) :
    Real.exp (-2 * x / beta) * pppNearestDistPdf lam x =
      (2 * Real.pi * lam) * (x * Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta)) := by
  unfold pppNearestDistPdf
  have hExp :
      Real.exp (-2 * x / beta) * Real.exp (-Real.pi * lam * x ^ 2) =
        Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-2 * x / beta) * (2 * Real.pi * lam * x * Real.exp (-Real.pi * lam * x ^ 2))
      = (2 * Real.pi * lam) *
          (x * (Real.exp (-2 * x / beta) * Real.exp (-Real.pi * lam * x ^ 2))) := by ring
    _ = (2 * Real.pi * lam) * (x * Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta)) := by
      rw [hExp]

/-- The integral representation `zetaRandomIntegral` factors as $2\pi\lambda$ times the Appendix A
integral `xiRandomIntegral`. -/
theorem zetaRandomIntegral_eq_mul_xiRandomIntegral (lam beta : ℝ) :
    zetaRandomIntegral lam beta = 2 * Real.pi * lam * xiRandomIntegral lam beta := by
  unfold zetaRandomIntegral xiRandomIntegral
  simp_rw [exp_mul_pppNearestDistPdf_eq]
  exact MeasureTheory.integral_const_mul (2 * Real.pi * lam) _

/-- Completion of the square in the exponent of Appendix A: for $\lambda \ne 0$ and $\beta \ne 0$,
$-\pi \lambda x^2 - 2x/\beta =
-\pi \lambda (x + \frac{1}{\pi \lambda \beta})^2 + \frac{1}{\pi \lambda \beta^2}$. -/
theorem complete_square_exponent {lam beta : ℝ} (hlam : lam ≠ 0) (hbeta : beta ≠ 0) (x : ℝ) :
    -Real.pi * lam * x ^ 2 - 2 * x / beta =
      -Real.pi * lam * (x + 1 / (Real.pi * lam * beta)) ^ 2 +
        1 / (Real.pi * lam * beta ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hlam, hbeta]; ring

private theorem integral_Ioi_comp_add_right (f : ℝ → ℝ) (a d : ℝ) :
    (∫ x in Set.Ioi a, f (x + d)) = ∫ u in Set.Ioi (a + d), f u := by
  have hEmb : MeasurableEmbedding fun x : ℝ ↦ x + d :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hPre : (fun x : ℝ ↦ x + d) ⁻¹' Set.Ioi (a + d) = Set.Ioi a := by
    ext x; simp [Set.mem_Ioi]
  calc
    (∫ x in Set.Ioi a, f (x + d))
      = ∫ x in (fun x : ℝ ↦ x + d) ⁻¹' Set.Ioi (a + d), f (x + d) := by rw [hPre]
    _ = ∫ u in Set.Ioi (a + d), f u ∂Measure.map (fun x : ℝ ↦ x + d) volume := by
      rw [← hEmb.setIntegral_map]
    _ = ∫ u in Set.Ioi (a + d), f u := by rw [map_add_right_eq_self]

private theorem integrableOn_Ioi_comp_add_right_iff (f : ℝ → ℝ) (a d : ℝ) :
    IntegrableOn (fun x ↦ f (x + d)) (Set.Ioi a) ↔ IntegrableOn f (Set.Ioi (a + d)) := by
  have hEmb : MeasurableEmbedding fun x : ℝ ↦ x + d :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hPre : (fun x : ℝ ↦ x + d) ⁻¹' Set.Ioi (a + d) = Set.Ioi a := by
    ext x; simp [Set.mem_Ioi]
  change IntegrableOn (f ∘ fun x : ℝ ↦ x + d) (Set.Ioi a) ↔ IntegrableOn f (Set.Ioi (a + d))
  rw [← hPre, ← hEmb.integrableOn_map_iff, map_add_right_eq_self]

/-- First Gaussian tail integral identity used in Appendix A: for $b > 0$ and $c \in \mathbb{R}$,
$\int_c^\infty u e^{-b u^2}\,\mathrm{d}u = \frac{1}{2b} e^{-b c^2}$. -/
theorem integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ u in Set.Ioi c, u * Real.exp (-b * u ^ 2)) = (1 / (2 * b)) * Real.exp (-b * c ^ 2) := by
  let F : ℝ → ℝ := fun u ↦ -(1 / (2 * b)) * Real.exp (-b * u ^ 2)
  have hb0 : b ≠ 0 := hb.ne'
  have hDeriv : ∀ u : ℝ, HasDerivAt F (u * Real.exp (-b * u ^ 2)) u := by
    intro u
    have hInner : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-b * (2 * u)) u := by
      convert (hasDerivAt_pow 2 u).const_mul (-b) using 1; ring
    convert hInner.exp.const_mul (-(1 / (2 * b))) using 1
    field_simp [hb0]
  have hInt : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) (Set.Ioi c) :=
    (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hTendsto : Tendsto F atTop (𝓝 0) := by
    have hExp : Tendsto (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hb))
    simpa [F] using hExp.const_mul (-(1 / (2 * b)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hDeriv u) hInt hTendsto]
  simp [F]

/-- Second Gaussian tail integral identity used in Appendix A: for $\lambda > 0$ and
$c \in \mathbb{R}$,
$\int_c^\infty e^{-\pi \lambda u^2}\,\mathrm{d}u =
\frac{1}{2\sqrt{\lambda}} (1 - \Phi(\sqrt{\pi \lambda}\,c))$. -/
theorem integral_Ioi_exp_neg_pi_mul_sq {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    (∫ u in Set.Ioi c, Real.exp (-Real.pi * lam * u ^ 2)) =
      (1 / (2 * Real.sqrt lam)) * (1 - gaussErf (Real.sqrt (Real.pi * lam) * c)) := by
  set s := Real.sqrt (Real.pi * lam)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hlam)
  have hFun :
      (fun u : ℝ ↦ Real.exp (-Real.pi * lam * u ^ 2)) =
        fun u : ℝ ↦ Real.exp (-(s * u) ^ 2) := by
    ext u; congr 1
    have hs2 : s ^ 2 = Real.pi * lam := Real.sq_sqrt (mul_pos Real.pi_pos hlam).le
    calc
      -Real.pi * lam * u ^ 2 = -(s ^ 2 * u ^ 2) := by rw [hs2]; ring
      _ = -(s * u) ^ 2 := by ring
  rw [hFun, integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t ^ 2)) c hs, smul_eq_mul,
    integral_Ioi_exp_neg_sq (s * c)]
  have hs_split : s = Real.sqrt Real.pi * Real.sqrt lam := Real.sqrt_mul Real.pi_pos.le lam
  have hSqrtPi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hSqrtLam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [hs_split]; field_simp [hSqrtPi, hSqrtLam]

/-- Intermediate shifted-integral decomposition from Appendix A for $\lambda > 0$ and
$\beta > 0$. -/
theorem xiRandomIntegral_eq_shifted_diff {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    xiRandomIntegral lam beta =
      Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
        ((∫ u in Set.Ioi (1 / (Real.pi * lam * beta)), u * Real.exp (-Real.pi * lam * u ^ 2)) -
          (1 / (Real.pi * lam * beta)) *
            ∫ u in Set.Ioi (1 / (Real.pi * lam * beta)), Real.exp (-Real.pi * lam * u ^ 2)) := by
  unfold xiRandomIntegral
  set c := 1 / (Real.pi * lam * beta)
  have hFun :
      (fun x : ℝ ↦ x * Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta)) =
        fun x : ℝ ↦
          Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
            (((x + c) - c) * Real.exp (-Real.pi * lam * (x + c) ^ 2)) := by
    ext x
    rw [complete_square_exponent hlam.ne' hbeta.ne' x, Real.exp_add]
    change x * (Real.exp (-Real.pi * lam * (x + c) ^ 2) *
        Real.exp (1 / (Real.pi * lam * beta ^ 2))) =
      Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
        (((x + c) - c) * Real.exp (-Real.pi * lam * (x + c) ^ 2))
    ring
  rw [hFun, MeasureTheory.integral_const_mul]
  congr 1
  have hShift :=
    integral_Ioi_comp_add_right
      (fun u : ℝ ↦ (u - c) * Real.exp (-Real.pi * lam * u ^ 2)) 0 c
  rw [zero_add] at hShift
  rw [hShift]
  have hb : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hInt1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-Real.pi * lam * u ^ 2)) (Set.Ioi c) := by
    simpa only [neg_mul] using (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hInt2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.pi * lam * u ^ 2)) (Set.Ioi c) := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq hb).integrableOn
  have hSubFun :
      (fun u : ℝ ↦ (u - c) * Real.exp (-Real.pi * lam * u ^ 2)) =
        fun u : ℝ ↦
          u * Real.exp (-Real.pi * lam * u ^ 2) - c * Real.exp (-Real.pi * lam * u ^ 2) := by
    ext u; ring
  rw [hSubFun, integral_sub hInt1 (hInt2.const_mul c), MeasureTheory.integral_const_mul]

/-- Closed-form evaluation of the Appendix A integral $\Xi(\lambda)$: for $\lambda > 0$ and
$\beta > 0$, $\Xi(\lambda) = \frac{1}{2\pi\lambda} \zeta_r(\lambda, \beta)$. -/
theorem xiRandomIntegral_eq {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    xiRandomIntegral lam beta = (1 / (2 * Real.pi * lam)) * zetaRandom lam beta := by
  rw [xiRandomIntegral_eq_shifted_diff hlam hbeta]
  set c := 1 / (Real.pi * lam * beta)
  have hb : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hI1 :
      (∫ u in Set.Ioi c, u * Real.exp (-Real.pi * lam * u ^ 2)) =
        (1 / (2 * (Real.pi * lam))) * Real.exp (-(Real.pi * lam) * c ^ 2) := by
    simpa only [neg_mul] using integral_Ioi_mul_exp_neg_mul_sq hb c
  rw [hI1, integral_Ioi_exp_neg_pi_mul_sq hlam c]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hbeta0 : beta ≠ 0 := hbeta.ne'
  have hSqrtLam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hArg :
      Real.sqrt (Real.pi * lam) * c = 1 / (beta * Real.sqrt (Real.pi * lam)) := by
    have hSq : Real.sqrt (Real.pi * lam) * Real.sqrt (Real.pi * lam) = Real.pi * lam :=
      Real.mul_self_sqrt hb.le
    have hSqrtPiLam : Real.sqrt (Real.pi * lam) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    rw [eq_div_iff (mul_ne_zero hbeta0 hSqrtPiLam)]
    calc
      Real.sqrt (Real.pi * lam) * c * (beta * Real.sqrt (Real.pi * lam))
        = c * ((Real.sqrt (Real.pi * lam) * Real.sqrt (Real.pi * lam)) * beta) := by ring
      _ = (1 / (Real.pi * lam * beta)) * (Real.pi * lam * beta) := by rw [hSq]
      _ = 1 := one_div_mul_cancel (mul_ne_zero hb.ne' hbeta0)
  have hExpCancel :
      Real.exp (1 / (Real.pi * lam * beta ^ 2)) * Real.exp (-(Real.pi * lam) * c ^ 2) = 1 := by
    rw [← Real.exp_add]
    have hZero : 1 / (Real.pi * lam * beta ^ 2) + -(Real.pi * lam) * c ^ 2 = 0 := by
      dsimp [c]; field_simp [hpi, hlam0, hbeta0]; ring
    rw [hZero, Real.exp_zero]
  rw [hArg]
  unfold zetaRandom
  calc
    Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
        (1 / (2 * (Real.pi * lam)) * Real.exp (-(Real.pi * lam) * c ^ 2) -
          c * (1 / (2 * Real.sqrt lam) *
            (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam))))))
      = 1 / (2 * Real.pi * lam) *
          (Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
            Real.exp (-(Real.pi * lam) * c ^ 2)) -
        (c * (1 / (2 * Real.sqrt lam))) *
          Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
          (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam)))) := by ring
    _ = 1 / (2 * Real.pi * lam) *
          (1 - 1 / (beta * Real.sqrt lam) * Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
            (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam))))) := by
      rw [hExpCancel, mul_one]; dsimp [c]; field_simp [hpi, hlam0, hbeta0, hSqrtLam]

/-- Main Appendix A identity: for $\lambda > 0$ and $\beta > 0$, the integral definition
$\int_0^\infty e^{-2x/\beta} P_r(x)\,\mathrm{d}x$ equals the closed-form random CGM correlation
factor $\zeta_r(\lambda, \beta)$. -/
theorem zetaRandomIntegral_eq_zetaRandom {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    zetaRandomIntegral lam beta = zetaRandom lam beta := by
  rw [zetaRandomIntegral_eq_mul_xiRandomIntegral, xiRandomIntegral_eq hlam hbeta]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp [hpi, hlam0]

/-- The parenthesized display on the final line of Appendix A, where $(1 - \Phi(\cdot))$ is placed
outside the outer parentheses. -/
noncomputable def xiRandomAppendixPrinted (lam beta : ℝ) : ℝ :=
  (1 / (2 * Real.pi * lam)) *
    (1 - (1 / (beta * Real.sqrt lam)) * Real.exp (1 / (Real.pi * lam * beta ^ 2))) *
    (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam))))

@[grind =]
theorem xiRandomAppendixPrinted_def (lam beta : ℝ) :
    xiRandomAppendixPrinted lam beta =
      (1 / (2 * Real.pi * lam)) *
        (1 - (1 / (beta * Real.sqrt lam)) * Real.exp (1 / (Real.pi * lam * beta ^ 2))) *
        (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam)))) := rfl

/-- Exact algebraic difference between the true integral $\Xi(\lambda)$ and the parenthesization
`xiRandomAppendixPrinted` on the final line of Appendix A. -/
theorem xiRandomIntegral_sub_xiRandomAppendixPrinted {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) :
    xiRandomIntegral lam beta - xiRandomAppendixPrinted lam beta =
      (1 / (2 * Real.pi * lam)) * gaussErf (1 / (beta * Real.sqrt (Real.pi * lam))) := by
  rw [xiRandomIntegral_eq hlam hbeta]
  unfold zetaRandom xiRandomAppendixPrinted; ring

/-- For all $\lambda > 0$ and $\beta > 0$, the Appendix A parenthesization
`xiRandomAppendixPrinted` is strictly smaller than the true integral $\Xi(\lambda)$. -/
theorem xiRandomAppendixPrinted_lt_xiRandomIntegral {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) :
    xiRandomAppendixPrinted lam beta < xiRandomIntegral lam beta := by
  rw [← sub_pos, xiRandomIntegral_sub_xiRandomAppendixPrinted hlam hbeta]
  have hArgPos : 0 < 1 / (beta * Real.sqrt (Real.pi * lam)) := by positivity
  exact mul_pos (by positivity) (gaussErf_pos hArgPos)

theorem xiRandomAppendixPrinted_ne_xiRandomIntegral {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) :
    xiRandomAppendixPrinted lam beta ≠ xiRandomIntegral lam beta :=
  (xiRandomAppendixPrinted_lt_xiRandomIntegral hlam hbeta).ne

/-- For $\lambda > 0$ and $\beta > 0$, the integrand $e^{-2x/\beta} P_r(x)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_Ioi_exp_mul_pppNearestDistPdf {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) (Set.Ioi 0) := by
  simp_rw [exp_mul_pppNearestDistPdf_eq]
  refine Integrable.const_mul ?_ (2 * Real.pi * lam)
  set c := 1 / (Real.pi * lam * beta)
  have hFun :
      (fun x : ℝ ↦ x * Real.exp (-Real.pi * lam * x ^ 2 - 2 * x / beta)) =
        fun x : ℝ ↦
          Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
            (((x + c) - c) * Real.exp (-Real.pi * lam * (x + c) ^ 2)) := by
    ext x
    rw [complete_square_exponent hlam.ne' hbeta.ne' x, Real.exp_add]
    change x * (Real.exp (-Real.pi * lam * (x + c) ^ 2) *
        Real.exp (1 / (Real.pi * lam * beta ^ 2))) =
      Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
        (((x + c) - c) * Real.exp (-Real.pi * lam * (x + c) ^ 2))
    ring
  rw [hFun]
  refine Integrable.const_mul ?_ _
  rw [← IntegrableOn,
    integrableOn_Ioi_comp_add_right_iff
      (fun u : ℝ ↦ (u - c) * Real.exp (-Real.pi * lam * u ^ 2)) 0 c,
    zero_add]
  have hb : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hInt1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-Real.pi * lam * u ^ 2)) (Set.Ioi c) := by
    simpa only [neg_mul] using (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hInt2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.pi * lam * u ^ 2)) (Set.Ioi c) := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq hb).integrableOn
  have hSubFun :
      (fun u : ℝ ↦ (u - c) * Real.exp (-Real.pi * lam * u ^ 2)) =
        fun u : ℝ ↦
          u * Real.exp (-Real.pi * lam * u ^ 2) - c * Real.exp (-Real.pi * lam * u ^ 2) := by
    ext u; ring
  rw [hSubFun]
  exact hInt1.sub (hInt2.const_mul c)

/-- For $\lambda > 0$ and $\beta > 0$, the random CGM correlation factor $\zeta_r(\lambda, \beta)$
is strictly positive. -/
theorem zetaRandom_pos {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    0 < zetaRandom lam beta := by
  rw [← zetaRandomIntegral_eq_zetaRandom hlam hbeta]
  unfold zetaRandomIntegral
  have hInt := integrableOn_Ioi_exp_mul_pppNearestDistPdf hlam hbeta
  have hInt1 :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) (Set.Ioi 1) :=
    hInt.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hSplit :
      (∫ x in (0 : ℝ)..1, Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) +
        (∫ x in Set.Ioi (1 : ℝ), Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * x / beta) * pppNearestDistPdf lam x :=
    intervalIntegral.integral_interval_add_Ioi hInt hInt1
  have hCont : Continuous (fun x : ℝ ↦ Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) := by
    unfold pppNearestDistPdf; fun_prop
  have hPos1 : 0 < ∫ x in (0 : ℝ)..1, Real.exp (-2 * x / beta) * pppNearestDistPdf lam x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hCont.intervalIntegrable 0 1)
      (fun x hx ↦ mul_pos (Real.exp_pos _) (pppNearestDistPdf_pos hlam hx.1)) zero_lt_one
  have hNonneg2 : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-2 * x / beta) * pppNearestDistPdf lam x :=
    setIntegral_nonneg measurableSet_Ioi fun _ hx ↦
      mul_nonneg (Real.exp_pos _).le (pppNearestDistPdf_nonneg hlam.le (by linarith [hx.out]))
  linarith

/-- For $\lambda > 0$ and $\beta > 0$, the random CGM correlation factor satisfies
$\zeta_r(\lambda, \beta) < 1$. -/
theorem zetaRandom_lt_one {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    zetaRandom lam beta < 1 := by
  unfold zetaRandom
  have hPos :
      0 < (1 / (beta * Real.sqrt lam)) * Real.exp (1 / (Real.pi * lam * beta ^ 2)) *
        (1 - gaussErf (1 / (beta * Real.sqrt (Real.pi * lam)))) :=
    mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (one_sub_gaussErf_pos _)
  linarith

/-- For $\lambda > 0$ and $\beta > 0$, $\zeta_r(\lambda, \beta) \in (0, 1)$. -/
theorem zetaRandom_mem_Ioo {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    zetaRandom lam beta ∈ Set.Ioo 0 1 :=
  ⟨zetaRandom_pos hlam hbeta, zetaRandom_lt_one hlam hbeta⟩

/-- Single-nearest-neighbor ($k = 1$) Random CGM average MSE from Section III-B:
$\mathrm{AMSE}_{r, k=1} = \alpha + \sigma^2 -
\frac{\alpha^2}{\alpha + \sigma^2}\zeta_r(\lambda)$. -/
noncomputable def amseRandomK1 (alpha beta sigmaSq lam : ℝ) : ℝ :=
  alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * zetaRandom lam beta

@[grind =]
theorem amseRandomK1_def (alpha beta sigmaSq lam : ℝ) :
    amseRandomK1 alpha beta sigmaSq lam =
      alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * zetaRandom lam beta := rfl

/-- Expectation of the $k = 1$ MMSE over the homogeneous PPP nearest-neighbor distance density
$P_r(x)$ equals `amseRandomK1`. -/
theorem integral_Ioi_mseK1_pppNearestDistPdf_eq_amseRandomK1
    (alpha : ℝ) {beta : ℝ} (sigmaSq : ℝ) {lam : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    (∫ x in Set.Ioi (0 : ℝ), mseK1 alpha beta sigmaSq x * pppNearestDistPdf lam x) =
      amseRandomK1 alpha beta sigmaSq lam := by
  have hFun :
      (fun x : ℝ ↦ mseK1 alpha beta sigmaSq x * pppNearestDistPdf lam x) =
        fun x : ℝ ↦
          (alpha + sigmaSq) * pppNearestDistPdf lam x -
            (alpha ^ 2 / (alpha + sigmaSq)) *
              (Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) := by
    ext x; unfold mseK1; ring
  have hIntPdf := integrableOn_Ioi_pppNearestDistPdf hlam
  have hIntExpPdf := integrableOn_Ioi_exp_mul_pppNearestDistPdf hlam hbeta
  rw [hFun,
    integral_sub (hIntPdf.const_mul (alpha + sigmaSq))
      (hIntExpPdf.const_mul (alpha ^ 2 / (alpha + sigmaSq))),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_pppNearestDistPdf hlam, mul_one,
    ← zetaRandomIntegral_def, zetaRandomIntegral_eq_zetaRandom hlam hbeta]
  rfl

/-- For $\alpha > 0$, $\beta > 0$, $\sigma^2 \ge 0$, and $\lambda > 0$, the $k = 1$ random CGM AMSE
lies strictly between $\sigma^2 + \frac{\alpha\sigma^2}{\alpha + \sigma^2}$ and
$\alpha + \sigma^2$. -/
theorem amseRandomK1_bounds {alpha beta sigmaSq lam : ℝ} (hAlpha : 0 < alpha)
    (hbeta : 0 < beta) (hSigma : 0 ≤ sigmaSq) (hlam : 0 < lam) :
    sigmaSq + (alpha * sigmaSq) / (alpha + sigmaSq) < amseRandomK1 alpha beta sigmaSq lam ∧
      amseRandomK1 alpha beta sigmaSq lam < alpha + sigmaSq := by
  have hDenom : 0 < alpha + sigmaSq := by linarith
  have hCoeff : 0 < alpha ^ 2 / (alpha + sigmaSq) := div_pos (sq_pos_of_pos hAlpha) hDenom
  have hZetaPos : 0 < zetaRandom lam beta := zetaRandom_pos hlam hbeta
  have hZetaLt : zetaRandom lam beta < 1 := zetaRandom_lt_one hlam hbeta
  unfold amseRandomK1
  refine ⟨?_, ?_⟩
  · have h1 :
        (alpha ^ 2 / (alpha + sigmaSq)) * zetaRandom lam beta <
          alpha ^ 2 / (alpha + sigmaSq) := by
      simpa using mul_lt_mul_of_pos_left hZetaLt hCoeff
    have hId :
        alpha + sigmaSq - alpha ^ 2 / (alpha + sigmaSq) =
          sigmaSq + (alpha * sigmaSq) / (alpha + sigmaSq) := by
      field_simp [hDenom.ne']; ring
    linarith
  · linarith [mul_pos hCoeff hZetaPos]

/-! ### Section 4: General-$k$ Asymptotic Covariance Inverse, Limiting MSE, and Approximate AMSE -/

/-- The $k \times k$ all-ones matrix $\mathbf{1}_{k \times k}$. -/
def onesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- The $k$-dimensional all-ones column vector $\mathbf{1}_{k \times 1}$. -/
def onesVec (k : ℕ) : Fin k → ℝ :=
  fun _ ↦ 1

@[simp, grind =]
theorem onesMatrix_apply (k : ℕ) (i j : Fin k) : onesMatrix k i j = 1 := rfl

@[simp, grind =]
theorem onesVec_apply (k : ℕ) (i : Fin k) : onesVec k i = 1 := rfl

/-- The all-ones matrix $\mathbf{1}_{k \times k}$ is symmetric. -/
theorem onesMatrix_isSymm (k : ℕ) : (onesMatrix k).IsSymm := by
  ext i j; rfl

@[simp]
theorem onesMatrix_transpose (k : ℕ) : (onesMatrix k)ᵀ = onesMatrix k :=
  onesMatrix_isSymm k

/-- Squaring the $k \times k$ all-ones matrix yields
$\mathbf{1}_{k \times k}^2 = k \mathbf{1}_{k \times k}$. -/
@[simp]
theorem onesMatrix_mul_onesMatrix (k : ℕ) :
    onesMatrix k * onesMatrix k = (k : ℝ) • onesMatrix k := by
  ext i j; simp [Matrix.mul_apply]

/-- Multiplying the all-ones matrix by the all-ones vector yields
$\mathbf{1}_{k \times k} \mathbf{1}_{k \times 1} = k \mathbf{1}_{k \times 1}$. -/
@[simp]
theorem onesMatrix_mulVec_onesVec (k : ℕ) :
    onesMatrix k *ᵥ onesVec k = (k : ℝ) • onesVec k := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- The dot product of the $k$-dimensional all-ones vector with itself is $k$. -/
@[simp]
theorem onesVec_dotProduct_onesVec (k : ℕ) :
    onesVec k ⬝ᵥ onesVec k = (k : ℝ) := by
  simp [dotProduct]

/-- The asymptotic rank-one-plus-identity observation covariance matrix
$\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$. -/
def limitObsCovMatrix (k : ℕ) (alpha sigmaSq : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  alpha • onesMatrix k + sigmaSq • (1 : Matrix (Fin k) (Fin k) ℝ)

/-- The exact Sherman-Morrison inverse of
$\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$:
$\frac{1}{\sigma^2} \mathbf{I}_{k \times k} -
\frac{\alpha}{\sigma^2 (k\alpha + \sigma^2)} \mathbf{1}_{k \times k}$. -/
noncomputable def limitObsCovInv (k : ℕ) (alpha sigmaSq : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / sigmaSq) • (1 : Matrix (Fin k) (Fin k) ℝ) -
    (alpha / (sigmaSq * ((k : ℝ) * alpha + sigmaSq))) • onesMatrix k

/-- The printed matrix expression in Section III-B, which has a plus sign instead of a minus sign
before the rank-one term $\frac{\alpha}{\sigma^2(k\alpha + \sigma^2)} \mathbf{1}_{k \times k}$. -/
noncomputable def limitObsCovInvPrinted (k : ℕ) (alpha sigmaSq : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / sigmaSq) • (1 : Matrix (Fin k) (Fin k) ℝ) +
    (alpha / (sigmaSq * ((k : ℝ) * alpha + sigmaSq))) • onesMatrix k

@[grind =]
theorem limitObsCovMatrix_def (k : ℕ) (alpha sigmaSq : ℝ) :
    limitObsCovMatrix k alpha sigmaSq =
      alpha • onesMatrix k + sigmaSq • (1 : Matrix (Fin k) (Fin k) ℝ) := rfl

@[grind =]
theorem limitObsCovInv_def (k : ℕ) (alpha sigmaSq : ℝ) :
    limitObsCovInv k alpha sigmaSq =
      (1 / sigmaSq) • (1 : Matrix (Fin k) (Fin k) ℝ) -
        (alpha / (sigmaSq * ((k : ℝ) * alpha + sigmaSq))) • onesMatrix k := rfl

@[grind =]
theorem limitObsCovInvPrinted_def (k : ℕ) (alpha sigmaSq : ℝ) :
    limitObsCovInvPrinted k alpha sigmaSq =
      (1 / sigmaSq) • (1 : Matrix (Fin k) (Fin k) ℝ) +
        (alpha / (sigmaSq * ((k : ℝ) * alpha + sigmaSq))) • onesMatrix k := rfl

/-- Right-inverse verification for `limitObsCovInv` when $\sigma^2 \ne 0$ and
$k\alpha + \sigma^2 \ne 0$. -/
theorem limitObsCovMatrix_mul_limitObsCovInv {k : ℕ} {alpha sigmaSq : ℝ}
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    limitObsCovMatrix k alpha sigmaSq * limitObsCovInv k alpha sigmaSq = 1 := by
  have hDenom' : alpha * (k : ℝ) + sigmaSq ≠ 0 := by rwa [mul_comm]
  unfold limitObsCovMatrix limitObsCovInv
  rw [add_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul,
    onesMatrix_mul_onesMatrix, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  field_simp [hSigma, hDenom, hDenom']; ring

/-- Left-inverse verification for `limitObsCovInv` when $\sigma^2 \ne 0$ and
$k\alpha + \sigma^2 \ne 0$. -/
theorem limitObsCovInv_mul_limitObsCovMatrix {k : ℕ} {alpha sigmaSq : ℝ}
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    limitObsCovInv k alpha sigmaSq * limitObsCovMatrix k alpha sigmaSq = 1 := by
  have hDenom' : alpha * (k : ℝ) + sigmaSq ≠ 0 := by rwa [mul_comm]
  unfold limitObsCovMatrix limitObsCovInv
  rw [sub_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul,
    onesMatrix_mul_onesMatrix, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  field_simp [hSigma, hDenom, hDenom']; ring

/-- The nonsingular matrix inverse of
$\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$ equals `limitObsCovInv` whenever
$\sigma^2 \ne 0$ and $k\alpha + \sigma^2 \ne 0$. -/
theorem inv_limitObsCovMatrix {k : ℕ} {alpha sigmaSq : ℝ}
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    (limitObsCovMatrix k alpha sigmaSq)⁻¹ = limitObsCovInv k alpha sigmaSq :=
  Matrix.inv_eq_right_inv (limitObsCovMatrix_mul_limitObsCovInv hSigma hDenom)

/-- Multiplying $\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$ by the printed
plus-sign matrix `limitObsCovInvPrinted` leaves a residual rank-one term
$\frac{2\alpha}{\sigma^2} \mathbf{1}_{k \times k}$. -/
theorem limitObsCovMatrix_mul_limitObsCovInvPrinted {k : ℕ} {alpha sigmaSq : ℝ}
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    limitObsCovMatrix k alpha sigmaSq * limitObsCovInvPrinted k alpha sigmaSq =
      (1 : Matrix (Fin k) (Fin k) ℝ) + ((2 * alpha) / sigmaSq) • onesMatrix k := by
  have hDenom' : alpha * (k : ℝ) + sigmaSq ≠ 0 := by rwa [mul_comm]
  unfold limitObsCovMatrix limitObsCovInvPrinted
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul,
    onesMatrix_mul_onesMatrix, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  field_simp [hSigma, hDenom, hDenom']; ring

/-- For every $k \ge 1$ and $\alpha \ne 0$, $\sigma^2 \ne 0$, $k\alpha + \sigma^2 \ne 0$, the
printed plus-sign matrix `limitObsCovInvPrinted` is not the inverse of
$\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$. -/
theorem limitObsCovMatrix_mul_limitObsCovInvPrinted_ne_one {k : ℕ} {alpha sigmaSq : ℝ}
    (hk : 0 < k) (hAlpha : alpha ≠ 0) (hSigma : sigmaSq ≠ 0)
    (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    limitObsCovMatrix k alpha sigmaSq * limitObsCovInvPrinted k alpha sigmaSq ≠ 1 := by
  rw [limitObsCovMatrix_mul_limitObsCovInvPrinted hSigma hDenom]
  intro hEq
  let i0 : Fin k := ⟨0, hk⟩
  have hEntry := congr_fun (congr_fun hEq i0) i0
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one,
    add_eq_left, div_eq_zero_iff] at hEntry
  rcases hEntry with h2a | hS
  · exact hAlpha (by linarith)
  · exact hSigma hS

/-- Concrete Section V benchmark counterexample ($\alpha = 8, \sigma^2 = 2, k = 1$): the printed
plus-sign matrix `limitObsCovInvPrinted` does not invert `limitObsCovMatrix`. -/
theorem benchmark_limitObsCovMatrix_mul_limitObsCovInvPrinted_ne_one :
    limitObsCovMatrix 1 benchmarkAlpha benchmarkSigmaSq *
      limitObsCovInvPrinted 1 benchmarkAlpha benchmarkSigmaSq ≠ 1 := by
  refine limitObsCovMatrix_mul_limitObsCovInvPrinted_ne_one zero_lt_one ?_ ?_ ?_
  · rw [benchmarkAlpha_eq]; norm_num
  · rw [benchmarkSigmaSq_eq]; norm_num
  · rw [benchmarkAlpha_eq, benchmarkSigmaSq_eq]; norm_num

/-- Action of `limitObsCovInv` on the all-ones vector $\mathbf{1}_{k \times 1}$. -/
theorem limitObsCovInv_mulVec_onesVec {k : ℕ} {alpha sigmaSq : ℝ}
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    limitObsCovInv k alpha sigmaSq *ᵥ onesVec k =
      (1 / ((k : ℝ) * alpha + sigmaSq)) • onesVec k := by
  have hDenom' : alpha * (k : ℝ) + sigmaSq ≠ 0 := by rwa [mul_comm]
  unfold limitObsCovInv
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    onesMatrix_mulVec_onesVec, smul_smul, ← sub_smul]
  congr 1; field_simp [hSigma, hDenom, hDenom']; ring

/-- Quadratic form of $c \mathbf{1}_{k \times 1}$ with `limitObsCovInv`. -/
theorem quadForm_limitObsCovInv_smul_onesVec {k : ℕ} {alpha sigmaSq : ℝ} (c : ℝ)
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    (c • onesVec k) ⬝ᵥ (limitObsCovInv k alpha sigmaSq *ᵥ (c • onesVec k)) =
      ((k : ℝ) * c ^ 2) / ((k : ℝ) * alpha + sigmaSq) := by
  rw [Matrix.mulVec_smul, limitObsCovInv_mulVec_onesVec hSigma hDenom, smul_smul,
    smul_dotProduct, dotProduct_smul, onesVec_dotProduct_onesVec, smul_eq_mul, smul_eq_mul]
  ring

/-- Specializing `quadForm_limitObsCovInv_smul_onesVec` to $c = \alpha$:
$(\alpha \mathbf{1}_{k \times 1})^T
(\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k})^{-1}
(\alpha \mathbf{1}_{k \times 1}) = \frac{k \alpha^2}{k\alpha + \sigma^2}$. -/
theorem limit_quadForm_onesVec {k : ℕ} {alpha sigmaSq : ℝ}
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    (alpha • onesVec k) ⬝ᵥ (limitObsCovInv k alpha sigmaSq *ᵥ (alpha • onesVec k)) =
      ((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq) :=
  quadForm_limitObsCovInv_smul_onesVec alpha hSigma hDenom

/-- The general-$k$ limiting MSE as $\lambda \to \infty$ or $\beta \to \infty$:
$\alpha + \sigma^2 - \frac{k \alpha^2}{k\alpha + \sigma^2}$. -/
noncomputable def limitMSE (alpha sigmaSq : ℝ) (k : ℕ) : ℝ :=
  alpha + sigmaSq - ((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq)

@[grind =]
theorem limitMSE_def (alpha sigmaSq : ℝ) (k : ℕ) :
    limitMSE alpha sigmaSq k =
      alpha + sigmaSq - ((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq) := rfl

@[simp]
theorem limitMSE_zero (alpha sigmaSq : ℝ) :
    limitMSE alpha sigmaSq 0 = alpha + sigmaSq := by simp [limitMSE]

@[simp]
theorem limitMSE_one (alpha sigmaSq : ℝ) :
    limitMSE alpha sigmaSq 1 = alpha + sigmaSq - alpha ^ 2 / (alpha + sigmaSq) := by
  simp [limitMSE]

/-- Algebraic simplification of `limitMSE`: whenever $k\alpha + \sigma^2 \ne 0$,
$\alpha + \sigma^2 - \frac{k\alpha^2}{k\alpha + \sigma^2} =
\sigma^2 + \frac{\alpha \sigma^2}{k\alpha + \sigma^2}$. -/
theorem limitMSE_eq_sigmaSq_add (alpha sigmaSq : ℝ) (k : ℕ)
    (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    limitMSE alpha sigmaSq k = sigmaSq + (alpha * sigmaSq) / ((k : ℝ) * alpha + sigmaSq) := by
  have hDenom' : alpha * (k : ℝ) + sigmaSq ≠ 0 := by rwa [mul_comm]
  unfold limitMSE; field_simp [hDenom, hDenom']; ring

/-- When all $k$ sample locations coincide with $\mathbf{q}$, the target-to-sample correlation
vector $\phi_Q(\mathbf{q})$ equals $\alpha \mathbf{1}_{k \times 1}$. -/
@[simp]
theorem corrVec_of_coincident {k : ℕ} (alpha beta : ℝ) (q : Location) :
    corrVec alpha beta (fun _ : Fin k ↦ q) q = alpha • onesVec k := by
  ext i; simp [corrVec_apply, onesVec]

/-- When all $k$ sample locations coincide at a common point, the sample correlation matrix
$\mathbf{R}_Q$ equals $\alpha \mathbf{1}_{k \times k}$. -/
theorem corrMatrix_of_coincident {k : ℕ} (alpha beta : ℝ) {Q : Fin k → Location} {q : Location}
    (hQ : ∀ i, Q i = q) :
    corrMatrix alpha beta Q = alpha • onesMatrix k := by
  ext i j; simp [corrMatrix_apply, hQ i, hQ j, onesMatrix]

/-- When all $k$ sample locations coincide at a common point, the observation covariance matrix
$\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ equals `limitObsCovMatrix k alpha sigmaSq`. -/
theorem obsCovMatrix_of_coincident {k : ℕ} (alpha beta sigmaSq : ℝ) {Q : Fin k → Location}
    {q : Location} (hQ : ∀ i, Q i = q) :
    obsCovMatrix alpha beta sigmaSq Q = limitObsCovMatrix k alpha sigmaSq := by
  rw [obsCovMatrix_def, limitObsCovMatrix_def, corrMatrix_of_coincident alpha beta hQ]

/-- When all $k$ sample locations coincide with the target location $\mathbf{q}$ (the zero-distance
limit $\lambda \to \infty$), `predictionMSE` equals `limitMSE alpha sigmaSq k`. -/
theorem predictionMSE_of_coincident {k : ℕ} {alpha : ℝ} (beta : ℝ) {sigmaSq : ℝ} (q : Location)
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    predictionMSE alpha beta sigmaSq (fun _ : Fin k ↦ q) q = limitMSE alpha sigmaSq k := by
  rw [predictionMSE_def, limitMSE_def, corrVec_of_coincident,
    obsCovMatrix_of_coincident alpha beta sigmaSq (fun _ ↦ rfl),
    inv_limitObsCovMatrix hSigma hDenom, limit_quadForm_onesVec hSigma hDenom]

/-- As $\beta \to \infty$, the Gudmundson shadowing correlation
$\varepsilon(h) = \alpha\exp(-h/\beta)$ converges to $\alpha$ for any fixed separation $h$. -/
theorem tendsto_shadowingCorr_beta_atTop (alpha h : ℝ) :
    Tendsto (fun beta : ℝ ↦ shadowingCorr alpha beta h) atTop (𝓝 alpha) := by
  simp_rw [shadowingCorr_def]
  have hDiv : Tendsto (fun beta : ℝ ↦ -h / beta) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hExp : Tendsto (fun beta : ℝ ↦ Real.exp (-h / beta)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp hDiv
  simpa only [mul_one] using hExp.const_mul alpha

/-- As $k \to \infty$, the limiting MSE converges to the irreducible multipath fading variance
$\sigma^2$ whenever $\alpha > 0$ and $\sigma^2 \ge 0$. -/
theorem tendsto_limitMSE_atTop {alpha sigmaSq : ℝ} (hAlpha : 0 < alpha) (hSigma : 0 ≤ sigmaSq) :
    Tendsto (fun k : ℕ ↦ limitMSE alpha sigmaSq k) atTop (𝓝 sigmaSq) := by
  have hDenom : Tendsto (fun k : ℕ ↦ (k : ℝ) * alpha + sigmaSq) atTop atTop :=
    (Tendsto.atTop_mul_const hAlpha tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hQuot : Tendsto (fun k : ℕ ↦ (alpha * sigmaSq) / ((k : ℝ) * alpha + sigmaSq)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDenom
  have hAdd :
      Tendsto (fun k : ℕ ↦ sigmaSq + (alpha * sigmaSq) / ((k : ℝ) * alpha + sigmaSq))
        atTop (𝓝 sigmaSq) := by
    simpa only [add_zero] using tendsto_const_nhds.add hQuot
  refine hAdd.congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with k hk
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hDenomNe : (k : ℝ) * alpha + sigmaSq ≠ 0 := by nlinarith
  exact (limitMSE_eq_sigmaSq_add alpha sigmaSq k hDenomNe).symm

/-- The clustered-$k$-neighbor correlation vector approximation
$\phi_Q(\mathbf{q}) \approx \alpha \exp(-d_{\min}/\beta) \mathbf{1}_{k \times 1}$. -/
noncomputable def clusteredCorrVec (alpha beta : ℝ) (k : ℕ) (d_min : ℝ) : Fin k → ℝ :=
  (alpha * Real.exp (-d_min / beta)) • onesVec k

/-- Pointwise MSE under the clustered-$k$-neighbor approximation:
$\xi_{\mathrm{clustered}, k}(d_{\min}) = \alpha + \sigma^2 -
\frac{k \alpha^2}{k\alpha + \sigma^2} \exp(-2 d_{\min} / \beta)$. -/
noncomputable def mseClusteredK (alpha beta sigmaSq : ℝ) (k : ℕ) (d_min : ℝ) : ℝ :=
  alpha + sigmaSq -
    (((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq)) * Real.exp (-2 * d_min / beta)

@[grind =]
theorem clusteredCorrVec_def (alpha beta : ℝ) (k : ℕ) (d_min : ℝ) :
    clusteredCorrVec alpha beta k d_min =
      (alpha * Real.exp (-d_min / beta)) • onesVec k := rfl

@[grind =]
theorem mseClusteredK_def (alpha beta sigmaSq : ℝ) (k : ℕ) (d_min : ℝ) :
    mseClusteredK alpha beta sigmaSq k d_min =
      alpha + sigmaSq -
        (((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq)) * Real.exp (-2 * d_min / beta) :=
  rfl

/-- At $k = 1$, the clustered-$k$ pointwise MSE coincides with the exact $k = 1$ MMSE `mseK1`. -/
@[simp]
theorem mseClusteredK_one (alpha beta sigmaSq d_min : ℝ) :
    mseClusteredK alpha beta sigmaSq 1 d_min = mseK1 alpha beta sigmaSq d_min := by
  simp [mseClusteredK, mseK1]

/-- At $d_{\min} = 0$, the clustered-$k$ pointwise MSE reduces to `limitMSE`. -/
@[simp]
theorem mseClusteredK_zero_dist (alpha beta sigmaSq : ℝ) (k : ℕ) :
    mseClusteredK alpha beta sigmaSq k 0 = limitMSE alpha sigmaSq k := by
  simp [mseClusteredK, limitMSE]

/-- Evaluating the analytical MMSE quadratic form
$\alpha + \sigma^2 - \phi_Q^T (\alpha \mathbf{1}_{k \times k} +
\sigma^2 \mathbf{I}_{k \times k})^{-1} \phi_Q$ on `clusteredCorrVec` yields `mseClusteredK`. -/
theorem clustered_mmse_eq_mseClusteredK {k : ℕ} {alpha : ℝ} (beta : ℝ) {sigmaSq : ℝ} (d_min : ℝ)
    (hSigma : sigmaSq ≠ 0) (hDenom : (k : ℝ) * alpha + sigmaSq ≠ 0) :
    alpha + sigmaSq -
        clusteredCorrVec alpha beta k d_min ⬝ᵥ
          ((limitObsCovMatrix k alpha sigmaSq)⁻¹ *ᵥ clusteredCorrVec alpha beta k d_min) =
      mseClusteredK alpha beta sigmaSq k d_min := by
  unfold clusteredCorrVec mseClusteredK
  rw [inv_limitObsCovMatrix hSigma hDenom,
    quadForm_limitObsCovInv_smul_onesVec (alpha * Real.exp (-d_min / beta)) hSigma hDenom]
  have hExp : (Real.exp (-d_min / beta)) ^ 2 = Real.exp (-2 * d_min / beta) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  congr 1
  calc
    (k : ℝ) * (alpha * Real.exp (-d_min / beta)) ^ 2 / ((k : ℝ) * alpha + sigmaSq) =
        ((k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq)) *
          (Real.exp (-d_min / beta)) ^ 2 := by ring
    _ = ((k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq)) * Real.exp (-2 * d_min / beta) := by
      rw [hExp]

/-- General-$k$ Random CGM approximate average MSE from Section III-B:
$\mathrm{AMSE}_{r, k} \approx \alpha + \sigma^2 -
\frac{k \alpha^2}{k\alpha + \sigma^2} \zeta_r(\lambda, \beta)$. -/
noncomputable def amseRandomApprox (alpha beta sigmaSq : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  alpha + sigmaSq -
    (((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq)) * zetaRandom lam beta

/-- Real-$k$ extension of the general-$k$ Random CGM approximate AMSE for differentiating with
respect to $k$. -/
noncomputable def amseRandomApproxReal (alpha beta sigmaSq kReal lam : ℝ) : ℝ :=
  alpha + sigmaSq -
    ((kReal * alpha ^ 2) / (kReal * alpha + sigmaSq)) * zetaRandom lam beta

@[grind =]
theorem amseRandomApprox_def (alpha beta sigmaSq : ℝ) (k : ℕ) (lam : ℝ) :
    amseRandomApprox alpha beta sigmaSq k lam =
      alpha + sigmaSq -
        (((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq)) * zetaRandom lam beta := rfl

@[grind =]
theorem amseRandomApproxReal_def (alpha beta sigmaSq kReal lam : ℝ) :
    amseRandomApproxReal alpha beta sigmaSq kReal lam =
      alpha + sigmaSq -
        ((kReal * alpha ^ 2) / (kReal * alpha + sigmaSq)) * zetaRandom lam beta := rfl

/-- Compatibility between `amseRandomApprox` and its real-$k$ extension `amseRandomApproxReal`. -/
theorem amseRandomApprox_eq_amseRandomApproxReal (alpha beta sigmaSq : ℝ) (k : ℕ) (lam : ℝ) :
    amseRandomApprox alpha beta sigmaSq k lam =
      amseRandomApproxReal alpha beta sigmaSq (k : ℝ) lam := rfl

/-- At $k = 0$, the approximate random CGM AMSE equals the prior variance $\alpha + \sigma^2$. -/
@[simp]
theorem amseRandomApprox_zero (alpha beta sigmaSq lam : ℝ) :
    amseRandomApprox alpha beta sigmaSq 0 lam = alpha + sigmaSq := by
  simp [amseRandomApprox]

/-- At $k = 1$, the general-$k$ approximate random CGM AMSE is tight and coincides with
`amseRandomK1`. -/
@[simp]
theorem amseRandomApprox_one (alpha beta sigmaSq lam : ℝ) :
    amseRandomApprox alpha beta sigmaSq 1 lam = amseRandomK1 alpha beta sigmaSq lam := by
  simp [amseRandomApprox, amseRandomK1]

/-- Averaging the clustered-$k$ pointwise MSE `mseClusteredK` over the homogeneous PPP
nearest-neighbor distance distribution $P_r(x)$ yields `amseRandomApprox`. -/
theorem integral_Ioi_mseClusteredK_pppNearestDistPdf_eq_amseRandomApprox
    (alpha : ℝ) {beta : ℝ} (sigmaSq : ℝ) (k : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) :
    (∫ x in Set.Ioi (0 : ℝ), mseClusteredK alpha beta sigmaSq k x * pppNearestDistPdf lam x) =
      amseRandomApprox alpha beta sigmaSq k lam := by
  have hFun :
      (fun x : ℝ ↦ mseClusteredK alpha beta sigmaSq k x * pppNearestDistPdf lam x) =
        fun x : ℝ ↦
          (alpha + sigmaSq) * pppNearestDistPdf lam x -
            (((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq)) *
              (Real.exp (-2 * x / beta) * pppNearestDistPdf lam x) := by
    ext x; unfold mseClusteredK; ring
  have hIntPdf := integrableOn_Ioi_pppNearestDistPdf hlam
  have hIntExpPdf := integrableOn_Ioi_exp_mul_pppNearestDistPdf hlam hbeta
  rw [hFun,
    integral_sub (hIntPdf.const_mul (alpha + sigmaSq))
      (hIntExpPdf.const_mul (((k : ℝ) * alpha ^ 2) / ((k : ℝ) * alpha + sigmaSq))),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_pppNearestDistPdf hlam, mul_one,
    ← zetaRandomIntegral_def, zetaRandomIntegral_eq_zetaRandom hlam hbeta]
  rfl

/-- Partial derivative of the random CGM approximate AMSE with respect to $k$ from Section III-B:
$\frac{\partial\,\mathrm{AMSE}}{\partial k} =
-\frac{\alpha^2 \sigma^2}{(k\alpha + \sigma^2)^2} \zeta_r(\lambda, \beta)$. -/
theorem hasDerivAt_amseRandomApproxReal_k {alpha beta sigmaSq kReal lam : ℝ}
    (hDenom : kReal * alpha + sigmaSq ≠ 0) :
    HasDerivAt (fun κ : ℝ ↦ amseRandomApproxReal alpha beta sigmaSq κ lam)
      (-((alpha ^ 2 * sigmaSq) / (kReal * alpha + sigmaSq) ^ 2) * zetaRandom lam beta) kReal := by
  unfold amseRandomApproxReal
  have hNum : HasDerivAt (fun κ : ℝ ↦ κ * alpha ^ 2) (alpha ^ 2) kReal := by
    simpa using (hasDerivAt_id kReal).mul_const (alpha ^ 2)
  have hDen : HasDerivAt (fun κ : ℝ ↦ κ * alpha + sigmaSq) alpha kReal := by
    simpa using ((hasDerivAt_id kReal).mul_const alpha).add_const sigmaSq
  have hQuot := hNum.div hDen hDenom
  have hProd := hQuot.mul_const (zetaRandom lam beta)
  convert (hasDerivAt_const kReal (alpha + sigmaSq)).sub hProd using 1; ring

/-- The magnitude of the decay slope of the random CGM AMSE with respect to $k$:
$|\frac{\partial\,\mathrm{AMSE}}{\partial k}| =
\frac{\alpha^2 \sigma^2}{(k\alpha + \sigma^2)^2} \zeta_r(\lambda, \beta)$. -/
noncomputable def amseRandomKSlopeMag (alpha beta sigmaSq kReal lam : ℝ) : ℝ :=
  ((alpha ^ 2 * sigmaSq) / (kReal * alpha + sigmaSq) ^ 2) * zetaRandom lam beta

@[grind =]
theorem amseRandomKSlopeMag_def (alpha beta sigmaSq kReal lam : ℝ) :
    amseRandomKSlopeMag alpha beta sigmaSq kReal lam =
      ((alpha ^ 2 * sigmaSq) / (kReal * alpha + sigmaSq) ^ 2) * zetaRandom lam beta := rfl

/-- For $\alpha, \beta, \sigma^2, \lambda > 0$ and $k \ge 0$, the magnitude of the $k$-slope is
strictly positive. -/
theorem amseRandomKSlopeMag_pos {alpha beta sigmaSq kReal lam : ℝ}
    (hAlpha : 0 < alpha) (hbeta : 0 < beta) (hSigma : 0 < sigmaSq) (hk : 0 ≤ kReal)
    (hlam : 0 < lam) :
    0 < amseRandomKSlopeMag alpha beta sigmaSq kReal lam := by
  unfold amseRandomKSlopeMag
  have hDenom : 0 < kReal * alpha + sigmaSq := by nlinarith
  have hZeta : 0 < zetaRandom lam beta := zetaRandom_pos hlam hbeta
  positivity

/-- For $\alpha, \beta, \sigma^2, \lambda > 0$, the magnitude of the $k$-slope strictly decreases as
$k$ increases over $[0, \infty)$. -/
theorem amseRandomKSlopeMag_strictAntiOn_k {alpha beta sigmaSq k₁ k₂ lam : ℝ}
    (hAlpha : 0 < alpha) (hbeta : 0 < beta) (hSigma : 0 < sigmaSq) (hlam : 0 < lam)
    (hk₁ : 0 ≤ k₁) (hk : k₁ < k₂) :
    amseRandomKSlopeMag alpha beta sigmaSq k₂ lam <
      amseRandomKSlopeMag alpha beta sigmaSq k₁ lam := by
  unfold amseRandomKSlopeMag
  have hZeta : 0 < zetaRandom lam beta := zetaRandom_pos hlam hbeta
  have hNum : 0 < alpha ^ 2 * sigmaSq := by positivity
  have hD1 : 0 < k₁ * alpha + sigmaSq := by nlinarith
  have hD2 : k₁ * alpha + sigmaSq < k₂ * alpha + sigmaSq := by nlinarith
  have hSqLt : (k₁ * alpha + sigmaSq) ^ 2 < (k₂ * alpha + sigmaSq) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hD1, abs_of_pos (lt_trans hD1 hD2)]; exact hD2)
  have hDivLt :
      (alpha ^ 2 * sigmaSq) / (k₂ * alpha + sigmaSq) ^ 2 <
        (alpha ^ 2 * sigmaSq) / (k₁ * alpha + sigmaSq) ^ 2 :=
    div_lt_div_of_pos_left hNum (sq_pos_of_pos hD1) hSqLt
  exact mul_lt_mul_of_pos_right hDivLt hZeta

/-- The general-$k$ random CGM approximate AMSE strictly decreases with the number of nearest
neighbors $k$ whenever $\alpha, \beta, \sigma^2, \lambda > 0$. -/
theorem amseRandomApprox_strictAnti_k {alpha beta sigmaSq lam : ℝ}
    (hAlpha : 0 < alpha) (hbeta : 0 < beta) (hSigma : 0 < sigmaSq) (hlam : 0 < lam)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    amseRandomApprox alpha beta sigmaSq k₂ lam <
      amseRandomApprox alpha beta sigmaSq k₁ lam := by
  unfold amseRandomApprox
  have hZeta : 0 < zetaRandom lam beta := zetaRandom_pos hlam hbeta
  have hkReal : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  have hk₁0 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
  have hk₂0 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  have hD1 : 0 < (k₁ : ℝ) * alpha + sigmaSq := by nlinarith
  have hD2 : 0 < (k₂ : ℝ) * alpha + sigmaSq := by nlinarith
  have hFracLt :
      ((k₁ : ℝ) * alpha ^ 2) / ((k₁ : ℝ) * alpha + sigmaSq) <
        ((k₂ : ℝ) * alpha ^ 2) / ((k₂ : ℝ) * alpha + sigmaSq) := by
    rw [div_lt_div_iff₀ hD1 hD2]
    have hDiff :
        (k₂ : ℝ) * alpha ^ 2 * ((k₁ : ℝ) * alpha + sigmaSq) -
          (k₁ : ℝ) * alpha ^ 2 * ((k₂ : ℝ) * alpha + sigmaSq) =
        ((k₂ : ℝ) - (k₁ : ℝ)) * alpha ^ 2 * sigmaSq := by ring
    have hPos : 0 < ((k₂ : ℝ) - (k₁ : ℝ)) * alpha ^ 2 * sigmaSq :=
      mul_pos (mul_pos (sub_pos.mpr hkReal) (sq_pos_of_pos hAlpha)) hSigma
    linarith
  have hMulLt := mul_lt_mul_of_pos_right hFracLt hZeta
  linarith

/-! ### Section 5: Section V Benchmark Evaluations for Random CGM -/

/-- Under the Section V benchmark parameters ($\alpha = 8, \beta = 30, \sigma^2 = 2$), the
single-nearest-neighbor ($k = 1$) zero-distance MMSE is $18 / 5 = 3.6\;\mathrm{dB}^2$. -/
theorem benchmark_mseK1_zero :
    mseK1 benchmarkAlpha benchmarkBeta benchmarkSigmaSq 0 = 18 / 5 := by
  rw [mseK1_def, benchmarkAlpha_eq, benchmarkBeta_eq, benchmarkSigmaSq_eq]; norm_num

/-- Under the Section V benchmark parameters ($\alpha = 8, \sigma^2 = 2$), the $k = 1$ limiting MSE
as $\lambda \to \infty$ is $18 / 5 = 3.6\;\mathrm{dB}^2$. -/
theorem benchmark_limitMSE_one :
    limitMSE benchmarkAlpha benchmarkSigmaSq 1 = 18 / 5 := by
  rw [limitMSE_def, benchmarkAlpha_eq, benchmarkSigmaSq_eq]; norm_num

/-- Under the Section V benchmark parameters ($\alpha = 8, \sigma^2 = 2$) with $k = 3$ nearest
neighbors, the limiting MSE as $\lambda \to \infty$ is $34 / 13\;\mathrm{dB}^2$. -/
theorem benchmark_limitMSE_three :
    limitMSE benchmarkAlpha benchmarkSigmaSq 3 = 34 / 13 := by
  rw [limitMSE_def, benchmarkAlpha_eq, benchmarkSigmaSq_eq]; norm_num

end Papers.arxiv_2312_06966

end
