module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Cheng Jiang, Hui-Ming Wang, "Two-phase
   Unsourced Random Access in Massive MIMO: Performance Analysis and Approximate Message Passing
   Decoder", arXiv:2306.15193 (v1), https://arxiv.org/abs/2306.15193. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15193/README.md.
-/

public import Papers.arxiv_2306_15193.FactorGraphMessages
public import Papers.arxiv_2306_15193.SystemModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Hybrid AMP Decoder with EM Noise Variance Tuning

Formalizes the imperfect CSI interference decomposition, expectation-maximization (EM) noise
variance update, complete-data log-likelihood unique global maximization, Hybrid Generalized
Approximate Message Passing (GAMP) iteration, MAP hard-thresholding recovery, and concrete
simulation-regime guarantees from Sections V and VI of Jiang and Wang (`arXiv:2306.15193v1`).

## Main declarations

- `Papers.arxiv_2306_15193.imperfectCsiInterference`,
  `Papers.arxiv_2306_15193.imperfectCsi_decomposition`: imperfect CSI interference
  $(\mathbf{S} - \hat{\mathbf{S}})\mathbf{X}$ and additive received signal decomposition.
- `Papers.arxiv_2306_15193.emOutputPostVar`, `Papers.arxiv_2306_15193.emOutputPostMean`,
  `Papers.arxiv_2306_15193.emGaussianProduct_identity`,
  `Papers.arxiv_2306_15193.emNoiseVarUpdate`, `Papers.arxiv_2306_15193.emCompleteLogLik`,
  `Papers.arxiv_2306_15193.emNoiseVarUpdate_unique_global_maximizer`: E-step completion of
  squares and M-step unique global maximizer proof on $(0, \infty)$.
- `Papers.arxiv_2306_15193.HybridAmpState`, `Papers.arxiv_2306_15193.hybridAmpInit`,
  `Papers.arxiv_2306_15193.hybridAmpStep`, `Papers.arxiv_2306_15193.hybridAmpStopCondition`,
  `Papers.arxiv_2306_15193.hybridAmpStep_variances_pos`,
  `Papers.arxiv_2306_15193.hardThresholdMap`,
  `Papers.arxiv_2306_15193.hybridAmpStep_preserves_positivity`: Hybrid AMP algorithm,
  variance and state positivity invariants, stopping rule, and MAP hard thresholding.
- `Papers.arxiv_2306_15193.errata_alg1_line15_index_counterexample`,
  `Papers.arxiv_2306_15193.errata_alg1_line23_stopCondition_counterexample`,
  `Papers.arxiv_2306_15193.intendedDomain_concrete_regime_witness`: counterexamples for the
  Algorithm 1 Line 15 and Line 23 discrepancies and Section VI parameter witness
  ($K = 500, B = 100, L_0 = 16, L = 2, n = 500, M = 90$).

## Source correspondence

From `a.tex` (`arXiv:2306.15193v1`):
- Section V.B, `\label{ipcsi_mod}` (Eq. 26): `imperfectCsiInterference`,
  `imperfectCsi_decomposition`.
- Section V.B, E-step Eq. (27), M-step Eq. (28), and `\label{noi_up}` (Eq. 29):
  `emOutputPostVar`, `emOutputPostMean`, `emGaussianProduct_identity`, `emNoiseVarUpdate`,
  `emCompleteLogLik`, `emCompleteLogLik_eq_integral`, `emNoiseVarUpdate_unique_global_maximizer`.
- Section V, Algorithm 1: `HybridAmpState`, `hybridAmpInit`, `hybridAmpStep`,
  `hybridAmpStopCondition`, `hybridAmpStep_variances_pos`, `hardThresholdMap`,
  `hybridAmpStep_preserves_positivity`.
- Section VI.A–B concrete simulation regime: `intendedDomain_concrete_regime_witness`.

## Formalization Notes

In `a.tex` (`arXiv:2306.15193v1`), Algorithm 1
Line 15 prints $Q_{k,j}^r(t) = (\sum_{k=1}^K |s_{m,j}|^2 Q_{m,j}^s(t))^{-1}$ (with unbound $m$
and column index $j$ on $\mathbf{S} \in \mathbb{C}^{M \times K}$), and Lines 4 and 23 index
$\hat{\mathbf{X}} \in \mathbb{C}^{K \times 2^L}$ by $m \in \{1,\dots,M\}$ with reversed stopping
inequality `>`. `hybridAmpStep` and `hybridAmpStopCondition` use the dimensionally consistent
antenna sum $(\sum_{m=1}^M |s_{m,k}|^2 Q_{m,j}^s(t))^{-1}$ paired with Line 16 and codeword sum
over $j \in \mathrm{Fin}\,(2^L)$; see `errata_alg1_line15_index_counterexample`,
`errata_alg1_line23_stopCondition_counterexample`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2306_15193

section ImperfectCsiAndEmUpdate

/-- Channel estimation error interference matrix
$\mathbf{I} \triangleq (\mathbf{S} - \hat{\mathbf{S}})\mathbf{X}$. -/
def imperfectCsiInterference {M K N : ℕ} (S SHat : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ := (S - SHat) * X

/-- Definitional unfolding of `imperfectCsiInterference`. -/
theorem imperfectCsiInterference_def {M K N : ℕ} (S SHat : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) :
    imperfectCsiInterference S SHat X = (S - SHat) * X := by rfl

/-- Entry evaluation of `imperfectCsiInterference`. -/
@[simp, grind =]
theorem imperfectCsiInterference_apply {M K N : ℕ} (S SHat : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) (m : Fin M) (j : Fin N) :
    imperfectCsiInterference S SHat X m j = ((S - SHat) * X) m j := by rfl

/-- Additive decomposition $\mathbf{S}\mathbf{X} + \boldsymbol{\Xi} =
\hat{\mathbf{S}}\mathbf{X} + \boldsymbol{\Xi} + (\mathbf{S} - \hat{\mathbf{S}})\mathbf{X}$. -/
theorem imperfectCsi_decomposition {M K N : ℕ} (S SHat : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin N) ℂ) (Ξ : Matrix (Fin M) (Fin N) ℂ) :
    S * X + Ξ = SHat * X + Ξ + imperfectCsiInterference S SHat X := by
  rw [imperfectCsiInterference_def, Matrix.sub_mul]; abel

/-- Equivalent `equivalentChannelSignal` form of `imperfectCsi_decomposition`. -/
theorem equivalentChannelSignal_imperfectCsi_decomposition {M K N : ℕ}
    (S SHat : Matrix (Fin M) (Fin K) ℂ) (X : Matrix (Fin K) (Fin N) ℂ)
    (Ξ : Matrix (Fin M) (Fin N) ℂ) :
    equivalentChannelSignal S X Ξ =
      equivalentChannelSignal SHat X Ξ + imperfectCsiInterference S SHat X := by
  rw [equivalentChannelSignal_def, equivalentChannelSignal_def]
  exact imperfectCsi_decomposition S SHat X Ξ

/-- EM E-step posterior variance $Q^z_{m,j} = \frac{Q^p_{m,j} \sigma^2}{Q^p_{m,j} + \sigma^2}$. -/
def emOutputPostVar (Qp σSq : ℝ) : ℝ := Qp * σSq / (Qp + σSq)

/-- Definitional unfolding of `emOutputPostVar`. -/
theorem emOutputPostVar_def (Qp σSq : ℝ) :
    emOutputPostVar Qp σSq = Qp * σSq / (Qp + σSq) := by rfl

/-- Evaluation of `emOutputPostVar`. -/
@[simp, grind =]
theorem emOutputPostVar_apply (Qp σSq : ℝ) :
    emOutputPostVar Qp σSq = Qp * σSq / (Qp + σSq) := by rfl

/-- Strict positivity of `emOutputPostVar` whenever $Q^p > 0$ and $\sigma^2 > 0$. -/
theorem emOutputPostVar_pos {Qp σSq : ℝ} (hQp : 0 < Qp) (hσ : 0 < σSq) :
    0 < emOutputPostVar Qp σSq := by rw [emOutputPostVar_def]; positivity

/-- EM E-step posterior mean $\hat{z}_{m,j} =
\frac{y_{m,j} Q^p_{m,j} + \hat{p}_{m,j} \sigma^2}{Q^p_{m,j} + \sigma^2}$. -/
def emOutputPostMean (y pHat : ℂ) (Qp σSq : ℝ) : ℂ :=
  (y * (Qp : ℂ) + pHat * (σSq : ℂ)) / ((Qp + σSq : ℝ) : ℂ)

/-- Definitional unfolding of `emOutputPostMean`. -/
theorem emOutputPostMean_def (y pHat : ℂ) (Qp σSq : ℝ) : emOutputPostMean y pHat Qp σSq =
    (y * (Qp : ℂ) + pHat * (σSq : ℂ)) / ((Qp + σSq : ℝ) : ℂ) := by rfl

/-- Evaluation of `emOutputPostMean`. -/
@[simp, grind =]
theorem emOutputPostMean_apply (y pHat : ℂ) (Qp σSq : ℝ) : emOutputPostMean y pHat Qp σSq =
    (y * (Qp : ℂ) + pHat * (σSq : ℂ)) / ((Qp + σSq : ℝ) : ℂ) := by rfl

private lemma complex_normSq_real_linear (a b : ℝ) (u v : ℂ) :
    Complex.normSq ((a : ℂ) * u + (b : ℂ) * v) =
      a ^ 2 * Complex.normSq u + b ^ 2 * Complex.normSq v +
        2 * a * b * (u * starRingEnd ℂ v).re := by
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  have h1 : ((a : ℂ) * u) * starRingEnd ℂ ((b : ℂ) * v) =
      ((a * b : ℝ) : ℂ) * (u * starRingEnd ℂ v) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [h1, Complex.re_ofReal_mul]; ring

private lemma complex_normSq_sub_eq (u v : ℂ) :
    Complex.normSq (v - u) =
      Complex.normSq v + Complex.normSq u - 2 * (u * starRingEnd ℂ v).re := by
  rw [sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg]
  have h1 : v * starRingEnd ℂ (-u) = -starRingEnd ℂ (u * starRingEnd ℂ v) := by
    simp only [map_neg, map_mul, Complex.conj_conj]; ring
  rw [h1, Complex.neg_re, Complex.conj_re]; ring

/-- Exact completion-of-squares identity for the product of two scalar proper complex Gaussian
densities in the EM E-step. -/
theorem emGaussianProduct_identity (z y pHat : ℂ) (Qp σSq : ℝ) :
    complexGaussianScalarPDF y z σSq * complexGaussianScalarPDF z pHat Qp =
      complexGaussianScalarPDF y pHat (Qp + σSq) *
        complexGaussianScalarPDF z (emOutputPostMean y pHat Qp σSq)
          (emOutputPostVar Qp σSq) := by
  by_cases hpos : 0 < Qp ∧ 0 < σSq
  · rcases hpos with ⟨hQp, hσ⟩
    have hsum_pos : 0 < Qp + σSq := add_pos hQp hσ
    rw [complexGaussianScalarPDF_of_pos y z hσ, complexGaussianScalarPDF_of_pos z pHat hQp,
      complexGaussianScalarPDF_of_pos y pHat hsum_pos,
      complexGaussianScalarPDF_of_pos z _ (emOutputPostVar_pos hQp hσ)]
    have hpref : (Real.pi * σSq)⁻¹ * (Real.pi * Qp)⁻¹ =
        (Real.pi * (Qp + σSq))⁻¹ * (Real.pi * emOutputPostVar Qp σSq)⁻¹ := by
      rw [emOutputPostVar_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    let u : ℂ := z - y
    let v : ℂ := z - pHat
    have hyz : Complex.normSq (y - z) = Complex.normSq u := by
      simpa [u] using Complex.normSq_neg (z - y)
    have hyp : Complex.normSq (y - pHat) =
        Complex.normSq v + Complex.normSq u - 2 * (u * starRingEnd ℂ v).re := by
      have h : y - pHat = v - u := by dsimp [u, v]; ring
      rw [h, complex_normSq_sub_eq]
    have hzz : Complex.normSq (z - emOutputPostMean y pHat Qp σSq) =
        (Qp ^ 2 * Complex.normSq u + σSq ^ 2 * Complex.normSq v +
          2 * Qp * σSq * (u * starRingEnd ℂ v).re) / (Qp + σSq) ^ 2 := by
      rw [emOutputPostMean_def]
      have hden : ((Qp + σSq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
      have hsub : z - (y * (Qp : ℂ) + pHat * (σSq : ℂ)) / ((Qp + σSq : ℝ) : ℂ) =
          ((Qp : ℂ) * u + (σSq : ℂ) * v) / ((Qp + σSq : ℝ) : ℂ) := by
        dsimp [u, v]; rw [Complex.ofReal_add]; field_simp; ring
      rw [hsub, Complex.normSq_div, Complex.normSq_ofReal, ← sq, complex_normSq_real_linear]
    have hexp_arg : -Complex.normSq (y - z) / σSq + -Complex.normSq (z - pHat) / Qp =
        -Complex.normSq (y - pHat) / (Qp + σSq) +
          -Complex.normSq (z - emOutputPostMean y pHat Qp σSq) / emOutputPostVar Qp σSq := by
      rw [hyz, hyp, hzz, emOutputPostVar_def]; field_simp; ring
    simp_rw [div_eq_mul_inv] at hexp_arg ⊢
    rw [mul_mul_mul_comm, ← Real.exp_add, hexp_arg, Real.exp_add, hpref]; ring
  · have hlhs : complexGaussianScalarPDF y z σSq * complexGaussianScalarPDF z pHat Qp = 0 := by
      by_cases hQp : 0 < Qp
      · rw [complexGaussianScalarPDF_of_not_pos y z (fun h ↦ hpos ⟨hQp, h⟩), zero_mul]
      · rw [complexGaussianScalarPDF_of_not_pos z pHat hQp, mul_zero]
    have hrhs : complexGaussianScalarPDF y pHat (Qp + σSq) *
        complexGaussianScalarPDF z (emOutputPostMean y pHat Qp σSq)
          (emOutputPostVar Qp σSq) = 0 := by
      by_cases hsum : 0 < Qp + σSq
      · have hQz : ¬ 0 < emOutputPostVar Qp σSq := by
          rw [emOutputPostVar_def]; intro hdiv
          rcases mul_pos_iff.mp ((div_pos_iff_of_pos_right hsum).mp hdiv) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact hpos ⟨h1, h2⟩; linarith]
        rw [complexGaussianScalarPDF_of_not_pos z _ hQz, mul_zero]
      · rw [complexGaussianScalarPDF_of_not_pos y pHat hsum, zero_mul]
    rw [hlhs, hrhs]

/-- EM M-step noise variance update
$\sigma^2(t+1) = \frac{1}{N M} \sum_{j=1}^N \sum_{m=1}^M
\left(|y_{m,j} - \hat{z}_{m,j}(t)|^2 + Q^z_{m,j}(t)\right)$. -/
def emNoiseVarUpdate {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  (∑ j : Fin N, ∑ m : Fin M, (Complex.normSq (Y m j - zHat m j) + Qz m j)) /
    ((N : ℝ) * (M : ℝ))

/-- Definitional unfolding of `emNoiseVarUpdate`. -/
theorem emNoiseVarUpdate_def {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) : emNoiseVarUpdate Y zHat Qz = (∑ j : Fin N, ∑ m : Fin M,
      (Complex.normSq (Y m j - zHat m j) + Qz m j)) / ((N : ℝ) * (M : ℝ)) := by rfl

/-- Evaluation of `emNoiseVarUpdate`. -/
@[simp, grind =]
theorem emNoiseVarUpdate_apply {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) : emNoiseVarUpdate Y zHat Qz = (∑ j : Fin N, ∑ m : Fin M,
      (Complex.normSq (Y m j - zHat m j) + Qz m j)) / ((N : ℝ) * (M : ℝ)) := by rfl

/-- Strict positivity of `emNoiseVarUpdate` when dimensions and posterior variances are
strictly positive. -/
theorem emNoiseVarUpdate_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (Y zHat : Matrix (Fin M) (Fin N) ℂ) (Qz : Matrix (Fin M) (Fin N) ℝ)
    (hQz : ∀ m j, 0 < Qz m j) :
    0 < emNoiseVarUpdate Y zHat Qz := by
  rw [emNoiseVarUpdate_def]
  have hsum : 0 < ∑ j : Fin N, ∑ m : Fin M, (Complex.normSq (Y m j - zHat m j) + Qz m j) := by
    refine Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun m _ ↦ ?_)
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    linarith [Complex.normSq_nonneg (Y m j - zHat m j), hQz m j]
  have hden : 0 < (N : ℝ) * (M : ℝ) := by positivity
  exact div_pos hsum hden

/-- Complete-data expected log-likelihood objective maximized in the EM M-step as a function of
variance $v > 0$. -/
def emCompleteLogLik {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) (v : ℝ) : ℝ :=
  ∑ j : Fin N, ∑ m : Fin M,
    (-Real.log Real.pi - Real.log v - (Complex.normSq (Y m j - zHat m j) + Qz m j) / v)

/-- Definitional unfolding of `emCompleteLogLik`. -/
theorem emCompleteLogLik_def {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) (v : ℝ) : emCompleteLogLik Y zHat Qz v = ∑ j : Fin N,
      ∑ m : Fin M, (-Real.log Real.pi - Real.log v -
        (Complex.normSq (Y m j - zHat m j) + Qz m j) / v) := by rfl

/-- Evaluation of `emCompleteLogLik`. -/
@[simp, grind =]
theorem emCompleteLogLik_apply {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) (v : ℝ) : emCompleteLogLik Y zHat Qz v = ∑ j : Fin N,
      ∑ m : Fin M, (-Real.log Real.pi - Real.log v -
        (Complex.normSq (Y m j - zHat m j) + Qz m j) / v) := by rfl

private lemma integral_log_complexGaussianScalarPDF (y zHat : ℂ) {qz v : ℝ}
    (hqz : 0 < qz) (hv : 0 < v) :
    (∫ z : Fin 1 → ℂ, Real.log (complexGaussianScalarPDF (z 0) y v)
      ∂TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Fin 1 ↦ zHat) ((qz : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
      -Real.log Real.pi - Real.log v - (Complex.normSq (y - zHat) + qz) / v := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure
    (fun _ : Fin 1 ↦ zHat) ((qz : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let c0 : ℝ := -Real.log Real.pi - Real.log v - Complex.normSq (zHat - y) / v
  let f1 : (Fin 1 → ℂ) → ℝ := fun z ↦ c0 - ‖z 0 - zHat‖ ^ 2 / v
  let f2 : (Fin 1 → ℂ) → ℝ := fun z ↦ (2 / v) * ((z 0 - zHat) * starRingEnd ℂ (zHat - y)).re
  have hlog : ∀ z : Fin 1 → ℂ, Real.log (complexGaussianScalarPDF (z 0) y v) = f1 z - f2 z := by
    intro z
    rw [complexGaussianScalarPDF_of_pos _ _ hv,
      Real.log_div (Real.exp_ne_zero _) (mul_pos Real.pi_pos hv).ne',
      Real.log_exp, Real.log_mul Real.pi_ne_zero hv.ne']
    have hns : Complex.normSq (z 0 - y) = ‖z 0 - zHat‖ ^ 2 + Complex.normSq (zHat - y) +
        2 * ((z 0 - zHat) * starRingEnd ℂ (zHat - y)).re := by
      have hsplit : z 0 - y = (z 0 - zHat) + (zHat - y) := by ring
      rw [hsplit, Complex.normSq_add, Complex.normSq_eq_norm_sq]
    dsimp [f1, f2, c0]; rw [hns]; ring
  have hcoord0 : Integrable (fun z : Fin 1 → ℂ ↦ z 0) μ :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (fun _ : Fin 1 ↦ zHat) ((qz : ℂ) • 1) 0 1 (by simp)).integrable le_rfl
  have hprod : Integrable (fun z : Fin 1 → ℂ ↦ (z 0 - zHat) * starRingEnd ℂ (zHat - y)) μ :=
    (hcoord0.sub (integrable_const _)).mul_const _
  have hnorm_int : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0 - zHat‖ ^ 2 / v) μ :=
    (TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (fun _ : Fin 1 ↦ zHat) ((qz : ℂ) • 1) 0).div_const v
  have hC : ((qz : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hqz.le)
  have hvar : ∫ z : Fin 1 → ℂ, ‖z 0 - zHat‖ ^ 2 / v ∂μ = qz / v := by
    rw [integral_div,
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure _ hC 0]; simp
  have hid : (∫ z : Fin 1 → ℂ, z 0 ∂μ) = zHat := by
    have hint_id : Integrable (fun z : Fin 1 → ℂ ↦ z) μ :=
      integrable_pi_iff.mpr fun i ↦ by fin_cases i; exact hcoord0
    have hproj : (∫ z : Fin 1 → ℂ, z ∂μ) 0 = ∫ z : Fin 1 → ℂ, z 0 ∂μ :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).integral_comp_comm hint_id).symm
    exact hproj.symm.trans (congrArg (fun f : Fin 1 → ℂ ↦ f 0)
      (TauCeti.Probability.integral_id_properComplexGaussianMeasure
        (fun _ : Fin 1 ↦ zHat) ((qz : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))))
  have hzero_mean : ∫ z : Fin 1 → ℂ, f2 z ∂μ = 0 := by
    have hc : (∫ z : Fin 1 → ℂ, (z 0 - zHat) * starRingEnd ℂ (zHat - y) ∂μ) = 0 := by
      rw [integral_mul_const, integral_sub hcoord0 (integrable_const _), integral_const, hid]; simp
    change ∫ z : Fin 1 → ℂ, (2 / v) * ((z 0 - zHat) * starRingEnd ℂ (zHat - y)).re ∂μ = 0
    rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hprod, hc]; simp
  have hf1 : Integrable f1 μ := (integrable_const c0).sub hnorm_int
  have hf2 : Integrable f2 μ := hprod.re.const_mul (2 / v)
  change (∫ z : Fin 1 → ℂ, Real.log (complexGaussianScalarPDF (z 0) y v) ∂μ) = _
  simp_rw [hlog]
  rw [integral_sub hf1 hf2]
  have hf1_eq : ∫ z : Fin 1 → ℂ, f1 z ∂μ = c0 - qz / v := by
    change ∫ z : Fin 1 → ℂ, c0 - ‖z 0 - zHat‖ ^ 2 / v ∂μ = c0 - qz / v
    rw [integral_sub (integrable_const c0) hnorm_int, integral_const, hvar]; simp
  rw [hf1_eq, hzero_mean, sub_zero]
  have hsymm : Complex.normSq (y - zHat) = Complex.normSq (zHat - y) := by
    simpa using Complex.normSq_neg (zHat - y)
  dsimp [c0]; rw [hsymm]; ring

/-- Exact Gaussian integral representation of `emCompleteLogLik`. -/
theorem emCompleteLogLik_eq_integral {M N : ℕ} (Y zHat : Matrix (Fin M) (Fin N) ℂ)
    (Qz : Matrix (Fin M) (Fin N) ℝ) (hQz : ∀ m j, 0 < Qz m j) {v : ℝ} (hv : 0 < v) :
    emCompleteLogLik Y zHat Qz v =
      ∑ j : Fin N, ∑ m : Fin M,
        ∫ z : Fin 1 → ℂ, Real.log (complexGaussianScalarPDF (z 0) (Y m j) v)
          ∂TauCeti.Probability.properComplexGaussianMeasure
            (fun _ : Fin 1 ↦ zHat m j)
            ((Qz m j : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [emCompleteLogLik_def]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
    (integral_log_complexGaussianScalarPDF (Y m j) (zHat m j) (hQz m j) hv).symm

/-- `emNoiseVarUpdate` is the unique global maximizer on $(0, \infty)$ of `emCompleteLogLik`
whenever $M > 0$, $N > 0$, and all $Q^z_{m,j} > 0$. -/
theorem emNoiseVarUpdate_unique_global_maximizer {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (Y zHat : Matrix (Fin M) (Fin N) ℂ) (Qz : Matrix (Fin M) (Fin N) ℝ)
    (hQz : ∀ m j, 0 < Qz m j) :
    let vStar := emNoiseVarUpdate Y zHat Qz
    vStar ∈ Set.Ioi (0 : ℝ) ∧
      (∀ v ∈ Set.Ioi (0 : ℝ),
        emCompleteLogLik Y zHat Qz v ≤ emCompleteLogLik Y zHat Qz vStar) ∧
      (∀ v ∈ Set.Ioi (0 : ℝ), v ≠ vStar →
        emCompleteLogLik Y zHat Qz v < emCompleteLogLik Y zHat Qz vStar) := by
  intro vStar
  have hvStar_pos : 0 < vStar := emNoiseVarUpdate_pos hM hN Y zHat Qz hQz
  let S : ℝ := ∑ j : Fin N, ∑ m : Fin M, (Complex.normSq (Y m j - zHat m j) + Qz m j)
  let K0 : ℝ := (N : ℝ) * (M : ℝ)
  have hK0_pos : 0 < K0 := by positivity
  have hS_eq : S = K0 * vStar := by
    rw [show vStar = S / K0 from emNoiseVarUpdate_def Y zHat Qz, mul_div_cancel₀ S hK0_pos.ne']
  have hform : ∀ v : ℝ, emCompleteLogLik Y zHat Qz v =
      -K0 * Real.log Real.pi - K0 * Real.log v - S / v := by
    intro v; rw [emCompleteLogLik_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_div]
    dsimp [S, K0]; ring
  have hdiff : ∀ v ∈ Set.Ioi (0 : ℝ),
      emCompleteLogLik Y zHat Qz vStar - emCompleteLogLik Y zHat Qz v =
        K0 * ((vStar / v - 1) - Real.log (vStar / v)) := by
    intro v hv; rw [Set.mem_Ioi] at hv
    rw [hform vStar, hform v, hS_eq, Real.log_div hvStar_pos.ne' hv.ne']; field_simp; ring
  refine ⟨hvStar_pos, fun v hv ↦ ?_, fun v hv hne ↦ ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hvStar_pos (Set.mem_Ioi.mp hv))
    linarith [mul_nonneg hK0_pos.le (sub_nonneg.mpr hlog), hdiff v hv]
  · have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    have hu_ne : vStar / v ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hv_pos.ne').mp h1).symm
    have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos hvStar_pos hv_pos) hu_ne
    linarith [mul_pos hK0_pos (sub_pos.mpr hlog_lt), hdiff v hv]

end ImperfectCsiAndEmUpdate

section HybridAmpAlgorithm

/-- Internal state of the Hybrid AMP decoder at iteration $t$ for $K$ active users, $M$ receive
antennas, and sub-block length $L$ bits ($N = 2^L$ orthogonal codewords). -/
@[ext]
structure HybridAmpState (K M L : ℕ) where
  /-- Prior activation probability matrix $\boldsymbol{\epsilon}(t-1)$. -/
  eps : Matrix (Fin K) (Fin (2 ^ L)) ℝ
  /-- Posterior mean signal matrix $\hat{\mathbf{X}}(t-1)$. -/
  xHat : Matrix (Fin K) (Fin (2 ^ L)) ℂ
  /-- Posterior variance matrix $\mathbf{Q}^x(t-1)$. -/
  Qx : Matrix (Fin K) (Fin (2 ^ L)) ℝ
  /-- Onsager-corrected residual matrix $\hat{\mathbf{S}}(t-1)$. -/
  sHat : Matrix (Fin M) (Fin (2 ^ L)) ℂ
  /-- Current effective noise variance $\sigma^2(t)$. -/
  σSq : ℝ

/-- Initial state of the Hybrid AMP decoder: uniform prior weights $\epsilon_{k,j}(0) = 2^{-L}$,
zero mean estimates, initial variance $Q^x_{k,j}(0) = \epsilon_{k,j}(0)\rho_k$, and $\sigma^2_0$. -/
def hybridAmpInit (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) : HybridAmpState K M L where
  eps := Matrix.of fun _ _ ↦ ((2 ^ L : ℕ) : ℝ)⁻¹
  xHat := 0
  Qx := Matrix.of fun k _ ↦ ((2 ^ L : ℕ) : ℝ)⁻¹ * ρ k
  sHat := 0
  σSq := σSq₀

/-- Definitional unfolding of `hybridAmpInit`. -/
theorem hybridAmpInit_def (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) : hybridAmpInit K M L ρ σSq₀ =
    { eps := Matrix.of fun _ _ ↦ ((2 ^ L : ℕ) : ℝ)⁻¹, xHat := 0,
      Qx := Matrix.of fun k _ ↦ ((2 ^ L : ℕ) : ℝ)⁻¹ * ρ k, sHat := 0, σSq := σSq₀ } := by rfl

/-- Prior activation probability entry of `hybridAmpInit`. -/
@[simp, grind =]
theorem hybridAmpInit_eps (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) (k : Fin K)
    (j : Fin (2 ^ L)) : (hybridAmpInit K M L ρ σSq₀).eps k j = ((2 ^ L : ℕ) : ℝ)⁻¹ := by rfl

/-- Posterior mean entry of `hybridAmpInit`. -/
@[simp, grind =]
theorem hybridAmpInit_xHat (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) :
    (hybridAmpInit K M L ρ σSq₀).xHat = 0 := by rfl

/-- Posterior variance entry of `hybridAmpInit`. -/
@[simp, grind =]
theorem hybridAmpInit_Qx (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) (k : Fin K)
    (j : Fin (2 ^ L)) : (hybridAmpInit K M L ρ σSq₀).Qx k j = ((2 ^ L : ℕ) : ℝ)⁻¹ * ρ k := by rfl

/-- Residual state entry of `hybridAmpInit`. -/
@[simp, grind =]
theorem hybridAmpInit_sHat (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) :
    (hybridAmpInit K M L ρ σSq₀).sHat = 0 := by rfl

/-- Initial noise variance of `hybridAmpInit`. -/
@[simp, grind =]
theorem hybridAmpInit_σSq (K M L : ℕ) (ρ : Fin K → ℝ) (σSq₀ : ℝ) :
    (hybridAmpInit K M L ρ σSq₀).σSq = σSq₀ := by rfl

/-- When $1 \le L$, $\rho_k > 0$, and $\sigma^2_0 > 0$, `hybridAmpInit` satisfies the state
positivity invariants. -/
theorem hybridAmpInit_positivity {K M L : ℕ} (hL : 1 ≤ L) (ρ : Fin K → ℝ)
    (hρ : ∀ k, 0 < ρ k) {σSq₀ : ℝ} (hσ : 0 < σSq₀) :
    let st := hybridAmpInit K M L ρ σSq₀
    0 < st.σSq ∧ (∀ k j, 0 < st.Qx k j) ∧
      (∀ k j, 0 < st.eps k j ∧ st.eps k j < 1) := by
  intro st
  have h2L_ge : (2 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL)
  have heps_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ)⁻¹ := by positivity
  have heps_lt : ((2 ^ L : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨hσ, fun k _ ↦ mul_pos heps_pos (hρ k), fun _ _ ↦ ⟨heps_pos, heps_lt⟩⟩

/-- One complete iteration of the Hybrid AMP decoder with EM noise variance tuning, using the
dimensionally consistent antenna sum $\sum_{m=1}^M |s_{m,k}|^2 Q^s_{m,j}(t)$ for $Q^r_{k,j}(t)$. -/
def hybridAmpStep {K M L : ℕ} (S : Matrix (Fin M) (Fin K) ℂ)
    (Y : Matrix (Fin M) (Fin (2 ^ L)) ℂ) (ρ : Fin K → ℝ)
    (st : HybridAmpState K M L) : HybridAmpState K M L :=
  let Qp := Matrix.of fun m j ↦ ∑ k : Fin K, Complex.normSq (S m k) * st.Qx k j
  let pHat := Matrix.of fun m j ↦ (∑ k : Fin K, S m k * st.xHat k j) - (Qp m j : ℂ) * st.sHat m j
  let Qz := Matrix.of fun m j ↦ emOutputPostVar (Qp m j) st.σSq
  let zHat := Matrix.of fun m j ↦ emOutputPostMean (Y m j) (pHat m j) (Qp m j) st.σSq
  let Qs := Matrix.of fun m j ↦ (Qp m j)⁻¹ * (1 - (Qp m j)⁻¹ * Qz m j)
  let sHatNew := Matrix.of fun m j ↦ ((Qp m j)⁻¹ : ℂ) * (zHat m j - pHat m j)
  let Qr := Matrix.of fun k j ↦ (∑ m : Fin M, Complex.normSq (S m k) * Qs m j)⁻¹
  let rHat := Matrix.of fun k j ↦
    st.xHat k j + (Qr k j : ℂ) * ∑ m : Fin M, star (S m k) * sHatNew m j
  { eps := Matrix.of fun k j ↦
      hybridAmpPriorProb (hybridAmpLLR (2 ^ L) (ρ k) (fun i ↦ rHat k i) (fun i ↦ Qr k i) j),
    xHat := Matrix.of fun k j ↦ (hybridAmpPostMean (st.eps k j) (ρ k) (rHat k j) (Qr k j) : ℂ),
    Qx := Matrix.of fun k j ↦ hybridAmpPostVar (st.eps k j) (ρ k) (rHat k j) (Qr k j),
    sHat := sHatNew, σSq := emNoiseVarUpdate Y zHat Qz }

/-- Definitional unfolding of `hybridAmpStep`. -/
theorem hybridAmpStep_def {K M L : ℕ} (S : Matrix (Fin M) (Fin K) ℂ)
    (Y : Matrix (Fin M) (Fin (2 ^ L)) ℂ) (ρ : Fin K → ℝ) (st : HybridAmpState K M L) :
    hybridAmpStep S Y ρ st =
      let Qp := Matrix.of fun m j ↦ ∑ k : Fin K, Complex.normSq (S m k) * st.Qx k j
      let pHat := Matrix.of fun m j ↦
        (∑ k : Fin K, S m k * st.xHat k j) - (Qp m j : ℂ) * st.sHat m j
      let Qz := Matrix.of fun m j ↦ emOutputPostVar (Qp m j) st.σSq
      let zHat := Matrix.of fun m j ↦ emOutputPostMean (Y m j) (pHat m j) (Qp m j) st.σSq
      let Qs := Matrix.of fun m j ↦ (Qp m j)⁻¹ * (1 - (Qp m j)⁻¹ * Qz m j)
      let sHatNew := Matrix.of fun m j ↦ ((Qp m j)⁻¹ : ℂ) * (zHat m j - pHat m j)
      let Qr := Matrix.of fun k j ↦ (∑ m : Fin M, Complex.normSq (S m k) * Qs m j)⁻¹
      let rHat := Matrix.of fun k j ↦
        st.xHat k j + (Qr k j : ℂ) * ∑ m : Fin M, star (S m k) * sHatNew m j
      { eps := Matrix.of fun k j ↦
          hybridAmpPriorProb (hybridAmpLLR (2 ^ L) (ρ k) (fun i ↦ rHat k i) (fun i ↦ Qr k i) j),
        xHat := Matrix.of fun k j ↦
          (hybridAmpPostMean (st.eps k j) (ρ k) (rHat k j) (Qr k j) : ℂ),
        Qx := Matrix.of fun k j ↦ hybridAmpPostVar (st.eps k j) (ρ k) (rHat k j) (Qr k j),
        sHat := sHatNew, σSq := emNoiseVarUpdate Y zHat Qz } := by rfl

/-- Relative-change convergence predicate for `HybridAmpState` over all $K \times 2^L$ signal
entries or maximum iteration count $T_{\max}$. -/
def hybridAmpStopCondition {K L : ℕ} (tol : ℝ) (t Tmax : ℕ)
    (xHatPrev xHatNext : Matrix (Fin K) (Fin (2 ^ L)) ℂ) : Prop :=
  (∑ k : Fin K, ∑ j : Fin (2 ^ L), Complex.normSq (xHatNext k j - xHatPrev k j)) ≤
      tol * (∑ k : Fin K, ∑ j : Fin (2 ^ L), Complex.normSq (xHatPrev k j)) ∨
    Tmax < t

/-- Definitional unfolding of `hybridAmpStopCondition`. -/
@[simp, grind =]
theorem hybridAmpStopCondition_iff {K L : ℕ} (tol : ℝ) (t Tmax : ℕ)
    (xHatPrev xHatNext : Matrix (Fin K) (Fin (2 ^ L)) ℂ) :
    hybridAmpStopCondition tol t Tmax xHatPrev xHatNext ↔
      (∑ k : Fin K, ∑ j : Fin (2 ^ L), Complex.normSq (xHatNext k j - xHatPrev k j)) ≤
          tol * (∑ k : Fin K, ∑ j : Fin (2 ^ L), Complex.normSq (xHatPrev k j)) ∨
        Tmax < t := by rfl

/-- Strict positivity of all intermediate Hybrid GAMP variance matrices (`Q^p`, `Q^z`, `Q^s`,
`Q^r`) in Algorithm 1 when $\mathbf{S}$ has no zero rows or columns, $Q^x_{k,j} > 0$, and
$\sigma^2 > 0$. -/
theorem hybridAmpStep_variances_pos {K M L : ℕ}
    (S : Matrix (Fin M) (Fin K) ℂ) (hS_row : ∀ m : Fin M, ∃ k : Fin K, S m k ≠ 0)
    (hS_col : ∀ k : Fin K, ∃ m : Fin M, S m k ≠ 0)
    (Qx : Matrix (Fin K) (Fin (2 ^ L)) ℝ) (hQx : ∀ k j, 0 < Qx k j)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let Qp := Matrix.of fun m j ↦ ∑ k : Fin K, Complex.normSq (S m k) * Qx k j
    let Qz := Matrix.of fun m j ↦ emOutputPostVar (Qp m j) σSq
    let Qs := Matrix.of fun m j ↦ (Qp m j)⁻¹ * (1 - (Qp m j)⁻¹ * Qz m j)
    let Qr := Matrix.of fun k j ↦ (∑ m : Fin M, Complex.normSq (S m k) * Qs m j)⁻¹
    (∀ m j, 0 < Qp m j) ∧ (∀ m j, 0 < Qz m j) ∧ (∀ m j, 0 < Qs m j) ∧
      (∀ k j, 0 < Qr k j) := by
  intro Qp Qz Qs Qr
  have hQp_pos : ∀ m j, 0 < Qp m j := fun m j ↦ by
    obtain ⟨k0, hk0⟩ := hS_row m
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hQx k j).le)
      ⟨k0, Finset.mem_univ k0, mul_pos (Complex.normSq_pos.mpr hk0) (hQx k0 j)⟩
  have hQz_pos : ∀ m j, 0 < Qz m j := fun m j ↦ emOutputPostVar_pos (hQp_pos m j) hσ
  have hQs_pos : ∀ m j, 0 < Qs m j := fun m j ↦ by
    have hqp : 0 < Qp m j := hQp_pos m j
    have hsimp : Qs m j = (Qp m j + σSq)⁻¹ := by
      simp only [Qs, Qz, Matrix.of_apply, emOutputPostVar_def]
      have h1 : Qp m j ≠ 0 := hqp.ne'
      have h2 : Qp m j + σSq ≠ 0 := (add_pos hqp hσ).ne'
      field_simp; ring
    rw [hsimp]; exact inv_pos.mpr (add_pos hqp hσ)
  have hQr_pos : ∀ k j, 0 < Qr k j := fun k j ↦ by
    obtain ⟨m0, hm0⟩ := hS_col k
    exact inv_pos.mpr (Finset.sum_pos'
      (fun m _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hQs_pos m j).le)
      ⟨m0, Finset.mem_univ m0, mul_pos (Complex.normSq_pos.mpr hm0) (hQs_pos m0 j)⟩)
  exact ⟨hQp_pos, hQz_pos, hQs_pos, hQr_pos⟩

/-- Positivity invariance of `hybridAmpStep`: whenever $M > 0$, $\mathbf{S}$ has no identically
zero rows, $\rho_k \neq 0$, and the input state satisfies $\sigma^2 > 0$, $Q^x_{k,j} > 0$, and
$\epsilon_{k,j} \in (0, 1)$, all three invariants hold after one step. -/
theorem hybridAmpStep_preserves_positivity {K M L : ℕ} (hM : 0 < M)
    (S : Matrix (Fin M) (Fin K) ℂ) (hS_row : ∀ m : Fin M, ∃ k : Fin K, S m k ≠ 0)
    (Y : Matrix (Fin M) (Fin (2 ^ L)) ℂ)
    (ρ : Fin K → ℝ) (hρ : ∀ k, ρ k ≠ 0) (st : HybridAmpState K M L) (hσ : 0 < st.σSq)
    (hQx : ∀ k j, 0 < st.Qx k j) (heps : ∀ k j, 0 < st.eps k j ∧ st.eps k j < 1) :
    let st' := hybridAmpStep S Y ρ st
    0 < st'.σSq ∧ (∀ k j, 0 < st'.Qx k j) ∧ (∀ k j, 0 < st'.eps k j ∧ st'.eps k j < 1) := by
  rw [hybridAmpStep_def]; dsimp only
  have hQz_pos : ∀ m j, 0 < emOutputPostVar
      (∑ k : Fin K, Complex.normSq (S m k) * st.Qx k j) st.σSq := fun m j ↦ by
    obtain ⟨k0, hk0⟩ := hS_row m
    refine emOutputPostVar_pos (Finset.sum_pos'
      (fun k _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hQx k j).le)
      ⟨k0, Finset.mem_univ k0, mul_pos (Complex.normSq_pos.mpr hk0) (hQx k0 j)⟩) hσ
  refine ⟨emNoiseVarUpdate_pos hM (Nat.two_pow_pos L) Y _ _ fun m j ↦ hQz_pos m j, ?_, ?_⟩
  · intro k j; rw [Matrix.of_apply, hybridAmpPostVar_def]
    set qp : Fin M → ℝ := fun m ↦ ∑ k' : Fin K, Complex.normSq (S m k') * st.Qx k' j
    set qs : Fin M → ℝ := fun m ↦ (qp m)⁻¹ * (1 - (qp m)⁻¹ * emOutputPostVar (qp m) st.σSq)
    set qr : ℝ := (∑ m : Fin M, Complex.normSq (S m k) * qs m)⁻¹
    set rh : ℂ := st.xHat k j + (qr : ℂ) * ∑ m : Fin M, star (S m k) * (((qp m)⁻¹ : ℂ) *
      (emOutputPostMean (Y m j)
        ((∑ k' : Fin K, S m k' * st.xHat k' j) - (qp m : ℂ) * st.sHat m j) (qp m) st.σSq -
        ((∑ k' : Fin K, S m k' * st.xHat k' j) - (qp m : ℂ) * st.sHat m j)))
    set p : ℝ := hybridAmpPostProb (st.eps k j) (ρ k) rh qr
    obtain ⟨hp0, hp1⟩ := Set.mem_Ioo.mp
      (hybridAmpPostProb_mem_Ioo (Set.mem_Ioo.mpr (heps k j)) (ρ k) rh qr)
    have hpvar : 0 < p - p ^ 2 := by nlinarith
    exact mul_pos (sq_pos_of_ne_zero (hρ k)) hpvar
  · intro k j; rw [Matrix.of_apply]; exact hybridAmpPriorProb_mem_Ioo _

/-- MAP hard-thresholding map $\hat{\mathbf{X}} \mapsto \bar{\mathbf{X}}$ selecting, for each
user row $k$, an index $j$ maximizing $\mathrm{Re}(\hat{x}_{k,j})$ and setting
$\bar{x}_{k,j} = \rho_k$ at that index and $0$ elsewhere. -/
def hardThresholdMap {K N : ℕ} (xHat : Matrix (Fin K) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    Matrix (Fin K) (Fin N) ℂ :=
  match N with
  | 0 => 0
  | n + 1 => oneHotMatrix K (n + 1) (fun k ↦ (Finset.exists_max_image Finset.univ
      (fun j ↦ (xHat k j).re) Finset.univ_nonempty).choose) ρ

/-- Definitional unfolding of `hardThresholdMap` for $N = n + 1$. -/
theorem hardThresholdMap_def {K n : ℕ} (xHat : Matrix (Fin K) (Fin (n + 1)) ℂ) (ρ : Fin K → ℝ) :
    hardThresholdMap xHat ρ = oneHotMatrix K (n + 1) (fun k ↦ (Finset.exists_max_image Finset.univ
      (fun j ↦ (xHat k j).re) Finset.univ_nonempty).choose) ρ := by rfl

/-- When $0 < N$, `hardThresholdMap xHat ρ` equals `oneHotMatrix K N wHat ρ` for an explicit
row-wise argmax codeword assignment `wHat : Fin K → Fin N`. -/
theorem hardThresholdMap_eq_oneHotMatrix {K N : ℕ} (hN : 0 < N)
    (xHat : Matrix (Fin K) (Fin N) ℂ) (ρ : Fin K → ℝ) :
    ∃ wHat : Fin K → Fin N, hardThresholdMap xHat ρ = oneHotMatrix K N wHat ρ ∧
      ∀ (k : Fin K) (j : Fin N), (xHat k j).re ≤ (xHat k (wHat k)).re := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  refine ⟨fun k ↦ (Finset.exists_max_image Finset.univ (fun j ↦ (xHat k j).re)
    Finset.univ_nonempty).choose, rfl, fun k j ↦ ?_⟩
  exact (Finset.exists_max_image Finset.univ (fun j' ↦ (xHat k j').re)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

end HybridAmpAlgorithm

section ConcreteRegimeAndErrataWitnesses

/-- Concrete $M = K = 2^L = 2$ counterexample for `README.md#formalization-notes` (Algorithm 1, Line
15): even when
dimensions coincide so $|s_{m,j}|^2$ is well-typed, the printed sum
$(\sum_{k'=1}^K |s_{m,j}|^2 Q^s_{m,j})^{-1}$ disagrees strictly with the GAMP antenna sum
$(\sum_{m'=1}^M |s_{m',k}|^2 Q^s_{m',j})^{-1}$ for every choice of $m \in \mathrm{Fin}\,2$. -/
theorem errata_alg1_line15_index_counterexample :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℂ) (Qs : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ m, ∃ k, S m k ≠ 0) ∧ (∀ k, ∃ m, S m k ≠ 0) ∧ (∀ m j, 0 < Qs m j) ∧
      ∀ m₀ : Fin 2,
        (∑ _k' : Fin 2, Complex.normSq (S m₀ 0) * Qs m₀ 0)⁻¹ ≠
          (∑ m' : Fin 2, Complex.normSq (S m' 1) * Qs m' 0)⁻¹ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2], ![1, 3]]
  let Qs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  refine ⟨S, Qs, ?_, ?_, ?_, ?_⟩
  · intro m; refine ⟨0, ?_⟩; fin_cases m <;> simp [S]
  · intro k; refine ⟨0, ?_⟩; fin_cases k <;> simp [S]
  · intro m j; fin_cases m <;> fin_cases j <;> norm_num [Qs]
  · intro m₀; fin_cases m₀ <;> norm_num [S, Qs, Fin.sum_univ_two]

/-- Concrete counterexample for `README.md#formalization-notes` (Algorithm 1, Line 23, `a.tex:447`):
(1) for `xHatPrev = ![![1, 0, 0, 0]]`, `xHatNext = ![![10, 0, 0, 0]]`, and `tol = 1 / 100`
at iteration `t = 1 ≤ 50 = Tmax`, the literal `>` stopping rule triggers on a large step while
`¬ hybridAmpStopCondition tol 1 50 xHatPrev xHatNext`; and
(2) truncating columns to `m : Fin 2` ($M = 2 < 2^L = 4$) yields `0 ≤ tol * 1` on
`xHatCol2 = ![![1, 0, 10, 0]]`, ignoring changes in columns $j \ge M$. -/
theorem errata_alg1_line23_stopCondition_counterexample :
    let tol : ℝ := 1 / 100
    let xHatPrev : Matrix (Fin 1) (Fin (2 ^ 2)) ℂ := Matrix.of ![![1, 0, 0, 0]]
    let xHatNext : Matrix (Fin 1) (Fin (2 ^ 2)) ℂ := Matrix.of ![![10, 0, 0, 0]]
    let xHatCol2 : Matrix (Fin 1) (Fin (2 ^ 2)) ℂ := Matrix.of ![![1, 0, 10, 0]]
    (tol * (∑ k : Fin 1, ∑ j : Fin (2 ^ 2), Complex.normSq (xHatPrev k j)) <
        ∑ k : Fin 1, ∑ j : Fin (2 ^ 2), Complex.normSq (xHatNext k j - xHatPrev k j)) ∧
      ¬ hybridAmpStopCondition tol 1 50 xHatPrev xHatNext ∧
      ((∑ k : Fin 1, ∑ m : Fin 2,
          Complex.normSq (xHatCol2 k ⟨m.1, by omega⟩ - xHatPrev k ⟨m.1, by omega⟩)) ≤
        tol * (∑ k : Fin 1, ∑ m : Fin 2, Complex.normSq (xHatPrev k ⟨m.1, by omega⟩))) ∧
      ¬ hybridAmpStopCondition tol 1 50 xHatPrev xHatCol2 := by
  intro tol xHatPrev xHatNext xHatCol2
  rw [hybridAmpStopCondition_iff, hybridAmpStopCondition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [tol, xHatPrev, xHatNext, xHatCol2, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    norm_num

/-- Non-degenerate intended-domain witness in the Section VI concrete simulation regime
($K = 500, B = 100, L_0 = 16, L = 2, n = 500, M = 90$), verifying channel non-degeneracy,
Hybrid AMP positivity preservation, MAP hard thresholding with codeword collisions, total channel
uses $T_{\mathrm{tot}} = 668$, spectral efficiency $\mu_{\mathrm{tot}}^{(p)} = 12500 / 167$, and
Phase 1 vs. Phase 2 complexity scaling. -/
theorem intendedDomain_concrete_regime_witness :
    ∃ (S : Matrix (Fin 90) (Fin 500) ℂ) (Y : Matrix (Fin 90) (Fin (2 ^ 2)) ℂ)
      (ρ : Fin 500 → ℝ) (wHat : Fin 500 → Fin (2 ^ 2)),
      (∀ m : Fin 90, ∃ k : Fin 500, S m k ≠ 0) ∧
      (∀ k : Fin 500, ∃ m : Fin 90, S m k ≠ 0) ∧
      (∀ k : Fin 500, 0 < ρ k) ∧
      let st0 := hybridAmpInit 500 90 2 ρ (1 / 100)
      let st1 := hybridAmpStep S Y ρ st0
      (0 < st1.σSq ∧ (∀ k j, 0 < st1.Qx k j) ∧ (∀ k j, 0 < st1.eps k j ∧ st1.eps k j < 1)) ∧
      hardThresholdMap st1.xHat ρ = oneHotMatrix 500 (2 ^ 2) wHat ρ ∧
      ¬ Function.Injective wHat ∧ twoPhaseChannelUses 500 100 16 2 = 668 ∧
      twoPhaseSpectralEfficiency 500 500 100 16 2 = 12500 / 167 ∧
      ((100 : ℝ) - 16) / 16 * (2 : ℝ) ^ 16 > ((100 : ℝ) - 16) / 2 * (2 : ℝ) ^ 2 := by
  let S : Matrix (Fin 90) (Fin 500) ℂ :=
    Matrix.of fun m k ↦ if (m : ℕ) = (k : ℕ) % 90 then 1 else 0
  let Y : Matrix (Fin 90) (Fin (2 ^ 2)) ℂ := 0
  let ρ : Fin 500 → ℝ := fun _ ↦ 1
  have hS_row : ∀ m : Fin 90, ∃ k : Fin 500, S m k ≠ 0 := fun m ↦
    ⟨⟨m.1, by omega⟩, by simp [S, Nat.mod_eq_of_lt m.2]⟩
  have hS_col : ∀ k : Fin 500, ∃ m : Fin 90, S m k ≠ 0 := fun k ↦
    ⟨⟨k.1 % 90, Nat.mod_lt _ (by norm_num)⟩, by simp [S]⟩
  obtain ⟨hσ0, hQx0, heps0⟩ := hybridAmpInit_positivity (K := 500) (M := 90) (L := 2)
    (by norm_num) ρ (fun _ ↦ zero_lt_one) (by norm_num : (0 : ℝ) < 1 / 100)
  have hstep := hybridAmpStep_preserves_positivity (K := 500) (M := 90) (L := 2)
    (by norm_num) S hS_row Y ρ (fun _ ↦ one_ne_zero)
    (hybridAmpInit 500 90 2 ρ (1 / 100)) hσ0 hQx0 heps0
  obtain ⟨wHat, hwHat, _⟩ := hardThresholdMap_eq_oneHotMatrix (K := 500) (N := 2 ^ 2) (by norm_num)
    (hybridAmpStep S Y ρ (hybridAmpInit 500 90 2 ρ (1 / 100))).xHat ρ
  refine ⟨S, Y, ρ, wHat, hS_row, hS_col, fun _ ↦ zero_lt_one, hstep, hwHat, ?_, ?_, ?_, ?_⟩
  · intro hinj; have hle := Fintype.card_le_of_injective wHat hinj; simp at hle
  · norm_num [twoPhaseChannelUses_def]
  · norm_num [twoPhaseSpectralEfficiency_def, twoPhaseChannelUses_def]
  · exact phaseOneComplexity_gt_phaseTwoComplexity (B := 100) (L₀ := 16) (L := 2)
      (by norm_num) (by norm_num) (by norm_num) (by decide)

end ConcreteRegimeAndErrataWitnesses

end Papers.arxiv_2306_15193

end
