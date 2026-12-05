/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Swati
Bhattacharya, K. V. S. Hari, and Yonina C. Eldar, "Unfolding for Joint Channel Estimation and Symbol
Detection in MIMO Communication Systems", arXiv:2308.08917 (v1), https://arxiv.org/abs/2308.08917v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08917/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.KacMurdockSzego
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2308_08917.SystemModel
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Pilot Designs, Kronecker Rayleigh Channels, SNR, and BER Metrics

Formalizes the pilot orthogonalities, Kronecker spatially correlated Rayleigh fading channel model,
proper complex Gaussian second-moment identities, Signal-to-Noise Ratio (SNR) formula, and
`4`-QAM bit-error-rate (BER) metric of `arXiv:2308.08917v1` (Bhattacharya, Hari, and Eldar):

1. **Orthogonal DFT and unit-impulse pilot matrices
   (`Papers.arxiv_2308_08917.dftPilotMatrix`, `Papers.arxiv_2308_08917.oneHotPilotMatrix`,
   `Papers.arxiv_2308_08917.dftPilotMatrix_mul_conjTranspose`,
   `Papers.arxiv_2308_08917.oneHotPilotMatrix_mul_conjTranspose`,
   `Papers.arxiv_2308_08917.orthogonal_pilot_mmse_init`)**: proves row-orthogonality
   `X_t * X_tᴴ = 1` for normalized DFT and one-antenna-at-a-time impulse pilots of optimal length
   `T_t = K` and simplifies the initial linear MMSE channel estimator.
2. **Receiver correlation matrix `R_r` and Kronecker channel model
   (`Papers.arxiv_2308_08917.rxCorrelationMatrix`, `Papers.arxiv_2308_08917.rxCorrelationSqrt`,
   `Papers.arxiv_2308_08917.kroneckerChannel`)**: establishes positive semidefiniteness for
   `|ρ_c| ≤ 1`, strict positive definiteness for `|ρ_c| < 1`, unit trace `tr(R_r) = N`, Hermitian
   square-root factorization `R_r^{1/2} * (R_r^{1/2})ᴴ = R_r`, and specialization at `R_t = I_K`.
3. **Proper complex Gaussian channel/noise laws and SNR identity
   (`Papers.arxiv_2308_08917.iidComplexGaussianMatrixMeasure`,
   `Papers.arxiv_2308_08917.correlatedChannelMeasure`,
   `Papers.arxiv_2308_08917.uniformQamMatrixMeasure`, `Papers.arxiv_2308_08917.mimoDataSnr`,
   `Papers.arxiv_2308_08917.snr_eq_qamAvgEnergy_div_noiseVar`)**: proves entrywise covariance
   orthogonality, expected squared Frobenius norms `𝔼[‖V_d‖_F^2] = N * T_d * σ_v^2` and
   `𝔼[‖H * X_d‖_F^2] = N * σ_h^2 * ‖X_d‖_F^2` (both i.i.d. and receiver-correlated), and derives
   `SNR = E_s / σ_v^2` under `σ_h^2 = 1 / K`.
4. **`4`-QAM sign bit demapper and Bit Error Rate (`Papers.arxiv_2308_08917.qpskBits`,
   `Papers.arxiv_2308_08917.qpskBer`)**: proves bijectivity of `qpskBits` on `4`-QAM, bounds
   `0 ≤ qpskBer ≤ 1`, symmetry, and exact zero-BER characterization under hard slicing.

## Main declarations

- `Papers.arxiv_2308_08917.dftPilotMatrix`, `Papers.arxiv_2308_08917.oneHotPilotMatrix`,
  `Papers.arxiv_2308_08917.dftPilotMatrix_mul_conjTranspose`,
  `Papers.arxiv_2308_08917.oneHotPilotMatrix_mul_conjTranspose`,
  `Papers.arxiv_2308_08917.orthogonal_pilot_gram_inv`,
  `Papers.arxiv_2308_08917.orthogonal_pilot_mmse_init`: pilot matrices and MMSE initialization.
- `Papers.arxiv_2308_08917.rxCorrelationMatrix`, `Papers.arxiv_2308_08917.rxCorrelationSqrt`,
  `Papers.arxiv_2308_08917.kroneckerChannel`,
  `Papers.arxiv_2308_08917.posDef_rxCorrelationMatrix`,
  `Papers.arxiv_2308_08917.rxCorrelationSqrt_mul_conjTranspose_self`: exponential receiver
  correlation and Kronecker channel factorization.
- `Papers.arxiv_2308_08917.iidComplexGaussianMatrixMeasure`,
  `Papers.arxiv_2308_08917.correlatedChannelMeasure`,
  `Papers.arxiv_2308_08917.uniformQamMatrixMeasure`, `Papers.arxiv_2308_08917.mimoDataSnr`,
  `Papers.arxiv_2308_08917.integral_norm_sq_iidComplexGaussianMatrixMeasure`,
  `Papers.arxiv_2308_08917.integral_correlatedChannel_mul_norm_sq`,
  `Papers.arxiv_2308_08917.snr_eq_qamAvgEnergy_div_noiseVar`: proper complex Gaussian matrix
  moments and the SNR identity.
- `Papers.arxiv_2308_08917.qpskBits`, `Papers.arxiv_2308_08917.qpskBer`,
  `Papers.arxiv_2308_08917.bijOn_qpskBits_qamConstellation_four`,
  `Papers.arxiv_2308_08917.qpskBer_qamHardSlice_eq_zero_iff`: `4`-QAM demapping and BER metric.

## Source correspondence

- `arXiv:2308.08917v1` (`doubleColumn_finalJournal_ver1.tex`):
  - Section II (lines 161–171): i.i.d. Rayleigh fading channel, Kronecker correlated channel
    $\mathbf{H} = \mathbf{R}_r^{1/2}\mathbf{H}_w\mathbf{R}_t^{1/2}$, and circularly symmetric
    complex white Gaussian noise.
  - Section VI-A (lines 522–542), Eqs. (22)–(23): DFT and one-antenna-at-a-time pilot structures
    ($T_t = K$), $4$-QAM average symbol energy $E_s = 2$, exponential receiver correlation matrix
    $\mathbf{R}_r$ in Eq. (22) with $\mathbf{R}_t = \mathbf{I}_K$, BER metric, and the SNR
    identity $\mathrm{SNR} = \mathbb{E}[\|\mathbf{H}\mathbf{X}_d\|_F^2] /
    \mathbb{E}[\|\mathbf{V}_d\|_F^2] = E_s / \sigma_v^2$ in Eq. (23).

## Formalization Notes

- In Eq. (22) (lines 528–533), the receiver correlation matrix $\mathbf{R}_r$ is printed with
  bottom-left and top-right exponents $\rho_c^{K-1}$ (matching user count $K$ rather than BS antenna
  count $N$), even though $\mathbf{H} \in \mathbb{C}^{N \times K}$ and
  $\mathbf{H} = \mathbf{R}_r^{1/2}\mathbf{H}_w\mathbf{R}_t^{1/2}$ with $\mathbf{R}_t = \mathbf{I}_K$
  requires $\mathbf{R}_r \in \mathbb{C}^{N \times N}$ when $N \ne K$ (such as the $32 \times 16$
  correlated-channel experiments in Section VI-B). `Papers.arxiv_2308_08917.rxCorrelationMatrix`
  uses the dimensionally consistent $N \times N$ Kac–Murdock–Szegő matrix and coincides verbatim
  with Eq. (22) whenever $N = K$.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_08917

/-! ### Orthogonal DFT and unit-impulse pilot structures -/

/-- Scaled `K × K` Discrete Fourier Transform pilot matrix `scale • F_K` for optimal pilot length
`T_t = K`. -/
noncomputable def dftPilotMatrix (K : ℕ) (scale : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  scale • Matrix.dftMatrix K

/-- Definitional formula for `dftPilotMatrix`. -/
theorem dftPilotMatrix_def (K : ℕ) (scale : ℂ) :
    dftPilotMatrix K scale = scale • Matrix.dftMatrix K := by rfl

@[simp]
theorem dftPilotMatrix_apply (K : ℕ) (scale : ℂ) (i j : Fin K) :
    dftPilotMatrix K scale i j = scale * Matrix.dftMatrix K i j := by rfl

/-- Row-orthogonality of the normalized `K × K` DFT matrix for `K ≠ 0`. -/
theorem dftMatrix_mul_conjTranspose (K : ℕ) [NeZero K] :
    Matrix.dftMatrix K * (Matrix.dftMatrix K)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup K))

/-- Row-orthogonality of the scaled DFT pilot matrix:
`(scale • F_K) * (scale • F_K)ᴴ = ‖scale‖ ^ 2 • 1`. -/
theorem dftPilotMatrix_mul_conjTranspose (K : ℕ) [NeZero K] (scale : ℂ) :
    dftPilotMatrix K scale * (dftPilotMatrix K scale)ᴴ = ((‖scale‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [dftPilotMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, dftMatrix_mul_conjTranspose K, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Unitary DFT pilot orthogonality `X_t * X_tᴴ = 1` at unit scale. -/
theorem dftPilotMatrix_one_mul_conjTranspose (K : ℕ) [NeZero K] :
    dftPilotMatrix K 1 * (dftPilotMatrix K 1)ᴴ = 1 := by
  simp [dftPilotMatrix_mul_conjTranspose]

/-- Unit-impulse pilot matrix `X_t = I_K` in which one user transmits at each of the `T_t = K`
pilot instants while all remaining users are silent. -/
def oneHotPilotMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  1

/-- Definitional formula for `oneHotPilotMatrix`. -/
theorem oneHotPilotMatrix_def (K : ℕ) :
    oneHotPilotMatrix K = 1 := by rfl

@[simp]
theorem oneHotPilotMatrix_apply (K : ℕ) (i j : Fin K) :
    oneHotPilotMatrix K i j = if i = j then 1 else 0 := by
  simp [oneHotPilotMatrix, Matrix.one_apply]

/-- Row-orthogonality of the unit-impulse pilot matrix `X_t * X_tᴴ = 1`. -/
theorem oneHotPilotMatrix_mul_conjTranspose (K : ℕ) :
    oneHotPilotMatrix K * (oneHotPilotMatrix K)ᴴ = 1 := by
  rw [oneHotPilotMatrix_def]
  simp

/-- Closed-form regularized pilot Gram inverse `(X_t * X_tᴴ + γ • 1)⁻¹ = (1 + γ)⁻¹ • 1` whenever
`X_t * X_tᴴ = 1` and `1 + γ ≠ 0`. -/
theorem orthogonal_pilot_gram_inv {K T_t : ℕ} (X_t : Matrix (Fin K) (Fin T_t) ℂ)
    (hX : X_t * X_tᴴ = 1) {γ : ℂ} (hγ : 1 + γ ≠ 0) :
    (X_t * X_tᴴ + γ • 1)⁻¹ = (1 + γ)⁻¹ • 1 := by
  have hsum : X_t * X_tᴴ + γ • (1 : Matrix (Fin K) (Fin K) ℂ) = (1 + γ) • 1 := by
    rw [hX, add_smul, one_smul]
  rw [hsum]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hγ, one_smul]

/-- Closed-form linear MMSE initial channel estimate
`Y_t * X_tᴴ * (X_t * X_tᴴ + γ • 1)⁻¹ = (1 + γ)⁻¹ • (Y_t * X_tᴴ)` under orthonormal pilots. -/
theorem orthogonal_pilot_mmse_init {N K T_t : ℕ} (Y_t : Matrix (Fin N) (Fin T_t) ℂ)
    (X_t : Matrix (Fin K) (Fin T_t) ℂ) (hX : X_t * X_tᴴ = 1) {γ : ℂ} (hγ : 1 + γ ≠ 0) :
    Y_t * X_tᴴ * (X_t * X_tᴴ + γ • 1)⁻¹ = (1 + γ)⁻¹ • (Y_t * X_tᴴ) := by
  rw [orthogonal_pilot_gram_inv X_t hX hγ, Matrix.mul_smul, Matrix.mul_one]

/-! ### Receiver antenna correlation matrix and Kronecker channel model -/

/-- Exponentially correlated receiver antenna correlation matrix `R_r ∈ ℂ^{N × N}` with
`(i, j)`-entry `ρ_c ^ |i - j|`, instantiated via `Matrix.kacMurdockSzego N (ρ_c : ℂ)`. -/
def rxCorrelationMatrix (N : ℕ) (ρ_c : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.kacMurdockSzego N (ρ_c : ℂ)

/-- Definitional formula for `rxCorrelationMatrix`. -/
theorem rxCorrelationMatrix_def (N : ℕ) (ρ_c : ℝ) :
    rxCorrelationMatrix N ρ_c = Matrix.kacMurdockSzego N (ρ_c : ℂ) := by rfl

@[simp]
theorem rxCorrelationMatrix_apply (N : ℕ) (ρ_c : ℝ) (i j : Fin N) :
    rxCorrelationMatrix N ρ_c i j = (ρ_c : ℂ) ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by rfl

/-- Zero correlation coefficient yields the identity receiver correlation matrix `R_r = I_N`. -/
@[simp]
theorem rxCorrelationMatrix_zero (N : ℕ) :
    rxCorrelationMatrix N 0 = 1 := by
  rw [rxCorrelationMatrix_def, Complex.ofReal_zero, Matrix.kacMurdockSzego_zero]

/-- Every diagonal entry of `rxCorrelationMatrix N ρ_c` equals `1`. -/
theorem rxCorrelationMatrix_diag (N : ℕ) (ρ_c : ℝ) (i : Fin N) :
    rxCorrelationMatrix N ρ_c i i = 1 := by
  rw [rxCorrelationMatrix_def, Matrix.kacMurdockSzego_diag]

/-- The trace of `rxCorrelationMatrix N ρ_c` equals `N`. -/
@[simp]
theorem trace_rxCorrelationMatrix (N : ℕ) (ρ_c : ℝ) :
    (rxCorrelationMatrix N ρ_c).trace = (N : ℂ) := by
  simp [Matrix.trace]

/-- For `|ρ_c| ≤ 1`, `rxCorrelationMatrix N ρ_c` is Hermitian positive semidefinite. -/
theorem posSemidef_rxCorrelationMatrix (N : ℕ) {ρ_c : ℝ} (hρ : |ρ_c| ≤ 1) :
    (rxCorrelationMatrix N ρ_c).PosSemidef :=
  Matrix.posSemidef_kacMurdockSzego_of_abs_le_one N hρ

/-- For `|ρ_c| < 1`, `rxCorrelationMatrix N ρ_c` is Hermitian positive definite. -/
theorem posDef_rxCorrelationMatrix (N : ℕ) {ρ_c : ℝ} (hρ : |ρ_c| < 1) :
    (rxCorrelationMatrix N ρ_c).PosDef :=
  Matrix.posDef_kacMurdockSzego N hρ

/-- Principal Hermitian square root `R_r^{1/2}` of the receiver antenna correlation matrix via
the continuous functional calculus `CFC.sqrt`. -/
noncomputable def rxCorrelationSqrt (N : ℕ) (ρ_c : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  CFC.sqrt (rxCorrelationMatrix N ρ_c)

/-- Definitional formula for `rxCorrelationSqrt`. -/
theorem rxCorrelationSqrt_def (N : ℕ) (ρ_c : ℝ) :
    rxCorrelationSqrt N ρ_c = CFC.sqrt (rxCorrelationMatrix N ρ_c) := by rfl

/-- `rxCorrelationSqrt N ρ_c` is Hermitian for every `N` and `ρ_c`. -/
theorem isHermitian_rxCorrelationSqrt (N : ℕ) (ρ_c : ℝ) :
    (rxCorrelationSqrt N ρ_c).IsHermitian := by
  rw [rxCorrelationSqrt_def]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian

/-- For `|ρ_c| ≤ 1`,
`rxCorrelationSqrt N ρ_c * rxCorrelationSqrt N ρ_c = rxCorrelationMatrix N ρ_c`. -/
theorem rxCorrelationSqrt_mul_self (N : ℕ) {ρ_c : ℝ} (hρ : |ρ_c| ≤ 1) :
    rxCorrelationSqrt N ρ_c * rxCorrelationSqrt N ρ_c = rxCorrelationMatrix N ρ_c := by
  rw [rxCorrelationSqrt_def]
  exact CFC.sqrt_mul_sqrt_self _ (posSemidef_rxCorrelationMatrix N hρ).nonneg

/-- Hermitian square-root factorization `R_r^{1/2} * (R_r^{1/2})ᴴ = R_r` for `|ρ_c| ≤ 1`. -/
theorem rxCorrelationSqrt_mul_conjTranspose_self (N : ℕ) {ρ_c : ℝ} (hρ : |ρ_c| ≤ 1) :
    rxCorrelationSqrt N ρ_c * (rxCorrelationSqrt N ρ_c)ᴴ = rxCorrelationMatrix N ρ_c := by
  rw [(isHermitian_rxCorrelationSqrt N ρ_c).eq, rxCorrelationSqrt_mul_self N hρ]

/-- At `ρ_c = 0`, `rxCorrelationSqrt N 0 = 1`. -/
@[simp]
theorem rxCorrelationSqrt_zero (N : ℕ) :
    rxCorrelationSqrt N 0 = 1 := by
  rw [rxCorrelationSqrt_def, rxCorrelationMatrix_zero, CFC.sqrt_one]

/-- Squared Frobenius norm of `rxCorrelationSqrt N ρ_c` equals `N` whenever `|ρ_c| ≤ 1`. -/
theorem frobenius_norm_sq_rxCorrelationSqrt (N : ℕ) {ρ_c : ℝ} (hρ : |ρ_c| ≤ 1) :
    ‖rxCorrelationSqrt N ρ_c‖ ^ 2 = (N : ℝ) := by
  have hinner : (⟪rxCorrelationSqrt N ρ_c, rxCorrelationSqrt N ρ_c⟫_ℂ).re =
      ‖rxCorrelationSqrt N ρ_c‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← hinner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    (isHermitian_rxCorrelationSqrt N ρ_c).eq, rxCorrelationSqrt_mul_self N hρ,
    trace_rxCorrelationMatrix]
  simp

/-- Kronecker spatially correlated MIMO channel `H = R_r^{1/2} * H_w * R_t^{1/2}` formed from
receiver correlation `R_r`, transmitter correlation `R_t`, and white channel `H_w`. -/
noncomputable def kroneckerChannel {N K : ℕ} (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin K) (Fin K) ℂ) (H_w : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  CFC.sqrt R_r * H_w * CFC.sqrt R_t

/-- Definitional formula for `kroneckerChannel`. -/
theorem kroneckerChannel_def {N K : ℕ} (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin K) (Fin K) ℂ) (H_w : Matrix (Fin N) (Fin K) ℂ) :
    kroneckerChannel R_r R_t H_w = CFC.sqrt R_r * H_w * CFC.sqrt R_t := by rfl

/-- When transmitter antennas are uncorrelated (`R_t = 1`), `kroneckerChannel R_r 1 H_w` reduces
to `CFC.sqrt R_r * H_w`. -/
@[simp]
theorem kroneckerChannel_right_one {N K : ℕ} (R_r : Matrix (Fin N) (Fin N) ℂ)
    (H_w : Matrix (Fin N) (Fin K) ℂ) :
    kroneckerChannel R_r 1 H_w = CFC.sqrt R_r * H_w := by
  rw [kroneckerChannel_def, CFC.sqrt_one, Matrix.mul_one]

/-- When both receiver and transmitter correlations are `1`, `kroneckerChannel 1 1 H_w = H_w`. -/
theorem kroneckerChannel_one_one {N K : ℕ} (H_w : Matrix (Fin N) (Fin K) ℂ) :
    kroneckerChannel 1 1 H_w = H_w := by
  rw [kroneckerChannel_right_one, CFC.sqrt_one, Matrix.one_mul]

/-! ### Proper complex Gaussian matrix measures and second moments -/

private lemma integrable_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ha_int.add hs_int

private lemma integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int hs_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_vecToMatrix (m n : ℕ) :
    Measurable (fun f : (Fin m × Fin n) → ℂ ↦ Matrix.of fun i j ↦ f (i, j)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)

private lemma measurable_matrixEntry (m n : ℕ) (i : Fin m) (j : Fin n) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma posSemidef_scalar_one {ι : Type*} [DecidableEq ι] {σ_sq : ℝ}
    (hσ : 0 ≤ σ_sq) : ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  refine Matrix.PosSemidef.diagonal fun _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  exact RCLike.ofReal_nonneg.mpr hσ

/-- Centered i.i.d. proper complex Gaussian distribution on `m × n` matrices with entrywise
variance `σ_sq`, constructed as the pushforward of `properComplexGaussianMeasure 0 (σ_sq • 1)`. -/
noncomputable def iidComplexGaussianMatrixMeasure (m n : ℕ) (σ_sq : ℝ) :
    MeasureTheory.Measure (Matrix (Fin m) (Fin n) ℂ) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : (Fin m × Fin n) → ℂ)
      ((σ_sq : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ))).map
    (fun f ↦ Matrix.of fun i j ↦ f (i, j))

/-- Definitional formula for `iidComplexGaussianMatrixMeasure`. -/
theorem iidComplexGaussianMatrixMeasure_def (m n : ℕ) (σ_sq : ℝ) :
    iidComplexGaussianMatrixMeasure m n σ_sq =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : (Fin m × Fin n) → ℂ)
          ((σ_sq : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ))).map
        (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := by rfl

/-- `iidComplexGaussianMatrixMeasure m n σ_sq` is a probability measure for all `m, n, σ_sq`. -/
instance isProbabilityMeasure_iidComplexGaussianMatrixMeasure (m n : ℕ) (σ_sq : ℝ) :
    MeasureTheory.IsProbabilityMeasure (iidComplexGaussianMatrixMeasure m n σ_sq) :=
  (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    (measurable_vecToMatrix m n).aemeasurable).mpr inferInstance

/-- Entrywise second-moment orthogonality of i.i.d. proper complex Gaussian matrices:
`𝔼[H i₁ k₁ * star (H i₂ k₂)] = σ_sq` when `(i₁, k₁) = (i₂, k₂)` and `0` otherwise. -/
theorem integral_entry_mul_conj_iidComplexGaussianMatrixMeasure {N K : ℕ} {σ_sq : ℝ}
    (hσ : 0 ≤ σ_sq) (i₁ i₂ : Fin N) (k₁ k₂ : Fin K) :
    ∫ H, H i₁ k₁ * star (H i₂ k₂) ∂(iidComplexGaussianMatrixMeasure N K σ_sq) =
      if i₁ = i₂ ∧ k₁ = k₂ then (σ_sq : ℂ) else 0 := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ H i₁ k₁ * star (H i₂ k₂))
      (iidComplexGaussianMatrixMeasure N K σ_sq) :=
    ((measurable_matrixEntry N K i₁ k₁).mul
      (continuous_star.measurable.comp (measurable_matrixEntry N K i₂ k₂))).aestronglyMeasurable
  rw [iidComplexGaussianMatrixMeasure_def,
    MeasureTheory.integral_map (measurable_vecToMatrix N K).aemeasurable hmeas]
  have hsub : ∀ f : (Fin N × Fin K) → ℂ,
      (Matrix.of fun i j ↦ f (i, j)) i₁ k₁ * star ((Matrix.of fun i j ↦ f (i, j)) i₂ k₂) =
        (f (i₁, k₁) - (0 : (Fin N × Fin K) → ℂ) (i₁, k₁)) *
          star (f (i₂, k₂) - (0 : (Fin N × Fin K) → ℂ) (i₂, k₂)) := fun f ↦ by
    simp
  simp_rw [hsub]
  rw [TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0
    (posSemidef_scalar_one hσ) (i₁, k₁) (i₂, k₂)]
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  split_ifs <;> simp

/-- Entrywise second moment `𝔼[‖H i k‖ ^ 2] = σ_sq` for i.i.d. proper complex Gaussian matrices. -/
theorem integral_entry_norm_sq_iidComplexGaussianMatrixMeasure {N K : ℕ} {σ_sq : ℝ}
    (hσ : 0 ≤ σ_sq) (i : Fin N) (k : Fin K) :
    ∫ H, ‖H i k‖ ^ 2 ∂(iidComplexGaussianMatrixMeasure N K σ_sq) = σ_sq := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H i k‖ ^ 2)
      (iidComplexGaussianMatrixMeasure N K σ_sq) :=
    ((measurable_matrixEntry N K i k).norm.pow_const 2).aestronglyMeasurable
  rw [iidComplexGaussianMatrixMeasure_def,
    MeasureTheory.integral_map (measurable_vecToMatrix N K).aemeasurable hmeas]
  have hsub : ∀ f : (Fin N × Fin K) → ℂ,
      ‖(Matrix.of fun i j ↦ f (i, j)) i k‖ ^ 2 =
        ‖f (i, k) - (0 : (Fin N × Fin K) → ℂ) (i, k)‖ ^ 2 := fun f ↦ by
    simp
  simp_rw [hsub]
  rw [TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
    (posSemidef_scalar_one hσ) (i, k)]
  simp

private lemma integrable_entry_mul_conj_iid (N K : ℕ) (σ_sq : ℝ) (i₁ i₂ : Fin N) (k₁ k₂ : Fin K) :
    MeasureTheory.Integrable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ H i₁ k₁ * star (H i₂ k₂))
      (iidComplexGaussianMatrixMeasure N K σ_sq) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ H i₁ k₁ * star (H i₂ k₂))
      (iidComplexGaussianMatrixMeasure N K σ_sq) :=
    ((measurable_matrixEntry N K i₁ k₁).mul
      (continuous_star.measurable.comp (measurable_matrixEntry N K i₂ k₂))).aestronglyMeasurable
  rw [iidComplexGaussianMatrixMeasure_def,
    MeasureTheory.integrable_map_measure hmeas (measurable_vecToMatrix N K).aemeasurable]
  have hcov : ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ)) =
      σ_sq • (1 : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ) := by
    ext a b
    simp [Complex.real_smul]
  rw [hcov]
  dsimp only [Function.comp_def, Matrix.of_apply]
  simpa using TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
    (0 : (Fin N × Fin K) → ℂ) (σ_sq • 1) (i₁, k₁) (i₂, k₂)

private lemma integrable_entry_norm_sq_iid (N K : ℕ) (σ_sq : ℝ) (i : Fin N) (k : Fin K) :
    MeasureTheory.Integrable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H i k‖ ^ 2)
      (iidComplexGaussianMatrixMeasure N K σ_sq) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H i k‖ ^ 2)
      (iidComplexGaussianMatrixMeasure N K σ_sq) :=
    ((measurable_matrixEntry N K i k).norm.pow_const 2).aestronglyMeasurable
  rw [iidComplexGaussianMatrixMeasure_def,
    MeasureTheory.integrable_map_measure hmeas (measurable_vecToMatrix N K).aemeasurable]
  have hcov : ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ)) =
      σ_sq • (1 : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ) := by
    ext a b
    simp [Complex.real_smul]
  rw [hcov]
  dsimp only [Function.comp_def, Matrix.of_apply]
  simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : (Fin N × Fin K) → ℂ) (σ_sq • 1) (i, k)

/-- Expected squared Frobenius norm of i.i.d. complex Gaussian noise `V_d ∈ ℂ^{N × T_d}`:
`𝔼[‖V_d‖_F^2] = N * T_d * σ_v_sq`. -/
theorem integral_norm_sq_iidComplexGaussianMatrixMeasure {N T_d : ℕ} {σ_v_sq : ℝ}
    (hσ : 0 ≤ σ_v_sq) :
    ∫ V_d, ‖V_d‖ ^ 2 ∂(iidComplexGaussianMatrixMeasure N T_d σ_v_sq) =
      (N : ℝ) * (T_d : ℝ) * σ_v_sq := by
  have hnorm : ∀ V_d : Matrix (Fin N) (Fin T_d) ℂ,
      ‖V_d‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin T_d, ‖V_d i j‖ ^ 2 := fun V_d ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  simp_rw [hnorm]
  rw [integral_finset_sum_aux _ fun i _ ↦
      integrable_finset_sum_aux _ fun j _ ↦
        integrable_entry_norm_sq_iid N T_d σ_v_sq i j]
  simp_rw [integral_finset_sum_aux _ fun j _ ↦
      integrable_entry_norm_sq_iid N T_d σ_v_sq _ j,
    integral_entry_norm_sq_iidComplexGaussianMatrixMeasure hσ]
  simp [mul_assoc]

private lemma entry_mul_mul {N K T_d : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (H_w : Matrix (Fin N) (Fin K) ℂ)
    (X_d : Matrix (Fin K) (Fin T_d) ℂ) (i : Fin N) (j : Fin T_d) :
    (A * H_w * X_d) i j =
      ∑ p : Fin N × Fin K, (A i p.1 * X_d p.2 j) * H_w p.1 p.2 := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Expected squared Frobenius norm of `A * H_w * X_d` under i.i.d. proper complex Gaussian
`H_w ~ 𝒞𝒩(0, σ_h_sq I)` equals `‖A‖_F^2 * σ_h_sq * ‖X_d‖_F^2`. -/
theorem integral_left_mul_right_norm_sq {N K T_d : ℕ} {σ_h_sq : ℝ} (hσ : 0 ≤ σ_h_sq)
    (A : Matrix (Fin N) (Fin N) ℂ) (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    ∫ H_w, ‖A * H_w * X_d‖ ^ 2 ∂(iidComplexGaussianMatrixMeasure N K σ_h_sq) =
      ‖A‖ ^ 2 * σ_h_sq * ‖X_d‖ ^ 2 := by
  let c : Fin N → Fin T_d → Fin N × Fin K → ℂ := fun i j p ↦ A i p.1 * X_d p.2 j
  have hprod_eq : ∀ (H_w : Matrix (Fin N) (Fin K) ℂ) (i : Fin N) (j : Fin T_d),
      (A * H_w * X_d) i j * star ((A * H_w * X_d) i j) =
        ∑ p : Fin N × Fin K, ∑ q : Fin N × Fin K,
          (c i j p * star (c i j q)) * (H_w p.1 p.2 * star (H_w q.1 q.2)) := fun H_w i j ↦ by
    rw [entry_mul_mul A H_w X_d i j, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul]
    dsimp only [c]
    ring
  have hint_term : ∀ (i : Fin N) (j : Fin T_d) (p q : Fin N × Fin K),
      MeasureTheory.Integrable
        (fun H_w : Matrix (Fin N) (Fin K) ℂ ↦
          (c i j p * star (c i j q)) * (H_w p.1 p.2 * star (H_w q.1 q.2)))
        (iidComplexGaussianMatrixMeasure N K σ_h_sq) :=
    fun i j p q ↦ (integrable_entry_mul_conj_iid N K σ_h_sq p.1 q.1 p.2 q.2).const_mul _
  have hint_prod : ∀ (i : Fin N) (j : Fin T_d),
      MeasureTheory.Integrable
        (fun H_w : Matrix (Fin N) (Fin K) ℂ ↦
          (A * H_w * X_d) i j * star ((A * H_w * X_d) i j))
        (iidComplexGaussianMatrixMeasure N K σ_h_sq) := fun i j ↦ by
    simp_rw [hprod_eq _ i j]
    exact integrable_finset_sum_aux _ fun p _ ↦
      integrable_finset_sum_aux _ fun q _ ↦ hint_term i j p q
  have hentry_int : ∀ (i : Fin N) (j : Fin T_d),
      ∫ H_w, ‖(A * H_w * X_d) i j‖ ^ 2 ∂(iidComplexGaussianMatrixMeasure N K σ_h_sq) =
        σ_h_sq * (∑ r : Fin N, ‖A i r‖ ^ 2) * (∑ k : Fin K, ‖X_d k j‖ ^ 2) := fun i j ↦ by
    have hre : ∀ H_w : Matrix (Fin N) (Fin K) ℂ,
        ‖(A * H_w * X_d) i j‖ ^ 2 =
          ((A * H_w * X_d) i j * star ((A * H_w * X_d) i j)).re := fun H_w ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hre]
    rw [← RCLike.re_eq_complex_re, _root_.integral_re (hint_prod i j)]
    have hcx : ∫ H_w, (A * H_w * X_d) i j * star ((A * H_w * X_d) i j)
        ∂(iidComplexGaussianMatrixMeasure N K σ_h_sq) =
        ∑ p : Fin N × Fin K, (c i j p * star (c i j p)) * (σ_h_sq : ℂ) := by
      simp_rw [hprod_eq _ i j]
      rw [integral_finset_sum_aux _ fun p _ ↦
          integrable_finset_sum_aux _ fun q _ ↦ hint_term i j p q]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finset_sum_aux _ fun q _ ↦ hint_term i j p q]
      simp_rw [MeasureTheory.integral_const_mul,
        integral_entry_mul_conj_iidComplexGaussianMatrixMeasure hσ]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        have hnot : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun h ↦ hqp (Prod.ext h.1 h.2).symm
        simp [hnot]
      · intro hp_abs
        exact (hp_abs (Finset.mem_univ p)).elim
    rw [hcx, RCLike.re_eq_complex_re, Complex.re_sum, Fintype.sum_prod_type]
    have hterm_re : ∀ (r : Fin N) (k : Fin K),
        ((c i j (r, k) * star (c i j (r, k))) * (σ_h_sq : ℂ)).re =
          σ_h_sq * (‖A i r‖ ^ 2 * ‖X_d k j‖ ^ 2) := fun r k ↦ by
      have hcs : c i j (r, k) * star (c i j (r, k)) =
          ((‖A i r‖ ^ 2 * ‖X_d k j‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [c, norm_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hcs, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    simp_rw [hterm_re, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hnorm_sum : ∀ H_w : Matrix (Fin N) (Fin K) ℂ,
      ‖A * H_w * X_d‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin T_d, ‖(A * H_w * X_d) i j‖ ^ 2 := fun H_w ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  have hint_sq : ∀ (i : Fin N) (j : Fin T_d),
      MeasureTheory.Integrable (fun H_w : Matrix (Fin N) (Fin K) ℂ ↦ ‖(A * H_w * X_d) i j‖ ^ 2)
        (iidComplexGaussianMatrixMeasure N K σ_h_sq) := fun i j ↦ by
    have hre : ∀ H_w : Matrix (Fin N) (Fin K) ℂ,
        ‖(A * H_w * X_d) i j‖ ^ 2 =
          ((A * H_w * X_d) i j * star ((A * H_w * X_d) i j)).re := fun H_w ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hre]
    exact (hint_prod i j).re
  simp_rw [hnorm_sum]
  rw [integral_finset_sum_aux _ fun i _ ↦
      integrable_finset_sum_aux _ fun j _ ↦ hint_sq i j]
  simp_rw [integral_finset_sum_aux _ fun j _ ↦ hint_sq _ j, hentry_int]
  have hA : ‖A‖ ^ 2 = ∑ i : Fin N, ∑ r : Fin N, ‖A i r‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  have hX : ‖X_d‖ ^ 2 = ∑ j : Fin T_d, ∑ k : Fin K, ‖X_d k j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    simp only [Complex.normSq_eq_norm_sq]
  rw [hA, hX]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

/-- Expected squared Frobenius norm `𝔼[‖H * X_d‖_F^2] = N * σ_h_sq * ‖X_d‖_F^2` under i.i.d.
Rayleigh fading `H ~ 𝒞𝒩(0, σ_h_sq I)`. -/
theorem integral_iid_channel_mul_norm_sq {N K T_d : ℕ} {σ_h_sq : ℝ} (hσ : 0 ≤ σ_h_sq)
    (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    ∫ H, ‖H * X_d‖ ^ 2 ∂(iidComplexGaussianMatrixMeasure N K σ_h_sq) =
      (N : ℝ) * σ_h_sq * ‖X_d‖ ^ 2 := by
  have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ^ 2 = (N : ℝ) := by
    rw [← rxCorrelationSqrt_zero N, frobenius_norm_sq_rxCorrelationSqrt N (by norm_num)]
  simpa [h1] using integral_left_mul_right_norm_sq hσ (1 : Matrix (Fin N) (Fin N) ℂ) X_d

/-- Kronecker receiver-correlated Rayleigh channel law `H = R_r^{1/2} * H_w` with `R_t = I_K` and
white channel `H_w ~ 𝒞𝒩(0, σ_h_sq I)`. -/
noncomputable def correlatedChannelMeasure (N K : ℕ) (ρ_c σ_h_sq : ℝ) :
    MeasureTheory.Measure (Matrix (Fin N) (Fin K) ℂ) :=
  (iidComplexGaussianMatrixMeasure N K σ_h_sq).map
    (kroneckerChannel (rxCorrelationMatrix N ρ_c) 1)

/-- Definitional formula for `correlatedChannelMeasure`. -/
theorem correlatedChannelMeasure_def (N K : ℕ) (ρ_c σ_h_sq : ℝ) :
    correlatedChannelMeasure N K ρ_c σ_h_sq =
      (iidComplexGaussianMatrixMeasure N K σ_h_sq).map
        (kroneckerChannel (rxCorrelationMatrix N ρ_c) 1) := by rfl

/-- At `ρ_c = 0`, `correlatedChannelMeasure N K 0 σ_h_sq` coincides with the i.i.d. Rayleigh
channel measure `iidComplexGaussianMatrixMeasure N K σ_h_sq`. -/
@[simp]
theorem correlatedChannelMeasure_zero (N K : ℕ) (σ_h_sq : ℝ) :
    correlatedChannelMeasure N K 0 σ_h_sq = iidComplexGaussianMatrixMeasure N K σ_h_sq := by
  rw [correlatedChannelMeasure_def, rxCorrelationMatrix_zero]
  have hid :
      kroneckerChannel (1 : Matrix (Fin N) (Fin N) ℂ) (1 : Matrix (Fin K) (Fin K) ℂ) = id :=
    funext kroneckerChannel_one_one
  rw [hid, MeasureTheory.Measure.map_id]

private lemma measurable_kroneckerLeft (N K : ℕ) (R_r : Matrix (Fin N) (Fin N) ℂ) :
    Measurable (kroneckerChannel R_r (1 : Matrix (Fin K) (Fin K) ℂ)) := by
  have heq : kroneckerChannel R_r (1 : Matrix (Fin K) (Fin K) ℂ) =
      fun H_w ↦ Matrix.of fun i j ↦ ∑ r : Fin N, CFC.sqrt R_r i r * H_w r j := by
    ext H_w i j
    rw [kroneckerChannel_right_one, Matrix.mul_apply]
    rfl
  rw [heq]
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    measurable_const.mul (measurable_matrixEntry N K r j)

/-- `correlatedChannelMeasure N K ρ_c σ_h_sq` is a probability measure. -/
instance isProbabilityMeasure_correlatedChannelMeasure (N K : ℕ) (ρ_c σ_h_sq : ℝ) :
    MeasureTheory.IsProbabilityMeasure (correlatedChannelMeasure N K ρ_c σ_h_sq) :=
  (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    (measurable_kroneckerLeft N K (rxCorrelationMatrix N ρ_c)).aemeasurable).mpr inferInstance

/-- Because `tr(R_r) = N`, the expected received signal energy `𝔼[‖H * X_d‖_F^2]` under the
Kronecker receiver-correlated channel `H = R_r^{1/2} * H_w` (`|ρ_c| ≤ 1`) equals
`N * σ_h_sq * ‖X_d‖_F^2`. -/
theorem integral_correlatedChannel_mul_norm_sq {N K T_d : ℕ} {ρ_c σ_h_sq : ℝ}
    (hρ : |ρ_c| ≤ 1) (hσ : 0 ≤ σ_h_sq) (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    ∫ H, ‖H * X_d‖ ^ 2 ∂(correlatedChannelMeasure N K ρ_c σ_h_sq) =
      (N : ℝ) * σ_h_sq * ‖X_d‖ ^ 2 := by
  have haes : MeasureTheory.AEStronglyMeasurable
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2)
      (correlatedChannelMeasure N K ρ_c σ_h_sq) := by
    have hmeas_mul : Measurable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ H * X_d) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_matrixEntry N K i k).mul measurable_const
    have hmeas_norm : Measurable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2) := by
      have hfn : (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2) =
          fun H ↦ ∑ i : Fin N, ∑ j : Fin T_d, ‖(H * X_d) i j‖ ^ 2 := funext fun H ↦ by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
        simp only [Complex.normSq_eq_norm_sq]
      rw [hfn]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_matrixEntry N T_d i j).comp hmeas_mul).norm.pow_const 2
    exact hmeas_norm.aestronglyMeasurable
  rw [correlatedChannelMeasure_def, MeasureTheory.integral_map
    (measurable_kroneckerLeft N K (rxCorrelationMatrix N ρ_c)).aemeasurable haes]
  simp_rw [kroneckerChannel_right_one, ← rxCorrelationSqrt_def]
  rw [integral_left_mul_right_norm_sq hσ (rxCorrelationSqrt N ρ_c) X_d,
    frobenius_norm_sq_rxCorrelationSqrt N hρ]

/-! ### Uniform QAM data law and receive SNR identity -/

/-- Embedding of coordinate functions `(Fin K × Fin T_d) → ℂ` into `Matrix (Fin K) (Fin T_d) ℂ`.
-/
def gridToMatrixEmb (K T_d : ℕ) :
    ((Fin K × Fin T_d) → ℂ) ↪ Matrix (Fin K) (Fin T_d) ℂ where
  toFun f := Matrix.of fun i j ↦ f (i, j)
  inj' _ _ h := funext fun ⟨i, j⟩ ↦ congr_fun (congr_fun h i) j

/-- The finite set of all `K × T_d` complex matrices with entries in `qamConstellation m`. -/
noncomputable def qamMatrixFinset (K T_d m : ℕ) : Finset (Matrix (Fin K) (Fin T_d) ℂ) :=
  (Fintype.piFinset fun _ : Fin K × Fin T_d ↦ qamConstellation m).map (gridToMatrixEmb K T_d)

/-- Definitional formula for `qamMatrixFinset`. -/
theorem qamMatrixFinset_def (K T_d m : ℕ) :
    qamMatrixFinset K T_d m =
      (Fintype.piFinset fun _ : Fin K × Fin T_d ↦ qamConstellation m).map
        (gridToMatrixEmb K T_d) := by
  rfl

/-- Membership in `qamMatrixFinset K T_d m` coincides with `qamMatrixSet K T_d m`. -/
@[simp]
theorem mem_qamMatrixFinset (K T_d m : ℕ) (X : Matrix (Fin K) (Fin T_d) ℂ) :
    X ∈ qamMatrixFinset K T_d m ↔ X ∈ qamMatrixSet K T_d m := by
  rw [qamMatrixFinset_def, Finset.mem_map, mem_qamMatrixSet]
  constructor
  · rintro ⟨f, hf, rfl⟩ i j
    exact Fintype.mem_piFinset.mp hf (i, j)
  · intro hX
    exact ⟨fun p ↦ X p.1 p.2, Fintype.mem_piFinset.mpr fun p ↦ hX p.1 p.2, rfl⟩

/-- Cardinality of `qamMatrixFinset K T_d m` is `(m ^ 2) ^ (K * T_d)`. -/
@[simp]
theorem card_qamMatrixFinset (K T_d m : ℕ) :
    (qamMatrixFinset K T_d m).card = (m ^ 2) ^ (K * T_d) := by
  rw [qamMatrixFinset_def, Finset.card_map, Fintype.card_piFinset]
  simp [Finset.prod_const, Finset.card_univ]

/-- When `1 ≤ m`, `qamMatrixFinset K T_d m` is nonempty. -/
theorem qamMatrixFinset_nonempty (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (qamMatrixFinset K T_d m).Nonempty := by
  rw [← Finset.card_pos, card_qamMatrixFinset]
  positivity

/-- Uniform probability mass function over `qamMatrixFinset K T_d m` for `1 ≤ m`. -/
noncomputable def uniformQamMatrixPMF (K T_d m : ℕ) (hm : 1 ≤ m) :
    PMF (Matrix (Fin K) (Fin T_d) ℂ) :=
  PMF.ofFinset
    (fun X ↦ if X ∈ qamMatrixFinset K T_d m then
      (((qamMatrixFinset K T_d m).card : ℝ≥0∞)⁻¹) else 0)
    (qamMatrixFinset K T_d m)
    (by
      have hcard_ne : ((qamMatrixFinset K T_d m).card : ℝ≥0∞) ≠ 0 := by
        rw [card_qamMatrixFinset]
        positivity
      have hcard_top : ((qamMatrixFinset K T_d m).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [Finset.sum_congr rfl fun X hX ↦ ite_eq_left hX, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel hcard_ne hcard_top])
    (fun X hX ↦ ite_eq_right hX)

/-- Uniform probability measure over `qamMatrixFinset K T_d m` (defaulting to `0` if `m = 0`). -/
noncomputable def uniformQamMatrixMeasure (K T_d m : ℕ) :
    MeasureTheory.Measure (Matrix (Fin K) (Fin T_d) ℂ) :=
  if hm : 1 ≤ m then (uniformQamMatrixPMF K T_d m hm).toMeasure else 0

/-- For `1 ≤ m`, `uniformQamMatrixMeasure K T_d m` is a probability measure. -/
theorem isProbabilityMeasure_uniformQamMatrixMeasure (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.IsProbabilityMeasure (uniformQamMatrixMeasure K T_d m) := by
  rw [uniformQamMatrixMeasure, dite_eq_left hm]
  infer_instance

/-- Expectation of any real-valued function under `uniformQamMatrixMeasure K T_d m` (`1 ≤ m`)
equals its uniform average over `qamMatrixFinset K T_d m`. -/
theorem integral_uniformQamMatrixMeasure {K T_d m : ℕ} (hm : 1 ≤ m)
    (g : Matrix (Fin K) (Fin T_d) ℂ → ℝ) :
    ∫ X, g X ∂(uniformQamMatrixMeasure K T_d m) =
      (((qamMatrixFinset K T_d m).card : ℝ)⁻¹) * ∑ X ∈ qamMatrixFinset K T_d m, g X := by
  rw [uniformQamMatrixMeasure, dite_eq_left hm]
  set p := uniformQamMatrixPMF K T_d m hm
  set S := qamMatrixFinset K T_d m
  have hsupp : p.support = (S : Set (Matrix (Fin K) (Fin T_d) ℂ)) := by
    have hcard_ne : ((S.card : ℝ≥0∞)⁻¹) ≠ 0 := by
      have : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      exact ENNReal.inv_ne_zero.mpr this
    ext X
    simp [p, S, uniformQamMatrixPMF]
  have hint_on : MeasureTheory.IntegrableOn g S p.toMeasure :=
    MeasureTheory.IntegrableOn.of_finite (S.finite_toSet)
  rw [← p.restrict_toMeasure_support, hsupp, MeasureTheory.setIntegral_finset S hint_on,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hsing : p.toMeasure {X} = ((S.card : ℝ≥0∞)⁻¹) := by
    rw [p.toMeasure_apply_singleton X (measurableSet_singleton X)]
    simp [p, S, uniformQamMatrixPMF, hX]
  simp only [MeasureTheory.measureReal_def, hsing, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

/-- Expected squared Frobenius norm of a uniformly distributed `β`-QAM data matrix
`X_d ∈ ℂ^{K × T_d}` equals `K * T_d * qamAvgEnergy m` for `1 ≤ m`. -/
theorem integral_norm_sq_uniformQamMatrixMeasure (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ X_d, ‖X_d‖ ^ 2 ∂(uniformQamMatrixMeasure K T_d m) =
      (K : ℝ) * (T_d : ℝ) * qamAvgEnergy m := by
  rw [integral_uniformQamMatrixMeasure hm]
  have hnorm : ∀ X_d : Matrix (Fin K) (Fin T_d) ℂ,
      ‖X_d‖ ^ 2 = ∑ i : Fin K, ∑ j : Fin T_d, ‖X_d i j‖ ^ 2 := fun X_d ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := qamMatrixFinset K T_d m)]
  have hentry : ∀ (i₀ : Fin K) (j₀ : Fin T_d),
      (((qamMatrixFinset K T_d m).card : ℝ)⁻¹) *
          ∑ X ∈ qamMatrixFinset K T_d m, ‖X i₀ j₀‖ ^ 2 = qamAvgEnergy m := by
    intro i₀ j₀
    let gridSet := Fintype.piFinset fun _ : Fin K × Fin T_d ↦ qamConstellation m
    let restIdx := Finset.univ.erase (i₀, j₀)
    let restSet : Finset (restIdx → ℂ) := Fintype.piFinset fun _ ↦ qamConstellation m
    let pack : qamConstellation m × restSet → ((Fin K × Fin T_d) → ℂ) :=
      fun pr p ↦
        if h : p = (i₀, j₀) then pr.1.1 else pr.2.1 ⟨p, Finset.mem_erase.mpr ⟨h, Finset.mem_univ p⟩⟩
    have hsum_grid : ∑ X ∈ qamMatrixFinset K T_d m, ‖X i₀ j₀‖ ^ 2 =
        ∑ f ∈ gridSet, ‖f (i₀, j₀)‖ ^ 2 := by
      rw [qamMatrixFinset_def, Finset.sum_map]
      rfl
    have hbij : Set.BijOn pack (Set.univ : Set (qamConstellation m × restSet)) gridSet := by
      refine ⟨fun pr _ ↦ ?_, fun pr₁ _ pr₂ _ hpeq ↦ ?_, fun f hf ↦ ?_⟩
      · rw [Finset.mem_coe]
        refine Fintype.mem_piFinset.mpr fun p ↦ ?_
        dsimp only [pack]
        split_ifs with h
        · exact pr.1.2
        · exact Fintype.mem_piFinset.mp pr.2.2 _
      · have h1 : pr₁.1 = pr₂.1 := by
          ext
          simpa [pack] using congr_fun hpeq (i₀, j₀)
        have h2 : pr₁.2 = pr₂.2 := by
          ext ⟨p, hp⟩
          have hne : p ≠ (i₀, j₀) := (Finset.mem_erase.mp hp).1
          simpa [pack, hne] using congr_fun hpeq p
        exact Prod.ext h1 h2
      · have hfmem := Fintype.mem_piFinset.mp hf
        refine ⟨⟨⟨f (i₀, j₀), hfmem (i₀, j₀)⟩,
          ⟨fun q ↦ f q.1, Fintype.mem_piFinset.mpr fun q ↦ hfmem q.1⟩⟩, Set.mem_univ _, ?_⟩
        ext p
        dsimp only [pack]
        split_ifs with h
        · subst h
          rfl
        · rfl
    have hsum_eq : ∑ X ∈ qamMatrixFinset K T_d m, ‖X i₀ j₀‖ ^ 2 =
        (restSet.card : ℝ) * ∑ z ∈ qamConstellation m, ‖z‖ ^ 2 := by
      rw [hsum_grid, ← Finset.sum_bij (s := Finset.univ) (t := gridSet)
        (f := fun pr : qamConstellation m × restSet ↦ ‖(pr.1 : ℂ)‖ ^ 2)
        (g := fun f : (Fin K × Fin T_d) → ℂ ↦ ‖f (i₀, j₀)‖ ^ 2)
        (fun (pr : qamConstellation m × restSet) _ ↦ pack pr)
        (fun pr _ ↦ Finset.mem_coe.mp (hbij.mapsTo (Set.mem_univ pr)))
        (fun pr₁ _ pr₂ _ h ↦ hbij.injOn (Set.mem_univ pr₁) (Set.mem_univ pr₂) h)
        (fun f hf ↦ by
          obtain ⟨pr, _, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hf)
          exact ⟨pr, Finset.mem_univ pr, rfl⟩)
        (fun pr _ ↦ by simp [pack])]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← Finset.sum_mul, mul_comm]
      rw [Finset.sum_coe_sort (qamConstellation m) (fun z ↦ ‖z‖ ^ 2)]
    have hrest_card : restIdx.card + 1 = K * T_d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hpos : 1 ≤ K * T_d := Nat.mul_pos (Fin.pos i₀) (Fin.pos j₀)
      omega
    have hcard_rel : ((qamMatrixFinset K T_d m).card : ℝ) =
        (m : ℝ) ^ 2 * (restSet.card : ℝ) := by
      have hrc : restSet.card = (m ^ 2) ^ restIdx.card := by
        simp [restSet, Fintype.card_piFinset, card_qamConstellation]
      rw [card_qamMatrixFinset, hrc]
      have hpow : (m ^ 2) ^ (K * T_d) = m ^ 2 * (m ^ 2) ^ restIdx.card := by
        rw [← pow_succ', hrest_card]
      rw [hpow]
      push_cast
      ring
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity
    have hrest_pos : (0 : ℝ) < (restSet.card : ℝ) := by
      rw [show restSet.card = (m ^ 2) ^ restIdx.card by
        simp [restSet, Fintype.card_piFinset, card_qamConstellation]]
      positivity
    rw [hsum_eq, hcard_rel, qamAvgEnergy_def]
    field_simp [hm_pos.ne', hrest_pos.ne']
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, hentry]
  simp [mul_assoc]

/-- Average receive data Signal-to-Noise Ratio `𝔼[‖H * X_d‖_F^2] / 𝔼[‖V_d‖_F^2]` under channel law
`μ_H`, data symbol law `μ_X`, and noise law `μ_V`. -/
noncomputable def mimoDataSnr {N K T_d : ℕ}
    (μ_H : MeasureTheory.Measure (Matrix (Fin N) (Fin K) ℂ))
    (μ_X : MeasureTheory.Measure (Matrix (Fin K) (Fin T_d) ℂ))
    (μ_V : MeasureTheory.Measure (Matrix (Fin N) (Fin T_d) ℂ)) : ℝ :=
  (∫ H, (∫ X_d, ‖H * X_d‖ ^ 2 ∂μ_X) ∂μ_H) / (∫ V_d, ‖V_d‖ ^ 2 ∂μ_V)

/-- Definitional formula for `mimoDataSnr`. -/
theorem mimoDataSnr_def {N K T_d : ℕ}
    (μ_H : MeasureTheory.Measure (Matrix (Fin N) (Fin K) ℂ))
    (μ_X : MeasureTheory.Measure (Matrix (Fin K) (Fin T_d) ℂ))
    (μ_V : MeasureTheory.Measure (Matrix (Fin N) (Fin T_d) ℂ)) :
    mimoDataSnr μ_H μ_X μ_V =
      (∫ H, (∫ X_d, ‖H * X_d‖ ^ 2 ∂μ_X) ∂μ_H) / (∫ V_d, ‖V_d‖ ^ 2 ∂μ_V) := by rfl

private lemma integrable_correlatedChannel_mul_norm_sq (N K T_d : ℕ) (ρ_c σ_h_sq : ℝ)
    (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    MeasureTheory.Integrable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2)
      (correlatedChannelMeasure N K ρ_c σ_h_sq) := by
  let A := rxCorrelationSqrt N ρ_c
  have haes : MeasureTheory.AEStronglyMeasurable
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2)
      (correlatedChannelMeasure N K ρ_c σ_h_sq) := by
    have hmeas_mul : Measurable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ H * X_d) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_matrixEntry N K i k).mul measurable_const
    have hmeas_norm : Measurable (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2) := by
      have hfn : (fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2) =
          fun H ↦ ∑ i : Fin N, ∑ j : Fin T_d, ‖(H * X_d) i j‖ ^ 2 := funext fun H ↦ by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
        simp only [Complex.normSq_eq_norm_sq]
      rw [hfn]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_matrixEntry N T_d i j).comp hmeas_mul).norm.pow_const 2
    exact hmeas_norm.aestronglyMeasurable
  rw [correlatedChannelMeasure_def, MeasureTheory.integrable_map_measure haes
    (measurable_kroneckerLeft N K (rxCorrelationMatrix N ρ_c)).aemeasurable]
  have hcomp : ((fun H : Matrix (Fin N) (Fin K) ℂ ↦ ‖H * X_d‖ ^ 2) ∘
      kroneckerChannel (rxCorrelationMatrix N ρ_c) 1) =
      fun H_w ↦ ‖A * H_w * X_d‖ ^ 2 := by
    ext H_w
    simp [A, rxCorrelationSqrt_def, kroneckerChannel_right_one]
  rw [hcomp]
  have hnorm : ∀ H_w : Matrix (Fin N) (Fin K) ℂ,
      ‖A * H_w * X_d‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin T_d, ‖(A * H_w * X_d) i j‖ ^ 2 := fun H_w ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  simp_rw [hnorm]
  refine integrable_finset_sum_aux _ fun i _ ↦
    integrable_finset_sum_aux _ fun j _ ↦ ?_
  have hre : ∀ H_w : Matrix (Fin N) (Fin K) ℂ,
      ‖(A * H_w * X_d) i j‖ ^ 2 =
        ((A * H_w * X_d) i j * star ((A * H_w * X_d) i j)).re := fun H_w ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hre]
  have hprod_eq : ∀ H_w : Matrix (Fin N) (Fin K) ℂ,
      (A * H_w * X_d) i j * star ((A * H_w * X_d) i j) =
        ∑ p : Fin N × Fin K, ∑ q : Fin N × Fin K,
          ((A i p.1 * X_d p.2 j) * star (A i q.1 * X_d q.2 j)) *
            (H_w p.1 p.2 * star (H_w q.1 q.2)) := fun H_w ↦ by
    rw [entry_mul_mul A H_w X_d i j, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [star_mul]; ring
  simp_rw [hprod_eq]
  exact (integrable_finset_sum_aux _ fun (p : Fin N × Fin K) _ ↦
    integrable_finset_sum_aux _ fun (q : Fin N × Fin K) _ ↦
      (integrable_entry_mul_conj_iid N K σ_h_sq p.1 q.1 p.2 q.2).const_mul _).re

/-- General receive SNR formula `mimoDataSnr = K * σ_h_sq * qamAvgEnergy m / σ_v_sq` for arbitrary
channel entry variance `σ_h_sq ≥ 0` and receiver correlation `|ρ_c| ≤ 1`. -/
theorem mimoDataSnr_correlatedChannel_general {N K T_d m : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T_d)
    (hm : 1 ≤ m) {ρ_c σ_h_sq σ_v_sq : ℝ} (hρ : |ρ_c| ≤ 1) (hσh : 0 ≤ σ_h_sq) (hσv : 0 < σ_v_sq) :
    mimoDataSnr (correlatedChannelMeasure N K ρ_c σ_h_sq) (uniformQamMatrixMeasure K T_d m)
        (iidComplexGaussianMatrixMeasure N T_d σ_v_sq) =
      (K : ℝ) * σ_h_sq * qamAvgEnergy m / σ_v_sq := by
  rw [mimoDataSnr_def, integral_norm_sq_iidComplexGaussianMatrixMeasure hσv.le]
  have hinner : ∀ H : Matrix (Fin N) (Fin K) ℂ,
      ∫ X_d, ‖H * X_d‖ ^ 2 ∂(uniformQamMatrixMeasure K T_d m) =
        (((qamMatrixFinset K T_d m).card : ℝ)⁻¹) *
          ∑ X_d ∈ qamMatrixFinset K T_d m, ‖H * X_d‖ ^ 2 := fun H ↦
    integral_uniformQamMatrixMeasure hm (fun X_d ↦ ‖H * X_d‖ ^ 2)
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul,
    integral_finset_sum_aux _ fun X_d _ ↦
      integrable_correlatedChannel_mul_norm_sq N K T_d ρ_c σ_h_sq X_d]
  simp_rw [integral_correlatedChannel_mul_norm_sq hρ hσh]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((qamMatrixFinset K T_d m).card : ℝ)⁻¹), mul_assoc,
    ← integral_uniformQamMatrixMeasure hm (fun X_d ↦ ‖X_d‖ ^ 2),
    integral_norm_sq_uniformQamMatrixMeasure K T_d hm]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_pos : (0 : ℝ) < (T_d : ℝ) := Nat.cast_pos.mpr hT
  field_simp [hN_pos.ne', hT_pos.ne', hσv.ne']

/-- **Receive SNR identity (`SNR = E_s / σ_v^2`).** Under the channel normalization `σ_h^2 = 1 / K`
for both i.i.d. (`ρ_c = 0`) and receiver-correlated (`|ρ_c| ≤ 1`) Rayleigh fading channels, uniform
`β`-QAM data symbols (`1 ≤ m`), and white noise of variance `σ_v^2 > 0`, the average receive SNR
equals `qamAvgEnergy m / σ_v^2`. -/
theorem snr_eq_qamAvgEnergy_div_noiseVar {N K T_d m : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hT : 1 ≤ T_d)
    (hm : 1 ≤ m) {ρ_c σ_v_sq : ℝ} (hρ : |ρ_c| ≤ 1) (hσv : 0 < σ_v_sq) :
    mimoDataSnr (correlatedChannelMeasure N K ρ_c (1 / (K : ℝ)))
        (uniformQamMatrixMeasure K T_d m)
        (iidComplexGaussianMatrixMeasure N T_d σ_v_sq) =
      qamAvgEnergy m / σ_v_sq := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [mimoDataSnr_correlatedChannel_general hN hT hm hρ (by positivity) hσv]
  field_simp [hK_pos.ne']

/-- Specialization of the receive SNR identity to `4`-QAM (`m = 2`, `E_s = 2`) and i.i.d. Rayleigh
fading (`ρ_c = 0`): `SNR = 2 / σ_v^2`. -/
theorem snr_four_qam_iid_eq {N K T_d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hT : 1 ≤ T_d)
    {σ_v_sq : ℝ} (hσv : 0 < σ_v_sq) :
    mimoDataSnr (iidComplexGaussianMatrixMeasure N K (1 / (K : ℝ)))
        (uniformQamMatrixMeasure K T_d 2)
        (iidComplexGaussianMatrixMeasure N T_d σ_v_sq) =
      2 / σ_v_sq := by
  rw [← correlatedChannelMeasure_zero N K (1 / (K : ℝ)),
    snr_eq_qamAvgEnergy_div_noiseVar hN hK hT (by decide) (by norm_num) hσv, qamAvgEnergy_four]

/-! ### 4-QAM sign bit demapper and Bit Error Rate (BER) -/

/-- Two-bit sign demapper `z ↦ ![decide (0 ≤ z.re), decide (0 ≤ z.im)]` mapping a complex symbol
to its in-phase and quadrature sign bits. -/
noncomputable def qpskBits (z : ℂ) : Fin 2 → Bool :=
  ![decide (0 ≤ z.re), decide (0 ≤ z.im)]

/-- Definitional formula for `qpskBits`. -/
theorem qpskBits_def (z : ℂ) :
    qpskBits z = ![decide (0 ≤ z.re), decide (0 ≤ z.im)] := by rfl

@[simp]
theorem qpskBits_zero (z : ℂ) :
    qpskBits z 0 = decide (0 ≤ z.re) := by rfl

@[simp]
theorem qpskBits_one (z : ℂ) :
    qpskBits z 1 = decide (0 ≤ z.im) := by rfl

/-- `qpskBits` is a bijection from `qamConstellation 2` (`4`-QAM) onto `Fin 2 → Bool`. -/
theorem bijOn_qpskBits_qamConstellation_four :
    Set.BijOn qpskBits (qamConstellation 2 : Set ℂ) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun z₁ hz₁ z₂ hz₂ hbits ↦ ?_, fun b _ ↦ ?_⟩
  · rw [Finset.mem_coe, qamConstellation_four] at hz₁ hz₂
    have h0 : decide (0 ≤ z₁.re) = decide (0 ≤ z₂.re) := congr_fun hbits 0
    have h1 : decide (0 ≤ z₁.im) = decide (0 ≤ z₂.im) := congr_fun hbits 1
    simp only [decide_eq_decide] at h0 h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl | rfl | rfl <;> rcases hz₂ with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp at h0 h1; linarith)
  · let a : ℝ := if b 0 then 1 else -1
    let c : ℝ := if b 1 then 1 else -1
    let z : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
    have hz_mem : z ∈ (qamConstellation 2 : Set ℂ) := by
      rw [Finset.mem_coe, qamConstellation_four]
      cases hb0 : b 0 <;> cases hb1 : b 1 <;>
        simp [z, a, c, hb0, hb1, sub_eq_add_neg]
    refine ⟨z, hz_mem, ?_⟩
    ext i
    fin_cases i
    · cases hb0 : b 0 <;> simp [qpskBits, z, a, hb0]
    · cases hb1 : b 1 <;> simp [qpskBits, z, c, hb1]

/-- Hard slicing `4`-QAM preserves the sign bits of every complex matrix entry. -/
theorem qpskBits_qamHardSlice_two {K T_d : ℕ} (W : Matrix (Fin K) (Fin T_d) ℂ)
    (i : Fin K) (j : Fin T_d) :
    qpskBits (qamHardSlice K T_d 2 W i j) = qpskBits (W i j) := by
  have hsign : ∀ x : ℝ, decide (0 ≤ pamHardSlice 2 x) = decide (0 ≤ x) := fun x ↦ by
    rw [pamHardSlice_def, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
    rcases le_or_gt 0 x with hx | hx
    · have h1 : (1 : ℤ) ≤ ⌊(x + 2) / 2⌋ := by
        rw [Int.le_floor]
        push_cast
        linarith
      have hmin : (2 - 1).min (Int.toNat ⌊(x + (2 : ℕ)) / 2⌋) = 1 := by
        have hnat : 1 ≤ Int.toNat ⌊(x + (2 : ℕ)) / 2⌋ := by
          push_cast
          set f := ⌊(x + 2) / 2⌋
          omega
        change Nat.min 1 (Int.toNat ⌊(x + (2 : ℕ)) / 2⌋) = 1
        exact Nat.min_eq_left hnat
      rw [hmin, pamLevel_def]
      simp [hx]
    · have h0 : ⌊(x + 2) / 2⌋ ≤ 0 := by
        rw [Int.floor_le_iff]
        push_cast
        linarith
      have hmin : (2 - 1).min (Int.toNat ⌊(x + (2 : ℕ)) / 2⌋) = 0 := by
        push_cast
        rw [Int.toNat_of_nonpos h0]
        rfl
      rw [hmin, pamLevel_def]
      simp [not_le.mpr hx]
  ext idx
  fin_cases idx
  · simp [qamHardSlice_apply, hsign]
  · simp [qamHardSlice_apply, hsign]

/-- Normalized Bit Error Rate (BER) between `4`-QAM transmitted and detected symbol matrices
`X, X_hat : Matrix (Fin K) (Fin T_d) ℂ`, dividing total Hamming bit errors by `2 * K * T_d`. -/
noncomputable def qpskBer {K T_d : ℕ} (X X_hat : Matrix (Fin K) (Fin T_d) ℂ) : ℝ :=
  (∑ i : Fin K, ∑ j : Fin T_d,
      (hammingDist (qpskBits (X i j)) (qpskBits (X_hat i j)) : ℝ)) /
    (2 * (K : ℝ) * (T_d : ℝ))

/-- Definitional formula for `qpskBer`. -/
theorem qpskBer_def {K T_d : ℕ} (X X_hat : Matrix (Fin K) (Fin T_d) ℂ) :
    qpskBer X X_hat =
      (∑ i : Fin K, ∑ j : Fin T_d,
          (hammingDist (qpskBits (X i j)) (qpskBits (X_hat i j)) : ℝ)) /
        (2 * (K : ℝ) * (T_d : ℝ)) := by rfl

/-- Bit error rate `qpskBer` is always nonnegative. -/
theorem qpskBer_nonneg {K T_d : ℕ} (X X_hat : Matrix (Fin K) (Fin T_d) ℂ) :
    0 ≤ qpskBer X X_hat := by
  rw [qpskBer_def]
  positivity

/-- Bit error rate `qpskBer` is at most `1` whenever `1 ≤ K` and `1 ≤ T_d`. -/
theorem qpskBer_le_one {K T_d : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T_d)
    (X X_hat : Matrix (Fin K) (Fin T_d) ℂ) :
    qpskBer X X_hat ≤ 1 := by
  rw [qpskBer_def]
  have hden : 0 < 2 * (K : ℝ) * (T_d : ℝ) := by
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hT' : (0 : ℝ) < (T_d : ℝ) := Nat.cast_pos.mpr hT
    positivity
  rw [div_le_one hden]
  calc ∑ i : Fin K, ∑ j : Fin T_d,
        (hammingDist (qpskBits (X i j)) (qpskBits (X_hat i j)) : ℝ)
      ≤ ∑ _i : Fin K, ∑ _j : Fin T_d, (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hle : hammingDist (qpskBits (X i j)) (qpskBits (X_hat i j)) ≤ Fintype.card (Fin 2) :=
            hammingDist_le_card_fintype
          rw [Fintype.card_fin] at hle
          exact_mod_cast hle
    _ = 2 * (K : ℝ) * (T_d : ℝ) := by
          simp
          ring

/-- Bit error rate `qpskBer` is symmetric in `X` and `X_hat`. -/
theorem qpskBer_comm {K T_d : ℕ} (X X_hat : Matrix (Fin K) (Fin T_d) ℂ) :
    qpskBer X X_hat = qpskBer X_hat X := by
  simp only [qpskBer_def, hammingDist_comm]

/-- Identical symbol matrices incur zero bit error rate. -/
@[simp]
theorem qpskBer_self {K T_d : ℕ} (X : Matrix (Fin K) (Fin T_d) ℂ) :
    qpskBer X X = 0 := by
  simp [qpskBer_def]

/-- For `1 ≤ K`, `1 ≤ T_d`, and `4`-QAM matrices `X, X_hat ∈ qamMatrixSet K T_d 2`, `qpskBer`
vanishes if and only if `X_hat = X`. -/
theorem qpskBer_eq_zero_iff {K T_d : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T_d)
    {X X_hat : Matrix (Fin K) (Fin T_d) ℂ} (hX : X ∈ qamMatrixSet K T_d 2)
    (hX_hat : X_hat ∈ qamMatrixSet K T_d 2) :
    qpskBer X X_hat = 0 ↔ X_hat = X := by
  have hden : (2 * (K : ℝ) * (T_d : ℝ)) ≠ 0 := by
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hT' : (0 : ℝ) < (T_d : ℝ) := Nat.cast_pos.mpr hT
    positivity
  rw [qpskBer_def, div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), Nat.cast_eq_zero,
    hammingDist_eq_zero]
  constructor
  · intro hall
    ext i j
    exact (bijOn_qpskBits_qamConstellation_four.injOn
      ((mem_qamMatrixSet K T_d 2 X).mp hX i j)
      ((mem_qamMatrixSet K T_d 2 X_hat).mp hX_hat i j)
      (hall i (Finset.mem_univ i) j (Finset.mem_univ j))).symm
  · rintro rfl _ _ _ _
    rfl

/-- For `1 ≤ K`, `1 ≤ T_d`, and `X ∈ qamMatrixSet K T_d 2`, the `4`-QAM hard-sliced estimate
`qamHardSlice K T_d 2 W` achieves zero BER if and only if `qamHardSlice K T_d 2 W = X`. -/
theorem qpskBer_qamHardSlice_eq_zero_iff {K T_d : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T_d)
    {X : Matrix (Fin K) (Fin T_d) ℂ} (hX : X ∈ qamMatrixSet K T_d 2)
    (W : Matrix (Fin K) (Fin T_d) ℂ) :
    qpskBer X (qamHardSlice K T_d 2 W) = 0 ↔ qamHardSlice K T_d 2 W = X :=
  qpskBer_eq_zero_iff hK hT hX (qamHardSlice_mem K T_d (by decide) W)

end Papers.arxiv_2308_08917
