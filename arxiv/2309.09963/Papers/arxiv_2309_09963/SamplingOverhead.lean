module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanqiang Zhao, Lei Zhang, Benchi Zhao, Xin
   Wang, "Power of quantum measurement in simulating unphysical operations", arXiv:2309.09963
   (v1), https://arxiv.org/abs/2309.09963, DOI:
   https://doi.org/10.1103/PhysRevResearch.7.013334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.HasLawExists
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sampling Overhead and Hoeffding Sample Complexity for QPD and Quantum Instruments

Formalization under standard Lean axioms of the unbiased expectation identities and Hoeffding
sample complexity bounds comparing classical quasi-probability decomposition (QPD) against
measurement-controlled post-processing via quantum instruments.

## Main declarations

1. **QPD Unbiased Expectation**:
   - `Papers.arxiv_2309_09963.qpdGamma`, `Papers.arxiv_2309_09963.qpdProb`,
     `Papers.arxiv_2309_09963.qpdProb_nonneg`,
     `Papers.arxiv_2309_09963.sum_qpdProb_eq_one`,
     `Papers.arxiv_2309_09963.qpd_expectation_eq`,
     `Papers.arxiv_2309_09963.qpd_expectation_re_eq`.
2. **Measurement-Controlled Post-Processing Unbiased Expectation**:
   - `Papers.arxiv_2309_09963.instrumentOutcomeProb`,
     `Papers.arxiv_2309_09963.instrumentPostState`,
     `Papers.arxiv_2309_09963.instrumentOutcomeProb_nonneg`,
     `Papers.arxiv_2309_09963.sum_instrumentOutcomeProb_eq_one`,
     `Papers.arxiv_2309_09963.isDensityMatrix_instrumentPostState`,
     `Papers.arxiv_2309_09963.measurementControlled_expectation_eq`,
     `Papers.arxiv_2309_09963.measurementControlled_expectation_eq_filter`.
3. **Observable Operator Norm Bound and Hoeffding Sample Complexity**:
   - `Papers.arxiv_2309_09963.observableOpNorm`,
     `Papers.arxiv_2309_09963.abs_re_trace_mul_le_observableOpNorm`,
     `Papers.arxiv_2309_09963.abs_re_trace_mul_le_of_isCPTN`,
     `Papers.arxiv_2309_09963.sampleComplexityFactor`,
     `Papers.arxiv_2309_09963.hoeffding_sample_complexity`,
     `Papers.arxiv_2309_09963.qpd_sample_complexity`,
     `Papers.arxiv_2309_09963.measurementControlled_outcome_bound`,
     `Papers.arxiv_2309_09963.measurementControlled_sample_complexity`,
     `Papers.arxiv_2309_09963.measurementControlled_overhead_le_qpd`,
     `Papers.arxiv_2309_09963.measurementControlled_sampleComplexity_le_qpd`.
4. **Canonical Estimator Realizations and Qubit Separation Witness**:
   - `Papers.arxiv_2309_09963.exists_qpd_iid_estimator`,
     `Papers.arxiv_2309_09963.exists_measurementControlled_iid_estimator`,
     `Papers.arxiv_2309_09963.exists_qubit_strict_overhead_reduction`.

## Source correspondence

`manuscript.tex`, section
*Measurement-controlled post-processing* (lines 106–136):
- Lines 107–112 (QPD distribution $p_j = |\alpha_j| / \gamma$ and unbiasedness
  $\sum_j p_j \mathrm{sgn}(\alpha_j)\gamma \mathrm{Tr}[\mathcal{N}_j(\rho)O] =
  \mathrm{Tr}[\mathcal{E}(\rho)O]$): `qpdGamma`, `qpdProb`, `qpdProb_nonneg`,
  `sum_qpdProb_eq_one`, `qpd_expectation_eq`, `qpd_expectation_re_eq`.
- Lines 114–118 and Eq. (1) ($M \ge \gamma^2 K(\delta, \varepsilon, O)$):
  `observableOpNorm`, `sampleComplexityFactor`, `hoeffding_sample_complexity`,
  `qpd_sample_complexity`.
- Lines 124–126 (quantum instrument Born probabilities $\mathrm{Tr}[\mathcal{M}_j(\rho)]$,
  post-measurement states $\rho_j$, and unbiasedness): `instrumentOutcomeProb`,
  `instrumentPostState`, `instrumentOutcomeProb_nonneg`, `sum_instrumentOutcomeProb_eq_one`,
  `isDensityMatrix_instrumentPostState`, `measurementControlled_expectation_eq`,
  `measurementControlled_expectation_eq_filter`.
- Lines 127–136 and Eq. (2) ($M \ge \alpha_{\max}^2 K(\delta, \varepsilon, O)$ and overhead
  comparison $\alpha_{\max} \le \gamma$): `measurementControlled_outcome_bound`,
  `measurementControlled_sample_complexity`, `measurementControlled_overhead_le_qpd`,
  `measurementControlled_sampleComplexity_le_qpd`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped ComplexOrder Matrix NNReal

namespace Papers.arxiv_2309_09963

/-! ### Section 1: Quasi-Probability Decomposition (QPD) Unbiased Expectation -/

section QPDExpectation

private lemma abs_mul_sign_self (r : ℝ) : |r| * Real.sign r = r := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [abs_of_neg hn, Real.sign_of_neg hn, mul_neg_one, neg_neg]
  · simp
  · rw [abs_of_pos hp, Real.sign_of_pos hp, mul_one]

/-- The $\ell^1$-norm sampling overhead $\gamma(\alpha) = \sum_j |\alpha_j|$ of a real
quasi-probability decomposition coefficient family $\alpha$. -/
def qpdGamma {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  ∑ j : ι, |α j|

/-- Explicit sum formula for `qpdGamma`. -/
theorem qpdGamma_def {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    qpdGamma α = ∑ j : ι, |α j| := rfl

/-- The QPD overhead `qpdGamma α` is nonnegative. -/
theorem qpdGamma_nonneg {ι : Type*} [Fintype ι] (α : ι → ℝ) : 0 ≤ qpdGamma α :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (α j)

/-- Each coefficient magnitude $|\alpha_j|$ is bounded above by `qpdGamma α`. -/
theorem abs_le_qpdGamma {ι : Type*} [Fintype ι] (α : ι → ℝ) (j : ι) :
    |α j| ≤ qpdGamma α :=
  Finset.single_le_sum (fun k _ ↦ abs_nonneg (α k)) (Finset.mem_univ j)

/-- The QPD overhead `qpdGamma α` vanishes if and only if every coefficient $\alpha_j$ is zero. -/
@[simp, grind =]
theorem qpdGamma_eq_zero_iff {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    qpdGamma α = 0 ↔ ∀ j : ι, α j = 0 := by
  rw [qpdGamma_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (α j)]
  simp

/-- The classical sampling probability $p_j = |\alpha_j| / \sum_k |\alpha_k|$ associated with a
quasi-probability decomposition $\alpha$. -/
def qpdProb {ι : Type*} [Fintype ι] (α : ι → ℝ) (j : ι) : ℝ :=
  |α j| / qpdGamma α

/-- Explicit ratio formula for `qpdProb`. -/
theorem qpdProb_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (j : ι) :
    qpdProb α j = |α j| / qpdGamma α := rfl

/-- Every QPD sampling probability `qpdProb α j` is nonnegative. -/
theorem qpdProb_nonneg {ι : Type*} [Fintype ι] (α : ι → ℝ) (j : ι) :
    0 ≤ qpdProb α j :=
  div_nonneg (abs_nonneg (α j)) (qpdGamma_nonneg α)

/-- Every QPD sampling probability `qpdProb α j` is at most $1$. -/
theorem qpdProb_le_one {ι : Type*} [Fintype ι] (α : ι → ℝ) (j : ι) :
    qpdProb α j ≤ 1 := by
  rcases eq_or_ne (qpdGamma α) 0 with hγ | hγ
  · simp [qpdProb_def, hγ]
  · have hpos : 0 < qpdGamma α := lt_of_le_of_ne (qpdGamma_nonneg α) (Ne.symm hγ)
    exact (div_le_one hpos).mpr (abs_le_qpdGamma α j)

/-- For any nonzero QPD coefficient family $\alpha$, the sampling probabilities `qpdProb α j` sum
to $1$. -/
theorem sum_qpdProb_eq_one {ι : Type*} [Fintype ι] {α : ι → ℝ} (hγ : qpdGamma α ≠ 0) :
    ∑ j : ι, qpdProb α j = 1 := by
  simp_rw [qpdProb_def, ← Finset.sum_div]
  exact div_self hγ

/-- Reweighting by $p_j \mathrm{sgn}(\alpha_j) \gamma$ recovers $\alpha_j$ for every index $j$. -/
theorem qpdProb_mul_sign_mul_qpdGamma {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hγ : qpdGamma α ≠ 0) (j : ι) :
    qpdProb α j * Real.sign (α j) * qpdGamma α = α j := by
  calc qpdProb α j * Real.sign (α j) * qpdGamma α
      = (|α j| / qpdGamma α * qpdGamma α) * Real.sign (α j) := by
        rw [qpdProb_def]; ring
    _ = |α j| * Real.sign (α j) := by rw [div_mul_cancel₀ _ hγ]
    _ = α j := abs_mul_sign_self (α j)

/-- Complex-trace unbiasedness of QPD sampling: for $\mathcal{E} = \sum_j \alpha_j \mathcal{N}_j$
with $\gamma = \sum_j |\alpha_j| \ne 0$,
$\sum_j p_j \mathrm{sgn}(\alpha_j) \gamma \mathrm{Tr}[\mathcal{N}_j(\rho) O] =
\mathrm{Tr}[\mathcal{E}(\rho) O]$. -/
theorem qpd_expectation_eq {ι A B : Type*} [Fintype ι] [Fintype B]
    {α : ι → ℝ} {N : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : E = ∑ j : ι, α j • N j)
    (hγ : qpdGamma α ≠ 0) (ρ : Matrix A A ℂ) (O : Matrix B B ℂ) :
    ∑ j : ι, (qpdProb α j * Real.sign (α j) * qpdGamma α : ℂ) * (N j ρ * O).trace =
      (E ρ * O).trace := by
  have hEρ : E ρ * O = ∑ j : ι, α j • (N j ρ * O) := by
    rw [hE]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul, Matrix.smul_mul]
  rw [hEρ, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : (qpdProb α j * Real.sign (α j) * qpdGamma α : ℂ) = (α j : ℂ) := by
    exact_mod_cast qpdProb_mul_sign_mul_qpdGamma hγ j
  rw [hq, Matrix.trace_smul, Complex.real_smul]

/-- Real-valued expectation unbiasedness of QPD sampling:
$\sum_j p_j \mathrm{sgn}(\alpha_j) \gamma \mathrm{Re}\,\mathrm{Tr}[\mathcal{N}_j(\rho) O] =
\mathrm{Re}\,\mathrm{Tr}[\mathcal{E}(\rho) O]$. -/
theorem qpd_expectation_re_eq {ι A B : Type*} [Fintype ι] [Fintype B]
    {α : ι → ℝ} {N : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    {E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hE : E = ∑ j : ι, α j • N j)
    (hγ : qpdGamma α ≠ 0) (ρ : Matrix A A ℂ) (O : Matrix B B ℂ) :
    ∑ j : ι, qpdProb α j * Real.sign (α j) * qpdGamma α * ((N j ρ * O).trace).re =
      ((E ρ * O).trace).re := by
  have h := congrArg Complex.re (qpd_expectation_eq hE hγ ρ O)
  rw [Complex.re_sum] at h
  simpa only [← Complex.ofReal_mul, Complex.re_ofReal_mul] using h

end QPDExpectation

/-! ### Section 2: Measurement-Controlled Post-Processing Unbiased Expectation -/

section MeasurementControlledExpectation

private lemma posSemidef_re_trace_nonneg {B : Type*} [Fintype B] {X : Matrix B B ℂ}
    (hX : X.PosSemidef) : 0 ≤ (X.trace).re :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

private lemma posSemidef_im_trace_eq_zero {B : Type*} [Fintype B] {X : Matrix B B ℂ}
    (hX : X.PosSemidef) : (X.trace).im = 0 :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm

private lemma posSemidef_trace_eq_ofReal_re {B : Type*} [Fintype B] {X : Matrix B B ℂ}
    (hX : X.PosSemidef) : X.trace = ((X.trace).re : ℂ) :=
  Complex.ext rfl (posSemidef_im_trace_eq_zero hX)

/-- The Born-rule outcome probability $\mathrm{Tr}[\mathcal{M}(\rho)]$ of a quantum operation
$\mathcal{M}$ on state $\rho$. -/
def instrumentOutcomeProb {A B : Type*} [Fintype B]
    (M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Matrix A A ℂ) : ℝ :=
  ((M ρ).trace).re

/-- Explicit trace-real-part formula for `instrumentOutcomeProb`. -/
theorem instrumentOutcomeProb_def {A B : Type*} [Fintype B]
    (M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    instrumentOutcomeProb M ρ = ((M ρ).trace).re := rfl

/-- The normalized post-measurement state $\rho_j = \mathcal{M}_j(\rho) /
\mathrm{Tr}[\mathcal{M}_j(\rho)]$ conditioned on instrument outcome $j$. -/
def instrumentPostState {A B : Type*} [Fintype B]
    (M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  (instrumentOutcomeProb M ρ)⁻¹ • M ρ

/-- Explicit scalar-multiple formula for `instrumentPostState`. -/
theorem instrumentPostState_def {A B : Type*} [Fintype B]
    (M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    instrumentPostState M ρ = (instrumentOutcomeProb M ρ)⁻¹ • M ρ := rfl

/-- For any quantum operation $\mathcal{M}$ and positive semidefinite matrix $\rho$, the outcome
probability $\mathrm{Tr}[\mathcal{M}(\rho)]$ is nonnegative. -/
theorem instrumentOutcomeProb_nonneg {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsCPTN M)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ instrumentOutcomeProb M ρ :=
  posSemidef_re_trace_nonneg (hM.posSemidef hρ)

/-- For any quantum operation $\mathcal{M}$ and density matrix $\rho$, the outcome probability
$\mathrm{Tr}[\mathcal{M}(\rho)]$ is at most $1$. -/
theorem instrumentOutcomeProb_le_one {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsCPTN M)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) :
    instrumentOutcomeProb M ρ ≤ 1 := by
  have hle := (Complex.le_def.mp (hM.isTraceNonIncreasing ρ hρ.posSemidef)).1
  simpa only [instrumentOutcomeProb_def, hρ.trace, Complex.one_re] using hle

/-- For any quantum instrument $\{\mathcal{M}_j\}$ and density matrix $\rho$, the outcome
probabilities $\mathrm{Tr}[\mathcal{M}_j(\rho)]$ sum to $1$. -/
theorem sum_instrumentOutcomeProb_eq_one {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsQuantumInstrument M)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ j : ι, instrumentOutcomeProb (M j) ρ = 1 := by
  have h := congrArg Complex.re (hM.sum_trace_of_isDensityMatrix hρ)
  simpa only [instrumentOutcomeProb_def, Complex.re_sum, Complex.one_re] using h

/-- Whenever an outcome of a quantum operation $\mathcal{M}$ on a positive semidefinite matrix
$\rho$ has nonzero probability, the normalized post-measurement state `instrumentPostState M ρ` is
a valid density matrix. -/
theorem isDensityMatrix_instrumentPostState {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsCPTN M)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hp : instrumentOutcomeProb M ρ ≠ 0) :
    (instrumentPostState M ρ).IsDensityMatrix := by
  have hMρ : (M ρ).PosSemidef := hM.posSemidef hρ
  have hp_nonneg : 0 ≤ instrumentOutcomeProb M ρ := posSemidef_re_trace_nonneg hMρ
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hMρ.smul (inv_nonneg.mpr hp_nonneg), ?_⟩
  rw [instrumentPostState_def, Matrix.trace_smul, Complex.real_smul,
    posSemidef_trace_eq_ofReal_re hMρ, ← Complex.ofReal_mul, ← instrumentOutcomeProb_def,
    inv_mul_cancel₀ hp, Complex.ofReal_one]

/-- Unbiasedness of measurement-controlled post-processing: for any quantum instrument
$\{\mathcal{M}_j\}$, weights $\alpha_j$, density matrix $\rho$, and observable $O$,
$\sum_j \mathrm{Tr}[\mathcal{M}_j(\rho)] \alpha_j \mathrm{Tr}[\rho_j O] =
\mathrm{Tr}[\sum_j \alpha_j \mathcal{M}_j(\rho) O]$. -/
theorem measurementControlled_expectation_eq {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsQuantumInstrument M)
    (α : ι → ℝ) {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) (O : Matrix B B ℂ) :
    ∑ j : ι, (if instrumentOutcomeProb (M j) ρ = 0 then 0
      else instrumentOutcomeProb (M j) ρ * α j * ((instrumentPostState (M j) ρ * O).trace).re) =
      (((∑ j : ι, α j • M j) ρ * O).trace).re := by
  have hrhs : ((∑ j : ι, α j • M j) ρ * O).trace =
      ∑ j : ι, (α j : ℂ) * (M j ρ * O).trace := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul]
  rw [hrhs, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_ofReal_mul]
  by_cases hp : instrumentOutcomeProb (M j) ρ = 0
  · have hMρ0 : M j ρ = 0 :=
      ((hM.isCPTN j).posSemidef hρ.posSemidef).re_trace_eq_zero_iff.mp hp
    simp [hp, hMρ0]
  · simp only [hp, ↓reduceIte, instrumentPostState_def, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul]
    rw [mul_comm (instrumentOutcomeProb (M j) ρ) (α j), mul_assoc (α j),
      ← mul_assoc (instrumentOutcomeProb (M j) ρ), mul_inv_cancel₀ hp, one_mul]

/-- Filtered-sum form of unbiasedness for measurement-controlled post-processing, summing only
over nonzero-probability outcomes $\mathrm{Tr}[\mathcal{M}_j(\rho)] \ne 0$. -/
theorem measurementControlled_expectation_eq_filter {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsQuantumInstrument M)
    (α : ι → ℝ) {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) (O : Matrix B B ℂ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ instrumentOutcomeProb (M j) ρ ≠ 0),
      instrumentOutcomeProb (M j) ρ * α j * ((instrumentPostState (M j) ρ * O).trace).re =
      (((∑ j : ι, α j • M j) ρ * O).trace).re := by
  rw [← measurementControlled_expectation_eq hM α hρ O, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp : instrumentOutcomeProb (M j) ρ = 0 <;> simp [hp]

end MeasurementControlledExpectation

/-! ### Section 3: Observable Operator Norm Bound and Hoeffding Sample Complexity -/

section SampleComplexity

/-- The spectral / $\ell^2$ operator norm $\|O\|_\infty$ of an observable $O \in M_B(\mathbb{C})$.
-/
def observableOpNorm {B : Type*} [Fintype B] (O : Matrix B B ℂ) : ℝ :=
  let := Classical.decEq B
  ‖Matrix.toEuclideanCLM (n := B) (𝕜 := ℂ) O‖

/-- Explicit operator-norm formula for `observableOpNorm`. -/
theorem observableOpNorm_def {B : Type*} [Fintype B] (O : Matrix B B ℂ) :
    observableOpNorm O =
      let := Classical.decEq B
      ‖Matrix.toEuclideanCLM (n := B) (𝕜 := ℂ) O‖ := rfl

/-- The observable operator norm `observableOpNorm O` is nonnegative. -/
theorem observableOpNorm_nonneg {B : Type*} [Fintype B] (O : Matrix B B ℂ) :
    0 ≤ observableOpNorm O := by
  let := Classical.decEq B
  exact norm_nonneg (Matrix.toEuclideanCLM (n := B) (𝕜 := ℂ) O)

/-- Born-rule expectation bound: for any density matrix $\sigma$ and Hermitian observable $O$,
$|\mathrm{Re}\,\mathrm{Tr}[\sigma O]| \le \|O\|_\infty$. -/
theorem abs_re_trace_mul_le_observableOpNorm {B : Type*} [Fintype B]
    {σ O : Matrix B B ℂ} (hσ : σ.IsDensityMatrix) (hO : O.IsHermitian) :
    |((σ * O).trace).re| ≤ observableOpNorm O := by
  classical
  let U : Matrix B B ℂ := hO.eigenvectorUnitary
  let D : Matrix B B ℂ := Matrix.diagonal (fun i ↦ (hO.eigenvalues i : ℂ))
  have hspec : O = U * D * Uᴴ := by
    conv_lhs => rw [hO.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  let τ : Matrix B B ℂ := Uᴴ * σ * U
  have hU_mul : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.mul_star_self_of_mem hO.eigenvectorUnitary.2
  have hτ : τ.IsDensityMatrix := by
    simpa only [τ, Matrix.conjTranspose_conjTranspose] using
      (Matrix.isDensityMatrix_conj_iff_of_conjTranspose_mul_self hU_mul).mpr hσ
  have htrace : (σ * O).trace = (τ * D).trace := by
    rw [hspec]
    calc (σ * (U * D * Uᴴ)).trace
        = ((σ * (U * D)) * Uᴴ).trace := by rw [← Matrix.mul_assoc]
      _ = (Uᴴ * (σ * (U * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * σ * U) * D).trace := by simp only [Matrix.mul_assoc]
  have hdiag : (τ * D).trace = ∑ i : B, τ i i * (hO.eigenvalues i : ℂ) := by
    simp [Matrix.trace, Matrix.mul_diagonal, D]
  have hτ_diag_nn : ∀ i : B, 0 ≤ τ i i := fun i ↦ by
    have hq := hτ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm] using hq
  have hτ_re : ∀ i : B, 0 ≤ (τ i i).re := fun i ↦ (Complex.nonneg_iff.mp (hτ_diag_nn i)).1
  have hτ_im : ∀ i : B, (τ i i).im = 0 := fun i ↦ (Complex.nonneg_iff.mp (hτ_diag_nn i)).2.symm
  have hτ_sum : ∑ i : B, (τ i i).re = 1 := by
    have h := congrArg Complex.re hτ.trace
    simpa [Matrix.trace, Complex.re_sum] using h
  have hop : observableOpNorm O = ‖hO.eigenvalues‖ := by
    open scoped Matrix.Norms.L2Operator in
    rw [observableOpNorm_def, Matrix.l2_opNorm_toEuclideanCLM]
    convert hO.l2_opNorm_eq_norm_eigenvalues
  have heig : ∀ i : B, |hO.eigenvalues i| ≤ observableOpNorm O := fun i ↦ by
    rw [hop, ← Real.norm_eq_abs]
    exact norm_le_pi_norm hO.eigenvalues i
  calc |((σ * O).trace).re|
      = |∑ i : B, (τ i i).re * hO.eigenvalues i| := by
        rw [htrace, hdiag, Complex.re_sum]
        refine congrArg abs (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [hτ_im i]
    _ ≤ ∑ i : B, |(τ i i).re * hO.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : B, (τ i i).re * |hO.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hτ_re i)]
    _ ≤ ∑ i : B, (τ i i).re * observableOpNorm O := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (heig i) (hτ_re i)
    _ = (∑ i : B, (τ i i).re) * observableOpNorm O := (Finset.sum_mul _ _ _).symm
    _ = 1 * observableOpNorm O := by rw [hτ_sum]
    _ = observableOpNorm O := one_mul _

/-- Sub-normalized expectation bound for quantum operations: for any CPTN map $\Phi$, density
matrix $\rho$, and Hermitian observable $O$,
$|\mathrm{Re}\,\mathrm{Tr}[\Phi(\rho) O]| \le \|O\|_\infty$. -/
theorem abs_re_trace_mul_le_of_isCPTN {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : QuantumChannel.IsCPTN Φ)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) {O : Matrix B B ℂ} (hO : O.IsHermitian) :
    |((Φ ρ * O).trace).re| ≤ observableOpNorm O := by
  by_cases hp : instrumentOutcomeProb Φ ρ = 0
  · have hΦρ0 : Φ ρ = 0 :=
      (hΦ.posSemidef hρ.posSemidef).re_trace_eq_zero_iff.mp hp
    simpa [hΦρ0] using observableOpNorm_nonneg O
  · have hσ : (instrumentPostState Φ ρ).IsDensityMatrix :=
      isDensityMatrix_instrumentPostState hΦ hρ.posSemidef hp
    have hp0 : 0 ≤ instrumentOutcomeProb Φ ρ :=
      instrumentOutcomeProb_nonneg hΦ hρ.posSemidef
    have hp1 : instrumentOutcomeProb Φ ρ ≤ 1 :=
      instrumentOutcomeProb_le_one hΦ hρ
    have hdecomp : Φ ρ = instrumentOutcomeProb Φ ρ • instrumentPostState Φ ρ := by
      rw [instrumentPostState_def, smul_smul, mul_inv_cancel₀ hp, one_smul]
    calc |((Φ ρ * O).trace).re|
        = |instrumentOutcomeProb Φ ρ * ((instrumentPostState Φ ρ * O).trace).re| := by
          conv_lhs => rw [hdecomp]
          simp [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
      _ = instrumentOutcomeProb Φ ρ * |((instrumentPostState Φ ρ * O).trace).re| := by
          rw [abs_mul, abs_of_nonneg hp0]
      _ ≤ 1 * observableOpNorm O :=
          mul_le_mul hp1 (abs_re_trace_mul_le_observableOpNorm hσ hO)
            (abs_nonneg _) zero_le_one
      _ = observableOpNorm O := one_mul _

/-- The base sample-complexity factor
$K(\delta, \varepsilon, \|O\|_\infty) = \frac{2\|O\|_\infty^2 \log(2/\delta)}{\varepsilon^2}$. -/
def sampleComplexityFactor (δ ε opNormO : ℝ) : ℝ :=
  2 * opNormO ^ 2 * Real.log (2 / δ) / ε ^ 2

/-- Explicit algebraic formula for `sampleComplexityFactor`. -/
theorem sampleComplexityFactor_def (δ ε opNormO : ℝ) :
    sampleComplexityFactor δ ε opNormO = 2 * opNormO ^ 2 * Real.log (2 / δ) / ε ^ 2 := rfl

/-- For $\delta \in (0, 1]$, the sample complexity factor `sampleComplexityFactor δ ε opNormO` is
nonnegative. -/
theorem sampleComplexityFactor_nonneg {δ ε opNormO : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ sampleComplexityFactor δ ε opNormO := by
  have hlog : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  rw [sampleComplexityFactor_def]
  positivity

/-- General i.i.d. bounded-estimator Hoeffding sample complexity theorem: if $\{X_i\}$ are
independent measurable random variables bounded in $[-B, B]$ almost surely with common mean
$\mathbb{E}[X_i] = \mu_{\mathrm{target}}$, then for $\varepsilon > 0$, $\delta \in (0, 1]$, and
$M \ge B^2 \frac{2 \log(2/\delta)}{\varepsilon^2}$ ($M \ge 1$), the empirical average deviates from
$\mu_{\mathrm{target}}$ by at least $\varepsilon$ with probability at most $\delta$. -/
theorem hoeffding_sample_complexity
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (target B δ ε : ℝ) (M : ℕ)
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (hMeas : ∀ i, Measurable (X i))
    (hBnd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-B) B)
    (hExp : ∀ i, μ[X i] = target)
    (hB0 : 0 ≤ B) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hM_pos : 0 < M)
    (hM : (M : ℝ) ≥ B ^ 2 * (2 * Real.log (2 / δ) / ε ^ 2)) :
    μ.real {ω | ε ≤ |(∑ i ∈ Finset.range M, X i ω) / (M : ℝ) - target|} ≤ δ := by
  rcases eq_or_lt_of_le hB0 with rfl | hB_pos
  · have hX0 : ∀ i, X i =ᵐ[μ] 0 := fun i ↦ by
      filter_upwards [hBnd i] with ω hω
      simpa using hω
    have htarget0 : target = 0 := by
      simpa using (hExp 0).symm.trans (integral_congr_ae (hX0 0))
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range M, X i ω = 0 :=
      (Finset.eventually_all (Finset.range M)).mpr fun i _ ↦ hX0 i
    have hnull : μ {ω | ε ≤ |(∑ i ∈ Finset.range M, X i ω) / (M : ℝ) - target|} = 0 := by
      have hae : ∀ᵐ ω ∂μ, ¬ (ε ≤ |(∑ i ∈ Finset.range M, X i ω) / (M : ℝ) - target|) := by
        filter_upwards [hall] with ω hω
        simp only [Finset.sum_eq_zero hω, zero_div, htarget0, sub_zero, abs_zero, not_le]
        exact hε
      have hae' := ae_iff.mp hae
      simp_rw [not_not] at hae'
      exact hae'
    simp [Measure.real, hnull, hδ0.le]
  · have _ : δ ≤ 1 := hδ1
    let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - target
    let c : ℝ≥0 := ⟨B ^ 2, sq_nonneg B⟩
    have hc_eq : (‖B - (-B)‖₊ / 2) ^ 2 = c := by
      apply NNReal.eq
      push_cast
      rw [Real.norm_eq_abs, show B - (-B) = 2 * B by ring, abs_of_nonneg (by linarith)]
      ring_nf
      rfl
    have hSubG : ∀ i, HasSubgaussianMGF (Y i) c μ := fun i ↦ by
      have h := hasSubgaussianMGF_of_mem_Icc (hMeas i).aemeasurable (hBnd i)
      rw [hExp i, hc_eq] at h
      exact h
    have hSubGNeg : ∀ i, HasSubgaussianMGF (fun ω ↦ -Y i ω) c μ :=
      fun i ↦ (hSubG i).neg
    have hIndepY : ProbabilityTheory.iIndepFun Y μ :=
      hIndep.comp (fun _ x ↦ x - target) (fun _ ↦ by fun_prop)
    have hIndepNegY : ProbabilityTheory.iIndepFun (fun i ω ↦ -Y i ω) μ :=
      hIndep.comp (fun _ x ↦ -(x - target)) (fun _ ↦ by fun_prop)
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hset : {ω | ε ≤ |(∑ i ∈ Finset.range M, X i ω) / (M : ℝ) - target|} =
        {ω | (M : ℝ) * ε ≤ ∑ i ∈ Finset.range M, Y i ω} ∪
          {ω | (M : ℝ) * ε ≤ ∑ i ∈ Finset.range M, -Y i ω} := by
      ext ω
      have hsum_eq : (∑ i ∈ Finset.range M, X i ω) / (M : ℝ) - target =
          (∑ i ∈ Finset.range M, Y i ω) / (M : ℝ) := by
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rw [hsum_eq, abs_div, abs_of_pos hM_real, le_div_iff₀' hM_real, le_abs,
        Finset.sum_neg_distrib]
    have hexp_le : Real.exp (-((M : ℝ) * ε) ^ 2 / (2 * (M : ℝ) * (c : ℝ))) ≤ δ / 2 := by
      have hlog_le : Real.log (2 / δ) ≤ ((M : ℝ) * ε) ^ 2 / (2 * (M : ℝ) * B ^ 2) := by
        have hM_ne : (M : ℝ) ≠ 0 := hM_real.ne'
        rw [show ((M : ℝ) * ε) ^ 2 / (2 * (M : ℝ) * B ^ 2) =
          (M : ℝ) * ε ^ 2 / (2 * B ^ 2) by field_simp]
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hM (sq_nonneg ε)
        have hε_ne : ε ≠ 0 := hε.ne'
        have hlhs : B ^ 2 * (2 * Real.log (2 / δ) / ε ^ 2) * ε ^ 2 =
            Real.log (2 / δ) * (2 * B ^ 2) := by
          field_simp
        linarith
      change Real.exp (-((M : ℝ) * ε) ^ 2 / (2 * (M : ℝ) * B ^ 2)) ≤ δ / 2
      calc Real.exp (-((M : ℝ) * ε) ^ 2 / (2 * (M : ℝ) * B ^ 2))
          = Real.exp (-(((M : ℝ) * ε) ^ 2 / (2 * (M : ℝ) * B ^ 2))) := by ring_nf
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
        _ = Real.exp (Real.log (δ / 2)) := by
            rw [← Real.log_inv, inv_div]
        _ = δ / 2 := Real.exp_log (by positivity)
    have htail1 : μ.real {ω | (M : ℝ) * ε ≤ ∑ i ∈ Finset.range M, Y i ω} ≤ δ / 2 :=
      (ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
        hIndepY (n := M) (fun i _ ↦ hSubG i) (by positivity)).trans hexp_le
    have htail2 : μ.real {ω | (M : ℝ) * ε ≤ ∑ i ∈ Finset.range M, -Y i ω} ≤ δ / 2 :=
      (ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
        hIndepNegY (n := M) (fun i _ ↦ hSubGNeg i) (by positivity)).trans hexp_le
    rw [hset]
    exact (measureReal_union_le _ _).trans (by linarith)

/-- QPD Hoeffding sample complexity: to estimate $\mathrm{Re}\,\mathrm{Tr}[\mathcal{E}(\rho)O]$
within additive error $\varepsilon > 0$ with failure probability at most $\delta \in (0, 1]$ using
i.i.d. QPD rounds bounded by $\gamma \|O\|_\infty$, it suffices to take
$M \ge \gamma^2 K(\delta, \varepsilon, \|O\|_\infty)$ samples. -/
theorem qpd_sample_complexity {ι A B : Type*} [Fintype ι] [Fintype B]
    (α : ι → ℝ) (N : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hE : E = ∑ j : ι, α j • N j)
    (hγ : qpdGamma α ≠ 0) (ρ : Matrix A A ℂ) (O : Matrix B B ℂ)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (δ ε : ℝ) (M : ℕ)
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (hMeas : ∀ i, Measurable (X i))
    (hBnd : ∀ i, ∀ᵐ ω ∂μ,
      X i ω ∈ Set.Icc (-(qpdGamma α * observableOpNorm O))
        (qpdGamma α * observableOpNorm O))
    (hExp : ∀ i, μ[X i] =
      ∑ j : ι, qpdProb α j * Real.sign (α j) * qpdGamma α * ((N j ρ * O).trace).re)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hM_pos : 0 < M)
    (hM : (M : ℝ) ≥ (qpdGamma α) ^ 2 * sampleComplexityFactor δ ε (observableOpNorm O)) :
    μ.real {ω | ε ≤ |(∑ i ∈ Finset.range M, X i ω) / (M : ℝ) - ((E ρ * O).trace).re|} ≤ δ := by
  have hExp' : ∀ i, μ[X i] = ((E ρ * O).trace).re :=
    fun i ↦ (hExp i).trans (qpd_expectation_re_eq hE hγ ρ O)
  have hB0 : 0 ≤ qpdGamma α * observableOpNorm O :=
    mul_nonneg (qpdGamma_nonneg α) (observableOpNorm_nonneg O)
  have hM' : (M : ℝ) ≥
      (qpdGamma α * observableOpNorm O) ^ 2 * (2 * Real.log (2 / δ) / ε ^ 2) := by
    rw [sampleComplexityFactor_def] at hM
    linarith [show (qpdGamma α * observableOpNorm O) ^ 2 * (2 * Real.log (2 / δ) / ε ^ 2) =
      (qpdGamma α) ^ 2 * (2 * observableOpNorm O ^ 2 * Real.log (2 / δ) / ε ^ 2) by ring]
  exact hoeffding_sample_complexity Ω μ X ((E ρ * O).trace).re
    (qpdGamma α * observableOpNorm O) δ ε M hIndep hMeas hBnd hExp' hB0 hε hδ0 hδ1 hM_pos hM'

/-- Per-outcome estimator bound for measurement-controlled post-processing: on any nonzero
outcome $j$ of a quantum instrument $\{\mathcal{M}_j\}$, the post-processed expectation
$\alpha_j \mathrm{Re}\,\mathrm{Tr}[\rho_j O]$ has magnitude at most
$\alpha_{\max} \|O\|_\infty$, where $\alpha_{\max} = \max_k |\alpha_k|$. -/
theorem measurementControlled_outcome_bound {ι A B : Type*}
    [Fintype ι] [Nonempty ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsQuantumInstrument M)
    (α : ι → ℝ) {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix)
    {O : Matrix B B ℂ} (hO : O.IsHermitian) {j : ι}
    (hp : instrumentOutcomeProb (M j) ρ ≠ 0) :
    |α j * ((instrumentPostState (M j) ρ * O).trace).re| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α k|) * observableOpNorm O := by
  have hσ : (instrumentPostState (M j) ρ).IsDensityMatrix :=
    isDensityMatrix_instrumentPostState (hM.isCPTN j) hρ.posSemidef hp
  have htr : |((instrumentPostState (M j) ρ * O).trace).re| ≤ observableOpNorm O :=
    abs_re_trace_mul_le_observableOpNorm hσ hO
  have hα : |α j| ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α k|) :=
    Finset.le_sup' (fun k ↦ |α k|) (Finset.mem_univ j)
  rw [abs_mul]
  exact mul_le_mul hα htr (abs_nonneg _) (le_trans (abs_nonneg (α j)) hα)

/-- Measurement-controlled post-processing Hoeffding sample complexity: to estimate
$\mathrm{Re}\,\mathrm{Tr}[\sum_j \alpha_j \mathcal{M}_j(\rho) O]$ within additive error
$\varepsilon > 0$ with failure probability at most $\delta \in (0, 1]$ using i.i.d. instrument
rounds bounded by $\alpha_{\max} \|O\|_\infty$ ($\alpha_{\max} = \max_j |\alpha_j|$), it suffices
to take $n \ge \alpha_{\max}^2 K(\delta, \varepsilon, \|O\|_\infty)$ samples. -/
theorem measurementControlled_sample_complexity {ι A B : Type*}
    [Fintype ι] [Nonempty ι] [Fintype A] [Fintype B]
    (α : ι → ℝ) (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hM : QuantumChannel.IsQuantumInstrument M)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) (O : Matrix B B ℂ)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (δ ε : ℝ) (n : ℕ)
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (hMeas : ∀ i, Measurable (X i))
    (hBnd : ∀ i, ∀ᵐ ω ∂μ,
      X i ω ∈ Set.Icc
        (-(Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) * observableOpNorm O))
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) * observableOpNorm O))
    (hExp : ∀ i, μ[X i] = ∑ j : ι, (if instrumentOutcomeProb (M j) ρ = 0 then 0
      else instrumentOutcomeProb (M j) ρ * α j * ((instrumentPostState (M j) ρ * O).trace).re))
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn_pos : 0 < n)
    (hn : (n : ℝ) ≥ (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|)) ^ 2 *
      sampleComplexityFactor δ ε (observableOpNorm O)) :
    μ.real {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) -
      (((∑ j : ι, α j • M j) ρ * O).trace).re|} ≤ δ := by
  let α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|)
  have hExp' : ∀ i, μ[X i] = (((∑ j : ι, α j • M j) ρ * O).trace).re :=
    fun i ↦ (hExp i).trans (measurementControlled_expectation_eq hM α hρ O)
  have hα_nonneg : 0 ≤ α_max := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact le_trans (abs_nonneg (α j₀)) (Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ j₀))
  have hB0 : 0 ≤ α_max * observableOpNorm O :=
    mul_nonneg hα_nonneg (observableOpNorm_nonneg O)
  have hn' : (n : ℝ) ≥
      (α_max * observableOpNorm O) ^ 2 * (2 * Real.log (2 / δ) / ε ^ 2) := by
    rw [sampleComplexityFactor_def] at hn
    linarith [show (α_max * observableOpNorm O) ^ 2 * (2 * Real.log (2 / δ) / ε ^ 2) =
      α_max ^ 2 * (2 * observableOpNorm O ^ 2 * Real.log (2 / δ) / ε ^ 2) by ring]
  exact hoeffding_sample_complexity Ω μ X (((∑ j : ι, α j • M j) ρ * O).trace).re
    (α_max * observableOpNorm O) δ ε n hIndep hMeas hBnd hExp' hB0 hε hδ0 hδ1 hn_pos hn'

/-- Overhead comparison: for any weight family $\alpha$ on a nonempty finite index set $\iota$, the
measurement-controlled post-processing overhead $\alpha_{\max} = \max_j |\alpha_j|$ never exceeds
the corresponding QPD $\ell^1$-sum overhead $\gamma = \sum_j |\alpha_j|$. -/
theorem measurementControlled_overhead_le_qpd {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) ≤ qpdGamma α :=
  Finset.sup'_le _ _ fun j _ ↦ abs_le_qpdGamma α j

/-- Sample complexity comparison: for any weight family $\alpha$ on a nonempty finite index set
$\iota$ and confidence parameter $\delta \in (0, 1]$, the Hoeffding sample threshold for
measurement-controlled post-processing is at most that of QPD. -/
theorem measurementControlled_sampleComplexity_le_qpd {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) {δ ε opNormO : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|)) ^ 2 *
      sampleComplexityFactor δ ε opNormO ≤
      (qpdGamma α) ^ 2 * sampleComplexityFactor δ ε opNormO := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hα_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) :=
    le_trans (abs_nonneg (α j₀)) (Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ j₀))
  have hsq : (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|)) ^ 2 ≤ (qpdGamma α) ^ 2 :=
    sq_le_sq' (by linarith [qpdGamma_nonneg α]) (measurementControlled_overhead_le_qpd α)
  exact mul_le_mul_of_nonneg_right hsq (sampleComplexityFactor_nonneg hδ0 hδ1)

end SampleComplexity

/-! ### Section 4: Canonical Estimator Realizations and Qubit Separation Witness -/

section CanonicalRealizationsAndWitness

private lemma exists_iid_finite_estimator {ι : Type*} [Fintype ι]
    (p v : ι → ℝ) (B target : ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : ι, p j = 1)
    (hv : ∀ j, v j ∈ Set.Icc (-B) B) (htarget : ∑ j : ι, p j * v j = target) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-B) B) ∧
      (∀ i, μ[X i] = target) := by
  let ν : Measure ℝ := ∑ j : ι, ENNReal.ofReal (p j) • Measure.dirac (v j)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp0 j, hp1, ENNReal.ofReal_one]
  obtain ⟨Ω, mΩ, μ, X, hMeas, hLaw, hIndep, hProb⟩ := ProbabilityTheory.exists_iid ℕ ν
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc (-B) B := by
    rw [ae_iff]
    simp only [ν, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : v j ∉ {x | x ∉ Set.Icc (-B) B} := by simpa using hv j
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot, mul_zero]
  have hInt : ∀ j ∈ Finset.univ,
      Integrable id (ENNReal.ofReal (p j) • Measure.dirac (v j)) := fun j _ ↦
    (integrable_dirac (eNorm_lt_top : ‖(id : ℝ → ℝ) (v j)‖ₑ < ⊤)).smul_measure
      ENNReal.ofReal_ne_top
  have hν_int : ∫ x, x ∂ν = target := by
    change ∫ x, id x ∂(∑ j ∈ Finset.univ, ENNReal.ofReal (p j) • Measure.dirac (v j)) = target
    rw [integral_finsetSum_measure hInt]
    simp only [integral_smul_measure, integral_dirac, id_eq, smul_eq_mul]
    rw [← htarget]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hp0 j)]
  refine ⟨Ω, mΩ, μ, X, hProb, hIndep, hMeas, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ae_of_ae_map (hLaw i).aemeasurable ((hLaw i).map_eq ▸ hν_ae)
  · rw [(hLaw i).integral_eq, hν_int]

/-- Existence of an i.i.d. bounded estimator sequence realizing QPD sampling for any nonzero
CPTN decomposition $(\alpha, \mathcal{N})$ of $\mathcal{E}$, density matrix $\rho$, and Hermitian
observable $O$. -/
theorem exists_qpd_iid_estimator {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    (α : ι → ℝ) (N : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : ∀ j, QuantumChannel.IsCPTN (N j))
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hE : E = ∑ j : ι, α j • N j)
    (hγ : qpdGamma α ≠ 0) {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix)
    {O : Matrix B B ℂ} (hO : O.IsHermitian) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂μ,
        X i ω ∈ Set.Icc (-(qpdGamma α * observableOpNorm O))
          (qpdGamma α * observableOpNorm O)) ∧
      (∀ i, μ[X i] = ((E ρ * O).trace).re) := by
  let v : ι → ℝ := fun j ↦ Real.sign (α j) * qpdGamma α * ((N j ρ * O).trace).re
  refine exists_iid_finite_estimator (qpdProb α) v (qpdGamma α * observableOpNorm O)
    ((E ρ * O).trace).re (qpdProb_nonneg α) (sum_qpdProb_eq_one hγ) (fun j ↦ ?_) ?_
  · rw [Set.mem_Icc, ← abs_le]
    have hsgn : |Real.sign (α j)| ≤ 1 := by
      rcases Real.sign_apply_eq (α j) with h | h | h <;> simp [h]
    have htr : |((N j ρ * O).trace).re| ≤ observableOpNorm O :=
      abs_re_trace_mul_le_of_isCPTN (hN j) hρ hO
    calc |Real.sign (α j) * qpdGamma α * ((N j ρ * O).trace).re|
        = |Real.sign (α j)| * qpdGamma α * |((N j ρ * O).trace).re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (qpdGamma_nonneg α)]
      _ ≤ 1 * qpdGamma α * observableOpNorm O :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsgn (qpdGamma_nonneg α))
            htr (abs_nonneg _) (mul_nonneg zero_le_one (qpdGamma_nonneg α))
      _ = qpdGamma α * observableOpNorm O := by rw [one_mul]
  · simp_rw [v, ← mul_assoc]
    exact qpd_expectation_re_eq hE hγ ρ O

/-- Existence of an i.i.d. bounded estimator sequence realizing measurement-controlled
post-processing for any quantum instrument $\{\mathcal{M}_j\}$, weights $\alpha_j$, density
matrix $\rho$, and Hermitian observable $O$. -/
theorem exists_measurementControlled_iid_estimator {ι A B : Type*}
    [Fintype ι] [Nonempty ι] [Fintype A] [Fintype B]
    (α : ι → ℝ) (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hM : QuantumChannel.IsQuantumInstrument M)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix)
    {O : Matrix B B ℂ} (hO : O.IsHermitian) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂μ,
        X i ω ∈ Set.Icc
          (-(Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) * observableOpNorm O))
          (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) * observableOpNorm O)) ∧
      (∀ i, μ[X i] = (((∑ j : ι, α j • M j) ρ * O).trace).re) := by
  let α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|)
  let v : ι → ℝ := fun j ↦
    if instrumentOutcomeProb (M j) ρ = 0 then 0
    else α j * ((instrumentPostState (M j) ρ * O).trace).re
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hα_nonneg : 0 ≤ α_max :=
    le_trans (abs_nonneg (α j₀)) (Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ j₀))
  refine exists_iid_finite_estimator (fun j ↦ instrumentOutcomeProb (M j) ρ) v
    (α_max * observableOpNorm O) (((∑ j : ι, α j • M j) ρ * O).trace).re
    (fun j ↦ instrumentOutcomeProb_nonneg (hM.isCPTN j) hρ.posSemidef)
    (sum_instrumentOutcomeProb_eq_one hM hρ) (fun j ↦ ?_) ?_
  · rw [Set.mem_Icc, ← abs_le]
    by_cases hp : instrumentOutcomeProb (M j) ρ = 0
    · simp [v, hp, mul_nonneg hα_nonneg (observableOpNorm_nonneg O)]
    · simp only [v, hp, ↓reduceIte]
      exact measurementControlled_outcome_bound hM α hρ hO hp
  · rw [← measurementControlled_expectation_eq hM α hρ O]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : instrumentOutcomeProb (M j) ρ = 0 <;> simp [v, hp, mul_assoc]

/-- Concrete qubit witness demonstrating strict overhead reduction: for the computational-basis
projective quantum instrument $\{\mathcal{M}_0, \mathcal{M}_1\}$ on $M_2(\mathbb{C})$ with
weights $\alpha_0 = 1$, $\alpha_1 = -1$ simulating the dephasing-$Z$ map $\mathcal{M}_0 -
\mathcal{M}_1$, measurement-controlled post-processing achieves unit overhead $\alpha_{\max} = 1$,
strictly below the QPD $\ell^1$ overhead $\gamma = 2$. -/
theorem exists_qubit_strict_overhead_reduction :
    ∃ (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (α : Fin 2 → ℝ),
      QuantumChannel.IsQuantumInstrument M ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) = 1 ∧
      qpdGamma α = 2 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) < qpdGamma α := by
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ Matrix.single j j (1 : ℂ)
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    { toFun := fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j
      map_add' := fun X Y : Matrix (Fin 2) (Fin 2) ℂ ↦ by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        change (P j * (c • X) : Matrix (Fin 2) (Fin 2) ℂ) * P j =
          c • ((P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j)
        simp }
  let α : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
  have hPj (j : Fin 2) : (P j)ᴴ = P j := by
    ext a b; simp [P, Matrix.single_apply, and_comm]
  have hcp (j : Fin 2) : QuantumChannel.IsCompletelyPositive (M j) :=
    QuantumChannel.isCompletelyPositive_of_kraus (fun _ : Unit ↦ P j) fun X ↦ by
      simp [M, hPj j]
  have htr (j : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ((P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j).trace = X j j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P, Matrix.single_apply,
      Fin.sum_univ_two]
    fin_cases j <;> simp
  have hinst : QuantumChannel.IsQuantumInstrument M := by
    rw [QuantumChannel.isQuantumInstrument_iff_isTracePreserving]
    refine ⟨hcp, fun X ↦ ?_⟩
    simp only [LinearMap.sum_apply, Matrix.trace_sum, LinearMap.coe_mk, AddHom.coe_mk, M]
    simp_rw [htr]
    rfl
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |α j|) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> simp [α]
    · have h0 := Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ (0 : Fin 2))
      simp only [α, ↓reduceIte, abs_one] at h0
      exact h0
  have hgam : qpdGamma α = 2 := by
    rw [qpdGamma_def, Fin.sum_univ_two]
    norm_num [α]
  exact ⟨M, α, hinst, hsup, hgam, by linarith⟩

end CanonicalRealizationsAndWitness

end Papers.arxiv_2309_09963

end
