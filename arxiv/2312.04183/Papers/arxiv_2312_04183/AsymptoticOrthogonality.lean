module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2312_04183.ConstellationAndReceivers

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Asymptotic Orthogonality of 1-Bit BLMMSE Channel Estimates

This module formalizes Lemma 1 (`\label{lemma1}`, Eq. `\eqref{eq:as_orth}`) and Appendix B
(`\label{sec:App B}`, Eqs. `\eqref{eq:Sigma_n}`, `\eqref{eq:Eh~M}`, `\eqref{eq:Phi}`,
`\eqref{eq:h'h (1)}`, `\eqref{eq:h'h (3)}`, `\eqref{eq:h'h (5)}`, `\eqref{eq:h'h (6)}`) of
Amin Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with
1-Bit ADCs: Analysis and Joint Detection"* (`arXiv:2312.04183v3`).

## Main declarations

* `Papers.«arxiv-2312.04183».bussgangPilotNoiseCov`, `Papers.«arxiv-2312.04183».blmmseWeightMat`,
  `Papers.«arxiv-2312.04183».blmmseChannelEstInner_bussgangExpansion`,
  `Papers.«arxiv-2312.04183».expectedChannelEstInner`,
  `Papers.«arxiv-2312.04183».expectedChannelEstNormSq`: Appendix B Bussgang effective pilot noise
  covariance $\mathbf{C}_{\mathbf{n}}$, estimator weight matrix $\mathbf{X}_k$, four-term quadratic
  expansion, and expected inner-product and squared-norm trace formulas.
* `Papers.«arxiv-2312.04183».pilotQuantizedCorrMat`, `Papers.«arxiv-2312.04183».pilotCorrBilin`,
  `Papers.«arxiv-2312.04183».expectedChannelEstInner_iidRayleigh`,
  `Papers.«arxiv-2312.04183».expectedChannelEstNormSq_iidRayleigh`,
  `Papers.«arxiv-2312.04183».normalizedExpectedChannelEstInner_iidRayleigh`: i.i.d. Rayleigh fading
  quantized pilot correlation matrix $\boldsymbol{\Phi}$ and Kronecker trace reductions.
* `Papers.«arxiv-2312.04183».IsCirculant`, `Papers.«arxiv-2312.04183».dftPilotVec`,
  `Papers.«arxiv-2312.04183».pilotCorrBilin_eq_zero_of_isCirculant_dftPilotVec`: circulant pilot
  correlation structure and DFT pilot orthogonality.
* `Papers.«arxiv-2312.04183».antChannelNoiseLaw`,
  `Papers.«arxiv-2312.04183».iidRayleighAntennaProductLaw`,
  `Papers.«arxiv-2312.04183».normalizedChannelEstInner`,
  `Papers.«arxiv-2312.04183».tendsto_ae_channelEst_normalizedInner_infinitePi`,
  `Papers.«arxiv-2312.04183».tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi`,
  `Papers.«arxiv-2312.04183».tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi_dft`:
  almost-sure Lemma 1 convergence across `Measure.infinitePi` via the strong law of large numbers.

## Source correspondence

* Section III-B, Lemma 1, Eq. `\eqref{eq:as_orth}` (`\label{lemma1}`), and Eq. `\eqref{eq:Eh_hat}`:
  `expectedChannelEstNormSq`, `expectedChannelEstNormSq_eq_trace`, `normalizedChannelEstInner`,
  `tendsto_ae_channelEst_normalizedInner_infinitePi`,
  `tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi`,
  `tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi_dft`.
* Appendix B, Eqs. `\eqref{eq:Sigma_n}`, `\eqref{eq:Eh~M}`, `\eqref{eq:Phi}`,
  `\eqref{eq:h'h (1)}`, `\eqref{eq:h'h (3)}`, `\eqref{eq:h'h (5)}`, `\eqref{eq:h'h (6)}`
  (`\label{sec:App B}`): `bussgangPilotNoiseCov`, `blmmseWeightMat`,
  `blmmseChannelEstInner_bussgangExpansion`, `bussgang_trace_decomposition_channelEstInner`,
  `pilotQuantizedCorrMat`, `pilotCorrBilin`, `expectedChannelEstNormSq_iidRayleigh`,
  `normalizedExpectedChannelEstInner_iidRayleigh`,
  `pilotCorrBilin_eq_zero_of_isCirculant_dftPilotVec`.
-/

public section
noncomputable section
open scoped Matrix ComplexConjugate Real ENNReal Function InnerProductSpace ComplexOrder MatrixOrder
open Matrix Complex Real MeasureTheory ProbabilityTheory Filter Topology
namespace Papers.arxiv_2312_04183

/-! ### Appendix B: Estimator Weight Matrix, Effective Noise Covariance, and Expected Norm -/

section BussgangCov
variable {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq M_idx]

/-- Effective pilot noise covariance (`\eqref{eq:Sigma_n}`). -/
def bussgangPilotNoiseCov (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) :
    Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ :=
  C_rp - (ρ : ℂ) • (A_p * (kroneckerPilot M_idx P).map star * channelBlockCov C_h *
    (kroneckerPilot M_idx P)ᵀ * A_p)
theorem bussgangPilotNoiseCov_def (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) :
    bussgangPilotNoiseCov ρ C_h P A_p C_rp = C_rp - (ρ : ℂ) • (A_p *
      (kroneckerPilot M_idx P).map star * channelBlockCov C_h * (kroneckerPilot M_idx P)ᵀ * A_p) :=
  (rfl)

/-- Signal-plus-noise covariance identity for `bussgangPilotNoiseCov`. -/
theorem add_bussgangPilotNoiseCov (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) :
    (ρ : ℂ) • (A_p * (kroneckerPilot M_idx P).map star * channelBlockCov C_h *
      (kroneckerPilot M_idx P)ᵀ * A_p) + bussgangPilotNoiseCov ρ C_h P A_p C_rp = C_rp := by
  rw [bussgangPilotNoiseCov_def, add_sub_cancel]

end BussgangCov

section AppendixB
variable {M_idx K_idx τ_idx : Type*} [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq M_idx] [DecidableEq τ_idx]

/-- BLMMSE weight matrix $\mathbf{X}_k \triangleq \mathbf{C}_{\mathbf{h}_k}
\bar{\mathbf{P}}_k^{\mathrm{T}}\mathbf{A}_{\mathrm{p}}\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}^{-1}$.
-/
def blmmseWeightMat (C_hk : Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) : Matrix M_idx (τ_idx × M_idx) ℂ :=
  C_hk * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹
theorem blmmseWeightMat_def (C_hk : Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (k : K_idx)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) :
    blmmseWeightMat C_hk P k A_p C_rp = C_hk * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹ := (rfl)

/-- The per-UE BLMMSE channel estimate $\hat{\mathbf{h}}_k$ expressed via `blmmseWeightMat`. -/
theorem blmmseChannelEstUE_eq_blmmseWeightMat (ρ : ℝ) (C_hk : Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : τ_idx × M_idx → ℂ) :
    blmmseChannelEstUE ρ C_hk P k A_p C_rp r_p =
      (√ρ : ℂ) • (blmmseWeightMat C_hk P k A_p C_rp *ᵥ r_p) := by
  rw [blmmseChannelEstUE_def, blmmseWeightMat_def]

private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
private lemma quad_conj_mulVec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M₁ : Matrix γ α ℂ) (W : Matrix γ γ ℂ) (M₂ : Matrix γ β ℂ) (x : α → ℂ) (y : β → ℂ) :
    star (M₁ *ᵥ x) ⬝ᵥ (W *ᵥ (M₂ *ᵥ y)) = star x ⬝ᵥ ((M₁ᴴ * W * M₂) *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Quadratic form $\hat{\mathbf{h}}_k^{\mathrm{H}}\hat{\mathbf{h}}_{k'} =
\rho\,\mathbf{r}_{\mathrm{p}}^{\mathrm{H}}\mathbf{X}_k^{\mathrm{H}}\mathbf{X}_{k'}
\mathbf{r}_{\mathrm{p}}$ (`\eqref{eq:h'h (1)}`). -/
theorem dotProduct_star_blmmseChannelEstUE {ρ : ℝ} (hρ : 0 ≤ ρ)
    (C_hk C_hk' : Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (r_p : τ_idx × M_idx → ℂ) :
    star (blmmseChannelEstUE ρ C_hk P k A_p C_rp r_p) ⬝ᵥ
        blmmseChannelEstUE ρ C_hk' P k' A_p C_rp r_p =
      (ρ : ℂ) * (star r_p ⬝ᵥ (((blmmseWeightMat C_hk P k A_p C_rp)ᴴ *
        blmmseWeightMat C_hk' P k' A_p C_rp) *ᵥ r_p)) := by
  rw [blmmseChannelEstUE_eq_blmmseWeightMat, blmmseChannelEstUE_eq_blmmseWeightMat, star_smul,
    star_ofReal_complex, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show (√ρ : ℂ) * √ρ = ρ from mod_cast Real.mul_self_sqrt hρ, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Corrected four-term quadratic Bussgang expansion of
$\hat{\mathbf{h}}_k^{\mathrm{H}}\hat{\mathbf{h}}_{k'}$ (restoring $\rho$ on the fourth term of
`\eqref{eq:h'h (1)}`, line 783). -/
theorem blmmseChannelEstInner_bussgangExpansion {ρ : ℝ} (hρ : 0 ≤ ρ) [Fintype K_idx]
    [DecidableEq K_idx] (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (k k' : K_idx) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (hAp : A_p.IsHermitian)
    (h_bar : K_idx × M_idx → ℂ) (n_bar : τ_idx × M_idx → ℂ) :
    let C_h_sqrt := channelBlockCov (fun i ↦ CFC.sqrt (C_h i))
    let C_n_sqrt := CFC.sqrt (bussgangPilotNoiseCov ρ C_h P A_p C_rp)
    let P_bar := kroneckerPilot M_idx P
    let r_p := (√ρ : ℂ) • ((A_p * P_bar.map star * C_h_sqrt) *ᵥ h_bar) + C_n_sqrt *ᵥ n_bar
    let W := (blmmseWeightMat (C_h k) P k A_p C_rp)ᴴ * blmmseWeightMat (C_h k') P k' A_p C_rp
    star (blmmseChannelEstUE ρ (C_h k) P k A_p C_rp r_p) ⬝ᵥ
        blmmseChannelEstUE ρ (C_h k') P k' A_p C_rp r_p =
      (ρ : ℂ) ^ 2 * (star h_bar ⬝ᵥ ((C_h_sqrt * P_barᵀ * A_p * W * A_p * P_bar.map star *
          C_h_sqrt) *ᵥ h_bar)) + ((ρ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (star h_bar ⬝ᵥ
          ((C_h_sqrt * P_barᵀ * A_p * W * C_n_sqrt) *ᵥ n_bar)) + ((ρ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          (star n_bar ⬝ᵥ ((C_n_sqrt * W * A_p * P_bar.map star * C_h_sqrt) *ᵥ h_bar)) +
        (ρ : ℂ) * (star n_bar ⬝ᵥ ((C_n_sqrt * W * C_n_sqrt) *ᵥ n_bar)) := by
  intro C_h_sqrt C_n_sqrt P_bar r_p W; rw [dotProduct_star_blmmseChannelEstUE hρ]
  let S := A_p * P_bar.map star * C_h_sqrt
  have hCn : C_n_sqrt.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hS : Sᴴ = C_h_sqrt * P_barᵀ * A_p := by
    have hCh := isHermitian_channelBlockCov fun i ↦
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (C_h i))).isHermitian
    rw [show S = A_p * P_bar.map star * C_h_sqrt from rfl, conjTranspose_mul, conjTranspose_mul,
      hCh.eq, show (P_bar.map star)ᴴ = P_barᵀ by ext i j; simp [conjTranspose_apply], hAp.eq,
      Matrix.mul_assoc]
  have hrpow : (ρ : ℂ) * (√ρ : ℂ) = ((ρ ^ (3 / 2 : ℝ) : ℝ) : ℂ) := mod_cast (by
    rcases hρ.eq_or_lt with rfl | _
    · simp
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hρ (by norm_num)]; norm_num : ρ * √ρ = _)
  have hρ2 : (√ρ : ℂ) * √ρ = ρ := mod_cast Real.mul_self_sqrt hρ
  change (ρ : ℂ) * (star ((√ρ : ℂ) • (S *ᵥ h_bar) + C_n_sqrt *ᵥ n_bar) ⬝ᵥ
    (W *ᵥ ((√ρ : ℂ) • (S *ᵥ h_bar) + C_n_sqrt *ᵥ n_bar))) = _
  rw [star_add, star_smul, star_ofReal_complex, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    quad_conj_mulVec, hCn.eq, hS]
  dsimp only [S]
  simp only [Matrix.mul_assoc]
  linear_combination
    (star h_bar ⬝ᵥ (C_h_sqrt * (P_barᵀ * (A_p * (W * (A_p * (P_bar.map star * C_h_sqrt)))))) *ᵥ
      h_bar) * ((ρ : ℂ) * hρ2) +
    (star h_bar ⬝ᵥ (C_h_sqrt * (P_barᵀ * (A_p * (W * C_n_sqrt)))) *ᵥ n_bar +
      star n_bar ⬝ᵥ (C_n_sqrt * (W * (A_p * (P_bar.map star * C_h_sqrt)))) *ᵥ h_bar) * hrpow

/-- Closed-form expected inner product $\mathbb{E}[\hat{\mathbf{h}}_k^{\mathrm{H}}
\hat{\mathbf{h}}_{k'}]$. -/
def expectedChannelEstInner (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (k k' : K_idx) : ℂ :=
  (ρ : ℂ) * (C_h k' * (kroneckerPilotUE M_idx P k')ᵀ * A_p * C_rp⁻¹ * A_p *
    (kroneckerPilotUE M_idx P k).map star * C_h k).trace
theorem expectedChannelEstInner_def (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (k k' : K_idx) :
    expectedChannelEstInner ρ C_h P A_p C_rp k k' = (ρ : ℂ) * (C_h k' *
      (kroneckerPilotUE M_idx P k')ᵀ * A_p * C_rp⁻¹ * A_p *
      (kroneckerPilotUE M_idx P k).map star * C_h k).trace := (rfl)

/-- Closed-form expected squared norm $\mathbb{E}[\|\hat{\mathbf{h}}_k\|^2]$. -/
def expectedChannelEstNormSq (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (k : K_idx) : ℂ := expectedChannelEstInner ρ C_h P A_p C_rp k k
theorem expectedChannelEstNormSq_def (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (k : K_idx) :
    expectedChannelEstNormSq ρ C_h P A_p C_rp k =
      expectedChannelEstInner ρ C_h P A_p C_rp k k := (rfl)
theorem expectedChannelEstNormSq_eq_trace (ρ : ℝ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (k : K_idx) :
    expectedChannelEstNormSq ρ C_h P A_p C_rp k = (ρ : ℂ) * (C_h k *
      (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹ * A_p *
      (kroneckerPilotUE M_idx P k).map star * C_h k).trace := (rfl)

/-- Conjugate transpose $\mathbf{X}_k^{\mathrm{H}}$. -/
theorem conjTranspose_blmmseWeightMat {C_hk : Matrix M_idx M_idx ℂ} (hChk : C_hk.IsHermitian)
    (P : Matrix τ_idx K_idx ℂ) (k : K_idx) {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ}
    (hAp : A_p.IsHermitian) (hCrp : C_rp.IsHermitian) :
    (blmmseWeightMat C_hk P k A_p C_rp)ᴴ =
      C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_hk := by
  rw [blmmseWeightMat_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_nonsing_inv, hCrp.eq, hAp.eq, hChk.eq,
    show ∀ M : Matrix _ _ ℂ, (Mᵀ)ᴴ = M.map star from fun _ ↦ rfl]; simp only [Matrix.mul_assoc]

/-- $\rho\,\mathrm{tr}(\mathbf{X}_{k'}\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}
\mathbf{X}_k^{\mathrm{H}})$ equals `expectedChannelEstInner`. -/
theorem trace_blmmseWeightMat_mul_eq_expectedChannelEstInner (ρ : ℝ)
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (P : Matrix τ_idx K_idx ℂ)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ} (k k' : K_idx)
    (hChk : (C_h k).IsHermitian) (hAp : A_p.IsHermitian) (hCrp : C_rp.IsHermitian)
    (hCrp_inv : IsUnit C_rp.det) :
    (ρ : ℂ) * (blmmseWeightMat (C_h k') P k' A_p C_rp * C_rp *
        (blmmseWeightMat (C_h k) P k A_p C_rp)ᴴ).trace =
      expectedChannelEstInner ρ C_h P A_p C_rp k k' := by
  rw [expectedChannelEstInner_def, conjTranspose_blmmseWeightMat hChk P k hAp hCrp,
    blmmseWeightMat_def]; congr 2
  rw [show C_h k' * (kroneckerPilotUE M_idx P k')ᵀ * A_p * C_rp⁻¹ * C_rp *
      (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k) =
      C_h k' * (kroneckerPilotUE M_idx P k')ᵀ * A_p * C_rp⁻¹ * (C_rp * C_rp⁻¹) * A_p *
      (kroneckerPilotUE M_idx P k).map star * C_h k by simp only [Matrix.mul_assoc],
    Matrix.mul_nonsing_inv C_rp hCrp_inv, Matrix.mul_one]

theorem trace_blmmseWeightMat_mul_eq_expectedChannelEstNormSq (ρ : ℝ)
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (P : Matrix τ_idx K_idx ℂ)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ} (k : K_idx)
    (hChk : (C_h k).IsHermitian) (hAp : A_p.IsHermitian) (hCrp : C_rp.IsHermitian)
    (hCrp_inv : IsUnit C_rp.det) :
    (ρ : ℂ) * (blmmseWeightMat (C_h k) P k A_p C_rp * C_rp *
        (blmmseWeightMat (C_h k) P k A_p C_rp)ᴴ).trace =
      expectedChannelEstNormSq ρ C_h P A_p C_rp k :=
  trace_blmmseWeightMat_mul_eq_expectedChannelEstInner ρ P k k hChk hAp hCrp hCrp_inv

/-- Bussgang trace decomposition identity for the expected inner product (`\eqref{eq:h'h (3)}`). -/
theorem bussgang_trace_decomposition_channelEstInner (ρ : ℝ) [Fintype K_idx] [DecidableEq K_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (k k' : K_idx) :
    (ρ : ℂ) ^ 2 * (A_p * (kroneckerPilot M_idx P).map star * channelBlockCov C_h *
        (kroneckerPilot M_idx P)ᵀ * A_p * (blmmseWeightMat (C_h k) P k A_p C_rp)ᴴ *
        blmmseWeightMat (C_h k') P k' A_p C_rp).trace +
      (ρ : ℂ) * (bussgangPilotNoiseCov ρ C_h P A_p C_rp *
        (blmmseWeightMat (C_h k) P k A_p C_rp)ᴴ * blmmseWeightMat (C_h k') P k' A_p C_rp).trace =
      (ρ : ℂ) * (blmmseWeightMat (C_h k') P k' A_p C_rp * C_rp *
        (blmmseWeightMat (C_h k) P k A_p C_rp)ᴴ).trace := by
  set S := A_p * (kroneckerPilot M_idx P).map star * channelBlockCov C_h *
    (kroneckerPilot M_idx P)ᵀ * A_p
  set Xk := blmmseWeightMat (C_h k) P k A_p C_rp; set Xk' := blmmseWeightMat (C_h k') P k' A_p C_rp
  rw [show (ρ : ℂ) ^ 2 * (S * Xkᴴ * Xk').trace + (ρ : ℂ) *
        (bussgangPilotNoiseCov ρ C_h P A_p C_rp * Xkᴴ * Xk').trace =
      (ρ : ℂ) * (((ρ : ℂ) • S + bussgangPilotNoiseCov ρ C_h P A_p C_rp) * (Xkᴴ * Xk')).trace by
        rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        simp only [Matrix.mul_assoc]; ring,
    add_bussgangPilotNoiseCov, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- Under a measure $\mu$ with second-moment matrix $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$,
$\mathbb{E}[\hat{\mathbf{h}}_k^{\mathrm{H}}\hat{\mathbf{h}}_{k'}] =
\rho\,\mathrm{tr}(\mathbf{X}_{k'}\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}\mathbf{X}_k^{\mathrm{H}})$.
-/
theorem integral_dotProduct_star_blmmseChannelEstUE_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ρ : ℝ} (hρ : 0 ≤ ρ) (C_hk C_hk' : Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : Ω → τ_idx × M_idx → ℂ) (hint : ∀ p q, Integrable (fun ω ↦ r_p ω p * star (r_p ω q)) μ)
    (hcov : ∀ p q, ∫ ω, r_p ω p * star (r_p ω q) ∂μ = C_rp p q) :
    ∫ ω, (star (blmmseChannelEstUE ρ C_hk P k A_p C_rp (r_p ω)) ⬝ᵥ
        blmmseChannelEstUE ρ C_hk' P k' A_p C_rp (r_p ω)) ∂μ =
      (ρ : ℂ) * (blmmseWeightMat C_hk' P k' A_p C_rp * C_rp *
        (blmmseWeightMat C_hk P k A_p C_rp)ᴴ).trace := by
  set Xk := blmmseWeightMat C_hk P k A_p C_rp; set Xk' := blmmseWeightMat C_hk' P k' A_p C_rp
  let W : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ := Xkᴴ * Xk'
  have hpoint (ω) : star (blmmseChannelEstUE ρ C_hk P k A_p C_rp (r_p ω)) ⬝ᵥ
        blmmseChannelEstUE ρ C_hk' P k' A_p C_rp (r_p ω) =
      (ρ : ℂ) * ∑ p : (τ_idx × M_idx) × (τ_idx × M_idx),
        W p.1 p.2 * (r_p ω p.2 * star (r_p ω p.1)) := by
    rw [dotProduct_star_blmmseChannelEstUE hρ, Fintype.sum_prod_type]; congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [W, Xk, Xk']; ring
  simp_rw [hpoint]; rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ (hint _ _).const_mul _]
  simp_rw [integral_const_mul, hcov]
  rw [Fintype.sum_prod_type, show (∑ q, ∑ p, W q p * C_rp p q) = (W * C_rp).trace by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply],
    show W * C_rp = Xkᴴ * (Xk' * C_rp) from Matrix.mul_assoc _ _ _, Matrix.trace_mul_comm,
    Matrix.mul_assoc]

/-- Second-moment integral equals `expectedChannelEstInner` for Hermitian invertible inputs. -/
theorem integral_dotProduct_star_blmmseChannelEstUE_eq_expectedChannelEstInner {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {ρ : ℝ} (hρ : 0 ≤ ρ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx) (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (r_p : Ω → τ_idx × M_idx → ℂ) (hChk : (C_h k).IsHermitian) (hAp : A_p.IsHermitian)
    (hCrp : C_rp.IsHermitian) (hCrp_inv : IsUnit C_rp.det)
    (hint : ∀ p q, Integrable (fun ω ↦ r_p ω p * star (r_p ω q)) μ)
    (hcov : ∀ p q, ∫ ω, r_p ω p * star (r_p ω q) ∂μ = C_rp p q) :
    ∫ ω, (star (blmmseChannelEstUE ρ (C_h k) P k A_p C_rp (r_p ω)) ⬝ᵥ
        blmmseChannelEstUE ρ (C_h k') P k' A_p C_rp (r_p ω)) ∂μ =
      expectedChannelEstInner ρ C_h P A_p C_rp k k' :=
  (integral_dotProduct_star_blmmseChannelEstUE_eq_trace μ hρ (C_h k) (C_h k') P k k' A_p C_rp r_p
    hint hcov).trans (trace_blmmseWeightMat_mul_eq_expectedChannelEstInner ρ P k k' hChk hAp hCrp
    hCrp_inv)

end AppendixB

/-! ### i.i.d. Rayleigh Fading and Quantized Pilot Correlation Matrix $\boldsymbol{\Phi}$ -/

section PhiCorr
variable {τ_idx K_idx : Type*} [Fintype K_idx] [DecidableEq τ_idx]

/-- The $\tau \times \tau$ quantized pilot correlation matrix $\boldsymbol{\Phi}$
(`\eqref{eq:Phi}`). -/
def pilotQuantizedCorrMat (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ) : Matrix τ_idx τ_idx ℂ :=
  Matrix.of fun u v ↦ if u = v then 1 else
    ⟨omegaArcsin ((ρ * ∑ k : K_idx, (P u k * star (P v k)).re) / (ρ * (K : ℝ) + 1)),
     -omegaArcsin ((ρ * ∑ k : K_idx, (P u k * star (P v k)).im) / (ρ * (K : ℝ) + 1))⟩
theorem pilotQuantizedCorrMat_def (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ) :
    pilotQuantizedCorrMat ρ K P = Matrix.of fun u v ↦ if u = v then 1 else
      ⟨omegaArcsin ((ρ * ∑ k : K_idx, (P u k * star (P v k)).re) / (ρ * (K : ℝ) + 1)),
       -omegaArcsin ((ρ * ∑ k : K_idx, (P u k * star (P v k)).im) / (ρ * (K : ℝ) + 1))⟩ := (rfl)
@[simp] theorem pilotQuantizedCorrMat_apply_diag (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (u : τ_idx) : pilotQuantizedCorrMat ρ K P u u = 1 := by
  change (if u = u then (1 : ℂ) else _) = 1; simp
theorem pilotQuantizedCorrMat_apply_offDiag (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    {u v : τ_idx} (huv : u ≠ v) : pilotQuantizedCorrMat ρ K P u v =
      ⟨omegaArcsin ((ρ * ∑ k : K_idx, (P u k * star (P v k)).re) / (ρ * (K : ℝ) + 1)),
       -omegaArcsin ((ρ * ∑ k : K_idx, (P u k * star (P v k)).im) / (ρ * (K : ℝ) + 1))⟩ := by
  change (if u = v then (1 : ℂ) else _) = _; simp [huv]

/-- The quantized pilot correlation matrix $\boldsymbol{\Phi}$ is Hermitian. -/
theorem isHermitian_pilotQuantizedCorrMat (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ) :
    (pilotQuantizedCorrMat ρ K P).IsHermitian := by
  ext u v; rw [conjTranspose_apply]; by_cases huv : u = v
  · subst huv; simp
  · rw [pilotQuantizedCorrMat_apply_offDiag ρ K P huv,
      pilotQuantizedCorrMat_apply_offDiag ρ K P (Ne.symm huv)]
    have hc k : P v k * star (P u k) = star (P u k * star (P v k)) := by simp [mul_comm]
    rw [show (∑ k, (P v k * star (P u k)).re) = ∑ k, (P u k * star (P v k)).re from
        Finset.sum_congr rfl fun k _ ↦ by rw [hc k, Complex.star_def, Complex.conj_re],
      show (∑ k, (P v k * star (P u k)).im) = -(∑ k, (P u k * star (P v k)).im) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k, Complex.star_def, Complex.conj_im],
      mul_neg, neg_div, omegaArcsin_neg]; apply Complex.ext <;> simp

/-- If $\mathbf{P}\mathbf{P}^{\mathrm{H}} = c\mathbf{I}_\tau$, then $\boldsymbol{\Phi} =
\mathbf{I}_\tau$. -/
theorem pilotQuantizedCorrMat_eq_one_of_mul_conjTranspose_eq_smul_one (ρ : ℝ) (K : ℕ)
    (P : Matrix τ_idx K_idx ℂ) {c : ℂ} (hP : P * Pᴴ = c • 1) : pilotQuantizedCorrMat ρ K P = 1 := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · have hsum : ∑ k : K_idx, P u k * star (P v k) = 0 := by
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_ne huv] using
        congrFun (congrFun hP u) v
    rw [pilotQuantizedCorrMat_apply_offDiag ρ K P huv, Matrix.one_apply_ne huv,
      show ∑ k, (P u k * star (P v k)).re = 0 by simpa [Complex.re_sum] using congrArg re hsum,
      show ∑ k, (P u k * star (P v k)).im = 0 by simpa [Complex.im_sum] using congrArg im hsum]
    apply Complex.ext <;> simp

end PhiCorr

theorem alphaParam_iidRayleigh (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx]
    [DecidableEq M_idx] (hK : Fintype.card K_idx = K) (m : M_idx) :
    alphaParam ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) m = ρ * (K : ℝ) + 1 := by
  rw [alphaParam_def]; simp [hK]

/-- Under i.i.d. Rayleigh fading with constant row power, $\mathbf{A}_{\mathrm{p}} =
\sqrt{\frac{2}{\pi}}\,\mathbf{I}_{M\tau}$. -/
theorem pilotBussgangGain_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq τ_idx] [DecidableEq M_idx] [DecidableEq K_idx]
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ)) :
    pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P =
      ((√(2 / π) : ℝ) : ℂ) • 1 := by
  ext p q; by_cases hpq : p = q
  · subst hpq; rw [pilotBussgangGain_apply_same, pilotSignalCov_diag_re, Matrix.smul_apply,
      Matrix.one_apply_eq p, smul_eq_mul, mul_one, show (∑ k : K_idx, Complex.normSq (P p.1 k) *
        ((1 : Matrix M_idx M_idx ℂ) p.2 p.2).re) = K by
        simpa only [Matrix.one_apply_eq, Complex.one_re, mul_one] using hP p.1]
    congr 1; rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / π),
      mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
  · rw [pilotBussgangGain_apply_ne _ _ _ _ hpq, Matrix.smul_apply, Matrix.one_apply_ne hpq,
      smul_zero]

theorem pilotBussgangGain_iidRayleigh_of_normSq_eq_one {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [DecidableEq τ_idx]
    [DecidableEq M_idx] [DecidableEq K_idx] (hK : Fintype.card K_idx = K)
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u k, Complex.normSq (P u k) = 1) :
    pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P =
      ((√(2 / π) : ℝ) : ℂ) • 1 :=
  pilotBussgangGain_iidRayleigh hρ K P fun u ↦ by simp [hP u, hK]

theorem zetaParam_iidRayleigh_ne (ρ : ℝ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx]
    [DecidableEq M_idx] (P : Matrix τ_idx K_idx ℂ) {m n : M_idx} (hmn : m ≠ n) (u v : τ_idx) :
    zetaParam ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P m n u v = 0 := by
  rw [zetaParam_def]; simp [hmn.symm]

theorem zetaParam_iidRayleigh_same {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [DecidableEq M_idx] (hK : Fintype.card K_idx = K) (P : Matrix τ_idx K_idx ℂ)
    (m : M_idx) (u v : τ_idx) :
    zetaParam ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P m m u v =
      ((ρ / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) * ∑ k : K_idx, P u k * star (P v k) := by
  rw [zetaParam_def, alphaParam_iidRayleigh ρ K hK m,
    Real.sqrt_mul_self (by positivity : 0 ≤ ρ * (K : ℝ) + 1)]; simp

/-- Under i.i.d. Rayleigh fading, `quantizedPilotCovClosedForm` factorizes as
$(\rho K + 1)\,\boldsymbol{\Phi} \otimes \mathbf{I}_M$ (Appendix B, line 664). -/
theorem quantizedPilotCovClosedForm_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (hK : Fintype.card K_idx = K) (P : Matrix τ_idx K_idx ℂ) (u v : τ_idx) (m n : M_idx) :
    quantizedPilotCovClosedForm ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P (u, m) (v, n) =
      if m = n then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * pilotQuantizedCorrMat ρ K P u v else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; by_cases huv : u = v
    · subst huv
      rw [quantizedPilotCovClosedForm_apply_diag, pilotQuantizedCorrMat_apply_diag, mul_one]
    · rw [quantizedPilotCovClosedForm_apply_offDiag _ _ _ _ (by simp [huv]),
        pilotQuantizedCorrMat_apply_offDiag _ _ _ huv]; congr 1
      rw [zetaParam_iidRayleigh_same hρ K hK P m u v,
        show ((((ρ / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) * ∑ k, P u k * star (P v k))).re =
            (ρ * ∑ k, (P u k * star (P v k)).re) / (ρ * (K : ℝ) + 1) by
          rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_sum, div_mul_eq_mul_div],
        show ((((ρ / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) * ∑ k, P u k * star (P v k))).im =
            (ρ * ∑ k, (P u k * star (P v k)).im) / (ρ * (K : ℝ) + 1) by
          rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, im_sum, div_mul_eq_mul_div]]
  · simp only [hmn, ↓reduceIte]
    rw [quantizedPilotCovClosedForm_apply_offDiag _ _ _ _ (by simp [hmn]),
      zetaParam_iidRayleigh_ne ρ P hmn u v]; simp [Complex.ext_iff]

/-- Inverse closed-form covariance $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}^{-1} =
\frac{1}{\rho K + 1}\,\boldsymbol{\Phi}^{-1} \otimes \mathbf{I}_M$. -/
theorem inv_quantizedPilotCovClosedForm_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq M_idx] [DecidableEq τ_idx] (hK : Fintype.card K_idx = K)
    (P : Matrix τ_idx K_idx ℂ) (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) :
    let C_rp := quantizedPilotCovClosedForm ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
    let Φ_inv := (pilotQuantizedCorrMat ρ K P)⁻¹
    IsUnit C_rp.det ∧ ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Φ_inv u v else 0 := by
  intro C_rp Φ_inv; let c : ℂ := ((ρ * (K : ℝ) + 1 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let B : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then c⁻¹ * Φ_inv p.1 q.1 else 0
  have hmul : C_rp * B = 1 := by
    ext ⟨u, m⟩ ⟨v, n⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow (w : τ_idx) : (∑ l : M_idx, C_rp (u, m) (w, l) * B (w, l) (v, n)) =
        if m = n then pilotQuantizedCorrMat ρ K P u w * Φ_inv w v else 0 := by
      rw [Finset.sum_eq_single m (fun l _ hml ↦ by
        simp [C_rp, quantizedPilotCovClosedForm_iidRayleigh hρ K hK P u w m l, hml.symm]) (by simp)]
      dsimp only [C_rp, B]; rw [quantizedPilotCovClosedForm_iidRayleigh hρ K hK P u w m m]
      simp only [↓reduceIte, Matrix.of_apply]; split_ifs
      · rw [← mul_assoc, mul_comm c, mul_assoc _ c c⁻¹, mul_inv_cancel₀ hc_ne, mul_one]
      · ring
    simp_rw [hrow]; by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (Matrix.mul_nonsing_inv (pilotQuantizedCorrMat ρ K P) hΦ) u) v
    · simp [hmn, Matrix.one_apply_ne (fun h : (u, m) = (v, n) ↦ hmn (congrArg Prod.snd h))]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩,
    fun u v m n ↦ by rw [Matrix.inv_eq_right_inv hmul]; rfl⟩

section PilotBilin
variable {τ_idx K_idx : Type*} [Fintype τ_idx]

/-- The pilot correlation bilinear form $\mathbf{p}_k^{\mathrm{T}}\boldsymbol{\Phi}^{-1}
\mathbf{p}_{k'}^*$. -/
def pilotCorrBilin (Φ_inv : Matrix τ_idx τ_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx) : ℂ :=
  (fun u ↦ P u k) ⬝ᵥ (Φ_inv *ᵥ fun v ↦ star (P v k'))
theorem pilotCorrBilin_def (Φ_inv : Matrix τ_idx τ_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (k k' : K_idx) :
    pilotCorrBilin Φ_inv P k k' = (fun u ↦ P u k) ⬝ᵥ (Φ_inv *ᵥ fun v ↦ star (P v k')) := (rfl)
theorem pilotCorrBilin_eq_sum (Φ_inv : Matrix τ_idx τ_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (k k' : K_idx) :
    pilotCorrBilin Φ_inv P k k' = ∑ u : τ_idx, ∑ v : τ_idx, P u k * Φ_inv u v * star (P v k') := by
  rw [pilotCorrBilin_def, dotProduct]; exact Finset.sum_congr rfl fun u _ ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
theorem pilotCorrBilin_swap {Φ_inv : Matrix τ_idx τ_idx ℂ} (hΦ : Φ_inv.IsHermitian)
    (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx) :
    pilotCorrBilin Φ_inv P k' k = star (pilotCorrBilin Φ_inv P k k') := by
  rw [pilotCorrBilin_eq_sum, pilotCorrBilin_eq_sum, star_sum]; simp_rw [star_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hentry : star (Φ_inv u v) = Φ_inv v u := by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hΦ.eq v) u
  rw [star_mul, star_mul, star_star, hentry]; ring

end PilotBilin

/-- Trace identity (`\eqref{eq:h'h (5)}`–`\eqref{eq:h'h (6)}`). -/
theorem trace_kroneckerPilotUE_mul_kronecker_eq_pilotCorrBilin {M_idx K_idx τ_idx : Type*}
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq M_idx] (Φ_inv : Matrix τ_idx τ_idx ℂ)
    (P : Matrix τ_idx K_idx ℂ) (B : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (c : ℂ)
    (hB : ∀ u v m n, B (u, m) (v, n) = if m = n then c * Φ_inv u v else 0) (k k' : K_idx) :
    ((kroneckerPilotUE M_idx P k)ᵀ * B * (kroneckerPilotUE M_idx P k').map star).trace =
      (Fintype.card M_idx : ℂ) * (c * pilotCorrBilin Φ_inv P k k') := by
  have hdiag (m : M_idx) : ((kroneckerPilotUE M_idx P k)ᵀ * B *
      (kroneckerPilotUE M_idx P k').map star) m m = c * pilotCorrBilin Φ_inv P k k' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : (∑ v : τ_idx, ∑ m₂ : M_idx, ((kroneckerPilotUE M_idx P k)ᵀ * B) m (v, m₂) *
          (kroneckerPilotUE M_idx P k').map star (v, m₂) m) =
        ∑ v : τ_idx, ∑ u : τ_idx, P u k * B (u, m) (v, m) * star (P v k') := by
      refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_eq_single m (fun m₂ _ hm₂ ↦ by
        simp [map_apply, kroneckerPilotUE_apply, hm₂]) (by simp)).trans ?_
      simp only [map_apply, kroneckerPilotUE_apply, ↓reduceIte, Matrix.mul_apply,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single m (fun m₁ _ hm₁ ↦ by
        simp [transpose_apply, kroneckerPilotUE_apply, hm₁]) (by simp)]
      simp [transpose_apply, kroneckerPilotUE_apply]
    rw [h1, Finset.sum_comm, pilotCorrBilin_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hB u v m m]; simp; ring
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section IIDExpected
variable {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]

/-- Closed-form expected inner product under i.i.d. Rayleigh fading and constant row power. -/
theorem expectedChannelEstInner_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (hCrp_inv : ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Φ_inv u v else 0) (k k' : K_idx) :
    expectedChannelEstInner ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
        (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp k k' =
      (Fintype.card M_idx : ℂ) *
        (((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) * pilotCorrBilin Φ_inv P k' k) := by
  rw [expectedChannelEstInner_def, pilotBussgangGain_iidRayleigh hρ K P hP]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  rw [trace_kroneckerPilotUE_mul_kronecker_eq_pilotCorrBilin Φ_inv P C_rp⁻¹
    (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ hCrp_inv k' k,
    ← show (ρ : ℂ) * (((√(2 / π) : ℝ) : ℂ) * (((√(2 / π) : ℝ) : ℂ) *
      (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹)) = ((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) from
      mod_cast (by rw [← mul_assoc (√(2 / π)), Real.mul_self_sqrt (by positivity),
        div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)]; ring

/-- Closed-form expected squared norm under i.i.d. Rayleigh fading (repaired `\eqref{eq:Eh~M}`).
-/
theorem expectedChannelEstNormSq_iidRayleigh {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (hCrp_inv : ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Φ_inv u v else 0) (k : K_idx) :
    expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
        (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp k =
      (Fintype.card M_idx : ℂ) *
        (((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) * pilotCorrBilin Φ_inv P k k) :=
  expectedChannelEstInner_iidRayleigh hρ K P hP Φ_inv C_rp hCrp_inv k k

private lemma div_sqrt_mul_cancel {c a b : ℝ} (hc : 0 < c) (z : ℂ) :
    (c : ℂ) * z / ((√(c * a) * √(c * b) : ℝ) : ℂ) = z / ((√a * √b : ℝ) : ℂ) := by
  rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le, show √c * √a * (√c * √b) = c * (√a * √b) by
      calc _ = (√c * √c) * (√a * √b) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hc.le], Complex.ofReal_mul c]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc.ne')

/-- Normalized inner-product ratio (`\eqref{eq:h'h (5)}`–`\eqref{eq:h'h (6)}`). -/
theorem normalizedExpectedChannelEstInner_iidRayleigh {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) [Nonempty M_idx]
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ)
    (hCrp_inv : ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Φ_inv u v else 0) (k k' : K_idx) :
    expectedChannelEstInner ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
          (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp k' k /
        ((√((expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
            (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp k).re) *
          √((expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P
            (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) P) C_rp k').re) :
          ℝ) : ℂ) =
      pilotCorrBilin Φ_inv P k k' /
        ((√((pilotCorrBilin Φ_inv P k k).re) * √((pilotCorrBilin Φ_inv P k' k').re) : ℝ) : ℂ) := by
  rw [expectedChannelEstInner_iidRayleigh hρ.le K P hP Φ_inv C_rp hCrp_inv k' k,
    expectedChannelEstNormSq_iidRayleigh hρ.le K P hP Φ_inv C_rp hCrp_inv k,
    expectedChannelEstNormSq_iidRayleigh hρ.le K P hP Φ_inv C_rp hCrp_inv k']
  let c : ℝ := (Fintype.card M_idx : ℝ) * (2 * ρ / (π * (ρ * (K : ℝ) + 1)))
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < Fintype.card M_idx := Nat.cast_pos.mpr Fintype.card_pos
    have : 0 < (π : ℝ) := Real.pi_pos; positivity
  have hcast (z : ℂ) : (Fintype.card M_idx : ℂ) *
      (((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) * z) = (c : ℂ) * z := by
    dsimp only [c]; push_cast; ring
  have hre (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hcast, hcast, hcast, hre, hre]; exact div_sqrt_mul_cancel hc_pos _

end IIDExpected

/-! ### Circulant Matrices and DFT Pilot Vectors -/

section Circulant
variable {R : Type*} {τ : ℕ} [NeZero τ]

/-- A square `Fin τ × Fin τ` matrix is row-circulant when $A_{u,v} = A_{0, v - u}$. -/
def IsCirculant (A : Matrix (Fin τ) (Fin τ) R) : Prop := ∀ u v : Fin τ, A u v = A 0 (v - u)
theorem isCirculant_def (A : Matrix (Fin τ) (Fin τ) R) :
    IsCirculant A ↔ ∀ u v : Fin τ, A u v = A 0 (v - u) := Iff.rfl
theorem isCirculant_iff_eq_rowCirculant (A : Matrix (Fin τ) (Fin τ) R) :
    IsCirculant A ↔ A = Matrix.rowCirculant (A 0) :=
  ⟨fun h ↦ ext h, fun h u v ↦ by rw [h, rowCirculant_apply, rowCirculant_row_zero]⟩
theorem isCirculant_rowCirculant (a : Fin τ → R) : IsCirculant (Matrix.rowCirculant a) :=
  fun _ _ ↦ by simp [Matrix.rowCirculant_apply]
theorem isCirculant_iff_add_shift (A : Matrix (Fin τ) (Fin τ) R) :
    IsCirculant A ↔ ∀ u v w : Fin τ, A u v = A (u + w) (v + w) :=
  ⟨fun h u v w ↦ by rw [h u v, h (u + w) (v + w), add_sub_add_right_eq_sub],
   fun h u v ↦ by simpa [sub_eq_add_neg] using h u v (-u)⟩

/-- Every multiplicative character is an eigenvector of every circulant matrix. -/
theorem mulVec_of_isCirculant_of_add_hom [CommRing R] {A : Matrix (Fin τ) (Fin τ) R}
    (hA : IsCirculant A) {w : Fin τ → R} (hw0 : w 0 = 1)
    (hw : ∀ u v : Fin τ, w (u + v) = w u * w v) :
    A *ᵥ w = (Matrix.circulantPoly (A 0)).eval (w 1) • w := by
  have hpow (n : ℕ) : w (Fin.ofNat τ n) = (w 1) ^ n := by
    induction n with
    | zero => simpa using hw0
    | succ n ih =>
      rw [show Fin.ofNat τ (n + 1) = Fin.ofNat τ n + 1 from Fin.ext (by
        simp [Fin.val_add, Nat.add_mod]), hw, ih, pow_succ]
  have hw_eq : w = fun k : Fin τ ↦ (w 1) ^ (k : ℕ) := funext fun k ↦ by
    rw [← hpow, show Fin.ofNat τ (k : ℕ) = k from Fin.ext (by simp)]
  have hr : (w 1) ^ τ = 1 := by
    rw [← hpow, show Fin.ofNat τ τ = 0 from Fin.ext (by simp), hw0]
  conv_lhs => rw [(isCirculant_iff_eq_rowCirculant A).mp hA, hw_eq]
  rw [Matrix.rowCirculant_mulVec_pow hr (A 0), ← hw_eq]

end Circulant

/-- If $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ is circulant, then $\boldsymbol{\Phi}$ is circulant. -/
theorem isCirculant_pilotQuantizedCorrMat_of_isCirculant (ρ : ℝ) (K : ℕ) {τ : ℕ} [NeZero τ]
    {K_idx : Type*} [Fintype K_idx] (P : Matrix (Fin τ) K_idx ℂ) (hP : IsCirculant (P * Pᴴ)) :
    IsCirculant (pilotQuantizedCorrMat ρ K P) := fun u v ↦ by
  by_cases huv : u = v
  · subst huv; simp
  · have hsum : (∑ k, P u k * star (P v k)) = ∑ k, P 0 k * star (P (v - u) k) := by
      simpa [Matrix.mul_apply, conjTranspose_apply] using hP u v
    rw [pilotQuantizedCorrMat_apply_offDiag ρ K P huv,
      pilotQuantizedCorrMat_apply_offDiag ρ K P (fun h ↦ huv (sub_eq_zero.mp h.symm).symm),
      show (∑ k, (P u k * star (P v k)).re) = ∑ k, (P 0 k * star (P (v - u) k)).re by
        simpa [Complex.re_sum] using congrArg Complex.re hsum,
      show (∑ k, (P u k * star (P v k)).im) = ∑ k, (P 0 k * star (P (v - u) k)).im by
        simpa [Complex.im_sum] using congrArg Complex.im hsum]

/-- Inverting an eigenvector: $A w = c w \implies A^{-1} w = c^{-1} w$. -/
theorem inv_mulVec_of_mulVec_eq_smul {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n K} (hA : IsUnit A.det) {w : n → K} {c : K} (hc : c ≠ 0)
    (hw : A *ᵥ w = c • w) : A⁻¹ *ᵥ w = c⁻¹ • w := by
  calc A⁻¹ *ᵥ w = c⁻¹ • (A⁻¹ *ᵥ (c • w)) := by
        rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • ((A⁻¹ * A) *ᵥ w) := by rw [← hw, Matrix.mulVec_mulVec]
    _ = c⁻¹ • w := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

private lemma eigenvalue_ne_zero_of_isUnit_det {K : Type*} [Field K] {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n K} (hA : IsUnit A.det) {w : n → K} (hw_ne : w ≠ 0)
    {c : K} (hw : A *ᵥ w = c • w) : c ≠ 0 := by
  rintro rfl; rw [zero_smul] at hw; apply hw_ne
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hA, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

theorem pilotCorrBilin_eq_zero_of_mulVec_eq_smul {τ_idx K_idx : Type*} [Fintype τ_idx]
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx) {μ : ℂ}
    (heig : Φ_inv *ᵥ (fun v ↦ star (P v k')) = μ • (fun v ↦ star (P v k')))
    (horth : (fun u ↦ P u k) ⬝ᵥ (fun v ↦ star (P v k')) = 0) :
    pilotCorrBilin Φ_inv P k k' = 0 := by
  rw [pilotCorrBilin_def, heig, dotProduct_smul, horth, smul_zero]

/-- Unit-modulus DFT pilot vector $\omega_\tau^{j u}$ with $\omega_\tau = e^{2\pi i / \tau}$. -/
def dftPilotVec (τ : ℕ) (j u : Fin τ) : ℂ :=
  (Complex.exp (2 * π * Complex.I / (τ : ℂ))) ^ ((j : ℕ) * (u : ℕ))
theorem dftPilotVec_def (τ : ℕ) (j u : Fin τ) :
    dftPilotVec τ j u = (Complex.exp (2 * π * Complex.I / (τ : ℂ))) ^ ((j : ℕ) * (u : ℕ)) := (rfl)
theorem normSq_dftPilotVec (τ : ℕ) (j u : Fin τ) : Complex.normSq (dftPilotVec τ j u) = 1 := by
  rw [dftPilotVec_def, map_pow, Complex.normSq_eq_norm_sq, show 2 * π * Complex.I / (τ : ℂ) =
      (((2 * π / (τ : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow, one_pow]
@[simp] theorem dftPilotVec_zero {τ : ℕ} [NeZero τ] (j : Fin τ) : dftPilotVec τ j 0 = 1 := by
  simp [dftPilotVec_def]
theorem dftPilotVec_add {τ : ℕ} [NeZero τ] (j u v : Fin τ) :
    dftPilotVec τ j (u + v) = dftPilotVec τ j u * dftPilotVec τ j v := by
  rw [dftPilotVec_def, dftPilotVec_def, dftPilotVec_def, Fin.val_add]
  set ε : ℂ := Complex.exp (2 * π * Complex.I / (τ : ℂ))
  have hmod (m : ℕ) : ε ^ (m % τ) = ε ^ m := by
    conv_rhs => rw [← Nat.div_add_mod m τ, pow_add, pow_mul,
      (Complex.isPrimitiveRoot_exp τ (NeZero.ne τ)).pow_eq_one, one_pow, one_mul]
  rw [mul_comm (j : ℕ), pow_mul, hmod, ← pow_mul, add_mul, pow_add, mul_comm (u : ℕ),
    mul_comm (v : ℕ)]
theorem star_dftPilotVec_zero {τ : ℕ} [NeZero τ] (j : Fin τ) :
    star (dftPilotVec τ j 0) = 1 := by simp
theorem star_dftPilotVec_add {τ : ℕ} [NeZero τ] (j u v : Fin τ) :
    star (dftPilotVec τ j (u + v)) = star (dftPilotVec τ j u) * star (dftPilotVec τ j v) := by
  rw [dftPilotVec_add, star_mul, mul_comm]

/-- Distinct DFT modes are orthogonal whenever $j \neq j'$. -/
theorem dotProduct_dftPilotVec_star_eq_zero {τ : ℕ} {j j' : Fin τ} (hjj' : j ≠ j') :
    dftPilotVec τ j ⬝ᵥ (fun u ↦ star (dftPilotVec τ j' u)) = 0 := by
  set ε : ℂ := Complex.exp (2 * π * Complex.I / (τ : ℂ))
  have hprim := Complex.isPrimitiveRoot_exp τ (fun h ↦ by subst h; exact Fin.elim0 j)
  have hε_inv : star ε * ε = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ε = Complex.exp (((2 * π / (τ : ℝ) : ℝ) : ℂ) * Complex.I) by
        dsimp only [ε]; congr 1; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  set r : ℂ := ε ^ (j : ℕ) * (star ε) ^ (j' : ℕ)
  have hr_pow : r ^ τ = 1 := by
    rw [show r ^ τ = (ε ^ τ) ^ (j : ℕ) * (star (ε ^ τ)) ^ (j' : ℕ) by
      dsimp only [r]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) τ, mul_comm (j' : ℕ) τ,
        pow_mul, pow_mul, ← star_pow], hprim.pow_eq_one, star_one, one_pow, one_pow, one_mul]
  have hr_ne : r ≠ 1 := fun hr1 ↦ hjj' (Fin.ext (hprim.pow_inj j.isLt j'.isLt (by
    calc ε ^ (j : ℕ) = ε ^ (j : ℕ) * (star ε * ε) ^ (j' : ℕ) := by rw [hε_inv, one_pow, mul_one]
      _ = r * ε ^ (j' : ℕ) := by dsimp only [r]; rw [mul_pow]; ring
      _ = ε ^ (j' : ℕ) := by rw [hr1, one_mul])))
  rw [dotProduct]; simp_rw [show ∀ u : Fin τ, dftPilotVec τ j u * star (dftPilotVec τ j' u) =
      r ^ (u : ℕ) from fun u ↦ by
    change ε ^ ((j : ℕ) * (u : ℕ)) * star (ε ^ ((j' : ℕ) * (u : ℕ))) = r ^ (u : ℕ)
    dsimp only [r]; rw [star_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ),
      mul_comm (j' : ℕ)]]
  rw [Fin.sum_univ_eq_sum_range (fun u : ℕ ↦ r ^ u) τ]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hr_pow, sub_self])).resolve_right
    (sub_ne_zero.mpr hr_ne)

/-- If every column of $\mathbf{P}$ is a DFT mode, then $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ is
circulant. -/
theorem isCirculant_mul_conjTranspose_of_dftPilotVec {τ : ℕ} [NeZero τ] {K_idx : Type*}
    [Fintype K_idx] (mode : K_idx → Fin τ) (P : Matrix (Fin τ) K_idx ℂ)
    (hP : ∀ u k, P u k = dftPilotVec τ (mode k) u) : IsCirculant (P * Pᴴ) := by
  rw [isCirculant_iff_add_shift]; intro u v w
  simp only [Matrix.mul_apply, conjTranspose_apply, hP]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw_inv : dftPilotVec τ (mode k) w * star (dftPilotVec τ (mode k) w) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, normSq_dftPilotVec, Complex.ofReal_one]
  rw [dftPilotVec_add, star_dftPilotVec_add]
  linear_combination -(dftPilotVec τ (mode k) u * star (dftPilotVec τ (mode k) v)) * hw_inv

/-- Distinct DFT columns with circulant $\mathbf{P}\mathbf{P}^{\mathrm{H}}$ satisfy
$\mathbf{p}_k^{\mathrm{T}}\boldsymbol{\Phi}^{-1}\mathbf{p}_{k'}^* = 0$ (`\eqref{eq:h'h (6)}`). -/
theorem pilotCorrBilin_eq_zero_of_isCirculant_dftPilotVec (ρ : ℝ) (K : ℕ) {τ : ℕ} [NeZero τ]
    {K_idx : Type*} [Fintype K_idx] (P : Matrix (Fin τ) K_idx ℂ) (hP_circ : IsCirculant (P * Pᴴ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k k' : K_idx} {j j' : Fin τ}
    (hjj' : j ≠ j') (hk : ∀ u, P u k = dftPilotVec τ j u)
    (hk' : ∀ u, P u k' = dftPilotVec τ j' u) :
    pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k k' = 0 := by
  set Φ := pilotQuantizedCorrMat ρ K P; let w : Fin τ → ℂ := fun v ↦ star (dftPilotVec τ j' v)
  have heig := mulVec_of_isCirculant_of_add_hom (w := w)
    (isCirculant_pilotQuantizedCorrMat_of_isCirculant ρ K P hP_circ)
    (star_dftPilotVec_zero j') (star_dftPilotVec_add j')
  exact pilotCorrBilin_eq_zero_of_mulVec_eq_smul Φ⁻¹ P k k'
    (by simpa [w, hk'] using inv_mulVec_of_mulVec_eq_smul hΦ (eigenvalue_ne_zero_of_isUnit_det hΦ
      (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [w] using congrFun h 0)) heig) heig)
    (by simpa [hk, hk'] using dotProduct_dftPilotVec_star_eq_zero hjj')

/-! ### Lemma 1 (`\label{lemma1}`, `\eqref{eq:as_orth}`) on `Measure.infinitePi` -/

section AntDefs
variable {K_idx τ_idx : Type*} [Fintype K_idx]

/-- Single-antenna unquantized received pilot vector $\mathbf{y}_{\mathrm{p},m}$. -/
def antReceivedPilotVec (ρ : ℝ) (P : Matrix τ_idx K_idx ℂ) (hn : (K_idx → ℂ) × (τ_idx → ℂ)) :
    τ_idx → ℂ := fun u ↦ (√ρ : ℂ) * (∑ k : K_idx, star (P u k) * hn.1 k) + hn.2 u
theorem antReceivedPilotVec_def (ρ : ℝ) (P : Matrix τ_idx K_idx ℂ)
    (hn : (K_idx → ℂ) × (τ_idx → ℂ)) : antReceivedPilotVec ρ P hn =
      fun u ↦ (√ρ : ℂ) * (∑ k : K_idx, star (P u k) * hn.1 k) + hn.2 u := (rfl)

/-- Single-antenna quantized received pilot vector $Q(\mathbf{y}_{\mathrm{p},m})$. -/
def antQuantizedPilotVec (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (hn : (K_idx → ℂ) × (τ_idx → ℂ)) : τ_idx → ℂ :=
  oneBitQuantizeVec ρ K (antReceivedPilotVec ρ P hn)
theorem antQuantizedPilotVec_def (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (hn : (K_idx → ℂ) × (τ_idx → ℂ)) :
    antQuantizedPilotVec ρ K P hn = oneBitQuantizeVec ρ K (antReceivedPilotVec ρ P hn) := (rfl)
@[simp] theorem antQuantizedPilotVec_apply (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (hn : (K_idx → ℂ) × (τ_idx → ℂ)) (u : τ_idx) :
    antQuantizedPilotVec ρ K P hn u = oneBitQuantizeScalar ρ K (antReceivedPilotVec ρ P hn u) := by
  rw [antQuantizedPilotVec_def, oneBitQuantizeVec_apply]

/-- Single-antenna BLMMSE channel estimate $\hat{h}_{k,m}$ under i.i.d. Rayleigh fading. -/
def blmmseChannelEstAnt (ρ : ℝ) (K : ℕ) [Fintype τ_idx] (P : Matrix τ_idx K_idx ℂ)
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (k : K_idx) (hn : (K_idx → ℂ) × (τ_idx → ℂ)) : ℂ :=
  ((√(2 * ρ / π) / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) *
    ∑ u : τ_idx, ∑ v : τ_idx, P u k * Φ_inv u v * antQuantizedPilotVec ρ K P hn v
theorem blmmseChannelEstAnt_def (ρ : ℝ) (K : ℕ) [Fintype τ_idx] (P : Matrix τ_idx K_idx ℂ)
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (k : K_idx) (hn : (K_idx → ℂ) × (τ_idx → ℂ)) :
    blmmseChannelEstAnt ρ K P Φ_inv k hn = ((√(2 * ρ / π) / (ρ * (K : ℝ) + 1) : ℝ) : ℂ) *
      ∑ u : τ_idx, ∑ v : τ_idx, P u k * Φ_inv u v * antQuantizedPilotVec ρ K P hn v := (rfl)

private lemma measurable_antQuantizedPilotVec (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (u : τ_idx) :
    Measurable (fun hn : (K_idx → ℂ) × (τ_idx → ℂ) ↦ antQuantizedPilotVec ρ K P hn u) := by
  have hs : Measurable Real.sign := Measurable.ite (by measurability) measurable_const
    (Measurable.ite (by measurability) measurable_const measurable_const)
  have hq : Measurable (oneBitQuantizeScalar ρ K) := by
    rw [show oneBitQuantizeScalar ρ K = fun z : ℂ ↦ (oneBitScale ρ K : ℂ) *
        ((Real.sign z.re : ℂ) + (Real.sign z.im : ℂ) * Complex.I) from
      funext fun z ↦ by rw [oneBitQuantizeScalar_def]; congr 1; apply Complex.ext <;> simp]
    exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp
      (hs.comp Complex.continuous_re.measurable)).add ((Complex.continuous_ofReal.measurable.comp
        (hs.comp Complex.continuous_im.measurable)).mul measurable_const))
  simp_rw [antQuantizedPilotVec_apply, antReceivedPilotVec_def]
  exact hq.comp ((measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).comp measurable_fst))).add
    ((measurable_pi_apply u).comp measurable_snd))

private lemma measurable_blmmseChannelEstAnt (ρ : ℝ) (K : ℕ) [Fintype τ_idx]
    (P : Matrix τ_idx K_idx ℂ) (Φ_inv : Matrix τ_idx τ_idx ℂ) (k : K_idx) :
    Measurable (blmmseChannelEstAnt ρ K P Φ_inv k) := by
  simp only [funext (blmmseChannelEstAnt_def ρ K P Φ_inv k)]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ Finset.measurable_sum
    Finset.univ fun v _ ↦ measurable_const.mul (measurable_antQuantizedPilotVec ρ K P v))

private lemma blmmseChannelEstAnt_mul_star_eq_sum (ρ : ℝ) (K : ℕ) [Fintype τ_idx]
    (P : Matrix τ_idx K_idx ℂ) (Φ_inv : Matrix τ_idx τ_idx ℂ) (k k' : K_idx)
    (hn : (K_idx → ℂ) × (τ_idx → ℂ)) :
    star (blmmseChannelEstAnt ρ K P Φ_inv k hn) * blmmseChannelEstAnt ρ K P Φ_inv k' hn =
      (((√(2 * ρ / π) / (ρ * (K : ℝ) + 1)) ^ 2 : ℝ) : ℂ) *
        ∑ q : (τ_idx × τ_idx) × (τ_idx × τ_idx),
          (star (P q.1.1 k) * star (Φ_inv q.1.1 q.1.2) * P q.2.1 k' * Φ_inv q.2.1 q.2.2) *
            (antQuantizedPilotVec ρ K P hn q.2.2 * star (antQuantizedPilotVec ρ K P hn q.1.2)) := by
  rw [blmmseChannelEstAnt_def, blmmseChannelEstAnt_def, star_mul, star_ofReal_complex]
  set α : ℂ := ((√(2 * ρ / π) / (ρ * (K : ℝ) + 1) : ℝ) : ℂ)
  rw [show ∀ a b : ℂ, star a * α * (α * b) =
      (((√(2 * ρ / π) / (ρ * (K : ℝ) + 1)) ^ 2 : ℝ) : ℂ) * (star a * b) by
    intro a b; dsimp only [α]; push_cast; ring]
  congr 1; simp_rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_mul]; ring

end AntDefs

/-- Single-antenna channel/AWGN law $\mathcal{CN}(\mathbf{0}_K, \mathbf{I}_K) \otimes
\mathcal{CN}(\mathbf{0}_\tau, \mathbf{I}_\tau)$. -/
def antChannelNoiseLaw (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx] [DecidableEq K_idx]
    [DecidableEq τ_idx] : Measure ((K_idx → ℂ) × (τ_idx → ℂ)) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : K_idx → ℂ) 1).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : τ_idx → ℂ) 1)
theorem antChannelNoiseLaw_def (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] : antChannelNoiseLaw K_idx τ_idx =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : K_idx → ℂ) 1).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : τ_idx → ℂ) 1) := (rfl)
instance isProbabilityMeasure_antChannelNoiseLaw {K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq τ_idx] :
    IsProbabilityMeasure (antChannelNoiseLaw K_idx τ_idx) := by
  rw [antChannelNoiseLaw_def]; infer_instance

/-- Infinite antenna product law `Measure.infinitePi` across antenna indices $m \in \mathbb{N}$. -/
def iidRayleighAntennaProductLaw (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] : Measure (ℕ → (K_idx → ℂ) × (τ_idx → ℂ)) :=
  Measure.infinitePi (fun _ : ℕ ↦ antChannelNoiseLaw K_idx τ_idx)
theorem iidRayleighAntennaProductLaw_def (K_idx τ_idx : Type*) [Fintype K_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq τ_idx] : iidRayleighAntennaProductLaw K_idx τ_idx =
      Measure.infinitePi (fun _ : ℕ ↦ antChannelNoiseLaw K_idx τ_idx) := (rfl)
instance isProbabilityMeasure_iidRayleighAntennaProductLaw {K_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq τ_idx] :
    IsProbabilityMeasure (iidRayleighAntennaProductLaw K_idx τ_idx) := by
  rw [iidRayleighAntennaProductLaw_def]; infer_instance

section Lemma1InfinitePi
variable {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq τ_idx]

/-- Antenna-wise equivalence of `blmmseChannelEstUE` and `blmmseChannelEstAnt` under i.i.d.
Rayleigh fading with constant pilot row power. -/
theorem blmmseChannelEstUE_iidRayleigh_eq_blmmseChannelEstAnt {ρ : ℝ} (hρ : 0 ≤ ρ) (K M : ℕ)
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (C_rp : Matrix (τ_idx × Fin M) (τ_idx × Fin M) ℂ)
    (hCrp_inv : ∀ u v m n, C_rp⁻¹ (u, m) (v, n) =
      if m = n then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * Φ_inv u v else 0)
    (k : K_idx) (h : K_idx × Fin M → ℂ) (z_p : τ_idx × Fin M → ℂ) (m : Fin M) :
    blmmseChannelEstUE ρ (1 : Matrix (Fin M) (Fin M) ℂ) P k
        (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P) C_rp
        (quantizedPilotVec ρ K (receivedPilotVec ρ P h z_p)) m =
      blmmseChannelEstAnt ρ K P Φ_inv k (fun k' ↦ h (k', m), fun u ↦ z_p (u, m)) := by
  rw [blmmseChannelEstUE_def, pilotBussgangGain_iidRayleigh hρ K P hP, blmmseChannelEstAnt_def,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mulVec,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  have hrp (v : τ_idx) : quantizedPilotVec ρ K (receivedPilotVec ρ P h z_p) (v, m) =
      antQuantizedPilotVec ρ K P (fun k' ↦ h (k', m), fun u ↦ z_p (u, m)) v := by
    rw [quantizedPilotVec_apply, antQuantizedPilotVec_apply, receivedPilotVec_def,
      antReceivedPilotVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 3
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [Finset.sum_eq_single m (fun n _ hmn ↦ by simp [Ne.symm hmn]) (by simp)]; simp
  have hmat (v : τ_idx) (y : Fin M) : ((kroneckerPilotUE (Fin M) P k)ᵀ * C_rp⁻¹) m (v, y) =
      if m = y then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * ∑ u : τ_idx, P u k * Φ_inv u v else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [show ∀ u : τ_idx, (∑ n : Fin M, (kroneckerPilotUE (Fin M) P k)ᵀ m (u, n) *
        C_rp⁻¹ (u, n) (v, y)) = if m = y then (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ *
          (P u k * Φ_inv u v) else 0 from fun u ↦ by
      rw [Finset.sum_eq_single m (fun n _ hmn ↦ by simp [hmn]) (by simp)]
      by_cases hmy : m = y
      · subst hmy; simp [hCrp_inv]; ring
      · simp [hCrp_inv, hmy]]
    split_ifs <;> simp [← Finset.mul_sum]
  simp_rw [show ∀ v : τ_idx, (∑ y : Fin M, ((kroneckerPilotUE (Fin M) P k)ᵀ * C_rp⁻¹) m (v, y) *
      quantizedPilotVec ρ K (receivedPilotVec ρ P h z_p) (v, y)) =
      (((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹ * (∑ u : τ_idx, P u k * Φ_inv u v) *
        antQuantizedPilotVec ρ K P (fun k' ↦ h (k', m), fun u ↦ z_p (u, m)) v from fun v ↦ by
    rw [Finset.sum_eq_single m (fun y _ hmy ↦ by simp [hmat v y, hmy.symm]) (by simp),
      hmat v m, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hrp],
    mul_assoc ((((ρ * (K : ℝ) + 1 : ℝ) : ℂ))⁻¹), Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_assoc, ← mul_assoc]; congr 1
  exact mod_cast (by
    rw [← Real.sqrt_mul hρ, show ρ * (2 / π) = 2 * ρ / π by ring, ← div_eq_mul_inv])

/-- Integrability of pairwise products of quantized pilot coordinates under `antChannelNoiseLaw`.
-/
theorem integrable_antQuantizedPilotVec_mul_star (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (u v : τ_idx) :
    Integrable (fun hn ↦ antQuantizedPilotVec ρ K P hn u * star (antQuantizedPilotVec ρ K P hn v))
      (antChannelNoiseLaw K_idx τ_idx) := by
  have hle (z : ℂ) : ‖oneBitQuantizeScalar ρ K z‖ ≤ 2 * oneBitScale ρ K := by
    have habs (r : ℝ) : |Real.sign r| ≤ 1 := by
      rcases Real.sign_apply_eq r with h | h | h <;> simp [h]
    have hbox : ‖(⟨Real.sign z.re, Real.sign z.im⟩ : ℂ)‖ ≤ 2 := by
      rw [show (⟨Real.sign z.re, Real.sign z.im⟩ : ℂ) = (Real.sign z.re : ℂ) +
        (Real.sign z.im : ℂ) * Complex.I by apply Complex.ext <;> simp]
      refine (norm_add_le _ _).trans ?_
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
      linarith [habs z.re, habs z.im]
    rw [oneBitQuantizeScalar_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (oneBitScale_nonneg ρ K)]
    linarith [mul_le_mul_of_nonneg_left hbox (oneBitScale_nonneg ρ K)]
  refine Integrable.of_bound ((measurable_antQuantizedPilotVec ρ K P u).mul
    (continuous_star.measurable.comp
      (measurable_antQuantizedPilotVec ρ K P v))).aestronglyMeasurable
    ((2 * oneBitScale ρ K) ^ 2) (Eventually.of_forall fun hn ↦ ?_)
  rw [norm_mul, norm_star, sq, antQuantizedPilotVec_apply, antQuantizedPilotVec_apply]
  exact mul_le_mul (hle _) (hle _) (norm_nonneg _)
    (mul_nonneg (by norm_num) (oneBitScale_nonneg _ _))

/-- Single-antenna quantized pilot covariance under `antChannelNoiseLaw`:
$\mathbb{E}[\mathbf{r}_{\mathrm{p},m}\mathbf{r}_{\mathrm{p},m}^{\mathrm{H}}]
= (\rho K + 1)\boldsymbol{\Phi}$. -/
theorem integral_antQuantizedPilotVec_mul_star {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (u v : τ_idx) :
    ∫ hn, antQuantizedPilotVec ρ K P hn u * star (antQuantizedPilotVec ρ K P hn v)
        ∂antChannelNoiseLaw K_idx τ_idx =
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * pilotQuantizedCorrMat ρ K P u v := by
  let ι := K_idx ⊕ τ_idx; let E := EuclideanSpace ℝ (ι ⊕ ι)
  let L₂ := (TauCeti.complexToRealEuclidean ι).symm
  let L₃ : (ι → ℂ) → (K_idx → ℂ) × (τ_idx → ℂ) := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)
  let half : E → (ι → ℂ) := L₂ ∘ fun g : E ↦ √(1 / 2 : ℝ) • g; let e_sum := L₃ ∘ half
  have hm₃ : Measurable L₃ := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hm_half : Measurable half :=
    L₂.continuous.measurable.comp (continuous_const_smul _).measurable
  have hmap_law : (stdGaussian E).map e_sum = antChannelNoiseLaw K_idx τ_idx := by
    rw [← Measure.map_map hm₃ hm_half, show (stdGaussian E).map half =
        TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 by
      rw [← Measure.map_map L₂.continuous.measurable (continuous_const_smul _).measurable,
        ← map_complexToRealEuclidean_properComplexGaussianMeasure_one, Measure.map_map
          L₂.continuous.measurable (TauCeti.complexToRealEuclidean ι).continuous.measurable]
      simp [L₂], antChannelNoiseLaw_def]; exact map_sumSplit_properComplexGaussianMeasure_one
  rw [← hmap_law, integral_map (hm₃.comp hm_half).aemeasurable
    (hmap_law ▸ (integrable_antQuantizedPilotVec_mul_star ρ K P u v).aestronglyMeasurable)]
  let eVec : τ_idx → ι → ℂ := fun t ↦ Sum.elim (fun k ↦ (√ρ : ℂ) * P t k) (Pi.single t 1)
  let ξ : τ_idx → E := fun t ↦ TauCeti.complexToRealEuclidean ι (eVec t)
  let η : τ_idx → E := fun t ↦ TauCeti.complexToRealEuclidean ι (Complex.I • eVec t)
  have hdot_y (t : τ_idx) (g : E) :
      antReceivedPilotVec ρ P (e_sum g) t = star (eVec t) ⬝ᵥ half g := by
    rw [antReceivedPilotVec_def, dotProduct, Fintype.sum_sum_type]
    simp only [eVec, e_sum, L₃, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.star_apply]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [star_mul, star_ofReal_complex]; ring
    · rw [Finset.sum_eq_single t (fun s _ hst ↦ by simp [Ne.symm hst]) (by simp)]; simp
  have hinner_g (x : ι → ℂ) (g : E) :
      (star x ⬝ᵥ half g).re = √(1 / 2 : ℝ) * ⟪TauCeti.complexToRealEuclidean ι x, g⟫_ℝ := by
    rw [← TauCeti.inner_complexToRealEuclidean]
    change ⟪TauCeti.complexToRealEuclidean ι x,
      TauCeti.complexToRealEuclidean ι (L₂ (√(1 / 2 : ℝ) • g))⟫_ℝ = _
    simp [L₂, real_inner_smul_right]
  have hsgn {c r : ℝ} (hc : 0 < c) : Real.sign (c * r) = Real.sign r := by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hr), Real.sign_of_neg hr]
    · simp
    · rw [Real.sign_of_pos (mul_pos hc hr), Real.sign_of_pos hr]
  have hsign_re (t : τ_idx) (g : E) :
      Real.sign (antReceivedPilotVec ρ P (e_sum g) t).re = Real.sign ⟪ξ t, g⟫_ℝ := by
    rw [hdot_y, hinner_g, hsgn (Real.sqrt_pos.mpr (by norm_num))]
  have hsign_im (t : τ_idx) (g : E) :
      Real.sign (antReceivedPilotVec ρ P (e_sum g) t).im = Real.sign ⟪η t, g⟫_ℝ := by
    rw [hdot_y, show (star (eVec t) ⬝ᵥ half g).im = (star (Complex.I • eVec t) ⬝ᵥ half g).re by
      rw [star_smul, Complex.star_def, smul_dotProduct, smul_eq_mul]; simp,
      hinner_g, hsgn (Real.sqrt_pos.mpr (by norm_num))]
  let d : ℝ := ρ * (K : ℝ) + 1; have hd_pos : 0 < d := by positivity
  let S : ℂ := (ρ : ℂ) * ∑ k : K_idx, star (P u k) * P v k + (if u = v then 1 else 0)
  have hedot (a b : τ_idx) : star (eVec a) ⬝ᵥ eVec b =
      (ρ : ℂ) * ∑ k : K_idx, star (P a k) * P b k + (if a = b then 1 else 0) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [eVec, Sum.elim_inl, Sum.elim_inr, Pi.star_apply]; congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul, star_ofReal_complex]; linear_combination (star (P a k) * P b k) *
        (mod_cast Real.mul_self_sqrt hρ : (√ρ : ℂ) * √ρ = ρ)
    · rw [Finset.sum_eq_single a (fun t _ hta ↦ by simp [Pi.single_apply, Ne.symm hta]) (by simp)]
      simp [Pi.single_apply]
  have hss (t : τ_idx) : star (eVec t) ⬝ᵥ eVec t = (d : ℂ) := by
    rw [hedot t t, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      show ∑ k : K_idx, star (P t k) * P t k = (K : ℂ) by
        rw [show ∑ k : K_idx, star (P t k) * P t k = ∑ k : K_idx, (Complex.normSq (P t k) : ℂ) from
          Finset.sum_congr rfl fun k _ ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj],
          ← Complex.ofReal_sum, hP t]; simp]; push_cast [d]; rfl
  have hinner_I (x y : ι → ℂ) : star (Complex.I • x) ⬝ᵥ (Complex.I • y) = star x ⬝ᵥ y := by
    rw [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_I, ← mul_assoc]; simp
  have hnorm_sq (t : τ_idx) : ‖ξ t‖ ^ 2 = d ∧ ‖η t‖ ^ 2 = d :=
    ⟨by rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean, hss t, ofReal_re],
     by rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean, hinner_I, hss t,
       ofReal_re]⟩
  have hprod {a b : E} (ha : ‖a‖ ^ 2 = d) (hb : ‖b‖ ^ 2 = d) :
      ∫ g : E, Real.sign ⟪a, g⟫_ℝ * Real.sign ⟪b, g⟫_ℝ ∂stdGaussian E =
        omegaArcsin (⟪a, b⟫_ℝ / d) := by
    have hne {w : E} (hw : ‖w‖ ^ 2 = d) : w ≠ 0 := fun h ↦ by
      rw [h, norm_zero, zero_pow two_ne_zero] at hw; linarith
    rw [integral_sign_inner_mul_sign_inner_stdGaussian (hne ha) (hne hb),
      show ‖a‖ * ‖b‖ = d by rw [← Real.sqrt_sq (norm_nonneg a), ha,
        ← Real.sqrt_sq (norm_nonneg b), hb, Real.mul_self_sqrt hd_pos.le], omegaArcsin_def]
  let reF : E → ℝ := fun g ↦
    Real.sign ⟪ξ u, g⟫_ℝ * Real.sign ⟪ξ v, g⟫_ℝ + Real.sign ⟪η u, g⟫_ℝ * Real.sign ⟪η v, g⟫_ℝ
  let imF : E → ℝ := fun g ↦
    Real.sign ⟪η u, g⟫_ℝ * Real.sign ⟪ξ v, g⟫_ℝ - Real.sign ⟪ξ u, g⟫_ℝ * Real.sign ⟪η v, g⟫_ℝ
  have hint (a b : E) := integrable_sign_inner_mul_sign_inner_stdGaussian a b
  have hre_int : Integrable reF (stdGaussian E) := (hint _ _).add (hint _ _)
  have him_int : Integrable imF (stdGaussian E) := (hint _ _).sub (hint _ _)
  rw [show (fun g : E ↦ antQuantizedPilotVec ρ K P (e_sum g) u *
      star (antQuantizedPilotVec ρ K P (e_sum g) v)) = fun g ↦
      ((oneBitScale ρ K ^ 2 : ℝ) : ℂ) * ((reF g : ℂ) + (imF g : ℂ) * Complex.I) from
      funext fun g ↦ by
        simp only [antQuantizedPilotVec_apply, oneBitQuantizeScalar_def, hsign_re, hsign_im,
          reF, imF, star_mul, star_ofReal_complex]; apply Complex.ext <;> simp [sq] <;> ring,
    integral_const_mul, show ∫ g : E, (reF g : ℂ) + (imF g : ℂ) * Complex.I ∂stdGaussian E =
        ((2 * omegaArcsin (S.re / d) : ℝ) : ℂ) + ((2 * omegaArcsin (S.im / d) : ℝ) : ℂ) * Complex.I
      by
        change ∫ g : E, Complex.ofRealCLM (reF g) + Complex.ofRealCLM (imF g) * Complex.I
          ∂stdGaussian E = _
        rw [integral_add (Complex.ofRealCLM.integrable_comp hre_int)
            ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I), integral_mul_const,
          Complex.ofRealCLM.integral_comp_comm hre_int,
          Complex.ofRealCLM.integral_comp_comm him_int,
          show ∫ g : E, reF g ∂stdGaussian E = 2 * omegaArcsin (S.re / d) by
            rw [integral_add (hint _ _) (hint _ _), hprod (hnorm_sq u).1 (hnorm_sq v).1,
              hprod (hnorm_sq u).2 (hnorm_sq v).2, TauCeti.inner_complexToRealEuclidean,
              TauCeti.inner_complexToRealEuclidean, hinner_I, hedot]; ring,
          show ∫ g : E, imF g ∂stdGaussian E = 2 * omegaArcsin (S.im / d) by
            rw [integral_sub (hint _ _) (hint _ _), hprod (hnorm_sq u).2 (hnorm_sq v).1,
              hprod (hnorm_sq u).1 (hnorm_sq v).2, TauCeti.inner_complexToRealEuclidean,
              TauCeti.inner_complexToRealEuclidean, star_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_I, neg_mul, Complex.neg_re,
              Complex.I_mul_re, neg_neg, hedot, neg_div, omegaArcsin_neg]; ring]; rfl,
    sq_oneBitScale hρ K, show (((ρ * (K : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (((2 * omegaArcsin (S.re / d) : ℝ) : ℂ) + ((2 * omegaArcsin (S.im / d) : ℝ) : ℂ) * Complex.I)
      = (d : ℂ) * ⟨omegaArcsin (S.re / d), omegaArcsin (S.im / d)⟩ by
      apply Complex.ext <;> simp [d] <;> ring]
  by_cases huv : u = v
  · subst huv; rw [show S = (d : ℂ) from (hedot u u).symm.trans (hss u), Complex.ofReal_re,
      Complex.ofReal_im, div_self hd_pos.ne', zero_div, omegaArcsin_one, omegaArcsin_zero,
      pilotQuantizedCorrMat_apply_diag,
      show ({ re := (1 : ℝ), im := 0 } : ℂ) = 1 from Complex.ext rfl rfl]
  · have hS : S = (ρ : ℂ) * star (∑ k : K_idx, P u k * star (P v k)) := by
      simp only [S, huv, ↓reduceIte, add_zero, star_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, star_star, mul_comm]
    rw [show S.re = ρ * ∑ k : K_idx, (P u k * star (P v k)).re by
        rw [hS, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.star_def, Complex.conj_re, Complex.re_sum],
      show S.im = -(ρ * ∑ k : K_idx, (P u k * star (P v k)).im) by
        rw [hS, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.star_def, Complex.conj_im, Complex.im_sum, mul_neg],
      neg_div, omegaArcsin_neg, pilotQuantizedCorrMat_apply_offDiag ρ K P huv]

end Lemma1InfinitePi

/-- Under $\rho \ge 0$ and constant pilot row power, $\boldsymbol{\Phi}$ is positive semidefinite.
-/
theorem posSemidef_pilotQuantizedCorrMat {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {K_idx τ_idx : Type*}
    [Fintype K_idx] [Finite τ_idx] [DecidableEq τ_idx] (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ)) :
    (pilotQuantizedCorrMat ρ K P).PosSemidef := by
  classical
  have := Fintype.ofFinite τ_idx; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_pilotQuantizedCorrMat ρ K P, fun x ↦ ?_⟩
  let c : ℝ := ρ * (K : ℝ) + 1; have hc : 0 < c := by positivity
  let f : ((K_idx → ℂ) × (τ_idx → ℂ)) → ℝ :=
    fun hn ↦ Complex.normSq (∑ u : τ_idx, star (x u) * antQuantizedPilotVec ρ K P hn u)
  have hf_fun : (fun hn ↦ (f hn : ℂ)) = fun hn ↦ ∑ u : τ_idx, ∑ v : τ_idx, star (x u) * x v *
      (antQuantizedPilotVec ρ K P hn u * star (antQuantizedPilotVec ρ K P hn v)) :=
    funext fun hn ↦ by
      dsimp only [f]; rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, star_mul, star_star]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hint_p (u v : τ_idx) := (integrable_antQuantizedPilotVec_mul_star ρ K P u v).const_mul
    (star (x u) * x v)
  have hint_f : Integrable f (antChannelNoiseLaw K_idx τ_idx) := by
    rw [show f = fun hn ↦ Complex.reCLM (f hn : ℂ) from funext fun hn ↦ (Complex.ofReal_re _).symm]
    exact Complex.reCLM.integrable_comp (hf_fun ▸ integrable_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun v _ ↦ hint_p u v)
  have hquad : (c : ℂ) * (star x ⬝ᵥ (pilotQuantizedCorrMat ρ K P *ᵥ x)) =
      ((∫ hn, f hn ∂antChannelNoiseLaw K_idx τ_idx : ℝ) : ℂ) := by
    change _ = Complex.ofRealCLM (∫ hn, f hn ∂antChannelNoiseLaw K_idx τ_idx)
    rw [← Complex.ofRealCLM.integral_comp_comm hint_f]; change _ = ∫ hn, (f hn : ℂ) ∂_
    rw [hf_fun, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hint_p u v]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by
      rw [integral_finsetSum _ fun v _ ↦ hint_p u v]; refine Finset.sum_congr rfl fun v _ ↦ by
        rw [integral_const_mul, integral_antQuantizedPilotVec_mul_star hρ K P hP u v]
        dsimp only [c]; ring
  rw [show star x ⬝ᵥ (pilotQuantizedCorrMat ρ K P *ᵥ x) =
      (((∫ hn, f hn ∂antChannelNoiseLaw K_idx τ_idx : ℝ) / c : ℝ) : ℂ) from
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') (by
        rw [hquad]; push_cast; field_simp [hc.ne']), Complex.nonneg_iff]
  exact ⟨div_nonneg (integral_nonneg fun hn ↦ Complex.normSq_nonneg _) hc.le, rfl⟩

/-- Under $\rho \ge 0$, constant row power, and invertible $\boldsymbol{\Phi}$, $\boldsymbol{\Phi}$
is positive definite. -/
theorem posDef_pilotQuantizedCorrMat {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype τ_idx] [DecidableEq τ_idx] (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) : (pilotQuantizedCorrMat ρ K P).PosDef :=
  (posSemidef_pilotQuantizedCorrMat hρ K P hP).posDef_iff_det_ne_zero.mpr hΦ.ne_zero

/-- For any nonzero column $\mathbf{p}_k$, $\Re(\mathbf{p}_k^{\mathrm{T}}\boldsymbol{\Phi}^{-1}
\mathbf{p}_k^*) > 0$ when $\boldsymbol{\Phi}$ is invertible. -/
theorem pilotCorrBilin_self_re_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype τ_idx] [DecidableEq τ_idx] (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k : K_idx} (hk : (fun u ↦ P u k) ≠ 0) :
    0 < (pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k k).re := by
  let w : τ_idx → ℂ := fun u ↦ star (P u k)
  rw [show pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k k =
      star w ⬝ᵥ ((pilotQuantizedCorrMat ρ K P)⁻¹ *ᵥ w) by
    rw [pilotCorrBilin_def]; congr 1; funext u; simp [w]]
  exact (posDef_pilotQuantizedCorrMat hρ K P hP hΦ).inv.re_dotProduct_pos fun h ↦
    hk (funext fun u ↦ by simpa [w] using congrArg star (congrFun h u))

section Lemma1SLLN
variable {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq τ_idx]

/-- Integrability of `star (blmmseChannelEstAnt ... k) * blmmseChannelEstAnt ... k'`. -/
theorem integrable_blmmseChannelEstAnt_mul_star (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ)
    (Φ_inv : Matrix τ_idx τ_idx ℂ) (k k' : K_idx) :
    Integrable (fun hn ↦ star (blmmseChannelEstAnt ρ K P Φ_inv k hn) *
        blmmseChannelEstAnt ρ K P Φ_inv k' hn) (antChannelNoiseLaw K_idx τ_idx) := by
  simp_rw [blmmseChannelEstAnt_mul_star_eq_sum]
  exact (integrable_finsetSum _ fun q _ ↦
    (integrable_antQuantizedPilotVec_mul_star ρ K P q.2.2 q.1.2).const_mul _).const_mul _

/-- Single-antenna cross-moment $\mathbb{E}[\hat{h}_{k,m}^*\hat{h}_{k',m}] =
\frac{2\rho}{\pi(\rho K+1)}\mathbf{p}_{k'}^{\mathrm{T}}\boldsymbol{\Phi}^{-1}\mathbf{p}_k^*$. -/
theorem integral_blmmseChannelEstAnt_mul_star {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    (P : Matrix τ_idx K_idx ℂ) (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) (k k' : K_idx) :
    ∫ hn, star (blmmseChannelEstAnt ρ K P (pilotQuantizedCorrMat ρ K P)⁻¹ k hn) *
        blmmseChannelEstAnt ρ K P (pilotQuantizedCorrMat ρ K P)⁻¹ k' hn
        ∂antChannelNoiseLaw K_idx τ_idx =
      ((2 * ρ / (π * (ρ * (K : ℝ) + 1)) : ℝ) : ℂ) *
        pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k' k := by
  set Φ := pilotQuantizedCorrMat ρ K P
  have h_herm (u v : τ_idx) : star (Φ⁻¹ u v) = Φ⁻¹ v u := by
    have hh : Φ⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_nonsing_inv,
        (isHermitian_pilotQuantizedCorrMat ρ K P).eq]
    simpa [conjTranspose_apply] using congr_fun (congr_fun hh.eq v) u
  have hid (v' u : τ_idx) : ∑ v : τ_idx, Φ v' v * Φ⁻¹ v u = if v' = u then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.mul_nonsing_inv Φ hΦ) v') u
  simp_rw [blmmseChannelEstAnt_mul_star_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ fun q _ ↦
    (integrable_antQuantizedPilotVec_mul_star ρ K P q.2.2 q.1.2).const_mul _]
  simp_rw [integral_const_mul, integral_antQuantizedPilotVec_mul_star hρ K P hP, h_herm,
    Fintype.sum_prod_type]
  rw [show (∑ u, ∑ v, ∑ u', ∑ v', (star (P u k) * Φ⁻¹ v u * P u' k' * Φ⁻¹ u' v') *
        (((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * Φ v' v)) =
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * pilotCorrBilin Φ⁻¹ P k' k by
    conv_rhs => rw [pilotCorrBilin_eq_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; conv_lhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ ↦ ?_; rw [Finset.sum_comm]
    calc _ = ∑ v', (((ρ * (K : ℝ) + 1 : ℝ) : ℂ) * (P u' k' * Φ⁻¹ u' v' * star (P u k))) *
            ∑ v, Φ v' v * Φ⁻¹ v u := Finset.sum_congr rfl fun v' _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = _ := by simp_rw [hid]; simp, ← mul_assoc]; congr 1
  exact mod_cast (by
    have hden : ρ * (K : ℝ) + 1 ≠ 0 := by positivity
    rw [div_pow, Real.sq_sqrt (by positivity), sq]; field_simp [hden])

/-- Normalized empirical inner product at $M$ antennas in Lemma 1 (`\eqref{eq:as_orth}`). -/
def normalizedChannelEstInner (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx)
    (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ)) (M : ℕ) : ℂ :=
  let A_p := pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P
  let C_rp := quantizedPilotCovClosedForm ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P
  let r_p := quantizedPilotVec ρ K (receivedPilotVec ρ P
    (fun p : K_idx × Fin M ↦ (ω (p.2 : ℕ)).1 p.1) (fun p : τ_idx × Fin M ↦ (ω (p.2 : ℕ)).2 p.1))
  (star (blmmseChannelEstUE ρ 1 P k A_p C_rp r_p) ⬝ᵥ
      blmmseChannelEstUE ρ 1 P k' A_p C_rp r_p) /
    ((√((expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P A_p C_rp
        k).re) * √((expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P
        A_p C_rp k').re) : ℝ) : ℂ)
theorem normalizedChannelEstInner_def (ρ : ℝ) (K : ℕ) (P : Matrix τ_idx K_idx ℂ) (k k' : K_idx)
    (ω : ℕ → (K_idx → ℂ) × (τ_idx → ℂ)) (M : ℕ) :
    normalizedChannelEstInner ρ K P k k' ω M =
      let A_p := pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P
      let C_rp := quantizedPilotCovClosedForm ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P
      let r_p := quantizedPilotVec ρ K (receivedPilotVec ρ P
        (fun p : K_idx × Fin M ↦ (ω (p.2 : ℕ)).1 p.1)
        (fun p : τ_idx × Fin M ↦ (ω (p.2 : ℕ)).2 p.1))
      (star (blmmseChannelEstUE ρ 1 P k A_p C_rp r_p) ⬝ᵥ
          blmmseChannelEstUE ρ 1 P k' A_p C_rp r_p) /
        ((√((expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P A_p C_rp
            k).re) * √((expectedChannelEstNormSq ρ (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ))
            P A_p C_rp k').re) : ℝ) : ℂ) := (rfl)

end Lemma1SLLN

/-- General SLLN normalized inner-product convergence for i.i.d. per-antenna estimates. -/
theorem tendsto_ae_channelEst_normalizedInner {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (est_k est_k' : ℕ → Ω → ℂ) {d_k d_k' : ℝ} (hdk : 0 < d_k) (hdk' : 0 < d_k')
    (hint : Integrable (fun ω ↦ star (est_k 0 ω) * est_k' 0 ω) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on fun m ω ↦ star (est_k m ω) * est_k' m ω))
    (hident : ∀ m, IdentDistrib (fun ω ↦ star (est_k m ω) * est_k' m ω)
      (fun ω ↦ star (est_k 0 ω) * est_k' 0 ω) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, star (est_k m ω) * est_k' m ω) /
        ((√((M : ℝ) * d_k) * √((M : ℝ) * d_k') : ℝ) : ℂ)) atTop
      (𝓝 ((∫ ω', star (est_k 0 ω') * est_k' 0 ω' ∂μ) / ((√d_k * √d_k' : ℝ) : ℂ))) := by
  have hden : ((√d_k * √d_k' : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hdk) (Real.sqrt_pos.mpr hdk')).ne'
  filter_upwards [ProbabilityTheory.strong_law_ae
    (fun m ω ↦ star (est_k m ω) * est_k' m ω) hint hindep hident] with ω hω
  refine (hω.div tendsto_const_nhds hden).congr'
    (Eventually.mp (eventually_ge_atTop 1) (Eventually.of_forall fun M hM ↦ ?_))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  change ((M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, star (est_k m ω) * est_k' m ω) /
      ((√d_k * √d_k' : ℝ) : ℂ) = _
  rw [Complex.real_smul, Complex.ofReal_inv, ← div_sqrt_mul_cancel hM_pos (((M : ℝ) : ℂ)⁻¹ * _),
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM_pos.ne'), one_mul]

/-- General SLLN asymptotic orthogonality when the single-antenna cross-moment vanishes. -/
theorem tendsto_ae_channelEst_asymptoticOrthogonality {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (est_k est_k' : ℕ → Ω → ℂ) {d_k d_k' : ℝ} (hdk : 0 < d_k) (hdk' : 0 < d_k')
    (hint : Integrable (fun ω ↦ star (est_k 0 ω) * est_k' 0 ω) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on fun m ω ↦ star (est_k m ω) * est_k' m ω))
    (hident : ∀ m, IdentDistrib (fun ω ↦ star (est_k m ω) * est_k' m ω)
      (fun ω ↦ star (est_k 0 ω) * est_k' 0 ω) μ μ)
    (hmean : ∫ ω', star (est_k 0 ω') * est_k' 0 ω' ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, star (est_k m ω) * est_k' m ω) /
        ((√((M : ℝ) * d_k) * √((M : ℝ) * d_k') : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h := tendsto_ae_channelEst_normalizedInner μ est_k est_k' hdk hdk' hint hindep hident
  rwa [hmean, zero_div] at h

section Lemma1Main
variable {K_idx τ_idx : Type*} [Fintype K_idx] [Fintype τ_idx]
  [DecidableEq K_idx] [DecidableEq τ_idx]

/-- Full normalized inner-product convergence in Lemma 1 (`\label{lemma1}`, `\eqref{eq:as_orth}`)
on `iidRayleighAntennaProductLaw`, proved via `iIndepFun_infinitePi` and `strong_law_ae`. -/
theorem tendsto_ae_channelEst_normalizedInner_infinitePi {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ)
    (hK : Fintype.card K_idx = K) (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k k' : K_idx}
    (hk : (fun u ↦ P u k) ≠ 0) (hk' : (fun u ↦ P u k') ≠ 0) :
    ∀ᵐ ω ∂iidRayleighAntennaProductLaw K_idx τ_idx,
      Tendsto (normalizedChannelEstInner ρ K P k k' ω) atTop
        (𝓝 (pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k' k /
          ((√((pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k k).re) *
            √((pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k' k').re) : ℝ) : ℂ))) := by
  set Φ := pilotQuantizedCorrMat ρ K P; let c : ℝ := 2 * ρ / (π * (ρ * (K : ℝ) + 1))
  have hc : 0 < c := by have := Real.pi_pos; positivity
  let d_k := c * (pilotCorrBilin Φ⁻¹ P k k).re; let d_k' := c * (pilotCorrBilin Φ⁻¹ P k' k').re
  let f : ((K_idx → ℂ) × (τ_idx → ℂ)) → ℂ := fun hn ↦
    star (blmmseChannelEstAnt ρ K P Φ⁻¹ k hn) * blmmseChannelEstAnt ρ K P Φ⁻¹ k' hn
  have hf_meas : Measurable f := (continuous_star.measurable.comp
    (measurable_blmmseChannelEstAnt ρ K P Φ⁻¹ k)).mul
    (measurable_blmmseChannelEstAnt ρ K P Φ⁻¹ k')
  have hslln := tendsto_ae_channelEst_normalizedInner (iidRayleighAntennaProductLaw K_idx τ_idx)
    (fun m ω ↦ blmmseChannelEstAnt ρ K P Φ⁻¹ k (ω m))
    (fun m ω ↦ blmmseChannelEstAnt ρ K P Φ⁻¹ k' (ω m))
    (mul_pos hc (pilotCorrBilin_self_re_pos hρ.le K P hP hΦ hk))
    (mul_pos hc (pilotCorrBilin_self_re_pos hρ.le K P hP hΦ hk'))
    (by rw [iidRayleighAntennaProductLaw_def]
        refine (integrable_map_measure hf_meas.aestronglyMeasurable
          (measurable_pi_apply 0).aemeasurable).mp ?_
        rw [Measure.infinitePi_map_eval]
        exact integrable_blmmseChannelEstAnt_mul_star ρ K P Φ⁻¹ k k')
    (fun i j hij ↦ by
      rw [iidRayleighAntennaProductLaw_def]
      exact (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ antChannelNoiseLaw K_idx τ_idx) (X := fun _ ↦ f)
        (fun _ ↦ hf_meas)).indepFun hij)
    (fun m ↦ IdentDistrib.comp
      (μ := iidRayleighAntennaProductLaw K_idx τ_idx)
      (ν := iidRayleighAntennaProductLaw K_idx τ_idx)
      ⟨(measurable_pi_apply m).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        rw [iidRayleighAntennaProductLaw_def, Measure.infinitePi_map_eval,
          Measure.infinitePi_map_eval]⟩ hf_meas)
  rw [show (∫ ω', f (ω' 0) ∂iidRayleighAntennaProductLaw K_idx τ_idx) / ((√d_k * √d_k' : ℝ) : ℂ) =
      pilotCorrBilin Φ⁻¹ P k' k /
        ((√((pilotCorrBilin Φ⁻¹ P k k).re) * √((pilotCorrBilin Φ⁻¹ P k' k').re) : ℝ) : ℂ) by
    rw [show ∫ ω', f (ω' 0) ∂iidRayleighAntennaProductLaw K_idx τ_idx =
        (c : ℂ) * pilotCorrBilin Φ⁻¹ P k' k by
      rw [iidRayleighAntennaProductLaw_def, ← integral_map (measurable_pi_apply 0).aemeasurable
        hf_meas.aestronglyMeasurable, Measure.infinitePi_map_eval]
      exact integral_blmmseChannelEstAnt_mul_star hρ.le K P hP hΦ k k']
    exact div_sqrt_mul_cancel hc _] at hslln
  filter_upwards [hslln] with ω hω; refine hω.congr fun M ↦ ?_
  have hinv := inv_quantizedPilotCovClosedForm_iidRayleigh hρ.le K (M_idx := Fin M) hK P hΦ
  rw [normalizedChannelEstInner_def]
  have hest (j : K_idx) (m : Fin M) :=
    blmmseChannelEstUE_iidRayleigh_eq_blmmseChannelEstAnt hρ.le K M P hP Φ⁻¹ _ hinv.2 j
      (fun p : K_idx × Fin M ↦ (ω (p.2 : ℕ)).1 p.1) (fun p : τ_idx × Fin M ↦ (ω (p.2 : ℕ)).2 p.1) m
  have hnrm (j : K_idx) : (expectedChannelEstNormSq ρ
      (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P
      (pilotBussgangGain ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P)
      (quantizedPilotCovClosedForm ρ K (fun _ : K_idx ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) P) j).re =
      (M : ℝ) * (c * (pilotCorrBilin Φ⁻¹ P j j).re) := by
    rw [expectedChannelEstNormSq_iidRayleigh hρ.le K P hP Φ⁻¹ _ hinv.2 j, Fintype.card_fin,
      ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  dsimp only; rw [dotProduct, hnrm k, hnrm k']; congr 1; simp only [Pi.star_apply, hest]
  exact (Fin.sum_univ_eq_sum_range (fun m ↦ star (blmmseChannelEstAnt ρ K P Φ⁻¹ k (ω m)) *
    blmmseChannelEstAnt ρ K P Φ⁻¹ k' (ω m)) M).symm

/-- Lemma 1 (`\label{lemma1}`, `\eqref{eq:as_orth}`) on `Measure.infinitePi`. -/
theorem tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ)
    (hK : Fintype.card K_idx = K) (P : Matrix τ_idx K_idx ℂ)
    (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k k' : K_idx}
    (hk : (fun u ↦ P u k) ≠ 0) (hk' : (fun u ↦ P u k') ≠ 0)
    (horth : pilotCorrBilin (pilotQuantizedCorrMat ρ K P)⁻¹ P k' k = 0) :
    ∀ᵐ ω ∂iidRayleighAntennaProductLaw K_idx τ_idx,
      Tendsto (normalizedChannelEstInner ρ K P k k' ω) atTop (𝓝 0) := by
  have h := tendsto_ae_channelEst_normalizedInner_infinitePi hρ K hK P hP hΦ hk hk'
  rwa [horth, zero_div] at h

end Lemma1Main

/-- Lemma 1 (`\label{lemma1}`, `\eqref{eq:as_orth}`) for distinct DFT pilot columns on
`Measure.infinitePi`. -/
theorem tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi_dft {ρ : ℝ} (hρ : 0 < ρ)
    (K : ℕ) {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx] (hK : Fintype.card K_idx = K)
    {τ : ℕ} [NeZero τ] (mode : K_idx → Fin τ) (P : Matrix (Fin τ) K_idx ℂ)
    (hP : ∀ u j, P u j = dftPilotVec τ (mode j) u)
    (hΦ : IsUnit (pilotQuantizedCorrMat ρ K P).det) {k k' : K_idx} (hmode : mode k ≠ mode k') :
    ∀ᵐ ω ∂iidRayleighAntennaProductLaw K_idx (Fin τ),
      Tendsto (normalizedChannelEstInner ρ K P k k' ω) atTop (𝓝 0) :=
  tendsto_ae_channelEst_asymptoticOrthogonality_infinitePi hρ K hK P
    (fun u ↦ by simp [hP, normSq_dftPilotVec, hK]) hΦ
    (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [hP 0 k] using congrFun h 0))
    (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [hP 0 k'] using congrFun h 0))
    (pilotCorrBilin_eq_zero_of_isCirculant_dftPilotVec ρ K P
      (isCirculant_mul_conjTranspose_of_dftPilotVec mode P hP) hΦ hmode.symm
      (fun u ↦ hP u k') (fun u ↦ hP u k))


end Papers.arxiv_2312_04183
end
