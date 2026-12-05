module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_08275.PowerMeasurement
public import Papers.arxiv_2309_08275.SystemModel

import Mathlib.Probability.Independence.Integration

/-!
# UPA Steering Vectors, Rician Multipath Channels, and Benchmark Reflection Schemes

Formalizes Section IV-A (UPA steering vectors, path-loss models, and Rician multipath fading
channels) and Section IV-B (Random-Max Sampling and Conditional Sample Mean benchmark schemes and
perfect-CSI upper-bound comparisons) of He Sun, Weidong Mei, Lipeng Zhu, and Rui Zhang, *"User
Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network"*
(`arXiv:2309.08275v1`), under standard Lean axioms.

## Main declarations

- **UPA steering vectors and Kronecker array response**:
  `ulaSteeringVec`, `ulaSteeringVec_def`, `ulaSteeringVec_apply`, `ulaSteeringVec_zero`,
  `norm_ulaSteeringVec_apply`, `norm_sq_ulaSteeringVec`, `upaSteeringVec`, `upaSteeringVec_def`,
  `upaSteeringVec_apply`, `upaSteeringVec_eq_kronecker`, `norm_upaSteeringVec_apply`,
  `upaSteeringVecFlat`, `upaSteeringVecFlat_def`, `upaSteeringVecFlat_apply`,
  `upaSteeringVecFlat_finProdFinEquiv`, `norm_upaSteeringVecFlat_apply`,
  `norm_sq_upaSteeringVecFlat`.
- **Path-loss and Rician multipath channel models**:
  `pathLossDirect`, `pathLossDirect_def`, `pathLossIRS`, `pathLossIRS_def`, `pathLossGain`,
  `pathLossGain_def`, `pathLossGain_pos`, `pathLossGain_nonneg`, `pathLossAmplitude`,
  `pathLossAmplitude_def`, `pathLossAmplitude_pos`, `pathLossAmplitude_nonneg`,
  `pathLossAmplitude_sq_eq_pathLossGain`, `pathLossGain_pathLossIRS_eq`,
  `pathLossAmplitude_pathLossIRS_eq`, `pathLossGain_pathLossDirect_eq`, `losChannel`,
  `losChannel_def`, `losChannel_apply`, `norm_sq_losChannel`, `nlosChannel`, `nlosChannel_def`,
  `nlosChannel_apply`, `ricianChannel`, `ricianChannel_def`, `ricianChannel_apply`,
  `rician_power_weights_sum_eq_one`, `integrable_normSq_nlosChannel`,
  `integral_normSq_nlosChannel`, `integral_normSq_ricianChannel`.
- **Random-Max Sampling (RMS) benchmark**:
  `minMeasuredPower`, `minMeasuredPower_def`, `minMeasuredPower_le`, `le_minMeasuredPower_iff`,
  `rmsIndex`, `rmsIndex_def`, `rmsIndex_spec`, `rmsReflection`, `rmsReflection_def`,
  `rmsReflection_apply`, `isP1Feasible_rmsReflection`, `minSignalPower_le_rmsReflection`,
  `minSignalPower_rmsReflection_eq_sup'`, `minSignalPower_rmsReflection_le_p1OptVal`.
- **Conditional Sample Mean (CSM) benchmark and benchmark witness**:
  `csmStratum`, `csmStratum_def`, `mem_csmStratum_iff`, `csmCondMean`, `csmCondMean_def`,
  `csmPhase`, `csmPhase_def`, `csmPhase_mem_phaseAlphabet`, `isP1Feasible_csmPhase`,
  `csmPhase_spec`, `sum_csmStratum_eq_univ`, `sum_card_csmStratum_eq`,
  `mean_minMeasuredPower_le_csmCondMean`, `minSignalPower_csmPhase_le_p1OptVal`,
  `channel_and_benchmarks_witness`.

## Source correspondence

- Section IV-A (Simulation Setup: UPA steering vectors, path-loss models, and Rician multipath
  channel model): `ulaSteeringVec`, `upaSteeringVec`, `upaSteeringVec_eq_kronecker`,
  `upaSteeringVecFlat`, `pathLossDirect`, `pathLossIRS`, `pathLossGain`, `pathLossAmplitude`,
  `losChannel`, `nlosChannel`, `ricianChannel`, `integral_normSq_nlosChannel`,
  `integral_normSq_ricianChannel`.
- Section IV-B (Benchmark Schemes: Random-Max Sampling and Conditional Sample Mean):
  `minMeasuredPower`, `rmsIndex`, `rmsReflection`, `minSignalPower_rmsReflection_le_p1OptVal`,
  `csmStratum`, `csmCondMean`, `csmPhase`, `sum_csmStratum_eq_univ`,
  `mean_minMeasuredPower_le_csmCondMean`, `minSignalPower_csmPhase_le_p1OptVal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ComplexOrder InnerProductSpace Kronecker

namespace Papers.arxiv_2309_08275

/-! ### Section IV-A: UPA Steering Vectors and Kronecker Array Response -/

section SteeringVectors

/-- Uniform linear array (ULA) steering vector $\boldsymbol{e}(\gamma, n) = [1, e^{-j\pi\gamma},
\dots, e^{-j(n-1)\pi\gamma}]^T \in \mathbb{C}^n$ for directional cosine $\gamma \in \mathbb{R}$
and $n$ elements. -/
noncomputable def ulaSteeringVec (γ : ℝ) (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun m : Fin n ↦
    Complex.exp (-((m : ℕ) : ℂ) * (γ : ℂ) * Real.pi * Complex.I)

/-- Definitional unfolding of `ulaSteeringVec`. -/
lemma ulaSteeringVec_def (γ : ℝ) (n : ℕ) :
    ulaSteeringVec γ n =
      WithLp.toLp 2 fun m : Fin n ↦
        Complex.exp (-((m : ℕ) : ℂ) * (γ : ℂ) * Real.pi * Complex.I) :=
  rfl

/-- Coordinate evaluation of `ulaSteeringVec γ n`. -/
@[simp, grind =]
lemma ulaSteeringVec_apply (γ : ℝ) (n : ℕ) (m : Fin n) :
    ulaSteeringVec γ n m = Complex.exp (-((m : ℕ) : ℂ) * (γ : ℂ) * Real.pi * Complex.I) :=
  rfl

/-- The leading coordinate ($m = 0$) of `ulaSteeringVec γ n` equals $1$ whenever $n \ne 0$. -/
lemma ulaSteeringVec_zero (γ : ℝ) (n : ℕ) [NeZero n] :
    ulaSteeringVec γ n 0 = 1 := by
  simp [ulaSteeringVec_apply]

/-- Every entry of `ulaSteeringVec γ n` has unit modulus. -/
lemma norm_ulaSteeringVec_apply (γ : ℝ) (n : ℕ) (m : Fin n) :
    ‖ulaSteeringVec γ n m‖ = 1 := by
  rw [ulaSteeringVec_apply]
  have harg : -((m : ℕ) : ℂ) * (γ : ℂ) * (Real.pi : ℂ) * Complex.I =
      ((-(m : ℝ) * γ * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- The squared Euclidean norm of `ulaSteeringVec γ n` equals $n$. -/
theorem norm_sq_ulaSteeringVec (γ : ℝ) (n : ℕ) :
    ‖ulaSteeringVec γ n‖ ^ 2 = (n : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2,
    Finset.sum_congr rfl fun m _ ↦ by rw [norm_ulaSteeringVec_apply, one_pow]]
  simp

/-- Uniform planar array (UPA) steering matrix $\boldsymbol{u}_N(\vartheta, \varphi) \in
\mathbb{C}^{N_y \times N_z}$ in the $y$-$z$ plane for azimuth $\vartheta$ and elevation
$\varphi$, formed as the Kronecker product $\boldsymbol{e}(\sin\vartheta \sin\varphi, N_y) \otimes
\boldsymbol{e}(\cos\vartheta, N_z)$. -/
noncomputable def upaSteeringVec (ϑ φ : ℝ) (Ny Nz : ℕ) : Matrix (Fin Ny) (Fin Nz) ℂ :=
  Matrix.of fun i j ↦
    ((Matrix.of fun r (_ : Fin 1) ↦ ulaSteeringVec (Real.sin ϑ * Real.sin φ) Ny r) ⊗ₖ
      (Matrix.of fun c (_ : Fin 1) ↦ ulaSteeringVec (Real.cos ϑ) Nz c)) (i, j) (0, 0)

/-- Definitional unfolding of `upaSteeringVec`. -/
lemma upaSteeringVec_def (ϑ φ : ℝ) (Ny Nz : ℕ) :
    upaSteeringVec ϑ φ Ny Nz =
      Matrix.of fun i j ↦
        ((Matrix.of fun r (_ : Fin 1) ↦ ulaSteeringVec (Real.sin ϑ * Real.sin φ) Ny r) ⊗ₖ
          (Matrix.of fun c (_ : Fin 1) ↦ ulaSteeringVec (Real.cos ϑ) Nz c)) (i, j) (0, 0) :=
  rfl

/-- Entrywise evaluation of `upaSteeringVec ϑ φ Ny Nz` as a product of ULA steering entries. -/
@[simp, grind =]
lemma upaSteeringVec_apply (ϑ φ : ℝ) (Ny Nz : ℕ) (i : Fin Ny) (j : Fin Nz) :
    upaSteeringVec ϑ φ Ny Nz i j =
      ulaSteeringVec (Real.sin ϑ * Real.sin φ) Ny i * ulaSteeringVec (Real.cos ϑ) Nz j :=
  rfl

/-- Matrix-level Kronecker product characterization of `upaSteeringVec ϑ φ Ny Nz`. -/
theorem upaSteeringVec_eq_kronecker (ϑ φ : ℝ) (Ny Nz : ℕ) :
    Matrix.of (fun (ij : Fin Ny × Fin Nz) (_ : Fin 1 × Fin 1) ↦
      upaSteeringVec ϑ φ Ny Nz ij.1 ij.2) =
      (Matrix.of fun r (_ : Fin 1) ↦ ulaSteeringVec (Real.sin ϑ * Real.sin φ) Ny r) ⊗ₖ
        (Matrix.of fun c (_ : Fin 1) ↦ ulaSteeringVec (Real.cos ϑ) Nz c) := by
  ext ⟨i, j⟩ ⟨a, b⟩
  fin_cases a
  fin_cases b
  rfl

/-- Every entry of `upaSteeringVec ϑ φ Ny Nz` has unit modulus. -/
lemma norm_upaSteeringVec_apply (ϑ φ : ℝ) (Ny Nz : ℕ) (i : Fin Ny) (j : Fin Nz) :
    ‖upaSteeringVec ϑ φ Ny Nz i j‖ = 1 := by
  rw [upaSteeringVec_apply, norm_mul, norm_ulaSteeringVec_apply, norm_ulaSteeringVec_apply, mul_one]

/-- Flattened $N_y N_z$-dimensional UPA array response vector $\boldsymbol{u}_N(\vartheta,
\varphi) \in \mathbb{C}^{N_y N_z}$ indexed via `finProdFinEquiv.symm`. -/
noncomputable def upaSteeringVecFlat (ϑ φ : ℝ) (Ny Nz : ℕ) :
    EuclideanSpace ℂ (Fin (Ny * Nz)) :=
  WithLp.toLp 2 fun k : Fin (Ny * Nz) ↦
    upaSteeringVec ϑ φ Ny Nz (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `upaSteeringVecFlat`. -/
lemma upaSteeringVecFlat_def (ϑ φ : ℝ) (Ny Nz : ℕ) :
    upaSteeringVecFlat ϑ φ Ny Nz =
      WithLp.toLp 2 fun k : Fin (Ny * Nz) ↦
        upaSteeringVec ϑ φ Ny Nz (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

/-- Coordinate evaluation of `upaSteeringVecFlat ϑ φ Ny Nz`. -/
@[simp, grind =]
lemma upaSteeringVecFlat_apply (ϑ φ : ℝ) (Ny Nz : ℕ) (k : Fin (Ny * Nz)) :
    upaSteeringVecFlat ϑ φ Ny Nz k =
      upaSteeringVec ϑ φ Ny Nz (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

/-- Evaluation of `upaSteeringVecFlat ϑ φ Ny Nz` at a product index `finProdFinEquiv (i, j)`. -/
lemma upaSteeringVecFlat_finProdFinEquiv (ϑ φ : ℝ) (Ny Nz : ℕ) (i : Fin Ny) (j : Fin Nz) :
    upaSteeringVecFlat ϑ φ Ny Nz (finProdFinEquiv (i, j)) = upaSteeringVec ϑ φ Ny Nz i j := by
  simp

/-- Every coordinate of `upaSteeringVecFlat ϑ φ Ny Nz` has unit modulus. -/
lemma norm_upaSteeringVecFlat_apply (ϑ φ : ℝ) (Ny Nz : ℕ) (k : Fin (Ny * Nz)) :
    ‖upaSteeringVecFlat ϑ φ Ny Nz k‖ = 1 :=
  norm_upaSteeringVec_apply ϑ φ Ny Nz _ _

/-- The squared Euclidean norm of `upaSteeringVecFlat ϑ φ Ny Nz` equals $N_y N_z$. -/
theorem norm_sq_upaSteeringVecFlat (ϑ φ : ℝ) (Ny Nz : ℕ) :
    ‖upaSteeringVecFlat ϑ φ Ny Nz‖ ^ 2 = (Ny * Nz : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2,
    Finset.sum_congr rfl fun k _ ↦ by rw [norm_upaSteeringVecFlat_apply, one_pow]]
  simp

end SteeringVectors

/-! ### Section IV-A: Path-Loss Models and Rician Multipath Channels -/

section PathLossAndRician

/-- Direct BS-to-user path loss in decibels: $\beta_{0,k}(d) = 33 + 37 \log_{10}(d)$ for
distance $d > 0$. -/
noncomputable def pathLossDirect (d : ℝ) : ℝ :=
  33 + 37 * Real.logb 10 d

/-- Definitional unfolding of `pathLossDirect`. -/
lemma pathLossDirect_def (d : ℝ) :
    pathLossDirect d = 33 + 37 * Real.logb 10 d :=
  rfl

/-- IRS-link (BS-to-IRS and IRS-to-user) path loss in decibels:
$\beta(d) = 30 + 20 \log_{10}(d)$ for distance $d > 0$. -/
noncomputable def pathLossIRS (d : ℝ) : ℝ :=
  30 + 20 * Real.logb 10 d

/-- Definitional unfolding of `pathLossIRS`. -/
lemma pathLossIRS_def (d : ℝ) :
    pathLossIRS d = 30 + 20 * Real.logb 10 d :=
  rfl

/-- Linear power path-loss gain $10^{-\beta / 10}$ corresponding to path loss $\beta$ in dB. -/
noncomputable def pathLossGain (β : ℝ) : ℝ :=
  (10 : ℝ) ^ (-β / 10)

/-- Definitional unfolding of `pathLossGain`. -/
lemma pathLossGain_def (β : ℝ) :
    pathLossGain β = (10 : ℝ) ^ (-β / 10) :=
  rfl

/-- Linear path-loss power gain $10^{-\beta / 10}$ is strictly positive. -/
lemma pathLossGain_pos (β : ℝ) : 0 < pathLossGain β :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Linear path-loss power gain $10^{-\beta / 10}$ is nonnegative. -/
lemma pathLossGain_nonneg (β : ℝ) : 0 ≤ pathLossGain β :=
  (pathLossGain_pos β).le

/-- Linear channel amplitude scaling $10^{-\beta / 20}$ corresponding to path loss $\beta$ in dB. -/
noncomputable def pathLossAmplitude (β : ℝ) : ℝ :=
  (10 : ℝ) ^ (-β / 20)

/-- Definitional unfolding of `pathLossAmplitude`. -/
lemma pathLossAmplitude_def (β : ℝ) :
    pathLossAmplitude β = (10 : ℝ) ^ (-β / 20) :=
  rfl

/-- Linear path-loss amplitude $10^{-\beta / 20}$ is strictly positive. -/
lemma pathLossAmplitude_pos (β : ℝ) : 0 < pathLossAmplitude β :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Linear path-loss amplitude $10^{-\beta / 20}$ is nonnegative. -/
lemma pathLossAmplitude_nonneg (β : ℝ) : 0 ≤ pathLossAmplitude β :=
  (pathLossAmplitude_pos β).le

/-- Squaring the path-loss amplitude $10^{-\beta / 20}$ recovers the path-loss power gain
$10^{-\beta / 10}$. -/
theorem pathLossAmplitude_sq_eq_pathLossGain (β : ℝ) :
    pathLossAmplitude β ^ 2 = pathLossGain β := by
  rw [pathLossAmplitude_def, pathLossGain_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
  ring_nf

/-- Closed-form power-law evaluation of the IRS-link path-loss gain $10^{-\beta(d)/10} =
10^{-3} d^{-2}$ for distance $d > 0$. -/
theorem pathLossGain_pathLossIRS_eq {d : ℝ} (hd : 0 < d) :
    pathLossGain (pathLossIRS d) = (10 : ℝ) ^ (-3 : ℝ) * d ^ (-2 : ℝ) := by
  rw [pathLossGain_def, pathLossIRS_def]
  have hexp : -(30 + 20 * Real.logb 10 d) / 10 = -3 + Real.logb 10 d * (-2 : ℝ) := by ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- Closed-form power-law evaluation of the IRS-link path-loss amplitude $10^{-\beta(d)/20} =
10^{-3/2} d^{-1}$ for distance $d > 0$. -/
theorem pathLossAmplitude_pathLossIRS_eq {d : ℝ} (hd : 0 < d) :
    pathLossAmplitude (pathLossIRS d) = (10 : ℝ) ^ (-(3 : ℝ) / 2) * d ^ (-1 : ℝ) := by
  rw [pathLossAmplitude_def, pathLossIRS_def]
  have hexp : -(30 + 20 * Real.logb 10 d) / 20 = -(3 : ℝ) / 2 + Real.logb 10 d * (-1 : ℝ) := by
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- Closed-form power-law evaluation of the direct-link path-loss gain
$10^{-\beta_{0,k}(d)/10} = 10^{-3.3} d^{-3.7}$ for distance $d > 0$. -/
theorem pathLossGain_pathLossDirect_eq {d : ℝ} (hd : 0 < d) :
    pathLossGain (pathLossDirect d) =
      (10 : ℝ) ^ (-(33 : ℝ) / 10) * d ^ (-(37 : ℝ) / 10) := by
  rw [pathLossGain_def, pathLossDirect_def]
  have hexp : -(33 + 37 * Real.logb 10 d) / 10 =
      -(33 : ℝ) / 10 + Real.logb 10 d * (-(37 : ℝ) / 10) := by
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- Line-of-sight (LoS) component $\boldsymbol{h}_{\mathrm{LoS}} = 10^{-\beta / 20}
e^{-j 2\pi d / \lambda} \boldsymbol{u}_N(\vartheta_0, \varphi_0)$ of a Rician multipath
channel. -/
noncomputable def losChannel (β d lam ϑ₀ φ₀ : ℝ) (Ny Nz : ℕ) :
    EuclideanSpace ℂ (Fin (Ny * Nz)) :=
  ((pathLossAmplitude β : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) * Complex.I)) •
    upaSteeringVecFlat ϑ₀ φ₀ Ny Nz

/-- Definitional unfolding of `losChannel`. -/
lemma losChannel_def (β d lam ϑ₀ φ₀ : ℝ) (Ny Nz : ℕ) :
    losChannel β d lam ϑ₀ φ₀ Ny Nz =
      ((pathLossAmplitude β : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) * Complex.I)) •
        upaSteeringVecFlat ϑ₀ φ₀ Ny Nz :=
  rfl

/-- Coordinate evaluation of `losChannel`. -/
@[simp, grind =]
lemma losChannel_apply (β d lam ϑ₀ φ₀ : ℝ) (Ny Nz : ℕ) (k : Fin (Ny * Nz)) :
    losChannel β d lam ϑ₀ φ₀ Ny Nz k =
      ((pathLossAmplitude β : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) * Complex.I)) *
        upaSteeringVecFlat ϑ₀ φ₀ Ny Nz k :=
  rfl

/-- Squared Euclidean norm of the LoS channel component:
$\|\boldsymbol{h}_{\mathrm{LoS}}\|^2 = 10^{-\beta / 10} N_y N_z$. -/
theorem norm_sq_losChannel (β d lam ϑ₀ φ₀ : ℝ) (Ny Nz : ℕ) :
    ‖losChannel β d lam ϑ₀ φ₀ Ny Nz‖ ^ 2 = pathLossGain β * (Ny * Nz : ℝ) := by
  rw [losChannel_def, norm_smul, mul_pow, norm_sq_upaSteeringVecFlat]
  have hphase : ‖Complex.exp (-2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) * Complex.I)‖ = 1 := by
    have harg : -2 * (Real.pi : ℂ) * (d : ℂ) / (lam : ℂ) * Complex.I =
        (((-2 * Real.pi * d / lam : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hamp : ‖(pathLossAmplitude β : ℂ)‖ = pathLossAmplitude β := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pathLossAmplitude_nonneg β)]
  rw [norm_mul, hamp, hphase, mul_one, pathLossAmplitude_sq_eq_pathLossGain]

/-- Non-line-of-sight (NLoS) multipath channel component
$\boldsymbol{h}_{\mathrm{NLoS}} = \sqrt{1/L} \sum_{l=1}^L \kappa_l
\boldsymbol{u}_N(\vartheta_l, \varphi_l)$. -/
noncomputable def nlosChannel {L : ℕ} (κ : Fin L → ℂ) (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) :
    EuclideanSpace ℂ (Fin (Ny * Nz)) :=
  (Real.sqrt (1 / (L : ℝ)) : ℂ) •
    ∑ l : Fin L, κ l • upaSteeringVecFlat (ϑ l) (φ l) Ny Nz

/-- Definitional unfolding of `nlosChannel`. -/
lemma nlosChannel_def {L : ℕ} (κ : Fin L → ℂ) (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) :
    nlosChannel κ ϑ φ Ny Nz =
      (Real.sqrt (1 / (L : ℝ)) : ℂ) •
        ∑ l : Fin L, κ l • upaSteeringVecFlat (ϑ l) (φ l) Ny Nz :=
  rfl

/-- Coordinate evaluation of `nlosChannel`. -/
@[simp, grind =]
lemma nlosChannel_apply {L : ℕ} (κ : Fin L → ℂ) (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ)
    (k : Fin (Ny * Nz)) :
    nlosChannel κ ϑ φ Ny Nz k =
      (Real.sqrt (1 / (L : ℝ)) : ℂ) *
        ∑ l : Fin L, κ l * upaSteeringVecFlat (ϑ l) (φ l) Ny Nz k := by
  rw [nlosChannel_def]
  simp [Finset.sum_apply]

/-- Rician fading multipath channel combining LoS and NLoS components with Rician factor
$\varepsilon \ge 0$:
$\boldsymbol{h} = \sqrt{\frac{\varepsilon}{1 + \varepsilon}} \boldsymbol{h}_{\mathrm{LoS}} +
\sqrt{\frac{1}{1 + \varepsilon}} \boldsymbol{h}_{\mathrm{NLoS}}$. -/
noncomputable def ricianChannel {N : ℕ} (ε : ℝ)
    (hLoS hNLoS : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (Real.sqrt (ε / (1 + ε)) : ℂ) • hLoS + (Real.sqrt (1 / (1 + ε)) : ℂ) • hNLoS

/-- Definitional unfolding of `ricianChannel`. -/
lemma ricianChannel_def {N : ℕ} (ε : ℝ) (hLoS hNLoS : EuclideanSpace ℂ (Fin N)) :
    ricianChannel ε hLoS hNLoS =
      (Real.sqrt (ε / (1 + ε)) : ℂ) • hLoS + (Real.sqrt (1 / (1 + ε)) : ℂ) • hNLoS :=
  rfl

/-- Coordinate evaluation of `ricianChannel`. -/
@[simp, grind =]
lemma ricianChannel_apply {N : ℕ} (ε : ℝ) (hLoS hNLoS : EuclideanSpace ℂ (Fin N))
    (k : Fin N) :
    ricianChannel ε hLoS hNLoS k =
      (Real.sqrt (ε / (1 + ε)) : ℂ) * hLoS k + (Real.sqrt (1 / (1 + ε)) : ℂ) * hNLoS k :=
  rfl

/-- For any Rician factor $\varepsilon \ge 0$, the squared LoS and NLoS amplitude weights sum to
$1$. -/
theorem rician_power_weights_sum_eq_one {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (ε / (1 + ε)) ^ 2 + Real.sqrt (1 / (1 + ε)) ^ 2 = 1 := by
  have h1 : 0 < 1 + ε := by linarith
  rw [Real.sq_sqrt (div_nonneg hε h1.le), Real.sq_sqrt (div_nonneg zero_le_one h1.le)]
  have hne : 1 + ε ≠ 0 := h1.ne'
  field_simp
  ring

section RicianExpectation

variable {Ω : Type*} [MeasureSpace Ω]

private lemma normSq_sum_eq_sum_mul_star {L : ℕ} (a b : Fin L → ℂ) :
    ((‖∑ l : Fin L, a l * b l‖ ^ 2 : ℝ) : ℂ) =
      ∑ l : Fin L, ∑ l' : Fin L, (b l * star (b l')) * (a l * star (a l')) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply, star_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [star_mul]
  ring

private lemma norm_sq_sum_eq_re {L : ℕ} (a b : Fin L → ℂ) :
    ‖∑ l : Fin L, a l * b l‖ ^ 2 =
      Complex.reCLM
        (∑ l : Fin L, ∑ l' : Fin L, (b l * star (b l')) * (a l * star (a l'))) := by
  have h := congr_arg Complex.re (normSq_sum_eq_sum_mul_star a b)
  rw [Complex.ofReal_re, ← Complex.reCLM_apply] at h
  exact h

private lemma integrable_mul_star_of_indep_gauss {L : ℕ} {σSq : ℝ} {κ : Fin L → Ω → ℂ}
    (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian σSq (κ l)) (l l' : Fin L) :
    Integrable (fun ω ↦ κ l ω * star (κ l' ω)) ℙ := by
  rcases eq_or_ne l l' with rfl | hne
  · have h_eq : (fun ω ↦ κ l ω * star (κ l ω)) = fun ω ↦ ((‖κ l ω‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]
    rw [h_eq]
    exact Complex.ofRealCLM.integrable_comp (h_gauss l).integrable_normSq
  · have h_ind : ProbabilityTheory.IndepFun (κ l) (fun ω ↦ star (κ l' ω)) ℙ :=
      (h_indep.indepFun hne).comp measurable_id continuous_star.measurable
    exact h_ind.integrable_mul (h_gauss l).integrable
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (h_gauss l').integrable)

private lemma integral_mul_star_of_indep_gauss {L : ℕ} {σSq : ℝ} {κ : Fin L → Ω → ℂ}
    (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian σSq (κ l)) (l l' : Fin L) :
    ∫ ω, κ l ω * star (κ l' ω) ∂ℙ = if l = l' then (σSq : ℂ) else 0 := by
  rcases eq_or_ne l l' with rfl | hne
  · simp only [↓reduceIte]
    have h_eq : (fun ω ↦ κ l ω * star (κ l ω)) =
        fun ω ↦ Complex.ofRealCLM (‖κ l ω‖ ^ 2) := by
      ext ω
      rw [Complex.ofRealCLM_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        starRingEnd_apply]
    rw [h_eq, Complex.ofRealCLM.integral_comp_comm (h_gauss l).integrable_normSq,
      (h_gauss l).integral_normSq_eq, Complex.ofRealCLM_apply]
  · simp only [hne, ↓reduceIte]
    have h_ind : ProbabilityTheory.IndepFun (κ l) (fun ω ↦ star (κ l' ω)) ℙ :=
      (h_indep.indepFun hne).comp measurable_id continuous_star.measurable
    have hm1 : AEStronglyMeasurable (κ l) ℙ := (h_gauss l).measurable.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ star (κ l' ω)) ℙ :=
      (continuous_star.measurable.comp (h_gauss l').measurable).aestronglyMeasurable
    rw [h_ind.integral_fun_mul_eq_mul_integral hm1 hm2, (h_gauss l).integral_eq_zero, zero_mul]

private lemma integrable_normSq_nlosChannel_coord {L : ℕ} {σSq : ℝ} {κ : Fin L → Ω → ℂ}
    (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian σSq (κ l))
    (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) (k : Fin (Ny * Nz)) :
    Integrable (fun ω ↦ ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz k‖ ^ 2) ℙ := by
  let u : Fin L → ℂ := fun l ↦ upaSteeringVecFlat (ϑ l) (φ l) Ny Nz k
  have h_sum_int : Integrable
      (fun ω ↦ ∑ l : Fin L, ∑ l' : Fin L, (u l * star (u l')) * (κ l ω * star (κ l' ω))) ℙ := by
    refine integrable_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun l' _ ↦ ?_
    exact (integrable_mul_star_of_indep_gauss h_indep h_gauss l l').const_mul _
  have h_re_int : Integrable (fun ω ↦ ‖∑ l : Fin L, κ l ω * u l‖ ^ 2) ℙ := by
    have h_eq : (fun ω ↦ ‖∑ l : Fin L, κ l ω * u l‖ ^ 2) = fun ω ↦
        Complex.reCLM (∑ l : Fin L, ∑ l' : Fin L,
          (u l * star (u l')) * (κ l ω * star (κ l' ω))) := by
      ext ω
      exact norm_sq_sum_eq_re (fun l ↦ κ l ω) u
    rw [h_eq]
    exact Complex.reCLM.integrable_comp h_sum_int
  have h_eq_coord : (fun ω ↦ ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz k‖ ^ 2) =
      fun ω ↦ (1 / (L : ℝ)) * ‖∑ l : Fin L, κ l ω * u l‖ ^ 2 := by
    ext ω
    rw [nlosChannel_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  rw [h_eq_coord]
  exact h_re_int.const_mul _

/-- The squared Euclidean norm of the NLoS multipath channel is integrable whenever the multipath
fading amplitudes are mutually independent circularly symmetric complex Gaussian variables. -/
theorem integrable_normSq_nlosChannel {L : ℕ} {σSq : ℝ} {κ : Fin L → Ω → ℂ}
    (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian σSq (κ l))
    (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) :
    Integrable (fun ω ↦ ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz‖ ^ 2) ℙ := by
  have h_eq : (fun ω ↦ ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz‖ ^ 2) =
      fun ω ↦ ∑ k : Fin (Ny * Nz), ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz k‖ ^ 2 := by
    ext ω
    rw [PiLp.norm_sq_eq_of_L2]
  rw [h_eq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_normSq_nlosChannel_coord h_indep h_gauss ϑ φ Ny Nz k

private lemma integral_normSq_nlosChannel_coord {L : ℕ} (hL : 0 < L) {σSq : ℝ}
    {κ : Fin L → Ω → ℂ} (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian σSq (κ l))
    (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) (k : Fin (Ny * Nz)) :
    ∫ ω, ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz k‖ ^ 2 ∂ℙ = σSq := by
  let u : Fin L → ℂ := fun l ↦ upaSteeringVecFlat (ϑ l) (φ l) Ny Nz k
  have hu_sq : ∀ l : Fin L, u l * star (u l) = 1 := fun l ↦ by
    have hnorm : ‖u l‖ ^ 2 = 1 := by
      rw [norm_upaSteeringVecFlat_apply, one_pow]
    have hc : ((‖u l‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hnorm
    rwa [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply] at hc
  have h_sum_int : ∀ l : Fin L, Integrable
      (fun ω ↦ ∑ l' : Fin L, (u l * star (u l')) * (κ l ω * star (κ l' ω))) ℙ := fun l ↦
    integrable_finsetSum Finset.univ fun l' _ ↦
      (integrable_mul_star_of_indep_gauss h_indep h_gauss l l').const_mul _
  have h_double_int : Integrable
      (fun ω ↦ ∑ l : Fin L, ∑ l' : Fin L, (u l * star (u l')) * (κ l ω * star (κ l' ω))) ℙ :=
    integrable_finsetSum Finset.univ fun l _ ↦ h_sum_int l
  have h_c_integral :
      ∫ ω, (∑ l : Fin L, ∑ l' : Fin L, (u l * star (u l')) * (κ l ω * star (κ l' ω))) ∂ℙ =
        ((L : ℝ) * σSq : ℂ) := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ h_sum_int l]
    have h_inner : ∀ l : Fin L,
        ∫ ω, (∑ l' : Fin L, (u l * star (u l')) * (κ l ω * star (κ l' ω))) ∂ℙ = (σSq : ℂ) := by
      intro l
      rw [integral_finsetSum Finset.univ fun l' _ ↦
        (integrable_mul_star_of_indep_gauss h_indep h_gauss l l').const_mul _]
      have hterm : ∀ l' : Fin L,
          ∫ ω, (u l * star (u l')) * (κ l ω * star (κ l' ω)) ∂ℙ =
            if l = l' then (σSq : ℂ) else 0 := by
        intro l'
        rw [integral_const_mul, integral_mul_star_of_indep_gauss h_indep h_gauss l l']
        split_ifs with hll'
        · subst hll'
          rw [hu_sq l, one_mul]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl fun l' _ ↦ hterm l',
        Finset.sum_ite_eq Finset.univ l (fun _ ↦ (σSq : ℂ))]
      simp
    rw [Finset.sum_congr rfl fun l _ ↦ h_inner l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  have h_eq_coord : (fun ω ↦ ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz k‖ ^ 2) =
      fun ω ↦ (1 / (L : ℝ)) * Complex.reCLM (∑ l : Fin L, ∑ l' : Fin L,
        (u l * star (u l')) * (κ l ω * star (κ l' ω))) := by
    ext ω
    rw [nlosChannel_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      norm_sq_sum_eq_re (fun l ↦ κ l ω) u]
  rw [h_eq_coord, integral_const_mul, Complex.reCLM.integral_comp_comm h_double_int, h_c_integral]
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp

/-- Expected squared Euclidean norm of the NLoS multipath channel:
$\mathbb{E}[\|\boldsymbol{h}_{\mathrm{NLoS}}\|^2] = 10^{-\beta / 10} N_y N_z$. -/
theorem integral_normSq_nlosChannel {L : ℕ} (hL : 0 < L) (β : ℝ)
    {κ : Fin L → Ω → ℂ} (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian (pathLossGain β) (κ l))
    (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) :
    ∫ ω, ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz‖ ^ 2 ∂ℙ =
      pathLossGain β * (Ny * Nz : ℝ) := by
  have h_eq : (fun ω ↦ ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz‖ ^ 2) =
      fun ω ↦ ∑ k : Fin (Ny * Nz), ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz k‖ ^ 2 := by
    ext ω
    rw [PiLp.norm_sq_eq_of_L2]
  rw [h_eq, integral_finsetSum Finset.univ fun k _ ↦
    integrable_normSq_nlosChannel_coord h_indep h_gauss ϑ φ Ny Nz k]
  rw [Finset.sum_congr rfl fun k _ ↦
    integral_normSq_nlosChannel_coord hL h_indep h_gauss ϑ φ Ny Nz k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    mul_comm]

/-- Expected squared Euclidean norm of the Rician multipath channel:
$\mathbb{E}[\|\boldsymbol{h}\|^2] = 10^{-\beta / 10} N_y N_z$ for any Rician factor
$\varepsilon \ge 0$. -/
theorem integral_normSq_ricianChannel [IsProbabilityMeasure (ℙ : Measure Ω)]
    {L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 ≤ ε)
    (β d lam ϑ₀ φ₀ : ℝ) {κ : Fin L → Ω → ℂ} (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin L, IsCircularComplexGaussian (pathLossGain β) (κ l))
    (ϑ φ : Fin L → ℝ) (Ny Nz : ℕ) :
    ∫ ω, ‖ricianChannel ε (losChannel β d lam ϑ₀ φ₀ Ny Nz)
        (nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz)‖ ^ 2 ∂ℙ =
      pathLossGain β * (Ny * Nz : ℝ) := by
  let hLoS := losChannel β d lam ϑ₀ φ₀ Ny Nz
  let c1 : ℝ := Real.sqrt (ε / (1 + ε))
  let c2 : ℝ := Real.sqrt (1 / (1 + ε))
  let x : EuclideanSpace ℂ (Fin (Ny * Nz)) := (c1 : ℂ) • hLoS
  let y : Ω → EuclideanSpace ℂ (Fin (Ny * Nz)) :=
    fun ω ↦ (c2 : ℂ) • nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz
  have h_norm_sq : (fun ω ↦ ‖ricianChannel ε hLoS (nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz)‖ ^ 2) =
      fun ω ↦ (‖x‖ ^ 2 + 2 * (⟪x, y ω⟫_ℂ).re) + ‖y ω‖ ^ 2 := by
    ext ω
    rw [ricianChannel_def]
    change ‖x + y ω‖ ^ 2 = (‖x‖ ^ 2 + 2 * (⟪x, y ω⟫_ℂ).re) + ‖y ω‖ ^ 2
    rw [norm_add_sq_real]
    have hre : ⟪x, y ω⟫_ℝ = (⟪x, y ω⟫_ℂ).re := by
      simp [PiLp.inner_apply, RCLike.inner_apply]
    rw [hre]
  have h_inner_eq : (fun ω ↦ ⟪x, y ω⟫_ℂ) = fun ω ↦ ∑ l : Fin L,
      (∑ k : Fin (Ny * Nz), (c2 : ℂ) * (Real.sqrt (1 / (L : ℝ)) : ℂ) *
        upaSteeringVecFlat (ϑ l) (φ l) Ny Nz k * star (x k)) * κ l ω := by
    ext ω
    rw [PiLp.inner_apply]
    simp only [y, PiLp.smul_apply, smul_eq_mul, nlosChannel_apply, RCLike.inner_apply,
      starRingEnd_apply]
    have h_swap :
        (∑ k : Fin (Ny * Nz),
          ((c2 : ℂ) * ((Real.sqrt (1 / (L : ℝ)) : ℂ) *
            ∑ l : Fin L, κ l ω * upaSteeringVecFlat (ϑ l) (φ l) Ny Nz k)) * star (x k)) =
          ∑ k : Fin (Ny * Nz), ∑ l : Fin L,
            ((c2 : ℂ) * (Real.sqrt (1 / (L : ℝ)) : ℂ) *
              upaSteeringVecFlat (ϑ l) (φ l) Ny Nz k * star (x k)) * κ l ω := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [h_swap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul]
  have h_inner_int : Integrable (fun ω ↦ ⟪x, y ω⟫_ℂ) ℙ := by
    rw [h_inner_eq]
    exact integrable_finsetSum Finset.univ fun l _ ↦ (h_gauss l).integrable.const_mul _
  have h_cross_int : Integrable (fun ω ↦ 2 * (⟪x, y ω⟫_ℂ).re) ℙ :=
    (Complex.reCLM.integrable_comp h_inner_int).const_mul 2
  have h_cross_integral : ∫ ω, 2 * (⟪x, y ω⟫_ℂ).re ∂ℙ = 0 := by
    have h_c_zero : ∫ ω, ⟪x, y ω⟫_ℂ ∂ℙ = 0 := by
      rw [h_inner_eq, integral_finsetSum Finset.univ fun l _ ↦ (h_gauss l).integrable.const_mul _]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_const_mul, (h_gauss l).integral_eq_zero, mul_zero]
    rw [integral_const_mul]
    change 2 * ∫ ω, Complex.reCLM ⟪x, y ω⟫_ℂ ∂ℙ = 0
    rw [Complex.reCLM.integral_comp_comm h_inner_int, h_c_zero, map_zero, mul_zero]
  have h_y_eq : (fun ω ↦ ‖y ω‖ ^ 2) =
      fun ω ↦ c2 ^ 2 * ‖nlosChannel (fun l ↦ κ l ω) ϑ φ Ny Nz‖ ^ 2 := by
    ext ω
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h_y_int : Integrable (fun ω ↦ ‖y ω‖ ^ 2) ℙ := by
    rw [h_y_eq]
    exact (integrable_normSq_nlosChannel h_indep h_gauss ϑ φ Ny Nz).const_mul _
  have h_y_integral : ∫ ω, ‖y ω‖ ^ 2 ∂ℙ = c2 ^ 2 * (pathLossGain β * (Ny * Nz : ℝ)) := by
    rw [h_y_eq, integral_const_mul,
      integral_normSq_nlosChannel hL β h_indep h_gauss ϑ φ Ny Nz]
  have h_x_norm : ‖x‖ ^ 2 = c1 ^ 2 * (pathLossGain β * (Ny * Nz : ℝ)) := by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_sq_losChannel]
  have h_add1 : Integrable (fun ω ↦ ‖x‖ ^ 2 + 2 * (⟪x, y ω⟫_ℂ).re) ℙ :=
    (integrable_const _).add h_cross_int
  rw [h_norm_sq, integral_add h_add1 h_y_int,
    integral_add (integrable_const _) h_cross_int, integral_const, smul_eq_mul, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul, h_cross_integral, add_zero, h_x_norm, h_y_integral,
    ← add_mul]
  have hweights : c1 ^ 2 + c2 ^ 2 = 1 := rician_power_weights_sum_eq_one hε
  rw [hweights, one_mul]

end RicianExpectation

end PathLossAndRician

/-! ### Section IV-B: Benchmark Reflection Schemes (RMS and CSM) -/

section BenchmarkSchemes

/-- Minimum measured received signal power $\min_{k \in \mathcal{K}} \bar{p}_k(\boldsymbol{v})$
across all $K$ users for a single IRS reflection measurement vector. -/
noncomputable def minMeasuredPower {K : ℕ} [NeZero K] (meas : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty meas

/-- Definitional unfolding of `minMeasuredPower`. -/
lemma minMeasuredPower_def {K : ℕ} [NeZero K] (meas : Fin K → ℝ) :
    minMeasuredPower meas = Finset.univ.inf' Finset.univ_nonempty meas :=
  rfl

/-- Each user's measured power is bounded below by `minMeasuredPower meas`. -/
lemma minMeasuredPower_le {K : ℕ} [NeZero K] (meas : Fin K → ℝ) (k : Fin K) :
    minMeasuredPower meas ≤ meas k :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Universal lower-bound characterization of `minMeasuredPower`. -/
lemma le_minMeasuredPower_iff {K : ℕ} [NeZero K] (meas : Fin K → ℝ) {r : ℝ} :
    r ≤ minMeasuredPower meas ↔ ∀ k : Fin K, r ≤ meas k := by
  rw [minMeasuredPower_def, Finset.le_inf'_iff]
  simp

/-- Random-Max Sampling (RMS) index $m^\star = \arg\max_{m \in \mathcal{M}} \min_{k \in
\mathcal{K}} \bar{p}_k(\boldsymbol{v}_m)$ selecting the reflection set maximizing the minimum
measured user power. -/
noncomputable def rmsIndex {M K : ℕ} [NeZero M] [NeZero K]
    (meas : Fin M → Fin K → ℝ) : Fin M :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin M))
    (fun m ↦ minMeasuredPower (meas m)) Finset.univ_nonempty).choose

/-- Definitional unfolding of `rmsIndex`. -/
lemma rmsIndex_def {M K : ℕ} [NeZero M] [NeZero K] (meas : Fin M → Fin K → ℝ) :
    rmsIndex meas =
      (Finset.exists_max_image (Finset.univ : Finset (Fin M))
        (fun m ↦ minMeasuredPower (meas m)) Finset.univ_nonempty).choose :=
  rfl

/-- Optimality of `rmsIndex meas`: for every sample index $m$, the minimum measured power at $m$
is at most that at `rmsIndex meas`. -/
theorem rmsIndex_spec {M K : ℕ} [NeZero M] [NeZero K]
    (meas : Fin M → Fin K → ℝ) (m : Fin M) :
    minMeasuredPower (meas m) ≤ minMeasuredPower (meas (rmsIndex meas)) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin M))
    (fun j ↦ minMeasuredPower (meas j)) Finset.univ_nonempty).choose_spec.2 m
    (Finset.mem_univ m)

/-- Random-Max Sampling (RMS) IRS phase configuration $\boldsymbol{\theta}^{\mathrm{RMS}} =
\boldsymbol{\theta}_{m^\star}$. -/
noncomputable def rmsReflection {M N K : ℕ} [NeZero M] [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) : Fin N → ℝ :=
  θs (rmsIndex meas)

/-- Definitional unfolding of `rmsReflection`. -/
lemma rmsReflection_def {M N K : ℕ} [NeZero M] [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) :
    rmsReflection θs meas = θs (rmsIndex meas) :=
  rfl

/-- Coordinate evaluation of `rmsReflection θs meas`. -/
@[simp, grind =]
lemma rmsReflection_apply {M N K : ℕ} [NeZero M] [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (i : Fin N) :
    rmsReflection θs meas i = θs (rmsIndex meas) i :=
  rfl

/-- The RMS reflection configuration is feasible whenever every sampled reflection configuration is
feasible. -/
theorem isP1Feasible_rmsReflection {M N K : ℕ} [NeZero M] [NeZero K] {α : ℕ}
    {θs : Fin M → Fin N → ℝ} (hθ : ∀ m : Fin M, IsP1Feasible α (θs m))
    (meas : Fin M → Fin K → ℝ) :
    IsP1Feasible α (rmsReflection θs meas) :=
  hθ (rmsIndex meas)

/-- In the noiseless measurement regime, the RMS reflection achieves at least the minimum signal
power of every sampled reflection configuration. -/
theorem minSignalPower_le_rmsReflection {M N K : ℕ} [NeZero M] [NeZero K]
    (net : IrsMulticastNetwork K N) (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → Fin K → ℝ)
    (hmeas : ∀ m : Fin M, ∀ k : Fin K,
      meas m k = signalPower (stackedChannel net k) (extReflectionVec (θs m)))
    (m : Fin M) :
    minSignalPower net (θs m) ≤ minSignalPower net (rmsReflection θs meas) := by
  have h_eq : ∀ j : Fin M, minSignalPower net (θs j) = minMeasuredPower (meas j) := by
    intro j
    rw [minSignalPower_def, minMeasuredPower_def]
    congr 1
    ext k
    exact (hmeas j k).symm
  rw [rmsReflection_def, h_eq m, h_eq (rmsIndex meas)]
  exact rmsIndex_spec meas m

/-- In the noiseless measurement regime, the minimum signal power achieved by RMS equals the
maximum over all $M$ sampled reflection configurations. -/
theorem minSignalPower_rmsReflection_eq_sup' {M N K : ℕ} [NeZero M] [NeZero K]
    (net : IrsMulticastNetwork K N) (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → Fin K → ℝ)
    (hmeas : ∀ m : Fin M, ∀ k : Fin K,
      meas m k = signalPower (stackedChannel net k) (extReflectionVec (θs m))) :
    minSignalPower net (rmsReflection θs meas) =
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ minSignalPower net (θs m) := by
  refine le_antisymm ?_ ?_
  · rw [rmsReflection_def]
    exact Finset.le_sup' (fun m : Fin M ↦ minSignalPower net (θs m))
      (Finset.mem_univ (rmsIndex meas))
  · rw [Finset.sup'_le_iff]
    intro m _
    exact minSignalPower_le_rmsReflection net θs meas hmeas m

/-- **Noiseless RMS Upper-Bound Theorem**: when user power measurements equal exact noiseless
signal powers and every sampled configuration is feasible, the RMS reflection achieves minimum
signal power at most the global discrete optimum `p1OptVal net α`. -/
theorem minSignalPower_rmsReflection_le_p1OptVal {M N K : ℕ} [NeZero M] [NeZero K]
    (net : IrsMulticastNetwork K N) {α : ℕ} (θs : Fin M → Fin N → ℝ)
    (hθ : ∀ m : Fin M, IsP1Feasible α (θs m)) (meas : Fin M → Fin K → ℝ)
    (hmeas : ∀ m : Fin M, ∀ k : Fin K,
      meas m k = signalPower (stackedChannel net k) (extReflectionVec (θs m))) :
    minSignalPower net (rmsReflection θs meas) ≤ p1OptVal net α := by
  rw [minSignalPower_rmsReflection_eq_sup' net θs meas hmeas, Finset.sup'_le_iff]
  intro m _
  exact le_p1OptVal_of_isP1Feasible net (hθ m)

/-- Conditional Sample Mean (CSM) stratum $\mathcal{A}_i(\psi) = \{m \in \mathcal{M} \mid
\theta_{m,i} = \psi\}$ of training reflection indices whose $i$-th phase shift equals $\psi$. -/
noncomputable def csmStratum {M N : ℕ} (θs : Fin M → Fin N → ℝ) (i : Fin N) (ψ : ℝ) :
    Finset (Fin M) :=
  Finset.univ.filter fun m : Fin M ↦ θs m i = ψ

/-- Definitional unfolding of `csmStratum`. -/
lemma csmStratum_def {M N : ℕ} (θs : Fin M → Fin N → ℝ) (i : Fin N) (ψ : ℝ) :
    csmStratum θs i ψ = Finset.univ.filter fun m : Fin M ↦ θs m i = ψ :=
  rfl

/-- Membership characterization for `csmStratum θs i ψ`. -/
@[simp, grind =]
lemma mem_csmStratum_iff {M N : ℕ} (θs : Fin M → Fin N → ℝ) (i : Fin N) (ψ : ℝ) (m : Fin M) :
    m ∈ csmStratum θs i ψ ↔ θs m i = ψ := by
  simp [csmStratum_def]

/-- Conditional Sample Mean (CSM) $\mathbb{E}[p \mid \theta_i = \psi] =
\frac{1}{|\mathcal{A}_i(\psi)|} \sum_{m \in \mathcal{A}_i(\psi)} \min_{k \in \mathcal{K}}
\bar{p}_k(\boldsymbol{v}_m)$. -/
noncomputable def csmCondMean {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (i : Fin N) (ψ : ℝ) : ℝ :=
  (∑ m ∈ csmStratum θs i ψ, minMeasuredPower (meas m)) / ((csmStratum θs i ψ).card : ℝ)

/-- Definitional unfolding of `csmCondMean`. -/
lemma csmCondMean_def {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (i : Fin N) (ψ : ℝ) :
    csmCondMean θs meas i ψ =
      (∑ m ∈ csmStratum θs i ψ, minMeasuredPower (meas m)) / ((csmStratum θs i ψ).card : ℝ) :=
  rfl

/-- Conditional Sample Mean (CSM) phase choice $\theta_i^{\mathrm{CSM}} = \arg\max_{\psi \in
\Phi_\alpha} \mathbb{E}[p \mid \theta_i = \psi]$ for each reflecting element
$i \in \mathrm{Fin}\,N$. -/
noncomputable def csmPhase {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (α : ℕ) (i : Fin N) : ℝ :=
  (Finset.exists_max_image (phaseAlphabet α)
    (fun ψ ↦ csmCondMean θs meas i ψ) (phaseAlphabet_nonempty α)).choose

/-- Definitional unfolding of `csmPhase`. -/
lemma csmPhase_def {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (α : ℕ) (i : Fin N) :
    csmPhase θs meas α i =
      (Finset.exists_max_image (phaseAlphabet α)
        (fun ψ ↦ csmCondMean θs meas i ψ) (phaseAlphabet_nonempty α)).choose :=
  rfl

/-- For every element $i \in \mathrm{Fin}\,N$, `csmPhase θs meas α i` belongs to $\Phi_\alpha$. -/
lemma csmPhase_mem_phaseAlphabet {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (α : ℕ) (i : Fin N) :
    csmPhase θs meas α i ∈ phaseAlphabet α :=
  (Finset.exists_max_image (phaseAlphabet α)
    (fun ψ ↦ csmCondMean θs meas i ψ) (phaseAlphabet_nonempty α)).choose_spec.1

/-- The CSM phase vector `csmPhase θs meas α` is always feasible for the discrete phase
quantization constraint. -/
theorem isP1Feasible_csmPhase {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (α : ℕ) :
    IsP1Feasible α (csmPhase θs meas α) :=
  fun i ↦ csmPhase_mem_phaseAlphabet θs meas α i

/-- Optimality of `csmPhase θs meas α i`: for every discrete phase $\psi \in \Phi_\alpha$,
the conditional sample mean at $\psi$ is at most that at `csmPhase θs meas α i`. -/
theorem csmPhase_spec {M N K : ℕ} [NeZero K]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → Fin K → ℝ) (α : ℕ) (i : Fin N)
    {ψ : ℝ} (hψ : ψ ∈ phaseAlphabet α) :
    csmCondMean θs meas i ψ ≤ csmCondMean θs meas i (csmPhase θs meas α i) :=
  (Finset.exists_max_image (phaseAlphabet α)
    (fun x ↦ csmCondMean θs meas i x) (phaseAlphabet_nonempty α)).choose_spec.2 ψ hψ

/-- Partition identity over $\Phi_\alpha$: when every sampled reflection vector is feasible,
summing any function over all strata $\mathcal{A}_i(\psi)$ ($\psi \in \Phi_\alpha$) equals the
total sum over $\mathrm{Fin}\,M$. -/
theorem sum_csmStratum_eq_univ {M N : ℕ} {α : ℕ} (θs : Fin M → Fin N → ℝ)
    (hθ : ∀ m : Fin M, IsP1Feasible α (θs m)) (i : Fin N) (f : Fin M → ℝ) :
    ∑ ψ ∈ phaseAlphabet α, ∑ m ∈ csmStratum θs i ψ, f m = ∑ m : Fin M, f m := by
  simpa [csmStratum_def] using
    Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
      (t := phaseAlphabet α) (g := fun m ↦ θs m i) (fun m _ ↦ hθ m i) f

/-- Cardinality partition identity over $\Phi_\alpha$: when every sampled reflection vector is
feasible, the cardinalities of the strata $\mathcal{A}_i(\psi)$ ($\psi \in \Phi_\alpha$) sum to
$M$. -/
theorem sum_card_csmStratum_eq {M N : ℕ} {α : ℕ} (θs : Fin M → Fin N → ℝ)
    (hθ : ∀ m : Fin M, IsP1Feasible α (θs m)) (i : Fin N) :
    ∑ ψ ∈ phaseAlphabet α, (csmStratum θs i ψ).card = M := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
    (t := phaseAlphabet α) (g := fun m ↦ θs m i) (fun m _ ↦ hθ m i) (fun _ ↦ (1 : ℕ))
  simpa [csmStratum_def] using h

/-- Sample-mean inequality for CSM: for $M > 0$, when all sampled configurations are feasible and
every stratum $\mathcal{A}_i(\psi)$ ($\psi \in \Phi_\alpha$) is nonempty, the overall sample mean
of minimum measured user powers is bounded above by the maximum conditional sample mean
$\mathbb{E}[p \mid \theta_i = \theta_i^{\mathrm{CSM}}]$. -/
theorem mean_minMeasuredPower_le_csmCondMean {M N K : ℕ} [NeZero M] [NeZero K]
    {α : ℕ} (θs : Fin M → Fin N → ℝ) (hθ : ∀ m : Fin M, IsP1Feasible α (θs m))
    (meas : Fin M → Fin K → ℝ) (i : Fin N)
    (hne : ∀ ψ ∈ phaseAlphabet α, (csmStratum θs i ψ).Nonempty) :
    (∑ m : Fin M, minMeasuredPower (meas m)) / (M : ℝ) ≤
      csmCondMean θs meas i (csmPhase θs meas α i) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [div_le_iff₀ hM_pos]
  let μStar : ℝ := csmCondMean θs meas i (csmPhase θs meas α i)
  calc
    ∑ m : Fin M, minMeasuredPower (meas m)
      = ∑ ψ ∈ phaseAlphabet α, ∑ m ∈ csmStratum θs i ψ, minMeasuredPower (meas m) :=
        (sum_csmStratum_eq_univ θs hθ i fun m ↦ minMeasuredPower (meas m)).symm
    _ ≤ ∑ ψ ∈ phaseAlphabet α, μStar * ((csmStratum θs i ψ).card : ℝ) := by
        refine Finset.sum_le_sum fun ψ hψ ↦ ?_
        have hcard_pos : (0 : ℝ) < ((csmStratum θs i ψ).card : ℝ) :=
          Nat.cast_pos.mpr (hne ψ hψ).card_pos
        rw [← div_le_iff₀ hcard_pos, ← csmCondMean_def]
        exact csmPhase_spec θs meas α i hψ
    _ = μStar * ∑ ψ ∈ phaseAlphabet α, ((csmStratum θs i ψ).card : ℝ) := by
        rw [← Finset.mul_sum]
    _ = μStar * (M : ℝ) := by
        have hcard : (∑ ψ ∈ phaseAlphabet α, ((csmStratum θs i ψ).card : ℝ)) = (M : ℝ) := by
          exact_mod_cast sum_card_csmStratum_eq θs hθ i
        rw [hcard]

/-- **CSM Upper-Bound Theorem**: for any network and any measurement matrix, the CSM phase
configuration achieves minimum signal power at most the global discrete optimum `p1OptVal net α`.
-/
theorem minSignalPower_csmPhase_le_p1OptVal {M N K : ℕ} [NeZero K]
    (net : IrsMulticastNetwork K N) (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → Fin K → ℝ) (α : ℕ) :
    minSignalPower net (csmPhase θs meas α) ≤ p1OptVal net α :=
  le_p1OptVal_of_isP1Feasible net (isP1Feasible_csmPhase θs meas α)

end BenchmarkSchemes

section BenchmarkWitness

/-- Non-degenerate benchmark witness verifying joint satisfiability of the Rician multipath channel
expectation identity and the RMS/CSM benchmark upper-bound and sample-mean hypotheses. -/
theorem channel_and_benchmarks_witness :
    (∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
        (κ : Fin 2 → Ω → ℂ),
        ProbabilityTheory.iIndepFun κ ℙ ∧
        (∀ l : Fin 2, IsCircularComplexGaussian (pathLossGain (pathLossIRS 10)) (κ l)) ∧
        ∫ ω, ‖ricianChannel 1 (losChannel (pathLossIRS 10) 10 0.1 0 (Real.pi / 2) 2 2)
            (nlosChannel (fun l ↦ κ l ω) ![0, Real.pi / 2] ![Real.pi / 2, Real.pi / 4] 2 2)‖ ^ 2
          ∂ℙ = 4 * (10 : ℝ) ^ (-5 : ℝ)) ∧
    (∃ (θs : Fin 2 → Fin 2 → ℝ) (meas : Fin 2 → Fin 2 → ℝ),
        (∀ m : Fin 2, IsP1Feasible 1 (θs m)) ∧
        (∀ m k : Fin 2,
          meas m k = signalPower (stackedChannel benchmarkNetwork k) (extReflectionVec (θs m))) ∧
        (∀ i : Fin 2, ∀ ψ ∈ phaseAlphabet 1, (csmStratum θs i ψ).Nonempty) ∧
        minSignalPower benchmarkNetwork (rmsReflection θs meas) ≤ p1OptVal benchmarkNetwork 1 ∧
        minSignalPower benchmarkNetwork (csmPhase θs meas 1) ≤ p1OptVal benchmarkNetwork 1 ∧
        ∀ i : Fin 2, (∑ m : Fin 2, minMeasuredPower (meas m)) / (2 : ℝ) ≤
          csmCondMean θs meas i (csmPhase θs meas 1 i)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, instMS, instPM, κ, h_indep, h_gauss⟩ :=
      exists_iIndepFun_isCircularComplexGaussian 2 (pathLossGain_nonneg (pathLossIRS 10))
    refine ⟨Ω, instMS, instPM, κ, h_indep, h_gauss, ?_⟩
    rw [integral_normSq_ricianChannel (by decide : 0 < 2) zero_le_one (pathLossIRS 10) 10 0.1
      0 (Real.pi / 2) h_indep h_gauss ![0, Real.pi / 2] ![Real.pi / 2, Real.pi / 4] 2 2,
      pathLossGain_pathLossIRS_eq (by norm_num : (0 : ℝ) < 10)]
    norm_num
  · let θs : Fin 2 → Fin 2 → ℝ := ![ ![2 * Real.pi, Real.pi], ![Real.pi, 2 * Real.pi] ]
    let meas : Fin 2 → Fin 2 → ℝ :=
      fun m k ↦ signalPower (stackedChannel benchmarkNetwork k) (extReflectionVec (θs m))
    have hfeas : ∀ m : Fin 2, IsP1Feasible 1 (θs m) := by
      intro m i
      fin_cases m <;> fin_cases i <;> simp [θs, phaseAlphabet_one_eq]
    have hne : ∀ i : Fin 2, ∀ ψ ∈ phaseAlphabet 1, (csmStratum θs i ψ).Nonempty := by
      intro i ψ hψ
      rw [phaseAlphabet_one_eq, Finset.mem_insert, Finset.mem_singleton] at hψ
      fin_cases i
      · rcases hψ with rfl | rfl
        · exact ⟨1, (mem_csmStratum_iff θs 0 Real.pi 1).mpr rfl⟩
        · exact ⟨0, (mem_csmStratum_iff θs 0 (2 * Real.pi) 0).mpr rfl⟩
      · rcases hψ with rfl | rfl
        · exact ⟨0, (mem_csmStratum_iff θs 1 Real.pi 0).mpr rfl⟩
        · exact ⟨1, (mem_csmStratum_iff θs 1 (2 * Real.pi) 1).mpr rfl⟩
    exact ⟨θs, meas, hfeas, fun _ _ ↦ rfl, hne,
      minSignalPower_rmsReflection_le_p1OptVal benchmarkNetwork θs hfeas meas fun _ _ ↦ rfl,
      minSignalPower_csmPhase_le_p1OptVal benchmarkNetwork θs meas 1,
      fun i ↦ mean_minMeasuredPower_le_csmCondMean θs hfeas meas i (hne i)⟩

end BenchmarkWitness

end Papers.arxiv_2309_08275
