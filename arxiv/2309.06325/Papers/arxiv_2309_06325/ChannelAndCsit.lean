module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v1),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2309_06325.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# STIN Network Geometry, Multi-Path UPA Channels, and LMMSE CSIT (`arXiv:2309.06325v1`)

Mathematical properties of the satellite-terrestrial integrated network (STIN) user counts,
physical link-budget parameters, Doppler/delay compensation and multi-path line-of-sight (LoS)
channel collapse, uniform planar array (UPA) steering vectors and Kronecker-factored outer
products, Rician and Rayleigh fading laws and Bochner spatial covariance integrals, and linear
minimum mean-square error (LMMSE) uplink-pilot channel estimation error covariances under
standard Lean axioms.

## Main declarations

- **Network counts & Z-channel specialization**: `interferedTerUsers_card_le`,
  `satCoverageUsers_le_totalUsers`, `satCoverageUsers_eq_totalUsers_iff`,
  `satCoverageUsers_zChannel`, `upaAntennas_card`
- **Link budget, Doppler, delay spread & LoS collapse**: `wavelength_pos`, `noiseVariance_pos`,
  `satPathGain_pos`, `bsPathGain_pos`, `noiseOverPilotEnergy_pos`,
  `doppler_compensation_cancel`, `delaySpread_nonneg`, `multipath_los_collapse`
- **UPA steering vectors & Kronecker covariance**: `norm_upaHorizSteering_apply`,
  `norm_upaVertSteering_apply`, `norm_upaSteeringVec_apply`, `normSqVec_upaHorizSteering`,
  `normSqVec_upaVertSteering`, `normSqVec_upaSteeringVec`, `sum_normSq_upaSteeringVec`,
  `posSemidef_upaSteeringCov`, `isHermitian_upaSteeringCov`, `trace_upaSteeringCov`,
  `upaSteeringCov_eq_kronecker`
- **Rician & Rayleigh fading laws and spatial covariances**:
  `isProbabilityMeasure_ricianGainMeasure`, `integral_eval_ricianGainMeasure`,
  `integral_variance_ricianGainMeasure`, `integral_normSq_ricianGainMeasure`,
  `integral_mul_conj_ricianGainMeasure`, `ricianGainMeasure_zero_eq_rayleigh`,
  `tendsto_variance_ricianGainMeasure_atTop`, `tendsto_ricianGainMeasure_los_atTop`,
  `satChannel_secondMoment_eq`, `posSemidef_satSpatialCov`, `trace_satSpatialCov`,
  `isProbabilityMeasure_rayleighPathMeasure`, `integral_eval_rayleighPathMeasure`,
  `bsChannel_secondMoment_eq`, `posSemidef_bsSpatialCov`, `trace_bsSpatialCov`
- **LMMSE pilot estimator, Woodbury & iCSI/sCSI limits**: `linearPilotMseCov`,
  `lmmsePilotFilter`, `posDef_cov_add_smul_one`, `lmmsePilotFilter_orthogonality`,
  `linearPilotMseCov_lmmsePilotFilter`, `linearPilotMseCov_sub_lmmseErrorCov`,
  `posSemidef_linearPilotMseCov_sub_lmmseErrorCov`, `lmmse_pilot_error_cov_eq`,
  `lmmseErrorCov_eq_smul_mul_inv`, `lmmseErrorCov_eq_smul_inv_mul`,
  `lmmseErrorCov_eq_inv_add_inv`, `isHermitian_lmmseErrorCov`, `posSemidef_lmmseErrorCov`,
  `posSemidef_sub_lmmseErrorCov`, `tendsto_lmmseErrorCov_iCSI`, `tendsto_lmmseErrorCov_sCSI`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v1`):
- Section II-A (lines 218–230): network user sets, satellite coverage count `K^{sat}`, Z-channel
  specialization (`K_s = K_t = 1`, `K_t^{int} = K_t`), and UPA dimensions `M = M₁ M₂`, `N = N₁ N₂`.
- Section II-B.1 & II-B.2, Eqs. (1)–(9) (lines 236–305): multi-path LoS collapse after Doppler
  and delay compensation, UPA steering vectors, Rician (`κ_s = 0` Rayleigh and `κ_s → ∞` LoS
  regimes) and Rayleigh NLoS spatial covariances.
- Section II-B.3, Eqs. (10)–(13) (lines 308–334): TDD uplink pilot LMMSE error covariances
  `Ψ_u^{sat}`, `Φ_k^{sat}`, `Φ_k^{bs}` and iCSI (`τ p^{pi} → ∞`) / sCSI (`τ p^{pi} → 0`) limits.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix MeasureTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius Topology

/-! ### 1. Network Geometry and Z-Channel Specialization (Section II-A, lines 218–230) -/

/-- The number of interfered terrestrial users is at most the total number of terrestrial users. -/
theorem interferedTerUsers_card_le {K_t : ℕ} (K_t_int : Finset (Fin K_t)) :
    K_t_int.card ≤ K_t := by
  simpa using K_t_int.card_le_univ

/-- The number of users inside the satellite coverage area is bounded above by the total number
of network users. -/
theorem satCoverageUsers_le_totalUsers {K_t : ℕ} (K_t_int : Finset (Fin K_t)) (K_s : ℕ) :
    satCoverageUsers K_t_int K_s ≤ totalUsers K_s K_t := by
  rw [satCoverageUsers_def, totalUsers_def, add_comm]
  exact Nat.add_le_add_left (interferedTerUsers_card_le K_t_int) K_s

/-- The satellite coverage user count equals the total network user count if and only if every
terrestrial user experiences satellite interference. -/
theorem satCoverageUsers_eq_totalUsers_iff {K_t : ℕ} (K_t_int : Finset (Fin K_t)) (K_s : ℕ) :
    satCoverageUsers K_t_int K_s = totalUsers K_s K_t ↔ K_t_int = Finset.univ := by
  rw [satCoverageUsers_def, totalUsers_def, add_comm K_s K_t, Nat.add_right_cancel_iff]
  calc
    K_t_int.card = K_t ↔ K_t_int.card = (Finset.univ : Finset (Fin K_t)).card := by simp
    _ ↔ K_t_int = Finset.univ := Finset.card_eq_iff_eq_univ K_t_int

/-- Under the single-SU, single-interfered-TU Z-channel specialization, both the satellite
coverage user count and the total user count equal `2`. -/
theorem satCoverageUsers_zChannel (K_t_int : Finset (Fin 1)) (h : K_t_int = Finset.univ) :
    satCoverageUsers K_t_int 1 = 2 ∧ totalUsers 1 1 = 2 := by
  subst h
  simp

/-- A uniform planar array with `n₁` horizontal and `n₂` vertical elements has `n₁ * n₂` total
antenna elements. -/
theorem upaAntennas_card (n₁ n₂ : ℕ) : Fintype.card (Fin n₁ × Fin n₂) = n₁ * n₂ := by
  simp

/-! ### 2. Link Budget Positivity and Doppler/Delay/LoS Collapse (Section II-B, lines 237–285) -/

/-- Carrier wavelength `c / f_c` is strictly positive for positive propagation speed and carrier
frequency. -/
theorem wavelength_pos {c f_c : ℝ} (hc : 0 < c) (hf : 0 < f_c) : 0 < wavelength c f_c := by
  rw [wavelength_def]
  exact div_pos hc hf

/-- Receiver thermal noise variance `k_B * T_n * B_w` is strictly positive for positive Boltzmann
constant, noise temperature, and bandwidth. -/
theorem noiseVariance_pos {k_B T_n B_w : ℝ} (hk : 0 < k_B) (hT : 0 < T_n) (hB : 0 < B_w) :
    0 < noiseVariance k_B T_n B_w := by
  rw [noiseVariance_def]
  exact mul_pos (mul_pos hk hT) hB

/-- Satellite free-space path gain is strictly positive under physical link-budget positivity. -/
theorem satPathGain_pos {G_sat G_u k_B T_n B_w c f_c d_0 : ℝ}
    (hG_sat : 0 < G_sat) (hG_u : 0 < G_u) (hk : 0 < k_B) (hT : 0 < T_n) (hB : 0 < B_w)
    (hc : 0 < c) (hf : 0 < f_c) (hd : 0 < d_0) :
    0 < satPathGain G_sat G_u k_B T_n B_w c f_c d_0 := by
  rw [satPathGain_def]
  have hdenom : 0 < 4 * Real.pi * f_c * d_0 :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hf) hd
  exact mul_pos (div_pos (mul_pos hG_sat hG_u) (mul_pos (mul_pos hk hT) hB))
    (sq_pos_of_pos (div_pos hc hdenom))

/-- Terrestrial NLoS path gain is strictly positive under physical link-budget positivity for any
real path-loss exponent `ρ`. -/
theorem bsPathGain_pos {G_bs G_k k_B T_n B_w c f_c dist : ℝ} (ρ : ℝ)
    (hG_bs : 0 < G_bs) (hG_k : 0 < G_k) (hk : 0 < k_B) (hT : 0 < T_n) (hB : 0 < B_w)
    (hc : 0 < c) (hf : 0 < f_c) (hdist : 0 < dist) :
    0 < bsPathGain G_bs G_k k_B T_n B_w c f_c dist ρ := by
  rw [bsPathGain_def]
  have hdenom : 0 < 4 * Real.pi * f_c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hf
  exact mul_pos
    (mul_pos (div_pos (mul_pos hG_bs hG_k) (mul_pos (mul_pos hk hT) hB))
      (sq_pos_of_pos (div_pos hc hdenom)))
    (Real.rpow_pos_of_pos (one_div_pos.mpr hdist) ρ)

/-- Effective CSIT estimation noise-to-pilot-energy ratio `σ² / (τ * p_pi)` is strictly positive
for positive noise variance, pilot length, and pilot power. -/
theorem noiseOverPilotEnergy_pos {σ_sq τ p_pi : ℝ} (hσ : 0 < σ_sq) (hτ : 0 < τ)
    (hp : 0 < p_pi) : 0 < noiseOverPilotEnergy σ_sq τ p_pi := by
  rw [noiseOverPilotEnergy_def]
  exact div_pos hσ (mul_pos hτ hp)

/-- Multiplying by `exp(-I * 2π ν t)` cancels the common satellite Doppler phase shift
`exp(I * 2π ν t)`. -/
theorem doppler_compensation_cancel (ν t : ℝ) :
    Complex.exp (-Complex.I * (2 * Real.pi * ν * t)) *
      Complex.exp (Complex.I * (2 * Real.pi * ν * t)) = 1 := by
  rw [← Complex.exp_add]
  have hzero : -Complex.I * (2 * Real.pi * ν * t) + Complex.I * (2 * Real.pi * ν * t) = 0 := by
    ring
  rw [hzero, Complex.exp_zero]

/-- For ordered propagation path delays `τ_path 0 ≤ ⋯ ≤ τ_path (L_s - 1)` with `0 < L_s`, the
delay spread is nonnegative and bounds every path's relative delay offset after synchronizing to
the first-arriving path. -/
theorem delaySpread_nonneg {L_s : ℕ} (hL : 0 < L_s) {τ_path : Fin L_s → ℝ}
    (hmono : Monotone τ_path) :
    0 ≤ τ_path ⟨L_s - 1, Nat.sub_lt hL zero_lt_one⟩ - τ_path ⟨0, hL⟩ ∧
      ∀ ℓ : Fin L_s,
        0 ≤ τ_path ℓ - τ_path ⟨0, hL⟩ ∧
          τ_path ℓ - τ_path ⟨0, hL⟩ ≤
            τ_path ⟨L_s - 1, Nat.sub_lt hL zero_lt_one⟩ - τ_path ⟨0, hL⟩ := by
  have hfirst : ∀ ℓ : Fin L_s, τ_path ⟨0, hL⟩ ≤ τ_path ℓ := fun ℓ ↦
    hmono (Fin.mk_le_of_le_val (Nat.zero_le ℓ.1))
  have hlast : ∀ ℓ : Fin L_s, τ_path ℓ ≤ τ_path ⟨L_s - 1, Nat.sub_lt hL zero_lt_one⟩ := fun ℓ ↦
    hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt ℓ.2))
  refine ⟨sub_nonneg.mpr (hfirst _), fun ℓ ↦ ⟨sub_nonneg.mpr (hfirst ℓ), ?_⟩⟩
  exact sub_le_sub_right (hlast ℓ) _

/-- When all `L_s` propagation paths share a common Doppler shift `ν_u` and a common LoS UPA
steering vector, compensating the Doppler shift collapses the multi-path baseband superposition
into a single-mode `satChannelSample` with effective scalar gain `(1 / √L_s) ∑_ℓ g_path ℓ`. -/
theorem multipath_los_collapse (n₁ n₂ L_s : ℕ) (lam d₁ d₂ theta phi ν_u t : ℝ)
    (g_path : Fin L_s → ℂ) :
    Complex.exp (-Complex.I * (2 * Real.pi * ν_u * t)) •
      ((1 / Real.sqrt L_s : ℂ) •
        ∑ ℓ : Fin L_s,
          (g_path ℓ * Complex.exp (Complex.I * (2 * Real.pi * ν_u * t))) •
            upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi) =
      satChannelSample n₁ n₂ lam d₁ d₂ theta phi
        (fun _ ↦ ((1 / Real.sqrt L_s : ℝ) : ℂ) * ∑ ℓ : Fin L_s, g_path ℓ) := by
  ext ij
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, satChannelSample_apply]
  have hcast : (1 / (Real.sqrt L_s : ℂ)) = ((1 / Real.sqrt L_s : ℝ) : ℂ) := by
    simp [one_div]
  rw [hcast, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  calc
    Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑ν_u * ↑t)) *
        (((1 / Real.sqrt L_s : ℝ) : ℂ) *
          (g_path ℓ * Complex.exp (Complex.I * (2 * ↑Real.pi * ↑ν_u * ↑t)) *
            upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij))
        = (((1 / Real.sqrt L_s : ℝ) : ℂ) * g_path ℓ *
            upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij) *
          (Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑ν_u * ↑t)) *
            Complex.exp (Complex.I * (2 * ↑Real.pi * ↑ν_u * ↑t))) := by ring
    _ = ((1 / Real.sqrt L_s : ℝ) : ℂ) * g_path ℓ *
          upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij := by
          rw [doppler_compensation_cancel, mul_one]

/-! ### 3. UPA Steering Vector and Covariance Properties (Section II-B, lines 264–305) -/

/-- Every entry of the horizontal UPA steering vector has unit modulus. -/
theorem norm_upaHorizSteering_apply (n : ℕ) (lam d₁ theta phi : ℝ) (i : Fin n) :
    ‖upaHorizSteering n lam d₁ theta phi i‖ = 1 := by
  rw [upaHorizSteering_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of the vertical UPA steering vector has unit modulus. -/
theorem norm_upaVertSteering_apply (n : ℕ) (lam d₂ theta : ℝ) (i : Fin n) :
    ‖upaVertSteering n lam d₂ theta i‖ = 1 := by
  rw [upaVertSteering_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of the 2D UPA steering vector has unit modulus. -/
theorem norm_upaSteeringVec_apply (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ)
    (ij : Fin n₁ × Fin n₂) :
    ‖upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij‖ = 1 := by
  rw [upaSteeringVec_apply, norm_mul, norm_upaHorizSteering_apply, norm_upaVertSteering_apply,
    mul_one]

/-- Squared Euclidean norm `normSqVec` of the horizontal UPA steering vector equals `n`. -/
@[simp]
theorem normSqVec_upaHorizSteering (n : ℕ) (lam d₁ theta phi : ℝ) :
    normSqVec (upaHorizSteering n lam d₁ theta phi) = (n : ℝ) := by
  rw [normSqVec_def]
  simp only [norm_upaHorizSteering_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Squared Euclidean norm `normSqVec` of the vertical UPA steering vector equals `n`. -/
@[simp]
theorem normSqVec_upaVertSteering (n : ℕ) (lam d₂ theta : ℝ) :
    normSqVec (upaVertSteering n lam d₂ theta) = (n : ℝ) := by
  rw [normSqVec_def]
  simp only [norm_upaVertSteering_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Sum of squared entry moduli of the 2D UPA steering vector equals `n₁ * n₂`. -/
theorem sum_normSq_upaSteeringVec (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    ∑ ij : Fin n₁ × Fin n₂, ‖upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij‖ ^ 2 =
      ((n₁ * n₂ : ℕ) : ℝ) := by
  simp only [norm_upaSteeringVec_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]

/-- Squared Euclidean norm `normSqVec` of the 2D UPA steering vector equals `n₁ * n₂`. -/
@[simp]
theorem normSqVec_upaSteeringVec (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    normSqVec (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi) = ((n₁ * n₂ : ℕ) : ℝ) := by
  rw [normSqVec_def, sum_normSq_upaSteeringVec]

/-- The rank-one UPA steering outer-product matrix is Hermitian positive semidefinite. -/
theorem posSemidef_upaSteeringCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    (upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi).PosSemidef := by
  rw [upaSteeringCov_def]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The rank-one UPA steering outer-product matrix is Hermitian. -/
theorem isHermitian_upaSteeringCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    (upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi).IsHermitian :=
  (posSemidef_upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi).isHermitian

/-- The trace of the rank-one UPA steering outer-product matrix equals `n₁ * n₂`. -/
@[simp]
theorem trace_upaSteeringCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    (upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi).trace = ((n₁ * n₂ : ℕ) : ℂ) := by
  rw [upaSteeringCov_def, Matrix.trace_vecMulVec]
  have hsum :
      (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi) ⬝ᵥ
        (star (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi)) =
      ∑ ij : Fin n₁ × Fin n₂,
        ((‖upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_sum, sum_normSq_upaSteeringVec, Complex.ofReal_natCast]

/-- The 2D UPA steering outer-product matrix factors as the Kronecker product of the horizontal
and vertical rank-one steering outer-product matrices. -/
theorem upaSteeringCov_eq_kronecker (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi =
      Matrix.vecMulVec (upaHorizSteering n₁ lam d₁ theta phi)
        (star (upaHorizSteering n₁ lam d₁ theta phi)) ⊗ₖ
      Matrix.vecMulVec (upaVertSteering n₂ lam d₂ theta)
        (star (upaVertSteering n₂ lam d₂ theta)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [upaSteeringCov_apply, upaSteeringVec_apply, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul']
  ring

/-! ### 4. Rician & Rayleigh Fading Laws, Spatial Covariances, and `κ_s` Asymptotics -/

private theorem posSemidef_diagonal_ofReal (ι : Type*) [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal (fun i ↦ (v i : ℂ))).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  exact Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact hv i, by rw [Complex.ofReal_im]⟩

private theorem integral_eval_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) :
    ∫ z, z i ∂TauCeti.Probability.properComplexGaussianMeasure m C = m i := by
  have hint_all : Integrable (fun z : ι → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure m C) :=
    integrable_pi_iff.mpr fun j ↦ (memLp_one_iff_integrable).mp
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C j 1 (by simp))
  have hproj :=
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_id_comm hint_all
  rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure m C] at hproj
  simpa using hproj

/-- `ricianGainMeasure κ α` is a probability measure on `Fin 1 → ℂ`. -/
instance isProbabilityMeasure_ricianGainMeasure (κ α : ℝ) :
    IsProbabilityMeasure (ricianGainMeasure κ α) := by
  rw [ricianGainMeasure_def]
  infer_instance

/-- Expected value of the Rician fading gain coordinate under `ricianGainMeasure κ α`. -/
@[simp]
theorem integral_eval_ricianGainMeasure (κ α : ℝ) :
    ∫ g, g 0 ∂ricianGainMeasure κ α = (Real.sqrt (κ * α / (1 + κ)) : ℂ) := by
  rw [ricianGainMeasure_def]
  exact integral_eval_properComplexGaussian _ _ 0

/-- Centered variance `E[|g - √(κ α / (1 + κ))|²] = α / (1 + κ)` of the Rician fading gain for
`0 ≤ κ` and `0 ≤ α`. -/
theorem integral_variance_ricianGainMeasure (κ α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α) :
    ∫ g, ‖g 0 - (Real.sqrt (κ * α / (1 + κ)) : ℂ)‖ ^ 2 ∂ricianGainMeasure κ α =
      α / (1 + κ) := by
  let m : Fin 1 → ℂ := fun _ ↦ (Real.sqrt (κ * α / (1 + κ)) : ℂ)
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ ((α / (1 + κ) : ℝ) : ℂ))
  have h1κ_pos : 0 < 1 + κ := by linarith
  have hC : C.PosSemidef :=
    posSemidef_diagonal_ofReal (Fin 1) _ fun _ ↦ div_nonneg hα h1κ_pos.le
  have h0 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure m hC 0
  rw [ricianGainMeasure_def]
  change ∫ g, ‖g 0 - m 0‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure m C = α / (1 + κ)
  rw [h0]
  dsimp [C]
  rw [Matrix.diagonal_apply_eq, Complex.ofReal_re]

/-- Second moment `E[|g|²] = α` of the Rician fading gain for `0 ≤ κ` and `0 ≤ α`. -/
@[simp]
theorem integral_normSq_ricianGainMeasure (κ α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α) :
    ∫ g, ‖g 0‖ ^ 2 ∂ricianGainMeasure κ α = α := by
  let m : Fin 1 → ℂ := fun _ ↦ (Real.sqrt (κ * α / (1 + κ)) : ℂ)
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ ((α / (1 + κ) : ℝ) : ℂ))
  have h1κ_pos : 0 < 1 + κ := by linarith
  have h1κ_ne : 1 + κ ≠ 0 := h1κ_pos.ne'
  have hint_sq : Integrable (fun g ↦ ‖g 0 - m 0‖ ^ 2) (ricianGainMeasure κ α) := by
    rw [ricianGainMeasure_def]
    exact TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure m C 0
  have hint_g : Integrable (fun g ↦ g 0) (ricianGainMeasure κ α) := by
    rw [ricianGainMeasure_def]
    exact (memLp_one_iff_integrable).mp
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C 0 1 (by simp))
  have hint_re : Integrable (fun g ↦ 2 * ((g 0 - m 0) * star (m 0)).re)
      (ricianGainMeasure κ α) :=
    ((hint_g.sub (integrable_const (m 0))).mul_const (star (m 0))).re.const_mul 2
  have hpt : ∀ g : Fin 1 → ℂ,
      ‖g 0‖ ^ 2 = ‖g 0 - m 0‖ ^ 2 + ‖m 0‖ ^ 2 + 2 * ((g 0 - m 0) * star (m 0)).re := by
    intro g
    have hsplit : g 0 = (g 0 - m 0) + m 0 := (sub_add_cancel (g 0) (m 0)).symm
    conv_lhs =>
      rw [hsplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    rfl
  have hadd1 :
      (∫ g : Fin 1 → ℂ,
          (‖g 0 - m 0‖ ^ 2 + ‖m 0‖ ^ 2) + 2 * ((g 0 - m 0) * star (m 0)).re
          ∂ricianGainMeasure κ α) =
        (∫ g : Fin 1 → ℂ, ‖g 0 - m 0‖ ^ 2 + ‖m 0‖ ^ 2 ∂ricianGainMeasure κ α) +
          ∫ g : Fin 1 → ℂ, 2 * ((g 0 - m 0) * star (m 0)).re ∂ricianGainMeasure κ α :=
    integral_add (hint_sq.add (integrable_const (‖m 0‖ ^ 2))) hint_re
  have hadd2 :
      (∫ g : Fin 1 → ℂ, ‖g 0 - m 0‖ ^ 2 + ‖m 0‖ ^ 2 ∂ricianGainMeasure κ α) =
        (∫ g : Fin 1 → ℂ, ‖g 0 - m 0‖ ^ 2 ∂ricianGainMeasure κ α) +
          ∫ _ : Fin 1 → ℂ, ‖m 0‖ ^ 2 ∂ricianGainMeasure κ α :=
    integral_add hint_sq (integrable_const (‖m 0‖ ^ 2))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  change (∫ g : Fin 1 → ℂ,
      (‖g 0 - m 0‖ ^ 2 + ‖m 0‖ ^ 2) + 2 * ((g 0 - m 0) * star (m 0)).re
      ∂ricianGainMeasure κ α) = α
  rw [hadd1, hadd2, integral_const]
  have huniv : (ricianGainMeasure κ α).real Set.univ = 1 := by simp [Measure.real]
  have hvar : ∫ g, ‖g 0 - m 0‖ ^ 2 ∂ricianGainMeasure κ α = α / (1 + κ) :=
    integral_variance_ricianGainMeasure κ α hκ hα
  have hcross : ∫ g, 2 * ((g 0 - m 0) * star (m 0)).re ∂ricianGainMeasure κ α = 0 := by
    rw [integral_const_mul]
    have hint_prod : Integrable (fun g ↦ (g 0 - m 0) * star (m 0)) (ricianGainMeasure κ α) :=
      (hint_g.sub (integrable_const (m 0))).mul_const (star (m 0))
    have hre : ∫ g, ((g 0 - m 0) * star (m 0)).re ∂ricianGainMeasure κ α =
        (∫ g, (g 0 - m 0) * star (m 0) ∂ricianGainMeasure κ α).re :=
      integral_re hint_prod
    rw [hre, integral_mul_const, integral_sub hint_g (integrable_const (m 0)),
      integral_const, huniv, one_smul, integral_eval_ricianGainMeasure]
    dsimp only [m]
    rw [sub_self, zero_mul, Complex.zero_re, mul_zero]
  have hmean_sq : ‖m 0‖ ^ 2 = κ * α / (1 + κ) := by
    simp only [m, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg hκ hα) h1κ_pos.le)
  rw [hvar, hcross, hmean_sq, huniv, smul_eq_mul, one_mul, add_zero]
  field_simp [h1κ_ne]

/-- Complex second moment `E[g * conj g] = α` of the Rician fading gain for `0 ≤ κ, α`. -/
theorem integral_mul_conj_ricianGainMeasure (κ α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α) :
    ∫ g, g 0 * star (g 0) ∂ricianGainMeasure κ α = (α : ℂ) := by
  have hconj : ∀ g : Fin 1 → ℂ, g 0 * star (g 0) = ((‖g 0‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hre : (∫ g : Fin 1 → ℂ, ((‖g 0‖ ^ 2 : ℝ) : ℂ) ∂ricianGainMeasure κ α) =
      ((∫ g : Fin 1 → ℂ, ‖g 0‖ ^ 2 ∂ricianGainMeasure κ α : ℝ) : ℂ) :=
    _root_.integral_ofReal
  rw [integral_congr_ae (Filter.Eventually.of_forall hconj), hre,
    integral_normSq_ricianGainMeasure κ α hκ hα]

/-- At Rician factor `κ = 0`, `ricianGainMeasure 0 α` specializes to the single-path Rayleigh
fading law `rayleighPathMeasure 1 α`. -/
theorem ricianGainMeasure_zero_eq_rayleigh (α : ℝ) :
    ricianGainMeasure 0 α = rayleighPathMeasure 1 α := by
  rw [ricianGainMeasure_def, rayleighPathMeasure_def]
  congr 1 <;> ext <;> simp

private theorem tendsto_div_one_add_atTop (α : ℝ) :
    Tendsto (fun κ : ℝ ↦ α / (1 + κ)) atTop (nhds 0) := by
  have h1κ : Tendsto (fun κ : ℝ ↦ 1 + κ) atTop atTop :=
    Filter.tendsto_atTop_mono (fun κ ↦ by change κ ≤ 1 + κ; linarith) tendsto_id
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1κ)

/-- As the Rician factor `κ → +∞` with `0 ≤ α`, the centered variance of `ricianGainMeasure κ α`
converges to `0`. -/
theorem tendsto_variance_ricianGainMeasure_atTop {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun κ : ℝ ↦
        ∫ g, ‖g 0 - (Real.sqrt (κ * α / (1 + κ)) : ℂ)‖ ^ 2 ∂ricianGainMeasure κ α)
      atTop (nhds 0) := by
  have heq : ∀ᶠ κ : ℝ in atTop,
      (∫ g, ‖g 0 - (Real.sqrt (κ * α / (1 + κ)) : ℂ)‖ ^ 2 ∂ricianGainMeasure κ α) =
        α / (1 + κ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    exact integral_variance_ricianGainMeasure κ α hκ hα
  exact (tendsto_div_one_add_atTop α).congr' (heq.mono fun _ h ↦ h.symm)

/-- Deterministic LoS asymptotic regime: for `0 ≤ α`, as `κ → +∞` the mean of
`ricianGainMeasure κ α` converges to `√α` while its centered variance converges to `0`. -/
theorem tendsto_ricianGainMeasure_los_atTop {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun κ : ℝ ↦ ∫ g, g 0 ∂ricianGainMeasure κ α)
      atTop (nhds (Real.sqrt α : ℂ)) ∧
    Tendsto (fun κ : ℝ ↦
        ∫ g, ‖g 0 - (Real.sqrt (κ * α / (1 + κ)) : ℂ)‖ ^ 2 ∂ricianGainMeasure κ α)
      atTop (nhds 0) := by
  refine ⟨?_, tendsto_variance_ricianGainMeasure_atTop hα⟩
  simp_rw [integral_eval_ricianGainMeasure]
  have hfrac : ∀ᶠ κ : ℝ in atTop, κ * α / (1 + κ) = α - α / (1 + κ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    have hne : 1 + κ ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hlim_sub : Tendsto (fun κ : ℝ ↦ α - α / (1 + κ)) atTop (nhds α) := by
    simpa using tendsto_const_nhds.sub (tendsto_div_one_add_atTop α)
  have hlim_arg : Tendsto (fun κ : ℝ ↦ κ * α / (1 + κ)) atTop (nhds α) :=
    hlim_sub.congr' (hfrac.mono fun _ h ↦ h.symm)
  exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp hlim_arg

@[simp]
theorem satSpatialCov_apply (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi α : ℝ)
    (ij kl : Fin n₁ × Fin n₂) :
    satSpatialCov n₁ n₂ lam d₁ d₂ theta phi α ij kl =
      (α : ℂ) * (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij *
        star (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi kl)) := by
  rw [satSpatialCov_def, Matrix.smul_apply, upaSteeringCov_apply, smul_eq_mul]

/-- Bochner second-moment identity `E[g_u g_uᴴ] = satSpatialCov` for the Rician satellite channel
when `0 ≤ κ` and `0 ≤ α`. -/
theorem satChannel_secondMoment_eq (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi κ α : ℝ)
    (hκ : 0 ≤ κ) (hα : 0 ≤ α) :
    (∫ g, Matrix.vecMulVec (satChannelSample n₁ n₂ lam d₁ d₂ theta phi g)
        (star (satChannelSample n₁ n₂ lam d₁ d₂ theta phi g))
        ∂ricianGainMeasure κ α) =
      satSpatialCov n₁ n₂ lam d₁ d₂ theta phi α := by
  have hvec : ∀ g : Fin 1 → ℂ,
      Matrix.vecMulVec (satChannelSample n₁ n₂ lam d₁ d₂ theta phi g)
        (star (satChannelSample n₁ n₂ lam d₁ d₂ theta phi g)) =
      (g 0 * star (g 0)) • upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi := by
    intro g
    ext ij kl
    rw [Matrix.vecMulVec_apply, Pi.star_apply, satChannelSample_apply, satChannelSample_apply,
      Matrix.smul_apply, upaSteeringCov_apply, smul_eq_mul, star_mul']
    ring
  simp_rw [hvec]
  rw [integral_smul_const, integral_mul_conj_ricianGainMeasure κ α hκ hα, satSpatialCov_def]

/-- For `0 ≤ α`, `satSpatialCov` is Hermitian positive semidefinite. -/
theorem posSemidef_satSpatialCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi α : ℝ) (hα : 0 ≤ α) :
    (satSpatialCov n₁ n₂ lam d₁ d₂ theta phi α).PosSemidef := by
  rw [satSpatialCov_def]
  exact (posSemidef_upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi).smul
    (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hα, by rw [Complex.ofReal_im]⟩)

/-- Trace of the satellite spatial covariance matrix equals `α * (n₁ * n₂)`. -/
@[simp]
theorem trace_satSpatialCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi α : ℝ) :
    (satSpatialCov n₁ n₂ lam d₁ d₂ theta phi α).trace =
      (α : ℂ) * ((n₁ * n₂ : ℕ) : ℂ) := by
  rw [satSpatialCov_def, Matrix.trace_smul, trace_upaSteeringCov, smul_eq_mul]

/-- `rayleighPathMeasure L β` is a probability measure on `Fin L → ℂ`. -/
instance isProbabilityMeasure_rayleighPathMeasure (L : ℕ) (β : ℝ) :
    IsProbabilityMeasure (rayleighPathMeasure L β) := by
  rw [rayleighPathMeasure_def]
  infer_instance

/-- Each NLoS Rayleigh path gain has zero mean under `rayleighPathMeasure L β`. -/
@[simp]
theorem integral_eval_rayleighPathMeasure (L : ℕ) (β : ℝ) (ℓ : Fin L) :
    ∫ h, h ℓ ∂rayleighPathMeasure L β = 0 := by
  rw [rayleighPathMeasure_def]
  exact integral_eval_properComplexGaussian _ _ ℓ

@[simp]
theorem bsChannelSample_apply (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (h : Fin L → ℂ) (ij : Fin n₁ × Fin n₂) :
    bsChannelSample n₁ n₂ L lam d₁ d₂ theta phi h ij =
      ((1 / Real.sqrt L : ℝ) : ℂ) *
        ∑ ℓ : Fin L, h ℓ * upaSteeringVec n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ) ij := by
  simp [bsChannelSample_def]

@[simp]
theorem bsSpatialCov_apply (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (β : ℝ) (ij kl : Fin n₁ × Fin n₂) :
    bsSpatialCov n₁ n₂ L lam d₁ d₂ theta phi β ij kl =
      ((β / (L : ℝ) : ℝ) : ℂ) *
        ∑ ℓ : Fin L,
          upaSteeringVec n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ) ij *
            star (upaSteeringVec n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ) kl) := by
  simp [bsSpatialCov_def, Matrix.sum_apply, upaSteeringCov_apply]

/-- Bochner second-moment identity `E[h_k h_kᴴ] = bsSpatialCov` for the terrestrial Rayleigh
multi-path channel when `0 ≤ β`. -/
theorem bsChannel_secondMoment_eq (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
    (∫ h, Matrix.vecMulVec (bsChannelSample n₁ n₂ L lam d₁ d₂ theta phi h)
        (star (bsChannelSample n₁ n₂ L lam d₁ d₂ theta phi h))
        ∂rayleighPathMeasure L β) =
      bsSpatialCov n₁ n₂ L lam d₁ d₂ theta phi β := by
  let a (ℓ : Fin L) := upaSteeringVec n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ)
  let c : ℂ := ((1 / Real.sqrt L : ℝ) : ℂ)
  let D : Matrix (Fin L) (Fin L) ℂ := Matrix.diagonal (fun _ : Fin L ↦ (β : ℂ))
  have hD : D.PosSemidef := posSemidef_diagonal_ofReal (Fin L) _ fun _ ↦ hβ
  have hint_pair : ∀ ℓ₁ ℓ₂ : Fin L,
      Integrable (fun h : Fin L → ℂ ↦ h ℓ₁ * star (h ℓ₂)) (rayleighPathMeasure L β) := by
    intro ℓ₁ ℓ₂
    simpa [rayleighPathMeasure_def, D] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 D ℓ₁ ℓ₂
  have hexpand : ∀ h : Fin L → ℂ,
      Matrix.vecMulVec (bsChannelSample n₁ n₂ L lam d₁ d₂ theta phi h)
        (star (bsChannelSample n₁ n₂ L lam d₁ d₂ theta phi h)) =
      ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L,
        (c * star c * (h ℓ₁ * star (h ℓ₂))) • Matrix.vecMulVec (a ℓ₁) (star (a ℓ₂)) := by
    intro h
    ext ij kl
    rw [Matrix.vecMulVec_apply, Pi.star_apply, bsChannelSample_apply, bsChannelSample_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, star_mul', star_sum]
    rw [mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
    dsimp only [a, c]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun ℓ₁ _ ↦
    integrable_finsetSum _ fun ℓ₂ _ ↦ ((hint_pair ℓ₁ ℓ₂).const_mul _).smul_const _]
  have hrow : ∀ ℓ₁ : Fin L,
      (∫ h, ∑ ℓ₂ : Fin L,
        (c * star c * (h ℓ₁ * star (h ℓ₂))) • Matrix.vecMulVec (a ℓ₁) (star (a ℓ₂))
        ∂rayleighPathMeasure L β) =
      (c * star c * (β : ℂ)) • upaSteeringCov n₁ n₂ lam d₁ d₂ (theta ℓ₁) (phi ℓ₁) := by
    intro ℓ₁
    rw [integral_finsetSum _ fun ℓ₂ _ ↦ ((hint_pair ℓ₁ ℓ₂).const_mul _).smul_const _]
    have hterm : ∀ ℓ₂ : Fin L,
        (∫ h, (c * star c * (h ℓ₁ * star (h ℓ₂))) • Matrix.vecMulVec (a ℓ₁) (star (a ℓ₂))
          ∂rayleighPathMeasure L β) =
        if ℓ₁ = ℓ₂ then
          (c * star c * (β : ℂ)) • upaSteeringCov n₁ n₂ lam d₁ d₂ (theta ℓ₁) (phi ℓ₁)
        else 0 := by
      intro ℓ₂
      rw [integral_smul_const, integral_const_mul]
      have hcov : ∫ h, h ℓ₁ * star (h ℓ₂) ∂rayleighPathMeasure L β = D ℓ₁ ℓ₂ := by
        simpa [rayleighPathMeasure_def, D] using
          TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hD ℓ₁ ℓ₂
      rw [hcov]
      by_cases h12 : ℓ₁ = ℓ₂
      · subst h12
        simp [D, upaSteeringCov_def, a, mul_assoc]
      · simp [D, h12]
    simp_rw [hterm, Finset.sum_ite_eq]
    simp
  simp_rw [hrow, ← Finset.smul_sum, bsSpatialCov_def]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hc_sq : c * star c * (β : ℂ) = ((β / (L : ℝ) : ℝ) : ℂ) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hreal : (1 / Real.sqrt L) * (1 / Real.sqrt L) * β = β / (L : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hLpos.le, one_div_mul_eq_div]
      calc
        c * star c * (β : ℂ)
            = (((1 / Real.sqrt L) * (1 / Real.sqrt L) * β : ℝ) : ℂ) := by simp [c]
        _ = ((β / (L : ℝ) : ℝ) : ℂ) := congrArg Complex.ofReal hreal
    rw [hc_sq]

/-- For `0 ≤ β`, `bsSpatialCov` is Hermitian positive semidefinite. -/
theorem posSemidef_bsSpatialCov (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
    (bsSpatialCov n₁ n₂ L lam d₁ d₂ theta phi β).PosSemidef := by
  rw [bsSpatialCov_def]
  have hsum :
      (∑ ℓ : Fin L, upaSteeringCov n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦
      posSemidef_upaSteeringCov n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ)
  have hnonneg : (0 : ℂ) ≤ ((β / (L : ℝ) : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact div_nonneg hβ (Nat.cast_nonneg L),
       by rw [Complex.ofReal_im]⟩
  exact hsum.smul hnonneg

/-- For `0 < L`, the trace of `bsSpatialCov` equals `β * (n₁ * n₂)`. -/
@[simp]
theorem trace_bsSpatialCov (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (β : ℝ) (hL : 0 < L) :
    (bsSpatialCov n₁ n₂ L lam d₁ d₂ theta phi β).trace =
      (β : ℂ) * ((n₁ * n₂ : ℕ) : ℂ) := by
  rw [bsSpatialCov_def, Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_upaSteeringCov, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  have hLne : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hL.ne')
  push_cast
  field_simp [hLne]

/-! ### 5. LMMSE Pilot Estimation, Woodbury, and iCSI/sCSI Asymptotics (Eqs. (10)–(13)) -/

/-- Mean-square error covariance `E[(h - W y)(h - W y)ᴴ]` of a linear estimator `ĥ = W y` applied
to uplink pilot observation `y = √p_eff h + n` with channel covariance `Q` and uncorrelated noise
covariance `σ_sq • 1`. -/
noncomputable def linearPilotMseCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (p_eff σ_sq : ℝ) (W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 - (Real.sqrt p_eff : ℂ) • W) * Q * (1 - (Real.sqrt p_eff : ℂ) • W)ᴴ +
    (σ_sq : ℂ) • (W * Wᴴ)

theorem linearPilotMseCov_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (p_eff σ_sq : ℝ) (W : Matrix ι ι ℂ) :
    linearPilotMseCov Q p_eff σ_sq W =
      (1 - (Real.sqrt p_eff : ℂ) • W) * Q * (1 - (Real.sqrt p_eff : ℂ) • W)ᴴ +
        (σ_sq : ℂ) • (W * Wᴴ) := by rfl

/-- Linear MMSE filter `W_lmmse = √p_eff Q (p_eff Q + σ_sq I)⁻¹` for uplink pilot observation
`y = √p_eff h + n`. -/
noncomputable def lmmsePilotFilter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (p_eff σ_sq : ℝ) : Matrix ι ι ℂ :=
  (Real.sqrt p_eff : ℂ) • (Q * ((p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)

theorem lmmsePilotFilter_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (p_eff σ_sq : ℝ) :
    lmmsePilotFilter Q p_eff σ_sq =
      (Real.sqrt p_eff : ℂ) •
        (Q * ((p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) := by rfl

/-- Regularizing any Hermitian positive-semidefinite matrix `Q` by adding `η • 1` (`0 < η`)
produces a Hermitian positive-definite matrix. -/
theorem posDef_cov_add_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (Q + (η : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  let _ := Fintype.ofFinite ι
  have h := hQ.posDef_smul_one_add_smul_mul_conjTranspose hη zero_le_one (1 : Matrix ι ι ℂ)
  convert h using 1
  simp [add_comm]

private theorem posDef_pilotObsCov {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {p_eff σ_sq : ℝ}
    (hp : 0 ≤ p_eff) (hσ : 0 < σ_sq) :
    ((p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have hpC : (0 : ℂ) ≤ (p_eff : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hp, by rw [Complex.ofReal_im]⟩
  exact posDef_cov_add_smul_one (hQ.smul hpC) hσ

/-- Orthogonality principle `E[(h - W_lmmse y) yᴴ] = 0` for the LMMSE uplink pilot filter. -/
theorem lmmsePilotFilter_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {p_eff σ_sq : ℝ}
    (hp : 0 ≤ p_eff) (hσ : 0 < σ_sq) :
    (Real.sqrt p_eff : ℂ) • Q -
      lmmsePilotFilter Q p_eff σ_sq *
        ((p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) = 0 := by
  let Cy : Matrix ι ι ℂ := (p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)
  have hCy_det : IsUnit Cy.det :=
    (Matrix.isUnit_iff_isUnit_det Cy).mp (posDef_pilotObsCov hQ hp hσ).isUnit
  rw [lmmsePilotFilter_def]
  change (Real.sqrt p_eff : ℂ) • Q - ((Real.sqrt p_eff : ℂ) • (Q * Cy⁻¹)) * Cy = 0
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Cy hCy_det, Matrix.mul_one,
    sub_self]

private lemma linearPilotMseCov_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) {p_eff : ℝ} (hp : 0 ≤ p_eff) (σ_sq : ℝ) (V : Matrix ι ι ℂ) :
    linearPilotMseCov Q p_eff σ_sq V =
      Q - (Real.sqrt p_eff : ℂ) • (Q * Vᴴ) - (Real.sqrt p_eff : ℂ) • (V * Q) +
        V * ((p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) * Vᴴ := by
  let s : ℂ := (Real.sqrt p_eff : ℂ)
  have hs_conj : star s = s := by simp [s]
  have hs_sq : s * s = (p_eff : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  rw [linearPilotMseCov_def]
  change (1 - s • V) * Q * (1 - s • V)ᴴ + (σ_sq : ℂ) • (V * Vᴴ) =
    Q - s • (Q * Vᴴ) - s • (V * Q) + V * ((p_eff : ℂ) • Q + (σ_sq : ℂ) • 1) * Vᴴ
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hs_conj]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_sub]
  rw [smul_smul, hs_sq]
  abel

/-- Evaluating `linearPilotMseCov` at `lmmsePilotFilter` for pilot length `τ > 0` and pilot power
`p_pi > 0` yields `lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi)`. -/
theorem linearPilotMseCov_lmmsePilotFilter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {τ p_pi σ_sq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_pi) (hσ : 0 < σ_sq) :
    linearPilotMseCov Q (τ * p_pi) σ_sq (lmmsePilotFilter Q (τ * p_pi) σ_sq) =
      lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi) := by
  let p_eff : ℝ := τ * p_pi
  have hp_eff : 0 < p_eff := mul_pos hτ hp
  let s : ℂ := (Real.sqrt p_eff : ℂ)
  let η : ℝ := noiseOverPilotEnergy σ_sq τ p_pi
  let M : Matrix ι ι ℂ := Q + (η : ℂ) • (1 : Matrix ι ι ℂ)
  let Cy : Matrix ι ι ℂ := (p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)
  let W₀ : Matrix ι ι ℂ := lmmsePilotFilter Q p_eff σ_sq
  have hs_sq : s * s = (p_eff : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_eff.le]
  have hW₀C : W₀ * Cy = s • Q :=
    (sub_eq_zero.mp (lmmsePilotFilter_orthogonality hQ hp_eff.le hσ)).symm
  have hexp : linearPilotMseCov Q p_eff σ_sq W₀ = Q - (p_eff : ℂ) • (Q * Cy⁻¹ * Q) := by
    rw [linearPilotMseCov_expand Q hp_eff.le σ_sq W₀]
    change Q - s • (Q * W₀ᴴ) - s • (W₀ * Q) + W₀ * Cy * W₀ᴴ = Q - (p_eff : ℂ) • (Q * Cy⁻¹ * Q)
    rw [hW₀C, Matrix.smul_mul]
    have hcancel : Q - s • (Q * W₀ᴴ) - s • (W₀ * Q) + s • (Q * W₀ᴴ) = Q - s • (W₀ * Q) := by
      abel
    rw [hcancel]
    dsimp [W₀]
    rw [lmmsePilotFilter_def, Matrix.smul_mul, smul_smul, hs_sq]
    rfl
  have hCy_eq : Cy = (p_eff : ℂ) • M := by
    ext i j
    dsimp [Cy, M, η]
    rw [noiseOverPilotEnergy_def]
    simp only [Matrix.one_apply]
    have hpC : (p_eff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_eff.ne'
    change (p_eff : ℂ) * Q i j + (σ_sq : ℂ) * (if i = j then 1 else 0) =
      (p_eff : ℂ) * (Q i j + ((σ_sq / p_eff : ℝ) : ℂ) * (if i = j then 1 else 0))
    push_cast
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      field_simp [hpC]
    · simp [hij]
  have hCy_inv : Cy⁻¹ = ((p_eff : ℂ)⁻¹) • M⁻¹ := by
    have hpC : (p_eff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_eff.ne'
    have hM : M.PosDef := posDef_cov_add_smul_one hQ (noiseOverPilotEnergy_pos hσ hτ hp)
    have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [hCy_eq]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hpC, one_smul]
    exact Matrix.mul_nonsing_inv M hM_det
  have hpC : (p_eff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_eff.ne'
  rw [hexp, hCy_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hpC, one_smul,
    lmmseErrorCov_def]

/-- Completing-the-square identity showing that for any linear estimator `W`, the excess MSE
`linearPilotMseCov Q (τ * p_pi) σ_sq W - lmmseErrorCov Q η` equals the quadratic form
`(W - W_lmmse) Cy (W - W_lmmse)ᴴ`. -/
theorem linearPilotMseCov_sub_lmmseErrorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {τ p_pi σ_sq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_pi) (hσ : 0 < σ_sq) (W : Matrix ι ι ℂ) :
    linearPilotMseCov Q (τ * p_pi) σ_sq W -
        lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi) =
      (W - lmmsePilotFilter Q (τ * p_pi) σ_sq) *
        (((τ * p_pi : ℝ) : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) *
        (W - lmmsePilotFilter Q (τ * p_pi) σ_sq)ᴴ := by
  let p_eff : ℝ := τ * p_pi
  have hp_eff : 0 < p_eff := mul_pos hτ hp
  let s : ℂ := (Real.sqrt p_eff : ℂ)
  let Cy : Matrix ι ι ℂ := (p_eff : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)
  let W₀ : Matrix ι ι ℂ := lmmsePilotFilter Q p_eff σ_sq
  have hCy : Cy.PosDef := posDef_pilotObsCov hQ hp_eff.le hσ
  have hCy_self : Cyᴴ = Cy := hCy.isHermitian.eq
  have hQ_self : Qᴴ = Q := hQ.isHermitian.eq
  have hs_conj : star s = s := by simp [s]
  have hW₀C : W₀ * Cy = s • Q :=
    (sub_eq_zero.mp (lmmsePilotFilter_orthogonality hQ hp_eff.le hσ)).symm
  have hCW₀ : Cy * W₀ᴴ = s • Q := by
    have h := congrArg Matrix.conjTranspose hW₀C
    rw [Matrix.conjTranspose_mul, hCy_self, Matrix.conjTranspose_smul, hs_conj, hQ_self] at h
    exact h
  have hW₀_sym : s • (W₀ * Q) = s • (Q * W₀ᴴ) := by
    calc
      s • (W₀ * Q) = W₀ * (s • Q) := (Matrix.mul_smul W₀ s Q).symm
      _ = W₀ * (Cy * W₀ᴴ) := by rw [hCW₀]
      _ = (W₀ * Cy) * W₀ᴴ := (Matrix.mul_assoc W₀ Cy W₀ᴴ).symm
      _ = (s • Q) * W₀ᴴ := by rw [hW₀C]
      _ = s • (Q * W₀ᴴ) := Matrix.smul_mul s Q W₀ᴴ
  rw [← linearPilotMseCov_lmmsePilotFilter hQ hτ hp hσ]
  change linearPilotMseCov Q p_eff σ_sq W - linearPilotMseCov Q p_eff σ_sq W₀ =
    (W - W₀) * Cy * (W - W₀)ᴴ
  rw [linearPilotMseCov_expand Q hp_eff.le σ_sq W,
    linearPilotMseCov_expand Q hp_eff.le σ_sq W₀, Matrix.conjTranspose_sub]
  change (Q - s • (Q * Wᴴ) - s • (W * Q) + W * Cy * Wᴴ) -
      (Q - s • (Q * W₀ᴴ) - s • (W₀ * Q) + W₀ * Cy * W₀ᴴ) =
    (W - W₀) * Cy * (Wᴴ - W₀ᴴ)
  calc
    (Q - s • (Q * Wᴴ) - s • (W * Q) + W * Cy * Wᴴ) -
        (Q - s • (Q * W₀ᴴ) - s • (W₀ * Q) + W₀ * Cy * W₀ᴴ)
        = W * Cy * Wᴴ - s • (W * Q) - s • (Q * Wᴴ) +
            (s • (Q * W₀ᴴ) + s • (W₀ * Q) - W₀ * Cy * W₀ᴴ) := by abel
    _ = W * Cy * Wᴴ - W * (s • Q) - (s • Q) * Wᴴ + (s • Q) * W₀ᴴ := by
          rw [hW₀C, hW₀_sym, Matrix.smul_mul s Q W₀ᴴ, Matrix.mul_smul W s Q,
            Matrix.smul_mul s Q Wᴴ]
          abel
    _ = W * Cy * Wᴴ - W * (Cy * W₀ᴴ) - (W₀ * Cy) * Wᴴ + (W₀ * Cy) * W₀ᴴ := by
          rw [hW₀C, hCW₀]
    _ = (W - W₀) * Cy * (Wᴴ - W₀ᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel

/-- Loewner positive-semidefinite optimality of `lmmsePilotFilter`: for every linear filter `W`,
`linearPilotMseCov Q (τ * p_pi) σ_sq W - lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi)` is
positive semidefinite. -/
theorem posSemidef_linearPilotMseCov_sub_lmmseErrorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {τ p_pi σ_sq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_pi) (hσ : 0 < σ_sq) (W : Matrix ι ι ℂ) :
    (linearPilotMseCov Q (τ * p_pi) σ_sq W -
      lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi)).PosSemidef := by
  rw [linearPilotMseCov_sub_lmmseErrorCov hQ hτ hp hσ W]
  exact (posDef_pilotObsCov hQ (mul_pos hτ hp).le hσ).posSemidef.mul_mul_conjTranspose_same _

/-- Complete uplink-pilot LMMSE characterization: orthogonality principle, exact evaluation of the
LMMSE error covariance `lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi)`, and Loewner PSD
domination over every linear filter `W`. -/
theorem lmmse_pilot_error_cov_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {τ p_pi σ_sq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_pi) (hσ : 0 < σ_sq) :
    (Real.sqrt (τ * p_pi) : ℂ) • Q -
        lmmsePilotFilter Q (τ * p_pi) σ_sq *
          (((τ * p_pi : ℝ) : ℂ) • Q + (σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) = 0 ∧
      linearPilotMseCov Q (τ * p_pi) σ_sq (lmmsePilotFilter Q (τ * p_pi) σ_sq) =
        lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi) ∧
      ∀ W : Matrix ι ι ℂ,
        (linearPilotMseCov Q (τ * p_pi) σ_sq W -
          lmmseErrorCov Q (noiseOverPilotEnergy σ_sq τ p_pi)).PosSemidef :=
  ⟨lmmsePilotFilter_orthogonality hQ (mul_pos hτ hp).le hσ,
    linearPilotMseCov_lmmsePilotFilter hQ hτ hp hσ,
    posSemidef_linearPilotMseCov_sub_lmmseErrorCov hQ hτ hp hσ⟩

/-- Resolvent factorization `lmmseErrorCov Q η = η • (Q * (Q + η • 1)⁻¹)` for `Q.PosSemidef`
and `0 < η`. -/
theorem lmmseErrorCov_eq_smul_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {η : ℝ} (hη : 0 < η) :
    lmmseErrorCov Q η = (η : ℂ) • (Q * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) := by
  let M : Matrix ι ι ℂ := Q + (η : ℂ) • (1 : Matrix ι ι ℂ)
  have hMdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (posDef_cov_add_smul_one hQ hη).isUnit
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hsplit : Q * (M⁻¹ * Q) + (η : ℂ) • (Q * M⁻¹) = Q := by
    calc
      Q * (M⁻¹ * Q) + (η : ℂ) • (Q * M⁻¹)
          = Q * (M⁻¹ * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))) := by
            simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = Q * (M⁻¹ * M) := rfl
      _ = Q := by rw [hMinv, Matrix.mul_one]
  rw [lmmseErrorCov_def]
  change Q - Q * M⁻¹ * Q = (η : ℂ) • (Q * M⁻¹)
  rw [Matrix.mul_assoc]
  exact sub_eq_of_eq_add' hsplit.symm

/-- Dual resolvent factorization `lmmseErrorCov Q η = η • ((Q + η • 1)⁻¹ * Q)` for `Q.PosSemidef`
and `0 < η`. -/
theorem lmmseErrorCov_eq_smul_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {η : ℝ} (hη : 0 < η) :
    lmmseErrorCov Q η = (η : ℂ) • ((Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * Q) := by
  let M : Matrix ι ι ℂ := Q + (η : ℂ) • (1 : Matrix ι ι ℂ)
  have hMdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (posDef_cov_add_smul_one hQ hη).isUnit
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  have hsplit : Q * M⁻¹ * Q + (η : ℂ) • (M⁻¹ * Q) = Q := by
    calc
      Q * M⁻¹ * Q + (η : ℂ) • (M⁻¹ * Q)
          = ((Q + (η : ℂ) • (1 : Matrix ι ι ℂ)) * M⁻¹) * Q := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (M * M⁻¹) * Q := rfl
      _ = Q := by rw [hMinv, Matrix.one_mul]
  rw [lmmseErrorCov_def]
  change Q - Q * M⁻¹ * Q = (η : ℂ) • (M⁻¹ * Q)
  exact sub_eq_of_eq_add' hsplit.symm

/-- Information-form Woodbury identity `lmmseErrorCov Q η = (Q⁻¹ + η⁻¹ • 1)⁻¹` for `Q.PosDef`
and `0 < η`. -/
theorem lmmseErrorCov_eq_inv_add_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) {η : ℝ} (hη : 0 < η) :
    lmmseErrorCov Q η = (Q⁻¹ + (η⁻¹ : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ := by
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hηPos : (0 : ℂ) < (η : ℂ) := Complex.pos_iff.mpr ⟨by simpa using hη, by simp⟩
  have hPη : ((η : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul hηPos
  have hW := hQ.woodbury_inv_eq_sub' hPη (1 : Matrix ι ι ℂ)
  have hηInv : ((η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = (η⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hηC, one_smul]
  simp only [Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mul, hηInv] at hW
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  have hmul : Q * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * Q =
      Q - ((η⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) + Q⁻¹)⁻¹ := by
    calc
      Q * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * Q
          = Q * (Q⁻¹ - Q⁻¹ * ((η⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) + Q⁻¹)⁻¹ * Q⁻¹) * Q := by
            rw [hW]
      _ = Q * (Q⁻¹ * Q) -
            (Q * Q⁻¹) * ((η⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) + Q⁻¹)⁻¹ * (Q⁻¹ * Q) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Q - ((η⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) + Q⁻¹)⁻¹ := by
            rw [hQinvQ, hQQinv, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [lmmseErrorCov_def, hmul, sub_sub_cancel, add_comm]

/-- For any Hermitian matrix `Q` and real `η`, `lmmseErrorCov Q η` is Hermitian. -/
theorem isHermitian_lmmseErrorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (η : ℝ) :
    (lmmseErrorCov Q η).IsHermitian := by
  rw [Matrix.IsHermitian, lmmseErrorCov_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hQ.eq]
  simp [Matrix.mul_assoc]

/-- For any Hermitian positive-semidefinite spatial covariance `Q` and `0 < η`, `lmmseErrorCov Q η`
is Hermitian positive semidefinite. -/
theorem posSemidef_lmmseErrorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (lmmseErrorCov Q η).PosSemidef := by
  let M : Matrix ι ι ℂ := Q + (η : ℂ) • (1 : Matrix ι ι ℂ)
  have hM : M.PosDef := posDef_cov_add_smul_one hQ hη
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinv_self : (M⁻¹)ᴴ = M⁻¹ := hM.inv.isHermitian.eq
  have hQ_self : Qᴴ = Q := hQ.isHermitian.eq
  have hη2_nonneg : (0 : ℂ) ≤ ((η ^ 2 : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact sq_nonneg η, by rw [Complex.ofReal_im]⟩
  have hη_nonneg : (0 : ℂ) ≤ (η : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hη.le, by rw [Complex.ofReal_im]⟩
  have hterm1 : (((η ^ 2 : ℝ) : ℂ) • (M⁻¹ * Q * (M⁻¹)ᴴ)).PosSemidef :=
    (hQ.mul_mul_conjTranspose_same M⁻¹).smul hη2_nonneg
  have hterm2 : ((η : ℂ) • ((Q * M⁻¹)ᴴ * (Q * M⁻¹))).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self (Q * M⁻¹)).smul hη_nonneg
  have heq : lmmseErrorCov Q η =
      ((η ^ 2 : ℝ) : ℂ) • (M⁻¹ * Q * (M⁻¹)ᴴ) + (η : ℂ) • ((Q * M⁻¹)ᴴ * (Q * M⁻¹)) := by
    rw [lmmseErrorCov_eq_smul_inv_mul hQ hη, hMinv_self, Matrix.conjTranspose_mul, hQ_self,
      hMinv_self]
    have hsum :
        ((η ^ 2 : ℝ) : ℂ) • (M⁻¹ * Q * M⁻¹) + (η : ℂ) • (M⁻¹ * Q * (Q * M⁻¹)) =
        (η : ℂ) • (M⁻¹ * Q * ((η : ℂ) • (1 : Matrix ι ι ℂ) + Q) * M⁻¹) := by
      rw [Complex.ofReal_pow, sq, mul_smul, ← smul_add]
      congr 1
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [hsum]
    have hMcomm : (η : ℂ) • (1 : Matrix ι ι ℂ) + Q = M := add_comm _ _
    rw [hMcomm, Matrix.mul_assoc (M⁻¹ * Q) M M⁻¹, Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one]
  rw [heq]
  exact hterm1.add hterm2

/-- Loewner upper bound `lmmseErrorCov Q η ≼ Q`: for any Hermitian positive-semidefinite covariance
`Q` and `0 < η`, `Q - lmmseErrorCov Q η` is positive semidefinite. -/
theorem posSemidef_sub_lmmseErrorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (Q - lmmseErrorCov Q η).PosSemidef := by
  have hM_inv_psd : (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹.PosSemidef :=
    (posDef_cov_add_smul_one hQ hη).inv.posSemidef
  rw [lmmseErrorCov_def, sub_sub_cancel]
  simpa [hQ.isHermitian.eq] using hM_inv_psd.mul_mul_conjTranspose_same Q

/-- Instantaneous CSI (iCSI) asymptotic regime: for any Hermitian positive-semidefinite spatial
covariance `Q`, as `η → 0⁺`, `lmmseErrorCov Q η → 0`. -/
theorem tendsto_lmmseErrorCov_iCSI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) :
    Tendsto (fun η : ℝ ↦ lmmseErrorCov Q η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let U := hQ.isHermitian.eigenvectorUnitary
  let u : Matrix ι ι ℂ := U
  let ustar : Matrix ι ι ℂ := star U
  let ev : ι → ℝ := hQ.isHermitian.eigenvalues
  have hu1 : u * ustar = 1 := Unitary.coe_mul_star_self U
  have hu2 : ustar * u = 1 := Unitary.coe_star_mul_self U
  have hev : ∀ i, 0 ≤ ev i := hQ.eigenvalues_nonneg
  let diagC (f : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (f i : ℂ))
  have hdiag_add : ∀ f g : ι → ℝ, diagC f + diagC g = diagC (fun i ↦ f i + g i) := by
    intro f g; ext i j; by_cases h : i = j <;> simp [diagC, h]
  have hdiag_sub : ∀ f g : ι → ℝ, diagC f - diagC g = diagC (fun i ↦ f i - g i) := by
    intro f g; ext i j; by_cases h : i = j <;> simp [diagC, h]
  have hdiag_mul : ∀ f g : ι → ℝ, diagC f * diagC g = diagC (fun i ↦ f i * g i) := by
    intro f g; ext i j; by_cases h : i = j <;> simp [diagC, h]
  have hconj_mul : ∀ f g : ι → ℝ,
      (u * diagC f * ustar) * (u * diagC g * ustar) = u * diagC (fun i ↦ f i * g i) * ustar := by
    intro f g
    calc
      (u * diagC f * ustar) * (u * diagC g * ustar)
          = u * diagC f * (ustar * u) * diagC g * ustar := by simp only [Matrix.mul_assoc]
      _ = u * (diagC f * diagC g) * ustar := by
            rw [hu2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = u * diagC (fun i ↦ f i * g i) * ustar := by rw [hdiag_mul]
  have hspec : Q = u * diagC ev * ustar := by
    have hs := hQ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hev_eq : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      lmmseErrorCov Q η = u * diagC (fun i ↦ η * ev i / (ev i + η)) * ustar := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hsmul_one : (η : ℂ) • (1 : Matrix ι ι ℂ) = u * diagC (fun _ ↦ η) * ustar := by
      have hd : diagC (fun _ ↦ η) = (η : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; by_cases h : i = j <;> simp [diagC, h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu1]
    have hM : Q + (η : ℂ) • (1 : Matrix ι ι ℂ) = u * diagC (fun i ↦ ev i + η) * ustar := by
      rw [hspec, hsmul_one, ← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]
    have hMinv : (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
        u * diagC (fun i ↦ (ev i + η)⁻¹) * ustar := by
      rw [hM]
      apply Matrix.inv_eq_right_inv
      rw [hconj_mul]
      have h1 : diagC (fun i ↦ (ev i + η) * (ev i + η)⁻¹) = 1 := by
        ext i j
        by_cases h : i = j
        · subst h
          have hpos : ev i + η ≠ 0 := (add_pos_of_nonneg_of_pos (hev i) hη).ne'
          simp [diagC, hpos]
        · simp [diagC, h]
      rw [h1, Matrix.mul_one, hu1]
    rw [lmmseErrorCov_def, hMinv, hspec, hconj_mul, hconj_mul, ← Matrix.sub_mul, ← Matrix.mul_sub,
      hdiag_sub]
    congr 2
    congr 1
    funext i
    have hpos : ev i + η ≠ 0 := (add_pos_of_nonneg_of_pos (hev i) hη).ne'
    field_simp [hpos]
    ring
  have hdiag_lim : Tendsto (fun η : ℝ ↦ diagC (fun i ↦ η * ev i / (ev i + η)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : Matrix ι ι ℂ)) := by
    change Tendsto (fun η : ℝ ↦ fun i j : ι ↦ diagC (fun k ↦ η * ev k / (ev k + η)) i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ _ ↦ (0 : ℂ)))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [diagC, Matrix.diagonal_apply_eq]
      have hlim_real : Tendsto (fun η : ℝ ↦ η * ev i / (ev i + η))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hlo : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ η * ev i / (ev i + η) := by
          filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          exact div_nonneg (mul_nonneg hη.le (hev i)) (add_pos_of_nonneg_of_pos (hev i) hη).le
        have hhi : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), η * ev i / (ev i + η) ≤ η := by
          filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (hev i) hη)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη.le) hη.le
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlo hhi
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real
    · simp [diagC, hij]
  have hcont : Continuous (fun M : Matrix ι ι ℂ ↦ u * M * ustar) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hmul_lim : Tendsto (fun η : ℝ ↦ u * diagC (fun i ↦ η * ev i / (ev i + η)) * ustar)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (u * (0 : Matrix ι ι ℂ) * ustar)) :=
    hcont.continuousAt.tendsto.comp hdiag_lim
  rw [Matrix.mul_zero, Matrix.zero_mul] at hmul_lim
  exact hmul_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Statistical CSI (sCSI) asymptotic regime: for any matrix `Q`, as `η → +∞`,
`lmmseErrorCov Q η → Q`. -/
theorem tendsto_lmmseErrorCov_sCSI {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) :
    Tendsto (fun η : ℝ ↦ lmmseErrorCov Q η) atTop (nhds Q) := by
  let f : ℝ → Matrix ι ι ℂ := fun t ↦ (1 : Matrix ι ι ℂ) + (t : ℂ) • Q
  have hf_cont : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hf0_det : (f 0).det ≠ 0 := by simp [f]
  have hinv_cont : ContinuousAt (fun t : ℝ ↦ (f t)⁻¹) 0 :=
    (_root_.continuousAt_matrix_inv (f 0)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hf0_det)).comp hf_cont.continuousAt
  have hdet_ne : ∀ᶠ t : ℝ in nhds 0, (f t).det ≠ 0 := by
    have hdet_cont : ContinuousAt (fun t : ℝ ↦ (f t).det) 0 :=
      continuous_id.matrix_det.continuousAt.comp hf_cont.continuousAt
    exact hdet_cont.eventually_ne hf0_det
  have hinv_eq : ∀ᶠ η : ℝ in atTop,
      (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = (η⁻¹ : ℂ) • (f η⁻¹)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_inv_atTop_zero.eventually hdet_ne] with
      η hη hdet
    have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    have hfac : Q + (η : ℂ) • (1 : Matrix ι ι ℂ) = (η : ℂ) • f η⁻¹ := by
      simp only [f, smul_add, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hηC, one_smul,
        add_comm]
    rw [hfac]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hηC, one_smul]
    exact Matrix.mul_nonsing_inv (f η⁻¹) (Ne.isUnit hdet)
  have hinv_lim : Tendsto (fun η : ℝ ↦ (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) atTop (nhds 0) := by
    have hf_lim : Tendsto (fun η : ℝ ↦ (f η⁻¹)⁻¹) atTop (nhds (1 : Matrix ι ι ℂ)) := by
      have hf0_inv : (f 0)⁻¹ = 1 := by simp [f]
      rw [← hf0_inv]
      exact hinv_cont.tendsto.comp tendsto_inv_atTop_zero
    have hη_lim : Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹) atTop (nhds (0 : ℂ)) := by
      have h1 : Tendsto (fun η : ℝ ↦ ((η⁻¹ : ℝ) : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
      simp_rw [Complex.ofReal_inv, Complex.ofReal_zero] at h1
      exact h1
    have hprod : Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹ • (f η⁻¹)⁻¹) atTop
        (nhds ((0 : ℂ) • (1 : Matrix ι ι ℂ))) := hη_lim.smul hf_lim
    simpa using hprod.congr' (hinv_eq.mono fun _ h ↦ h.symm)
  have hfull : Tendsto (fun η : ℝ ↦ Q - Q * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * Q)
      atTop (nhds (Q - Q * (0 : Matrix ι ι ℂ) * Q)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hinv_lim).mul tendsto_const_nhds)
  simpa [lmmseErrorCov_def] using hfull

end Papers.arxiv_2309_06325
