module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2309_06325.HermitianCalculus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Core Definitions for STIN Rate-Splitting Precoding (`arXiv:2309.06325v4`, Section II)

Canonical mathematical definitions for the network geometry, physical link budget, uniform planar
array (UPA) steering vectors, Rician satellite and Rayleigh terrestrial channel laws, linear MMSE
CSIT estimation error covariances, 1-layer Rate-Splitting (RS) transmit/receive signal model, and
instantaneous and imperfect-CSIT lower-bound spectral efficiencies (Problem `P₁`) from Section II
of `arXiv:2309.06325v4` under standard Lean axioms.

## Main declarations

- **Network & link budget**: `totalUsers`, `satCoverageUsers`, `wavelength`, `noiseVariance`,
  `satPathGain`, `bsPathGain`, `noiseOverPilotEnergy`
- **UPA & channel model**: `upaHorizSteering`, `upaVertSteering`, `upaSteeringVec`,
  `upaSteeringCov`, `ricianGainMeasure`, `satChannelSample`, `satSpatialCov`,
  `rayleighPathMeasure`, `bsChannelSample`, `bsSpatialCov`, `lmmseErrorCov`
- **Signals & spectral efficiencies**: `txSignalSat`, `txSignalBs`, `rxSignalTu`, `rxSignalSu`,
  `sinrCommonTu`, `sinrCommonSu`, `sinrPrivateTu`, `sinrPrivateSu`, `rateCommonTu`,
  `rateCommonSu`, `rateCommon`, `ratePrivateTu`, `ratePrivateSu`, `rateCommonTuLb`,
  `rateCommonSuLb`, `ratePrivateTuLb`, `ratePrivateSuLb`, `commonDecoderFinset`, `sumRateLbP1`

## Source correspondence

- `main.tex` (`arXiv:2309.06325v4`), Sections II-A–II-D
  (lines 240–507).

## Formalization Notes

In `arXiv:2309.06325v4`, Eq. (12) (line 418), Eq. (19) (line 462), and Eq. (20) (line 464)
divide numerator and denominator by `P_s` (putting `P_t / P_s` on BS terms and `σ² / P_s` on
noise), consistent with `s_c, s_{p,i} ~ CN(0, P_s)` and `m_j ~ CN(0, P_t)` in Eq. (10)
(line 396). Here `sinrCommonTu` and `rateCommonTuLb` normalize uniformly by `P_t` (placing
`P_s / P_t` on satellite terms and `σ² / P_t` on noise), which is algebraically identical for
`P_s, P_t ≠ 0` (`sinrCommonTu_eq_v4`, `rateCommonTuLb_eq_v4` in `StinGpi`).
-/

public section

namespace Papers.arxiv_2309_06325

open Finset Matrix MeasureTheory

/-! ### 1. Network Counts and Physical Link Budget (Sections II-A & II-B) -/

/-- Total number of users `K = K_s + K_t` in the STIN (Section II-A, line 250). -/
def totalUsers (K_s K_t : ℕ) : ℕ := K_s + K_t

theorem totalUsers_def (K_s K_t : ℕ) : totalUsers K_s K_t = K_s + K_t := by rfl

@[simp] theorem totalUsers_eq (K_s K_t : ℕ) : totalUsers K_s K_t = K_s + K_t := by rfl

/-- Total number of users `K^{sat} = |K_t^{int}| + K_s` in the LEO satellite coverage area
(Section II-A, line 255). -/
def satCoverageUsers {K_t : ℕ} (K_t_int : Finset (Fin K_t)) (K_s : ℕ) : ℕ :=
  K_t_int.card + K_s

theorem satCoverageUsers_def {K_t : ℕ} (K_t_int : Finset (Fin K_t)) (K_s : ℕ) :
    satCoverageUsers K_t_int K_s = K_t_int.card + K_s := by rfl

@[simp] theorem satCoverageUsers_eq {K_t : ℕ} (K_t_int : Finset (Fin K_t)) (K_s : ℕ) :
    satCoverageUsers K_t_int K_s = K_t_int.card + K_s := by rfl

/-- Carrier wavelength `λ = c / f_c`. -/
noncomputable def wavelength (c f_c : ℝ) : ℝ := c / f_c

theorem wavelength_def (c f_c : ℝ) : wavelength c f_c = c / f_c := by rfl

@[simp] theorem wavelength_eq (c f_c : ℝ) : wavelength c f_c = c / f_c := by rfl

/-- Receiver thermal noise power `σ² = k_B * T_n * B_w`. -/
noncomputable def noiseVariance (k_B T_n B_w : ℝ) : ℝ := k_B * T_n * B_w

theorem noiseVariance_def (k_B T_n B_w : ℝ) :
    noiseVariance k_B T_n B_w = k_B * T_n * B_w := by rfl

@[simp] theorem noiseVariance_eq (k_B T_n B_w : ℝ) :
    noiseVariance k_B T_n B_w = k_B * T_n * B_w := by rfl

/-- Satellite free-space path gain `α_u = (G_sat G_u / (k_B T_n B_w)) (c / (4 π f_c d_0))²`
(Section II-B.1, line 300). -/
noncomputable def satPathGain (G_sat G_u k_B T_n B_w c f_c d_0 : ℝ) : ℝ :=
  (G_sat * G_u / (k_B * T_n * B_w)) * (c / (4 * Real.pi * f_c * d_0)) ^ 2

theorem satPathGain_def (G_sat G_u k_B T_n B_w c f_c d_0 : ℝ) :
    satPathGain G_sat G_u k_B T_n B_w c f_c d_0 =
      (G_sat * G_u / (k_B * T_n * B_w)) * (c / (4 * Real.pi * f_c * d_0)) ^ 2 := by rfl

/-- Terrestrial path gain `β_k = (G_bs G_k / (k_B T_n B_w)) (c / (4 π f_c))² (1 / d_k)^ρ`
(Section II-B.2, line 334). -/
noncomputable def bsPathGain (G_bs G_k k_B T_n B_w c f_c dist ρ : ℝ) : ℝ :=
  (G_bs * G_k / (k_B * T_n * B_w)) * (c / (4 * Real.pi * f_c)) ^ 2 * (1 / dist) ^ ρ

theorem bsPathGain_def (G_bs G_k k_B T_n B_w c f_c dist ρ : ℝ) :
    bsPathGain G_bs G_k k_B T_n B_w c f_c dist ρ =
      (G_bs * G_k / (k_B * T_n * B_w)) * (c / (4 * Real.pi * f_c)) ^ 2 * (1 / dist) ^ ρ := by rfl

/-- Effective CSIT estimation noise-to-pilot-energy ratio `η = σ² / (τ p^{pi})` (Eqs. (7)–(9)). -/
noncomputable def noiseOverPilotEnergy (σ_sq τ p_pi : ℝ) : ℝ := σ_sq / (τ * p_pi)

theorem noiseOverPilotEnergy_def (σ_sq τ p_pi : ℝ) :
    noiseOverPilotEnergy σ_sq τ p_pi = σ_sq / (τ * p_pi) := by rfl

@[simp] theorem noiseOverPilotEnergy_eq (σ_sq τ p_pi : ℝ) :
    noiseOverPilotEnergy σ_sq τ p_pi = σ_sq / (τ * p_pi) := by rfl

/-! ### 2. UPA Steering Vectors, Fading Measures, and LMMSE Error Covariance (Section II-B) -/

/-- Horizontal UPA steering vector `a_h(θ, φ, d_1) ∈ ℂ^n` (lines 313, 335). -/
noncomputable def upaHorizSteering (n : ℕ) (lam d₁ theta phi : ℝ) : Fin n → ℂ :=
  fun i ↦
    Complex.exp
      (Complex.I *
        (((2 * Real.pi / lam) * (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) *
          d₁ * Real.sin theta * Real.cos phi : ℝ) : ℂ))

theorem upaHorizSteering_def (n : ℕ) (lam d₁ theta phi : ℝ) :
    upaHorizSteering n lam d₁ theta phi = fun (i : Fin n) ↦
      Complex.exp
        (Complex.I *
          (((2 * Real.pi / lam) * (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) *
            d₁ * Real.sin theta * Real.cos phi : ℝ) : ℂ)) := by rfl

@[simp] theorem upaHorizSteering_apply (n : ℕ) (lam d₁ theta phi : ℝ) (i : Fin n) :
    upaHorizSteering n lam d₁ theta phi i =
      Complex.exp
        (Complex.I *
          (((2 * Real.pi / lam) * (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) *
            d₁ * Real.sin theta * Real.cos phi : ℝ) : ℂ)) := by rfl

/-- Vertical UPA steering vector `a_v(θ, d_2) ∈ ℂ^n` (lines 313, 335). -/
noncomputable def upaVertSteering (n : ℕ) (lam d₂ theta : ℝ) : Fin n → ℂ :=
  fun i ↦
    Complex.exp
      (Complex.I *
        (((2 * Real.pi / lam) * (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) *
          d₂ * Real.cos theta : ℝ) : ℂ))

theorem upaVertSteering_def (n : ℕ) (lam d₂ theta : ℝ) :
    upaVertSteering n lam d₂ theta = fun (i : Fin n) ↦
      Complex.exp
        (Complex.I *
          (((2 * Real.pi / lam) * (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) *
            d₂ * Real.cos theta : ℝ) : ℂ)) := by rfl

@[simp] theorem upaVertSteering_apply (n : ℕ) (lam d₂ theta : ℝ) (i : Fin n) :
    upaVertSteering n lam d₂ theta i =
      Complex.exp
        (Complex.I *
          (((2 * Real.pi / lam) * (((i : ℕ) : ℝ) - ((n : ℝ) - 1) / 2) *
            d₂ * Real.cos theta : ℝ) : ℂ)) := by rfl

/-- Full 2D UPA array response vector `a(θ, φ, D) = a_h(θ, φ, d_1) ⊗ a_v(θ, d_2)`
(Eq. (3), line 306). -/
noncomputable def upaSteeringVec (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    Fin n₁ × Fin n₂ → ℂ :=
  fun ij ↦ upaHorizSteering n₁ lam d₁ theta phi ij.1 * upaVertSteering n₂ lam d₂ theta ij.2

theorem upaSteeringVec_def (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi = fun ij ↦
      upaHorizSteering n₁ lam d₁ theta phi ij.1 *
        upaVertSteering n₂ lam d₂ theta ij.2 := by rfl

@[simp] theorem upaSteeringVec_apply (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ)
    (ij : Fin n₁ × Fin n₂) :
    upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij =
      upaHorizSteering n₁ lam d₁ theta phi ij.1 *
        upaVertSteering n₂ lam d₂ theta ij.2 := by rfl

/-- Rank-one outer-product matrix `a(θ, φ, D) a(θ, φ, D)ᴴ` of a 2D UPA steering vector. -/
noncomputable def upaSteeringCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ :=
  Matrix.vecMulVec (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi)
    (star (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi))

theorem upaSteeringCov_def (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) :
    upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi =
      Matrix.vecMulVec (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi)
        (star (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi)) := by rfl

@[simp] theorem upaSteeringCov_apply (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ)
    (ij kl : Fin n₁ × Fin n₂) :
    upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi ij kl =
      upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij *
        star (upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi kl) := by rfl

/-- Rician fading gain measure `CN(√(κ α / (1 + κ)), α / (1 + κ))` on `Fin 1 → ℂ` (line 300). -/
noncomputable def ricianGainMeasure (κ α : ℝ) : Measure (Fin 1 → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (fun _ ↦ (Real.sqrt (κ * α / (1 + κ)) : ℂ))
    (Matrix.diagonal (fun _ ↦ ((α / (1 + κ) : ℝ) : ℂ)))

theorem ricianGainMeasure_def (κ α : ℝ) :
    ricianGainMeasure κ α =
      TauCeti.Probability.properComplexGaussianMeasure
        (fun _ ↦ (Real.sqrt (κ * α / (1 + κ)) : ℂ))
        (Matrix.diagonal (fun _ ↦ ((α / (1 + κ) : ℝ) : ℂ))) := by rfl

/-- Effective LoS satellite channel vector `g_u = g̃_u a(θ_u, φ_u, D^{sat})` (Eqs. (2), (4)). -/
noncomputable def satChannelSample (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ)
    (g : Fin 1 → ℂ) : Fin n₁ × Fin n₂ → ℂ :=
  g 0 • upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi

theorem satChannelSample_def (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) (g : Fin 1 → ℂ) :
    satChannelSample n₁ n₂ lam d₁ d₂ theta phi g =
      g 0 • upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi := by rfl

@[simp] theorem satChannelSample_apply (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi : ℝ) (g : Fin 1 → ℂ)
    (ij : Fin n₁ × Fin n₂) :
    satChannelSample n₁ n₂ lam d₁ d₂ theta phi g ij =
      g 0 * upaSteeringVec n₁ n₂ lam d₁ d₂ theta phi ij := by rfl

/-- Satellite spatial covariance matrix `Q_u = α_u a(θ_u, φ_u, D^{sat}) a(...)ᴴ` (line 356). -/
noncomputable def satSpatialCov (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi α : ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ :=
  (α : ℂ) • upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi

theorem satSpatialCov_def (n₁ n₂ : ℕ) (lam d₁ d₂ theta phi α : ℝ) :
    satSpatialCov n₁ n₂ lam d₁ d₂ theta phi α =
      (α : ℂ) • upaSteeringCov n₁ n₂ lam d₁ d₂ theta phi := by rfl

/-- Independent Rayleigh NLoS path gain measure `CN(0, β I_L)` on `Fin L → ℂ` (line 334). -/
noncomputable def rayleighPathMeasure (L : ℕ) (β : ℝ) : Measure (Fin L → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (Matrix.diagonal (fun _ : Fin L ↦ (β : ℂ)))

theorem rayleighPathMeasure_def (L : ℕ) (β : ℝ) :
    rayleighPathMeasure L β =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal (fun _ : Fin L ↦ (β : ℂ))) := by rfl

/-- Terrestrial multi-path NLoS channel vector `h_k = (1 / √L) ∑_ℓ h_{k,ℓ} a_ℓ` (Eq. (5)). -/
noncomputable def bsChannelSample (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (h : Fin L → ℂ) : Fin n₁ × Fin n₂ → ℂ :=
  ((1 / Real.sqrt L : ℝ) : ℂ) •
    ∑ ℓ : Fin L, h ℓ • upaSteeringVec n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ)

theorem bsChannelSample_def (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (h : Fin L → ℂ) :
    bsChannelSample n₁ n₂ L lam d₁ d₂ theta phi h =
      ((1 / Real.sqrt L : ℝ) : ℂ) •
        ∑ ℓ : Fin L, h ℓ • upaSteeringVec n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ) := by rfl

/-- Terrestrial spatial covariance matrix `R_k^{bs} = (β_k / L_t) ∑_ℓ a_ℓ a_ℓᴴ` (line 356). -/
noncomputable def bsSpatialCov (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (β : ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ :=
  ((β / (L : ℝ) : ℝ) : ℂ) •
    ∑ ℓ : Fin L, upaSteeringCov n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ)

theorem bsSpatialCov_def (n₁ n₂ L : ℕ) (lam d₁ d₂ : ℝ)
    (theta phi : Fin L → ℝ) (β : ℝ) :
    bsSpatialCov n₁ n₂ L lam d₁ d₂ theta phi β =
      ((β / (L : ℝ) : ℝ) : ℂ) •
        ∑ ℓ : Fin L, upaSteeringCov n₁ n₂ lam d₁ d₂ (theta ℓ) (phi ℓ) := by rfl

/-- Linear MMSE CSIT estimation error covariance `Ψ(Q, η) = Q - Q (Q + η I)⁻¹ Q` (Eqs. (7)–(9)).
-/
noncomputable def lmmseErrorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (η : ℝ) : Matrix ι ι ℂ :=
  Q - Q * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * Q

theorem lmmseErrorCov_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (η : ℝ) :
    lmmseErrorCov Q η = Q - Q * (Q + (η : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * Q := by rfl

/-! ### 3. Signal Model, Instantaneous Rates & Lower Bounds (Sections II-C & II-D) -/

/-- LEO satellite 1-layer RS transmit signal `x^{sat} = f_c s_c + ∑_i f_{p,i} s_{p,i}` (line 382).
-/
def txSignalSat {M : Type*} {K_s : ℕ} (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c : ℂ) (s_p : Fin K_s → ℂ) : M → ℂ :=
  s_c • f_c + ∑ i : Fin K_s, s_p i • f_p i

theorem txSignalSat_def {M : Type*} {K_s : ℕ} (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (s_c : ℂ) (s_p : Fin K_s → ℂ) :
    txSignalSat f_c f_p s_c s_p = s_c • f_c + ∑ i : Fin K_s, s_p i • f_p i := by rfl

/-- Terrestrial BS unicast transmit signal `x^{bs} = ∑_j v_j m_j` (line 390). -/
def txSignalBs {N : Type*} {K_t : ℕ} (v : Fin K_t → N → ℂ) (m : Fin K_t → ℂ) : N → ℂ :=
  ∑ j : Fin K_t, m j • v j

theorem txSignalBs_def {N : Type*} {K_t : ℕ} (v : Fin K_t → N → ℂ) (m : Fin K_t → ℂ) :
    txSignalBs v m = ∑ j : Fin K_t, m j • v j := by rfl

/-- Received baseband signal `y_k = h_kᴴ x^{bs} + z_kᴴ x^{sat} + n_k` at TU `k` (Eq. (10)). -/
def rxSignalTu {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (v : Fin K_t → N → ℂ) (s_c : ℂ) (s_p : Fin K_s → ℂ) (m : Fin K_t → ℂ) (n_k : ℂ) : ℂ :=
  star h_k ⬝ᵥ txSignalBs v m + star z_k ⬝ᵥ txSignalSat f_c f_p s_c s_p + n_k

theorem rxSignalTu_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (v : Fin K_t → N → ℂ) (s_c : ℂ) (s_p : Fin K_s → ℂ) (m : Fin K_t → ℂ) (n_k : ℂ) :
    rxSignalTu h_k z_k f_c f_p v s_c s_p m n_k =
      star h_k ⬝ᵥ txSignalBs v m + star z_k ⬝ᵥ txSignalSat f_c f_p s_c s_p + n_k := by rfl

/-- Received baseband signal `y_u = g_uᴴ x^{sat} + n_u` at SU `u` (Eq. (11)). -/
def rxSignalSu {M : Type*} [Fintype M] {K_s : ℕ} (g_u : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (s_c : ℂ) (s_p : Fin K_s → ℂ) (n_u : ℂ) : ℂ :=
  star g_u ⬝ᵥ txSignalSat f_c f_p s_c s_p + n_u

theorem rxSignalSu_def {M : Type*} [Fintype M] {K_s : ℕ} (g_u : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (s_c : ℂ) (s_p : Fin K_s → ℂ) (n_u : ℂ) :
    rxSignalSu g_u f_c f_p s_c s_p n_u = star g_u ⬝ᵥ txSignalSat f_c f_p s_c s_p + n_u := by rfl

/-- Instantaneous SINR of the common stream `s_c` at interfered TU `k` with exact `P_s / P_t`
power ratio from Eq. (10) (`P_t`-normalized; equivalent to Eq. (12), line 418). -/
noncomputable def sinrCommonTu {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  ((P_s / P_t) * ‖star z_k ⬝ᵥ f_c‖ ^ 2) /
    ((∑ j : Fin K_t, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
      (P_s / P_t) * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_t)

theorem sinrCommonTu_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    sinrCommonTu P_s P_t σ_sq h_k z_k f_c f_p v =
      ((P_s / P_t) * ‖star z_k ⬝ᵥ f_c‖ ^ 2) /
        ((∑ j : Fin K_t, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
          (P_s / P_t) * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_t) := by rfl

/-- Instantaneous SINR of the common stream `s_c` at SU `u` (Eq. (13), line 419). -/
noncomputable def sinrCommonSu {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) : ℝ :=
  ‖star g_u ⬝ᵥ f_c‖ ^ 2 / ((∑ i : Fin K_s, ‖star g_u ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_s)

theorem sinrCommonSu_def {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    sinrCommonSu P_s σ_sq g_u f_c f_p =
      ‖star g_u ⬝ᵥ f_c‖ ^ 2 / ((∑ i : Fin K_s, ‖star g_u ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_s) := by rfl

/-- Instantaneous SINR of private stream `m_k` at TU `k` after SIC (Eq. (14), line 434). -/
noncomputable def sinrPrivateTu {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (v : Fin K_t → N → ℂ) (k : Fin K_t) : ℝ :=
  ‖star h_k ⬝ᵥ v k‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase k, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
      (P_s / P_t) * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_t)

theorem sinrPrivateTu_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (v : Fin K_t → N → ℂ) (k : Fin K_t) :
    sinrPrivateTu P_s P_t σ_sq h_k z_k f_p v k =
      ‖star h_k ⬝ᵥ v k‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, ‖star h_k ⬝ᵥ v j‖ ^ 2) +
          (P_s / P_t) * (∑ i : Fin K_s, ‖star z_k ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_t) := by rfl

/-- Instantaneous SINR of private stream `s_{p,u}` at SU `u` after SIC (Eq. (16), line 442). -/
noncomputable def sinrPrivateSu {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_p : Fin K_s → M → ℂ) (u : Fin K_s) : ℝ :=
  ‖star g_u ⬝ᵥ f_p u‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase u, ‖star g_u ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_s)

theorem sinrPrivateSu_def {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_p : Fin K_s → M → ℂ) (u : Fin K_s) :
    sinrPrivateSu P_s σ_sq g_u f_p u =
      ‖star g_u ⬝ᵥ f_p u‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase u, ‖star g_u ⬝ᵥ f_p i‖ ^ 2) + σ_sq / P_s) := by rfl

/-- Instantaneous common-stream spectral efficiency `R_{c,k}(F, V) = log₂(1 + SINR_{c,k})`
(Section II-D.1, line 422). -/
noncomputable def rateCommonTu {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  Real.logb 2 (1 + sinrCommonTu P_s P_t σ_sq h_k z_k f_c f_p v)

theorem rateCommonTu_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    rateCommonTu P_s P_t σ_sq h_k z_k f_c f_p v =
      Real.logb 2 (1 + sinrCommonTu P_s P_t σ_sq h_k z_k f_c f_p v) := by rfl

/-- Instantaneous common-stream spectral efficiency `R_{c,u}(F) = log₂(1 + SINR_{c,u})`
(Section II-D.1, line 422). -/
noncomputable def rateCommonSu {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) : ℝ :=
  Real.logb 2 (1 + sinrCommonSu P_s σ_sq g_u f_c f_p)

theorem rateCommonSu_def {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    rateCommonSu P_s σ_sq g_u f_c f_p =
      Real.logb 2 (1 + sinrCommonSu P_s σ_sq g_u f_c f_p) := by rfl

/-- Canonical common-stream decoder index set `(K_t^{int} ⊕ Fin K_s)` of cardinality `K^{sat}`. -/
def commonDecoderFinset {K_t K_s : ℕ} (K_t_int : Finset (Fin K_t)) :
    Finset (Fin K_t ⊕ Fin K_s) :=
  K_t_int.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ : Finset (Fin K_s)).map ⟨Sum.inr, Sum.inr_injective⟩

theorem commonDecoderFinset_def {K_t K_s : ℕ} (K_t_int : Finset (Fin K_t)) :
    commonDecoderFinset (K_s := K_s) K_t_int =
      K_t_int.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin K_s)).map ⟨Sum.inr, Sum.inr_injective⟩ := by rfl

/-- Instantaneous decodable common-stream spectral efficiency
`R_c(F, V) = min_{k ∈ K_t^{int}, u ∈ K_s} {R_{c,k}(F, V), R_{c,u}(F)}` (line 425). -/
noncomputable def rateCommon {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq : ℝ) (g : Fin K_s → M → ℂ) (z : Fin K_t → M → ℂ) (h : Fin K_t → N → ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
    (Sum.elim
      (fun k ↦ rateCommonTu P_s P_t σ_sq (h k) (z k) f_c f_p v)
      (fun u ↦ rateCommonSu P_s σ_sq (g u) f_c f_p))

theorem rateCommon_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq : ℝ) (g : Fin K_s → M → ℂ) (z : Fin K_t → M → ℂ) (h : Fin K_t → N → ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    rateCommon K_t_int hDec P_s P_t σ_sq g z h f_c f_p v =
      (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
        (Sum.elim
          (fun k ↦ rateCommonTu P_s P_t σ_sq (h k) (z k) f_c f_p v)
          (fun u ↦ rateCommonSu P_s σ_sq (g u) f_c f_p)) := by rfl

/-- Instantaneous private-stream spectral efficiency `R_{p,k}(F, V) = log₂(1 + SINR_{p,k})`
(Section II-D.1, line 444). -/
noncomputable def ratePrivateTu {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (v : Fin K_t → N → ℂ) (k : Fin K_t) : ℝ :=
  Real.logb 2 (1 + sinrPrivateTu P_s P_t σ_sq h_k z_k f_p v k)

theorem ratePrivateTu_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_k : N → ℂ) (z_k : M → ℂ) (f_p : Fin K_s → M → ℂ)
    (v : Fin K_t → N → ℂ) (k : Fin K_t) :
    ratePrivateTu P_s P_t σ_sq h_k z_k f_p v k =
      Real.logb 2 (1 + sinrPrivateTu P_s P_t σ_sq h_k z_k f_p v k) := by rfl

/-- Instantaneous private-stream spectral efficiency `R_{p,u}(F) = log₂(1 + SINR_{p,u})`
(Section II-D.1, line 444). -/
noncomputable def ratePrivateSu {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_p : Fin K_s → M → ℂ) (u : Fin K_s) : ℝ :=
  Real.logb 2 (1 + sinrPrivateSu P_s σ_sq g_u f_p u)

theorem ratePrivateSu_def {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_u : M → ℂ) (f_p : Fin K_s → M → ℂ) (u : Fin K_s) :
    ratePrivateSu P_s σ_sq g_u f_p u =
      Real.logb 2 (1 + sinrPrivateSu P_s σ_sq g_u f_p u) := by rfl

/-- Imperfect-CSIT spectral efficiency lower bound `R̄_{c,k}(F, V)` for the common stream at TU `k`
(`P_t`-normalized; algebraically equivalent to Eq. (20), line 464). -/
noncomputable def rateCommonTuLb {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  Real.logb 2 (1 + ((P_s / P_t) * ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2) /
    ((∑ j : Fin K_t, (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
      (P_s / P_t) * hermitianQuadForm Φ_sat_k f_c +
      (P_s / P_t) * (∑ i : Fin K_s,
        (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
      σ_sq / P_t))

theorem rateCommonTuLb_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    rateCommonTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_c f_p v =
      Real.logb 2 (1 + ((P_s / P_t) * ‖star z_hat_k ⬝ᵥ f_c‖ ^ 2) /
        ((∑ j : Fin K_t, (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
          (P_s / P_t) * hermitianQuadForm Φ_sat_k f_c +
          (P_s / P_t) * (∑ i : Fin K_s,
            (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
          σ_sq / P_t)) := by rfl

/-- Imperfect-CSIT spectral efficiency lower bound `R̄_{c,u}(F)` for the common stream at SU `u`
(Eq. (21), line 476). -/
noncomputable def rateCommonSuLb {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) : ℝ :=
  Real.logb 2 (1 + ‖star g_hat_u ⬝ᵥ f_c‖ ^ 2 /
    ((∑ i : Fin K_s, (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
      hermitianQuadForm Ψ_sat_u f_c + σ_sq / P_s))

theorem rateCommonSuLb_def {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    rateCommonSuLb P_s σ_sq g_hat_u Ψ_sat_u f_c f_p =
      Real.logb 2 (1 + ‖star g_hat_u ⬝ᵥ f_c‖ ^ 2 /
        ((∑ i : Fin K_s, (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
          hermitianQuadForm Ψ_sat_u f_c + σ_sq / P_s)) := by rfl

/-- Imperfect-CSIT spectral efficiency lower bound `R̄_{p,k}(F, V)` for private stream `m_k` at
TU `k` (Eq. (22), line 483). -/
noncomputable def ratePrivateTuLb {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) (k : Fin K_t) : ℝ :=
  Real.logb 2 (1 + ‖star h_hat_k ⬝ᵥ v k‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase k,
        (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
      (P_s / P_t) * (∑ i : Fin K_s,
        (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
      hermitianQuadForm Φ_bs_k (v k) + σ_sq / P_t))

theorem ratePrivateTuLb_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) (k : Fin K_t) :
    ratePrivateTuLb P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_p v k =
      Real.logb 2 (1 + ‖star h_hat_k ⬝ᵥ v k‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
            (‖star h_hat_k ⬝ᵥ v j‖ ^ 2 + hermitianQuadForm Φ_bs_k (v j))) +
          (P_s / P_t) * (∑ i : Fin K_s,
            (‖star z_hat_k ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Φ_sat_k (f_p i))) +
          hermitianQuadForm Φ_bs_k (v k) + σ_sq / P_t)) := by rfl

/-- Imperfect-CSIT spectral efficiency lower bound `R̄_{p,u}(F)` for private stream `s_{p,u}` at
SU `u` (Eq. (23), line 486). -/
noncomputable def ratePrivateSuLb {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_p : Fin K_s → M → ℂ) (u : Fin K_s) : ℝ :=
  Real.logb 2 (1 + ‖star g_hat_u ⬝ᵥ f_p u‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase u,
        (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
      hermitianQuadForm Ψ_sat_u (f_p u) + σ_sq / P_s))

theorem ratePrivateSuLb_def {M : Type*} [Fintype M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_p : Fin K_s → M → ℂ) (u : Fin K_s) :
    ratePrivateSuLb P_s σ_sq g_hat_u Ψ_sat_u f_p u =
      Real.logb 2 (1 + ‖star g_hat_u ⬝ᵥ f_p u‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase u,
            (‖star g_hat_u ⬝ᵥ f_p i‖ ^ 2 + hermitianQuadForm Ψ_sat_u (f_p i))) +
          hermitianQuadForm Ψ_sat_u (f_p u) + σ_sq / P_s)) := by rfl

/-- Problem `P₁` sum spectral efficiency lower bound objective (Eq. (24), line 504). -/
noncomputable def sumRateLbP1 {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) : ℝ :=
  (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
      (Sum.elim
        (fun k ↦ rateCommonTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k) f_c f_p v)
        (fun u ↦ rateCommonSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_c f_p)) +
    (∑ u : Fin K_s, ratePrivateSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_p u) +
    (∑ k : Fin K_t, ratePrivateTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k) f_p v k)

theorem sumRateLbP1_def {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ) :
    sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v =
      (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
          (Sum.elim
            (fun k ↦ rateCommonTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k) f_c f_p v)
            (fun u ↦ rateCommonSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_c f_p)) +
        (∑ u : Fin K_s, ratePrivateSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_p u) +
        (∑ k : Fin K_t,
          ratePrivateTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k) f_p v k) := by rfl

end Papers.arxiv_2309_06325
