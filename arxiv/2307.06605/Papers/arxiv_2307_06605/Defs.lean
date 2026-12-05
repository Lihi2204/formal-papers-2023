module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wen Chen, Qingqing Wu,
   Zhendong Li, Xusheng Zhu, Jinhong Yuan, "Intelligent Omni Surfaces assisted Integrated Multi
   Target Sensing and Multi User MIMO Communications", arXiv:2307.06605 (v1),
   https://arxiv.org/abs/2307.06605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_06605/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Core Types and Domain Specifications for IOS-Assisted ISAC Networks

Core types, feasibility predicates, steering/channel definitions, beamformer structures, and
proper complex Gaussian signal ensemble for Zhang et al., *Intelligent Omni Surfaces assisted
Integrated Multi Target Sensing and Multi User MIMO Communications* (`arXiv:2307.06605v1`), under
standard Lean axioms.
-/

public section

namespace InformationTheory

/-- Uniform linear array (ULA) steering vector `m ↦ exp(-i π m u)`. -/
@[expose] noncomputable def steeringVector (u : ℝ) (M : ℕ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * (Real.pi * (m : ℝ) * u : ℝ))

@[simp] theorem steeringVector_apply (u : ℝ) (M : ℕ) (m : Fin M) :
    steeringVector u M m = Complex.exp (-Complex.I * (Real.pi * (m : ℝ) * u : ℝ)) :=
  rfl

theorem norm_steeringVector (u : ℝ) (M : ℕ) (m : Fin M) :
    ‖steeringVector u M m‖ = 1 := by
  rw [steeringVector_apply,
    show -Complex.I * ((Real.pi * (m : ℝ) * u : ℝ) : ℂ) =
      ((-(Real.pi * (m : ℝ) * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

end InformationTheory

namespace Papers.arxiv_2307_06605

/-- Coverage half-space of the intelligent omni surface (IOS): reflective or transmissive side. -/
inductive AreaSide where
  | reflective
  | transmissive
  deriving DecidableEq, Repr

/-- Unit step indicator `δ(x)`: equals `1` if `x > 0` and `0` if `x ≤ 0`. -/
def deltaStep (x : ℤ) : ℕ := if 0 < x then 1 else 0

@[simp, grind =] theorem deltaStep_pos {x : ℤ} (hx : 0 < x) : deltaStep x = 1 := by
  simp [deltaStep, hx]

@[simp, grind =] theorem deltaStep_nonpos {x : ℤ} (hx : x ≤ 0) : deltaStep x = 0 := by
  simp [deltaStep, not_lt.mpr hx]

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

/-- Energy-splitting / mode-switching IOS amplitude and phase allocation across `N` elements. -/
@[ext]
structure IosAllocation (N : ℕ) where
  /-- Reflective amplitude split `α_{n,R} ∈ [0, 1]` for each IOS element `n`. -/
  alphaR : Fin N → ℝ
  /-- Transmissive amplitude split `α_{n,T} ∈ [0, 1]` for each IOS element `n`. -/
  alphaT : Fin N → ℝ
  /-- Reflective phase shift `β_{n,R} ∈ [0, 2π)` for each IOS element `n`. -/
  betaR : Fin N → ℝ
  /-- Transmissive phase shift `β_{n,T} ∈ [0, 2π)` for each IOS element `n`. -/
  betaT : Fin N → ℝ

/-- Feasibility predicate for the energy-splitting (ES) IOS protocol. -/
def ESFeasible {N : ℕ} (ios : IosAllocation N) : Prop :=
  ∀ n : Fin N,
    0 ≤ ios.alphaR n ∧ ios.alphaR n ≤ 1 ∧ 0 ≤ ios.alphaT n ∧ ios.alphaT n ≤ 1 ∧
    ios.alphaR n + ios.alphaT n = 1 ∧ 0 ≤ ios.betaR n ∧ ios.betaR n < 2 * Real.pi ∧
    0 ≤ ios.betaT n ∧ ios.betaT n < 2 * Real.pi

/-- Feasibility predicate for the mode-switching (MS) IOS protocol (`α_{n,R}, α_{n,T} ∈ {0, 1}`). -/
def MSFeasible {N : ℕ} (ios : IosAllocation N) : Prop :=
  ESFeasible ios ∧ ∀ n : Fin N,
    (ios.alphaR n = 0 ∨ ios.alphaR n = 1) ∧ (ios.alphaT n = 0 ∨ ios.alphaT n = 1)

/-- Time-switching (TS) IOS schedule with duty cycles `(λ_R, λ_T)` and unit-modulus phases. -/
@[ext]
structure TimeSwitchSchedule (N : ℕ) where
  /-- Reflective-mode duty-cycle time fraction `λ_R ∈ [0, 1]`. -/
  lambdaR : ℝ
  /-- Transmissive-mode duty-cycle time fraction `λ_T ∈ [0, 1]`. -/
  lambdaT : ℝ
  /-- Reflective phase shift `β_{n,R} ∈ [0, 2π)` for each IOS element `n`. -/
  betaR : Fin N → ℝ
  /-- Transmissive phase shift `β_{n,T} ∈ [0, 2π)` for each IOS element `n`. -/
  betaT : Fin N → ℝ

/-- Feasibility predicate for the time-switching (TS) IOS protocol. -/
def TSFeasible {N : ℕ} (ts : TimeSwitchSchedule N) : Prop :=
  0 ≤ ts.lambdaR ∧ ts.lambdaR ≤ 1 ∧ 0 ≤ ts.lambdaT ∧ ts.lambdaT ≤ 1 ∧
  ts.lambdaR + ts.lambdaT = 1 ∧
  ∀ n : Fin N, 0 ≤ ts.betaR n ∧ ts.betaR n < 2 * Real.pi ∧
    0 ≤ ts.betaT n ∧ ts.betaT n < 2 * Real.pi

/-- Uniform linear array (ULA) steering vector `a(θ, M)` with inter-element phase step `2π θ`. -/
def steeringVec (theta : ℝ) (M : ℕ) : Fin M → ℂ :=
  InformationTheory.steeringVector (-2 * theta) M

@[simp, grind =] theorem steeringVec_apply (theta : ℝ) (M : ℕ) (m : Fin M) :
    steeringVec theta M m = Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * theta : ℝ)) := by
  rw [steeringVec, InformationTheory.steeringVector_apply]
  congr 1; push_cast; ring

/-- Uniform planar array (UPA) steering vector `a(φ_h, N_x) ⊗ a(φ_v, N_z)`. -/
def upaSteerVec (phiH phiV : ℝ) (Nx Nz : ℕ) : Fin (Nx * Nz) → ℂ :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; steeringVec phiH Nx p.1 * steeringVec phiV Nz p.2

@[simp, grind =] theorem upaSteerVec_finProdFinEquiv (phiH phiV : ℝ) (Nx Nz : ℕ)
    (i : Fin Nx) (j : Fin Nz) : upaSteerVec phiH phiV Nx Nz (finProdFinEquiv (i, j)) =
      steeringVec phiH Nx i * steeringVec phiV Nz j := by simp [upaSteerVec]

/-- Rician fading MIMO channel combining path loss `β (d / d_0)^(-α)`, LoS, and NLoS parts. -/
def ricianChannel {m n : ℕ} (beta d d0 alpha kappa : ℝ)
    (hLos hNLos : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  ((Real.sqrt (beta * (d / d0) ^ (-alpha)) : ℝ) : ℂ) •
    (((Real.sqrt (kappa / (kappa + 1)) : ℝ) : ℂ) • hLos +
     ((Real.sqrt (1 / (kappa + 1)) : ℝ) : ℂ) • hNLos)

/-- Target echo response matrix `A(φ_RO, φ_h, φ_v) = l(φ_RO) u(φ_h, φ_v)^T` (Eq. 614). -/
def targetRespMatrix (phiRO phiH phiV : ℝ) (Nr Nx Nz : ℕ) :
    Matrix (Fin Nr) (Fin (Nx * Nz)) ℂ :=
  Matrix.vecMulVec (steeringVec phiRO Nr) (upaSteerVec phiH phiV Nx Nz)

@[simp, grind =] theorem targetRespMatrix_apply (phiRO phiH phiV : ℝ) (Nr Nx Nz : ℕ)
    (r : Fin Nr) (idx : Fin (Nx * Nz)) : targetRespMatrix phiRO phiH phiV Nr Nx Nz r idx =
      steeringVec phiRO Nr r * upaSteerVec phiH phiV Nx Nz idx := by rfl

/-- Architectural, channel, noise, and QoS specification of an IOS-assisted ISAC network. -/
structure IsacNetwork where
  /-- Number of base-station transmit antennas `N_t`. -/
  numTx : ℕ
  /-- Number of radar receive antennas `N_r` per sector array. -/
  numRx : ℕ
  /-- Number of horizontal IOS elements `N_x`. -/
  iosHoriz : ℕ
  /-- Number of vertical IOS elements `N_z`. -/
  iosVert : ℕ
  /-- Number of communication users `K_R` in the reflective area. -/
  usersRefl : ℕ
  /-- Number of communication users `K_T` in the transmissive area. -/
  usersTrans : ℕ
  /-- Number of radar targets `O_R` in the reflective area. -/
  targetsRefl : ℕ
  /-- Number of radar targets `O_T` in the transmissive area. -/
  targetsTrans : ℕ
  numTx_pos : 0 < numTx
  numRx_pos : 0 < numRx
  iosHoriz_pos : 0 < iosHoriz
  iosVert_pos : 0 < iosVert
  users_pos : 0 < usersRefl + usersTrans
  targets_pos : 0 < targetsRefl + targetsTrans
  /-- Number of receive antennas `M_k` at communication user `k`. -/
  rxUsers : Fin (usersRefl + usersTrans) → ℕ
  /-- Number of data streams `D_k` transmitted to communication user `k`. -/
  streams : Fin (usersRefl + usersTrans) → ℕ
  streams_pos : ∀ k, 0 < streams k
  streams_le_tx : ∀ k, streams k ≤ numTx
  streams_le_rx : ∀ k, streams k ≤ rxUsers k
  /-- Base-station-to-IOS MIMO channel matrix `H_RB ∈ ℂ^{N × N_t}`. -/
  hRB : Matrix (Fin (iosHoriz * iosVert)) (Fin numTx) ℂ
  /-- IOS-to-user MIMO channel matrix `H_{k,UR} ∈ ℂ^{M_k × N}` for user `k`. -/
  hUR : (k : Fin (usersRefl + usersTrans)) →
    Matrix (Fin (rxUsers k)) (Fin (iosHoriz * iosVert)) ℂ
  /-- Target round-trip response matrix `A_i ∈ ℂ^{N_r × N}` for target `i`. -/
  targetResp : Fin (targetsRefl + targetsTrans) →
    Matrix (Fin numRx) (Fin (iosHoriz * iosVert)) ℂ
  /-- Radar cross-section amplitude `α_i` of target `i`. -/
  rcsCoeff : Fin (targetsRefl + targetsTrans) → ℝ
  /-- Receiver AWGN variance `σ_k^2 > 0` at communication user `k`. -/
  userNoiseVar : Fin (usersRefl + usersTrans) → ℝ
  userNoiseVar_pos : ∀ k, 0 < userNoiseVar k
  /-- Receiver AWGN variance `σ_i^2 > 0` for radar target `i`. -/
  targetNoiseVar : Fin (targetsRefl + targetsTrans) → ℝ
  targetNoiseVar_pos : ∀ i, 0 < targetNoiseVar i
  /-- Maximum BS transmit power budget `P_max > 0`. -/
  maxPower : ℝ
  maxPower_pos : 0 < maxPower
  /-- Minimum communication rate threshold `R_th` required for every user. -/
  rateThreshold : ℝ

/-- Total number of IOS elements `N = N_x * N_z`. -/
abbrev IsacNetwork.numIos (net : IsacNetwork) : ℕ := net.iosHoriz * net.iosVert
/-- Total number of communication users `K = K_R + K_T`. -/
abbrev IsacNetwork.numUsers (net : IsacNetwork) : ℕ := net.usersRefl + net.usersTrans
/-- Total number of radar targets `O = O_R + O_T`. -/
abbrev IsacNetwork.numTargets (net : IsacNetwork) : ℕ := net.targetsRefl + net.targetsTrans

/-- Coverage side `S_K(k)` of communication user `k`. -/
def IsacNetwork.userSide (net : IsacNetwork) (k : Fin net.numUsers) : AreaSide :=
  if (k : ℕ) < net.usersRefl then .reflective else .transmissive

/-- Coverage side `S_O(i)` of radar target `i`. -/
def IsacNetwork.targetSide (net : IsacNetwork) (i : Fin net.numTargets) : AreaSide :=
  if (i : ℕ) < net.targetsRefl then .reflective else .transmissive

/-- Finite set of interfering targets `o ≠ i` sharing the same IOS sector as target `i`. -/
def IsacNetwork.sameSectorTargets (net : IsacNetwork) (i : Fin net.numTargets) :
    Finset (Fin net.numTargets) :=
  Finset.univ.filter fun o ↦ o ≠ i ∧ net.targetSide o = net.targetSide i

@[simp, grind =]
theorem IsacNetwork.mem_sameSectorTargets (net : IsacNetwork) (i o : Fin net.numTargets) :
    o ∈ net.sameSectorTargets i ↔ o ≠ i ∧ net.targetSide o = net.targetSide i := by
  simp [sameSectorTargets]

/-- Active transmit beamforming matrices `{W_k}` and sensing beamforming vectors `{m_t}`. -/
@[ext]
structure TxBeamformer (net : IsacNetwork) where
  /-- Communication precoding matrix `W_k ∈ ℂ^{N_t × D_k}` for user `k`. -/
  comm : (k : Fin net.numUsers) → Matrix (Fin net.numTx) (Fin (net.streams k)) ℂ
  /-- Sensing beamforming vector `m_t ∈ ℂ^{N_t}` for radar stream `t`. -/
  sensing : Fin net.numTx → (Fin net.numTx → ℂ)

/-- Semidefinite-relaxation (SDR) transmit covariance matrices `{W̃_k}` and `{M̃_t}`. -/
@[ext]
structure SdrTxBeamformer (net : IsacNetwork) where
  /-- Lifted communication transmit covariance `W̃_k ∈ ℂ^{N_t × N_t}` for user `k`. -/
  commCov : Fin net.numUsers → Matrix (Fin net.numTx) (Fin net.numTx) ℂ
  /-- Lifted sensing transmit covariance `M̃_t ∈ ℂ^{N_t × N_t}` for radar stream `t`. -/
  sensingCov : Fin net.numTx → Matrix (Fin net.numTx) (Fin net.numTx) ℂ
  commCov_psd : ∀ k, (commCov k).PosSemidef
  sensingCov_psd : ∀ t, (sensingCov t).PosSemidef

private theorem posSemidef_vecMulVec_self_star {n : ℕ} (v : Fin n → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let V : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun a _ ↦ v a
  have hEq : Matrix.vecMulVec v (star v) = V * Vᴴ := by
    ext a b; simp [Matrix.vecMulVec_apply, Matrix.mul_apply, V]
  rw [hEq]; simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same V

/-- Rank-lifting map sending `(W_k, m_t)` to `(W_k W_kᴴ, m_t m_tᴴ)`. -/
def TxBeamformer.toSdr {net : IsacNetwork} (W : TxBeamformer net) : SdrTxBeamformer net where
  commCov := fun k ↦ W.comm k * (W.comm k)ᴴ
  sensingCov := fun t ↦ Matrix.vecMulVec (W.sensing t) (star (W.sensing t))
  commCov_psd := fun k ↦ by simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same (W.comm k)
  sensingCov_psd := fun t ↦ posSemidef_vecMulVec_self_star (W.sensing t)

@[simp, grind =] theorem TxBeamformer.toSdr_commCov {net : IsacNetwork} (W : TxBeamformer net)
    (k : Fin net.numUsers) : W.toSdr.commCov k = W.comm k * (W.comm k)ᴴ := by rfl

@[simp, grind =] theorem TxBeamformer.toSdr_sensingCov {net : IsacNetwork} (W : TxBeamformer net)
    (t : Fin net.numTx) :
    W.toSdr.sensingCov t = Matrix.vecMulVec (W.sensing t) (star (W.sensing t)) := by rfl

/-- Total BS transmit covariance matrix `∑_k W̃_k + ∑_t M̃_t`. -/
def SdrTxBeamformer.totalCov {net : IsacNetwork} (W : SdrTxBeamformer net) :
    Matrix (Fin net.numTx) (Fin net.numTx) ℂ :=
  (∑ k : Fin net.numUsers, W.commCov k) + ∑ t : Fin net.numTx, W.sensingCov t

/-- Random ensemble of independent `CN(0, I)` data streams, orthonormal radar waveforms, and
`CN(0, σ_k^2 I)` user noises. -/
structure SignalEnsemble (net : IsacNetwork) (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] where
  /-- Complex Gaussian data symbol vector `d_k ~ CN(0, I_{D_k})` for user `k`. -/
  dataVec : (k : Fin net.numUsers) → Ω → Fin (net.streams k) → ℂ
  /-- Orthogonal baseband radar waveform `s_t` on transmit stream `t`. -/
  sensingSig : Fin net.numTx → Ω → ℂ
  /-- Complex AWGN noise vector `n_k ~ CN(0, σ_k^2 I_{M_k})` at user `k`. -/
  commNoise : (k : Fin net.numUsers) → Ω → Fin (net.rxUsers k) → ℂ
  dataVec_law : ∀ k, ProbabilityTheory.HasLaw (dataVec k)
    (TauCeti.Probability.properComplexGaussianMeasure 0 1) volume
  commNoise_law : ∀ k, ProbabilityTheory.HasLaw (commNoise k)
    (TauCeti.Probability.properComplexGaussianMeasure 0
      ((net.userNoiseVar k : ℝ) •
        (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ))) volume
  sensingSig_integrable : ∀ t t',
    Integrable (fun ω ↦ sensingSig t ω * star (sensingSig t' ω)) volume
  sensingSig_cov : ∀ t t',
    ∫ ω, sensingSig t ω * star (sensingSig t' ω) = if t = t' then 1 else 0
  dataVec_cross_integrable : ∀ {k k'}, k ≠ k' → ∀ d d',
    Integrable (fun ω ↦ dataVec k ω d * star (dataVec k' ω d')) volume
  dataVec_cross_cov : ∀ {k k'}, k ≠ k' → ∀ d d',
    ∫ ω, dataVec k ω d * star (dataVec k' ω d') = 0
  dataVec_sensingSig_integrable : ∀ k d t,
    Integrable (fun ω ↦ dataVec k ω d * star (sensingSig t ω)) volume
  dataVec_sensingSig_cov : ∀ k d t,
    ∫ ω, dataVec k ω d * star (sensingSig t ω) = 0
  dataVec_commNoise_integrable : ∀ k' d k m,
    Integrable (fun ω ↦ dataVec k' ω d * star (commNoise k ω m)) volume
  dataVec_commNoise_cov : ∀ k' d k m,
    ∫ ω, dataVec k' ω d * star (commNoise k ω m) = 0
  sensingSig_commNoise_integrable : ∀ t k m,
    Integrable (fun ω ↦ sensingSig t ω * star (commNoise k ω m)) volume
  sensingSig_commNoise_cov : ∀ t k m,
    ∫ ω, sensingSig t ω * star (commNoise k ω m) = 0

end
end Papers.arxiv_2307_06605
