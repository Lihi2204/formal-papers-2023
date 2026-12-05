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

public import Papers.arxiv_2307_06605.SubproblemOne
public import Papers.arxiv_2307_06605.SubproblemTwo
public import Papers.arxiv_2307_06605.SubproblemThree

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Algorithm 1 Convergence and Physical/SDR Bridges for IOS-ISAC

Formalization of physical steering/expectation bridges, Sub-Problem 1–3 recovery and
completeness bridges, and Section III.D Algorithm 1 monotonicity and convergence
(`bare_jrnl.tex:566-572, 625, 677, 747-757, 837-863, 992-1048`) of Zhang et al.,
`arXiv:2307.06605v1`, under standard Lean axioms.

## Main declarations

* **Physical channel & sensing bridges**: `iosHorizPhase`, `iosVertPhase`, `bsUlaPhase`,
  `bsLosChannel`, `sensingEchoPowerExp`, `sensingInterfPowerExp`,
  `integral_norm_sq_star_dotProduct_mulVec`, `targetSINR_eq_exp`.
* **Sub-Problem 1–3 bridges**: `optimalRadarRxVector_mulVec_eq`, `splitFactor_succ`,
  `ProblemP23Feasible`, `p23PenaltyObj`, `problemP21Feasible_of_p23_zero`,
  `problemP2Feasible_of_p23_zero`, `p23PenaltyObj_eq_q_iff`, `problemP23Feasible_self_of_p21`,
  `exists_iosAllocation_of_p31Sdp_rank_one`, `exists_iosAllocation_of_p31Sdp_rank_one_full`.
* **Algorithm 1 convergence**: `IsAlg1InnerStep`, `alg1_full_cycle_monotone`,
  `targetSinrUpperBound`, `targetSINR_le_of_norm_eq_one`, `minTargetSINR_le_of_norm_eq_one`,
  `alg1_monotone_and_tendsto`.
-/

public section
namespace Papers.arxiv_2307_06605
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexOrder Matrix Topology

/-! ### 1. Bridges to Sections II and III.A–C -/

/-- Horizontal IOS UPA phase difference `φ_{IOS,h} = f_c d_{IOS,x} sin θ_h sin θ_v / c`. -/
def iosHorizPhase (fc dIOSx thetaH thetaV c : ℝ) : ℝ :=
  fc * dIOSx * Real.sin thetaH * Real.sin thetaV / c
theorem iosHorizPhase_def (fc dIOSx thetaH thetaV c : ℝ) :
    iosHorizPhase fc dIOSx thetaH thetaV c =
      fc * dIOSx * Real.sin thetaH * Real.sin thetaV / c := by rfl

/-- Vertical IOS UPA phase difference `φ_{IOS,v} = f_c d_{IOS,z} sin θ_h cos θ_v / c`. -/
def iosVertPhase (fc dIOSz thetaH thetaV c : ℝ) : ℝ :=
  fc * dIOSz * Real.sin thetaH * Real.cos thetaV / c
theorem iosVertPhase_def (fc dIOSz thetaH thetaV c : ℝ) : iosVertPhase fc dIOSz thetaH thetaV c =
    fc * dIOSz * Real.sin thetaH * Real.cos thetaV / c := by rfl

/-- BS ULA phase difference `φ_{BS} = f_c d_{BS} sin θ_h / c`. -/
def bsUlaPhase (fc dBS thetaH c : ℝ) : ℝ := fc * dBS * Real.sin thetaH / c
theorem bsUlaPhase_def (fc dBS thetaH c : ℝ) :
    bsUlaPhase fc dBS thetaH c = fc * dBS * Real.sin thetaH / c := by rfl

/-- BS-to-IOS line-of-sight MIMO channel `H_{RB,LoS} = u(φ_h, φ_v) l(φ_{BS})^T` (Eq. 566). -/
def bsLosChannel (phiH phiV phiBS : ℝ) (Nx Nz Nt : ℕ) : Matrix (Fin (Nx * Nz)) (Fin Nt) ℂ :=
  Matrix.vecMulVec (upaSteerVec phiH phiV Nx Nz) (steeringVec phiBS Nt)
theorem bsLosChannel_def (phiH phiV phiBS : ℝ) (Nx Nz Nt : ℕ) : bsLosChannel phiH phiV phiBS
    Nx Nz Nt = Matrix.vecMulVec (upaSteerVec phiH phiV Nx Nz) (steeringVec phiBS Nt) := by rfl

@[simp, grind =] theorem bsLosChannel_apply (phiH phiV phiBS : ℝ) (Nx Nz Nt : ℕ)
    (i : Fin (Nx * Nz)) (j : Fin Nt) : bsLosChannel phiH phiV phiBS Nx Nz Nt i j =
      upaSteerVec phiH phiV Nx Nz i * steeringVec phiBS Nt j := by rfl

/-- Every entry of the BS-to-IOS LoS channel matrix has unit modulus. -/
theorem norm_bsLosChannel_apply (phiH phiV phiBS : ℝ) (Nx Nz Nt : ℕ) (i : Fin (Nx * Nz))
    (j : Fin Nt) : ‖bsLosChannel phiH phiV phiBS Nx Nz Nt i j‖ = 1 := by
  rw [bsLosChannel_apply, norm_mul, norm_upaSteerVec_apply, norm_steeringVec_apply, mul_one]

/-- Expected useful radar echo power `α_i^2 E[|g_i^H S_i x|^2]` (Eq. 625). -/
def sensingEchoPowerExp {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) : ℝ :=
  net.rcsCoeff i ^ 2 *
    ∫ ω, ‖star (g i) ⬝ᵥ (sensingChannel net ios i *ᵥ txSignal sig W ω)‖ ^ 2
theorem sensingEchoPowerExp_def {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    sensingEchoPowerExp sig ios W g i = net.rcsCoeff i ^ 2 *
      ∫ ω, ‖star (g i) ⬝ᵥ (sensingChannel net ios i *ᵥ txSignal sig W ω)‖ ^ 2 := by rfl

/-- Expected same-sector radar clutter interference power for target `i` (Eq. 625). -/
def sensingInterfPowerExp {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) : ℝ :=
  ∑ o ∈ net.sameSectorTargets i, net.rcsCoeff o ^ 2 *
    ∫ ω, ‖star (g i) ⬝ᵥ (sensingChannel net ios o *ᵥ txSignal sig W ω)‖ ^ 2
theorem sensingInterfPowerExp_def {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    sensingInterfPowerExp sig ios W g i = ∑ o ∈ net.sameSectorTargets i, net.rcsCoeff o ^ 2 *
      ∫ ω, ‖star (g i) ⬝ᵥ (sensingChannel net ios o *ᵥ txSignal sig W ω)‖ ^ 2 := by rfl

section SensingExpectation

private lemma integral_sum_finset_pc {Ω ι : Type*} [MeasureSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) volume ∧
      ∫ ω, (∑ i ∈ s, f i ω) = ∑ i ∈ s, ∫ ω, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hs1, hs2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha1 := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha1.add hs1, by rw [integral_add ha1 hs1, hs2]⟩

variable {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
  [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)

private lemma integrable_txSignal_mul_conj_pc (W : TxBeamformer net) (a b : Fin net.numTx) :
    Integrable (fun ω ↦ txSignal sig W ω a * star (txSignal sig W ω b)) volume := by
  let ι := (Σ k : Fin net.numUsers, Fin (net.streams k)) ⊕ Fin net.numTx
  let c : Fin net.numTx → ι → ℂ := fun r idx ↦ match idx with
    | .inl ⟨k, d⟩ => W.comm k r d | .inr t => W.sensing t r
  let rv : ι → Ω → ℂ := fun idx ω ↦ match idx with
    | .inl ⟨k, d⟩ => sig.dataVec k ω d | .inr t => sig.sensingSig t ω
  have htx (r : Fin net.numTx) (ω : Ω) : txSignal sig W ω r = ∑ idx : ι, c r idx * rv idx ω := by
    rw [txSignal_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [c, rv]; congr 1; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have hpair (i j : ι) : Integrable (fun ω ↦ rv i ω * star (rv j ω)) volume := by
    rcases i with ⟨k, d⟩ | t <;> rcases j with ⟨k', d'⟩ | t'
    · exact sig.integrable_dataVec_mul_conj k k' d d'
    · exact sig.dataVec_sensingSig_integrable k d t'
    · dsimp only [rv]; simpa [Complex.star_def, mul_comm] using
        Complex.conjCLE.toContinuousLinearMap.integrable_comp
          (sig.dataVec_sensingSig_integrable k' d' t)
    · exact sig.sensingSig_integrable t t'
  have heq : (fun ω ↦ txSignal sig W ω a * star (txSignal sig W ω b)) = fun ω ↦
      ∑ i : ι, ∑ j : ι, (c a i * star (c b j)) * (rv i ω * star (rv j ω)) := by
    ext ω; rw [htx a ω, htx b ω, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul']; ring
  rw [heq]
  exact (integral_sum_finset_pc Finset.univ _ fun i _ ↦
    (integral_sum_finset_pc Finset.univ _ fun j _ ↦ (hpair i j).const_mul _).1).1

/-- Second-moment quadratic identity `E[|vᴴ M x|²] = Re(vᴴ M W_tot Mᴴ v)`. -/
theorem integral_norm_sq_star_dotProduct_mulVec (W : TxBeamformer net)
    (M : Matrix (Fin net.numRx) (Fin net.numTx) ℂ) (v : Fin net.numRx → ℂ) :
    (∫ ω, ‖star v ⬝ᵥ (M *ᵥ txSignal sig W ω)‖ ^ 2) =
      Complex.re (star v ⬝ᵥ ((M * W.toSdr.totalCov * Mᴴ) *ᵥ v)) := by
  let u : Fin net.numTx → ℂ := Mᴴ *ᵥ v
  have hu_vec : star v ᵥ* M = star u := by
    ext a
    simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hdot (ω : Ω) : star v ⬝ᵥ (M *ᵥ txSignal sig W ω) = star u ⬝ᵥ txSignal sig W ω := by
    rw [Matrix.dotProduct_mulVec, hu_vec]
  let f : Ω → ℂ := fun ω ↦ (star u ⬝ᵥ txSignal sig W ω) * star (star u ⬝ᵥ txSignal sig W ω)
  have hf_eq : f = fun ω ↦ ∑ a : Fin net.numTx, ∑ b : Fin net.numTx,
      (star (u a) * u b) * (txSignal sig W ω a * star (txSignal sig W ω b)) := by
    ext ω; simp only [f, dotProduct, Pi.star_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [star_mul', star_star]; ring
  have hinner (a : Fin net.numTx) :
      Integrable (fun ω ↦ ∑ b : Fin net.numTx,
        (star (u a) * u b) * (txSignal sig W ω a * star (txSignal sig W ω b))) volume ∧
      (∫ ω, ∑ b : Fin net.numTx, (star (u a) * u b) *
        (txSignal sig W ω a * star (txSignal sig W ω b))) =
        ∑ b : Fin net.numTx, (star (u a) * u b) * W.toSdr.totalCov a b := by
    have hsum := integral_sum_finset_pc Finset.univ (fun b ω ↦
      (star (u a) * u b) * (txSignal sig W ω a * star (txSignal sig W ω b)))
      fun b _ ↦ (integrable_txSignal_mul_conj_pc sig W a b).const_mul _
    refine ⟨hsum.1, hsum.2.trans (Finset.sum_congr rfl fun b _ ↦ ?_)⟩
    rw [integral_const_mul, ← txSignalCov_apply, txSignalCov_eq_totalCov]
  have houter := integral_sum_finset_pc Finset.univ (fun a ω ↦ ∑ b : Fin net.numTx,
    (star (u a) * u b) * (txSignal sig W ω a * star (txSignal sig W ω b)))
    fun a _ ↦ (hinner a).1
  have hnorm_eq : (fun ω ↦ ‖star v ⬝ᵥ (M *ᵥ txSignal sig W ω)‖ ^ 2) =
      fun ω ↦ Complex.re (f ω) := by
    ext ω; dsimp only [f]
    rw [hdot ω, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm_eq, ← RCLike.re_eq_complex_re, integral_re (hf_eq ▸ houter.1),
    RCLike.re_eq_complex_re, hf_eq, houter.2]
  have hint_eq : (∑ a : Fin net.numTx, ∫ ω, ∑ b : Fin net.numTx,
      (star (u a) * u b) * (txSignal sig W ω a * star (txSignal sig W ω b))) =
      star u ⬝ᵥ (W.toSdr.totalCov *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ (hinner a).2.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
    ring
  rw [hint_eq, ← hu_vec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Equivalence of expected echo power and deterministic SDR target signal power. -/
theorem sensingEchoPowerExp_eq_targetSignalPower (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    sensingEchoPowerExp sig ios W g i = targetSignalPower net ios W.toSdr g i := by
  rw [sensingEchoPowerExp_def, targetSignalPower_def,
    integral_norm_sq_star_dotProduct_mulVec sig W (sensingChannel net ios i) (g i)]

/-- Equivalence of expected clutter interference power and `targetInterfPower`. -/
theorem sensingInterfPowerExp_eq_targetInterfPower (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) :
    sensingInterfPowerExp sig ios W g i = targetInterfPower net ios W.toSdr g i := by
  rw [sensingInterfPowerExp_def, targetInterfPower_def]
  exact Finset.sum_congr rfl fun o _ ↦ by
    rw [integral_norm_sq_star_dotProduct_mulVec sig W (sensingChannel net ios o) (g i)]

/-- Stochastic radar SINR expectation equivalence (Eq. 625). -/
theorem targetSINR_eq_exp (ios : IosAllocation net.numIos) (W : TxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (i : Fin net.numTargets) :
    sensingEchoPowerExp sig ios W g i /
        (sensingInterfPowerExp sig ios W g i + targetNoisePower net g i) =
      targetSINR net ios W g i := by
  rw [sensingEchoPowerExp_eq_targetSignalPower, sensingInterfPowerExp_eq_targetInterfPower,
    targetSINR_def, targetSINRSdr_eq_sum, ← targetSignalPower_def, ← targetInterfPower_def,
    ← targetNoisePower_def]

end SensingExpectation

/-- Generalized eigenvector stationarity for Sub-Problem 1 (`bare_jrnl.tex:677`). -/
theorem optimalRadarRxVector_mulVec_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (i : Fin net.numTargets) :
    let : NeZero net.numRx := ⟨net.numRx_pos.ne'⟩
    let Q := radarSignalCov net ios W i; let T := radarInterfNoiseCov net ios W i
    let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
    Q *ᵥ optimalRadarRxVector net ios W i =
      (hM.maxEigenvalue : ℂ) • (T *ᵥ optimalRadarRxVector net ios W i) := by
  let : NeZero net.numRx := ⟨net.numRx_pos.ne'⟩
  let Q := radarSignalCov net ios W i; let T := radarInterfNoiseCov net ios W i
  let B := whiteningMat T; have hT := radarInterfNoiseCov_posDef net ios W i
  have hBBinv : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp (whiteningMat_posDef hT).isUnit)
  let hM := isHermitian_whitenedCov (radarSignalCov_posSemidef net ios W i) T
  let fStar := Classical.choose (exists_topEigenvector net.numRx_pos hM)
  let gRaw := B⁻¹ *ᵥ fStar
  have hRaw : Q *ᵥ gRaw = (hM.maxEigenvalue : ℂ) • (T *ᵥ gRaw) := by
    have hcon := congrArg (B *ᵥ ·)
      (Classical.choose_spec (exists_topEigenvector net.numRx_pos hM)).2.2.1
    have hL : B *ᵥ ((B⁻¹ * Q * B⁻¹) *ᵥ fStar) = Q *ᵥ gRaw := by
      simp only [gRaw, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBBinv, Matrix.one_mul]
    have hR : B *ᵥ ((hM.maxEigenvalue : ℂ) • fStar) = (hM.maxEigenvalue : ℂ) • (T *ᵥ gRaw) := by
      rw [Matrix.mulVec_smul]; congr 1; dsimp only [gRaw]
      rw [show T = B * B from (whiteningMat_mul_self hT).symm, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hBBinv, Matrix.mul_one]
    rwa [hL, hR] at hcon
  rw [optimalRadarRxVector_def]
  change Q *ᵥ (((Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2))⁻¹ : ℝ) : ℂ) • gRaw =
    (hM.maxEigenvalue : ℂ) •
      (T *ᵥ (((Real.sqrt (∑ r : Fin net.numRx, ‖gRaw r‖ ^ 2))⁻¹ : ℝ) : ℂ) • gRaw)
  rw [Matrix.mulVec_smul, hRaw, Matrix.mulVec_smul, smul_comm]

/-- Specialization of `splitFactor` to `D = r + 1` (`bare_jrnl.tex:757`). -/
theorem splitFactor_succ {n r : ℕ} (F : Matrix (Fin n) (Fin r) ℂ) (hr : 0 < r)
    (a : Fin n) (j : Fin (r + 1)) :
    splitFactor (r + 1) F hr a j = if hj : (j : ℕ) < r - 1 then F a ⟨j.1, by omega⟩
      else ((1 / Real.sqrt 2 : ℝ) : ℂ) * F a ⟨r - 1, by omega⟩ := by
  rw [splitFactor_apply, show r + 1 - r + 1 = 2 by omega, Nat.cast_ofNat]

/-- Feasibility predicate for penalty Problem (P2.3) (Eqs. 700, 704, 711, 735, 748–749). -/
def ProblemP23Feasible (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) (ePrev e : Fin net.numUsers → ℝ) : Prop :=
  Complex.re W.totalCov.trace ≤ net.maxPower ∧ (∀ t : Fin net.numTx, (W.sensingCov t).rank ≤ 1) ∧
  (∀ i : Fin net.numTargets, q * targetNoisePower net g i ≤
    targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i) ∧
  (∀ k : Fin net.numUsers, net.rateThreshold ≤
    Real.log (Complex.re (totalRxCov net ios W k).det) -
      interfLogDetUpperBound net ios WRef W k) ∧
  (∀ k : Fin net.numUsers, 0 ≤ e k ∧ e k ≤ ePrev k) ∧
  (∀ k : Fin net.numUsers,
    let Vk := smallestEigenvectors (WRef.commCov_psd k).isHermitian
      (net.streams k) (net.streams_le_tx k)
    ((e k : ℂ) • (1 : Matrix (Fin (net.numTx - net.streams k))
      (Fin (net.numTx - net.streams k)) ℂ) - Vkᴴ * W.commCov k * Vk).PosSemidef)

theorem ProblemP23Feasible_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (WRef W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) (ePrev e : Fin net.numUsers → ℝ) :
    ProblemP23Feasible net ios WRef W g qPrev q ePrev e = (Complex.re W.totalCov.trace ≤
      net.maxPower ∧ (∀ t : Fin net.numTx, (W.sensingCov t).rank ≤ 1) ∧
      (∀ i : Fin net.numTargets, q * targetNoisePower net g i ≤
        targetSignalPower net ios W g i - qPrev * targetInterfPower net ios W g i) ∧
      (∀ k : Fin net.numUsers, net.rateThreshold ≤
        Real.log (Complex.re (totalRxCov net ios W k).det) -
          interfLogDetUpperBound net ios WRef W k) ∧
      (∀ k : Fin net.numUsers, 0 ≤ e k ∧ e k ≤ ePrev k) ∧
      (∀ k : Fin net.numUsers,
        let Vk := smallestEigenvectors (WRef.commCov_psd k).isHermitian
          (net.streams k) (net.streams_le_tx k)
        ((e k : ℂ) • (1 : Matrix (Fin (net.numTx - net.streams k))
          (Fin (net.numTx - net.streams k)) ℂ) - Vkᴴ * W.commCov k * Vk).PosSemidef)) := by rfl

/-- Penalty objective `q - γ₀ γ^m ∑_k e_k` for Problem (P2.3) (Eq. 747). -/
def p23PenaltyObj (net : IsacNetwork) (q gamma0 gamma : ℝ) (m : ℕ)
    (e : Fin net.numUsers → ℝ) : ℝ := q - gamma0 * gamma ^ m * ∑ k : Fin net.numUsers, e k
theorem p23PenaltyObj_def (net : IsacNetwork) (q gamma0 gamma : ℝ) (m : ℕ)
    (e : Fin net.numUsers → ℝ) : p23PenaltyObj net q gamma0 gamma m e =
      q - gamma0 * gamma ^ m * ∑ k : Fin net.numUsers, e k := by rfl

/-- Penalty objective `p23PenaltyObj` is bounded above by `q` when `e ≥ 0`. -/
theorem p23PenaltyObj_le_q (net : IsacNetwork) {q gamma0 gamma : ℝ} {m : ℕ}
    {e : Fin net.numUsers → ℝ} (hg0 : 0 ≤ gamma0) (hg : 0 ≤ gamma) (he : ∀ k, 0 ≤ e k) :
    p23PenaltyObj net q gamma0 gamma m e ≤ q := by
  rw [p23PenaltyObj_def]
  have hpen : 0 ≤ gamma0 * gamma ^ m * ∑ k : Fin net.numUsers, e k :=
    mul_nonneg (mul_nonneg hg0 (pow_nonneg hg m)) (Finset.sum_nonneg fun k _ ↦ he k)
  linarith

/-- Exact rank-recovery bridge from Problem (P2.3) with `e = 0` to Problem (P2.1). -/
theorem problemP21Feasible_of_p23_zero (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) (ePrev : Fin net.numUsers → ℝ)
    (hW : ProblemP23Feasible net ios W W g qPrev q ePrev 0) : ProblemP21Feasible net ios W := by
  rw [ProblemP23Feasible_def] at hW; rcases hW with ⟨hp, hsens, _, hrate, _, hrank⟩
  exact (ProblemP21Feasible_iff net ios W).mpr
    ⟨hp, fun k ↦ achievableRateSdr_ge_of_sca net ios W W k (hrate k),
      fun k ↦ commCov_rank_le_of_p23_zero W k (by simpa using hrank k), hsens⟩

/-- Exact rank-recovery bridge from Problem (P2.3) with `e = 0` to active Problem (P2). -/
theorem problemP2Feasible_of_p23_zero (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (qPrev q : ℝ) (ePrev : Fin net.numUsers → ℝ)
    (hW : ProblemP23Feasible net ios W W g qPrev q ePrev 0) :
    ∃ W0 : TxBeamformer net, ProblemP2Feasible net ios W0 ∧ W0.toSdr = W ∧
      minTargetSINR net ios W0 g = minTargetSINRSdr net ios W g :=
  exists_txBeamformer_of_problemP21Feasible net ios W g
    (problemP21Feasible_of_p23_zero net ios W g qPrev q ePrev hW)

/-- Equality characterization `p23PenaltyObj = q ↔ e = 0` for positive penalty weights. -/
theorem p23PenaltyObj_eq_q_iff (net : IsacNetwork) {q gamma0 gamma : ℝ} {m : ℕ}
    {e : Fin net.numUsers → ℝ} (hg0 : 0 < gamma0) (hg : 0 < gamma)
    (he : ∀ k, 0 ≤ e k) :
    p23PenaltyObj net q gamma0 gamma m e = q ↔ ∀ k : Fin net.numUsers, e k = 0 := by
  rw [p23PenaltyObj_def, sub_eq_self, mul_eq_zero, mul_eq_zero]
  simp only [hg0.ne', pow_ne_zero m hg.ne', false_or]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ he k).trans
    (by simp only [Finset.mem_univ, forall_true_left])

/-- Self-feasibility of Problem (P2.3) at `(W, minTargetSINRSdr, 0)` from Problem (P2.1). -/
theorem problemP23Feasible_self_of_p21 (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) {g : Fin net.numTargets → (Fin net.numRx → ℂ)}
    (hg : ∀ i, g i ≠ 0) (hP21 : ProblemP21Feasible net ios W) :
    ProblemP23Feasible net ios W W g (minTargetSINRSdr net ios W g)
      (minTargetSINRSdr net ios W g) 0 0 := by
  rw [ProblemP21Feasible_iff] at hP21
  rcases hP21 with ⟨hp, hrate, hcomm, hsens⟩
  rw [ProblemP23Feasible_def]
  refine ⟨hp, hsens, fun i ↦ ?_, fun k ↦ ?_, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun k ↦ ?_⟩
  · rw [← sub_nonneg_p22TargetMargin_iff net ios W _ _ (hg i), sub_nonneg]
    exact (p22MinMargin_self_eq net ios W hg rfl).symm.trans_le
      (p22MinMargin_le net ios W g _ i)
  · rw [interfLogDetUpperBound_self]
    exact achievableRateSdr_def net ios W k ▸ hrate k
  · simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, zero_sub]
    exact (prop2_rank_le_iff_neg_posSemidef (W.commCov_psd k)
      (net.streams_le_tx k)).mp (hcomm k)

private lemma wrapArg_spec (z : ℂ) :
    let w := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    0 ≤ w ∧ w < 2 * Real.pi ∧ ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (w : ℂ)) = z := by
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith [not_le.mp h]
  · rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z
  · push_cast; rw [mul_add, mul_comm Complex.I (Complex.arg z : ℂ),
      show Complex.I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Exact rank-1 SDP recovery for Sub-Problem 3 (`bare_jrnl.tex:837-843`). -/
theorem exists_iosAllocation_of_p31Sdp_rank_one (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (ThetaLift : AreaSide → Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ)
    (hSdp : ProblemP31SdpFeasible net W V G ThetaLift)
    (hrank : ∀ s : AreaSide, (ThetaLift s).rank ≤ 1) :
    ∃ ios : IosAllocation net.numIos,
      ESFeasible ios ∧ (∀ s : AreaSide, homogLift (iosTheta ios s) 1 = ThetaLift s) ∧
      ProblemP31WmmseFeasible net W V G ios ∧
      ((∀ k : Fin net.numUsers, (V k).PosDef) → ProblemP3Feasible net W ios) := by
  rw [ProblemP31SdpFeasible_def] at hSdp; rcases hSdp with ⟨hPsd, hLast, hDiag, hWmmse⟩
  choose v hv using fun s : AreaSide ↦ exists_vec_of_posSemidef_rank_le_one (hPsd s) (hrank s)
  let t : AreaSide → ℂ := fun s ↦ v s (Fin.last net.numIos)
  have ht_mul (s : AreaSide) : t s * star (t s) = 1 := by
    have hL0 : ThetaLift s (Fin.last net.numIos) (Fin.last net.numIos) = 1 := hLast s
    have h0 := congrFun (congrFun (hv s) (Fin.last net.numIos)) (Fin.last net.numIos)
    rwa [Matrix.vecMulVec_apply, Pi.star_apply, hL0] at h0
  let theta : AreaSide → Fin net.numIos → ℂ := fun s n ↦ v s n.castSucc / t s
  have hLift (s : AreaSide) : homogLift (theta s) 1 = ThetaLift s := by
    rw [← hv s]; ext i j; rw [homogLift_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hinv : (t s)⁻¹ = star (t s) := inv_eq_of_mul_eq_one_right (ht_mul s)
    have hstar_inv : (star (t s))⁻¹ = t s := inv_eq_of_mul_eq_one_left (ht_mul s)
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [homogVec_last, star_one, mul_one]; exact (ht_mul s).symm
    · simp only [homogVec_last, homogVec_castSucc, one_mul, theta, star_div₀]
      rw [div_eq_mul_inv, hstar_inv, mul_comm]
    · simp only [homogVec_castSucc, homogVec_last, star_one, mul_one, theta]
      rw [div_eq_mul_inv, hinv]
    · simp only [homogVec_castSucc, theta, star_div₀]
      rw [div_mul_div_comm, div_eq_mul_inv, ht_mul s, inv_one, mul_one]
  have hnormSq (s : AreaSide) (n : Fin net.numIos) :
      ‖theta s n‖ ^ 2 = Complex.re (ThetaLift s n.castSucc n.castSucc) := by
    have h0 := congrArg Complex.re (congrFun (congrFun (hLift s) n.castSucc) n.castSucc)
    rwa [homogLift_diag_castSucc, Complex.ofReal_re] at h0
  let wrap := fun z : ℂ ↦ if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  let ios : IosAllocation net.numIos :=
    { alphaR := fun n ↦ Complex.re (ThetaLift .reflective n.castSucc n.castSucc)
      alphaT := fun n ↦ Complex.re (ThetaLift .transmissive n.castSucc n.castSucc)
      betaR := fun n ↦ wrap (theta .reflective n), betaT := fun n ↦ wrap (theta .transmissive n) }
  have halphaR (n : Fin net.numIos) :
      ios.alphaR n = Complex.re (ThetaLift .reflective n.castSucc n.castSucc) := rfl
  have halphaT (n : Fin net.numIos) :
      ios.alphaT n = Complex.re (ThetaLift .transmissive n.castSucc n.castSucc) := rfl
  have hES : ESFeasible ios := (ESFeasible_iff ios).mpr fun n ↦ by
    obtain ⟨hr, ht, hsum⟩ := hDiag n
    exact ⟨hr, by linarith, ht, by linarith, hsum, (wrapArg_spec _).1, (wrapArg_spec _).2.1,
      (wrapArg_spec _).1, (wrapArg_spec _).2.1⟩
  have hLift_ios (s : AreaSide) : homogLift (iosTheta ios s) 1 = ThetaLift s := by
    have hth : iosTheta ios s = theta s := by
      cases s <;> ext n
      · rw [iosTheta_reflective, thetaR_apply, halphaR, ← hnormSq .reflective n,
          Real.sqrt_sq (norm_nonneg _)]; exact (wrapArg_spec _).2.2
      · rw [iosTheta_transmissive, thetaT_apply, halphaT, ← hnormSq .transmissive n,
          Real.sqrt_sq (norm_nonneg _)]; exact (wrapArg_spec _).2.2
    rw [hth]; exact hLift s
  have hP31 : ProblemP31WmmseFeasible net W V G ios := by
    rw [ProblemP31WmmseFeasible_def]; refine ⟨hES, fun k ↦ ?_⟩
    rw [iosThetaForUser_def, hLift_ios (net.userSide k)]; exact hWmmse k
  exact ⟨ios, hES, hLift_ios, hP31, fun hV ↦
    problemP3Feasible_of_problemP31WmmseFeasible net W hV hP31⟩

/-- Full rank-1 SDP recovery for Sub-Problem 3 (`bare_jrnl.tex:837-843`) including the lifted
sensing trace constraint Eq. (839): the recovered `ios` additionally satisfies the `(P3.1)`
Dinkelbach margin bound `q ≤ p31MinMargin net W.toSdr g qPrev ios` and, when `qPrev ≤ q`,
the target radar SINR bound `qPrev ≤ minTargetSINR net ios W g`. -/
theorem exists_iosAllocation_of_p31Sdp_rank_one_full (net : IsacNetwork) (W : TxBeamformer net)
    (V : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
    (G : (k : Fin net.numUsers) → Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (ThetaLift : AreaSide → Matrix (Fin (net.numIos + 1)) (Fin (net.numIos + 1)) ℂ)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (qPrev q : ℝ)
    (hSdp : ProblemP31SdpFeasible net W V G ThetaLift)
    (hrank : ∀ s : AreaSide, (ThetaLift s).rank ≤ 1)
    (hg : ∀ i : Fin net.numTargets, g i ≠ 0)
    (hsens : ∀ i : Fin net.numTargets, q * sensingNoiseCoeff net g i ≤
      Complex.re ((sensingLiftSig net W.toSdr g i -
        (qPrev : ℂ) • sensingLiftInterf net W.toSdr g i) *
        ThetaLift (net.targetSide i)).trace) :
    ∃ ios : IosAllocation net.numIos,
      ESFeasible ios ∧ (∀ s : AreaSide, homogLift (iosTheta ios s) 1 = ThetaLift s) ∧
      ProblemP31WmmseFeasible net W V G ios ∧
      ((∀ k : Fin net.numUsers, (V k).PosDef) → ProblemP3Feasible net W ios) ∧
      q ≤ p31MinMargin net W.toSdr g qPrev ios ∧
      (qPrev ≤ q → qPrev ≤ minTargetSINR net ios W g) := by
  obtain ⟨ios, hES, hLift, hP31, hP3⟩ :=
    exists_iosAllocation_of_p31Sdp_rank_one net W V G ThetaLift hSdp hrank
  have hmargin : q ≤ p31MinMargin net W.toSdr g qPrev ios := by
    rw [le_p31MinMargin_iff]
    intro i
    rw [← problemP31Sdp_targetMargin_eq net W.toSdr g qPrev q ios (hg i),
      hLift (net.targetSide i)]
    exact hsens i
  refine ⟨ios, hES, hLift, hP31, hP3, hmargin, fun hq ↦ ?_⟩
  rw [minTargetSINR_eq_sdr]
  exact (le_p31MinMargin_iff_le_minTargetSINRSdr net W.toSdr hg qPrev ios).mp (hq.trans hmargin)

/-! ### 2. Section III.D: Algorithm 1 Full-Cycle Monotonicity and Convergence -/

/-- One inner BCD iteration of Algorithm 1 (`bare_jrnl.tex:855-857`). -/
def IsAlg1InnerStep (net : IsacNetwork) (iosPrev iosNext : IosAllocation net.numIos)
    (WPrev WNext : TxBeamformer net)
    (gPrev gNext : Fin net.numTargets → (Fin net.numRx → ℂ)) : Prop :=
  let gMid := optimalRadarRxVector net iosPrev WPrev.toSdr
  let V := fun k ↦ (mseMatrix net iosPrev WNext k (optMmseEqualizer net iosPrev WNext k))⁻¹
  let G := fun k ↦ optMmseEqualizer net iosPrev WNext k
  (∀ i : Fin net.numTargets, gPrev i ≠ 0) ∧ ProblemP2Feasible net iosPrev WNext ∧
  p22MinMargin net iosPrev WPrev.toSdr gMid (minTargetSINR net iosPrev WPrev gMid) ≤
    p22MinMargin net iosPrev WNext.toSdr gMid (minTargetSINR net iosPrev WPrev gMid) ∧
  ProblemP31WmmseFeasible net WNext V G iosNext ∧
  IsMaxOn (p31MinMargin net WNext.toSdr gMid (minTargetSINR net iosPrev WNext gMid))
    { ios | ProblemP31WmmseFeasible net WNext V G ios } iosNext ∧
  gNext = optimalRadarRxVector net iosNext WNext.toSdr

theorem IsAlg1InnerStep_def (net : IsacNetwork) (iosPrev iosNext : IosAllocation net.numIos)
    (WPrev WNext : TxBeamformer net) (gPrev gNext : Fin net.numTargets → (Fin net.numRx → ℂ)) :
    IsAlg1InnerStep net iosPrev iosNext WPrev WNext gPrev gNext =
      (let gMid := optimalRadarRxVector net iosPrev WPrev.toSdr
      let V := fun k ↦ (mseMatrix net iosPrev WNext k (optMmseEqualizer net iosPrev WNext k))⁻¹
      let G := fun k ↦ optMmseEqualizer net iosPrev WNext k
      (∀ i : Fin net.numTargets, gPrev i ≠ 0) ∧ ProblemP2Feasible net iosPrev WNext ∧
      p22MinMargin net iosPrev WPrev.toSdr gMid (minTargetSINR net iosPrev WPrev gMid) ≤
        p22MinMargin net iosPrev WNext.toSdr gMid (minTargetSINR net iosPrev WPrev gMid) ∧
      ProblemP31WmmseFeasible net WNext V G iosNext ∧
      IsMaxOn (p31MinMargin net WNext.toSdr gMid (minTargetSINR net iosPrev WNext gMid))
        { ios | ProblemP31WmmseFeasible net WNext V G ios } iosNext ∧
      gNext = optimalRadarRxVector net iosNext WNext.toSdr) := by rfl

/-- Full-cycle monotonicity of Algorithm 1 (Appendix A, `bare_jrnl.tex:844, 992-1048`). -/
theorem alg1_full_cycle_monotone (net : IsacNetwork) (iosPrev iosNext : IosAllocation net.numIos)
    (WPrev WNext : TxBeamformer net) (gPrev gNext : Fin net.numTargets → (Fin net.numRx → ℂ))
    (hP0 : ProblemP0Feasible net iosPrev WPrev)
    (hstep : IsAlg1InnerStep net iosPrev iosNext WPrev WNext gPrev gNext) :
    let gMid := optimalRadarRxVector net iosPrev WPrev.toSdr
    minTargetSINR net iosPrev WPrev gPrev ≤ minTargetSINR net iosPrev WPrev gMid ∧
    minTargetSINR net iosPrev WPrev gMid ≤ minTargetSINR net iosPrev WNext gMid ∧
    minTargetSINR net iosPrev WNext gMid ≤ minTargetSINR net iosNext WNext gMid ∧
    minTargetSINR net iosNext WNext gMid ≤ minTargetSINR net iosNext WNext gNext ∧
    ProblemP0Feasible net iosNext WNext ∧
    (∀ i : Fin net.numTargets, ∑ r : Fin net.numRx, ‖gNext i r‖ ^ 2 = 1) := by
  rw [IsAlg1InnerStep_def] at hstep; rcases hstep with ⟨hgPrev, hP2, hm, hP31, hmax, hgNext⟩
  let gMid := optimalRadarRxVector net iosPrev WPrev.toSdr
  have hgMid : ∀ i, gMid i ≠ 0 := fun i ↦ optimalRadarRxVector_ne_zero net iosPrev WPrev.toSdr i
  have h1 := subproblem1_minSINR_active_mono net iosPrev WPrev gPrev hgPrev
  have h2 : minTargetSINR net iosPrev WPrev gMid ≤ minTargetSINR net iosPrev WNext gMid := by
    simp only [minTargetSINR_eq_sdr] at hm ⊢
    exact prop1_subproblem2_monotone net iosPrev WPrev.toSdr WNext.toSdr hgMid rfl hm
  rw [ProblemP0Feasible_iff] at hP0; rw [ProblemP2Feasible_iff] at hP2
  have h3 := prop1_step2_ios_monotone_wmmse net WNext hgMid
    ((ProblemP3Feasible_iff net WNext iosPrev).mpr ⟨hP0.1, hP2.2⟩) hmax hP31
  have h4 : minTargetSINR net iosNext WNext gMid ≤ minTargetSINR net iosNext WNext gNext := by
    rw [hgNext]; exact subproblem1_minSINR_active_mono net iosNext WNext gMid hgMid
  have hP3n := (ProblemP3Feasible_iff net WNext iosNext).mp h3.1
  exact ⟨h1, h2, h3.2, h4, (ProblemP0Feasible_iff net iosNext WNext).mpr ⟨hP3n.1, hP2.1, hP3n.2⟩,
    fun i ↦ by rw [hgNext]; exact optimalRadarRxVector_norm_sq net iosNext WNext.toSdr i⟩

/-- Explicit network-only upper bound on target `i`'s radar SINR. -/
def targetSinrUpperBound (net : IsacNetwork) (i : Fin net.numTargets) : ℝ :=
  net.rcsCoeff i ^ 2 * net.maxPower *
    (∑ r : Fin net.numRx, ∑ n : Fin net.numIos, ‖net.targetResp i r n‖ ^ 2) *
    (∑ c : Fin net.numTx, ∑ n : Fin net.numIos, ‖net.hRB n c‖ ^ 2) / net.targetNoiseVar i
theorem targetSinrUpperBound_def (net : IsacNetwork) (i : Fin net.numTargets) :
    targetSinrUpperBound net i = net.rcsCoeff i ^ 2 * net.maxPower *
      (∑ r : Fin net.numRx, ∑ n : Fin net.numIos, ‖net.targetResp i r n‖ ^ 2) *
      (∑ c : Fin net.numTx, ∑ n : Fin net.numIos, ‖net.hRB n c‖ ^ 2) /
      net.targetNoiseVar i := by rfl

private lemma posSemidef_re_dotProduct_le_trace_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (v : Fin n → ℂ) :
    Complex.re (star v ⬝ᵥ (M *ᵥ v)) ≤ Complex.re M.trace * ∑ a : Fin n, ‖v a‖ ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℂ := hM.isHermitian.eigenvectorUnitary
  let lam := hM.isHermitian.eigenvalues; let w : Fin n → ℂ := Uᴴ *ᵥ v
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hUUc : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hw_vec : star v ᵥ* U = star w := by
    ext a
    simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hquad : Complex.re (star v ⬝ᵥ (M *ᵥ v)) = ∑ a : Fin n, lam a * ‖w a‖ ^ 2 := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hw_vec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show star (w a) * ((lam a : ℂ) * w a) = (lam a : ℂ) * (w a * star (w a)) by ring,
      Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hnorm_w : ∑ a : Fin n, ‖w a‖ ^ 2 = ∑ a : Fin n, ‖v a‖ ^ 2 := by
    have hss (x : Fin n → ℂ) : Complex.re (star x ⬝ᵥ x) = ∑ a : Fin n, ‖x a‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
    rw [← hss w, ← hss v]
    simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have htr : Complex.re M.trace = ∑ b : Fin n, lam b := by
    have hteq : M.trace = (Matrix.diagonal (RCLike.ofReal ∘ lam)).trace := by
      conv_lhs => rw [hspec]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUc, Matrix.one_mul]
    rw [hteq, Matrix.trace, Complex.re_sum]; exact Finset.sum_congr rfl fun b _ ↦ by simp
  rw [hquad, htr, ← hnorm_w, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun b _ ↦ hM.eigenvalues_nonneg b) (Finset.mem_univ a)) (sq_nonneg _)

/-- Uniform upper bound on target `i`'s radar SINR under unit-norm receive filters. -/
theorem targetSINR_le_of_norm_eq_one (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (i : Fin net.numTargets) (hES : ESFeasible ios) (hP : txPowerMat W ≤ net.maxPower)
    (hg : ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 = 1) :
    targetSINR net ios W g i ≤ targetSinrUpperBound net i := by
  let S := sensingChannel net ios i; let v := Sᴴ *ᵥ g i
  let A := ∑ r : Fin net.numRx, ∑ n : Fin net.numIos, ‖net.targetResp i r n‖ ^ 2
  let B := ∑ c : Fin net.numTx, ∑ n : Fin net.numIos, ‖net.hRB n c‖ ^ 2
  have hvg : star (g i) ᵥ* S = star v := by
    ext c
    simp [v, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hquad_eq : Complex.re (star (g i) ⬝ᵥ ((S * W.toSdr.totalCov * Sᴴ) *ᵥ g i)) =
      Complex.re (star v ⬝ᵥ (W.toSdr.totalCov *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvg]
  have hpsd_le : Complex.re (star v ⬝ᵥ (W.toSdr.totalCov *ᵥ v)) ≤
      net.maxPower * ∑ c : Fin net.numTx, ‖v c‖ ^ 2 := by
    have h1 := posSemidef_re_dotProduct_le_trace_mul W.toSdr.totalCov_posSemidef v
    rw [← txPowerMat_def] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hP (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hv_le : (∑ c : Fin net.numTx, ‖v c‖ ^ 2) ≤ ∑ c : Fin net.numTx, ∑ r : Fin net.numRx,
      ‖S r c‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ by
    have hvn : ‖v c‖ ≤ ∑ r : Fin net.numRx, ‖S r c‖ * ‖g i r‖ := by
      simp only [v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
        rw [norm_mul, Complex.star_def, RCLike.norm_conj])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖S r c‖) (fun r ↦ ‖g i r‖)
    rw [hg, mul_one] at hcs; exact (pow_le_pow_left₀ (norm_nonneg _) hvn 2).trans hcs
  have htheta_le (n : Fin net.numIos) : ‖iosTheta ios (net.targetSide i) n‖ ≤ 1 := by
    have hsq : ‖iosTheta ios (net.targetSide i) n‖ ^ 2 ≤ 1 := by
      cases hside : net.targetSide i
      · rw [iosTheta_reflective, normSq_thetaR ios (hES.alphaR_nonneg n)]
        exact hES.alphaR_le_one n
      · rw [iosTheta_transmissive, normSq_thetaT ios (hES.alphaT_nonneg n)]
        exact hES.alphaT_le_one n
    nlinarith [norm_nonneg (iosTheta ios (net.targetSide i) n)]
  have hS_le : (∑ c : Fin net.numTx, ∑ r : Fin net.numRx, ‖S r c‖ ^ 2) ≤ A * B := by
    have hentry (r : Fin net.numRx) (c : Fin net.numTx) : ‖S r c‖ ^ 2 ≤
        (∑ n : Fin net.numIos, ‖net.targetResp i r n‖ ^ 2) *
          (∑ n : Fin net.numIos, ‖net.hRB n c‖ ^ 2) := by
      have hsum : S r c = ∑ n : Fin net.numIos,
          net.targetResp i r n * iosTheta ios (net.targetSide i) n * net.hRB n c := by
        simp only [S, sensingChannel_def, iosMatrix_eq_diagonal_iosTheta, Matrix.mul_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have hnorm : ‖S r c‖ ≤ ∑ n : Fin net.numIos, ‖net.targetResp i r n‖ * ‖net.hRB n c‖ := by
        rw [hsum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_mul]
        calc ‖net.targetResp i r n‖ * ‖iosTheta ios (net.targetSide i) n‖ * ‖net.hRB n c‖
            ≤ ‖net.targetResp i r n‖ * 1 * ‖net.hRB n c‖ := by gcongr; exact htheta_le n
          _ = ‖net.targetResp i r n‖ * ‖net.hRB n c‖ := by ring
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun n ↦ ‖net.targetResp i r n‖) (fun n ↦ ‖net.hRB n c‖))
    refine (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun r _ ↦ hentry r c).trans_eq ?_
    simp_rw [A, B, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsig_le : targetSignalPower net ios W.toSdr g i ≤
      net.rcsCoeff i ^ 2 * net.maxPower * A * B := by
    rw [targetSignalPower_def, hquad_eq]
    have h1 := hpsd_le.trans (mul_le_mul_of_nonneg_left (hv_le.trans hS_le) net.maxPower_pos.le)
    nlinarith [sq_nonneg (net.rcsCoeff i),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (net.rcsCoeff i))]
  have hden_ge : net.targetNoiseVar i ≤
      targetInterfPower net ios W.toSdr g i + targetNoisePower net g i := by
    have hnoise : targetNoisePower net g i = net.targetNoiseVar i := by
      rw [targetNoisePower_def, hg, mul_one]
    linarith [targetInterfPower_nonneg net ios W.toSdr g i]
  have hrb_nn : 0 ≤ net.rcsCoeff i ^ 2 * net.maxPower * A * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) net.maxPower_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [targetSINR_def, targetSINRSdr_eq_sum, targetSinrUpperBound_def, ← targetSignalPower_def,
    ← targetInterfPower_def, ← targetNoisePower_def]
  exact div_le_div₀ hrb_nn hsig_le (net.targetNoiseVar_pos i) hden_ge

/-- Uniform upper bound on the minimum target radar SINR under unit-norm receive filters. -/
theorem minTargetSINR_le_of_norm_eq_one (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (g : Fin net.numTargets → (Fin net.numRx → ℂ))
    (hES : ESFeasible ios) (hP : txPowerMat W ≤ net.maxPower)
    (hg : ∀ i : Fin net.numTargets, ∑ r : Fin net.numRx, ‖g i r‖ ^ 2 = 1) :
    minTargetSINR net ios W g ≤ targetSinrUpperBound net ⟨0, net.targets_pos⟩ := by
  let i0 : Fin net.numTargets := ⟨0, net.targets_pos⟩
  rw [minTargetSINR_eq_sdr]
  exact (minTargetSINRSdr_le net ios W.toSdr g i0).trans
    (by simpa only [targetSINR_def] using
      targetSINR_le_of_norm_eq_one net ios W g i0 hES hP (hg i0))

/-- Monotonicity, boundedness above, and convergence (`Filter.Tendsto`) of Algorithm 1. -/
theorem alg1_monotone_and_tendsto (net : IsacNetwork) (ios : ℕ → IosAllocation net.numIos)
    (W : ℕ → TxBeamformer net) (g : ℕ → Fin net.numTargets → (Fin net.numRx → ℂ))
    (hP0 : ProblemP0Feasible net (ios 0) (W 0))
    (hg0 : ∀ i : Fin net.numTargets, ∑ r : Fin net.numRx, ‖g 0 i r‖ ^ 2 = 1)
    (hstep : ∀ m : ℕ, IsAlg1InnerStep net (ios m) (ios (m + 1)) (W m) (W (m + 1))
      (g m) (g (m + 1))) :
    Monotone (fun m ↦ minTargetSINR net (ios m) (W m) (g m)) ∧
    BddAbove (Set.range (fun m ↦ minTargetSINR net (ios m) (W m) (g m))) ∧
    ∃ qStar : ℝ, Filter.Tendsto (fun m ↦ minTargetSINR net (ios m) (W m) (g m))
      Filter.atTop (𝓝 qStar) := by
  have hinv : ∀ m : ℕ, ProblemP0Feasible net (ios m) (W m) ∧
      ∀ i : Fin net.numTargets, ∑ r : Fin net.numRx, ‖g m i r‖ ^ 2 = 1 := fun m ↦ by
    induction m with
    | zero => exact ⟨hP0, hg0⟩
    | succ m ih =>
      have hc := alg1_full_cycle_monotone net (ios m) (ios (m + 1)) (W m) (W (m + 1))
        (g m) (g (m + 1)) ih.1 (hstep m)
      exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  have hmono : Monotone (fun m ↦ minTargetSINR net (ios m) (W m) (g m)) :=
    monotone_nat_of_le_succ fun m ↦ by
      have hc := alg1_full_cycle_monotone net (ios m) (ios (m + 1)) (W m) (W (m + 1))
        (g m) (g (m + 1)) (hinv m).1 (hstep m)
      exact hc.1.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1))
  have hbdd : BddAbove (Set.range (fun m ↦ minTargetSINR net (ios m) (W m) (g m))) := by
    refine ⟨targetSinrUpperBound net ⟨0, net.targets_pos⟩, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm := (ProblemP0Feasible_iff net (ios m) (W m)).mp (hinv m).1
    exact minTargetSINR_le_of_norm_eq_one net (ios m) (W m) (g m) hm.1 hm.2.1 (hinv m).2
  exact ⟨hmono, hbdd, _, tendsto_atTop_ciSup hmono hbdd⟩

end
end Papers.arxiv_2307_06605
