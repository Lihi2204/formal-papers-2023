module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v1),
   https://arxiv.org/abs/2301.05469v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05469.Beamforming

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-Passive-IRS Benchmark (Scheme 2)

This module formalizes the all-passive-IRS (all-PIRS) benchmark (Scheme 2) for
`arXiv:2301.05469v1` under standard Lean axioms, modeling $J$ passive IRSs of $N_p$ elements each
with total BS transmit power budget $P_t + N_a P_a$, deriving its closed-form channel
factorization, stochastic Gaussian second-moment expectations, closed-form SNR
$\gamma_{\mathrm{P}}$ and harvested RF power $Q_{\mathrm{P}}$, and proving global optimality over
both phase vectors $\theta$ and arbitrary families of unimodular diagonal reflection matrices
$\Phi$.

## Main declarations

* **End-to-end channel and stochastic signal model**: `allPassiveScalar`,
  `allPassiveScalar_def`, `allPassiveScalar_eq`, `norm_allPassiveScalar_sq`,
  `allPassiveReceivedSignal`, `allPassiveReceivedSignal_def`, `allPassiveSnr`,
  `allPassiveSnr_def`, `allPassivePowerWpt`, `allPassivePowerWpt_def`,
  `allPassiveSignal_snr_eq`, `allPassivePowerWpt_eq`, `allPassiveReceivedSignal_totalPower_eq`.
* **Closed-form benchmark objectives and global optimality**: `gammaPassive`, `gammaPassive_def`,
  `powerPassive`, `powerPassive_def`, `gammaPassive_eq_powerPassive_div`,
  `allPassivePowerWpt_le_powerPassive`, `allPassivePowerWpt_at_optimal`,
  `allPassiveSnr_le_gammaPassive`, `allPassiveSnr_at_optimal`,
  `allPassivePowerWpt_le_powerPassive_of_isUnimodularDiag`,
  `allPassiveSnr_le_gammaPassive_of_isUnimodularDiag`.

## Source correspondence

Corresponds to Sections III.D.2 and IV.D.2 (Scheme 2, Equations 22 and 31) of
`Deployment_CL_final.tex` (`arXiv:2301.05469v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05469

open MeasureTheory ProbabilityTheory Complex PaperLib
open scoped BigOperators Matrix

/-! ### Private Algebraic and Product Helpers -/

section PrivateHelpers

private lemma pow_two_mul_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x ^ (2 * n) := by
  rw [mul_comm 2 n, pow_mul]
  exact sq_nonneg _

private lemma prod_Icc_norm_steeringAlignment_sq_le {l Na Np : ℕ}
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) {a b : ℕ}
    (h_ne : ∀ k ∈ Finset.Icc a b, k ≠ l) :
    ∏ k ∈ Finset.Icc a b, ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤
      (Np : ℝ) ^ (2 * (b + 1 - a)) := by
  have hterm : ∀ k ∈ Finset.Icc a b,
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤ (Np : ℝ) ^ 2 := by
    intro k hk
    have hbd : ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ≤ (Np : ℝ) :=
      (norm_steeringAlignment_phaseDiag_le_card (hsOut k) (hsIn k) (θ k)).trans_eq
        (by rw [nodeDim_of_ne (h_ne k hk)])
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hprod := Finset.prod_le_prod₀
    (fun k _ ↦ sq_nonneg ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖) hterm
  refine hprod.trans_eq ?_
  rw [Finset.prod_const, Nat.card_Icc, ← pow_mul, mul_comm]

end PrivateHelpers

/-! ### All-Passive-IRS Benchmark (Scheme 2) -/

section AllPassiveBenchmark

/-- End-to-end complex scalar channel through `J` passive IRSs of size `Np` each, modeled via
`nodeDim 0 0 Np`, `txPrefixChan`, `phaseDiag`, and `irsToUserRow`. -/
noncomputable def allPassiveScalar (κB κI κU dB dI dU lam : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) : ℂ :=
  (irsToUserRow κU dU lam (sOut J) * phaseDiag (θ J) *
    txPrefixChan κB κI dB dI lam 0 0 Np M h01t sIn sOut θ w J) 0 0

/-- Definitional unfolding of `allPassiveScalar`. -/
theorem allPassiveScalar_def (κB κI κU dB dI dU lam : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w =
      (irsToUserRow κU dU lam (sOut J) * phaseDiag (θ J) *
        txPrefixChan κB κI dB dI lam 0 0 Np M h01t sIn sOut θ w J) 0 0 := by
  rfl

/-- Closed-form factorization of `allPassiveScalar` for `1 ≤ J`. -/
theorem allPassiveScalar_eq (κB κI κU dB dI dU lam : ℝ) {J Np M : ℕ} (hJ : 1 ≤ J)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w =
      (κB : ℂ) * (κI : ℂ) ^ (J - 1) * (κU : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * (dU + bsAirsDist dB dI J) / lam)) *
        (star h01t ⬝ᵥ w) *
        ∏ k ∈ Finset.Icc 1 J, steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k)) := by
  rw [allPassiveScalar_def, txPrefixChan_eq κB κI dB dI lam 0 0 Np M h01t sIn sOut θ w hJ,
    irsToUserRow_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.smul_apply, smul_eq_mul, ← steeringAlignment_def]
  have hexp :
      Complex.exp (-Complex.I * (2 * Real.pi * (dU : ℂ) / lam)) *
          Complex.exp (-Complex.I * (2 * Real.pi * (bsAirsDist dB dI J : ℂ) / lam)) =
        Complex.exp (-Complex.I * (2 * Real.pi * (dU + bsAirsDist dB dI J) / lam)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hIcc : Finset.Icc 1 J = insert J (Finset.Icc 1 (J - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hJ_not : J ∉ Finset.Icc 1 (J - 1) := by simp only [Finset.mem_Icc]; omega
  have hprod :
      (∏ i ∈ Finset.Icc 1 (J - 1),
          steeringAlignment (sOut i) (sIn i) (phaseDiag (θ i))) *
        steeringAlignment (sOut J) (sIn J) (phaseDiag (θ J)) =
        ∏ k ∈ Finset.Icc 1 J, steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k)) := by
    rw [hIcc, Finset.prod_insert hJ_not]; ring
  calc
    _ = ((κB : ℂ) * (κI : ℂ) ^ (J - 1) * (κU : ℂ)) *
        (Complex.exp (-Complex.I * (2 * Real.pi * (dU : ℂ) / lam)) *
          Complex.exp (-Complex.I * (2 * Real.pi * (bsAirsDist dB dI J : ℂ) / lam))) *
        (star h01t ⬝ᵥ w) *
        ((∏ i ∈ Finset.Icc 1 (J - 1),
          steeringAlignment (sOut i) (sIn i) (phaseDiag (θ i))) *
          steeringAlignment (sOut J) (sIn J) (phaseDiag (θ J))) := by ring
    _ = _ := by rw [hexp, hprod]

/-- Squared modulus of `allPassiveScalar` for `1 ≤ J`. -/
theorem norm_allPassiveScalar_sq (κB κI κU dB dI dU lam : ℝ) {J Np M : ℕ} (hJ : 1 ≤ J)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w‖ ^ 2 =
      κB ^ 2 * κI ^ (2 * (J - 1)) * κU ^ 2 * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        ∏ k ∈ Finset.Icc 1 J,
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 := by
  rw [allPassiveScalar_eq κB κI κU dB dI dU lam hJ]
  have hnorm_exp :
      ‖Complex.exp (-Complex.I *
        (2 * Real.pi * ((dU : ℂ) + (bsAirsDist dB dI J : ℂ)) / lam))‖ = 1 := by
    have harg : -Complex.I *
          (2 * Real.pi * ((dU : ℂ) + (bsAirsDist dB dI J : ℂ)) / (lam : ℂ)) =
        Complex.I * ((-(2 * Real.pi * (dU + bsAirsDist dB dI J) / lam) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_pow]
  rw [hnorm_exp, one_pow, mul_one, sq_abs, sq_abs, ← pow_mul, mul_comm (J - 1) 2, pow_mul,
    sq_abs, ← pow_mul, Finset.prod_pow]

/-- Received baseband signal in the all-PIRS benchmark on `ComplexGaussianSpace 0`. -/
noncomputable def allPassiveReceivedSignal (κB κI κU dB dI dU lam : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ)
    (ω : ComplexGaussianSpace 0) : ℂ :=
  allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w * gaussSignal ω +
    gaussAwgn ω

/-- Definitional unfolding of `allPassiveReceivedSignal`. -/
theorem allPassiveReceivedSignal_def (κB κI κU dB dI dU lam : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ)
    (ω : ComplexGaussianSpace 0) :
    allPassiveReceivedSignal κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w ω =
      allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w * gaussSignal ω +
        gaussAwgn ω := by rfl

/-- Received SNR in the all-PIRS benchmark for noise variance `σSq`. -/
noncomputable def allPassiveSnr (κB κI κU dB dI dU lam σSq : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) : ℝ :=
  ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w‖ ^ 2 / σSq

/-- Definitional unfolding of `allPassiveSnr`. -/
theorem allPassiveSnr_def (κB κI κU dB dI dU lam σSq : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    allPassiveSnr κB κI κU dB dI dU lam σSq J Np M h01t sIn sOut θ w =
      ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w‖ ^ 2 / σSq := by rfl

/-- Received RF power (excluding receiver AWGN) in the all-PIRS benchmark. -/
noncomputable def allPassivePowerWpt (κB κI κU dB dI dU lam : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) : ℝ :=
  ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w‖ ^ 2

/-- Definitional unfolding of `allPassivePowerWpt`. -/
theorem allPassivePowerWpt_def (κB κI κU dB dI dU lam : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    allPassivePowerWpt κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w =
      ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w‖ ^ 2 := by rfl

/-- Expectation bridge for all-PIRS SNR under `complexGaussianMeasure 0 σ`. -/
theorem allPassiveSignal_snr_eq (κB κI κU dB dI dU lam σ : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    (∫ ω, ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w * gaussSignal ω‖ ^ 2
        ∂(complexGaussianMeasure 0 σ)) /
      (∫ ω, ‖gaussAwgn ω‖ ^ 2 ∂(complexGaussianMeasure 0 σ)) =
      allPassiveSnr κB κI κU dB dI dU lam (σ ^ 2) J Np M h01t sIn sOut θ w := by
  rw [integral_normSq_const_mul, integral_normSq_gaussSignal, mul_one,
    integral_normSq_gaussAwgn, allPassiveSnr_def]

/-- Expectation bridge for all-PIRS received RF power (excluding receiver AWGN) under
`complexGaussianMeasure 0 σ`. -/
theorem allPassivePowerWpt_eq (κB κI κU dB dI dU lam σ : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    ∫ ω, ‖allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w * gaussSignal ω‖ ^ 2
        ∂(complexGaussianMeasure 0 σ) =
      allPassivePowerWpt κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w := by
  rw [integral_normSq_const_mul, integral_normSq_gaussSignal, mul_one, allPassivePowerWpt_def]

/-- Total expected received power (including AWGN) in the all-PIRS benchmark. -/
theorem allPassiveReceivedSignal_totalPower_eq (κB κI κU dB dI dU lam σ : ℝ) (J Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ) :
    ∫ ω, ‖allPassiveReceivedSignal κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w ω‖ ^ 2
        ∂(complexGaussianMeasure 0 σ) =
      allPassivePowerWpt κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w + σ ^ 2 := by
  let a : ℂ := allPassiveScalar κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w
  have hrew : (fun ω : ComplexGaussianSpace 0 ↦
      ‖allPassiveReceivedSignal κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w ω‖ ^ 2) =
      fun ω ↦ ‖a * gaussSignal ω + (∑ i : Fin 0, (0 : ℂ) * gaussAirsNoise ω i) +
        gaussAwgn ω‖ ^ 2 := by
    ext ω; rw [allPassiveReceivedSignal_def]; simp [a]
  rw [hrew, integral_normSq_signal_add_airsNoise_add_awgn]
  simp [a, allPassivePowerWpt_def]

/-- Optimal closed-form SNR `γ_P` of the all-PIRS benchmark (Scheme 2) with BS power budget
`Pt + Na * Pa`. -/
noncomputable def gammaPassive (Pt Pa σSq κB κI κU : ℝ) (M Na Np J : ℕ) : ℝ :=
  (Pt + (Na : ℝ) * Pa) * (M : ℝ) * κB ^ 2 * κU ^ 2 * (Np : ℝ) ^ (2 * J) *
    κI ^ (2 * (J - 1)) / σSq

/-- Definitional unfolding of `gammaPassive`. -/
theorem gammaPassive_def (Pt Pa σSq κB κI κU : ℝ) (M Na Np J : ℕ) :
    gammaPassive Pt Pa σSq κB κI κU M Na Np J =
      (Pt + (Na : ℝ) * Pa) * (M : ℝ) * κB ^ 2 * κU ^ 2 * (Np : ℝ) ^ (2 * J) *
        κI ^ (2 * (J - 1)) / σSq := by rfl

/-- Optimal closed-form harvested RF power `Q_P` of the all-PIRS benchmark (Scheme 2) with BS
power budget `Pt + Na * Pa`. -/
noncomputable def powerPassive (Pt Pa κB κI κU : ℝ) (M Na Np J : ℕ) : ℝ :=
  (Pt + (Na : ℝ) * Pa) * (M : ℝ) * κB ^ 2 * κU ^ 2 * (Np : ℝ) ^ 2 *
    ((Np : ℝ) * κI) ^ (2 * (J - 1))

/-- Definitional unfolding of `powerPassive`. -/
theorem powerPassive_def (Pt Pa κB κI κU : ℝ) (M Na Np J : ℕ) :
    powerPassive Pt Pa κB κI κU M Na Np J =
      (Pt + (Na : ℝ) * Pa) * (M : ℝ) * κB ^ 2 * κU ^ 2 * (Np : ℝ) ^ 2 *
        ((Np : ℝ) * κI) ^ (2 * (J - 1)) := by rfl

/-- For `1 ≤ J`, `gammaPassive` equals `powerPassive / σSq`. -/
theorem gammaPassive_eq_powerPassive_div (Pt Pa σSq κB κI κU : ℝ) {M Na Np J : ℕ}
    (hJ : 1 ≤ J) :
    gammaPassive Pt Pa σSq κB κI κU M Na Np J =
      powerPassive Pt Pa κB κI κU M Na Np J / σSq := by
  rw [gammaPassive_def, powerPassive_def, show 2 * J = 2 + 2 * (J - 1) by omega, pow_add, mul_pow]
  ring

/-- Global upper bound `allPassivePowerWpt ≤ powerPassive` over all unit-modulus phases `θ` and BS
beamformers `w` satisfying `∑ m, ‖w m‖^2 ≤ Pt + Na * Pa`. -/
theorem allPassivePowerWpt_le_powerPassive {κB κI κU dB dI dU lam Pt Pa : ℝ}
    {J Na Np M : ℕ} (hJ : 1 ≤ J) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt + (Na : ℝ) * Pa) :
    allPassivePowerWpt κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w ≤
      powerPassive Pt Pa κB κI κU M Na Np J := by
  rw [allPassivePowerWpt_def, norm_allPassiveScalar_sq _ _ _ _ _ _ _ hJ, powerPassive_def]
  have hw_bd :=
    (norm_dotProduct_sq_le_sum_normSq_mul hh w).trans
      (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg M))
  have hprod_bd : ∏ k ∈ Finset.Icc 1 J,
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤ (Np : ℝ) ^ (2 * J) := by
    have hle := prod_Icc_norm_steeringAlignment_sq_le (l := 0) (Na := 0) (Np := Np)
      hsIn hsOut θ (a := 1) (b := J) fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega
    rwa [show J + 1 - 1 = J by omega] at hle
  have hκI_sq := pow_two_mul_nonneg κI (J - 1)
  have hPt_nn : 0 ≤ Pt + (Na : ℝ) * Pa := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hw
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 J,
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hmerge := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hw_bd (mul_nonneg (sq_nonneg κB) hκI_sq))
      hprod_bd hprod_nn (by positivity))
    (sq_nonneg κU)
  refine hmerge.trans_eq' ?_ |>.trans_eq ?_
  · ring
  · rw [show 2 * J = 2 + 2 * (J - 1) by omega, pow_add, mul_pow]; ring

/-- Achieving `powerPassive` in the all-PIRS benchmark at
`θOpt := fun k ↦ optimalIrsPhase (sOut k) (sIn k)` and
`wOpt := optimalBsBeam (Pt + Na * Pa) h01t`. -/
theorem allPassivePowerWpt_at_optimal {κB κI κU dB dI dU lam Pt Pa : ℝ}
    {J Na Np M : ℕ} (hJ : 1 ≤ J) (hM : 1 ≤ M) (hP : 0 ≤ Pt + (Na : ℝ) * Pa)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1) :
    allPassivePowerWpt κB κI κU dB dI dU lam J Np M h01t sIn sOut
        (fun k ↦ optimalIrsPhase (sOut k) (sIn k)) (optimalBsBeam (Pt + (Na : ℝ) * Pa) h01t) =
      powerPassive Pt Pa κB κI κU M Na Np J := by
  rw [allPassivePowerWpt_def, norm_allPassiveScalar_sq _ _ _ _ _ _ _ hJ,
    dotProduct_optimalBsBeam hP hM hh, Real.sq_sqrt (by positivity), powerPassive_def]
  have hcongr : ∏ k ∈ Finset.Icc 1 J,
      ‖steeringAlignment (sOut k) (sIn k)
        (phaseDiag (optimalIrsPhase (sOut k) (sIn k)))‖ ^ 2 =
      ∏ _k ∈ Finset.Icc 1 J, (Np : ℝ) ^ 2 := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [norm_steeringAlignment_optimalIrsPhase (hsOut k) (hsIn k),
      nodeDim_of_ne (by simp only [Finset.mem_Icc] at hk; omega)]
  rw [hcongr, Finset.prod_const, Nat.card_Icc, show J + 1 - 1 = J by omega, ← pow_mul, mul_comm,
    show 2 * J = 2 + 2 * (J - 1) by omega, pow_add, mul_pow]
  ring

/-- Global upper bound `allPassiveSnr ≤ gammaPassive` over all unit-modulus phases `θ` and BS
beamformers `w` satisfying `∑ m, ‖w m‖^2 ≤ Pt + Na * Pa`. -/
theorem allPassiveSnr_le_gammaPassive {κB κI κU dB dI dU lam σSq Pt Pa : ℝ}
    (hσ : 0 < σSq) {J Na Np M : ℕ} (hJ : 1 ≤ J) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ) (w : Fin M → ℂ)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt + (Na : ℝ) * Pa) :
    allPassiveSnr κB κI κU dB dI dU lam σSq J Np M h01t sIn sOut θ w ≤
      gammaPassive Pt Pa σSq κB κI κU M Na Np J := by
  rw [allPassiveSnr_def, gammaPassive_eq_powerPassive_div Pt Pa σSq κB κI κU hJ]
  exact div_le_div_of_nonneg_right
    (allPassivePowerWpt_le_powerPassive hJ hh hsIn hsOut θ w hw) hσ.le

/-- Achieving `gammaPassive` in the all-PIRS benchmark at
`θOpt := fun k ↦ optimalIrsPhase (sOut k) (sIn k)` and
`wOpt := optimalBsBeam (Pt + Na * Pa) h01t`. -/
theorem allPassiveSnr_at_optimal {κB κI κU dB dI dU lam σSq Pt Pa : ℝ}
    {J Na Np M : ℕ} (hJ : 1 ≤ J) (hM : 1 ≤ M) (hP : 0 ≤ Pt + (Na : ℝ) * Pa)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1) :
    allPassiveSnr κB κI κU dB dI dU lam σSq J Np M h01t sIn sOut
        (fun k ↦ optimalIrsPhase (sOut k) (sIn k)) (optimalBsBeam (Pt + (Na : ℝ) * Pa) h01t) =
      gammaPassive Pt Pa σSq κB κI κU M Na Np J := by
  rw [allPassiveSnr_def, gammaPassive_eq_powerPassive_div Pt Pa σSq κB κI κU hJ]
  congr 1
  exact allPassivePowerWpt_at_optimal hJ hM hP hh hsIn hsOut

/-- Matrix-level global optimality for all-PIRS WPT harvested power over arbitrary families of
unimodular diagonal reflection matrices `Φ`: every family `Φ` satisfying
`InformationTheory.IsUnimodularDiag (Φ k)` admits a phase realization `θ` with
`Φ k = phaseDiag (θ k)` whose received WPT power is bounded above by `powerPassive` whenever the
BS power budget `∑ m, ‖w m‖^2 ≤ Pt + Na * Pa` holds. -/
theorem allPassivePowerWpt_le_powerPassive_of_isUnimodularDiag {κB κI κU dB dI dU lam Pt Pa : ℝ}
    {J Na Np M : ℕ} (hJ : 1 ≤ J) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (Φ : (k : ℕ) → Matrix (Fin (nodeDim 0 0 Np k)) (Fin (nodeDim 0 0 Np k)) ℂ)
    (hΦ : ∀ k, InformationTheory.IsUnimodularDiag (Φ k)) (w : Fin M → ℂ)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt + (Na : ℝ) * Pa) :
    ∃ θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ,
      (∀ k, Φ k = phaseDiag (θ k)) ∧
      allPassivePowerWpt κB κI κU dB dI dU lam J Np M h01t sIn sOut θ w ≤
        powerPassive Pt Pa κB κI κU M Na Np J := by
  have hex : ∀ k, ∃ θk : Fin (nodeDim 0 0 Np k) → ℝ, Φ k = phaseDiag θk := fun k ↦
    (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag (Φ k)).mp (hΦ k)
  choose θ hθ using hex
  exact ⟨θ, hθ, allPassivePowerWpt_le_powerPassive hJ hh hsIn hsOut θ w hw⟩

/-- Matrix-level global optimality for all-PIRS WIT SNR over arbitrary families of unimodular
diagonal reflection matrices `Φ`: every family `Φ` satisfying
`InformationTheory.IsUnimodularDiag (Φ k)` admits a phase realization `θ` with
`Φ k = phaseDiag (θ k)` whose received SNR is bounded above by `gammaPassive` whenever the BS
power budget `∑ m, ‖w m‖^2 ≤ Pt + Na * Pa` holds. -/
theorem allPassiveSnr_le_gammaPassive_of_isUnimodularDiag {κB κI κU dB dI dU lam σSq Pt Pa : ℝ}
    (hσ : 0 < σSq) {J Na Np M : ℕ} (hJ : 1 ≤ J) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (Φ : (k : ℕ) → Matrix (Fin (nodeDim 0 0 Np k)) (Fin (nodeDim 0 0 Np k)) ℂ)
    (hΦ : ∀ k, InformationTheory.IsUnimodularDiag (Φ k)) (w : Fin M → ℂ)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt + (Na : ℝ) * Pa) :
    ∃ θ : (k : ℕ) → Fin (nodeDim 0 0 Np k) → ℝ,
      (∀ k, Φ k = phaseDiag (θ k)) ∧
      allPassiveSnr κB κI κU dB dI dU lam σSq J Np M h01t sIn sOut θ w ≤
        gammaPassive Pt Pa σSq κB κI κU M Na Np J := by
  have hex : ∀ k, ∃ θk : Fin (nodeDim 0 0 Np k) → ℝ, Φ k = phaseDiag θk := fun k ↦
    (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag (Φ k)).mp (hΦ k)
  choose θ hθ using hex
  exact ⟨θ, hθ, allPassiveSnr_le_gammaPassive hσ hJ hh hsIn hsOut θ w hw⟩

end AllPassiveBenchmark

end Papers.arxiv_2301_05469
