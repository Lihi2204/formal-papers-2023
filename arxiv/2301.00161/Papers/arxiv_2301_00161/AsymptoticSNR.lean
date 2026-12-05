module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.Defs
public import Papers.arxiv_2301_00161.RayleighFading

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic SNR Performance Analysis for Passive and Active RISs

Formalization of the single-user single-input single-output (SU-SISO) asymptotic signal-to-noise
ratio (SNR) analysis and comparison between passive and active reconfigurable intelligent surfaces
(RISs) from Section III of `arXiv:2301.00161v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_00161.suSisoPassiveSNR`,
  `Papers.arxiv_2301_00161.suSisoActiveSNR`: instantaneous SU-SISO SNR expressions for passive
  and active RIS aided links with coherent phase alignment and uniform active reflection gain.
* `Papers.arxiv_2301_00161.suSisoPassiveSNR_eq_userSINR`,
  `Papers.arxiv_2301_00161.suSisoActiveSNR_eq_userSINR`,
  `Papers.arxiv_2301_00161.risReflectPowerUsed_suSisoActive_eq`: specialization of the general
  MU-MISO network model (`userSINR`, `risReflectPowerUsed`) to $M = 1, K = 1$ with zero direct
  link, coherent phase shifts $\theta_n = -\arg(f_n^* g_n)$, and uniform active gain saturating
  the RIS reflection power constraint.
* `Papers.arxiv_2301_00161.passiveAsympSNRConst`,
  `Papers.arxiv_2301_00161.activeAsympSNRConst`,
  `Papers.arxiv_2301_00161.passiveVsActiveMinElements`: asymptotic SNR scaling constants and
  cross-over element-count threshold.
* `Papers.arxiv_2301_00161.lemma1_passive_asymp_snr_ae`,
  `Papers.arxiv_2301_00161.lemma1_passive_asymp_snr_expectation`,
  `Papers.arxiv_2301_00161.lemma2_active_asymp_snr_ae`,
  `Papers.arxiv_2301_00161.lemma2_active_asymp_snr_expectation`: almost-sure and expected
  asymptotic SNR limits ($\Theta(N^2)$ for passive RISs vs. $\Theta(N)$ for active RISs).
* `Papers.arxiv_2301_00161.remark1_active_snr_lt_pBSMax_upperBound`,
  `Papers.arxiv_2301_00161.remark1_active_snr_tendsto_pBSMax_atTop`,
  `Papers.arxiv_2301_00161.remark1_active_snr_lt_pAMax_upperBound`,
  `Papers.arxiv_2301_00161.remark1_active_snr_tendsto_pAMax_atTop`,
  `Papers.arxiv_2301_00161.lemma3_passive_outperforms_active_iff`,
  `Papers.arxiv_2301_00161.lemma3_active_outperforms_passive_of_lt`,
  `Papers.arxiv_2301_00161.section3_numerical_comparison`: power-scaling upper bounds and limits,
  element-count threshold characterization, and exact numerical evaluation at $-70\text{ dBm}$
  noise and $-70\text{ dB}$ channel path loss.

## Source correspondence

* Section III-A (`sec:PA`, `subsec:PA1`, `eqn:ag_passive`, `eqn:ag_active`):
  `suSisoPassiveSNR`, `suSisoActiveSNR`, `suSisoPassiveSNR_eq_userSINR`,
  `suSisoActiveSNR_eq_userSINR`, `passiveAsympSNRConst`, `activeAsympSNRConst`,
  `lemma1_passive_asymp_snr_ae`, `lemma1_passive_asymp_snr_expectation`,
  `lemma2_active_asymp_snr_ae`, `lemma2_active_asymp_snr_expectation`,
  `remark1_active_snr_lt_pBSMax_upperBound`, `remark1_active_snr_tendsto_pBSMax_atTop`,
  `remark1_active_snr_lt_pAMax_upperBound`, `remark1_active_snr_tendsto_pAMax_atTop`.
* Section III-B (`subsec:PA2`, `eqn:N_>`): `passiveVsActiveMinElements`,
  `lemma3_passive_outperforms_active_iff`, `lemma3_active_outperforms_passive_of_lt`,
  `section3_numerical_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

/-! ### SU-SISO Instantaneous SNR and Asymptotic Constants -/

/-- Instantaneous SNR achieved by an $N$-element passive RIS in an obstructed SU-SISO link with
BS transmit power budget $P_{\mathrm{BS}}^{\max}$, user AWGN variance $\sigma^2$, RIS-to-user
channel $\mathbf{f}$, BS-to-RIS channel $\mathbf{g}$, and coherent phase alignment. -/
def suSisoPassiveSNR {N : ℕ} (pBSMax σSq : ℝ) (f g : Fin N → ℂ) : ℝ :=
  pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 / σSq

/-- Definitional unfolding of `suSisoPassiveSNR`. -/
theorem suSisoPassiveSNR_def {N : ℕ} (pBSMax σSq : ℝ) (f g : Fin N → ℂ) :
    suSisoPassiveSNR pBSMax σSq f g = pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 / σSq :=
  rfl

/-- Nonnegativity of `suSisoPassiveSNR` for nonnegative transmit power and strictly positive
noise variance $\sigma^2 > 0$. -/
theorem suSisoPassiveSNR_nonneg {N : ℕ} {pBSMax σSq : ℝ} (hp : 0 ≤ pBSMax) (hσ : 0 < σSq)
    (f g : Fin N → ℂ) :
    0 ≤ suSisoPassiveSNR pBSMax σSq f g := by
  rw [suSisoPassiveSNR_def]
  exact div_nonneg (mul_nonneg hp (sq_nonneg _)) hσ.le

/-- Instantaneous SNR achieved by an $N$-element active RIS in an obstructed SU-SISO link with
BS transmit power $P_{\mathrm{BS}}^{\max}$, active RIS reflect power $P_{\mathrm{A}}^{\max}$,
user noise variance $\sigma^2$, RIS dynamic noise variance $\sigma_v^2$, coherent phase
alignment, and uniform amplification factor saturating the RIS reflection power constraint. -/
def suSisoActiveSNR {N : ℕ} (pBSMax pAMax σSq σvSq : ℝ) (f g : Fin N → ℂ) : ℝ :=
  pBSMax * pAMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 /
    (pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) +
      pBSMax * σSq * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σSq * σvSq)

/-- Definitional unfolding of `suSisoActiveSNR`. -/
theorem suSisoActiveSNR_def {N : ℕ} (pBSMax pAMax σSq σvSq : ℝ) (f g : Fin N → ℂ) :
    suSisoActiveSNR pBSMax pAMax σSq σvSq f g =
      pBSMax * pAMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 /
        (pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) +
          pBSMax * σSq * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σSq * σvSq) :=
  rfl

/-- Nonnegativity of `suSisoActiveSNR` for $N \ge 1$, nonnegative power budgets, and strictly
positive noise variances $\sigma^2 > 0, \sigma_v^2 > 0$. -/
theorem suSisoActiveSNR_nonneg {N : ℕ} (hN : 1 ≤ N) {pBSMax pAMax σSq σvSq : ℝ}
    (hpBS : 0 ≤ pBSMax) (hpA : 0 ≤ pAMax) (hσ : 0 < σSq) (hσv : 0 < σvSq)
    (f g : Fin N → ℂ) :
    0 ≤ suSisoActiveSNR pBSMax pAMax σSq σvSq f g := by
  rw [suSisoActiveSNR_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hden :
      0 < pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) +
        pBSMax * σSq * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σSq * σvSq :=
    add_pos_of_nonneg_of_pos
      (add_nonneg
        (mul_nonneg (mul_nonneg hpA hσv.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (mul_nonneg hpBS hσ.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (mul_pos (mul_pos hNpos hσ) hσv)
  exact div_nonneg (mul_nonneg (mul_nonneg hpBS hpA) (sq_nonneg _)) hden.le

private lemma star_mul_exp_neg_arg_mul (a b : ℂ) :
    star a * Complex.exp (((-Complex.arg (star a * b) : ℝ) : ℂ) * Complex.I) * b =
      ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by
  have hpol :
      (‖star a * b‖ : ℂ) * Complex.exp ((Complex.arg (star a * b) : ℂ) * Complex.I) =
        star a * b :=
    Complex.norm_mul_exp_arg_mul_I (star a * b)
  calc
    star a * Complex.exp (((-Complex.arg (star a * b) : ℝ) : ℂ) * Complex.I) * b
        = (star a * b) * Complex.exp (-(Complex.arg (star a * b) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_neg]
          simp only [mul_assoc, mul_comm (Complex.exp _)]
    _ = ((‖star a * b‖ : ℂ) * Complex.exp ((Complex.arg (star a * b) : ℂ) * Complex.I)) *
          Complex.exp (-(Complex.arg (star a * b) : ℂ) * Complex.I) := by
          rw [hpol]
    _ = (‖star a * b‖ : ℂ) *
          (Complex.exp ((Complex.arg (star a * b) : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg (star a * b) : ℂ) * Complex.I)) := by
          rw [mul_assoc]
    _ = (‖star a * b‖ : ℂ) := by
          rw [← Complex.exp_add]
          simp
    _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by
          simp

private lemma norm_exp_ofReal_mul_I_eq_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- Specialization of `userSINR` to an obstructed SU-SISO network ($M = 1, K = 1$, $\mathbf{h} = 0$)
with passive RIS ($p_n = 1, \sigma_v^2 = 0$), full BS power $w = \sqrt{P_{\mathrm{BS}}^{\max}}$,
and coherent phase shifts $\theta_n = -\arg(f_n^* g_n)$. -/
theorem suSisoPassiveSNR_eq_userSINR {N : ℕ} {pBSMax σSq : ℝ}
    (hpBS : 0 ≤ pBSMax) (hσ : 0 < σSq) (f g : Fin N → ℂ) :
    let net : ActiveRISNetwork 1 1 N :=
      { G := Matrix.of fun n _ ↦ g n
        h := 0
        f := fun _ n ↦ f n
        σvSq := 0
        σSq := σSq
        pBSMax := pBSMax
        pAMax := pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2)
        σvSq_nonneg := le_rfl
        σSq_pos := hσ
        pBSMax_nonneg := hpBS
        pAMax_nonneg := by positivity }
    let bf : ActiveRISBeamforming 1 1 N :=
      { w := fun _ _ ↦ (Real.sqrt pBSMax : ℂ)
        p := fun _ ↦ 1
        θ := fun n ↦ -Complex.arg (star (f n) * g n) }
    userSINR net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) 0 =
      suSisoPassiveSNR pBSMax σSq f g := by
  intro net bf
  rw [userSINR_def, suSisoPassiveSNR_def, amplificationMatrix_mul_phaseShiftMatrix]
  set d : Fin N → ℂ := fun n ↦ (bf.p n : ℂ) * Complex.exp ((bf.θ n : ℂ) * Complex.I)
  have hchan :
      equivChannelConj net (Matrix.diagonal d) 0 0 =
        ((∑ n : Fin N, ‖f n‖ * ‖g n‖ : ℝ) : ℂ) := by
    rw [equivChannelConj_diagonal]
    simp only [net, bf, d, Pi.zero_apply, star_zero, zero_add, Complex.ofReal_one, one_mul,
      Matrix.of_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ star_mul_exp_neg_arg_mul (f n) (g n)
  have hdot :
      ‖dotProduct (equivChannelConj net (Matrix.diagonal d) 0) (bf.w 0)‖ ^ 2 =
        pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 := by
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hchan]
    have hw : bf.w 0 0 = (Real.sqrt pBSMax : ℂ) := rfl
    rw [hw, ← Complex.ofReal_mul, Complex.norm_of_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hpBS, mul_comm]
  have hden :
      userInterferencePlusNoise net bf.w (Matrix.diagonal d) 0 = σSq := by
    rw [userInterferencePlusNoise_def]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by ext x; fin_cases x; simp
    have hσv : net.σvSq = 0 := rfl
    have hσeq : net.σSq = σSq := rfl
    rw [herase, Finset.sum_empty, hσv, hσeq, mul_zero, add_zero, zero_add]
  rw [hdot, hden]

/-- Specialization of `userSINR` to an obstructed SU-SISO network ($M = 1, K = 1$, $\mathbf{h} = 0$)
with active RIS, full BS power $w = \sqrt{P_{\mathrm{BS}}^{\max}}$, coherent phase shifts
$\theta_n = -\arg(f_n^* g_n)$, and uniform amplification factor
$p = \sqrt{P_{\mathrm{A}}^{\max} / (P_{\mathrm{BS}}^{\max} \sum_n |g_n|^2 + N \sigma_v^2)}$ when
the RIS input-plus-noise power denominator is strictly positive. -/
theorem suSisoActiveSNR_eq_userSINR {N : ℕ} {pBSMax pAMax σSq σvSq : ℝ}
    (hpBS : 0 ≤ pBSMax) (hpA : 0 ≤ pAMax) (hσ : 0 < σSq) (hσv : 0 ≤ σvSq)
    (f g : Fin N → ℂ)
    (hdenom : 0 < pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σvSq) :
    let denom : ℝ := pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σvSq
    let pVal : ℝ := Real.sqrt (pAMax / denom)
    let net : ActiveRISNetwork 1 1 N :=
      { G := Matrix.of fun n _ ↦ g n
        h := 0
        f := fun _ n ↦ f n
        σvSq := σvSq
        σSq := σSq
        pBSMax := pBSMax
        pAMax := pAMax
        σvSq_nonneg := hσv
        σSq_pos := hσ
        pBSMax_nonneg := hpBS
        pAMax_nonneg := hpA }
    let bf : ActiveRISBeamforming 1 1 N :=
      { w := fun _ _ ↦ (Real.sqrt pBSMax : ℂ)
        p := fun _ ↦ pVal
        θ := fun n ↦ -Complex.arg (star (f n) * g n) }
    userSINR net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) 0 =
      suSisoActiveSNR pBSMax pAMax σSq σvSq f g := by
  intro denom pVal net bf
  rw [userSINR_def, suSisoActiveSNR_def, amplificationMatrix_mul_phaseShiftMatrix]
  set d : Fin N → ℂ := fun n ↦ (bf.p n : ℂ) * Complex.exp ((bf.θ n : ℂ) * Complex.I)
  have hdNorm : ∀ n : Fin N, ‖d n‖ = pVal := fun n ↦ by
    dsimp [d, bf]
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp_ofReal_mul_I_eq_one,
      mul_one]
  have hchan :
      equivChannelConj net (Matrix.diagonal d) 0 0 =
        ((pVal * ∑ n : Fin N, ‖f n‖ * ‖g n‖ : ℝ) : ℂ) := by
    rw [equivChannelConj_diagonal]
    simp only [net, bf, d, Pi.zero_apply, star_zero, zero_add, Matrix.of_apply,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmul :
        star (f n) * ((pVal : ℂ) * Complex.exp (((-Complex.arg (star (f n) * g n) : ℝ) : ℂ) *
          Complex.I)) * g n =
          (pVal : ℂ) * (star (f n) * Complex.exp (((-Complex.arg (star (f n) * g n) : ℝ) : ℂ) *
            Complex.I) * g n) := by
      ring
    rw [hmul, star_mul_exp_neg_arg_mul (f n) (g n), Complex.ofReal_mul]
  have hpVal_nonneg : 0 ≤ pVal := Real.sqrt_nonneg _
  have hS1_nonneg : 0 ≤ ∑ n : Fin N, ‖f n‖ * ‖g n‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hdot :
      ‖dotProduct (equivChannelConj net (Matrix.diagonal d) 0) (bf.w 0)‖ ^ 2 =
        pVal ^ 2 * pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 := by
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hchan]
    have hw : bf.w 0 0 = (Real.sqrt pBSMax : ℂ) := rfl
    rw [hw, ← Complex.ofReal_mul, Complex.norm_of_nonneg (mul_nonneg
      (mul_nonneg hpVal_nonneg hS1_nonneg) (Real.sqrt_nonneg _)), mul_pow, mul_pow,
      Real.sq_sqrt hpBS]
    ring
  have hden :
      userInterferencePlusNoise net bf.w (Matrix.diagonal d) 0 =
        pVal ^ 2 * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) + σSq := by
    rw [userInterferencePlusNoise_def, risNoiseGainSq_diagonal]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by ext x; fin_cases x; simp
    have hfnet : ∀ n : Fin N, net.f 0 n = f n := fun _ ↦ rfl
    have hσv : net.σvSq = σvSq := rfl
    have hσeq : net.σSq = σSq := rfl
    rw [herase, Finset.sum_empty, zero_add, hσv, hσeq]
    simp_rw [hfnet, hdNorm, ← Finset.sum_mul]
    ring
  have hpSq : pVal ^ 2 = pAMax / denom := Real.sq_sqrt (div_nonneg hpA hdenom.le)
  rw [hdot, hden, hpSq]
  have hs1 : 0 ≤ ∑ n : Fin N, ‖f n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbot_pos :
      0 < pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) +
        pBSMax * σSq * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σSq * σvSq := by
    have heq :
        pBSMax * σSq * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σSq * σvSq = σSq * denom := by
      dsimp [denom]; ring
    linarith [show 0 ≤ pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) by positivity,
      show 0 < σSq * denom by exact mul_pos hσ hdenom]
  have hbot_sub_pos :
      0 < (pAMax / denom) * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) + σSq :=
    add_pos_of_nonneg_of_pos (by positivity) hσ
  rw [div_eq_div_iff hbot_sub_pos.ne' hbot_pos.ne']
  have hmul : (pAMax / denom) * denom = pAMax := div_mul_cancel₀ _ hdenom.ne'
  calc
    ((pAMax / denom) * pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2) *
        (pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) +
          pBSMax * σSq * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σSq * σvSq)
        = ((pAMax / denom) * pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2) *
            (pAMax * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) + σSq * denom) := by
          dsimp [denom]; ring
    _ = (pBSMax * pAMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2) *
          ((pAMax / denom) * σvSq * (∑ n : Fin N, ‖f n‖ ^ 2) + σSq) := by
          linear_combination (pBSMax * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 * σSq) * hmul

/-- The uniform active RIS gain $p = \sqrt{P_{\mathrm{A}}^{\max} / (P_{\mathrm{BS}}^{\max}
\sum_n |g_n|^2 + N \sigma_v^2)}$ saturates the RIS reflection power constraint $\mathrm{C}_2$
whenever the denominator is strictly positive. -/
theorem risReflectPowerUsed_suSisoActive_eq {N : ℕ} {pBSMax pAMax σSq σvSq : ℝ}
    (hpBS : 0 ≤ pBSMax) (hpA : 0 ≤ pAMax) (hσ : 0 < σSq) (hσv : 0 ≤ σvSq)
    (f g : Fin N → ℂ)
    (hdenom : 0 < pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σvSq) :
    let denom : ℝ := pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2) + (N : ℝ) * σvSq
    let pVal : ℝ := Real.sqrt (pAMax / denom)
    let net : ActiveRISNetwork 1 1 N :=
      { G := Matrix.of fun n _ ↦ g n
        h := 0
        f := fun _ n ↦ f n
        σvSq := σvSq
        σSq := σSq
        pBSMax := pBSMax
        pAMax := pAMax
        σvSq_nonneg := hσv
        σSq_pos := hσ
        pBSMax_nonneg := hpBS
        pAMax_nonneg := hpA }
    let bf : ActiveRISBeamforming 1 1 N :=
      { w := fun _ _ ↦ (Real.sqrt pBSMax : ℂ)
        p := fun _ ↦ pVal
        θ := fun n ↦ -Complex.arg (star (f n) * g n) }
    risReflectPowerUsed net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) = pAMax := by
  intro denom pVal net bf
  rw [amplificationMatrix_mul_phaseShiftMatrix, risReflectPowerUsed_diagonal]
  set d : Fin N → ℂ := fun n ↦ (bf.p n : ℂ) * Complex.exp ((bf.θ n : ℂ) * Complex.I)
  have hdNorm : ∀ n : Fin N, ‖d n‖ = pVal := fun n ↦ by
    dsimp [d, bf]
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp_ofReal_mul_I_eq_one,
      mul_one]
  have hGw : ∀ n : Fin N, (net.G.mulVec (bf.w 0)) n = g n * (Real.sqrt pBSMax : ℂ) := fun n ↦ by
    simp [net, bf, Matrix.mulVec, dotProduct]
  have hpSq : pVal ^ 2 = pAMax / denom := Real.sq_sqrt (div_nonneg hpA hdenom.le)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, euclideanNormSq_def]
  have hterm1 :
      (∑ n : Fin N, ‖d n * (net.G.mulVec (bf.w 0)) n‖ ^ 2) =
        pVal ^ 2 * pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2) := by
    simp_rw [hGw, norm_mul, hdNorm, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hpBS, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hterm2 : (∑ n : Fin N, ‖d n‖ ^ 2) * net.σvSq = pVal ^ 2 * ((N : ℝ) * σvSq) := by
    have hσv : net.σvSq = σvSq := rfl
    simp_rw [hdNorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hσv]
    ring
  rw [hterm1, hterm2]
  calc
    pVal ^ 2 * pBSMax * (∑ n : Fin N, ‖g n‖ ^ 2) + pVal ^ 2 * ((N : ℝ) * σvSq)
        = pVal ^ 2 * denom := by dsimp [denom]; ring
    _ = pAMax := by rw [hpSq, div_mul_cancel₀ _ hdenom.ne']

/-- Asymptotic SNR scaling constant for a passive RIS aided SU-SISO system under independent
Rayleigh fading ($\gamma_{\mathrm{passive}} / N^2 \to \mathrm{passiveAsympSNRConst}$). -/
def passiveAsympSNRConst (pBSMax ϱfSq ϱgSq σSq : ℝ) : ℝ :=
  pBSMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * σSq)

/-- Definitional unfolding of `passiveAsympSNRConst`. -/
theorem passiveAsympSNRConst_def (pBSMax ϱfSq ϱgSq σSq : ℝ) :
    passiveAsympSNRConst pBSMax ϱfSq ϱgSq σSq =
      pBSMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * σSq) :=
  rfl

/-- Asymptotic SNR scaling constant for an active RIS aided SU-SISO system under independent
Rayleigh fading ($\gamma_{\mathrm{active}} / N \to \mathrm{activeAsympSNRConst}$). -/
def activeAsympSNRConst (pBSMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ) : ℝ :=
  pBSMax * pAMax * Real.pi ^ 2 * ϱfSq * ϱgSq /
    (16 * (pAMax * σvSq * ϱfSq + pBSMax * σSq * ϱgSq + σSq * σvSq))

/-- Definitional unfolding of `activeAsympSNRConst`. -/
theorem activeAsympSNRConst_def (pBSMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ) :
    activeAsympSNRConst pBSMax pAMax ϱfSq ϱgSq σSq σvSq =
      pBSMax * pAMax * Real.pi ^ 2 * ϱfSq * ϱgSq /
        (16 * (pAMax * σvSq * ϱfSq + pBSMax * σSq * ϱgSq + σSq * σvSq)) :=
  rfl

/-- Minimum number of RIS elements required for a passive RIS to outperform an active RIS in
asymptotic SU-SISO SNR. -/
def passiveVsActiveMinElements (pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ) : ℝ :=
  (pBSAMax / pBSPMax) *
    (pAMax * σSq / (pAMax * σvSq * ϱfSq + pBSAMax * σSq * ϱgSq + σSq * σvSq))

/-- Definitional unfolding of `passiveVsActiveMinElements`. -/
theorem passiveVsActiveMinElements_def (pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ) :
    passiveVsActiveMinElements pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq =
      (pBSAMax / pBSPMax) *
        (pAMax * σSq / (pAMax * σvSq * ϱfSq + pBSAMax * σSq * ϱgSq + σSq * σvSq)) :=
  rfl

/-! ### Lemma 1: Asymptotic SNR for Passive RISs -/

/-- Almost-sure $\Theta(N^2)$ asymptotic SNR convergence for an $N$-element passive RIS aided
SU-SISO system under independent Rayleigh-fading channels. -/
theorem lemma1_passive_asymp_snr_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ϱf ϱg pBSMax σSq : ℝ} (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg) (hpBS : 0 ≤ pBSMax) (hσ : 0 < σSq)
    {f g : ℕ → Ω → ℂ}
    (hfg : IndepFun (fun ω n ↦ f n ω) (fun ω n ↦ g n ω) P)
    (hfIndep : iIndepFun f P) (hgIndep : iIndepFun g P)
    (hfLaw : ∀ n, HasLaw (f n) (scaledComplexGaussianMeasure ϱf) P)
    (hgLaw : ∀ n, HasLaw (g n) (scaledComplexGaussianMeasure ϱg) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦
        suSisoPassiveSNR pBSMax σSq (fun i : Fin N ↦ f i ω) (fun i : Fin N ↦ g i ω) /
          (N : ℝ) ^ 2)
      Filter.atTop (nhds (passiveAsympSNRConst pBSMax (ϱf ^ 2) (ϱg ^ 2) σSq)) := by
  filter_upwards [strong_law_norm_mul_ae hϱf hϱg hfg hfIndep hgIndep hfLaw hgLaw] with ω hω
  have hamp :
      Filter.Tendsto
        (fun N : ℕ ↦
          (Real.sqrt pBSMax / Real.sqrt σSq) *
            ((∑ i ∈ Finset.range N, ‖f i ω‖ * ‖g i ω‖) / (N : ℝ)))
        Filter.atTop
        (nhds ((Real.sqrt pBSMax / Real.sqrt σSq) * (ϱf * ϱg * Real.pi / 4))) :=
    hω.const_mul (Real.sqrt pBSMax / Real.sqrt σSq)
  have hlim := hamp.pow 2
  have hconst :
      ((Real.sqrt pBSMax / Real.sqrt σSq) * (ϱf * ϱg * Real.pi / 4)) ^ 2 =
        passiveAsympSNRConst pBSMax (ϱf ^ 2) (ϱg ^ 2) σSq := by
    rw [passiveAsympSNRConst_def, mul_pow, div_pow, Real.sq_sqrt hpBS, Real.sq_sqrt hσ.le]
    ring
  rw [hconst] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [suSisoPassiveSNR_def, Fin.sum_univ_eq_sum_range (fun i ↦ ‖f i ω‖ * ‖g i ω‖)]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [mul_pow, div_pow, Real.sq_sqrt hpBS, Real.sq_sqrt hσ.le]
    field_simp [hNr, hσ.ne']

/-- Expected $\Theta(N^2)$ asymptotic SNR convergence for any sequence of probability spaces and
independent proper complex Gaussian channel vectors $\mathbf{f}_N \sim \mathcal{CN}(\mathbf{0}_N,
\varrho_f^2 \mathbf{I}_N)$ and $\mathbf{g}_N \sim \mathcal{CN}(\mathbf{0}_N,
\varrho_g^2 \mathbf{I}_N)$. -/
theorem lemma1_passive_asymp_snr_expectation
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {ϱf ϱg pBSMax σSq : ℝ} (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg) (hpBS : 0 ≤ pBSMax) (hσ : 0 < σSq)
    {f : ∀ N, Ω N → Fin N → ℂ} {g : ∀ N, Ω N → Fin N → ℂ}
    (hind : ∀ N, IndepFun (f N) (g N) (P N))
    (hf : ∀ N, HasLaw (f N)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱf ^ 2 : ℂ) • 1))
      (P N))
    (hg : ∀ N, HasLaw (g N)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱg ^ 2 : ℂ) • 1))
      (P N)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∫ ω, suSisoPassiveSNR pBSMax σSq (f N ω) (g N ω) ∂P N) / (N : ℝ) ^ 2)
      Filter.atTop (nhds (passiveAsympSNRConst pBSMax (ϱf ^ 2) (ϱg ^ 2) σSq)) := by
  obtain ⟨_, hA2⟩ := strong_law_L2_norm_mul_sq_integral hϱf hϱg
  have hlim :
      Filter.Tendsto
        (fun N : ℕ ↦
          ((Real.sqrt pBSMax / Real.sqrt σSq) ^ 2) *
            ∫ ω, ((∑ i ∈ Finset.range N,
              ‖canonicalRayleighF i ω‖ * ‖canonicalRayleighG i ω‖) / (N : ℝ)) ^ 2
            ∂canonicalRayleighMeasure ϱf ϱg)
        Filter.atTop
        (nhds (((Real.sqrt pBSMax / Real.sqrt σSq) ^ 2) * (ϱf * ϱg * Real.pi / 4) ^ 2)) :=
    hA2.const_mul ((Real.sqrt pBSMax / Real.sqrt σSq) ^ 2)
  have hconst :
      ((Real.sqrt pBSMax / Real.sqrt σSq) ^ 2) * (ϱf * ϱg * Real.pi / 4) ^ 2 =
        passiveAsympSNRConst pBSMax (ϱf ^ 2) (ϱg ^ 2) σSq := by
    rw [passiveAsympSNRConst_def, div_pow, Real.sq_sqrt hpBS, Real.sq_sqrt hσ.le]
    ring
  rw [hconst] at hlim
  refine hlim.congr fun N ↦ ?_
  have hid := identDistrib_canonicalRayleigh_fin N (hind N) (hf N) (hg N)
  have hΦ : Measurable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      suSisoPassiveSNR pBSMax σSq p.1 p.2) := by
    simp only [suSisoPassiveSNR_def]
    fun_prop
  have hintEq :
      ∫ ω, suSisoPassiveSNR pBSMax σSq (f N ω) (g N ω) ∂P N =
        ∫ ω, suSisoPassiveSNR pBSMax σSq
          (fun i : Fin N ↦ canonicalRayleighF i ω)
          (fun i : Fin N ↦ canonicalRayleighG i ω) ∂canonicalRayleighMeasure ϱf ϱg :=
    (hid.comp hΦ).integral_eq
  rw [hintEq]
  rcases eq_or_ne N 0 with rfl | hN
  · simp [suSisoPassiveSNR_def]
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hfunEq :
        (fun ω : CanonicalRayleighOmega ↦
          suSisoPassiveSNR pBSMax σSq
            (fun i : Fin N ↦ canonicalRayleighF i ω)
            (fun i : Fin N ↦ canonicalRayleighG i ω)) =
          fun ω : CanonicalRayleighOmega ↦
            ((Real.sqrt pBSMax / Real.sqrt σSq) ^ 2 * (N : ℝ) ^ 2) *
              ((∑ i ∈ Finset.range N,
                ‖canonicalRayleighF i ω‖ * ‖canonicalRayleighG i ω‖) / (N : ℝ)) ^ 2 := by
      ext ω
      rw [suSisoPassiveSNR_def, div_pow, Real.sq_sqrt hpBS, Real.sq_sqrt hσ.le,
        Fin.sum_univ_eq_sum_range (fun i ↦ ‖canonicalRayleighF i ω‖ * ‖canonicalRayleighG i ω‖)]
      field_simp [hNr, hσ.ne']
    rw [hfunEq, integral_const_mul]
    field_simp [hNr]

/-! ### Lemma 2: Asymptotic SNR for Active RISs -/

/-- Almost-sure $\Theta(N)$ asymptotic SNR convergence for an $N$-element active RIS aided
SU-SISO system under independent Rayleigh-fading channels. -/
theorem lemma2_active_asymp_snr_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ϱf ϱg pBSMax pAMax σSq σvSq : ℝ}
    (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg)
    (hpBS : 0 < pBSMax) (hpA : 0 < pAMax) (hσ : 0 < σSq) (hσv : 0 < σvSq)
    {f g : ℕ → Ω → ℂ}
    (hfg : IndepFun (fun ω n ↦ f n ω) (fun ω n ↦ g n ω) P)
    (hfIndep : iIndepFun f P) (hgIndep : iIndepFun g P)
    (hfLaw : ∀ n, HasLaw (f n) (scaledComplexGaussianMeasure ϱf) P)
    (hgLaw : ∀ n, HasLaw (g n) (scaledComplexGaussianMeasure ϱg) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun N : ℕ ↦
        suSisoActiveSNR pBSMax pAMax σSq σvSq
          (fun i : Fin N ↦ f i ω) (fun i : Fin N ↦ g i ω) / (N : ℝ))
      Filter.atTop (nhds (activeAsympSNRConst pBSMax pAMax (ϱf ^ 2) (ϱg ^ 2) σSq σvSq)) := by
  filter_upwards [strong_law_norm_mul_ae hϱf hϱg hfg hfIndep hgIndep hfLaw hgLaw,
    strong_law_norm_sq_ae ϱf hfIndep hfLaw,
    strong_law_norm_sq_ae ϱg hgIndep hgLaw] with ω hω1 hω2 hω3
  have htop :
      Filter.Tendsto
        (fun N : ℕ ↦
          pBSMax * pAMax * ((∑ i ∈ Finset.range N, ‖f i ω‖ * ‖g i ω‖) / (N : ℝ)) ^ 2)
        Filter.atTop (nhds (pBSMax * pAMax * (ϱf * ϱg * Real.pi / 4) ^ 2)) :=
    (hω1.pow 2).const_mul (pBSMax * pAMax)
  have hbot :
      Filter.Tendsto
        (fun N : ℕ ↦
          pAMax * σvSq * ((∑ i ∈ Finset.range N, ‖f i ω‖ ^ 2) / (N : ℝ)) +
            pBSMax * σSq * ((∑ i ∈ Finset.range N, ‖g i ω‖ ^ 2) / (N : ℝ)) +
            σSq * σvSq)
        Filter.atTop
        (nhds (pAMax * σvSq * ϱf ^ 2 + pBSMax * σSq * ϱg ^ 2 + σSq * σvSq)) := by
    refine ((hω2.const_mul (pAMax * σvSq)).add (hω3.const_mul (pBSMax * σSq))).add
      tendsto_const_nhds
  have hbot_pos : 0 < pAMax * σvSq * ϱf ^ 2 + pBSMax * σSq * ϱg ^ 2 + σSq * σvSq :=
    add_pos_of_nonneg_of_pos (add_nonneg (by positivity) (by positivity)) (by positivity)
  have hdiv := htop.div hbot hbot_pos.ne'
  have hconst :
      pBSMax * pAMax * (ϱf * ϱg * Real.pi / 4) ^ 2 /
          (pAMax * σvSq * ϱf ^ 2 + pBSMax * σSq * ϱg ^ 2 + σSq * σvSq) =
        activeAsympSNRConst pBSMax pAMax (ϱf ^ 2) (ϱg ^ 2) σSq σvSq := by
    rw [activeAsympSNRConst_def]
    field_simp
    norm_num
  rw [hconst] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  simp only [Pi.div_apply]
  rw [suSisoActiveSNR_def,
    Fin.sum_univ_eq_sum_range (fun i ↦ ‖f i ω‖ * ‖g i ω‖),
    Fin.sum_univ_eq_sum_range (fun i ↦ ‖f i ω‖ ^ 2),
    Fin.sum_univ_eq_sum_range (fun i ↦ ‖g i ω‖ ^ 2)]
  have hs1 : 0 ≤ ∑ i ∈ Finset.range N, ‖f i ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ i ∈ Finset.range N, ‖g i ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos :
      0 < pAMax * σvSq * ((∑ i ∈ Finset.range N, ‖f i ω‖ ^ 2) / (N : ℝ)) +
        pBSMax * σSq * ((∑ i ∈ Finset.range N, ‖g i ω‖ ^ 2) / (N : ℝ)) +
        σSq * σvSq :=
    add_pos_of_nonneg_of_pos (add_nonneg (by positivity) (by positivity)) (by positivity)
  have hden2_pos :
      0 < pAMax * σvSq * (∑ i ∈ Finset.range N, ‖f i ω‖ ^ 2) +
        pBSMax * σSq * (∑ i ∈ Finset.range N, ‖g i ω‖ ^ 2) + (N : ℝ) * σSq * σvSq :=
    add_pos_of_nonneg_of_pos (add_nonneg (by positivity) (by positivity)) (by positivity)
  field_simp [hNr, hden_pos.ne', hden2_pos.ne']

/-- Expected $\Theta(N)$ asymptotic SNR convergence for any sequence of probability spaces and
independent proper complex Gaussian channel vectors $\mathbf{f}_N \sim \mathcal{CN}(\mathbf{0}_N,
\varrho_f^2 \mathbf{I}_N)$ and $\mathbf{g}_N \sim \mathcal{CN}(\mathbf{0}_N,
\varrho_g^2 \mathbf{I}_N)$. -/
theorem lemma2_active_asymp_snr_expectation
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {ϱf ϱg pBSMax pAMax σSq σvSq : ℝ}
    (hϱf : 0 ≤ ϱf) (hϱg : 0 ≤ ϱg)
    (hpBS : 0 < pBSMax) (hpA : 0 < pAMax) (hσ : 0 < σSq) (hσv : 0 < σvSq)
    {f : ∀ N, Ω N → Fin N → ℂ} {g : ∀ N, Ω N → Fin N → ℂ}
    (hind : ∀ N, IndepFun (f N) (g N) (P N))
    (hf : ∀ N, HasLaw (f N)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱf ^ 2 : ℂ) • 1))
      (P N))
    (hg : ∀ N, HasLaw (g N)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱg ^ 2 : ℂ) • 1))
      (P N)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∫ ω, suSisoActiveSNR pBSMax pAMax σSq σvSq (f N ω) (g N ω) ∂P N) / (N : ℝ))
      Filter.atTop (nhds (activeAsympSNRConst pBSMax pAMax (ϱf ^ 2) (ϱg ^ 2) σSq σvSq)) := by
  let P₀ := canonicalRayleighMeasure ϱf ϱg
  let X : ℕ → CanonicalRayleighOmega → ℝ :=
    fun n ω ↦ ‖canonicalRayleighF n ω‖ * ‖canonicalRayleighG n ω‖
  let A : ℕ → CanonicalRayleighOmega → ℝ :=
    fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / (N : ℝ)
  let Y : ℕ → CanonicalRayleighOmega → ℝ :=
    fun N ω ↦
      suSisoActiveSNR pBSMax pAMax σSq σvSq
        (fun i : Fin N ↦ canonicalRayleighF i ω)
        (fun i : Fin N ↦ canonicalRayleighG i ω) / (N : ℝ)
  let c : ℝ := activeAsympSNRConst pBSMax pAMax (ϱf ^ 2) (ϱg ^ 2) σSq σvSq
  let C : ℝ := pBSMax * pAMax / (σSq * σvSq)
  have hC_pos : 0 < C := by positivity
  have hC_nonneg : 0 ≤ C := hC_pos.le
  obtain ⟨hLp2, _⟩ := strong_law_L2_norm_mul_sq_integral hϱf hϱg
  have hMemLpA2 : ∀ N, MemLp (A N) 2 P₀ := fun N ↦ by
    have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) 2 P₀ :=
      memLp_finsetSum (Finset.range N) fun i _ ↦ memLp_canonicalRayleigh_norm_mul ϱf ϱg i
    simpa [A, div_eq_inv_mul] using hsum.const_mul ((N : ℝ)⁻¹)
  have hUI_A2 : UnifIntegrable A 2 P₀ :=
    unifIntegrable_of_tendsto_Lp (by norm_num) (by simp) hMemLpA2
      (memLp_const (ϱf * ϱg * Real.pi / 4)) (hLp2.congr fun N ↦ by congr 1)
  have hUI_CAsq : UnifIntegrable (fun N ω ↦ C * (A N ω) ^ 2) 1 P₀ :=
    unifIntegrable_const_mul_sq_one_of_two (fun N ↦ (hMemLpA2 N).aestronglyMeasurable) hUI_A2 hC_pos
  have hY_bound : ∀ N ω, 0 ≤ Y N ω ∧ Y N ω ≤ C * (A N ω) ^ 2 := by
    intro N ω
    rcases eq_or_ne N 0 with rfl | hN
    · simp [Y, A]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hY0 : 0 ≤ Y N ω :=
        div_nonneg
          (suSisoActiveSNR_nonneg (Nat.one_le_iff_ne_zero.mpr hN) hpBS.le hpA.le hσ hσv _ _)
          hNpos.le
      refine ⟨hY0, ?_⟩
      dsimp [Y, A, C, X]
      rw [suSisoActiveSNR_def,
        Fin.sum_univ_eq_sum_range (fun i ↦ ‖canonicalRayleighF i ω‖ * ‖canonicalRayleighG i ω‖)]
      set S1 : ℝ := ∑ i ∈ Finset.range N, ‖canonicalRayleighF i ω‖ * ‖canonicalRayleighG i ω‖
      set D : ℝ :=
        pAMax * σvSq * (∑ n : Fin N, ‖canonicalRayleighF n ω‖ ^ 2) +
          pBSMax * σSq * (∑ n : Fin N, ‖canonicalRayleighG n ω‖ ^ 2) + (N : ℝ) * σSq * σvSq
      have hs1 : 0 ≤ ∑ n : Fin N, ‖canonicalRayleighF n ω‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hs2 : 0 ≤ ∑ n : Fin N, ‖canonicalRayleighG n ω‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hD_ge : (N : ℝ) * σSq * σvSq ≤ D := by
        dsimp [D]
        linarith [show 0 ≤ pAMax * σvSq * (∑ n : Fin N, ‖canonicalRayleighF n ω‖ ^ 2) by positivity,
          show 0 ≤ pBSMax * σSq * (∑ n : Fin N, ‖canonicalRayleighG n ω‖ ^ 2) by positivity]
      have hstep :
          (pBSMax * pAMax * S1 ^ 2 / D) / (N : ℝ) ≤
            (pBSMax * pAMax * S1 ^ 2 / ((N : ℝ) * σSq * σvSq)) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hpBS.le hpA.le) (sq_nonneg _))
            (mul_pos (mul_pos hNpos hσ) hσv) hD_ge) hNpos.le
      refine hstep.trans_eq ?_
      field_simp [hNpos.ne', hσ.ne', hσv.ne']
  have hY_meas : ∀ N, Measurable (Y N) := fun N ↦ by
    simp only [Y, suSisoActiveSNR_def]
    refine Measurable.div_const ?_ _
    have hF : ∀ i : Fin N, Measurable fun ω ↦ canonicalRayleighF (i : ℕ) ω :=
      fun i ↦ measurable_canonicalRayleighF i
    have hG : ∀ i : Fin N, Measurable fun ω ↦ canonicalRayleighG (i : ℕ) ω :=
      fun i ↦ measurable_canonicalRayleighG i
    fun_prop
  have hUI_Y : UnifIntegrable Y 1 P₀ := by
    refine hUI_CAsq.ae_mono (fun N ↦ (hY_meas N).aestronglyMeasurable)
      (fun N ↦ ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hY_bound N ω).1,
      abs_of_nonneg (mul_nonneg hC_nonneg (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hY_bound N ω).2
  have hIntY : ∀ N, Integrable (Y N) P₀ := fun N ↦ by
    have hIntAsq : Integrable (fun ω ↦ (A N ω) ^ 2) P₀ :=
      (memLp_two_iff_integrable_sq (hMemLpA2 N).aestronglyMeasurable).1 (hMemLpA2 N)
    refine (hIntAsq.const_mul C).mono' (hY_meas N).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hY_bound N ω).1]
    exact (hY_bound N ω).2
  have hY_ae : ∀ᵐ ω ∂P₀, Filter.Tendsto (fun N : ℕ ↦ Y N ω) Filter.atTop (nhds c) :=
    lemma2_active_asymp_snr_ae hϱf hϱg hpBS hpA hσ hσv
      (indepFun_canonicalRayleigh ϱf ϱg)
      (iIndepFun_canonicalRayleighF ϱf ϱg) (iIndepFun_canonicalRayleighG ϱf ϱg)
      (hasLaw_canonicalRayleighF ϱf ϱg) (hasLaw_canonicalRayleighG ϱf ϱg)
  have hLp1 :
      Filter.Tendsto (fun N : ℕ ↦ eLpNorm (Y N - fun _ ↦ c) 1 P₀) Filter.atTop (nhds 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun N ↦ (hIntY N).aestronglyMeasurable) (memLp_const c) hUI_Y hY_ae
  have htoReal :
      Filter.Tendsto (fun N : ℕ ↦ (eLpNorm (Y N - fun _ ↦ c) 1 P₀).toReal)
        Filter.atTop (nhds 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLp1
    simpa [Function.comp_def] using h
  have hIntLim : Filter.Tendsto (fun N : ℕ ↦ ∫ ω, Y N ω ∂P₀) Filter.atTop (nhds c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htoReal
    have hsub :
        (∫ ω, Y N ω ∂P₀) - c = ∫ ω, (Y N ω - c) ∂P₀ := by
      rw [integral_sub (hIntY N) (integrable_const c)]
      simp
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have hnormInt : ∫ ω, ‖Y N ω - c‖ ∂P₀ = (∫⁻ ω, ‖Y N ω - c‖ₑ ∂P₀).toReal :=
      integral_norm_eq_lintegral_eNorm ((hIntY N).sub (integrable_const c)).1
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · simp only [Pi.sub_apply]
      rw [← hnormInt]
    · exact ((hIntY N).sub (integrable_const c)).1
  refine hIntLim.congr fun N ↦ ?_
  have hid := identDistrib_canonicalRayleigh_fin N (hind N) (hf N) (hg N)
  have hΦ : Measurable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      suSisoActiveSNR pBSMax pAMax σSq σvSq p.1 p.2) := by
    simp only [suSisoActiveSNR_def]
    fun_prop
  have hintEq :
      ∫ ω, suSisoActiveSNR pBSMax pAMax σSq σvSq (f N ω) (g N ω) ∂P N =
        ∫ ω, suSisoActiveSNR pBSMax pAMax σSq σvSq
          (fun i : Fin N ↦ canonicalRayleighF i ω)
          (fun i : Fin N ↦ canonicalRayleighG i ω) ∂P₀ :=
    (hid.comp hΦ).integral_eq
  rw [hintEq]
  dsimp [Y]
  rw [integral_div]

/-! ### Power-Scaling Limits and Element-Count Comparison (Section III) -/

private theorem tendsto_linear_denom_atTop (a u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
    Filter.Tendsto (fun x : ℝ ↦ (a * x) / (16 * (u * x + v)))
      Filter.atTop (nhds (a / (16 * u))) := by
  have hden : Filter.Tendsto (fun x : ℝ ↦ 16 * (u + v * x⁻¹)) Filter.atTop (nhds (16 * u)) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ u + v * x⁻¹) Filter.atTop (nhds (u + v * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul v)
    rw [mul_zero, add_zero] at h0
    exact h0.const_mul 16
  refine (tendsto_const_nhds.div hden (by positivity)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have h1 : 16 * (u + v * x⁻¹) ≠ 0 := ne_of_gt (by positivity)
  have h2 : 16 * (u * x + v) ≠ 0 := ne_of_gt (by positivity)
  simp only [Pi.div_apply]
  field_simp [hx.ne', h1, h2]

/-- Strict upper bound on the active RIS asymptotic SNR by the high-BS-power ceiling
$N P_{\mathrm{A}}^{\max} \pi^2 \varrho_f^2 / (16 \sigma^2)$ for every finite
$P_{\mathrm{BS}}^{\max} \ge 0$ when $N \ge 1$. -/
theorem remark1_active_snr_lt_pBSMax_upperBound
    {N : ℕ} (hN : 1 ≤ N) {pBSMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ}
    (hpBS : 0 ≤ pBSMax) (hpA : 0 < pAMax) (hϱf : 0 < ϱfSq) (hϱg : 0 < ϱgSq)
    (hσ : 0 < σSq) (hσv : 0 < σvSq) :
    (N : ℝ) * activeAsympSNRConst pBSMax pAMax ϱfSq ϱgSq σSq σvSq <
      (N : ℝ) * (pAMax * Real.pi ^ 2 * ϱfSq / (16 * σSq)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine mul_lt_mul_of_pos_left ?_ hNpos
  rw [activeAsympSNRConst_def]
  set D : ℝ := pAMax * σvSq * ϱfSq + pBSMax * σSq * ϱgSq + σSq * σvSq
  have hD_gt : pBSMax * σSq * ϱgSq < D := by
    dsimp [D]; linarith [mul_pos (mul_pos hpA hσv) hϱf, mul_pos hσ hσv]
  have hD_pos : 0 < D := lt_of_le_of_lt (by positivity) hD_gt
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < pAMax * Real.pi ^ 2 * ϱfSq * 16 := by positivity
  nlinarith

/-- High-BS-power limit ($P_{\mathrm{BS}}^{\max} \to \infty$) of the active RIS asymptotic SNR,
converging to $N P_{\mathrm{A}}^{\max} \pi^2 \varrho_f^2 / (16 \sigma^2)$ independent of the
BS-to-RIS channel variance $\varrho_g^2$ and RIS dynamic noise variance $\sigma_v^2$. -/
theorem remark1_active_snr_tendsto_pBSMax_atTop
    (N : ℕ) {pAMax ϱfSq ϱgSq σSq σvSq : ℝ}
    (hpA : 0 < pAMax) (hϱf : 0 < ϱfSq) (hϱg : 0 < ϱgSq) (hσ : 0 < σSq) (hσv : 0 < σvSq) :
    Filter.Tendsto
      (fun pBSMax : ℝ ↦ (N : ℝ) * activeAsympSNRConst pBSMax pAMax ϱfSq ϱgSq σSq σvSq)
      Filter.atTop (nhds ((N : ℝ) * (pAMax * Real.pi ^ 2 * ϱfSq / (16 * σSq)))) := by
  have h := tendsto_linear_denom_atTop (pAMax * Real.pi ^ 2 * ϱfSq * ϱgSq)
    (σSq * ϱgSq) (pAMax * σvSq * ϱfSq + σSq * σvSq) (mul_pos hσ hϱg) (by positivity)
  rw [show pAMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * (σSq * ϱgSq)) =
      pAMax * Real.pi ^ 2 * ϱfSq / (16 * σSq) by field_simp [hσ.ne', hϱg.ne']] at h
  refine (h.const_mul (N : ℝ)).congr fun pBSMax ↦ ?_
  rw [activeAsympSNRConst_def]
  ring

/-- Strict upper bound on the active RIS asymptotic SNR by the high-RIS-power ceiling
$N P_{\mathrm{BS}}^{\max} \pi^2 \varrho_g^2 / (16 \sigma_v^2)$ for every finite
$P_{\mathrm{A}}^{\max} \ge 0$ when $N \ge 1$. -/
theorem remark1_active_snr_lt_pAMax_upperBound
    {N : ℕ} (hN : 1 ≤ N) {pBSMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ}
    (hpBS : 0 < pBSMax) (hpA : 0 ≤ pAMax) (hϱf : 0 < ϱfSq) (hϱg : 0 < ϱgSq)
    (hσ : 0 < σSq) (hσv : 0 < σvSq) :
    (N : ℝ) * activeAsympSNRConst pBSMax pAMax ϱfSq ϱgSq σSq σvSq <
      (N : ℝ) * (pBSMax * Real.pi ^ 2 * ϱgSq / (16 * σvSq)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine mul_lt_mul_of_pos_left ?_ hNpos
  rw [activeAsympSNRConst_def]
  set D : ℝ := pAMax * σvSq * ϱfSq + pBSMax * σSq * ϱgSq + σSq * σvSq
  have hD_gt : pAMax * σvSq * ϱfSq < D := by
    dsimp [D]; linarith [mul_pos (mul_pos hpBS hσ) hϱg, mul_pos hσ hσv]
  have hD_pos : 0 < D := lt_of_le_of_lt (by positivity) hD_gt
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < pBSMax * Real.pi ^ 2 * ϱgSq * 16 := by positivity
  nlinarith

/-- High-RIS-power limit ($P_{\mathrm{A}}^{\max} \to \infty$) of the active RIS asymptotic SNR,
converging to $N P_{\mathrm{BS}}^{\max} \pi^2 \varrho_g^2 / (16 \sigma_v^2)$ independent of the
RIS-to-user channel variance $\varrho_f^2$ and user AWGN variance $\sigma^2$. -/
theorem remark1_active_snr_tendsto_pAMax_atTop
    (N : ℕ) {pBSMax ϱfSq ϱgSq σSq σvSq : ℝ}
    (hpBS : 0 < pBSMax) (hϱf : 0 < ϱfSq) (hϱg : 0 < ϱgSq) (hσ : 0 < σSq) (hσv : 0 < σvSq) :
    Filter.Tendsto
      (fun pAMax : ℝ ↦ (N : ℝ) * activeAsympSNRConst pBSMax pAMax ϱfSq ϱgSq σSq σvSq)
      Filter.atTop (nhds ((N : ℝ) * (pBSMax * Real.pi ^ 2 * ϱgSq / (16 * σvSq)))) := by
  have h := tendsto_linear_denom_atTop (pBSMax * Real.pi ^ 2 * ϱfSq * ϱgSq)
    (σvSq * ϱfSq) (pBSMax * σSq * ϱgSq + σSq * σvSq) (mul_pos hσv hϱf) (by positivity)
  rw [show pBSMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * (σvSq * ϱfSq)) =
      pBSMax * Real.pi ^ 2 * ϱgSq / (16 * σvSq) by field_simp [hσv.ne', hϱf.ne']] at h
  refine (h.const_mul (N : ℝ)).congr fun pAMax ↦ ?_
  rw [activeAsympSNRConst_def]
  ring

/-- Exact threshold characterization: for $N \ge 1$, the passive RIS asymptotic SNR is at least
the active RIS asymptotic SNR if and only if $N \ge \mathrm{passiveVsActiveMinElements}$. -/
theorem lemma3_passive_outperforms_active_iff
    {N : ℕ} (hN : 1 ≤ N) {pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ}
    (hpBSA : 0 < pBSAMax) (hpBSP : 0 < pBSPMax) (hpA : 0 < pAMax)
    (hϱf : 0 < ϱfSq) (hϱg : 0 < ϱgSq) (hσ : 0 < σSq) (hσv : 0 < σvSq) :
    (N : ℝ) ^ 2 * passiveAsympSNRConst pBSPMax ϱfSq ϱgSq σSq ≥
      (N : ℝ) * activeAsympSNRConst pBSAMax pAMax ϱfSq ϱgSq σSq σvSq ↔
      (N : ℝ) ≥
        passiveVsActiveMinElements pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq := by
  rw [passiveAsympSNRConst_def, activeAsympSNRConst_def, passiveVsActiveMinElements_def]
  set D : ℝ := pAMax * σvSq * ϱfSq + pBSAMax * σSq * ϱgSq + σSq * σvSq
  have hD : 0 < D := by dsimp [D]; positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hscale : 0 < (N : ℝ) * (Real.pi ^ 2 * ϱfSq * ϱgSq) / (16 * σSq * D) := by positivity
  have hscale2 : 0 < 1 / (pBSPMax * D) := by positivity
  have hdiff :
      (N : ℝ) ^ 2 * (pBSPMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * σSq)) -
        (N : ℝ) * (pBSAMax * pAMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * D)) =
      ((N : ℝ) * (Real.pi ^ 2 * ϱfSq * ϱgSq) / (16 * σSq * D)) *
        (pBSPMax * (N : ℝ) * D - pBSAMax * (pAMax * σSq)) := by
    field_simp [hσ.ne', hD.ne']
  have hdiff2 :
      (N : ℝ) - (pBSAMax / pBSPMax) * (pAMax * σSq / D) =
        (1 / (pBSPMax * D)) * (pBSPMax * (N : ℝ) * D - pBSAMax * (pAMax * σSq)) := by
    field_simp [hpBSP.ne', hD.ne']
  have h1 :
      (N : ℝ) ^ 2 * (pBSPMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * σSq)) ≥
        (N : ℝ) * (pBSAMax * pAMax * Real.pi ^ 2 * ϱfSq * ϱgSq / (16 * D)) ↔
        0 ≤ pBSPMax * (N : ℝ) * D - pBSAMax * (pAMax * σSq) := by
    rw [ge_iff_le, ← sub_nonneg, hdiff]
    exact mul_nonneg_iff_of_pos_left hscale
  have h2 :
      (N : ℝ) ≥ (pBSAMax / pBSPMax) * (pAMax * σSq / D) ↔
        0 ≤ pBSPMax * (N : ℝ) * D - pBSAMax * (pAMax * σSq) := by
    rw [ge_iff_le, ← sub_nonneg, hdiff2]
    exact mul_nonneg_iff_of_pos_left hscale2
  exact h1.trans h2.symm

/-- Strictly below the threshold (`(N : ℝ) < passiveVsActiveMinElements ...`), an active RIS
achieves strictly higher asymptotic SNR than a passive RIS. -/
theorem lemma3_active_outperforms_passive_of_lt
    {N : ℕ} (hN : 1 ≤ N) {pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq : ℝ}
    (hpBSA : 0 < pBSAMax) (hpBSP : 0 < pBSPMax) (hpA : 0 < pAMax)
    (hϱf : 0 < ϱfSq) (hϱg : 0 < ϱgSq) (hσ : 0 < σSq) (hσv : 0 < σvSq)
    (hlt : (N : ℝ) < passiveVsActiveMinElements pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq) :
    (N : ℝ) ^ 2 * passiveAsympSNRConst pBSPMax ϱfSq ϱgSq σSq <
      (N : ℝ) * activeAsympSNRConst pBSAMax pAMax ϱfSq ϱgSq σSq σvSq := by
  by_contra hle
  push Not at hle
  have hge := (lemma3_passive_outperforms_active_iff hN hpBSA hpBSP hpA hϱf hϱg hσ hσv).1 hle
  linarith

/-- Numerical evaluation comparing passive and active RIS asymptotic SNRs for
$P^{\max} = 2\text{ W}$, $\sigma^2 = \sigma_v^2 = -70\text{ dBm}$ ($10^{-10}\text{ W}$), and
$\varrho_f^2 = \varrho_g^2 = -70\text{ dB}$ ($10^{-7}$): the break-even element count satisfies
$2.49 \times 10^6 < N_{\min} < 2.5 \times 10^6$, and at $N = 256$ the active RIS achieves
between $9700\times$ and $10000\times$ ($\approx 9760.7\times$) the passive asymptotic SNR. -/
theorem section3_numerical_comparison :
    let pBSPMax : ℝ := 2
    let pBSAMax : ℝ := 1
    let pAMax : ℝ := 1
    let σSq : ℝ := 1 / 10 ^ 10
    let σvSq : ℝ := 1 / 10 ^ 10
    let ϱfSq : ℝ := 1 / 10 ^ 7
    let ϱgSq : ℝ := 1 / 10 ^ 7
    let nMin : ℝ :=
      passiveVsActiveMinElements pBSAMax pBSPMax pAMax ϱfSq ϱgSq σSq σvSq
    (2490000 < nMin ∧ nMin < 2500000) ∧
      9700 * ((256 : ℝ) ^ 2 * passiveAsympSNRConst pBSPMax ϱfSq ϱgSq σSq) <
        (256 : ℝ) * activeAsympSNRConst pBSAMax pAMax ϱfSq ϱgSq σSq σvSq ∧
      (256 : ℝ) * activeAsympSNRConst pBSAMax pAMax ϱfSq ϱgSq σSq σvSq <
        10000 * ((256 : ℝ) ^ 2 * passiveAsympSNRConst pBSPMax ϱfSq ϱgSq σSq) := by
  intro pBSPMax pBSAMax pAMax σSq σvSq ϱfSq ϱgSq nMin
  have hnMin : nMin = 10000000000 / 4002 := by
    dsimp [nMin, passiveVsActiveMinElements, pBSPMax, pBSAMax, pAMax, σSq, σvSq, ϱfSq, ϱgSq]
    norm_num
  have h1 : 9700 * ((256 : ℝ) ^ 2 * passiveAsympSNRConst pBSPMax ϱfSq ϱgSq σSq) =
      (9700 * 512 / 625) * Real.pi ^ 2 := by
    rw [passiveAsympSNRConst_def]; dsimp [pBSPMax, ϱfSq, ϱgSq, σSq]; ring
  have h2 : (256 : ℝ) * activeAsympSNRConst pBSAMax pAMax ϱfSq ϱgSq σSq σvSq =
      (16000000 / 2001) * Real.pi ^ 2 := by
    rw [activeAsympSNRConst_def]; dsimp [pBSAMax, pAMax, ϱfSq, ϱgSq, σSq, σvSq]; ring
  have h3 : 10000 * ((256 : ℝ) ^ 2 * passiveAsympSNRConst pBSPMax ϱfSq ϱgSq σSq) =
      (10000 * 512 / 625) * Real.pi ^ 2 := by
    rw [passiveAsympSNRConst_def]; dsimp [pBSPMax, ϱfSq, ϱgSq, σSq]; ring
  rw [hnMin, h1, h2, h3]
  exact ⟨⟨by norm_num, by norm_num⟩,
    mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos),
    mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos)⟩

end Papers.arxiv_2301_00161
