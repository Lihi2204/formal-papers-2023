module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v1),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09232.SlepianBangs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Frame Channel Fisher Information Matrix and Entrywise Slepian–Bangs Derivation

This module formalizes the 4×4 per-frame channel Fisher information matrix `F_channel(n)`
(Eqs. (9)–(19)), its exact derivation from `slepianBangsFisherMatrix` via the ULA orthogonality
and curvature identities, positive semidefiniteness of the single-frame and multi-frame channel
FIMs, the multi-frame channel Cramér–Rao bound matrix `CRB[u_channel]` (Eq. (21)), and explicit
counterexamples for the printed formulas in Eq. (14) and Eq. (16) of Meng Hua et al.
(`arXiv:2307.09232v1`).

## Main declarations

- `Papers.arxiv_2307_09232.signalEnergy`, `Papers.arxiv_2307_09232.signalBandwidthSq`,
  `Papers.arxiv_2307_09232.signalCrossCorr`: continuous-time waveform energy, effective squared
  bandwidth, and score cross-correlation.
- `Papers.arxiv_2307_09232.echoMeanDeriv`, `Papers.arxiv_2307_09232.frameChannelFisher`,
  `Papers.arxiv_2307_09232.frameChannelFisher_eq_slepianBangs`,
  `Papers.arxiv_2307_09232.sum_frameChannelFisher_posSemidef`,
  `Papers.arxiv_2307_09232.crbChannelMatrix`: exact per-frame and multi-frame channel FIM.
- `Papers.arxiv_2307_09232.correctedFrameFisherMuMu`,
  `Papers.arxiv_2307_09232.paperPrintedFrameFisherMuMu`,
  `Papers.arxiv_2307_09232.paperPrintedFrameFisherMuMu_ne_corrected`,
  `Papers.arxiv_2307_09232.correctedFrameFisherMuIm`,
  `Papers.arxiv_2307_09232.paperPrintedFrameFisherMuIm`,
  `Papers.arxiv_2307_09232.paperPrintedFrameFisherMuIm_ne_corrected`: corrected vs. printed
  Eqs. (14) and (16) and concrete disproofs.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v1`),
  Section II.C (`\label{Fisher_frame}`, `\label{fisher_tau}`–`\label{fisher_beta_imag}`,
  lines 212–241) and Section II.D (`\label{CRB_channel}`, lines 247–250).

## Formalization notes

- Eq. (14) (lines 230–231) prints `|b_r^T Θ b_r|` instead of `|b_r^T Θ b_r|^2`;
  `paperPrintedFrameFisherMuMu_ne_corrected` exhibits an explicit mismatch.
- Eq. (16) (lines 234–235) prints `Re{β* b_r^H Θ^H b_r* ḃ_r^T Θ b_r}` instead of
  `Re{-j β b_r^H Θ^H b_r* ḃ_r^T Θ b_r}`; `paperPrintedFrameFisherMuIm_ne_corrected` exhibits an
  explicit mismatch.
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open MeasureTheory
open scoped Matrix

private lemma star_mul_self_eq_normSq_cf (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; norm_cast

private lemma re_star_mul_comm_cf (z w : ℂ) : (star z * w).re = (star w * z).re := by
  simp [Complex.mul_re]; ring

/-- Transmitted signal energy `E_s = ∫ ‖s(t)‖^2 dt` (line 220). -/
noncomputable def signalEnergy (s : ℝ → ℂ) : ℝ := ∫ t : ℝ, ‖s t‖ ^ 2
theorem signalEnergy_def (s : ℝ → ℂ) : signalEnergy s = ∫ t : ℝ, ‖s t‖ ^ 2 := rfl
theorem signalEnergy_nonneg (s : ℝ → ℂ) : 0 ≤ signalEnergy s := integral_nonneg fun _ ↦ sq_nonneg _

/-- Effective squared bandwidth `W̄^2 = (∫ ‖sdot(t)‖^2 dt) / E_s` (line 220). -/
noncomputable def signalBandwidthSq (s sdot : ℝ → ℂ) : ℝ :=
  (∫ t : ℝ, ‖sdot t‖ ^ 2) / signalEnergy s
theorem signalBandwidthSq_def (s sdot : ℝ → ℂ) :
    signalBandwidthSq s sdot = (∫ t : ℝ, ‖sdot t‖ ^ 2) / signalEnergy s := rfl
theorem signalBandwidthSq_mul_signalEnergy {s sdot : ℝ → ℂ} (hEs : signalEnergy s ≠ 0) :
    signalBandwidthSq s sdot * signalEnergy s = ∫ t : ℝ, ‖sdot t‖ ^ 2 := div_mul_cancel₀ _ hEs

/-- Signal cross-correlation `∫ sdot(t) * star (s t) dt` (Eqs. (12)–(13), Proposition 1). -/
noncomputable def signalCrossCorr (s sdot : ℝ → ℂ) : ℂ := ∫ t : ℝ, sdot t * star (s t)
theorem signalCrossCorr_def (s sdot : ℝ → ℂ) :
    signalCrossCorr s sdot = ∫ t : ℝ, sdot t * star (s t) := rfl

/-- Exact complex mean derivatives `∂ȳ / ∂u_channel` of `noiselessEchoSignal` with respect to
`[τ_tot, μ_I2U, Re(β), Im(β)]`. -/
noncomputable def echoMeanDeriv (Ns Nr : ℕ) (β : ℂ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ)
    (s sdot : ℝ → ℂ) : Fin 4 → ℝ → Fin Ns → ℂ
  | 0 => fun t m ↦ β * irsCascadedGain Nr θ μI2U μB2IA * sdot t * ulaSteering Ns μI2U m
  | 1 => fun t m ↦
      β * (ulaSteeringDeriv Ns μI2U m * irsCascadedGain Nr θ μI2U μB2IA +
        ulaSteering Ns μI2U m * irsCascadedGainDeriv Nr θ μI2U μB2IA) * s t
  | 2 => fun t m ↦ irsCascadedGain Nr θ μI2U μB2IA * s t * ulaSteering Ns μI2U m
  | 3 => fun t m ↦ Complex.I * irsCascadedGain Nr θ μI2U μB2IA * s t * ulaSteering Ns μI2U m

theorem echoMeanDeriv_def (Ns Nr : ℕ) (β : ℂ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ)
    (s sdot : ℝ → ℂ) :
    echoMeanDeriv Ns Nr β θ μI2U μB2IA s sdot = fun i ↦ match i with
      | 0 => fun t m ↦ β * irsCascadedGain Nr θ μI2U μB2IA * sdot t * ulaSteering Ns μI2U m
      | 1 => fun t m ↦
          β * (ulaSteeringDeriv Ns μI2U m * irsCascadedGain Nr θ μI2U μB2IA +
            ulaSteering Ns μI2U m * irsCascadedGainDeriv Nr θ μI2U μB2IA) * s t
      | 2 => fun t m ↦ irsCascadedGain Nr θ μI2U μB2IA * s t * ulaSteering Ns μI2U m
      | 3 => fun t m ↦
          Complex.I * irsCascadedGain Nr θ μI2U μB2IA * s t * ulaSteering Ns μI2U m := by
  ext i t m; fin_cases i <;> rfl

/-- Derivative of `noiselessEchoSignal` wrt `τ_tot` via `s(t - τ)` having derivative `sdotVal`. -/
theorem hasDerivAt_noiselessEchoSignal_tau (Ns Nr : ℕ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s₀ : ℝ → ℂ) {t τ₀ : ℝ} {sdotVal : ℂ}
    (hs : HasDerivAt (fun τ : ℝ ↦ s₀ (t - τ)) sdotVal τ₀) (m : Fin Ns) :
    HasDerivAt (fun τ : ℝ ↦ noiselessEchoSignal Ns Nr β θ μI2U μB2IA (s₀ (t - τ)) m)
      (β * irsCascadedGain Nr θ μI2U μB2IA * sdotVal * ulaSteering Ns μI2U m) τ₀ := by
  simp only [noiselessEchoSignal_apply]
  exact (hs.const_mul (β * irsCascadedGain Nr θ μI2U μB2IA)).mul_const (ulaSteering Ns μI2U m)

/-- Derivative of `noiselessEchoSignal` wrt `μ_I2U`. -/
theorem hasDerivAt_noiselessEchoSignal_mu (Ns Nr : ℕ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) (m : Fin Ns) :
    HasDerivAt (fun μ : ℝ ↦ noiselessEchoSignal Ns Nr β θ μ μB2IA sVal m)
      (β * (ulaSteeringDeriv Ns μI2U m * irsCascadedGain Nr θ μI2U μB2IA +
        ulaSteering Ns μI2U m * irsCascadedGainDeriv Nr θ μI2U μB2IA) * sVal) μI2U := by
  rw [show (fun μ : ℝ ↦ noiselessEchoSignal Ns Nr β θ μ μB2IA sVal m) =
      fun μ ↦ β * (irsCascadedGain Nr θ μ μB2IA * ulaSteering Ns μ m) * sVal from
    funext fun μ ↦ by rw [noiselessEchoSignal_apply]; ring]
  have hprod := (hasDerivAt_irsCascadedGain Nr θ μI2U μB2IA).fun_mul
    (hasDerivAt_ulaSteering_apply Ns μI2U m)
  refine ((hprod.const_mul β).mul_const sVal).congr_deriv ?_; ring

/-- Derivative of `noiselessEchoSignal` wrt `Re(β)`. -/
theorem hasDerivAt_noiselessEchoSignal_betaRe (Ns Nr : ℕ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) (m : Fin Ns) :
    HasDerivAt
      (fun x : ℝ ↦
        noiselessEchoSignal Ns Nr ((x : ℂ) + Complex.I * (β.im : ℂ)) θ μI2U μB2IA sVal m)
      (irsCascadedGain Nr θ μI2U μB2IA * sVal * ulaSteering Ns μI2U m) β.re := by
  simp only [noiselessEchoSignal_apply]
  have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 β.re :=
    (Complex.ofRealCLM.hasFDerivAt (x := β.re)).hasDerivAt
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + Complex.I * (β.im : ℂ)) 1 β.re := by
    simpa using hof.add_const (Complex.I * (β.im : ℂ))
  refine (((hx.mul_const _).mul_const sVal).mul_const (ulaSteering Ns μI2U m)).congr_deriv ?_; ring

/-- Derivative of `noiselessEchoSignal` wrt `Im(β)`. -/
theorem hasDerivAt_noiselessEchoSignal_betaIm (Ns Nr : ℕ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sVal : ℂ) (m : Fin Ns) :
    HasDerivAt
      (fun y : ℝ ↦
        noiselessEchoSignal Ns Nr ((β.re : ℂ) + Complex.I * (y : ℂ)) θ μI2U μB2IA sVal m)
      (Complex.I * irsCascadedGain Nr θ μI2U μB2IA * sVal * ulaSteering Ns μI2U m) β.im := by
  simp only [noiselessEchoSignal_apply]
  have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 β.im :=
    (Complex.ofRealCLM.hasFDerivAt (x := β.im)).hasDerivAt
  have hy : HasDerivAt (fun y : ℝ ↦ (β.re : ℂ) + Complex.I * (y : ℂ)) Complex.I β.im := by
    simpa using ((hasDerivAt_const β.im Complex.I).fun_mul hof).const_add (β.re : ℂ)
  refine (((hy.mul_const _).mul_const sVal).mul_const (ulaSteering Ns μI2U m)).congr_deriv ?_; ring

/-- `(τ_tot, τ_tot)` entry `F_{ττ}(n)` (Eq. (10), line 223). -/
noncomputable def frameFisherTauTau (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sdot : ℝ → ℂ) : ℝ :=
  2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * ∫ t : ℝ, ‖sdot t‖ ^ 2
theorem frameFisherTauTau_def (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (sdot : ℝ → ℂ) : frameFisherTauTau Ns Nr n₀ β θ μI2U μB2IA sdot =
      2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 *
        ∫ t : ℝ, ‖sdot t‖ ^ 2 := rfl
theorem frameFisherTauTau_eq_bandwidth (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ} (hEs : signalEnergy s ≠ 0) :
    frameFisherTauTau Ns Nr n₀ β θ μI2U μB2IA sdot = 2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ *
      ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * signalBandwidthSq s sdot * signalEnergy s := by
  rw [frameFisherTauTau_def, ← signalBandwidthSq_mul_signalEnergy hEs]; ring

/-- `(τ_tot, μ_I2U)` entry `F_{τμ}(n)` (Eq. (11), lines 224–225). -/
noncomputable def frameFisherTauMu (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : ℝ :=
  2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ *
    ∫ t : ℝ, (irsCascadedGainDeriv Nr θ μI2U μB2IA *
      star (irsCascadedGain Nr θ μI2U μB2IA) * (s t * star (sdot t))).re
theorem frameFisherTauMu_def (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : frameFisherTauMu Ns Nr n₀ β θ μI2U μB2IA s sdot =
      2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ *
        ∫ t : ℝ, (irsCascadedGainDeriv Nr θ μI2U μB2IA *
          star (irsCascadedGain Nr θ μI2U μB2IA) * (s t * star (sdot t))).re := rfl

/-- `(τ_tot, Re(β))` entry `F_{τ, β^{Re}}(n)` (Eq. (12), lines 226–227). -/
noncomputable def frameFisherTauRe (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : ℝ :=
  2 * (Ns : ℝ) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 / n₀ * (β * signalCrossCorr s sdot).re
theorem frameFisherTauRe_def (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : frameFisherTauRe Ns Nr n₀ β θ μI2U μB2IA s sdot =
      2 * (Ns : ℝ) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 / n₀ *
        (β * signalCrossCorr s sdot).re := rfl

/-- `(τ_tot, Im(β))` entry `F_{τ, β^{Im}}(n)` (Eq. (13), lines 228–229). -/
noncomputable def frameFisherTauIm (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : ℝ :=
  -(2 * (Ns : ℝ) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 / n₀) *
    (Complex.I * β * signalCrossCorr s sdot).re
theorem frameFisherTauIm_def (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : frameFisherTauIm Ns Nr n₀ β θ μI2U μB2IA s sdot =
      -(2 * (Ns : ℝ) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 / n₀) *
        (Complex.I * β * signalCrossCorr s sdot).re := rfl

/-- Corrected `(μ_I2U, μ_I2U)` entry `F_{μμ}(n)` (fixing the missing square on
`‖b_r^T Θ b_r‖` in Eq. (14), lines 230–231). -/
noncomputable def correctedFrameFisherMuMu (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ)
    (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℝ :=
  Es * ‖β‖ ^ 2 * (Ns : ℝ) / (6 * n₀) *
    (12 * ‖irsCascadedGainDeriv Nr θ μI2U μB2IA‖ ^ 2 +
      Real.pi ^ 2 * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2)
theorem correctedFrameFisherMuMu_def (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : correctedFrameFisherMuMu Ns Nr n₀ Es β θ μI2U μB2IA =
      Es * ‖β‖ ^ 2 * (Ns : ℝ) / (6 * n₀) *
        (12 * ‖irsCascadedGainDeriv Nr θ μI2U μB2IA‖ ^ 2 + Real.pi ^ 2 * ((Ns : ℝ) - 1) *
          ((Ns : ℝ) + 1) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2) := rfl

/-- Literal Eq. (14) (lines 230–231) as printed in the paper, with first-power `‖b_r^T Θ b_r‖`. -/
noncomputable def paperPrintedFrameFisherMuMu (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ)
    (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℝ :=
  Es * ‖β‖ ^ 2 * (Ns : ℝ) / (6 * n₀) *
    (12 * ‖irsCascadedGainDeriv Nr θ μI2U μB2IA‖ ^ 2 +
      Real.pi ^ 2 * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * ‖irsCascadedGain Nr θ μI2U μB2IA‖)
theorem paperPrintedFrameFisherMuMu_def (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : paperPrintedFrameFisherMuMu Ns Nr n₀ Es β θ μI2U μB2IA =
      Es * ‖β‖ ^ 2 * (Ns : ℝ) / (6 * n₀) *
        (12 * ‖irsCascadedGainDeriv Nr θ μI2U μB2IA‖ ^ 2 + Real.pi ^ 2 * ((Ns : ℝ) - 1) *
          ((Ns : ℝ) + 1) * ‖irsCascadedGain Nr θ μI2U μB2IA‖) := rfl

/-- `(μ_I2U, Re(β))` entry `F_{μ, β^{Re}}(n)` (Eq. (15), lines 232–233). -/
noncomputable def frameFisherMuRe (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : ℝ :=
  2 * (Ns : ℝ) * Es / n₀ *
    (β * star (irsCascadedGain Nr θ μI2U μB2IA) * irsCascadedGainDeriv Nr θ μI2U μB2IA).re
theorem frameFisherMuRe_def (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : frameFisherMuRe Ns Nr n₀ Es β θ μI2U μB2IA =
      2 * (Ns : ℝ) * Es / n₀ * (β * star (irsCascadedGain Nr θ μI2U μB2IA) *
        irsCascadedGainDeriv Nr θ μI2U μB2IA).re := rfl

/-- Corrected `(μ_I2U, Im(β))` entry `F_{μ, β^{Im}}(n)` (fixing missing `-j` and conjugation in
Eq. (16), lines 234–235). -/
noncomputable def correctedFrameFisherMuIm (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ)
    (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℝ :=
  2 * (Ns : ℝ) * Es / n₀ * (-Complex.I * β * star (irsCascadedGain Nr θ μI2U μB2IA) *
    irsCascadedGainDeriv Nr θ μI2U μB2IA).re
theorem correctedFrameFisherMuIm_def (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : correctedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA =
      2 * (Ns : ℝ) * Es / n₀ * (-Complex.I * β * star (irsCascadedGain Nr θ μI2U μB2IA) *
        irsCascadedGainDeriv Nr θ μI2U μB2IA).re := rfl

/-- Equivalent imaginary-part expression for `correctedFrameFisherMuIm`. -/
theorem correctedFrameFisherMuIm_eq_im (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : correctedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA =
      2 * (Ns : ℝ) * Es / n₀ * (β * star (irsCascadedGain Nr θ μI2U μB2IA) *
        irsCascadedGainDeriv Nr θ μI2U μB2IA).im := by
  rw [correctedFrameFisherMuIm_def, mul_assoc (-Complex.I), mul_assoc (-Complex.I)]
  congr 1; simp [Complex.mul_re]

/-- Literal Eq. (16) (lines 234–235) as printed: `(2 Ns Es / n₀) * Re(β* * star g * gdot)`. -/
noncomputable def paperPrintedFrameFisherMuIm (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ)
    (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) : ℝ :=
  2 * (Ns : ℝ) * Es / n₀ *
    (star β * star (irsCascadedGain Nr θ μI2U μB2IA) * irsCascadedGainDeriv Nr θ μI2U μB2IA).re
theorem paperPrintedFrameFisherMuIm_def (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : paperPrintedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA =
      2 * (Ns : ℝ) * Es / n₀ * (star β * star (irsCascadedGain Nr θ μI2U μB2IA) *
        irsCascadedGainDeriv Nr θ μI2U μB2IA).re := rfl

/-- `(Re(β), Re(β))` and `(Im(β), Im(β))` entry `F_{β^{Re} β^{Re}}(n)` (Eqs. (17) and (19)). -/
noncomputable def frameFisherBetaDiag (Ns Nr : ℕ) (n₀ Es : ℝ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) : ℝ := 2 * (Ns : ℝ) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * Es / n₀
theorem frameFisherBetaDiag_def (Ns Nr : ℕ) (n₀ Es : ℝ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) :
    frameFisherBetaDiag Ns Nr n₀ Es θ μI2U μB2IA =
      2 * (Ns : ℝ) * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * Es / n₀ := rfl

/-- Per-frame 4×4 channel Fisher information matrix `F_channel(n)` (Eq. (9))
using the exact Slepian–Bangs entries (Eqs. (10)–(19) with Eqs. (14) and (16) corrected). -/
noncomputable def frameChannelFisher (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Es := signalEnergy s
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => frameFisherTauTau Ns Nr n₀ β θ μI2U μB2IA sdot
    | 0, 1 => frameFisherTauMu Ns Nr n₀ β θ μI2U μB2IA s sdot
    | 0, 2 => frameFisherTauRe Ns Nr n₀ β θ μI2U μB2IA s sdot
    | 0, 3 => frameFisherTauIm Ns Nr n₀ β θ μI2U μB2IA s sdot
    | 1, 0 => frameFisherTauMu Ns Nr n₀ β θ μI2U μB2IA s sdot
    | 1, 1 => correctedFrameFisherMuMu Ns Nr n₀ Es β θ μI2U μB2IA
    | 1, 2 => frameFisherMuRe Ns Nr n₀ Es β θ μI2U μB2IA
    | 1, 3 => correctedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA
    | 2, 0 => frameFisherTauRe Ns Nr n₀ β θ μI2U μB2IA s sdot
    | 2, 1 => frameFisherMuRe Ns Nr n₀ Es β θ μI2U μB2IA
    | 2, 2 => frameFisherBetaDiag Ns Nr n₀ Es θ μI2U μB2IA
    | 3, 0 => frameFisherTauIm Ns Nr n₀ β θ μI2U μB2IA s sdot
    | 3, 1 => correctedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA
    | 3, 3 => frameFisherBetaDiag Ns Nr n₀ Es θ μI2U μB2IA
    | _, _ => 0

theorem frameChannelFisher_def (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) : frameChannelFisher Ns Nr n₀ β θ μI2U μB2IA s sdot =
      let Es := signalEnergy s
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => frameFisherTauTau Ns Nr n₀ β θ μI2U μB2IA sdot
        | 0, 1 => frameFisherTauMu Ns Nr n₀ β θ μI2U μB2IA s sdot
        | 0, 2 => frameFisherTauRe Ns Nr n₀ β θ μI2U μB2IA s sdot
        | 0, 3 => frameFisherTauIm Ns Nr n₀ β θ μI2U μB2IA s sdot
        | 1, 0 => frameFisherTauMu Ns Nr n₀ β θ μI2U μB2IA s sdot
        | 1, 1 => correctedFrameFisherMuMu Ns Nr n₀ Es β θ μI2U μB2IA
        | 1, 2 => frameFisherMuRe Ns Nr n₀ Es β θ μI2U μB2IA
        | 1, 3 => correctedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA
        | 2, 0 => frameFisherTauRe Ns Nr n₀ β θ μI2U μB2IA s sdot
        | 2, 1 => frameFisherMuRe Ns Nr n₀ Es β θ μI2U μB2IA
        | 2, 2 => frameFisherBetaDiag Ns Nr n₀ Es θ μI2U μB2IA
        | 3, 0 => frameFisherTauIm Ns Nr n₀ β θ μI2U μB2IA s sdot
        | 3, 1 => correctedFrameFisherMuIm Ns Nr n₀ Es β θ μI2U μB2IA
        | 3, 3 => frameFisherBetaDiag Ns Nr n₀ Es θ μI2U μB2IA
        | _, _ => 0 := rfl

theorem frameChannelFisher_isSymm (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) :
    (frameChannelFisher Ns Nr n₀ β θ μI2U μB2IA s sdot).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem frameChannelFisher_isHermitian (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) :
    (frameChannelFisher Ns Nr n₀ β θ μI2U μB2IA s sdot).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (frameChannelFisher_isSymm Ns Nr n₀ β θ μI2U μB2IA s sdot)

private lemma star_complex_I : star Complex.I = -Complex.I := by
  rw [Complex.star_def, Complex.conj_I]

private lemma re_star (z : ℂ) : (star z).re = z.re := Complex.conj_re z

private lemma ulaSteeringDeriv_inner_self_eq_zero (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, star (ulaSteeringDeriv M μ m) * ulaSteering M μ m = 0 := by
  have h := congrArg star (ulaSteering_inner_deriv_eq_zero M μ)
  rw [star_zero, star_sum] at h; simpa [star_mul, star_star] using h

private lemma ulaSteeringDeriv_inner_self_normSq (M : ℕ) (μ : ℝ) :
    ∑ m : Fin M, star (ulaSteeringDeriv M μ m) * ulaSteeringDeriv M μ m =
      ((Real.pi ^ 2 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) + 1) / 12 : ℝ) : ℂ) := by
  simp_rw [star_mul_self_eq_normSq_cf, ← Complex.ofReal_sum, ulaSteeringDeriv_normSq_eq]

private lemma sum_re_star_mul_ula (M : ℕ) (μ : ℝ) (a b : ℂ) :
    ∑ m : Fin M, (star (a * ulaSteering M μ m) * (b * ulaSteering M μ m)).re =
      (M : ℝ) * (star a * b).re := by
  have hc : ∑ m : Fin M, star (a * ulaSteering M μ m) * (b * ulaSteering M μ m) =
      (M : ℂ) * (star a * b) := by
    simp_rw [star_mul, show ∀ m : Fin M,
        star (ulaSteering M μ m) * star a * (b * ulaSteering M μ m) =
          (star a * b) * (star (ulaSteering M μ m) * ulaSteering M μ m) from fun m ↦ by ring,
      ← Finset.mul_sum, ulaSteering_inner_self, mul_comm]
  rw [← Complex.re_sum, hc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

private lemma sum_re_star_ula_mul_mixed (M : ℕ) (μ : ℝ) (a b₁ b₂ : ℂ) :
    ∑ m : Fin M, (star (a * ulaSteering M μ m) *
        (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m)).re =
      (M : ℝ) * (star a * b₂).re := by
  have hc : ∑ m : Fin M, star (a * ulaSteering M μ m) *
        (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m) = (M : ℂ) * (star a * b₂) := by
    simp_rw [star_mul, show ∀ m : Fin M,
        star (ulaSteering M μ m) * star a *
            (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m) =
          (star a * b₁) * (star (ulaSteering M μ m) * ulaSteeringDeriv M μ m) +
            (star a * b₂) * (star (ulaSteering M μ m) * ulaSteering M μ m) from fun m ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ulaSteering_inner_deriv_eq_zero,
      ulaSteering_inner_self]
    ring
  rw [← Complex.re_sum, hc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

private lemma sum_re_star_ulaMixed_self (M : ℕ) (μ : ℝ) (c b₁ b₂ : ℂ) :
    ∑ m : Fin M, (star (c * (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m)) *
        (c * (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m))).re =
      ‖c‖ ^ 2 * (Real.pi ^ 2 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) + 1) / 12 * ‖b₁‖ ^ 2 +
        (M : ℝ) * ‖b₂‖ ^ 2) := by
  have ht : ∀ m : Fin M,
      star (c * (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m)) *
        (c * (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m)) =
      (star c * c) * ((star b₁ * b₁) * (star (ulaSteeringDeriv M μ m) * ulaSteeringDeriv M μ m) +
        (star b₁ * b₂) * (star (ulaSteeringDeriv M μ m) * ulaSteering M μ m) +
        (star b₂ * b₁) * (star (ulaSteering M μ m) * ulaSteeringDeriv M μ m) +
        (star b₂ * b₂) * (star (ulaSteering M μ m) * ulaSteering M μ m)) := fun m ↦ by
    simp only [star_add, star_mul]; ring
  have hc : ∑ m : Fin M, star (c * (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m)) *
        (c * (b₁ * ulaSteeringDeriv M μ m + b₂ * ulaSteering M μ m)) =
      ((‖c‖ ^ 2 * (Real.pi ^ 2 * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) + 1) / 12 * ‖b₁‖ ^ 2 +
        (M : ℝ) * ‖b₂‖ ^ 2) : ℝ) : ℂ) := by
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ulaSteeringDeriv_inner_self_normSq, ulaSteeringDeriv_inner_self_eq_zero,
      ulaSteering_inner_deriv_eq_zero, ulaSteering_inner_self, star_mul_self_eq_normSq_cf]
    push_cast; ring
  rw [← Complex.re_sum, hc, Complex.ofReal_re]

private lemma integrable_cross_of_sq {f g : ℝ → ℂ}
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf_int : Integrable (fun t ↦ ‖f t‖ ^ 2) volume)
    (hg_int : Integrable (fun t ↦ ‖g t‖ ^ 2) volume) :
    Integrable (fun t ↦ f t * star (g t)) volume := by
  have hmeas := hf_m.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg_m)
  refine ((hf_int.add hg_int).div_const 2).mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]; rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]

private lemma integral_re_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∫ t : ℝ, (c * f t).re = (c * ∫ t : ℝ, f t).re := by
  have hc := Complex.reCLM.integral_comp_comm (hf.const_mul c)
  simp only [Complex.reCLM_apply, integral_const_mul] at hc; exact hc

private lemma frameChannelFisher_eq_slepianBangs_of_le (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ)
    (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hs_m : AEStronglyMeasurable s volume) (hsdot_m : AEStronglyMeasurable sdot volume)
    (hs_int : Integrable (fun t ↦ ‖s t‖ ^ 2) volume)
    (hsdot_int : Integrable (fun t ↦ ‖sdot t‖ ^ 2) volume)
    {i j : Fin 4} (hij : i ≤ j) :
    frameChannelFisher Ns Nr n₀ β θ μI2U μB2IA s sdot i j =
      slepianBangsFisherMatrix n₀ (echoMeanDeriv Ns Nr β θ μI2U μB2IA s sdot) i j := by
  set g := irsCascadedGain Nr θ μI2U μB2IA with hg_def
  set gdot := irsCascadedGainDeriv Nr θ μI2U μB2IA with hgdot_def
  have hcross : Integrable (fun t ↦ sdot t * star (s t)) volume :=
    integrable_cross_of_sq hsdot_m hs_m hsdot_int hs_int
  fin_cases i <;> fin_cases j
  all_goals try exact absurd hij (by decide)
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherTauTau_def, echoMeanDeriv, ← hg_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (β * g * sdot t * ulaSteering Ns μI2U m) *
          (β * g * sdot t * ulaSteering Ns μI2U m)).re =
        (Ns : ℝ) * (‖β‖ ^ 2 * ‖g‖ ^ 2 * ‖sdot t‖ ^ 2) := fun t ↦ by
      rw [sum_re_star_mul_ula, show star (β * g * sdot t) * (β * g * sdot t) =
        (star β * β) * (star g * g) * (star (sdot t) * sdot t) from by simp only [star_mul]; ring,
        star_mul_self_eq_normSq_cf, star_mul_self_eq_normSq_cf, star_mul_self_eq_normSq_cf,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hpt, integral_const_mul]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherTauMu_def, echoMeanDeriv, ← hg_def, ← hgdot_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (β * g * sdot t * ulaSteering Ns μI2U m) *
          (β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t)).re =
        (Ns : ℝ) * ‖β‖ ^ 2 * (gdot * star g * (s t * star (sdot t))).re := fun t ↦ by
      have h := sum_re_star_ula_mul_mixed Ns μI2U (β * g * sdot t) (β * s t * g) (β * s t * gdot)
      simp_rw [show ∀ m : Fin Ns,
          β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t =
            β * s t * g * ulaSteeringDeriv Ns μI2U m +
              β * s t * gdot * ulaSteering Ns μI2U m from fun m ↦ by ring, h]
      rw [show star (β * g * sdot t) * (β * s t * gdot) =
        ((‖β‖ ^ 2 : ℝ) : ℂ) * (gdot * star g * (s t * star (sdot t))) from by
        simp only [star_mul, ← star_mul_self_eq_normSq_cf]; ring, Complex.re_ofReal_mul]; ring
    simp_rw [hpt]; rw [integral_const_mul]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherTauRe_def, signalCrossCorr_def, echoMeanDeriv, ← hg_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (β * g * sdot t * ulaSteering Ns μI2U m) *
          (g * s t * ulaSteering Ns μI2U m)).re =
        (Ns : ℝ) * ‖g‖ ^ 2 * (β * (sdot t * star (s t))).re := fun t ↦ by
      rw [sum_re_star_mul_ula, show star (β * g * sdot t) * (g * s t) =
        ((‖g‖ ^ 2 : ℝ) : ℂ) * star (β * (sdot t * star (s t))) from by
        simp only [star_mul, star_star, ← star_mul_self_eq_normSq_cf]; ring,
        Complex.re_ofReal_mul, re_star]; ring
    simp_rw [hpt]; rw [integral_const_mul, integral_re_const_mul β hcross]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherTauIm_def, signalCrossCorr_def, echoMeanDeriv, ← hg_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (β * g * sdot t * ulaSteering Ns μI2U m) *
          (Complex.I * g * s t * ulaSteering Ns μI2U m)).re =
        -((Ns : ℝ) * ‖g‖ ^ 2) * (Complex.I * β * (sdot t * star (s t))).re := fun t ↦ by
      rw [sum_re_star_mul_ula]
      have hfac : star (β * g * sdot t) * (Complex.I * g * s t) =
          ((-‖g‖ ^ 2 : ℝ) : ℂ) * star (Complex.I * β * (sdot t * star (s t))) := by
        calc star (β * g * sdot t) * (Complex.I * g * s t)
            = ((-1 : ℝ) : ℂ) * (star g * g) *
                ((-Complex.I) * star β * (star (sdot t) * s t)) := by
                  simp only [star_mul]; push_cast; ring
          _ = ((-‖g‖ ^ 2 : ℝ) : ℂ) * star (Complex.I * β * (sdot t * star (s t))) := by
                  rw [star_mul_self_eq_normSq_cf]
                  simp only [star_mul, star_star, star_complex_I]; push_cast; ring
      rw [hfac, Complex.re_ofReal_mul, re_star]; ring
    simp_rw [hpt]; rw [integral_const_mul, integral_re_const_mul (Complex.I * β) hcross]
    simp_rw [mul_assoc]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      correctedFrameFisherMuMu_def, signalEnergy_def, echoMeanDeriv, ← hg_def, ← hgdot_def]
    have hpt : ∀ t, ∑ m : Fin Ns,
          (star (β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t) *
            (β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t)).re =
        ‖β‖ ^ 2 * (Real.pi ^ 2 * (Ns : ℝ) * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) / 12 * ‖g‖ ^ 2 +
          (Ns : ℝ) * ‖gdot‖ ^ 2) * ‖s t‖ ^ 2 := fun t ↦ by
      have h := sum_re_star_ulaMixed_self Ns μI2U (β * s t) g gdot
      simp_rw [show ∀ m : Fin Ns,
          β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t =
            β * s t * (g * ulaSteeringDeriv Ns μI2U m + gdot * ulaSteering Ns μI2U m) from
        fun m ↦ by ring, h, norm_mul, mul_pow]; ring
    simp_rw [hpt]; rw [integral_const_mul]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherMuRe_def, signalEnergy_def, echoMeanDeriv, ← hg_def, ← hgdot_def]
    have hpt : ∀ t, ∑ m : Fin Ns,
          (star (β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t) *
            (g * s t * ulaSteering Ns μI2U m)).re =
        (Ns : ℝ) * (β * star g * gdot).re * ‖s t‖ ^ 2 := fun t ↦ by
      simp_rw [re_star_mul_comm_cf (β * _ * s t), show ∀ m : Fin Ns,
          β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t =
            β * s t * g * ulaSteeringDeriv Ns μI2U m +
              β * s t * gdot * ulaSteering Ns μI2U m from fun m ↦ by ring,
        sum_re_star_ula_mul_mixed, show star (g * s t) * (β * s t * gdot) =
          ((‖s t‖ ^ 2 : ℝ) : ℂ) * (β * star g * gdot) from by
          simp only [star_mul, ← star_mul_self_eq_normSq_cf]; ring, Complex.re_ofReal_mul]; ring
    simp_rw [hpt]; rw [integral_const_mul]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      correctedFrameFisherMuIm_def, signalEnergy_def, echoMeanDeriv, ← hg_def, ← hgdot_def]
    have hpt : ∀ t, ∑ m : Fin Ns,
          (star (β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t) *
            (Complex.I * g * s t * ulaSteering Ns μI2U m)).re =
        (Ns : ℝ) * (-Complex.I * β * star g * gdot).re * ‖s t‖ ^ 2 := fun t ↦ by
      simp_rw [re_star_mul_comm_cf (β * _ * s t), show ∀ m : Fin Ns,
          β * (ulaSteeringDeriv Ns μI2U m * g + ulaSteering Ns μI2U m * gdot) * s t =
            β * s t * g * ulaSteeringDeriv Ns μI2U m +
              β * s t * gdot * ulaSteering Ns μI2U m from fun m ↦ by ring,
        sum_re_star_ula_mul_mixed, show star (Complex.I * g * s t) * (β * s t * gdot) =
          ((‖s t‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * β * star g * gdot) from by
          simp only [star_mul, star_complex_I, ← star_mul_self_eq_normSq_cf]; ring,
        Complex.re_ofReal_mul]; ring
    simp_rw [hpt]; rw [integral_const_mul]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherBetaDiag_def, signalEnergy_def, echoMeanDeriv, ← hg_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (g * s t * ulaSteering Ns μI2U m) *
          (g * s t * ulaSteering Ns μI2U m)).re = (Ns : ℝ) * ‖g‖ ^ 2 * ‖s t‖ ^ 2 := fun t ↦ by
      rw [sum_re_star_mul_ula]
      have hfac : star (g * s t) * (g * s t) = ((‖g‖ ^ 2 * ‖s t‖ ^ 2 : ℝ) : ℂ) := by
        calc star (g * s t) * (g * s t)
            = (star g * g) * (star (s t) * s t) := by simp only [star_mul]; ring
          _ = ((‖g‖ ^ 2 * ‖s t‖ ^ 2 : ℝ) : ℂ) := by
                rw [star_mul_self_eq_normSq_cf, star_mul_self_eq_normSq_cf]; push_cast; ring
      rw [hfac, Complex.ofReal_re]; ring
    simp_rw [hpt]; rw [integral_const_mul]; ring_nf; rfl
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      echoMeanDeriv, ← hg_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (g * s t * ulaSteering Ns μI2U m) *
          (Complex.I * g * s t * ulaSteering Ns μI2U m)).re = 0 := fun t ↦ by
      rw [sum_re_star_mul_ula]
      have hfac : star (g * s t) * (Complex.I * g * s t) =
          Complex.I * ((‖g‖ ^ 2 * ‖s t‖ ^ 2 : ℝ) : ℂ) := by
        calc star (g * s t) * (Complex.I * g * s t)
            = Complex.I * ((star g * g) * (star (s t) * s t)) := by simp only [star_mul]; ring
          _ = Complex.I * ((‖g‖ ^ 2 * ‖s t‖ ^ 2 : ℝ) : ℂ) := by
                rw [star_mul_self_eq_normSq_cf, star_mul_self_eq_normSq_cf]; push_cast; ring
      rw [hfac, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    simp_rw [hpt]; rw [integral_zero, mul_zero]
  · simp only [frameChannelFisher_def, Matrix.of_apply, slepianBangsFisherMatrix_apply,
      frameFisherBetaDiag_def, signalEnergy_def, echoMeanDeriv, ← hg_def]
    have hpt : ∀ t, ∑ m : Fin Ns, (star (Complex.I * g * s t * ulaSteering Ns μI2U m) *
          (Complex.I * g * s t * ulaSteering Ns μI2U m)).re =
        (Ns : ℝ) * ‖g‖ ^ 2 * ‖s t‖ ^ 2 := fun t ↦ by
      rw [sum_re_star_mul_ula, show star (Complex.I * g * s t) * (Complex.I * g * s t) =
        ((‖g‖ ^ 2 * ‖s t‖ ^ 2 : ℝ) : ℂ) from by
        simp only [star_mul, star_complex_I]
        rw [show (star (s t) * (star g * -Complex.I)) * (Complex.I * g * s t) =
          (-Complex.I * Complex.I) * (star g * g) * (star (s t) * s t) from by ring,
          show (-Complex.I * Complex.I : ℂ) = 1 from by rw [neg_mul, Complex.I_mul_I, neg_neg],
          star_mul_self_eq_normSq_cf, star_mul_self_eq_normSq_cf, one_mul]; push_cast; ring,
        Complex.ofReal_re]; ring
    simp_rw [hpt]; rw [integral_const_mul]; ring_nf; rfl

/-- Exact derivation of all 16 entries of `frameChannelFisher` from
`slepianBangsFisherMatrix n₀ (echoMeanDeriv ...)`, using ULA orthogonality and curvature
identities from `ChannelModel.lean`. -/
theorem frameChannelFisher_eq_slepianBangs (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ) (θ : Fin Nr → ℂ)
    (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hs_m : AEStronglyMeasurable s volume) (hsdot_m : AEStronglyMeasurable sdot volume)
    (hs_int : Integrable (fun t ↦ ‖s t‖ ^ 2) volume)
    (hsdot_int : Integrable (fun t ↦ ‖sdot t‖ ^ 2) volume) :
    frameChannelFisher Ns Nr n₀ β θ μI2U μB2IA s sdot =
      slepianBangsFisherMatrix n₀ (echoMeanDeriv Ns Nr β θ μI2U μB2IA s sdot) := by
  ext i j
  by_cases hij : i ≤ j
  · exact frameChannelFisher_eq_slepianBangs_of_le Ns Nr n₀ β θ μI2U μB2IA
      hs_m hsdot_m hs_int hsdot_int hij
  · have h1 := congrFun (congrFun (frameChannelFisher_isSymm Ns Nr n₀ β θ μI2U μB2IA s sdot).eq j) i
    have h2 := congrFun (congrFun
      (slepianBangsFisherMatrix_isSymm n₀ (echoMeanDeriv Ns Nr β θ μI2U μB2IA s sdot)).eq j) i
    simp only [Matrix.transpose_apply] at h1 h2
    rw [h1, h2]
    exact frameChannelFisher_eq_slepianBangs_of_le Ns Nr n₀ β θ μI2U μB2IA
      hs_m hsdot_m hs_int hsdot_int (le_of_not_ge hij)

/-- `frameChannelFisher` is positive semidefinite for any square-integrable `s, sdot : ℝ → ℂ`
when `0 ≤ n₀`. -/
theorem frameChannelFisher_posSemidef (Ns Nr : ℕ) {n₀ : ℝ} (hn₀ : 0 ≤ n₀) (β : ℂ)
    (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hs_m : AEStronglyMeasurable s volume) (hsdot_m : AEStronglyMeasurable sdot volume)
    (hs_int : Integrable (fun t ↦ ‖s t‖ ^ 2) volume)
    (hsdot_int : Integrable (fun t ↦ ‖sdot t‖ ^ 2) volume) :
    (frameChannelFisher Ns Nr n₀ β θ μI2U μB2IA s sdot).PosSemidef := by
  rw [frameChannelFisher_eq_slepianBangs Ns Nr n₀ β θ μI2U μB2IA hs_m hsdot_m hs_int hsdot_int]
  refine slepianBangsFisherMatrix_posSemidef hn₀ ?_ ?_
  · intro i m; fin_cases i
    · exact hsdot_m.const_mul _ |>.mul_const _
    · exact hs_m.const_mul _
    · exact hs_m.const_mul _ |>.mul_const _
    · exact hs_m.const_mul _ |>.mul_const _
  · intro i; fin_cases i <;> dsimp only [echoMeanDeriv]
    · have h : (fun t ↦ ∑ m : Fin Ns,
          ‖β * irsCascadedGain Nr θ μI2U μB2IA * sdot t * ulaSteering Ns μI2U m‖ ^ 2) =
          fun t ↦ ‖β‖ ^ 2 * ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * (Ns : ℝ) * ‖sdot t‖ ^ 2 := by
        ext t; simp only [norm_mul, norm_ulaSteering_apply, mul_one, mul_pow,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h]; exact hsdot_int.const_mul _
    · have h : (fun t ↦ ∑ m : Fin Ns,
          ‖β * (ulaSteeringDeriv Ns μI2U m * irsCascadedGain Nr θ μI2U μB2IA +
            ulaSteering Ns μI2U m * irsCascadedGainDeriv Nr θ μI2U μB2IA) * s t‖ ^ 2) =
          fun t ↦ (∑ m : Fin Ns, ‖β * (ulaSteeringDeriv Ns μI2U m *
            irsCascadedGain Nr θ μI2U μB2IA +
              ulaSteering Ns μI2U m * irsCascadedGainDeriv Nr θ μI2U μB2IA)‖ ^ 2) * ‖s t‖ ^ 2 := by
        ext t; simp only [norm_mul, mul_pow, Finset.sum_mul]
      rw [h]; exact hs_int.const_mul _
    · have h : (fun t ↦ ∑ m : Fin Ns,
          ‖irsCascadedGain Nr θ μI2U μB2IA * s t * ulaSteering Ns μI2U m‖ ^ 2) =
          fun t ↦ ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * (Ns : ℝ) * ‖s t‖ ^ 2 := by
        ext t; simp only [norm_mul, norm_ulaSteering_apply, mul_one, mul_pow,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h]; exact hs_int.const_mul _
    · have h : (fun t ↦ ∑ m : Fin Ns,
          ‖Complex.I * irsCascadedGain Nr θ μI2U μB2IA * s t * ulaSteering Ns μI2U m‖ ^ 2) =
          fun t ↦ ‖irsCascadedGain Nr θ μI2U μB2IA‖ ^ 2 * (Ns : ℝ) * ‖s t‖ ^ 2 := by
        ext t; simp only [norm_mul, Complex.norm_I, one_mul, norm_ulaSteering_apply,
          mul_one, mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [h]; exact hs_int.const_mul _

/-- Summed multi-frame channel FIM `∑ n, frameChannelFisher ... (θ n)` is symmetric. -/
theorem sum_frameChannelFisher_isSymm (Ns Nr Nf : ℕ) (n₀ : ℝ) (β : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) (s sdot : ℝ → ℂ) :
    (∑ n : Fin Nf, frameChannelFisher Ns Nr n₀ β (θ n) μI2U μB2IA s sdot).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]
  exact isSelfAdjoint_sum Finset.univ fun n _ ↦
    frameChannelFisher_isHermitian Ns Nr n₀ β (θ n) μI2U μB2IA s sdot

/-- Summed multi-frame channel FIM `∑ n, frameChannelFisher ... (θ n)` is positive
semidefinite over general square-integrable `s, sdot : ℝ → ℂ` when `0 ≤ n₀`. -/
theorem sum_frameChannelFisher_posSemidef (Ns Nr Nf : ℕ) {n₀ : ℝ} (hn₀ : 0 ≤ n₀) (β : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hs_m : AEStronglyMeasurable s volume) (hsdot_m : AEStronglyMeasurable sdot volume)
    (hs_int : Integrable (fun t ↦ ‖s t‖ ^ 2) volume)
    (hsdot_int : Integrable (fun t ↦ ‖sdot t‖ ^ 2) volume) :
    (∑ n : Fin Nf, frameChannelFisher Ns Nr n₀ β (θ n) μI2U μB2IA s sdot).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun n _ ↦
    frameChannelFisher_posSemidef Ns Nr hn₀ β (θ n) μI2U μB2IA hs_m hsdot_m hs_int hsdot_int

/-- Channel Cramér–Rao bound matrix `(∑ n, F_channel(n))⁻¹` (Eq. (21)). -/
noncomputable def crbChannelMatrix {Nf : ℕ}
    (F_frames : Fin Nf → Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (∑ n : Fin Nf, F_frames n)⁻¹
theorem crbChannelMatrix_def {Nf : ℕ} (F_frames : Fin Nf → Matrix (Fin 4) (Fin 4) ℝ) :
    crbChannelMatrix F_frames = (∑ n : Fin Nf, F_frames n)⁻¹ := rfl

/-- Counterexample refuting the missing square on `|b_r^T Θ b_r|` in printed Eq. (14)
(lines 230–231): for `N_s = 2`, `N_r = 2`, unit-modulus phases `θ = ![1, 1]`, `μ_{I2U} = 0`,
`μ_{B2I}^A = 0`, `n_0 = 1`, `E_s = 1`, and `β = 1`, the printed formula gives `2 π^2`, whereas the
exact Slepian–Bangs entry `correctedFrameFisherMuMu` gives `4 π^2`. -/
theorem paperPrintedFrameFisherMuMu_ne_corrected :
    let θ : Fin 2 → ℂ := ![1, 1]
    paperPrintedFrameFisherMuMu 2 2 1 1 1 θ 0 0 = 2 * Real.pi ^ 2 ∧
      correctedFrameFisherMuMu 2 2 1 1 1 θ 0 0 = 4 * Real.pi ^ 2 ∧
      paperPrintedFrameFisherMuMu 2 2 1 1 1 θ 0 0 ≠
        correctedFrameFisherMuMu 2 2 1 1 1 θ 0 0 := by
  intro θ
  have hg : irsCascadedGain 2 θ 0 0 = 2 := by
    rw [irsCascadedGain_def, Fin.sum_univ_two]
    simp [θ, ulaSteering_apply]
    norm_num
  have hgd : irsCascadedGainDeriv 2 θ 0 0 = 0 := by
    rw [irsCascadedGainDeriv_def, Fin.sum_univ_two]
    simp [θ, ulaSteeringDeriv_apply, ulaSteering_apply, ulaIndexOffset_def]
    ring
  have hp : paperPrintedFrameFisherMuMu 2 2 1 1 1 θ 0 0 = 2 * Real.pi ^ 2 := by
    rw [paperPrintedFrameFisherMuMu_def, hg, hgd]; norm_num; ring
  have hc : correctedFrameFisherMuMu 2 2 1 1 1 θ 0 0 = 4 * Real.pi ^ 2 := by
    rw [correctedFrameFisherMuMu_def, hg, hgd]; norm_num; ring
  refine ⟨hp, hc, ?_⟩
  rw [hp, hc]
  have hpi := Real.pi_pos
  nlinarith

/-- Counterexample refuting the factor `β*` (in place of `-j β`) in printed Eq. (16)
(lines 234–235): for `N_s = 2`, `N_r = 2`, unit-modulus phases `θ = ![1, j]`, `μ_{I2U} = 0`,
`μ_{B2I}^A = 0`, `n_0 = 1`, `E_s = 1`, and `β = -j`, the printed formula gives `0`, whereas the
exact Slepian–Bangs entry `correctedFrameFisherMuIm` gives `4 π`. -/
theorem paperPrintedFrameFisherMuIm_ne_corrected :
    let θ : Fin 2 → ℂ := ![1, Complex.I]
    paperPrintedFrameFisherMuIm 2 2 1 1 (-Complex.I) θ 0 0 = 0 ∧
      correctedFrameFisherMuIm 2 2 1 1 (-Complex.I) θ 0 0 = 4 * Real.pi ∧
      paperPrintedFrameFisherMuIm 2 2 1 1 (-Complex.I) θ 0 0 ≠
        correctedFrameFisherMuIm 2 2 1 1 (-Complex.I) θ 0 0 := by
  intro θ
  have hg : irsCascadedGain 2 θ 0 0 = 1 + Complex.I := by
    rw [irsCascadedGain_def, Fin.sum_univ_two]
    simp [θ, ulaSteering_apply]
  have hgd : irsCascadedGainDeriv 2 θ 0 0 =
      Complex.I * Real.pi * (-1 / 2 + Complex.I * (1 / 2)) := by
    rw [irsCascadedGainDeriv_def, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ulaSteeringDeriv_apply,
      ulaSteering_apply, ulaIndexOffset_def, Nat.cast_ofNat, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      CharP.cast_eq_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Nat.mod_succ, Nat.cast_one, θ]
    push_cast; ring
  have hprod : star (irsCascadedGain 2 θ 0 0) * irsCascadedGainDeriv 2 θ 0 0 =
      -(Real.pi : ℂ) := by
    rw [hg, hgd]
    simp only [star_add, star_one, Complex.star_def, Complex.conj_I]
    calc (1 + -Complex.I) * (Complex.I * (Real.pi : ℂ) * (-1 / 2 + Complex.I * (1 / 2)))
        = (Real.pi : ℂ) * (-1 / 2 * Complex.I + Complex.I ^ 2 - 1 / 2 * Complex.I ^ 3) := by ring
      _ = -(Real.pi : ℂ) := by
          rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  have hp : paperPrintedFrameFisherMuIm 2 2 1 1 (-Complex.I) θ 0 0 = 0 := by
    have hst : star (-Complex.I) = Complex.I := by simp
    simp only [paperPrintedFrameFisherMuIm_def, hst, mul_assoc, hprod]
    simp
  have hc : correctedFrameFisherMuIm 2 2 1 1 (-Complex.I) θ 0 0 = 4 * Real.pi := by
    rw [correctedFrameFisherMuIm_eq_im, mul_assoc, mul_assoc, hprod]
    simp; ring
  refine ⟨hp, hc, ?_⟩
  rw [hp, hc]
  have hpi := Real.pi_pos
  linarith

end Papers.arxiv_2307_09232
