module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v2),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Papers.arxiv_2307_09232.ChannelFisher

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 1 Closed-Form CRBs and Optimal Sensor/Element Resource Allocation

This module formalizes Section II.D of Meng Hua et al., *"Intelligent Reflecting Surface Assisted
Localization: Performance Analysis and Algorithm Design"* (`arXiv:2307.09232v2`), proving:
1. Proposition 1 (`\label{CRB_tau}`, Eqs. (22)–(23)): under the unit-modulus
   optimal IRS phase-shift vector `θ^opt` and zero waveform score cross-correlation
   `∫ sdot * star s = 0`, the 4×4 channel Fisher information matrix decouples into a diagonal
   matrix, yielding the closed-form Cramér–Rao bounds `crbTauOpt` and `crbMuOpt`.
2. Optimal resource allocation under a fixed budget `N_s + N_r = N` (Section II.D, line 268):
   global optimality of `N_r = 2N/3` for ToA CRB minimization, unique characterization and global
   optimality of `optNrDoA N ∈ (0, N - 1)` for DoA CRB minimization, casus irreducibilis of the
   associated depressed cubic, and an explicit refutation at `N = 3` of the printed Cardano
   formula `paperOptNrDoA`.

## Main declarations

- `Papers.arxiv_2307_09232.optimalIrsPhases`, `Papers.arxiv_2307_09232.norm_irsCascadedGain_le`,
  `Papers.arxiv_2307_09232.irsCascadedGain_optimalIrsPhases`,
  `Papers.arxiv_2307_09232.irsCascadedGainDeriv_optimalIrsPhases`,
  `Papers.arxiv_2307_09232.frameChannelFisher_optimalIrsPhases`,
  `Papers.arxiv_2307_09232.crbTauOpt`, `Papers.arxiv_2307_09232.crbMuOpt`,
  `Papers.arxiv_2307_09232.proposition1_crbTau`,
  `Papers.arxiv_2307_09232.proposition1_crbMu`: Proposition 1 diagonalization and closed-form
  CRBs.
- `Papers.arxiv_2307_09232.toaBudgetObj`, `Papers.arxiv_2307_09232.toaBudgetObj_le_opt`,
  `Papers.arxiv_2307_09232.crbTau_budget_ge`: ToA CRB optimal element allocation `N_r = 2N/3`.
- `Papers.arxiv_2307_09232.doaBudgetObj`, `Papers.arxiv_2307_09232.doaCubic`,
  `Papers.arxiv_2307_09232.existsUnique_doaCubic_root_Ioo`, `Papers.arxiv_2307_09232.optNrDoA`,
  `Papers.arxiv_2307_09232.doaBudgetObj_le_opt`, `Papers.arxiv_2307_09232.crbMu_budget_ge`,
  `Papers.arxiv_2307_09232.paperOptNrDoA`,
  `Papers.arxiv_2307_09232.paperOptNrDoA_three_ne_opt`: DoA CRB optimal element allocation and
  Cardano formula discrepancy refutation.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v2`),
  Section II.D (`\label{CRB_tau}`, lines 251–270).

## Formalization Notes

- Section II.D (line 268) prints a Cardano formula `paperOptNrDoA` omitting the `+ 4N/5` shift,
  flipping the sign of `-q/2`, and reversing signs in the square-root radicand (casus
  irreducibilis); `optNrDoA` characterizes the true unique root in `(0, N - 1)` and
  `paperOptNrDoA_three_ne_opt` refutes the printed formula at `N = 3`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open scoped Matrix

/-! ### 1. Proposition 1: Optimal IRS Phase Shifts and Closed-Form CRBs (Eqs. (22)–(23)) -/

section Proposition1

/-- Optimal unit-modulus IRS phase-shift vector `θ^opt` (line 259), satisfying
`θ^opt m = star (b_r(μ_I2U) m * b_r(μ_B2I^A) m)`. -/
noncomputable def optimalIrsPhases (Nr : ℕ) (μI2U μB2IA : ℝ) : Fin Nr → ℂ :=
  fun m ↦ star (ulaSteering Nr μI2U m * ulaSteering Nr μB2IA m)
theorem optimalIrsPhases_def (Nr : ℕ) (μI2U μB2IA : ℝ) : optimalIrsPhases Nr μI2U μB2IA =
    fun m ↦ star (ulaSteering Nr μI2U m * ulaSteering Nr μB2IA m) := rfl
@[simp] theorem optimalIrsPhases_apply (Nr : ℕ) (μI2U μB2IA : ℝ) (m : Fin Nr) :
    optimalIrsPhases Nr μI2U μB2IA m =
      star (ulaSteering Nr μI2U m * ulaSteering Nr μB2IA m) := rfl

theorem norm_optimalIrsPhases_apply (Nr : ℕ) (μI2U μB2IA : ℝ) (m : Fin Nr) :
    ‖optimalIrsPhases Nr μI2U μB2IA m‖ = 1 := by
  rw [optimalIrsPhases_apply, norm_star, norm_mul, norm_ulaSteering_apply,
    norm_ulaSteering_apply, mul_one]

/-- Equivalence with the normalized conjugate quotient printed in Proposition 1 (line 259). -/
theorem optimalIrsPhases_eq_paper_div (Nr : ℕ) (μI2U μB2IA : ℝ) (m : Fin Nr) :
    optimalIrsPhases Nr μI2U μB2IA m =
      star (ulaSteering Nr μI2U m * ulaSteering Nr μB2IA m) /
        ((‖ulaSteering Nr μI2U m * ulaSteering Nr μB2IA m‖ : ℝ) : ℂ) := by
  have hnorm : ‖ulaSteering Nr μI2U m * ulaSteering Nr μB2IA m‖ = 1 := by
    rw [norm_mul, norm_ulaSteering_apply, norm_ulaSteering_apply, mul_one]
  rw [hnorm, Complex.ofReal_one, div_one, optimalIrsPhases_apply]

/-- Unit-modulus upper bound `|b_r^T(μ_I2U) Θ b_r(μ_B2I^A)| ≤ N_r` for any passive IRS phase
vector `θ` with `∀ m, ‖θ m‖ ≤ 1`. -/
theorem norm_irsCascadedGain_le (Nr : ℕ) (θ : Fin Nr → ℂ) (μI2U μB2IA : ℝ)
    (hθ : ∀ m : Fin Nr, ‖θ m‖ ≤ 1) : ‖irsCascadedGain Nr θ μI2U μB2IA‖ ≤ (Nr : ℝ) := by
  rw [irsCascadedGain_def]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ m : Fin Nr, ‖ulaSteering Nr μI2U m * θ m * ulaSteering Nr μB2IA m‖
      = ∑ m : Fin Nr, ‖θ m‖ := Finset.sum_congr rfl fun m _ ↦ by
        rw [norm_mul, norm_mul, norm_ulaSteering_apply, norm_ulaSteering_apply, one_mul, mul_one]
    _ ≤ ∑ _m : Fin Nr, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hθ m
    _ = (Nr : ℝ) := by simp

/-- Optimal IRS phases `optimalIrsPhases` achieve `b_r^T Θ^opt b_r = N_r`. -/
theorem irsCascadedGain_optimalIrsPhases (Nr : ℕ) (μI2U μB2IA : ℝ) :
    irsCascadedGain Nr (optimalIrsPhases Nr μI2U μB2IA) μI2U μB2IA = (Nr : ℂ) := by
  rw [irsCascadedGain_def]
  have hterm : ∀ m : Fin Nr,
      ulaSteering Nr μI2U m * optimalIrsPhases Nr μI2U μB2IA m * ulaSteering Nr μB2IA m = 1 :=
    fun m ↦ by
      rw [optimalIrsPhases_apply, star_mul, show
        ulaSteering Nr μI2U m * (star (ulaSteering Nr μB2IA m) * star (ulaSteering Nr μI2U m)) *
          ulaSteering Nr μB2IA m = (star (ulaSteering Nr μI2U m) * ulaSteering Nr μI2U m) *
            (star (ulaSteering Nr μB2IA m) * ulaSteering Nr μB2IA m) from by ring,
        star_ulaSteering_mul_self, star_ulaSteering_mul_self, mul_one]
  simp_rw [hterm]; simp

/-- Squared gain `|b_r^T Θ^opt b_r|^2 = N_r^2` (line 260). -/
theorem normSq_irsCascadedGain_optimalIrsPhases (Nr : ℕ) (μI2U μB2IA : ℝ) :
    ‖irsCascadedGain Nr (optimalIrsPhases Nr μI2U μB2IA) μI2U μB2IA‖ ^ 2 = (Nr : ℝ) ^ 2 := by
  rw [irsCascadedGain_optimalIrsPhases, Complex.norm_natCast]

/-- Vanishing derivative `ḃ_r^T(μ_I2U) Θ^opt b_r(μ_B2I^A) = 0` at `optimalIrsPhases` (line 260). -/
theorem irsCascadedGainDeriv_optimalIrsPhases (Nr : ℕ) (μI2U μB2IA : ℝ) :
    irsCascadedGainDeriv Nr (optimalIrsPhases Nr μI2U μB2IA) μI2U μB2IA = 0 := by
  rw [irsCascadedGainDeriv_def]
  have hterm : ∀ m : Fin Nr,
      ulaSteeringDeriv Nr μI2U m * optimalIrsPhases Nr μI2U μB2IA m * ulaSteering Nr μB2IA m =
        Complex.I * Real.pi * (ulaIndexOffset Nr m : ℂ) := fun m ↦ by
    rw [ulaSteeringDeriv_apply, optimalIrsPhases_apply, star_mul, show
      (Complex.I * Real.pi * (ulaIndexOffset Nr m : ℂ) * ulaSteering Nr μI2U m) *
        (star (ulaSteering Nr μB2IA m) * star (ulaSteering Nr μI2U m)) * ulaSteering Nr μB2IA m =
        Complex.I * Real.pi * (ulaIndexOffset Nr m : ℂ) *
          ((star (ulaSteering Nr μI2U m) * ulaSteering Nr μI2U m) *
            (star (ulaSteering Nr μB2IA m) * ulaSteering Nr μB2IA m)) from by ring,
      star_ulaSteering_mul_self, star_ulaSteering_mul_self, mul_one, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [show ∑ m : Fin Nr, (ulaIndexOffset Nr m : ℂ) = 0 by
    exact_mod_cast sum_ulaIndexOffset_eq_zero Nr, mul_zero]

/-- At `optimalIrsPhases`, even the printed Eq. (16) vanishes alongside the corrected Eq. (16). -/
theorem paperPrintedFrameFisherMuIm_optimalIrsPhases (Ns Nr : ℕ) (n₀ Es : ℝ) (β : ℂ)
    (μI2U μB2IA : ℝ) :
    paperPrintedFrameFisherMuIm Ns Nr n₀ Es β (optimalIrsPhases Nr μI2U μB2IA) μI2U μB2IA = 0 := by
  rw [paperPrintedFrameFisherMuIm_def, irsCascadedGainDeriv_optimalIrsPhases]; simp

/-- Diagonal reduction of `frameChannelFisher` under `optimalIrsPhases` and zero signal
cross-correlation `∫ sdot * star s = 0` (Proposition 1, lines 253–260). -/
theorem frameChannelFisher_optimalIrsPhases (Ns Nr : ℕ) (n₀ : ℝ) (β : ℂ)
    (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ} (hcross : signalCrossCorr s sdot = 0) :
    frameChannelFisher Ns Nr n₀ β (optimalIrsPhases Nr μI2U μB2IA) μI2U μB2IA s sdot =
      Matrix.diagonal
        ![2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ * (Nr : ℝ) ^ 2 * ∫ t : ℝ, ‖sdot t‖ ^ 2,
          signalEnergy s * ‖β‖ ^ 2 * (Ns : ℝ) / (6 * n₀) *
            (Real.pi ^ 2 * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * (Nr : ℝ) ^ 2),
          2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * signalEnergy s / n₀,
          2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * signalEnergy s / n₀] := by
  have hgn := normSq_irsCascadedGain_optimalIrsPhases Nr μI2U μB2IA
  have hgd := irsCascadedGainDeriv_optimalIrsPhases Nr μI2U μB2IA
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frameChannelFisher_def, frameFisherTauTau_def, frameFisherTauMu_def,
      frameFisherTauRe_def, frameFisherTauIm_def, correctedFrameFisherMuMu_def,
      frameFisherMuRe_def, correctedFrameFisherMuIm_def, frameFisherBetaDiag_def,
      hgn, hgd, hcross]

/-- Summed diagonal channel FIM across `Nf` frames under `optimalIrsPhases`. -/
theorem sum_frameChannelFisher_optimalIrsPhases (Ns Nr Nf : ℕ) (n₀ : ℝ) (β : ℂ)
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hθ : ∀ n : Fin Nf, θ n = optimalIrsPhases Nr μI2U μB2IA)
    (hcross : signalCrossCorr s sdot = 0) :
    (∑ n : Fin Nf, frameChannelFisher Ns Nr n₀ β (θ n) μI2U μB2IA s sdot) =
      Matrix.diagonal
        ![2 * ‖β‖ ^ 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * (∫ t : ℝ, ‖sdot t‖ ^ 2) / n₀,
          Real.pi ^ 2 * (Ns : ℝ) * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * (Nr : ℝ) ^ 2 *
            (Nf : ℝ) * ‖β‖ ^ 2 * signalEnergy s / (6 * n₀),
          2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * signalEnergy s / n₀,
          2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * signalEnergy s / n₀] := by
  have hsingle : ∀ n : Fin Nf, frameChannelFisher Ns Nr n₀ β (θ n) μI2U μB2IA s sdot =
      Matrix.diagonal
        ![2 * ‖β‖ ^ 2 * (Ns : ℝ) / n₀ * (Nr : ℝ) ^ 2 * ∫ t : ℝ, ‖sdot t‖ ^ 2,
          signalEnergy s * ‖β‖ ^ 2 * (Ns : ℝ) / (6 * n₀) *
            (Real.pi ^ 2 * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * (Nr : ℝ) ^ 2),
          2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * signalEnergy s / n₀,
          2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * signalEnergy s / n₀] :=
    fun n ↦ by rw [hθ n, frameChannelFisher_optimalIrsPhases Ns Nr n₀ β μI2U μB2IA hcross]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, nsmul_eq_mul] <;> ring

private lemma inv_diagonal_apply {v : Fin 4 → ℝ} (hv : ∀ i, v i ≠ 0) (i : Fin 4) :
    (Matrix.diagonal v)⁻¹ i i = (v i)⁻¹ := by
  let u : (Fin 4 → ℝ)ˣ := ⟨v, fun j ↦ (v j)⁻¹,
    funext fun j ↦ mul_inv_cancel₀ (hv j), funext fun j ↦ inv_mul_cancel₀ (hv j)⟩
  rw [Matrix.inv_diagonal, show v = (u : Fin 4 → ℝ) from rfl,
    Ring.inverse_unit u, Matrix.diagonal_apply_eq]; rfl

private lemma optimal_diag_ne_zero {Ns Nr Nf : ℕ} {n₀ : ℝ} {β : ℂ} {s sdot : ℝ → ℂ}
    (hn₀ : 0 < n₀) (hβ : β ≠ 0) (hNs : 1 < Ns) (hNr : 0 < Nr) (hNf : 0 < Nf)
    (hEs : 0 < signalEnergy s) (hW : 0 < signalBandwidthSq s sdot) (i : Fin 4) :
    ![2 * ‖β‖ ^ 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * (∫ t : ℝ, ‖sdot t‖ ^ 2) / n₀,
      Real.pi ^ 2 * (Ns : ℝ) * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * (Nr : ℝ) ^ 2 *
        (Nf : ℝ) * ‖β‖ ^ 2 * signalEnergy s / (6 * n₀),
      2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * signalEnergy s / n₀,
      2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * signalEnergy s / n₀] i ≠ 0 := by
  have hbw : ∫ t : ℝ, ‖sdot t‖ ^ 2 = signalBandwidthSq s sdot * signalEnergy s :=
    (signalBandwidthSq_mul_signalEnergy hEs.ne').symm
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hNs0 : (0 : ℝ) < Ns := Nat.cast_pos.mpr (by omega)
  have hNs' : (1 : ℝ) < Ns := Nat.one_lt_cast.mpr hNs
  have hNr' : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hNf' : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  have hpi := Real.pi_pos
  rcases i with ⟨_ | _ | _ | _ | k, hi⟩
  · change 2 * ‖β‖ ^ 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * (∫ t : ℝ, ‖sdot t‖ ^ 2) / n₀ ≠ 0
    rw [hbw]; positivity
  · change Real.pi ^ 2 * (Ns : ℝ) * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) * (Nr : ℝ) ^ 2 *
      (Nf : ℝ) * ‖β‖ ^ 2 * signalEnergy s / (6 * n₀) ≠ 0
    have : 0 < (Ns : ℝ) - 1 := by linarith
    positivity
  · change 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * signalEnergy s / n₀ ≠ 0
    positivity
  · change 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * signalEnergy s / n₀ ≠ 0
    positivity
  · omega

/-- Closed-form ToA Cramér–Rao bound (Eq. (22)). -/
noncomputable def crbTauOpt (n₀ : ℝ) (β : ℂ) (Ns Nr Nf : ℕ) (WbarSq Es : ℝ) : ℝ :=
  n₀ / (2 * ‖β‖ ^ 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * WbarSq * Es)
theorem crbTauOpt_def (n₀ : ℝ) (β : ℂ) (Ns Nr Nf : ℕ) (WbarSq Es : ℝ) :
    crbTauOpt n₀ β Ns Nr Nf WbarSq Es =
      n₀ / (2 * ‖β‖ ^ 2 * (Ns : ℝ) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * WbarSq * Es) := rfl

/-- Closed-form DoA Cramér–Rao bound (Eq. (23)). -/
noncomputable def crbMuOpt (n₀ : ℝ) (β : ℂ) (Ns Nr Nf : ℕ) (Es : ℝ) : ℝ :=
  6 * n₀ / (Real.pi ^ 2 * (Ns : ℝ) * ((Ns : ℝ) - 1) * ((Ns : ℝ) + 1) *
    (Nr : ℝ) ^ 2 * (Nf : ℝ) * ‖β‖ ^ 2 * Es)
theorem crbMuOpt_def (n₀ : ℝ) (β : ℂ) (Ns Nr Nf : ℕ) (Es : ℝ) :
    crbMuOpt n₀ β Ns Nr Nf Es = 6 * n₀ / (Real.pi ^ 2 * (Ns : ℝ) * ((Ns : ℝ) - 1) *
      ((Ns : ℝ) + 1) * (Nr : ℝ) ^ 2 * (Nf : ℝ) * ‖β‖ ^ 2 * Es) := rfl

/-- **Proposition 1 (Eq. (22))**: under optimal IRS phases `optimalIrsPhases`
and zero signal cross-correlation `∫ sdot * star s = 0`, the `(0, 0)` entry of `crbChannelMatrix`
reduces via `Matrix.inv_diagonal` to `crbTauOpt`. -/
theorem proposition1_crbTau {Ns Nr Nf : ℕ} {n₀ : ℝ} {β : ℂ}
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hn₀ : 0 < n₀) (hβ : β ≠ 0) (hNs : 1 < Ns) (hNr : 0 < Nr) (hNf : 0 < Nf)
    (hEs : 0 < signalEnergy s) (hW : 0 < signalBandwidthSq s sdot)
    (hθ : ∀ n : Fin Nf, θ n = optimalIrsPhases Nr μI2U μB2IA)
    (hcross : signalCrossCorr s sdot = 0) :
    crbChannelMatrix (fun n ↦ frameChannelFisher Ns Nr n₀ β (θ n) μI2U μB2IA s sdot) 0 0 =
      crbTauOpt n₀ β Ns Nr Nf (signalBandwidthSq s sdot) (signalEnergy s) := by
  have hbw : ∫ t : ℝ, ‖sdot t‖ ^ 2 = signalBandwidthSq s sdot * signalEnergy s :=
    (signalBandwidthSq_mul_signalEnergy hEs.ne').symm
  have hv := optimal_diag_ne_zero (s := s) (sdot := sdot) hn₀ hβ hNs hNr hNf hEs hW
  rw [crbChannelMatrix_def, sum_frameChannelFisher_optimalIrsPhases Ns Nr Nf n₀ β θ μI2U μB2IA
    hθ hcross, inv_diagonal_apply hv 0, Matrix.cons_val_zero, hbw, crbTauOpt_def]
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hNs' : (1 : ℝ) < Ns := Nat.one_lt_cast.mpr hNs
  have hNr' : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hNf' : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  field_simp

/-- **Proposition 1 (Eq. (23))**: under optimal IRS phases `optimalIrsPhases`
and zero signal cross-correlation `∫ sdot * star s = 0`, the `(1, 1)` entry of `crbChannelMatrix`
reduces via `Matrix.inv_diagonal` to `crbMuOpt`. -/
theorem proposition1_crbMu {Ns Nr Nf : ℕ} {n₀ : ℝ} {β : ℂ}
    (θ : Fin Nf → Fin Nr → ℂ) (μI2U μB2IA : ℝ) {s sdot : ℝ → ℂ}
    (hn₀ : 0 < n₀) (hβ : β ≠ 0) (hNs : 1 < Ns) (hNr : 0 < Nr) (hNf : 0 < Nf)
    (hEs : 0 < signalEnergy s) (hW : 0 < signalBandwidthSq s sdot)
    (hθ : ∀ n : Fin Nf, θ n = optimalIrsPhases Nr μI2U μB2IA)
    (hcross : signalCrossCorr s sdot = 0) :
    crbChannelMatrix (fun n ↦ frameChannelFisher Ns Nr n₀ β (θ n) μI2U μB2IA s sdot) 1 1 =
      crbMuOpt n₀ β Ns Nr Nf (signalEnergy s) := by
  have hv := optimal_diag_ne_zero (s := s) (sdot := sdot) hn₀ hβ hNs hNr hNf hEs hW
  rw [crbChannelMatrix_def, sum_frameChannelFisher_optimalIrsPhases Ns Nr Nf n₀ β θ μI2U μB2IA
    hθ hcross, inv_diagonal_apply hv 1, Matrix.cons_val_one, Matrix.cons_val_zero, crbMuOpt_def]
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hNs' : (1 : ℝ) < Ns := Nat.one_lt_cast.mpr hNs
  have hsub : (Ns : ℝ) - 1 ≠ 0 := by linarith
  have hNr' : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hNf' : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  have hpi := Real.pi_pos
  field_simp [hsub]

end Proposition1

/-! ### 2. Section II.D Optimal Resource Allocation (`N_s + N_r = N`) -/

section OptimalAllocation

/-- ToA CRB denominator factor `(N - Nr) * Nr^2` under `Ns + Nr = N` (Section II.D, line 268). -/
def toaBudgetObj (N Nr : ℝ) : ℝ := (N - Nr) * Nr ^ 2
theorem toaBudgetObj_def (N Nr : ℝ) : toaBudgetObj N Nr = (N - Nr) * Nr ^ 2 := rfl

private lemma toaBudgetObj_gap (N Nr : ℝ) :
    toaBudgetObj N (2 * N / 3) - toaBudgetObj N Nr = (3 * Nr - 2 * N) ^ 2 * (3 * Nr + N) / 27 := by
  rw [toaBudgetObj_def, toaBudgetObj_def]; ring

/-- Global optimality of `Nr = 2 * N / 3` for maximizing `(N - Nr) * Nr^2` on `0 ≤ Nr` (`0 ≤ N`). -/
theorem toaBudgetObj_le_opt {N Nr : ℝ} (hN : 0 ≤ N) (hNr : 0 ≤ Nr) :
    toaBudgetObj N Nr ≤ toaBudgetObj N (2 * N / 3) := by
  rw [← sub_nonneg, toaBudgetObj_gap]; have hpos : 0 ≤ 3 * Nr + N := by linarith
  positivity

/-- Unique maximizer: when `0 < N` and `0 ≤ Nr`, `(N - Nr) * Nr^2` is max iff `Nr = 2 * N / 3`. -/
theorem toaBudgetObj_eq_opt_iff {N Nr : ℝ} (hN : 0 < N) (hNr : 0 ≤ Nr) :
    toaBudgetObj N Nr = toaBudgetObj N (2 * N / 3) ↔ Nr = 2 * N / 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hgap : (3 * Nr - 2 * N) ^ 2 * (3 * Nr + N) / 27 = 0 := by
    rw [← toaBudgetObj_gap, h, sub_self]
  have hmul : (3 * Nr - 2 * N) ^ 2 * (3 * Nr + N) = 0 := by linarith
  have hsq : (3 * Nr - 2 * N) ^ 2 = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (by linarith : (0 : ℝ) < 3 * Nr + N).ne'
  linarith [sq_eq_zero_iff.mp hsq]

/-- CRB-level ToA optimality under `Ns + Nr = N`: `CRB_τ(N - Nr, Nr) ≥ CRB_τ(N/3, 2N/3)`. -/
theorem crbTau_budget_ge {n₀ : ℝ} {β : ℂ} {Nf : ℕ} {WbarSq Es N Nr : ℝ}
    (hn₀ : 0 < n₀) (hβ : β ≠ 0) (hNf : 0 < Nf) (hW : 0 < WbarSq) (hEs : 0 < Es)
    (hNr : 0 < Nr) (hNrN : Nr < N) :
    n₀ / (2 * ‖β‖ ^ 2 * toaBudgetObj N (2 * N / 3) * (Nf : ℝ) * WbarSq * Es) ≤
      n₀ / (2 * ‖β‖ ^ 2 * toaBudgetObj N Nr * (Nf : ℝ) * WbarSq * Es) := by
  have hobj_pos : 0 < toaBudgetObj N Nr := by
    rw [toaBudgetObj_def]; exact mul_pos (sub_pos.mpr hNrN) (sq_pos_of_pos hNr)
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hNf' : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  have hden_pos : 0 < 2 * ‖β‖ ^ 2 * toaBudgetObj N Nr * (Nf : ℝ) * WbarSq * Es := by positivity
  have hle := toaBudgetObj_le_opt (hNr.trans hNrN).le hNr.le
  refine div_le_div_of_nonneg_left hn₀.le hden_pos ?_; gcongr

/-- DoA CRB denominator factor `((N - Nr)^3 - (N - Nr)) * Nr^2` under `Ns + Nr = N`. -/
def doaBudgetObj (N Nr : ℝ) : ℝ := ((N - Nr) ^ 3 - (N - Nr)) * Nr ^ 2
theorem doaBudgetObj_def (N Nr : ℝ) : doaBudgetObj N Nr = ((N - Nr) ^ 3 - (N - Nr)) * Nr ^ 2 := rfl

/-- First-order optimality cubic `5 r^3 - 12 N r^2 + (9 N^2 - 3) r - (2 N^3 - 2 N)`. -/
def doaCubic (N r : ℝ) : ℝ :=
  5 * r ^ 3 - 12 * N * r ^ 2 + (9 * N ^ 2 - 3) * r - (2 * N ^ 3 - 2 * N)
theorem doaCubic_def (N r : ℝ) :
    doaCubic N r = 5 * r ^ 3 - 12 * N * r ^ 2 + (9 * N ^ 2 - 3) * r - (2 * N ^ 3 - 2 * N) := rfl

/-- Exact derivative `d/dr doaBudgetObj N r = -r * doaCubic N r`. -/
theorem hasDerivAt_doaBudgetObj (N r : ℝ) :
    HasDerivAt (doaBudgetObj N) (-r * doaCubic N r) r := by
  rw [show doaBudgetObj N = fun x : ℝ ↦ ((N - x) ^ 3 - (N - x)) * x ^ 2 from
    funext (doaBudgetObj_def N)]
  have hs : HasDerivAt (fun x : ℝ ↦ N - x) (-1) r := (hasDerivAt_id r).const_sub N
  refine (((hs.pow 3).sub hs).mul ((hasDerivAt_id r).pow 2)).congr_deriv ?_
  rw [doaCubic_def]; norm_num; ring

/-- Depressed-cubic linear parameter `p = -(3 * N^2 + 15) / 25` after `r = t + 4 * N / 5`. -/
noncomputable def doaDepressedP (N : ℝ) : ℝ := -(3 * N ^ 2 + 15) / 25
theorem doaDepressedP_def (N : ℝ) : doaDepressedP N = -(3 * N ^ 2 + 15) / 25 := rfl

/-- Depressed-cubic constant parameter `q = 2 * (N^3 - 5 * N) / 125` after `r = t + 4 * N / 5`. -/
noncomputable def doaDepressedQ (N : ℝ) : ℝ := 2 * (N ^ 3 - 5 * N) / 125
theorem doaDepressedQ_def (N : ℝ) : doaDepressedQ N = 2 * (N ^ 3 - 5 * N) / 125 := rfl

/-- Exact Tschirnhaus reduction of `doaCubic N r` to `Real.depressedCubic`. -/
theorem doaCubic_eq_five_mul_depressedCubic (N r : ℝ) :
    doaCubic N r = 5 * Real.depressedCubic (doaDepressedP N) (doaDepressedQ N) (r - 4 * N / 5) := by
  rw [doaCubic_def, Real.depressedCubic_def, doaDepressedP_def, doaDepressedQ_def]; ring

/-- Exact Cardano radicand `q^2 / 4 + p^3 / 27 = -(N^4 + 2 N^2 + 5) / 625 < 0`. -/
theorem doaDepressedRadicand_eq (N : ℝ) :
    Real.depressedCubicRadicand (doaDepressedP N) (doaDepressedQ N) =
      -(N ^ 4 + 2 * N ^ 2 + 5) / 625 := by
  rw [Real.depressedCubicRadicand_def, doaDepressedP_def, doaDepressedQ_def]; ring

/-- The depressed cubic for DoA CRB allocation is strictly in casus irreducibilis
(`0 < depressedCubicDiscriminant`) for every `N : ℝ`. -/
theorem doaDepressedDiscriminant_pos (N : ℝ) :
    0 < Real.depressedCubicDiscriminant (doaDepressedP N) (doaDepressedQ N) := by
  have hrel :=
    Real.depressedCubicRadicand_eq_neg_discriminant_div (doaDepressedP N) (doaDepressedQ N)
  rw [doaDepressedRadicand_eq] at hrel
  have hpos : 0 < N ^ 4 + 2 * N ^ 2 + 5 := by positivity
  linarith

private lemma doaCubic_factor_of_three_roots {N r₁ r₂ r₃ : ℝ}
    (h₁ : doaCubic N r₁ = 0) (h₂ : doaCubic N r₂ = 0) (h₃ : doaCubic N r₃ = 0)
    (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) (x : ℝ) :
    doaCubic N x = 5 * (x - r₁) * (x - r₂) * (x - r₃) := by
  let q₁ : ℝ → ℝ := fun y ↦ 5 * y ^ 2 + (5 * r₁ - 12 * N) * y +
    (5 * r₁ ^ 2 - 12 * N * r₁ + (9 * N ^ 2 - 3))
  have hP_q1 : ∀ y, doaCubic N y = (y - r₁) * q₁ y := fun y ↦ by
    have hd : doaCubic N y - doaCubic N r₁ = (y - r₁) * q₁ y := by
      simp only [q₁, doaCubic_def]; ring
    rwa [h₁, sub_zero] at hd
  have hq1_r2 : q₁ r₂ = 0 :=
    (mul_eq_zero.mp ((hP_q1 r₂).symm.trans h₂)).resolve_left (sub_ne_zero.mpr h₁₂.symm)
  let q₂ : ℝ → ℝ := fun y ↦ 5 * y + (5 * r₁ + 5 * r₂ - 12 * N)
  have hq1_q2 : ∀ y, q₁ y = (y - r₂) * q₂ y := fun y ↦ by
    have hd : q₁ y - q₁ r₂ = (y - r₂) * q₂ y := by simp only [q₁, q₂]; ring
    rwa [hq1_r2, sub_zero] at hd
  have hq1_r3 : q₁ r₃ = 0 :=
    (mul_eq_zero.mp ((hP_q1 r₃).symm.trans h₃)).resolve_left (sub_ne_zero.mpr h₁₃.symm)
  have hq2_r3 : q₂ r₃ = 0 :=
    (mul_eq_zero.mp ((hq1_q2 r₃).symm.trans hq1_r3)).resolve_left (sub_ne_zero.mpr h₂₃.symm)
  have hcoeff : 5 * r₁ + 5 * r₂ - 12 * N = -5 * r₃ := by simp only [q₂] at hq2_r3; linarith
  have hq2_eq : q₂ x = 5 * (x - r₃) := by simp only [q₂, hcoeff]; ring
  rw [hP_q1 x, hq1_q2 x, hq2_eq]; ring

private lemma exists_three_doaCubic_roots {N : ℝ} (hN : 1 < N) :
    ∃ r₁ ∈ Set.Ioo 0 (N - 1), ∃ r₂ ∈ Set.Ioo (N - 1) N, ∃ r₃ ∈ Set.Ioo N (N + 1),
      doaCubic N r₁ = 0 ∧ doaCubic N r₂ = 0 ∧ doaCubic N r₃ = 0 := by
  have hcont : Continuous (doaCubic N) := by
    rw [show doaCubic N = fun r ↦ 5 * r ^ 3 - 12 * N * r ^ 2 + (9 * N ^ 2 - 3) * r -
      (2 * N ^ 3 - 2 * N) from funext (doaCubic_def N)]
    fun_prop
  have h0 : doaCubic N 0 < 0 := by
    rw [show doaCubic N 0 = -(2 * N * (N ^ 2 - 1)) by rw [doaCubic_def]; ring]
    nlinarith [show 0 < N ^ 2 - 1 by nlinarith]
  have h1 : 0 < doaCubic N (N - 1) := by
    rw [show doaCubic N (N - 1) = 2 * (N - 1) by rw [doaCubic_def]; ring]; linarith
  have h2 : doaCubic N N < 0 := by rw [show doaCubic N N = -N by rw [doaCubic_def]; ring]; linarith
  have h3 : 0 < doaCubic N (N + 1) := by
    rw [show doaCubic N (N + 1) = 2 * (N + 1) by rw [doaCubic_def]; ring]; linarith
  obtain ⟨r₁, hr₁_m, hr₁⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ N - 1)
    hcont.continuousOn ⟨h0, h1⟩
  obtain ⟨r₂, hr₂_m, hr₂⟩ := intermediate_value_Ioo' (by linarith : N - 1 ≤ N)
    hcont.continuousOn ⟨h2, h1⟩
  obtain ⟨r₃, hr₃_m, hr₃⟩ := intermediate_value_Ioo (by linarith : N ≤ N + 1)
    hcont.continuousOn ⟨h2, h3⟩
  exact ⟨r₁, hr₁_m, r₂, hr₂_m, r₃, hr₃_m, hr₁, hr₂, hr₃⟩

/-- For any `N > 1` (in particular all `N ≥ 3`), the DoA optimality cubic has a unique root
in `(0, N - 1)`. -/
theorem existsUnique_doaCubic_root_Ioo {N : ℝ} (hN : 1 < N) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 (N - 1) ∧ doaCubic N r = 0 := by
  obtain ⟨r₁, hr₁_m, r₂, hr₂_m, r₃, hr₃_m, hr₁, hr₂, hr₃⟩ := exists_three_doaCubic_roots hN
  refine ⟨r₁, ⟨hr₁_m, hr₁⟩, fun r ⟨hr_m, hr⟩ ↦ ?_⟩
  have hfac := doaCubic_factor_of_three_roots hr₁ hr₂ hr₃ (ne_of_lt (hr₁_m.2.trans hr₂_m.1))
    (ne_of_lt ((hr₁_m.2.trans hr₂_m.1).trans (hr₂_m.2.trans hr₃_m.1)))
    (ne_of_lt (hr₂_m.2.trans hr₃_m.1)) r
  rw [hr, eq_comm] at hfac
  rcases mul_eq_zero.mp hfac with h12 | hr3
  · rcases mul_eq_zero.mp h12 with h51 | hr2
    · rcases mul_eq_zero.mp h51 with h5 | hr1
      · norm_num at h5
      · exact sub_eq_zero.mp hr1
    · exfalso; have : r = r₂ := sub_eq_zero.mp hr2; linarith [hr_m.2, hr₂_m.1]
  · exfalso; have : r = r₃ := sub_eq_zero.mp hr3
    linarith [hr_m.2, hr₂_m.1, hr₂_m.2, hr₃_m.1]

/-- The unique stationary point `N_r^{opt} ∈ (0, N - 1)` minimizing `CRB(μ_I2U)` under
`N_s + N_r = N` (defined to be `0` outside `1 < N`). -/
noncomputable def optNrDoA (N : ℝ) : ℝ :=
  if h : 1 < N then Classical.choose (existsUnique_doaCubic_root_Ioo h) else 0

theorem optNrDoA_spec {N : ℝ} (hN : 1 < N) :
    optNrDoA N ∈ Set.Ioo 0 (N - 1) ∧ doaCubic N (optNrDoA N) = 0 := by
  simp only [optNrDoA, hN, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_doaCubic_root_Ioo hN)).1

theorem optNrDoA_mem_Ioo {N : ℝ} (hN : 1 < N) : optNrDoA N ∈ Set.Ioo 0 (N - 1) :=
  (optNrDoA_spec hN).1

theorem doaCubic_optNrDoA {N : ℝ} (hN : 1 < N) : doaCubic N (optNrDoA N) = 0 :=
  (optNrDoA_spec hN).2

theorem optNrDoA_eq_of_mem_Ioo {N r : ℝ} (hN : 1 < N) (hr_m : r ∈ Set.Ioo 0 (N - 1))
    (hr : doaCubic N r = 0) : r = optNrDoA N :=
  (Classical.choose_spec (existsUnique_doaCubic_root_Ioo hN)).2 r ⟨hr_m, hr⟩ |>.trans
    (by simp [optNrDoA, hN])

private lemma doaCubic_factor_opt {N : ℝ} (hN : 1 < N) :
    ∃ r₂ ∈ Set.Ioo (N - 1) N, ∃ r₃ ∈ Set.Ioo N (N + 1),
      ∀ x : ℝ, doaCubic N x = 5 * (x - optNrDoA N) * (x - r₂) * (x - r₃) := by
  obtain ⟨r₁, hr₁_m, r₂, hr₂_m, r₃, hr₃_m, hr₁, hr₂, hr₃⟩ := exists_three_doaCubic_roots hN
  have hr₁_eq := optNrDoA_eq_of_mem_Ioo hN hr₁_m hr₁
  rw [hr₁_eq] at hr₁ hr₁_m
  exact ⟨r₂, hr₂_m, r₃, hr₃_m, doaCubic_factor_of_three_roots hr₁ hr₂ hr₃
    (ne_of_lt (hr₁_m.2.trans hr₂_m.1))
    (ne_of_lt ((hr₁_m.2.trans hr₂_m.1).trans (hr₂_m.2.trans hr₃_m.1)))
    (ne_of_lt (hr₂_m.2.trans hr₃_m.1))⟩

private lemma doaCubic_neg_left {N r : ℝ} (hN : 1 < N) (hr : r < optNrDoA N) :
    doaCubic N r < 0 := by
  obtain ⟨r₂, hr₂_m, r₃, hr₃_m, hfac⟩ := doaCubic_factor_opt hN
  have hopt := optNrDoA_mem_Ioo hN
  rw [hfac r]
  have hpos : 0 < (r - r₂) * (r - r₃) := mul_pos_of_neg_of_neg
    (sub_neg.mpr (hr.trans (hopt.2.trans hr₂_m.1)))
    (sub_neg.mpr (hr.trans ((hopt.2.trans hr₂_m.1).trans (hr₂_m.2.trans hr₃_m.1))))
  nlinarith [sub_neg.mpr hr]

private lemma doaCubic_pos_right {N r : ℝ} (hN : 1 < N) (hr : optNrDoA N < r) (hrN : r ≤ N - 1) :
    0 < doaCubic N r := by
  obtain ⟨r₂, hr₂_m, r₃, hr₃_m, hfac⟩ := doaCubic_factor_opt hN
  rw [hfac r]
  have hpos : 0 < (r - r₂) * (r - r₃) := mul_pos_of_neg_of_neg
    (sub_neg.mpr (lt_of_le_of_lt hrN hr₂_m.1))
    (sub_neg.mpr (lt_of_le_of_lt hrN (hr₂_m.1.trans (hr₂_m.2.trans hr₃_m.1))))
  nlinarith [sub_pos.mpr hr]

private lemma continuousOn_doaBudgetObj (N : ℝ) (s : Set ℝ) :
    ContinuousOn (doaBudgetObj N) s := by
  rw [show doaBudgetObj N = fun x : ℝ ↦ ((N - x) ^ 3 - (N - x)) * x ^ 2 from
    funext (doaBudgetObj_def N)]
  fun_prop

/-- `doaBudgetObj N` is strictly increasing on `[0, optNrDoA N]` for `1 < N`. -/
theorem strictMonoOn_doaBudgetObj_left {N : ℝ} (hN : 1 < N) :
    StrictMonoOn (doaBudgetObj N) (Set.Icc 0 (optNrDoA N)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (continuousOn_doaBudgetObj N _)
    (fun r _ ↦ (hasDerivAt_doaBudgetObj N r).hasDerivWithinAt) fun r hr ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hr
  nlinarith [hr.1, doaCubic_neg_left hN hr.2]

/-- `doaBudgetObj N` is strictly decreasing on `[optNrDoA N, N - 1]` for `1 < N`. -/
theorem strictAntiOn_doaBudgetObj_right {N : ℝ} (hN : 1 < N) :
    StrictAntiOn (doaBudgetObj N) (Set.Icc (optNrDoA N) (N - 1)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (continuousOn_doaBudgetObj N _)
    (fun r _ ↦ (hasDerivAt_doaBudgetObj N r).hasDerivWithinAt) fun r hr ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hr
  nlinarith [(optNrDoA_mem_Ioo hN).1.trans hr.1, doaCubic_pos_right hN hr.1 hr.2.le]

/-- Strict global optimality of `optNrDoA N` for maximizing `((N - Nr)^3 - (N - Nr)) * Nr^2`
over `[0, N - 1]` for any `N > 1` (in particular `N ≥ 3`). -/
theorem doaBudgetObj_lt_opt {N r : ℝ} (hN : 1 < N) (hr : r ∈ Set.Icc 0 (N - 1))
    (hne : r ≠ optNrDoA N) : doaBudgetObj N r < doaBudgetObj N (optNrDoA N) := by
  have hopt := optNrDoA_mem_Ioo hN
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_doaBudgetObj_left hN ⟨hr.1, hlt.le⟩ ⟨hopt.1.le, le_rfl⟩ hlt
  · exact strictAntiOn_doaBudgetObj_right hN ⟨le_rfl, hopt.2.le⟩ ⟨hgt.le, hr.2⟩ hgt

/-- Global optimality of `optNrDoA N` for `doaBudgetObj N` on `[0, N - 1]` (`1 < N`). -/
theorem doaBudgetObj_le_opt {N r : ℝ} (hN : 1 < N) (hr : r ∈ Set.Icc 0 (N - 1)) :
    doaBudgetObj N r ≤ doaBudgetObj N (optNrDoA N) := by
  rcases eq_or_ne r (optNrDoA N) with rfl | hne
  · exact le_rfl
  · exact (doaBudgetObj_lt_opt hN hr hne).le

/-- CRB-level DoA optimality under `Ns + Nr = N`: for any `0 < Nr < N - 1` (with `N > 1`),
`CRB_μ(N - Nr, Nr) ≥ CRB_μ(N - optNrDoA N, optNrDoA N)`. -/
theorem crbMu_budget_ge {n₀ : ℝ} {β : ℂ} {Nf : ℕ} {Es N Nr : ℝ}
    (hn₀ : 0 < n₀) (hβ : β ≠ 0) (hNf : 0 < Nf) (hEs : 0 < Es)
    (hN : 1 < N) (hNr0 : 0 < Nr) (hNr1 : Nr < N - 1) :
    6 * n₀ / (Real.pi ^ 2 * doaBudgetObj N (optNrDoA N) * (Nf : ℝ) * ‖β‖ ^ 2 * Es) ≤
      6 * n₀ / (Real.pi ^ 2 * doaBudgetObj N Nr * (Nf : ℝ) * ‖β‖ ^ 2 * Es) := by
  have hobj_pos : 0 < doaBudgetObj N Nr := by
    rw [doaBudgetObj_def]; have hs : 1 < N - Nr := by linarith
    have hsq : 1 < (N - Nr) ^ 2 := by nlinarith
    exact mul_pos (by nlinarith) (sq_pos_of_pos hNr0)
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hNf' : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  have hpi := Real.pi_pos
  have hden_pos : 0 < Real.pi ^ 2 * doaBudgetObj N Nr * (Nf : ℝ) * ‖β‖ ^ 2 * Es := by positivity
  have hle := doaBudgetObj_le_opt hN ⟨hNr0.le, hNr1.le⟩
  refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_; gcongr

/-- Literal printed closed-form formula for `N_r^{opt}` in Section II.D (line 268), using
`Real.signedCbrt` for real cube roots. -/
noncomputable def paperOptNrDoA (N : ℝ) : ℝ :=
  Real.signedCbrt ((N ^ 3 - 5 * N) / 125 + Real.sqrt (N ^ 4 - 2 * N ^ 2 - 5) / 25) +
    Real.signedCbrt ((N ^ 3 - 5 * N) / 125 - Real.sqrt (N ^ 4 - 2 * N ^ 2 - 5) / 25)
theorem paperOptNrDoA_def (N : ℝ) : paperOptNrDoA N =
    Real.signedCbrt ((N ^ 3 - 5 * N) / 125 + Real.sqrt (N ^ 4 - 2 * N ^ 2 - 5) / 25) +
      Real.signedCbrt ((N ^ 3 - 5 * N) / 125 - Real.sqrt (N ^ 4 - 2 * N ^ 2 - 5) / 25) := rfl

/-- At `N = 3`, the printed `paperOptNrDoA 3` fails to solve the DoA optimality cubic
`doaCubic 3 r = 0`, lying strictly below `4 / 5` while `optNrDoA 3 > 0`. -/
theorem paperOptNrDoA_three_ne_opt :
    paperOptNrDoA 3 < 4 / 5 ∧ doaCubic 3 (paperOptNrDoA 3) ≤ -1 ∧
      paperOptNrDoA 3 ≠ optNrDoA 3 := by
  have hrad : (3 ^ 4 - 2 * 3 ^ 2 - 5 : ℝ) = 58 := by norm_num
  have hsqrt_lt : Real.sqrt 58 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt : 7 < Real.sqrt 58 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hplus_lt : Real.signedCbrt ((3 ^ 3 - 5 * 3) / 125 + Real.sqrt 58 / 25) < 4 / 5 := by
    rw [← Real.signedCbrt_cube (4 / 5), Real.signedCbrt_lt_signedCbrt_iff]; linarith
  have hminus_neg : Real.signedCbrt ((3 ^ 3 - 5 * 3) / 125 - Real.sqrt 58 / 25) < 0 := by
    rw [Real.signedCbrt_neg_iff]; linarith
  have hlt : paperOptNrDoA 3 < 4 / 5 := by rw [paperOptNrDoA_def, hrad]; linarith
  have hcub : doaCubic 3 (paperOptNrDoA 3) ≤ -1 := by
    have hid : ∀ r : ℝ, doaCubic 3 r = -1 - (1 - r) * (5 * (r - 31 / 10) ^ 2 - 21 / 20) :=
      fun r ↦ by rw [doaCubic_def]; ring
    rw [hid (paperOptNrDoA 3)]
    have h1 : 0 < 1 - paperOptNrDoA 3 := by linarith
    have hsq : (23 / 10 : ℝ) ^ 2 ≤ (paperOptNrDoA 3 - 31 / 10) ^ 2 := by nlinarith
    have h2 : 21 / 20 ≤ 5 * (paperOptNrDoA 3 - 31 / 10) ^ 2 := by nlinarith
    nlinarith
  have hne : paperOptNrDoA 3 ≠ optNrDoA 3 := fun heq ↦ by
    have h0 := doaCubic_optNrDoA (show (1 : ℝ) < 3 by norm_num)
    rw [← heq] at h0; linarith
  exact ⟨hlt, hcub, hne⟩

end OptimalAllocation

end Papers.arxiv_2307_09232
