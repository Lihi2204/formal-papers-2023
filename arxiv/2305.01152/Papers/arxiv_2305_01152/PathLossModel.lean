module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaedon Park, Hong-Bae Jeon, Jungho Cho,
   Chan-Byoung Chae, "Measurement-based Close-in Path Loss Modeling with Diffraction for Rural
   Long-distance Communications", arXiv:2305.01152 (v1), https://arxiv.org/abs/2305.01152.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01152.Defs

/-!
# Close-In Path Loss Model with Diffraction

This module formalizes Section II of Park, Jeon, Cho, and Chae (`arXiv:2305.01152v1`) on
close-in (CI) free-space reference path loss models with and without diffraction for rural
macrocell (RMa) propagation via direct recalls from
`PaperLib.InformationTheory.RadioPropagation.CloseInLoss` (`RadioPropagation`), proved under
standard Lean axioms.

## Main declarations

* `fspl_eq_fsplDB`, `ciPathLossGeneral_eq_radioPropagation`, `ciPathLoss_eq_radioPropagation`,
  `ciPathLossDiff_eq_radioPropagation`: canonical bridges between the CI path loss models
  and `RadioPropagation.fsplDB`, `RadioPropagation.amplitudeToDecibel`, and
  `RadioPropagation.toDecibel`.
* `ciPathLossGeneral_at_ref`, `ciPathLossGeneralDiff_at_ref`, `ciPathLossGeneral_freeSpace_eq`,
  `ciPathLossGeneral_ghz_eq`, `ciPathLossGeneralDiff_ghz_eq`: reference-distance reductions,
  free-space (`nCI = 2`) specialization, and `1` m GHz frequency decompositions.
* `fspl_one_ghz_bounds`, `fspl_one_ghz_tight_bounds`, `fspl_one_ghz_approx_nominal`,
  `fspl_one_ghz_approx_exact`, `ciPathLossGeneral_ghz_approx_ciPathLoss`,
  `ciPathLossGeneralDiff_ghz_approx_ciPathLossDiff`: rigorous interval enclosures for the `1` GHz,
  `1` m free-space reference path loss and the `32.4` dB approximation error (`0.04` to `0.05` dB).
* `ciPathLoss_at_one_meter`, `ciPathLossDiff_at_one_meter`, `ciPathLossDiff_zero_alpha`,
  `ciPathLossDiff_zero_phi`, `ciPathLossDiff_unit_alpha`, `ciPathLoss_sub_at_one_meter`,
  `ciPathLossDiff_sub_at_one_meter`, `ciPathLoss_freq_diff`, `ciPathLossDiff_freq_diff`,
  `ciPathLoss_excess_indep_freq`, `ciPathLossDiff_excess_indep_freq`,
  `ciPathLoss_strictMono_dist`, `ciPathLossDiff_strictMono_dist`,
  `ciPathLossDiff_strictMono_phi`: structural identities, excess path loss cancellation beyond
  `1` m, cross-frequency invariance, and strict monotonicity.
* `ciPathLossGeneralLaw_eq_map`, `integral_ciPathLossGeneralLaw`,
  `variance_ciPathLossGeneralLaw`, `ciPathLossLaw_eq_map`, `integral_ciPathLossLaw`,
  `variance_ciPathLossLaw`, `ciPathLossDiffLaw_eq_map`, `integral_ciPathLossDiffLaw`,
  `variance_ciPathLossDiffLaw`: Gaussian shadow-fading pushforward laws, expectations, and
  variances for all three CI path loss models.

## Source correspondence

Formalizes Section II of Park, Jeon, Cho, and Chae (`arXiv:2305.01152v1`):

* `\label{eq:eq_CIpathlossOrig}`: `ciPathLossGeneral_eq_radioPropagation`,
  `ciPathLossGeneral_at_ref`, `ciPathLossGeneral_freeSpace_eq`, `ciPathLossGeneral_ghz_eq`,
  `ciPathLossGeneralLaw_eq_map`, `integral_ciPathLossGeneralLaw`, `variance_ciPathLossGeneralLaw`.
* `\label{eq:eq_FSPLd0}`: `fspl_eq_fsplDB`, `fspl_one_ghz_bounds`, `fspl_one_ghz_tight_bounds`,
  `fspl_one_ghz_approx_nominal`, `fspl_one_ghz_approx_exact`.
* `\label{eq:eq_CIpathloss}`: `ciPathLoss_eq_radioPropagation`,
  `ciPathLossGeneral_ghz_approx_ciPathLoss`, `ciPathLoss_at_one_meter`,
  `ciPathLoss_sub_at_one_meter`, `ciPathLoss_freq_diff`, `ciPathLoss_excess_indep_freq`,
  `ciPathLoss_strictMono_dist`, `ciPathLossLaw_eq_map`, `integral_ciPathLossLaw`,
  `variance_ciPathLossLaw`.
* `\label{eq:eq_CIpathlossDiff}`: `ciPathLossDiff_eq_radioPropagation`,
  `ciPathLossGeneralDiff_at_ref`, `ciPathLossGeneralDiff_ghz_eq`,
  `ciPathLossGeneralDiff_ghz_approx_ciPathLossDiff`, `ciPathLossDiff_at_one_meter`,
  `ciPathLossDiff_zero_alpha`, `ciPathLossDiff_zero_phi`, `ciPathLossDiff_unit_alpha`,
  `ciPathLossDiff_sub_at_one_meter`, `ciPathLossDiff_freq_diff`,
  `ciPathLossDiff_excess_indep_freq`, `ciPathLossDiff_strictMono_dist`,
  `ciPathLossDiff_strictMono_phi`, `ciPathLossDiffLaw_eq_map`, `integral_ciPathLossDiffLaw`,
  `variance_ciPathLossDiffLaw`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01152

open PaperLib

/-- `fspl f d₀ c` coincides with `RadioPropagation.fsplDB c d₀ f`. -/
theorem fspl_eq_fsplDB (f d₀ c : ℝ) :
    fspl f d₀ c = RadioPropagation.fsplDB c d₀ f :=
  rfl

/-- Expansion of `ciPathLossGeneral` in terms of `RadioPropagation.fsplDB` and
`RadioPropagation.toDecibel`. -/
theorem ciPathLossGeneral_eq_radioPropagation (f d₀ d c nCI χ : ℝ) :
    ciPathLossGeneral f d₀ d c nCI χ =
      RadioPropagation.fsplDB c d₀ f + nCI * RadioPropagation.toDecibel (d / d₀) + χ :=
  RadioPropagation.ciPathLossGeneralDB_apply f d₀ d c nCI χ

/-- Expansion of `ciPathLoss` in terms of `ciBaselineConst`,
`RadioPropagation.amplitudeToDecibel`, and `RadioPropagation.toDecibel`. -/
theorem ciPathLoss_eq_radioPropagation (fc d nCI χ : ℝ) :
    ciPathLoss fc d nCI χ =
      ciBaselineConst + RadioPropagation.amplitudeToDecibel fc +
        nCI * RadioPropagation.toDecibel d + χ := by
  rw [ciPathLoss_def, ciBaseIntercept_def]

/-- Expansion of `ciPathLossDiff` in terms of `ciBaselineConst`,
`RadioPropagation.amplitudeToDecibel`, and `RadioPropagation.toDecibel`. -/
theorem ciPathLossDiff_eq_radioPropagation (fc d nCI α φ χ : ℝ) :
    ciPathLossDiff fc d nCI α φ χ =
      ciBaselineConst + RadioPropagation.amplitudeToDecibel fc +
        nCI * RadioPropagation.toDecibel d + α * φ + χ := by
  rw [ciPathLossDiff_def, ciBaseIntercept_def]

/-- At the nonzero close-in reference distance `d = d₀`, the distance-dependent term vanishes and
the general close-in path loss reduces to the reference free-space path loss plus shadow fading. -/
theorem ciPathLossGeneral_at_ref {f d₀ c nCI χ : ℝ} (hd₀ : d₀ ≠ 0) :
    ciPathLossGeneral f d₀ d₀ c nCI χ = fspl f d₀ c + χ :=
  RadioPropagation.ciPathLossGeneralDB_at_ref hd₀

/-- At the nonzero close-in reference distance `d = d₀`, the distance-dependent term in
`ciPathLossGeneralDiff` vanishes, leaving the reference free-space path loss plus diffraction and
shadow fading. -/
theorem ciPathLossGeneralDiff_at_ref {f d₀ c nCI α φ χ : ℝ} (hd₀ : d₀ ≠ 0) :
    ciPathLossGeneralDiff f d₀ d₀ c nCI α φ χ = fspl f d₀ c + α * φ + χ :=
  RadioPropagation.ciPathLossGeneralDiffDB_at_ref hd₀

/-- When the path loss exponent takes the free-space value `nCI = 2` and shadow fading `χ = 0`,
the general close-in path loss reduces to the free-space path loss `fspl f d c` at distance `d`. -/
theorem ciPathLossGeneral_freeSpace_eq {f d₀ d c : ℝ}
    (hf : 0 < f) (hd₀ : 0 < d₀) (hd : 0 < d) (hc : 0 < c) :
    ciPathLossGeneral f d₀ d c 2 0 = fspl f d c :=
  RadioPropagation.ciPathLossGeneralDB_freeSpace hf hd₀ hd hc

/-- Specialization of `ciPathLossGeneral` to a `1` m reference distance and carrier frequency
`10 ^ 9 * fc` Hz (where `fc > 0` is in GHz), separating the `1` GHz free-space reference loss
from the `20 * log₁₀(fc)` frequency offset. -/
theorem ciPathLossGeneral_ghz_eq {fc d c nCI χ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) :
    ciPathLossGeneral (10 ^ 9 * fc) 1 d c nCI χ =
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) + 20 * Real.logb 10 fc +
        nCI * 10 * Real.logb 10 d + χ := by
  have h : RadioPropagation.ciPathLossGeneralDB (10 ^ 9 * fc) 1 d c nCI χ =
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) + 20 * Real.logb 10 fc +
        nCI * 10 * Real.logb 10 d + χ := by
    simpa only [RadioPropagation.fsplDB_def, RadioPropagation.amplitudeToDecibel_def,
      RadioPropagation.toDecibel_def, mul_one, mul_assoc] using
      RadioPropagation.ciPathLossGeneralDB_ghz (d := d) (nCI := nCI) (χ := χ) hfc hc
  exact h

/-- Specialization of `ciPathLossGeneralDiff` to a `1` m reference distance and carrier frequency
`10 ^ 9 * fc` Hz (where `fc > 0` is in GHz), separating the `1` GHz free-space reference loss
from the `20 * log₁₀(fc)` frequency offset. -/
theorem ciPathLossGeneralDiff_ghz_eq {fc d c nCI α φ χ : ℝ}
    (hfc : 0 < fc) (hc : 0 < c) :
    ciPathLossGeneralDiff (10 ^ 9 * fc) 1 d c nCI α φ χ =
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) + 20 * Real.logb 10 fc +
        nCI * 10 * Real.logb 10 d + α * φ + χ := by
  have h : RadioPropagation.ciPathLossGeneralDiffDB (10 ^ 9 * fc) 1 d c nCI α φ χ =
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) + 20 * Real.logb 10 fc +
        nCI * 10 * Real.logb 10 d + α * φ + χ := by
    simpa only [RadioPropagation.fsplDB_def, RadioPropagation.amplitudeToDecibel_def,
      RadioPropagation.toDecibel_def, mul_one, mul_assoc] using
      RadioPropagation.ciPathLossGeneralDiffDB_ghz
        (d := d) (nCI := nCI) (α := α) (φ := φ) (χ := χ) hfc hc
  exact h

/-- Rigorous enclosure for the `1` GHz, `1` m free-space path loss: for any speed of light `c`
between `299792458` m/s and `300000000` m/s, `20 * log₁₀(4 * π * 10 ^ 9 / c)` lies strictly
between `ciBaselineConst` (`32.4`) and `32.45`, within `1 / 20` dB of `ciBaselineConst`. -/
theorem fspl_one_ghz_bounds {c : ℝ} (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    ciBaselineConst < 20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) ∧
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) < 32.45 ∧
      |20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) - ciBaselineConst| < 1 / 20 := by
  have h := RadioPropagation.fsplOneGHz_bounds hc₁ hc₂
  rwa [RadioPropagation.fsplDB_def, RadioPropagation.amplitudeToDecibel_def, mul_one] at h

/-- Tight enclosure for `fspl (10 ^ 9) 1 c`: for any speed of light `c` between `299792458` m/s
and `300000000` m/s, `fspl (10 ^ 9) 1 c` lies strictly between `32.44` and `32.45` dB, and is
strictly closer to `ciBaselineConst` (`32.4`) than to `32.5`. -/
theorem fspl_one_ghz_tight_bounds {c : ℝ} (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (32.44 : ℝ) < fspl (10 ^ 9) 1 c ∧
      fspl (10 ^ 9) 1 c < 32.45 ∧
      |fspl (10 ^ 9) 1 c - ciBaselineConst| < |fspl (10 ^ 9) 1 c - 32.5| :=
  RadioPropagation.fsplOneGHz_tight_bounds hc₁ hc₂

/-- Specialization of `fspl_one_ghz_bounds` to the nominal speed of light `300000000` m/s. -/
theorem fspl_one_ghz_approx_nominal :
    ciBaselineConst < 20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / 300000000) ∧
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / 300000000) < 32.45 ∧
      |20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / 300000000) - ciBaselineConst| < 1 / 20 := by
  have h := RadioPropagation.fsplOneGHz_approx_nominal
  rwa [RadioPropagation.fsplDB_def, RadioPropagation.amplitudeToDecibel_def, mul_one] at h

/-- Specialization of `fspl_one_ghz_bounds` to the exact speed of light `299792458` m/s. -/
theorem fspl_one_ghz_approx_exact :
    ciBaselineConst < 20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / 299792458) ∧
      20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / 299792458) < 32.45 ∧
      |20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / 299792458) - ciBaselineConst| < 1 / 20 := by
  have h := RadioPropagation.fsplOneGHz_approx_exact
  rwa [RadioPropagation.fsplDB_def, RadioPropagation.amplitudeToDecibel_def, mul_one] at h

/-- Difference between the exact `1` m general close-in path loss at `10 ^ 9 * fc` Hz and the
`32.4` dB close-in approximation `ciPathLoss` lies strictly between `0.04` and `0.05` dB. -/
theorem ciPathLossGeneral_ghz_approx_ciPathLoss {fc d c nCI χ : ℝ}
    (hfc : 0 < fc) (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (0.04 : ℝ) < ciPathLossGeneral (10 ^ 9 * fc) 1 d c nCI χ - ciPathLoss fc d nCI χ ∧
      ciPathLossGeneral (10 ^ 9 * fc) 1 d c nCI χ - ciPathLoss fc d nCI χ < 0.05 :=
  RadioPropagation.ciPathLossGeneralDB_ghz_sub_ciPathLossDB_bounds hfc hc₁ hc₂

/-- Difference between the exact `1` m general close-in diffraction path loss at `10 ^ 9 * fc` Hz
and the `32.4` dB close-in diffraction approximation `ciPathLossDiff` lies strictly between
`0.04` and `0.05` dB. -/
theorem ciPathLossGeneralDiff_ghz_approx_ciPathLossDiff {fc d c nCI α φ χ : ℝ}
    (hfc : 0 < fc) (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (0.04 : ℝ) < ciPathLossGeneralDiff (10 ^ 9 * fc) 1 d c nCI α φ χ -
        ciPathLossDiff fc d nCI α φ χ ∧
      ciPathLossGeneralDiff (10 ^ 9 * fc) 1 d c nCI α φ χ -
        ciPathLossDiff fc d nCI α φ χ < 0.05 :=
  RadioPropagation.ciPathLossGeneralDiffDB_ghz_sub_ciPathLossDiffDB_bounds hfc hc₁ hc₂

/-- At `d = 1` m, the close-in path loss without diffraction equals the frequency-dependent
reference intercept plus shadow fading. -/
theorem ciPathLoss_at_one_meter {fc nCI χ : ℝ} :
    ciPathLoss fc 1 nCI χ = ciBaseIntercept fc + χ :=
  RadioPropagation.ciPathLossDB_at_one fc nCI χ

/-- At `d = 1` m, the close-in path loss with diffraction equals the frequency-dependent
reference intercept plus the diffraction and shadow fading terms. -/
theorem ciPathLossDiff_at_one_meter {fc nCI α φ χ : ℝ} :
    ciPathLossDiff fc 1 nCI α φ χ = ciBaseIntercept fc + α * φ + χ :=
  RadioPropagation.ciPathLossDiffDB_at_one fc nCI α φ χ

/-- Setting the diffraction dependence parameter `α = 0` reduces `ciPathLossDiff` to
`ciPathLoss`. -/
theorem ciPathLossDiff_zero_alpha {fc d nCI φ χ : ℝ} :
    ciPathLossDiff fc d nCI 0 φ χ = ciPathLoss fc d nCI χ :=
  RadioPropagation.ciPathLossDiffDB_zero_alpha fc d nCI φ χ

/-- Setting the diffraction component `φ = 0` reduces `ciPathLossDiff` to `ciPathLoss`. -/
theorem ciPathLossDiff_zero_phi {fc d nCI α χ : ℝ} :
    ciPathLossDiff fc d nCI α 0 χ = ciPathLoss fc d nCI χ :=
  RadioPropagation.ciPathLossDiffDB_zero_phi fc d nCI α χ

/-- Setting the diffraction dependence parameter `α = 1` adds the diffraction loss `φ` directly
to `ciPathLoss`. -/
theorem ciPathLossDiff_unit_alpha {fc d nCI φ χ : ℝ} :
    ciPathLossDiff fc d nCI 1 φ χ = ciPathLoss fc d nCI χ + φ :=
  RadioPropagation.ciPathLossDiffDB_unit_alpha fc d nCI φ χ

/-- Subtracting the `1` m zero-fading reference loss from `ciPathLoss` cancels the
carrier-frequency intercept `ciBaseIntercept fc`. -/
theorem ciPathLoss_sub_at_one_meter {fc d nCI χ : ℝ} :
    ciPathLoss fc d nCI χ - ciPathLoss fc 1 nCI 0 =
      nCI * 10 * Real.logb 10 d + χ := by
  have h := RadioPropagation.ciPathLossDB_sub_at_one fc d nCI χ
  rw [RadioPropagation.toDecibel_def, ← mul_assoc] at h
  exact h

/-- Subtracting the `1` m zero-diffraction, zero-fading reference loss from `ciPathLossDiff`
cancels the carrier-frequency intercept `ciBaseIntercept fc` and leaves the frequency-independent
excess path loss `excessPathLossDiff`. -/
theorem ciPathLossDiff_sub_at_one_meter {fc d nCI α φ χ : ℝ} :
    ciPathLossDiff fc d nCI α φ χ - ciPathLossDiff fc 1 nCI α 0 0 =
      excessPathLossDiff d nCI α φ χ :=
  RadioPropagation.ciPathLossDiffDB_sub_at_one fc d nCI α φ χ

/-- For fixed distance `d`, path loss exponent `nCI`, and shadow fading `χ`, the difference
between `ciPathLoss` at two positive carrier frequencies `f₁` and `f₂` depends only on
`20 * log₁₀(f₁ / f₂)`. -/
theorem ciPathLoss_freq_diff {f₁ f₂ d nCI χ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    ciPathLoss f₁ d nCI χ - ciPathLoss f₂ d nCI χ =
      20 * Real.logb 10 (f₁ / f₂) := by
  have h := RadioPropagation.ciPathLossDB_freq_shift (d := d) (nCI := nCI) (χ := χ) hf₂ hf₁
  rw [RadioPropagation.amplitudeToDecibel_def] at h
  exact h

/-- For fixed distance `d`, path loss exponent `nCI`, diffraction parameter `α`, diffraction
component `φ`, and shadow fading `χ`, the difference between `ciPathLossDiff` at two positive
carrier frequencies `f₁` and `f₂` depends only on `20 * log₁₀(f₁ / f₂)`. -/
theorem ciPathLossDiff_freq_diff {f₁ f₂ d nCI α φ χ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    ciPathLossDiff f₁ d nCI α φ χ - ciPathLossDiff f₂ d nCI α φ χ =
      20 * Real.logb 10 (f₁ / f₂) := by
  have h := RadioPropagation.ciPathLossDiffDB_freq_shift
    (d := d) (nCI := nCI) (α := α) (φ := φ) (χ := χ) hf₂ hf₁
  rw [RadioPropagation.amplitudeToDecibel_def] at h
  exact h

/-- Beyond the `1` m close-in reference distance, the excess path loss without diffraction is
independent of the carrier frequency. -/
theorem ciPathLoss_excess_indep_freq {f₁ f₂ d nCI χ : ℝ} :
    ciPathLoss f₁ d nCI χ - ciPathLoss f₁ 1 nCI 0 =
      ciPathLoss f₂ d nCI χ - ciPathLoss f₂ 1 nCI 0 :=
  RadioPropagation.ciPathLossDB_excess_indep_freq f₁ f₂ d nCI χ

/-- Beyond the `1` m close-in reference distance, the excess path loss with diffraction is
independent of the carrier frequency. -/
theorem ciPathLossDiff_excess_indep_freq {f₁ f₂ d nCI α φ χ : ℝ} :
    ciPathLossDiff f₁ d nCI α φ χ - ciPathLossDiff f₁ 1 nCI α 0 0 =
      ciPathLossDiff f₂ d nCI α φ χ - ciPathLossDiff f₂ 1 nCI α 0 0 :=
  RadioPropagation.ciPathLossDiffDB_excess_indep_freq f₁ f₂ d nCI α φ χ

/-- For positive path loss exponent `nCI > 0`, the close-in path loss without diffraction is
strictly increasing with respect to positive path distance `d`. -/
theorem ciPathLoss_strictMono_dist {fc d₁ d₂ nCI χ : ℝ}
    (hn : 0 < nCI) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    ciPathLoss fc d₁ nCI χ < ciPathLoss fc d₂ nCI χ :=
  RadioPropagation.ciPathLossDB_strictMonoOn_dist hn hd₁ (hd₁.trans hd) hd

/-- For positive path loss exponent `nCI > 0`, the close-in path loss with diffraction is strictly
increasing with respect to positive path distance `d`. -/
theorem ciPathLossDiff_strictMono_dist {fc d₁ d₂ nCI α φ χ : ℝ}
    (hn : 0 < nCI) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    ciPathLossDiff fc d₁ nCI α φ χ < ciPathLossDiff fc d₂ nCI α φ χ :=
  RadioPropagation.ciPathLossDiffDB_strictMonoOn_dist hn hd₁ (hd₁.trans hd) hd

/-- For positive diffraction dependence parameter `α > 0`, the close-in path loss with
diffraction is strictly increasing with respect to the diffraction loss `φ`. -/
theorem ciPathLossDiff_strictMono_phi {fc d nCI α φ₁ φ₂ χ : ℝ}
    (hα : 0 < α) (hφ : φ₁ < φ₂) :
    ciPathLossDiff fc d nCI α φ₁ χ < ciPathLossDiff fc d nCI α φ₂ χ :=
  RadioPropagation.ciPathLossDiffDB_strictMono_phi hα hφ

/-- If the shadow fading random variable `χ` has centered Gaussian law `N(0, σ ^ 2)` under `P`,
then the pushforward distribution of `ciPathLossGeneral f d₀ d c nCI ∘ χ` equals
`ciPathLossGeneralLaw f d₀ d c nCI σ`. -/
theorem ciPathLossGeneralLaw_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {χ : Ω → ℝ} {f d₀ d c nCI : ℝ} {σ : NNReal}
    (hχ : ProbabilityTheory.HasLaw χ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P) :
    P.map (fun ω ↦ ciPathLossGeneral f d₀ d c nCI (χ ω)) =
      ciPathLossGeneralLaw f d₀ d c nCI σ :=
  RadioPropagation.ciPathLossGeneralLaw_eq_map hχ

/-- The expected value of `ciPathLossGeneralLaw f d₀ d c nCI σ` equals the zero-fading path loss
`ciPathLossGeneral f d₀ d c nCI 0`. -/
theorem integral_ciPathLossGeneralLaw {f d₀ d c nCI : ℝ} {σ : NNReal} :
    ∫ x, x ∂ciPathLossGeneralLaw f d₀ d c nCI σ = ciPathLossGeneral f d₀ d c nCI 0 :=
  RadioPropagation.integral_id_ciPathLossGeneralLaw f d₀ d c nCI σ

/-- The variance of `ciPathLossGeneralLaw f d₀ d c nCI σ` equals `(σ : ℝ) ^ 2`. -/
theorem variance_ciPathLossGeneralLaw {f d₀ d c nCI : ℝ} {σ : NNReal} :
    ProbabilityTheory.variance id (ciPathLossGeneralLaw f d₀ d c nCI σ) = (σ : ℝ) ^ 2 :=
  RadioPropagation.variance_id_ciPathLossGeneralLaw f d₀ d c nCI σ

/-- If the shadow fading random variable `χ` has centered Gaussian law `N(0, σ ^ 2)` under `P`,
then the pushforward distribution of `ciPathLoss fc d nCI ∘ χ` equals
`ciPathLossLaw fc d nCI σ`. -/
theorem ciPathLossLaw_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {χ : Ω → ℝ} {fc d nCI : ℝ} {σ : NNReal}
    (hχ : ProbabilityTheory.HasLaw χ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P) :
    P.map (fun ω ↦ ciPathLoss fc d nCI (χ ω)) =
      ciPathLossLaw fc d nCI σ :=
  RadioPropagation.ciPathLossLaw_eq_map hχ

/-- The expected value of `ciPathLossLaw fc d nCI σ` equals the zero-fading path loss
`ciPathLoss fc d nCI 0`. -/
theorem integral_ciPathLossLaw {fc d nCI : ℝ} {σ : NNReal} :
    ∫ x, x ∂ciPathLossLaw fc d nCI σ = ciPathLoss fc d nCI 0 :=
  RadioPropagation.integral_id_ciPathLossLaw fc d nCI σ

/-- The variance of `ciPathLossLaw fc d nCI σ` equals `(σ : ℝ) ^ 2`. -/
theorem variance_ciPathLossLaw {fc d nCI : ℝ} {σ : NNReal} :
    ProbabilityTheory.variance id (ciPathLossLaw fc d nCI σ) = (σ : ℝ) ^ 2 :=
  RadioPropagation.variance_id_ciPathLossLaw fc d nCI σ

/-- If the shadow fading random variable `χ` has centered Gaussian law `N(0, σ ^ 2)` under `P`,
then the pushforward distribution of `ciPathLossDiff fc d nCI α φ ∘ χ` equals
`ciPathLossDiffLaw fc d nCI α φ σ`. -/
theorem ciPathLossDiffLaw_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {χ : Ω → ℝ} {fc d nCI α φ : ℝ} {σ : NNReal}
    (hχ : ProbabilityTheory.HasLaw χ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P) :
    P.map (fun ω ↦ ciPathLossDiff fc d nCI α φ (χ ω)) =
      ciPathLossDiffLaw fc d nCI α φ σ :=
  RadioPropagation.ciPathLossDiffLaw_eq_map hχ

/-- The expected value of `ciPathLossDiffLaw fc d nCI α φ σ` equals the zero-fading path loss
`ciPathLossDiff fc d nCI α φ 0`. -/
theorem integral_ciPathLossDiffLaw {fc d nCI α φ : ℝ} {σ : NNReal} :
    ∫ x, x ∂ciPathLossDiffLaw fc d nCI α φ σ = ciPathLossDiff fc d nCI α φ 0 :=
  RadioPropagation.integral_id_ciPathLossDiffLaw fc d nCI α φ σ

/-- The variance of `ciPathLossDiffLaw fc d nCI α φ σ` equals `(σ : ℝ) ^ 2`. -/
theorem variance_ciPathLossDiffLaw {fc d nCI α φ : ℝ} {σ : NNReal} :
    ProbabilityTheory.variance id (ciPathLossDiffLaw fc d nCI α φ σ) = (σ : ℝ) ^ 2 :=
  RadioPropagation.variance_id_ciPathLossDiffLaw fc d nCI α φ σ

end Papers.arxiv_2305_01152
