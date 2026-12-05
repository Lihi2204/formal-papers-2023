module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lambert $W$ Threshold Times and Analytic Grokking Time Asymptotics

This module formalizes the late-time threshold-crossing analysis and grokking time formulas
for single-output linear estimators trained under gradient flow, using the principal branch
`Real.lambertW` of the Lambert $W$ function.

## Main declarations

- `lambertArgTrain`, `lambertArgGen`: arguments of the Lambert $W$ function appearing in the
  late-time threshold equations $L_{\mathrm{tr}}(t^*_{\mathrm{tr}}) = \epsilon / 4$ and
  $L_{\mathrm{gen}}(t^*_{\mathrm{gen}}) = \epsilon / 4$, together with their algebraic
  simplifications `lambertArgTrain_eq`, `lambertArgGen_eq`, and
  `lambertArgGen_div_lambertArgTrain`.
- `tStarTrainApprox`, `tStarGenApprox`: exact Lambert $W$ threshold-crossing times solving
  $L_{\mathrm{tr,approx}}(t^*_{\mathrm{tr}}) = \epsilon / 4$ and
  $L_{\mathrm{gen,approx}}(t^*_{\mathrm{gen}}) = \epsilon / 4$, verified by
  `approxTrain_at_tStarTrainApprox`, `approxGen_at_tStarGenApprox`, and
  `tStarTrainApprox_lt_tStarGenApprox`.
- `grokkingTimeDiffLambert`, `grokkingTimeDiffAnalytic`, `grokkingTimeDiffCorrected`:
  Lambert $W$ grokking time difference $t^*_{\mathrm{gen}} - t^*_{\mathrm{tr}}$, its
  leading-order analytic formula, and its two-term log-corrected formula
  `grokkingTimeDiffCorrected` (`Eq. \ref{eq:t_grok_anal_corrected}`), linked by
  `grokkingTimeDiffLambert_eq`, `lambertArgGen_eq_two_mul_sub`, and
  `grokkingTimeDiffCorrected_eq_twoTerm_lambertW`, with small-threshold limits
  `tendsto_grokkingTimeDiffLambert_nhdsGT_zero`,
  `tendsto_grokkingTimeDiffLambert_sub_corrected_nhdsGT_zero`, and
  `tendsto_grokkingTimeDiffCorrected_nhdsGT_zero`, small-$\lambda$ vanishing
  `tendsto_grokkingTimeDiffAnalytic_nhdsGT_zero`, and near-interpolation divergence
  `tendsto_grokkingTimeDiffAnalytic_div_near_one`.

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.1.3 (`Grokking time`, Eqs. `\ref{eq:approx_losses}`,
  `\ref{eq:t_grok_anal}`) and Appendix B (`\label{sec:app_grokking_time_difference}`,
  Eqs. `\ref{eq:app_ltrain_aprox}`--`\ref{eq:t_grok_anal_corrected}`).

## Formalization notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2310_16441

open Filter Set
open scoped Topology

section LambertArguments

/-- Raw 7-term Lambert $W$ argument appearing in the late-time training loss threshold
equation $L_{\mathrm{tr}}(t^*_{\mathrm{tr}}) = \epsilon / 4$. -/
noncomputable def lambertArgTrain (lam eps : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ ((2 : ℝ) / 3) *
    (lam ^ ((3 : ℝ) / 2) / Real.pi + 1 / (Real.pi * lam ^ ((3 : ℝ) / 2)) -
      6 * lam / Real.pi + 15 * Real.sqrt lam / Real.pi -
      6 / (Real.pi * lam) + 15 / (Real.pi * Real.sqrt lam) - 20 / Real.pi) ^ ((1 : ℝ) / 3) /
    (3 * eps ^ ((2 : ℝ) / 3))

theorem lambertArgTrain_def (lam eps : ℝ) :
    lambertArgTrain lam eps =
      2 * (2 : ℝ) ^ ((2 : ℝ) / 3) *
        (lam ^ ((3 : ℝ) / 2) / Real.pi + 1 / (Real.pi * lam ^ ((3 : ℝ) / 2)) -
          6 * lam / Real.pi + 15 * Real.sqrt lam / Real.pi -
          6 / (Real.pi * lam) + 15 / (Real.pi * Real.sqrt lam) - 20 / Real.pi) ^ ((1 : ℝ) / 3) /
        (3 * eps ^ ((2 : ℝ) / 3)) := by
  unfold lambertArgTrain
  rfl

/-- Raw 3-term Lambert $W$ argument appearing in the late-time generalization loss threshold
equation $L_{\mathrm{gen}}(t^*_{\mathrm{gen}}) = \epsilon / 4$. -/
noncomputable def lambertArgGen (lam eps : ℝ) : ℝ :=
  (2 : ℝ) ^ ((5 : ℝ) / 3) *
    (1 / (Real.pi * lam ^ ((3 : ℝ) / 2)) + 1 / (Real.pi * Real.sqrt lam) -
      2 / (Real.pi * lam)) ^ ((1 : ℝ) / 3) /
    (3 * eps ^ ((2 : ℝ) / 3))

theorem lambertArgGen_def (lam eps : ℝ) :
    lambertArgGen lam eps =
      (2 : ℝ) ^ ((5 : ℝ) / 3) *
        (1 / (Real.pi * lam ^ ((3 : ℝ) / 2)) + 1 / (Real.pi * Real.sqrt lam) -
          2 / (Real.pi * lam)) ^ ((1 : ℝ) / 3) /
        (3 * eps ^ ((2 : ℝ) / 3)) := by
  unfold lambertArgGen
  rfl

private lemma sqrt_lt_one_of_lt_one {lam : ℝ} (hlam1 : lam < 1) : Real.sqrt lam < 1 := by
  by_cases h0 : 0 ≤ lam
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h0 hlam1
  · push Not at h0
    rw [Real.sqrt_eq_zero_of_nonpos h0.le]
    exact zero_lt_one

private lemma rpow_three_halves_eq_sqrt_pow_three {lam : ℝ} (hlam0 : 0 < lam) :
    lam ^ ((3 : ℝ) / 2) = Real.sqrt lam ^ 3 := by
  have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  calc lam ^ ((3 : ℝ) / 2)
      = (Real.sqrt lam ^ 2) ^ ((3 : ℝ) / 2) := by rw [hsq]
    _ = (Real.sqrt lam ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by norm_cast
    _ = Real.sqrt lam ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := (Real.rpow_mul hs0 _ _).symm
    _ = Real.sqrt lam ^ (3 : ℝ) := by norm_num
    _ = Real.sqrt lam ^ 3 := Real.rpow_natCast (Real.sqrt lam) 3

/-- Exact algebraic simplification of `lambertArgTrain` for $0 < \lambda < 1$, factoring the
7-term Laurent polynomial in $\sqrt{\lambda}$ as $(1 - \sqrt{\lambda})^6 / (\pi \lambda^{3/2})$. -/
theorem lambertArgTrain_eq {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    lambertArgTrain lam eps =
      2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ 2 /
        (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have h32 : lam ^ ((3 : ℝ) / 2) = Real.sqrt lam ^ 3 := rpow_three_halves_eq_sqrt_pow_three hlam0
  have hpoly :
      lam ^ ((3 : ℝ) / 2) / Real.pi + 1 / (Real.pi * lam ^ ((3 : ℝ) / 2)) -
        6 * lam / Real.pi + 15 * Real.sqrt lam / Real.pi -
        6 / (Real.pi * lam) + 15 / (Real.pi * Real.sqrt lam) - 20 / Real.pi =
      (1 - Real.sqrt lam) ^ 6 / (Real.pi * Real.sqrt lam ^ 3) := by
    set s := Real.sqrt lam
    have hlam_eq : lam = s ^ 2 := hsq.symm
    rw [h32, hlam_eq]
    field_simp [Real.pi_ne_zero, hs0.ne']
    ring
  have hcbrt :
      ((1 - Real.sqrt lam) ^ 6 / (Real.pi * Real.sqrt lam ^ 3)) ^ ((1 : ℝ) / 3) =
      (1 - Real.sqrt lam) ^ 2 / (Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam) := by
    have hnum : ((1 - Real.sqrt lam) ^ 6) ^ ((1 : ℝ) / 3) = (1 - Real.sqrt lam) ^ 2 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hu0.le]
      norm_num
    have hden : (Real.sqrt lam ^ 3) ^ ((1 : ℝ) / 3) = Real.sqrt lam := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hs0.le]
      norm_num
    rw [Real.div_rpow (pow_nonneg hu0.le 6) (by positivity),
      Real.mul_rpow Real.pi_pos.le (pow_nonneg hs0.le 3), hnum, hden]
  rw [lambertArgTrain_def, hpoly, hcbrt]
  ring

/-- Exact algebraic simplification of `lambertArgGen` for $0 < \lambda < 1$, factoring the
3-term Laurent polynomial in $\sqrt{\lambda}$ as $(1 - \sqrt{\lambda})^2 / (\pi \lambda^{3/2})$. -/
theorem lambertArgGen_eq {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    lambertArgGen lam eps =
      (2 : ℝ) ^ ((5 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) /
        (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have h32 : lam ^ ((3 : ℝ) / 2) = Real.sqrt lam ^ 3 := rpow_three_halves_eq_sqrt_pow_three hlam0
  have hpoly :
      1 / (Real.pi * lam ^ ((3 : ℝ) / 2)) + 1 / (Real.pi * Real.sqrt lam) -
        2 / (Real.pi * lam) =
      (1 - Real.sqrt lam) ^ 2 / (Real.pi * Real.sqrt lam ^ 3) := by
    set s := Real.sqrt lam
    have hlam_eq : lam = s ^ 2 := hsq.symm
    rw [h32, hlam_eq]
    field_simp [Real.pi_ne_zero, hs0.ne']
    ring
  have hcbrt :
      ((1 - Real.sqrt lam) ^ 2 / (Real.pi * Real.sqrt lam ^ 3)) ^ ((1 : ℝ) / 3) =
      (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) / (Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam) := by
    have hnum :
        ((1 - Real.sqrt lam) ^ 2) ^ ((1 : ℝ) / 3) = (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu0.le]
      norm_num
    have hden : (Real.sqrt lam ^ 3) ^ ((1 : ℝ) / 3) = Real.sqrt lam := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hs0.le]
      norm_num
    rw [Real.div_rpow (pow_nonneg hu0.le 2) (by positivity),
      Real.mul_rpow Real.pi_pos.le (pow_nonneg hs0.le 3), hnum, hden]
  rw [lambertArgGen_def, hpoly, hcbrt]
  ring

/-- Positivity of `lambertArgTrain` for $0 < \lambda < 1$ and $\epsilon > 0$. -/
theorem lambertArgTrain_pos {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    0 < lambertArgTrain lam eps := by
  rw [lambertArgTrain_eq hlam0 hlam1]
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  positivity

/-- Positivity of `lambertArgGen` for $0 < \lambda < 1$ and $\epsilon > 0$. -/
theorem lambertArgGen_pos {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    0 < lambertArgGen lam eps := by
  rw [lambertArgGen_eq hlam0 hlam1]
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  positivity

/-- Exact ratio identity `lambertArgGen lam eps / lambertArgTrain lam eps = (1 - √lam) ^ (-4/3)`
for $0 < \lambda < 1$ and $\epsilon > 0$. -/
theorem lambertArgGen_div_lambertArgTrain {lam eps : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    lambertArgGen lam eps / lambertArgTrain lam eps =
      (1 - Real.sqrt lam) ^ (-((4 : ℝ) / 3)) := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have htwo : (2 : ℝ) ^ ((5 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hexp : (5 : ℝ) / 3 = 1 + (2 : ℝ) / 3 := by norm_num
    rw [hexp, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hpi_ne : Real.pi ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have heps_ne : eps ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
  have h2_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [lambertArgGen_eq hlam0 hlam1, lambertArgTrain_eq hlam0 hlam1, htwo]
  have hcancel :
      (2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) /
        (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3))) /
      (2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ 2 /
        (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3))) =
      (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) / (1 - Real.sqrt lam) ^ 2 := by
    field_simp [h2_ne, hpi_ne, hs0.ne', heps_ne, hu0.ne']
  rw [hcancel, ← Real.rpow_natCast (1 - Real.sqrt lam) 2, ← Real.rpow_sub hu0]
  norm_num

/-- Strict ordering `lambertArgTrain lam eps < lambertArgGen lam eps` for $0 < \lambda < 1$ and
$\epsilon > 0$. -/
theorem lambertArgTrain_lt_lambertArgGen {lam eps : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    lambertArgTrain lam eps < lambertArgGen lam eps := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hu1 : 1 - Real.sqrt lam < 1 := by linarith
  have hratio_gt : 1 < (1 - Real.sqrt lam) ^ (-((4 : ℝ) / 3)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu0 hu1 (by norm_num)
  rw [← lambertArgGen_div_lambertArgTrain hlam0 hlam1 heps] at hratio_gt
  exact (one_lt_div (lambertArgTrain_pos hlam0 hlam1 heps)).mp hratio_gt

end LambertArguments

section ThresholdTimes

/-- Late-time training threshold time $t^*_{\mathrm{tr}}$ solving
$\mathcal{L}_{\mathrm{tr}}(t^*_{\mathrm{tr}}) = \epsilon / 4$ in closed form via
`Real.lambertW`. -/
noncomputable def tStarTrainApprox (η₀ lam eps : ℝ) : ℝ :=
  3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) * Real.lambertW (lambertArgTrain lam eps)

theorem tStarTrainApprox_def (η₀ lam eps : ℝ) :
    tStarTrainApprox η₀ lam eps =
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) * Real.lambertW (lambertArgTrain lam eps) := by
  unfold tStarTrainApprox
  rfl

/-- Late-time generalization threshold time $t^*_{\mathrm{gen}}$ solving
$\mathcal{L}_{\mathrm{gen}}(t^*_{\mathrm{gen}}) = \epsilon / 4$ in closed form via
`Real.lambertW`. -/
noncomputable def tStarGenApprox (η₀ lam eps : ℝ) : ℝ :=
  3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) * Real.lambertW (lambertArgGen lam eps)

theorem tStarGenApprox_def (η₀ lam eps : ℝ) :
    tStarGenApprox η₀ lam eps =
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) * Real.lambertW (lambertArgGen lam eps) := by
  unfold tStarGenApprox
  rfl

/-- Positivity of `tStarTrainApprox` for $\eta_0 > 0$, $0 < \lambda < 1$, and $\epsilon > 0$. -/
theorem tStarTrainApprox_pos {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    0 < tStarTrainApprox η₀ lam eps := by
  rw [tStarTrainApprox_def]
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hW : 0 < Real.lambertW (lambertArgTrain lam eps) :=
    Real.lambertW_pos (lambertArgTrain_pos hlam0 hlam1 heps)
  positivity

/-- Positivity of `tStarGenApprox` for $\eta_0 > 0$, $0 < \lambda < 1$, and $\epsilon > 0$. -/
theorem tStarGenApprox_pos {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    0 < tStarGenApprox η₀ lam eps := by
  rw [tStarGenApprox_def]
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hW : 0 < Real.lambertW (lambertArgGen lam eps) :=
    Real.lambertW_pos (lambertArgGen_pos hlam0 hlam1 heps)
  positivity

private lemma eq_of_rpow_two_thirds_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ ((2 : ℝ) / 3) = b ^ ((2 : ℝ) / 3)) : a = b := by
  have h32 := congrArg (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) h
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb] at h32
  norm_num at h32
  exact h32

private lemma rpow_two_thirds_denom_base {lam w u : ℝ} (hlam0 : 0 < lam) (hw : 0 < w) (hu : 0 < u) :
    (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) * (3 * w / (8 * u ^ 2)) ^ ((3 : ℝ) / 2)) ^
      ((2 : ℝ) / 3) =
    3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * w / (2 * u ^ 2) := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
  have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) = 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h4 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have h83 : (8 : ℝ) / 3 = 2 + (2 : ℝ) / 3 := by norm_num
    rw [h4, ← Real.rpow_mul zero_le_two]
    norm_num
    rw [h83, Real.rpow_add zero_lt_two]
    norm_num
  have hpi : Real.sqrt Real.pi ^ ((2 : ℝ) / 3) = Real.pi ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hlam34 : (lam ^ ((3 : ℝ) / 4)) ^ ((2 : ℝ) / 3) = Real.sqrt lam := by
    rw [← Real.rpow_mul hlam0.le, ← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hs0.le]
    norm_num
  have hfrac :
      ((3 * w / (8 * u ^ 2)) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = 3 * w / (8 * u ^ 2) := by
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (Real.sqrt_nonneg Real.pi),
    h16, hpi, hlam34, hfrac]
  ring

private lemma four_rpow_two_thirds :
    (4 : ℝ) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two]
  norm_cast

/-- `tStarTrainApprox` solves the late-time training loss threshold equation
$L_{\mathrm{tr,approx}}(t^*_{\mathrm{tr}}) = \epsilon / 4$. -/
theorem approxTrain_at_tStarTrainApprox {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * tStarTrainApprox η₀ lam eps) /
      (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) *
        (η₀ * tStarTrainApprox η₀ lam eps) ^ ((3 : ℝ) / 2)) =
    eps / 4 := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  set z := lambertArgTrain lam eps
  have hz : 0 < z := lambertArgTrain_pos hlam0 hlam1 heps
  set w := Real.lambertW z
  have hw : 0 < w := Real.lambertW_pos hz
  have hwew : w * Real.exp w = z :=
    Real.lambertW_mul_exp (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hz.le)
  have hexp_arg : -4 * η₀ * (1 - Real.sqrt lam) ^ 2 * tStarTrainApprox η₀ lam eps =
      -((3 : ℝ) / 2) * w := by
    rw [tStarTrainApprox_def]
    field_simp [hη.ne', hu0.ne']
    ring
  have htime_arg : η₀ * tStarTrainApprox η₀ lam eps =
      3 * w / (8 * (1 - Real.sqrt lam) ^ 2) := by
    rw [tStarTrainApprox_def]
    field_simp [hη.ne', hu0.ne']
    ring
  rw [hexp_arg, htime_arg]
  refine eq_of_rpow_two_thirds_eq (by positivity) (by positivity) ?_
  rw [Real.div_rpow (Real.exp_pos _).le (by positivity), rpow_two_thirds_denom_base hlam0 hw hu0]
  have hexp_pow : (Real.exp (-((3 : ℝ) / 2) * w)) ^ ((2 : ℝ) / 3) = (Real.exp w)⁻¹ := by
    rw [← Real.exp_mul]
    have hmul : -((3 : ℝ) / 2) * w * ((2 : ℝ) / 3) = -w := by ring
    rw [hmul, Real.exp_neg]
  have hrhs : (eps / 4) ^ ((2 : ℝ) / 3) = eps ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [Real.div_rpow heps.le (by norm_num), four_rpow_two_thirds]
  rw [hexp_pow, hrhs]
  have h2_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hpi_ne : Real.pi ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have heps_ne : eps ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
  have hz_eq : z = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ 2 /
      (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) :=
    lambertArgTrain_eq hlam0 hlam1
  have hwew' :
      w * Real.exp w * (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) =
      2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ 2 := by
    rw [hwew, hz_eq]
    field_simp [hpi_ne, hs0.ne', heps_ne]
  have hcross :
      2 * (1 - Real.sqrt lam) ^ 2 * ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      eps ^ ((2 : ℝ) / 3) *
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam *
          (w * Real.exp w)) := by
    linear_combination -((2 : ℝ) ^ ((2 : ℝ) / 3)) * hwew'
  have hlhs_simp :
      (Real.exp w)⁻¹ /
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * w /
          (2 * (1 - Real.sqrt lam) ^ 2)) =
      2 * (1 - Real.sqrt lam) ^ 2 /
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam *
          (w * Real.exp w)) := by
    field_simp [Real.exp_ne_zero, h2_ne, hpi_ne, hs0.ne', hw.ne', hu0.ne']
  rw [hlhs_simp, div_eq_div_iff (by positivity) (by positivity)]
  exact hcross

/-- `tStarGenApprox` solves the late-time generalization loss threshold equation
$L_{\mathrm{gen,approx}}(t^*_{\mathrm{gen}}) = \epsilon / 4$. -/
theorem approxGen_at_tStarGenApprox {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    (Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * tStarGenApprox η₀ lam eps) /
      (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) *
        (η₀ * tStarGenApprox η₀ lam eps) ^ ((3 : ℝ) / 2))) *
      (1 - Real.sqrt lam) ^ (-2 : ℝ) =
    eps / 4 := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  set z := lambertArgGen lam eps
  have hz : 0 < z := lambertArgGen_pos hlam0 hlam1 heps
  set w := Real.lambertW z
  have hw : 0 < w := Real.lambertW_pos hz
  have hwew : w * Real.exp w = z :=
    Real.lambertW_mul_exp (le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) hz.le)
  have hexp_arg : -4 * η₀ * (1 - Real.sqrt lam) ^ 2 * tStarGenApprox η₀ lam eps =
      -((3 : ℝ) / 2) * w := by
    rw [tStarGenApprox_def]
    field_simp [hη.ne', hu0.ne']
    ring
  have htime_arg : η₀ * tStarGenApprox η₀ lam eps =
      3 * w / (8 * (1 - Real.sqrt lam) ^ 2) := by
    rw [tStarGenApprox_def]
    field_simp [hη.ne', hu0.ne']
    ring
  rw [hexp_arg, htime_arg]
  refine eq_of_rpow_two_thirds_eq (by positivity) (by positivity) ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (Real.exp_pos _).le (by positivity), rpow_two_thirds_denom_base hlam0 hw hu0]
  have hexp_pow : (Real.exp (-((3 : ℝ) / 2) * w)) ^ ((2 : ℝ) / 3) = (Real.exp w)⁻¹ := by
    rw [← Real.exp_mul]
    have hmul : -((3 : ℝ) / 2) * w * ((2 : ℝ) / 3) = -w := by ring
    rw [hmul, Real.exp_neg]
  have hu_pow : ((1 - Real.sqrt lam) ^ (-2 : ℝ)) ^ ((2 : ℝ) / 3) =
      ((1 - Real.sqrt lam) ^ ((2 : ℝ) / 3)) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul hu0.le, ← Real.rpow_mul hu0.le]
    ring_nf
  have hrhs : (eps / 4) ^ ((2 : ℝ) / 3) = eps ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [Real.div_rpow heps.le (by norm_num), four_rpow_two_thirds]
  rw [hexp_pow, hu_pow, hrhs]
  have h2_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hpi_ne : Real.pi ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have heps_ne : eps ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
  have hu23_ne : (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hu0 _).ne'
  have htwo53 : (2 : ℝ) ^ ((5 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hexp : (5 : ℝ) / 3 = 1 + (2 : ℝ) / 3 := by norm_num
    rw [hexp, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hz_eq : z = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) /
      (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) := by
    have hraw : z = (2 : ℝ) ^ ((5 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) /
        (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) :=
      lambertArgGen_eq hlam0 hlam1
    rw [hraw, htwo53]
  have hwew' :
      w * Real.exp w * (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) =
      2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) := by
    rw [hwew, hz_eq]
    field_simp [hpi_ne, hs0.ne', heps_ne]
  have hcross :
      2 * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      eps ^ ((2 : ℝ) / 3) *
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam *
          (w * Real.exp w)) := by
    linear_combination -((2 : ℝ) ^ ((2 : ℝ) / 3)) * hwew'
  have hneg2 : ((1 - Real.sqrt lam) ^ ((2 : ℝ) / 3)) ^ (-2 : ℝ) =
      (((1 - Real.sqrt lam) ^ ((2 : ℝ) / 3)) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have hpow2 : (1 - Real.sqrt lam) ^ 2 = ((1 - Real.sqrt lam) ^ ((2 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hu0.le]
    norm_num
  have hlhs_simp :
      (Real.exp w)⁻¹ /
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * w /
          (2 * (1 - Real.sqrt lam) ^ 2)) *
        ((1 - Real.sqrt lam) ^ ((2 : ℝ) / 3)) ^ (-2 : ℝ) =
      2 * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) /
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam *
          (w * Real.exp w)) := by
    rw [hneg2, hpow2]
    field_simp [Real.exp_ne_zero, h2_ne, hpi_ne, hs0.ne', hw.ne', hu23_ne]
  rw [hlhs_simp, div_eq_div_iff (by positivity) (by positivity)]
  exact hcross

/-- Grokking ordering: for $\eta_0 > 0$, $0 < \lambda < 1$, and $\epsilon > 0$, the training
threshold time occurs strictly before the generalization threshold time,
$t^*_{\mathrm{tr}} < t^*_{\mathrm{gen}}$. -/
theorem tStarTrainApprox_lt_tStarGenApprox {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    tStarTrainApprox η₀ lam eps < tStarGenApprox η₀ lam eps := by
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hpref : 0 < 3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) := by positivity
  have hz_tr : -Real.exp (-1) ≤ lambertArgTrain lam eps :=
    le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le)
      (lambertArgTrain_pos hlam0 hlam1 heps).le
  have hz_gen : -Real.exp (-1) ≤ lambertArgGen lam eps :=
    le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le)
      (lambertArgGen_pos hlam0 hlam1 heps).le
  have hW_lt : Real.lambertW (lambertArgTrain lam eps) <
      Real.lambertW (lambertArgGen lam eps) :=
    Real.lambertW_strictMonoOn hz_tr hz_gen (lambertArgTrain_lt_lambertArgGen hlam0 hlam1 heps)
  rw [tStarTrainApprox_def, tStarGenApprox_def]
  exact mul_lt_mul_of_pos_left hW_lt hpref

end ThresholdTimes

section Asymptotics

/-- Grokking time difference $\Delta t_{\mathrm{grok}} = t^*_{\mathrm{gen}} - t^*_{\mathrm{tr}}$
given by the Lambert $W$ threshold times. -/
noncomputable def grokkingTimeDiffLambert (η₀ lam eps : ℝ) : ℝ :=
  tStarGenApprox η₀ lam eps - tStarTrainApprox η₀ lam eps

theorem grokkingTimeDiffLambert_def (η₀ lam eps : ℝ) :
    grokkingTimeDiffLambert η₀ lam eps =
      tStarGenApprox η₀ lam eps - tStarTrainApprox η₀ lam eps := by
  unfold grokkingTimeDiffLambert
  rfl

/-- Leading-order analytic grokking time difference
$\Delta t_{\mathrm{grok}} \simeq
\frac{\log(1 / (1 - \sqrt{\lambda}))}{2 \eta_0 (1 - \sqrt{\lambda})^2}$
in the $\epsilon \to 0^+$ limit. -/
noncomputable def grokkingTimeDiffAnalytic (η₀ lam : ℝ) : ℝ :=
  Real.log (1 / (1 - Real.sqrt lam)) / (2 * η₀ * (1 - Real.sqrt lam) ^ 2)

theorem grokkingTimeDiffAnalytic_def (η₀ lam : ℝ) :
    grokkingTimeDiffAnalytic η₀ lam =
      Real.log (1 / (1 - Real.sqrt lam)) / (2 * η₀ * (1 - Real.sqrt lam) ^ 2) := by
  unfold grokkingTimeDiffAnalytic
  rfl

/-- Exact decomposition separating `grokkingTimeDiffLambert` into `grokkingTimeDiffAnalytic`
plus the finite-$\epsilon$ correction involving $W_0(z) - \log z$. -/
theorem grokkingTimeDiffLambert_eq {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps) :
    grokkingTimeDiffLambert η₀ lam eps =
      grokkingTimeDiffAnalytic η₀ lam +
        3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
          ((Real.lambertW (lambertArgGen lam eps) - Real.log (lambertArgGen lam eps)) -
            (Real.lambertW (lambertArgTrain lam eps) - Real.log (lambertArgTrain lam eps))) := by
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hzg : 0 < lambertArgGen lam eps := lambertArgGen_pos hlam0 hlam1 heps
  have hzt : 0 < lambertArgTrain lam eps := lambertArgTrain_pos hlam0 hlam1 heps
  have hlog_diff :
      Real.log (lambertArgGen lam eps) - Real.log (lambertArgTrain lam eps) =
      (4 / 3) * Real.log (1 / (1 - Real.sqrt lam)) := by
    rw [← Real.log_div hzg.ne' hzt.ne', lambertArgGen_div_lambertArgTrain hlam0 hlam1 heps,
      Real.log_rpow hu0, one_div, Real.log_inv]
    ring
  rw [grokkingTimeDiffLambert_def, tStarGenApprox_def, tStarTrainApprox_def,
    grokkingTimeDiffAnalytic_def]
  have hsplit :
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) * Real.lambertW (lambertArgGen lam eps) -
        3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) * Real.lambertW (lambertArgTrain lam eps) =
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
        (Real.log (lambertArgGen lam eps) - Real.log (lambertArgTrain lam eps)) +
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
        ((Real.lambertW (lambertArgGen lam eps) - Real.log (lambertArgGen lam eps)) -
          (Real.lambertW (lambertArgTrain lam eps) - Real.log (lambertArgTrain lam eps))) := by
    ring
  rw [hsplit, hlog_diff]
  congr 1
  field_simp [hη.ne', hu0.ne']
  ring

private lemma tendsto_inv_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro b
  set M := max b 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hM)] with x hx
  have h1 : M ≤ x⁻¹ := by
    rw [le_inv_comm₀ hM hx.1]
    exact hx.2.le
  exact (le_max_left b 1).trans h1

private lemma tendsto_rpow_two_thirds_nhdsGT_zero :
    Tendsto (fun eps : ℝ ↦ eps ^ ((2 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun eps : ℝ ↦ eps ^ ((2 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by norm_num)
    have h0 : (0 : ℝ) ^ ((2 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
    have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h0] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    exact Real.rpow_pos_of_pos heps _

private lemma tendsto_lambertArgTrain_atTop {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (lambertArgTrain lam) (𝓝[>] 0) atTop := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  set c : ℝ := 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ 2 /
    (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam)
  have hc : 0 < c := by positivity
  have ht : Tendsto (fun eps : ℝ ↦ c * (eps ^ ((2 : ℝ) / 3))⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc
      (tendsto_inv_nhdsGT_zero.comp tendsto_rpow_two_thirds_nhdsGT_zero)
  refine ht.congr fun eps ↦ ?_
  rw [lambertArgTrain_eq hlam0 hlam1]
  simp only [c]
  ring

private lemma tendsto_lambertArgGen_atTop {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (lambertArgGen lam) (𝓝[>] 0) atTop := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  set c : ℝ := (2 : ℝ) ^ ((5 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) /
    (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam)
  have hc : 0 < c := by positivity
  have ht : Tendsto (fun eps : ℝ ↦ c * (eps ^ ((2 : ℝ) / 3))⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc
      (tendsto_inv_nhdsGT_zero.comp tendsto_rpow_two_thirds_nhdsGT_zero)
  refine ht.congr fun eps ↦ ?_
  rw [lambertArgGen_eq hlam0 hlam1]
  simp only [c]
  ring

/-- Small-threshold limit: as $\epsilon \to 0^+$, the Lambert $W$ grokking time difference
converges to the closed-form analytic expression `grokkingTimeDiffAnalytic`. -/
theorem tendsto_grokkingTimeDiffLambert_nhdsGT_zero {η₀ lam : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (grokkingTimeDiffLambert η₀ lam) (𝓝[>] 0) (𝓝 (grokkingTimeDiffAnalytic η₀ lam)) := by
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hzt_top := tendsto_lambertArgTrain_atTop hlam0 hlam1
  have hzg_top := tendsto_lambertArgGen_atTop hlam0 hlam1
  have hW_tr : Tendsto
      (fun eps ↦ Real.lambertW (lambertArgTrain lam eps) -
        (Real.log (lambertArgTrain lam eps) - Real.log (Real.log (lambertArgTrain lam eps))))
      (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_lambertW_sub_log_add_log_log_atTop.comp hzt_top
  have hW_gen : Tendsto
      (fun eps ↦ Real.lambertW (lambertArgGen lam eps) -
        (Real.log (lambertArgGen lam eps) - Real.log (Real.log (lambertArgGen lam eps))))
      (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_lambertW_sub_log_add_log_log_atTop.comp hzg_top
  have hlog_tr_top : Tendsto (fun eps ↦ Real.log (lambertArgTrain lam eps)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hzt_top
  have hlog_gen_top : Tendsto (fun eps ↦ Real.log (lambertArgGen lam eps)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hzg_top
  set r : ℝ := (1 - Real.sqrt lam) ^ (-((4 : ℝ) / 3))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hu0 _
  have hratio : Tendsto
      (fun eps ↦ Real.log (lambertArgGen lam eps) / Real.log (lambertArgTrain lam eps))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto
        (fun eps ↦ 1 + Real.log r / Real.log (lambertArgTrain lam eps)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop hlog_tr_top)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hlog_tr_top.eventually_gt_atTop 0] with eps heps hlt
    have hzg_pos := lambertArgGen_pos hlam0 hlam1 heps
    have hzt_pos := lambertArgTrain_pos hlam0 hlam1 heps
    have hlog_eq : Real.log (lambertArgGen lam eps) =
        Real.log (lambertArgTrain lam eps) + Real.log r := by
      have hdiv : lambertArgGen lam eps = lambertArgTrain lam eps * r := by
        dsimp only [r]
        rw [← lambertArgGen_div_lambertArgTrain hlam0 hlam1 heps]
        field_simp [hzt_pos.ne']
      rw [hdiv, Real.log_mul hzt_pos.ne' hr_pos.ne']
    rw [hlog_eq]
    field_simp [hlt.ne']
  have hloglog_diff : Tendsto
      (fun eps ↦ Real.log (Real.log (lambertArgGen lam eps)) -
        Real.log (Real.log (lambertArgTrain lam eps)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto
        (fun eps ↦ Real.log (Real.log (lambertArgGen lam eps) /
          Real.log (lambertArgTrain lam eps))) (𝓝[>] 0) (𝓝 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      rw [Real.log_one] at hcomp
      exact hcomp
    refine h0.congr' ?_
    filter_upwards [hlog_gen_top.eventually_gt_atTop 0,
      hlog_tr_top.eventually_gt_atTop 0] with eps hlg hlt
    rw [Real.log_div hlg.ne' hlt.ne']
  have hcorr : Tendsto
      (fun eps ↦ (Real.lambertW (lambertArgGen lam eps) - Real.log (lambertArgGen lam eps)) -
        (Real.lambertW (lambertArgTrain lam eps) - Real.log (lambertArgTrain lam eps)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomb := (hW_gen.sub hW_tr).sub hloglog_diff
    have h0 : (0 : ℝ) - 0 - 0 = 0 := by norm_num
    rw [h0] at hcomb
    refine hcomb.congr fun eps ↦ ?_
    ring
  have htotal : Tendsto
      (fun eps ↦ grokkingTimeDiffAnalytic η₀ lam +
        3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
          ((Real.lambertW (lambertArgGen lam eps) - Real.log (lambertArgGen lam eps)) -
            (Real.lambertW (lambertArgTrain lam eps) - Real.log (lambertArgTrain lam eps))))
      (𝓝[>] 0) (𝓝 (grokkingTimeDiffAnalytic η₀ lam)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hcorr)
  refine htotal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (grokkingTimeDiffLambert_eq hη hlam0 hlam1 heps).symm

/-- Small-$\lambda$ regime: as $\lambda \to 0^+$ ($N_{\mathrm{tr}} \gg d_{\mathrm{in}}$), the
analytic grokking time difference vanishes, $\Delta t_{\mathrm{grok}}(\lambda) \to 0$. -/
theorem tendsto_grokkingTimeDiffAnalytic_nhdsGT_zero {η₀ : ℝ} (hη : 0 < η₀) :
    Tendsto (grokkingTimeDiffAnalytic η₀) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.sqrt_zero] at h
    exact h
  have hsub : Tendsto (fun lam : ℝ ↦ 1 - Real.sqrt lam) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
  have hinv : Tendsto (fun lam : ℝ ↦ 1 / (1 - Real.sqrt lam)) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div hsub one_ne_zero
    norm_num at h
    exact h
  have hnum : Tendsto (fun lam : ℝ ↦ Real.log (1 / (1 - Real.sqrt lam))) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
    rw [Real.log_one] at h
    exact h
  have hden : Tendsto (fun lam : ℝ ↦ 2 * η₀ * (1 - Real.sqrt lam) ^ 2)
      (𝓝[>] 0) (𝓝 (2 * η₀)) := by
    simpa using tendsto_const_nhds.mul (hsub.pow 2)
  have hden_ne : 2 * η₀ ≠ 0 := mul_ne_zero two_ne_zero hη.ne'
  have hdiv : Tendsto
      (fun lam : ℝ ↦ Real.log (1 / (1 - Real.sqrt lam)) / (2 * η₀ * (1 - Real.sqrt lam) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hnum.div hden hden_ne
    rw [zero_div] at h
    exact h
  refine hdiv.congr fun lam ↦ ?_
  rw [grokkingTimeDiffAnalytic_def]

/-- Interpolation-threshold divergence: as $\lambda \to 1^-$, the analytic grokking time
difference diverges at the exact quadratic-logarithmic rate
$\Delta t_{\mathrm{grok}}(\lambda) \sim
\frac{\log(4 / (1 - \lambda)^2)}{\eta_0 (\lambda - 1)^2}$. -/
theorem tendsto_grokkingTimeDiffAnalytic_div_near_one {η₀ : ℝ} (hη : 0 < η₀) :
    Tendsto
      (fun lam ↦ grokkingTimeDiffAnalytic η₀ lam /
        (Real.log (4 / (1 - lam) ^ 2) / (η₀ * (lam - 1) ^ 2)))
      (𝓝[<] 1) (𝓝 1) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rw [Real.sqrt_one] at h
    exact h
  have hu_nhds : Tendsto (fun lam : ℝ ↦ 1 - Real.sqrt lam) (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
    norm_num at h
    exact h
  have hu_gt : Tendsto (fun lam : ℝ ↦ 1 - Real.sqrt lam) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact sub_pos.mpr (sqrt_lt_one_of_lt_one hlam)
  have hL_top : Tendsto (fun lam : ℝ ↦ Real.log (1 / (1 - Real.sqrt lam))) (𝓝[<] 1) atTop := by
    have hinv : Tendsto (fun lam : ℝ ↦ 1 / (1 - Real.sqrt lam)) (𝓝[<] 1) atTop := by
      have h := tendsto_inv_nhdsGT_zero.comp hu_gt
      refine h.congr fun lam ↦ ?_
      simp [one_div]
    exact Real.tendsto_log_atTop.comp hinv
  have hC_zero : Tendsto (fun lam : ℝ ↦ Real.log (2 / (1 + Real.sqrt lam))) (𝓝[<] 1) (𝓝 0) := by
    have harg : Tendsto (fun lam : ℝ ↦ 2 / (1 + Real.sqrt lam)) (𝓝[<] 1) (𝓝 1) := by
      have hden : Tendsto (fun lam : ℝ ↦ 1 + Real.sqrt lam) (𝓝[<] 1) (𝓝 2) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
        norm_num at h
        exact h
      have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden two_ne_zero
      norm_num at hdiv
      exact hdiv
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [Real.log_one] at hcomp
    exact hcomp
  have hpref : Tendsto (fun lam : ℝ ↦ (1 + Real.sqrt lam) ^ 2 / 4) (𝓝[<] 1) (𝓝 1) := by
    have hnum : Tendsto (fun lam : ℝ ↦ (1 + Real.sqrt lam) ^ 2) (𝓝[<] 1) (𝓝 4) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
      norm_num at h1
      have h2 := h1.pow 2
      norm_num at h2
      exact h2
    have hdiv := hnum.div_const (4 : ℝ)
    norm_num at hdiv
    exact hdiv
  have hfrac : Tendsto
      (fun lam : ℝ ↦ Real.log (1 / (1 - Real.sqrt lam)) /
        (Real.log (1 / (1 - Real.sqrt lam)) + Real.log (2 / (1 + Real.sqrt lam))))
      (𝓝[<] 1) (𝓝 1) := by
    have hsum_top := hL_top.atTop_add hC_zero
    have hsub_zero : Tendsto
        (fun lam : ℝ ↦ 1 - Real.log (2 / (1 + Real.sqrt lam)) /
          (Real.log (1 / (1 - Real.sqrt lam)) + Real.log (2 / (1 + Real.sqrt lam))))
        (𝓝[<] 1) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hC_zero.div_atTop hsum_top)
    refine hsub_zero.congr' ?_
    filter_upwards [hsum_top.eventually_gt_atTop 0] with lam hpos
    field_simp [hpos.ne']
    ring
  have hprod : Tendsto
      (fun lam : ℝ ↦ ((1 + Real.sqrt lam) ^ 2 / 4) *
        (Real.log (1 / (1 - Real.sqrt lam)) /
          (Real.log (1 / (1 - Real.sqrt lam)) + Real.log (2 / (1 + Real.sqrt lam)))))
      (𝓝[<] 1) (𝓝 1) := by
    simpa using hpref.mul hfrac
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    (hL_top.atTop_add hC_zero).eventually_gt_atTop 0] with lam hlam hsum_pos
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam.1
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam.2)
  have h1s : 0 < 1 + Real.sqrt lam := by linarith
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.1.le
  have h1lam : 1 - lam = (1 - Real.sqrt lam) * (1 + Real.sqrt lam) := by
    linear_combination hsq
  have hlog4 : Real.log (4 / (1 - lam) ^ 2) =
      2 * (Real.log (1 / (1 - Real.sqrt lam)) + Real.log (2 / (1 + Real.sqrt lam))) := by
    have h4eq : 4 / (1 - lam) ^ 2 = (2 / ((1 - Real.sqrt lam) * (1 + Real.sqrt lam))) ^ 2 := by
      rw [h1lam]
      field_simp [hu0.ne', h1s.ne']
      norm_num
    have hprod_eq : 2 / ((1 - Real.sqrt lam) * (1 + Real.sqrt lam)) =
        (1 / (1 - Real.sqrt lam)) * (2 / (1 + Real.sqrt lam)) := by
      field_simp [hu0.ne', h1s.ne']
    rw [h4eq, Real.log_pow, hprod_eq, Real.log_mul (by positivity) (by positivity)]
    norm_num
  have hden_eq : (lam - 1) ^ 2 = (1 - Real.sqrt lam) ^ 2 * (1 + Real.sqrt lam) ^ 2 := by
    calc (lam - 1) ^ 2 = (1 - lam) ^ 2 := by ring
      _ = ((1 - Real.sqrt lam) * (1 + Real.sqrt lam)) ^ 2 := by rw [h1lam]
      _ = (1 - Real.sqrt lam) ^ 2 * (1 + Real.sqrt lam) ^ 2 := by ring
  rw [grokkingTimeDiffAnalytic_def, hlog4, hden_eq]
  field_simp [hη.ne', hu0.ne', h1s.ne', hsum_pos.ne']
  ring

/-- Log-corrected finite-$\epsilon$ grokking time difference
(`Eq. \ref{eq:t_grok_anal_corrected}`, `Main_Arxiv.tex:740-751`, with $\eta_0$ in place of the
$\eta$ typo on line 747):
$\Delta t_{\mathrm{grok}}^{\mathrm{corr}}(\eta_0, \lambda, \epsilon) =
\Delta t_{\mathrm{grok}}(\eta_0, \lambda) +
\frac{3}{8 \eta_0 (1 - \sqrt{\lambda})^2}
\log\!\left(1 + \frac{\log((1 - \sqrt{\lambda})^{4/3})}
{\log(2 (2 - 2\sqrt{\lambda})^{2/3} / (3 \pi^{1/3} \sqrt{\lambda} \epsilon^{2/3}))}\right)$. -/
noncomputable def grokkingTimeDiffCorrected (η₀ lam eps : ℝ) : ℝ :=
  grokkingTimeDiffAnalytic η₀ lam +
    3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
      Real.log (1 + Real.log ((1 - Real.sqrt lam) ^ ((4 : ℝ) / 3)) /
        Real.log (2 * (2 - 2 * Real.sqrt lam) ^ ((2 : ℝ) / 3) /
          (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3))))

/-- Definitional unfolding of `grokkingTimeDiffCorrected`. -/
theorem grokkingTimeDiffCorrected_def (η₀ lam eps : ℝ) :
    grokkingTimeDiffCorrected η₀ lam eps =
      grokkingTimeDiffAnalytic η₀ lam +
        3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
          Real.log (1 + Real.log ((1 - Real.sqrt lam) ^ ((4 : ℝ) / 3)) /
            Real.log (2 * (2 - 2 * Real.sqrt lam) ^ ((2 : ℝ) / 3) /
              (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)))) := by
  unfold grokkingTimeDiffCorrected
  rfl

/-- Alternative form of `lambertArgGen` matching the denominator argument in
`grokkingTimeDiffCorrected` (`Eq. \ref{eq:t_grok_anal_corrected}`). -/
theorem lambertArgGen_eq_two_mul_sub {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    lambertArgGen lam eps =
      2 * (2 - 2 * Real.sqrt lam) ^ ((2 : ℝ) / 3) /
        (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)) := by
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have htwo53 : (2 : ℝ) ^ ((5 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hexp : (5 : ℝ) / 3 = 1 + (2 : ℝ) / 3 := by norm_num
    rw [hexp, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hmul : (2 - 2 * Real.sqrt lam) ^ ((2 : ℝ) / 3) =
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 - Real.sqrt lam) ^ ((2 : ℝ) / 3) := by
    rw [show 2 - 2 * Real.sqrt lam = 2 * (1 - Real.sqrt lam) by ring,
      Real.mul_rpow zero_le_two hu0.le]
  rw [lambertArgGen_eq hlam0 hlam1, htwo53, hmul]
  ring

/-- Two-term Lambert $W$ asymptotic expansion identity: `grokkingTimeDiffCorrected` equals the
difference of the two-term expansions $\log z - \log(\log z)$ at $z_{\mathrm{gen}}$ and
$z_{\mathrm{tr}}$. -/
theorem grokkingTimeDiffCorrected_eq_twoTerm_lambertW {η₀ lam eps : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (heps : 0 < eps)
    (hzt : 1 < lambertArgTrain lam eps) :
    grokkingTimeDiffCorrected η₀ lam eps =
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
        ((Real.log (lambertArgGen lam eps) - Real.log (Real.log (lambertArgGen lam eps))) -
          (Real.log (lambertArgTrain lam eps) -
            Real.log (Real.log (lambertArgTrain lam eps)))) := by
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hzt_pos : 0 < lambertArgTrain lam eps := zero_lt_one.trans hzt
  have hzg_pos : 0 < lambertArgGen lam eps := lambertArgGen_pos hlam0 hlam1 heps
  have hzg : 1 < lambertArgGen lam eps :=
    hzt.trans (lambertArgTrain_lt_lambertArgGen hlam0 hlam1 heps)
  have hlog_tr_pos : 0 < Real.log (lambertArgTrain lam eps) := Real.log_pos hzt
  have hlog_gen_pos : 0 < Real.log (lambertArgGen lam eps) := Real.log_pos hzg
  have hlog_diff :
      Real.log (lambertArgGen lam eps) - Real.log (lambertArgTrain lam eps) =
      (4 / 3) * Real.log (1 / (1 - Real.sqrt lam)) := by
    rw [← Real.log_div hzg_pos.ne' hzt_pos.ne',
      lambertArgGen_div_lambertArgTrain hlam0 hlam1 heps,
      Real.log_rpow hu0, one_div, Real.log_inv]
    ring
  have hratio_eq :
      1 + Real.log ((1 - Real.sqrt lam) ^ ((4 : ℝ) / 3)) /
          Real.log (2 * (2 - 2 * Real.sqrt lam) ^ ((2 : ℝ) / 3) /
            (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3))) =
        Real.log (lambertArgTrain lam eps) / Real.log (lambertArgGen lam eps) := by
    rw [← lambertArgGen_eq_two_mul_sub hlam0 hlam1, Real.log_rpow hu0]
    have htr_eq : Real.log (lambertArgTrain lam eps) =
        Real.log (lambertArgGen lam eps) + (4 / 3) * Real.log (1 - Real.sqrt lam) := by
      have h1 : Real.log (1 / (1 - Real.sqrt lam)) = -Real.log (1 - Real.sqrt lam) := by
        rw [one_div, Real.log_inv]
      linarith [hlog_diff, h1]
    rw [htr_eq]
    field_simp [hlog_gen_pos.ne']
  have hlog_ratio :
      Real.log (1 + Real.log ((1 - Real.sqrt lam) ^ ((4 : ℝ) / 3)) /
          Real.log (2 * (2 - 2 * Real.sqrt lam) ^ ((2 : ℝ) / 3) /
            (3 * Real.pi ^ ((1 : ℝ) / 3) * Real.sqrt lam * eps ^ ((2 : ℝ) / 3)))) =
        -(Real.log (Real.log (lambertArgGen lam eps)) -
          Real.log (Real.log (lambertArgTrain lam eps))) := by
    rw [hratio_eq, Real.log_div hlog_tr_pos.ne' hlog_gen_pos.ne']
    ring
  rw [grokkingTimeDiffCorrected_def, grokkingTimeDiffAnalytic_def, hlog_ratio]
  have hmain :
      Real.log (1 / (1 - Real.sqrt lam)) / (2 * η₀ * (1 - Real.sqrt lam) ^ 2) =
      3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
        (Real.log (lambertArgGen lam eps) - Real.log (lambertArgTrain lam eps)) := by
    rw [hlog_diff]
    field_simp [hη.ne', hu0.ne']
    ring
  rw [hmain]
  ring

/-- The difference between the Lambert $W$ grokking time difference and
`grokkingTimeDiffCorrected` vanishes as $\epsilon \to 0^+$. -/
theorem tendsto_grokkingTimeDiffLambert_sub_corrected_nhdsGT_zero {η₀ lam : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (fun eps ↦ grokkingTimeDiffLambert η₀ lam eps - grokkingTimeDiffCorrected η₀ lam eps)
      (𝓝[>] 0) (𝓝 0) := by
  have hu0 : 0 < 1 - Real.sqrt lam := sub_pos.mpr (sqrt_lt_one_of_lt_one hlam1)
  have hzt_top := tendsto_lambertArgTrain_atTop hlam0 hlam1
  have hzg_top := tendsto_lambertArgGen_atTop hlam0 hlam1
  have hW_tr : Tendsto
      (fun eps ↦ Real.lambertW (lambertArgTrain lam eps) -
        (Real.log (lambertArgTrain lam eps) - Real.log (Real.log (lambertArgTrain lam eps))))
      (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_lambertW_sub_log_add_log_log_atTop.comp hzt_top
  have hW_gen : Tendsto
      (fun eps ↦ Real.lambertW (lambertArgGen lam eps) -
        (Real.log (lambertArgGen lam eps) - Real.log (Real.log (lambertArgGen lam eps))))
      (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_lambertW_sub_log_add_log_log_atTop.comp hzg_top
  have hdiff : Tendsto
      (fun eps ↦ 3 / (8 * η₀ * (1 - Real.sqrt lam) ^ 2) *
        ((Real.lambertW (lambertArgGen lam eps) -
          (Real.log (lambertArgGen lam eps) - Real.log (Real.log (lambertArgGen lam eps)))) -
         (Real.lambertW (lambertArgTrain lam eps) -
          (Real.log (lambertArgTrain lam eps) - Real.log (Real.log (lambertArgTrain lam eps))))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hW_gen.sub hW_tr)
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hzt_top.eventually_gt_atTop 1] with eps heps hzt
  rw [grokkingTimeDiffCorrected_eq_twoTerm_lambertW hη hlam0 hlam1 heps hzt,
    grokkingTimeDiffLambert_def, tStarGenApprox_def, tStarTrainApprox_def]
  ring

/-- Small-threshold limit for `grokkingTimeDiffCorrected`: as $\epsilon \to 0^+$,
`grokkingTimeDiffCorrected` converges to `grokkingTimeDiffAnalytic`. -/
theorem tendsto_grokkingTimeDiffCorrected_nhdsGT_zero {η₀ lam : ℝ}
    (hη : 0 < η₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (grokkingTimeDiffCorrected η₀ lam) (𝓝[>] 0)
      (𝓝 (grokkingTimeDiffAnalytic η₀ lam)) := by
  have h1 := tendsto_grokkingTimeDiffLambert_nhdsGT_zero hη hlam0 hlam1
  have h2 := tendsto_grokkingTimeDiffLambert_sub_corrected_nhdsGT_zero hη hlam0 hlam1
  have hsub : Tendsto
      (fun eps ↦ grokkingTimeDiffLambert η₀ lam eps -
        (grokkingTimeDiffLambert η₀ lam eps - grokkingTimeDiffCorrected η₀ lam eps))
      (𝓝[>] 0) (𝓝 (grokkingTimeDiffAnalytic η₀ lam - 0)) :=
    h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr fun eps ↦ ?_
  ring

end Asymptotics

end Papers.arxiv_2310_16441
