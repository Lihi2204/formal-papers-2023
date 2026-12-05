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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wireless Information Transfer (WIT) Active-IRS Deployment Optimization

This module formalizes the WIT active-IRS deployment optimization problem (P1) and its closed-form
optimal solution across all three regimes ($C_a < C_t$, $C_a = C_t$, $C_a > C_t$) for
`arXiv:2301.05469v1` under standard Lean axioms.

## Main declarations

* **Effective gain and denominator reduction**: `effectiveGainF`, `effectiveGainF_def`,
  `effectiveGainF_pos`, `effectiveGainF_strictAnti`, `effectiveGainFReal`,
  `effectiveGainFReal_def`, `effectiveGainFReal_natCast`, `effectiveGainFReal_pos`,
  `hasDerivAt_effectiveGainFReal`, `witDenomG`, `witDenomG_def`, `gammaOpt_eq_div_witDenomG`,
  `gammaOpt_le_gammaOpt_iff_witDenomG_le`, `witDenomGReal`, `witDenomGReal_def`,
  `witDenomGReal_natCast`, `hasDerivAt_witDenomGReal`.
* **Optimal WIT deployment (Proposition 1)**: `witDenomGReal_strictAntiOn_Iic`,
  `witDenomGReal_strictMonoOn_Ici`, `witArgMaxPair`, `witArgMaxPair_def`,
  `witContinuousOptIndex`, `witContinuousOptIndex_def`, `witContinuousOptIndex_eq_four_log`,
  `witOptimalIndex`, `witOptimalIndex_def`, `witOptimalIndex_eq_floor_ceil_case2`,
  `witOptimalIndex_mem_Icc`, `witOptimalIndex_global_max`, `receivedSnr_le_gammaOpt_witOptimal`.

## Source correspondence

Corresponds to Sections III.B and III.C (Proposition 1) of
`Deployment_CL_final.tex` (`arXiv:2301.05469v1`):
* Equations (14)--(15), (18): `effectiveGainF`, `witDenomG`, `gammaOpt_eq_div_witDenomG`,
  `gammaOpt_le_gammaOpt_iff_witDenomG_le`.
* Proposition 1 and Equations (16)--(17): `witContinuousOptIndex`,
  `witOptimalIndex`, `witOptimalIndex_mem_Icc`, `witOptimalIndex_global_max`,
  `receivedSnr_le_gammaOpt_witOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05469

open Filter Topology
open scoped BigOperators

/-! ### Private Algebraic and Real-Analytic Helpers -/

section PrivateHelpers

private lemma prod_Np_kappaI_pos {κI : ℝ} {Np : ℕ} (hκI : 0 < κI) (hNp : 1 ≤ Np) :
    0 < (Np : ℝ) * κI :=
  mul_pos (Nat.cast_pos.mpr hNp) hκI

private lemma log_prod_Np_kappaI_neg {κI : ℝ} {Np : ℕ} (hκI : 0 < κI) (hNp : 1 ≤ Np)
    (hlt : (Np : ℝ) * κI < 1) :
    Real.log ((Np : ℝ) * κI) < 0 :=
  Real.log_neg (prod_Np_kappaI_pos hκI hNp) hlt

private lemma pow_two_mul_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < x ^ (2 * n) :=
  pow_pos hx (2 * n)

end PrivateHelpers

/-! ### 1. Effective Channel Gain `f(l)` and Denominator Reduction `G(l)` -/

section EffectiveGainAndDenominator

/-- Effective single-antenna BS-to-AIRS channel power gain
`f(l) = κB ^ 2 * (Np * κI) ^ (2 * (l - 1))` for AIRS deployment index `l`. -/
noncomputable def effectiveGainF (κB κI : ℝ) (Np l : ℕ) : ℝ :=
  κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (l - 1))

/-- Definitional unfolding of `effectiveGainF`. -/
theorem effectiveGainF_def (κB κI : ℝ) (Np l : ℕ) :
    effectiveGainF κB κI Np l = κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (l - 1)) := by rfl

/-- `effectiveGainF` is positive whenever `κB ≠ 0`, `κI > 0`, and `Np ≥ 1`. -/
theorem effectiveGainF_pos {κB κI : ℝ} (hκB : κB ≠ 0) (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np)
    (l : ℕ) :
    0 < effectiveGainF κB κI Np l := by
  rw [effectiveGainF_def]
  exact mul_pos (sq_pos_of_ne_zero hκB) (pow_two_mul_pos (prod_Np_kappaI_pos hκI hNp) _)

/-- `effectiveGainF` is strictly decreasing in `l ≥ 1` when `0 < Np * κI < 1` and `κB ≠ 0`. -/
theorem effectiveGainF_strictAnti {κB κI : ℝ} (hκB : κB ≠ 0) (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np)
    (hlt : (Np : ℝ) * κI < 1) {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (h12 : l₁ < l₂) :
    effectiveGainF κB κI Np l₂ < effectiveGainF κB κI Np l₁ := by
  rw [effectiveGainF_def, effectiveGainF_def]
  refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_ne_zero hκB)
  exact pow_lt_pow_right_of_lt_one₀ (prod_Np_kappaI_pos hκI hNp) hlt (by omega)

/-- Continuous relaxation `f(x) = κB ^ 2 * (Np * κI) ^ (2 * (x - 1))` for `x ∈ ℝ`. -/
noncomputable def effectiveGainFReal (κB κI x : ℝ) (Np : ℕ) : ℝ :=
  κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (x - 1))

/-- Definitional unfolding of `effectiveGainFReal`. -/
theorem effectiveGainFReal_def (κB κI x : ℝ) (Np : ℕ) :
    effectiveGainFReal κB κI x Np = κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (x - 1)) := by rfl

/-- `effectiveGainFReal` agrees with `effectiveGainF` at natural-number indices `l ≥ 1`. -/
theorem effectiveGainFReal_natCast (κB κI : ℝ) (Np : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    effectiveGainFReal κB κI (l : ℝ) Np = effectiveGainF κB κI Np l := by
  rw [effectiveGainFReal_def, effectiveGainF_def]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub hl]
  push_cast
  ring

/-- `effectiveGainFReal` is positive for all `x : ℝ` when `κB ≠ 0`, `κI > 0`, and `Np ≥ 1`. -/
theorem effectiveGainFReal_pos {κB κI : ℝ} (hκB : κB ≠ 0) (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np)
    (x : ℝ) :
    0 < effectiveGainFReal κB κI x Np := by
  rw [effectiveGainFReal_def]
  exact mul_pos (sq_pos_of_ne_zero hκB) (Real.rpow_pos_of_pos (prod_Np_kappaI_pos hκI hNp) _)

/-- Derivative of `effectiveGainFReal` with respect to `x`:
`d/dx f(x) = 2 * log (Np * κI) * f(x)`. -/
theorem hasDerivAt_effectiveGainFReal {κB κI : ℝ} (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np)
    (x : ℝ) :
    HasDerivAt (fun t ↦ effectiveGainFReal κB κI t Np)
      (2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np) x := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1)) 2 x := by
    simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (2 : ℝ)
  have hrpow := hinner.const_rpow hb
  have hfull := hrpow.const_mul (κB ^ 2)
  convert hfull using 1
  · ext t; exact effectiveGainFReal_def κB κI t Np
  · rw [effectiveGainFReal_def]; ring

/-- Objective denominator function `G(l)` in problem `(P1')`. -/
noncomputable def witDenomG (Ca Ct κB κI : ℝ) (Np J l : ℕ) : ℝ :=
  (Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) / effectiveGainF κB κI Np l +
    (Ct / κB ^ 2) * effectiveGainF κB κI Np l

/-- Definitional unfolding of `witDenomG`. -/
theorem witDenomG_def (Ca Ct κB κI : ℝ) (Np J l : ℕ) :
    witDenomG Ca Ct κB κI Np J l =
      (Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) / effectiveGainF κB κI Np l +
        (Ct / κB ^ 2) * effectiveGainF κB κI Np l := by rfl

/-- Exact denominator identity relating `gammaOpt` and `witDenomG` for `1 ≤ l ≤ J`. -/
theorem gammaOpt_eq_div_witDenomG (Ca Ct σSq κB κI : ℝ) (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Na Np J l : ℕ} (hNp : 1 ≤ Np) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    gammaOpt Ca Ct σSq κI Na Np J l =
      (Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1))) /
        (σSq * witDenomG Ca Ct κB κI Np J l + σSq ^ 2) := by
  have hb : (Np : ℝ) * κI ≠ 0 := (prod_Np_kappaI_pos hκI hNp).ne'
  have hκB2 : κB ^ 2 ≠ 0 := pow_ne_zero 2 hκB
  have hpow_l : ((Np : ℝ) * κI) ^ (2 * (l - 1)) ≠ 0 := pow_ne_zero _ hb
  have hpow_split : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [gammaOpt_def, witDenomG_def, effectiveGainF_def]
  congr 1
  rw [hpow_split]
  field_simp [hκB2, hpow_l]
  ring

/-- Maximizing `gammaOpt` over `1 ≤ l ≤ J` is equivalent to minimizing `witDenomG`. -/
theorem gammaOpt_le_gammaOpt_iff_witDenomG_le {Ca Ct σSq κB κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Na Np J l₁ l₂ : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np)
    (hl₁ : 1 ≤ l₁) (hl₁J : l₁ ≤ J) (hl₂ : 1 ≤ l₂) (hl₂J : l₂ ≤ J) :
    gammaOpt Ca Ct σSq κI Na Np J l₁ ≤ gammaOpt Ca Ct σSq κI Na Np J l₂ ↔
      witDenomG Ca Ct κB κI Np J l₂ ≤ witDenomG Ca Ct κB κI Np J l₁ := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hnum : 0 < Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) := by positivity
  have hG1_nn : 0 ≤ witDenomG Ca Ct κB κI Np J l₁ := by
    rw [witDenomG_def]
    have hf1 := effectiveGainF_pos hκB hκI hNp l₁
    positivity
  have hG2_nn : 0 ≤ witDenomG Ca Ct κB κI Np J l₂ := by
    rw [witDenomG_def]
    have hf2 := effectiveGainF_pos hκB hκI hNp l₂
    positivity
  have hd1 : 0 < σSq * witDenomG Ca Ct κB κI Np J l₁ + σSq ^ 2 := by positivity
  have hd2 : 0 < σSq * witDenomG Ca Ct κB κI Np J l₂ + σSq ^ 2 := by positivity
  rw [gammaOpt_eq_div_witDenomG Ca Ct σSq κB κI hκB hκI hNp hl₁ hl₁J,
    gammaOpt_eq_div_witDenomG Ca Ct σSq κB κI hκB hκI hNp hl₂ hl₂J,
    div_le_div_iff₀ hd1 hd2, mul_le_mul_iff_of_pos_left hnum]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Continuous relaxation `G(x)` on `x ∈ ℝ` for the denominator of `(P1')`. -/
noncomputable def witDenomGReal (Ca Ct κB κI x : ℝ) (Np J : ℕ) : ℝ :=
  (Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) / effectiveGainFReal κB κI x Np +
    (Ct / κB ^ 2) * effectiveGainFReal κB κI x Np

/-- Definitional unfolding of `witDenomGReal`. -/
theorem witDenomGReal_def (Ca Ct κB κI x : ℝ) (Np J : ℕ) :
    witDenomGReal Ca Ct κB κI x Np J =
      (Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) / effectiveGainFReal κB κI x Np +
        (Ct / κB ^ 2) * effectiveGainFReal κB κI x Np := by rfl

/-- `witDenomGReal` agrees with `witDenomG` at natural-number indices `l ≥ 1`. -/
theorem witDenomGReal_natCast (Ca Ct κB κI : ℝ) (Np J : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    witDenomGReal Ca Ct κB κI (l : ℝ) Np J = witDenomG Ca Ct κB κI Np J l := by
  rw [witDenomGReal_def, witDenomG_def, effectiveGainFReal_natCast κB κI Np hl]

/-- Derivative of the continuous relaxation `G(x)`:
`d/dx G(x) = ((Ct * f(x)^2 - Ca * κB^4 * (Np * κI)^(2*(J-1))) / (κB^2 * f(x)^2)) * f'(x)`. -/
theorem hasDerivAt_witDenomGReal {Ca Ct κB κI : ℝ} (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Np : ℕ} (hNp : 1 ≤ Np) (J : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ witDenomGReal Ca Ct κB κI t Np J)
      (((Ct * effectiveGainFReal κB κI x Np ^ 2 -
          Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) /
        (κB ^ 2 * effectiveGainFReal κB κI x Np ^ 2)) *
        (2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np)) x := by
  let f : ℝ → ℝ := fun t ↦ effectiveGainFReal κB κI t Np
  let fp : ℝ := 2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np
  have hf : HasDerivAt f fp x := hasDerivAt_effectiveGainFReal hκI hNp x
  have hfx_ne : f x ≠ 0 := (effectiveGainFReal_pos hκB hκI hNp x).ne'
  have hκB2 : κB ^ 2 ≠ 0 := pow_ne_zero 2 hκB
  have hinv : HasDerivAt (fun t ↦ (f t)⁻¹) (-fp / f x ^ 2) x := hf.inv hfx_ne
  have hterm1 : HasDerivAt (fun t ↦ (Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) / f t)
      ((Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) * (-fp / f x ^ 2)) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul (Ca * κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - 1)))
  have hterm2 : HasDerivAt (fun t ↦ (Ct / κB ^ 2) * f t) ((Ct / κB ^ 2) * fp) x :=
    hf.const_mul (Ct / κB ^ 2)
  have hsum := hterm1.add hterm2
  convert hsum using 1
  · ext t; exact witDenomGReal_def Ca Ct κB κI t Np J
  · dsimp only [f, fp]
    field_simp [hκB2, hfx_ne]
    ring

end EffectiveGainAndDenominator

/-! ### 2. Continuous Relaxation Minimum `l̃` and Closed-Form Optimal Index `l₁⋆` -/

section WitOptimalIndex

/-- Continuous relaxation stationary point
`l̃ = (J + 1) / 2 + log (Ca / Ct) / (2 * log ((Np * κI) ^ 2))`. -/
noncomputable def witContinuousOptIndex (Ca Ct κI : ℝ) (Np J : ℕ) : ℝ :=
  ((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (2 * Real.log (((Np : ℝ) * κI) ^ 2))

/-- Definitional unfolding of `witContinuousOptIndex`. -/
theorem witContinuousOptIndex_def (Ca Ct κI : ℝ) (Np J : ℕ) :
    witContinuousOptIndex Ca Ct κI Np J =
      ((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (2 * Real.log (((Np : ℝ) * κI) ^ 2)) := by rfl

/-- Equivalent formula `l̃ = (J + 1) / 2 + log (Ca / Ct) / (4 * log (Np * κI))`. -/
theorem witContinuousOptIndex_eq_four_log {Ca Ct κI : ℝ} (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np)
    (J : ℕ) :
    witContinuousOptIndex Ca Ct κI Np J =
      ((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  rw [witContinuousOptIndex_def, Real.log_pow]
  push_cast
  ring

/-- Sign comparison between `x` and `witContinuousOptIndex` characterizes the sign of
`Ct * f(x)^2 - Ca * κB^4 * (Np * κI)^(2*(J-1))` when `0 < Np * κI < 1` and `1 ≤ J`. -/
private lemma numerator_sign_iff_le_lTilde {Ca Ct κB κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκB : κB ≠ 0) (hκI : 0 < κI) {Np J : ℕ}
    (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (hlt : (Np : ℝ) * κI < 1) (x : ℝ) :
    (x ≤ witContinuousOptIndex Ca Ct κI Np J ↔
      Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) ≤
        Ct * effectiveGainFReal κB κI x Np ^ 2) ∧
    (witContinuousOptIndex Ca Ct κI Np J ≤ x ↔
      Ct * effectiveGainFReal κB κI x Np ^ 2 ≤
        Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1))) := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hκB4 : 0 < κB ^ 4 := by positivity
  have hlhs_pos : 0 < Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) := by positivity
  have hrhs_pos : 0 < Ct * effectiveGainFReal κB κI x Np ^ 2 := by
    have := effectiveGainFReal_pos hκB hκI hNp x; positivity
  have hrpow_sq : (((Np : ℝ) * κI) ^ (2 * (x - 1))) ^ 2 =
      ((Np : ℝ) * κI) ^ (4 * (x - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    push_cast
    ring
  have h1 : Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      Ca * (κB ^ 4 * ((Np : ℝ) * κI) ^ ((2 * (J - 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]; ring
  have h2 : Ct * (κB ^ 2 * ((Np : ℝ) * κI) ^ (2 * (x - 1))) ^ 2 =
      Ct * (κB ^ 4 * ((Np : ℝ) * κI) ^ (4 * (x - 1))) := by
    rw [mul_pow, hrpow_sq]; ring
  have hlog_iff_le :
      Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) ≤ Ct * effectiveGainFReal κB κI x Np ^ 2 ↔
        Real.log (Ca / Ct) ≤ (4 * x - 2 * ((J : ℝ) + 1)) * Real.log ((Np : ℝ) * κI) := by
    rw [← Real.log_le_log_iff hlhs_pos hrhs_pos, effectiveGainFReal_def, h1, h2,
      Real.log_mul hCa.ne' (by positivity), Real.log_mul hCt.ne' (by positivity),
      Real.log_mul hκB4.ne' (by positivity), Real.log_mul hκB4.ne' (by positivity),
      Real.log_rpow hb, Real.log_rpow hb, Real.log_div hCa.ne' hCt.ne',
      Nat.cast_mul, Nat.cast_sub hJ]
    push_cast
    constructor <;> intro h <;> linarith
  have hlog_iff_ge :
      Ct * effectiveGainFReal κB κI x Np ^ 2 ≤ Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) ↔
        (4 * x - 2 * ((J : ℝ) + 1)) * Real.log ((Np : ℝ) * κI) ≤ Real.log (Ca / Ct) := by
    rw [← Real.log_le_log_iff hrhs_pos hlhs_pos, effectiveGainFReal_def, h1, h2,
      Real.log_mul hCa.ne' (by positivity), Real.log_mul hCt.ne' (by positivity),
      Real.log_mul hκB4.ne' (by positivity), Real.log_mul hκB4.ne' (by positivity),
      Real.log_rpow hb, Real.log_rpow hb, Real.log_div hCa.ne' hCt.ne',
      Nat.cast_mul, Nat.cast_sub hJ]
    push_cast
    constructor <;> intro h <;> linarith
  rw [witContinuousOptIndex_eq_four_log hκI hNp, hlog_iff_le, hlog_iff_ge]
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  constructor
  · rw [← sub_nonneg]
    have hrew1 : ((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) - x =
        (Real.log (Ca / Ct) - (4 * x - 2 * ((J : ℝ) + 1)) * Real.log ((Np : ℝ) * κI)) /
          (4 * Real.log ((Np : ℝ) * κI)) := by
      field_simp [hlog_neg.ne]; ring
    rw [hrew1, div_nonneg_iff]
    constructor
    · intro h
      rcases h with ⟨_, hpos⟩ | ⟨hnum_le, _⟩
      · linarith
      · linarith
    · intro h
      exact Or.inr ⟨sub_nonpos.mpr h, h4log.le⟩
  · rw [← sub_nonneg]
    have hrew2 : x - (((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI))) =
        ((4 * x - 2 * ((J : ℝ) + 1)) * Real.log ((Np : ℝ) * κI) - Real.log (Ca / Ct)) /
          (4 * Real.log ((Np : ℝ) * κI)) := by
      field_simp [hlog_neg.ne]; ring
    rw [hrew2, div_nonneg_iff]
    constructor
    · intro h
      rcases h with ⟨_, hpos⟩ | ⟨hnum_le, _⟩
      · linarith
      · linarith
    · intro h
      exact Or.inr ⟨sub_nonpos.mpr h, h4log.le⟩

/-- `witDenomGReal` is strictly decreasing on `(-∞, l̃]`. -/
theorem witDenomGReal_strictAntiOn_Iic {Ca Ct κB κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκB : κB ≠ 0) (hκI : 0 < κI) {Np J : ℕ}
    (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (hlt : (Np : ℝ) * κI < 1) :
    StrictAntiOn (fun x ↦ witDenomGReal Ca Ct κB κI x Np J)
      (Set.Iic (witContinuousOptIndex Ca Ct κI Np J)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) ?_ ?_
  · intro x _
    exact (hasDerivAt_witDenomGReal hκB hκI hNp J x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [(hasDerivAt_witDenomGReal hκB hκI hNp J x).deriv]
    have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
    have hfx_pos : 0 < effectiveGainFReal κB κI x Np := effectiveGainFReal_pos hκB hκI hNp x
    have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
    have hle_num :=
      (numerator_sign_iff_le_lTilde hCa hCt hκB hκI hNp hJ hlt x).1.mp hx.le
    have hstrict :
        Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) <
          Ct * effectiveGainFReal κB κI x Np ^ 2 := by
      refine lt_of_le_of_ne hle_num fun heq ↦ ?_
      have hge := (numerator_sign_iff_le_lTilde hCa hCt hκB hκI hNp hJ hlt x).2.mpr heq.ge
      linarith
    have hnum_pos :
        0 < Ct * effectiveGainFReal κB κI x Np ^ 2 -
          Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) := sub_pos.mpr hstrict
    have hfp_neg : 2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hfx_pos
    exact mul_neg_of_pos_of_neg (div_pos hnum_pos (by positivity)) hfp_neg

/-- `witDenomGReal` is strictly increasing on `[l̃, +∞)`. -/
theorem witDenomGReal_strictMonoOn_Ici {Ca Ct κB κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκB : κB ≠ 0) (hκI : 0 < κI) {Np J : ℕ}
    (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (hlt : (Np : ℝ) * κI < 1) :
    StrictMonoOn (fun x ↦ witDenomGReal Ca Ct κB κI x Np J)
      (Set.Ici (witContinuousOptIndex Ca Ct κI Np J)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro x _
    exact (hasDerivAt_witDenomGReal hκB hκI hNp J x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_witDenomGReal hκB hκI hNp J x).deriv]
    have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
    have hfx_pos : 0 < effectiveGainFReal κB κI x Np := effectiveGainFReal_pos hκB hκI hNp x
    have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
    have hge_num :=
      (numerator_sign_iff_le_lTilde hCa hCt hκB hκI hNp hJ hlt x).2.mp hx.le
    have hstrict :
        Ct * effectiveGainFReal κB κI x Np ^ 2 <
          Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) := by
      refine lt_of_le_of_ne hge_num fun heq ↦ ?_
      have hle := (numerator_sign_iff_le_lTilde hCa hCt hκB hκI hNp hJ hlt x).1.mpr heq.ge
      linarith
    have hnum_neg :
        Ct * effectiveGainFReal κB κI x Np ^ 2 -
          Ca * κB ^ 4 * ((Np : ℝ) * κI) ^ (2 * (J - 1)) < 0 := sub_neg.mpr hstrict
    have hfp_neg : 2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hfx_pos
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hnum_neg (by positivity)) hfp_neg

/-- Helper selecting the better integer index in `{l0, l1}` for WIT SNR. -/
noncomputable def witArgMaxPair (Ca Ct σSq κI : ℝ) (Na Np J l0 l1 : ℕ) : ℕ :=
  if gammaOpt Ca Ct σSq κI Na Np J l1 ≤ gammaOpt Ca Ct σSq κI Na Np J l0 then l0 else l1

/-- Definitional unfolding of `witArgMaxPair`. -/
theorem witArgMaxPair_def (Ca Ct σSq κI : ℝ) (Na Np J l0 l1 : ℕ) :
    witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 =
      if gammaOpt Ca Ct σSq κI Na Np J l1 ≤ gammaOpt Ca Ct σSq κI Na Np J l0 then l0 else l1 := by
  unfold witArgMaxPair; rfl

/-- Closed-form optimal AIRS deployment index `l₁⋆` maximizing WIT received SNR `γ(l)` over
`l ∈ {1, ..., J}` across Cases I (`Ca < Ct`), II (`Ca = Ct`), and III (`Ca > Ct`). -/
noncomputable def witOptimalIndex (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) : ℕ :=
  if J ≤ 1 then 1
  else if Ca < Ct then
    if (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) then J
    else
      witArgMaxPair Ca Ct σSq κI Na Np J
        (Nat.floor (witContinuousOptIndex Ca Ct κI Np J))
        (Nat.ceil (witContinuousOptIndex Ca Ct κI Np J))
  else if Ca = Ct then
    witArgMaxPair Ca Ct σSq κI Na Np J ((J + 1) / 2) ((J + 2) / 2)
  else
    if (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) then 1
    else
      witArgMaxPair Ca Ct σSq κI Na Np J
        (Nat.floor (witContinuousOptIndex Ca Ct κI Np J))
        (Nat.ceil (witContinuousOptIndex Ca Ct κI Np J))

/-- Definitional unfolding of `witOptimalIndex`. -/
theorem witOptimalIndex_def (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    witOptimalIndex Ca Ct σSq κI Na Np J =
      if J ≤ 1 then 1
      else if Ca < Ct then
        if (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) then J
        else
          witArgMaxPair Ca Ct σSq κI Na Np J
            (Nat.floor (witContinuousOptIndex Ca Ct κI Np J))
            (Nat.ceil (witContinuousOptIndex Ca Ct κI Np J))
      else if Ca = Ct then
        witArgMaxPair Ca Ct σSq κI Na Np J ((J + 1) / 2) ((J + 2) / 2)
      else
        if (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) then 1
        else
          witArgMaxPair Ca Ct σSq κI Na Np J
            (Nat.floor (witContinuousOptIndex Ca Ct κI Np J))
            (Nat.ceil (witContinuousOptIndex Ca Ct κI Np J)) := by
  unfold witOptimalIndex; rfl

/-- In Case II (`Ca = Ct` with `2 ≤ J`), `(J + 1) / 2` and `(J + 2) / 2` coincide with
`Nat.floor (((J : ℝ) + 1) / 2)` and `Nat.ceil (((J : ℝ) + 1) / 2)`, matching Proposition 1
(`arg max_{l ∈ {⌊(J+1)/2⌋, ⌈(J+1)/2⌉}} γ(l)`). -/
theorem witOptimalIndex_eq_floor_ceil_case2 (Ca Ct σSq κI : ℝ) (Na Np : ℕ)
    {J : ℕ} (hJ : 2 ≤ J) (heq : Ca = Ct) :
    witOptimalIndex Ca Ct σSq κI Na Np J =
      witArgMaxPair Ca Ct σSq κI Na Np J
        (Nat.floor (((J : ℝ) + 1) / 2)) (Nat.ceil (((J : ℝ) + 1) / 2)) := by
  have hfl : (J + 1) / 2 = Nat.floor (((J : ℝ) + 1) / 2) := by
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    rcases Nat.even_or_odd' J with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega]
      push_cast
      constructor <;> linarith
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      push_cast
      constructor <;> linarith
  have hce : (J + 2) / 2 = Nat.ceil (((J : ℝ) + 1) / 2) := by
    symm
    rw [Nat.ceil_eq_iff (by omega)]
    rcases Nat.even_or_odd' J with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 2) / 2 = k + 1 by omega]
      push_cast
      constructor <;> linarith
    · rw [show (2 * k + 1 + 2) / 2 = k + 1 by omega]
      push_cast
      constructor <;> linarith
  simp only [witOptimalIndex_def, show ¬ J ≤ 1 by omega, heq, lt_irrefl, ↓reduceIte, hfl, hce]

private lemma case1_threshold_iff_le_lTilde {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) :
    (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) ↔
      (J : ℝ) ≤ witContinuousOptIndex Ca Ct κI Np J := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have h2J1 : 0 < 2 * ((J : ℝ) - 1) := by positivity
  have hratio_pos : 0 < Ca / Ct := div_pos hCa hCt
  have hrpow_pos : 0 < (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) :=
    Real.rpow_pos_of_pos hratio_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hκI,
    ← Real.log_le_log_iff hrpow_pos hb, Real.log_rpow hratio_pos,
    witContinuousOptIndex_eq_four_log hκI hNp]
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  have hmul : (1 / (2 * ((J : ℝ) - 1))) * Real.log (Ca / Ct) ≤ Real.log ((Np : ℝ) * κI) ↔
      Real.log (Ca / Ct) ≤ 2 * ((J : ℝ) - 1) * Real.log ((Np : ℝ) * κI) := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h2J1]
    constructor <;> intro h <;> linarith
  rw [hmul]
  conv_rhs => rw [← sub_nonneg]
  have hrew : ((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) - (J : ℝ) =
      (Real.log (Ca / Ct) - 2 * ((J : ℝ) - 1) * Real.log ((Np : ℝ) * κI)) /
        (4 * Real.log ((Np : ℝ) * κI)) := by
    field_simp [hlog_neg.ne]; ring
  rw [hrew, div_nonneg_iff]
  constructor
  · intro h
    exact Or.inr ⟨sub_nonpos.mpr h, h4log.le⟩
  · intro h
    rcases h with ⟨_, hpos⟩ | ⟨hnum_le, _⟩
    · linarith
    · linarith

private lemma case3_threshold_iff_lTilde_le {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) :
    (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ) ↔
      witContinuousOptIndex Ca Ct κI Np J ≤ 1 := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have h2J1 : 0 < 2 * ((J : ℝ) - 1) := by positivity
  have hratio_pos : 0 < Ct / Ca := div_pos hCt hCa
  have hrpow_pos : 0 < (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) :=
    Real.rpow_pos_of_pos hratio_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hκI,
    ← Real.log_le_log_iff hrpow_pos hb, Real.log_rpow hratio_pos,
    witContinuousOptIndex_eq_four_log hκI hNp]
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  have hlog_inv : Real.log (Ct / Ca) = -Real.log (Ca / Ct) := by
    rw [← inv_div Ca Ct, Real.log_inv]
  rw [hlog_inv]
  have hmul : (1 / (2 * ((J : ℝ) - 1))) * (-Real.log (Ca / Ct)) ≤ Real.log ((Np : ℝ) * κI) ↔
      -Real.log (Ca / Ct) ≤ 2 * ((J : ℝ) - 1) * Real.log ((Np : ℝ) * κI) := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h2J1]
    constructor <;> intro h <;> linarith
  rw [hmul]
  conv_rhs => rw [← sub_nonneg]
  have hrew : (1 : ℝ) - (((J : ℝ) + 1) / 2 + Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI))) =
      ((-2 * ((J : ℝ) - 1)) * Real.log ((Np : ℝ) * κI) - Real.log (Ca / Ct)) /
        (4 * Real.log ((Np : ℝ) * κI)) := by
    field_simp [hlog_neg.ne]; ring
  rw [hrew, div_nonneg_iff]
  constructor
  · intro h
    exact Or.inr ⟨by linarith, h4log.le⟩
  · intro h
    rcases h with ⟨_, hpos⟩ | ⟨hnum_le, _⟩
    · linarith
    · linarith

private lemma witContinuousOptIndex_bounds_of_interior {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1)
    (hnot1 : ¬(Ca < Ct ∧ (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)))
    (hnot3 : ¬(Ct < Ca ∧ (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ))) :
    (1 : ℝ) < witContinuousOptIndex Ca Ct κI Np J ∧
      witContinuousOptIndex Ca Ct κI Np J < (J : ℝ) := by
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := log_prod_Np_kappaI_neg hκI hNp hlt
  have h4log : 4 * Real.log ((Np : ℝ) * κI) < 0 := by linarith
  have hJ_real : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hlT_eq := witContinuousOptIndex_eq_four_log (Ca := Ca) (Ct := Ct) hκI hNp J
  rcases lt_trichotomy Ca Ct with hlt_ab | heq_ab | hgt_ab
  · have hltJ : witContinuousOptIndex Ca Ct κI Np J < (J : ℝ) := by
      by_contra hge
      push Not at hge
      exact hnot1 ⟨hlt_ab, (case1_threshold_iff_le_lTilde hCa hCt hκI hNp hJ hlt).mpr hge⟩
    have hlog_ab : Real.log (Ca / Ct) < 0 :=
      Real.log_neg (div_pos hCa hCt) ((div_lt_one hCt).mpr hlt_ab)
    have hterm : 0 < Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) :=
      div_pos_of_neg_of_neg hlog_ab h4log
    refine ⟨?_, hltJ⟩
    linarith
  · rw [heq_ab, witContinuousOptIndex_def, div_self hCt.ne', Real.log_one, zero_div, add_zero]
    constructor <;> linarith
  · have hgt1 : (1 : ℝ) < witContinuousOptIndex Ca Ct κI Np J := by
      by_contra hle
      push Not at hle
      exact hnot3 ⟨hgt_ab, (case3_threshold_iff_lTilde_le hCa hCt hκI hNp hJ hlt).mpr hle⟩
    have hlog_ab : 0 < Real.log (Ca / Ct) :=
      Real.log_pos ((one_lt_div hCt).mpr hgt_ab)
    have hterm : Real.log (Ca / Ct) / (4 * Real.log ((Np : ℝ) * κI)) < 0 :=
      div_neg_of_pos_of_neg hlog_ab h4log
    refine ⟨hgt1, ?_⟩
    linarith

private lemma witArgMaxPair_bounds {Ca Ct σSq κI : ℝ} {Na Np J l0 l1 : ℕ}
    (hl0 : 1 ≤ l0) (hl01 : l0 ≤ l1) (hl1 : l1 ≤ J) :
    1 ≤ witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 ∧
      witArgMaxPair Ca Ct σSq κI Na Np J l0 l1 ≤ J := by
  rw [witArgMaxPair_def]
  split_ifs <;> omega

private lemma witArgMaxPair_ge_of_le_max {Ca Ct σSq κI : ℝ} {Na Np J l l0 l1 : ℕ}
    (hbound : gammaOpt Ca Ct σSq κI Na Np J l ≤
      max (gammaOpt Ca Ct σSq κI Na Np J l0) (gammaOpt Ca Ct σSq κI Na Np J l1)) :
    gammaOpt Ca Ct σSq κI Na Np J l ≤
      gammaOpt Ca Ct σSq κI Na Np J (witArgMaxPair Ca Ct σSq κI Na Np J l0 l1) := by
  rw [witArgMaxPair_def]
  split_ifs with hcmp
  · exact hbound.trans (max_le le_rfl hcmp)
  · exact hbound.trans (max_le (le_of_not_ge hcmp) le_rfl)

private lemma witArgMaxPair_global_max_of_bracket {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J l l0 l1 : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hl : 1 ≤ l) (hlJ : l ≤ J) (hl0 : 1 ≤ l0) (hl01 : l0 ≤ l1) (hl1 : l1 ≤ J)
    (hfl : (l0 : ℝ) ≤ witContinuousOptIndex Ca Ct κI Np J)
    (hce : witContinuousOptIndex Ca Ct κI Np J ≤ (l1 : ℝ))
    (hgap : ∀ k : ℕ, l0 < k → l1 ≤ k) :
    gammaOpt Ca Ct σSq κI Na Np J l ≤
      gammaOpt Ca Ct σSq κI Na Np J (witArgMaxPair Ca Ct σSq κI Na Np J l0 l1) := by
  have hJ : 1 ≤ J := hl.trans hlJ
  have hanti := witDenomGReal_strictAntiOn_Iic hCa hCt (one_ne_zero (α := ℝ)) hκI hNp hJ hlt
  have hmono := witDenomGReal_strictMonoOn_Ici hCa hCt (one_ne_zero (α := ℝ)) hκI hNp hJ hlt
  refine witArgMaxPair_ge_of_le_max ?_
  rcases le_or_gt l l0 with hle0 | hgt0
  · refine le_trans ?_ (le_max_left _ _)
    rw [gammaOpt_le_gammaOpt_iff_witDenomG_le hCa hCt hσ (one_ne_zero (α := ℝ)) hκI
      hNa hNp hl hlJ hl0 (hl01.trans hl1),
      ← witDenomGReal_natCast Ca Ct 1 κI Np J hl0,
      ← witDenomGReal_natCast Ca Ct 1 κI Np J hl]
    exact hanti.antitoneOn (le_trans (by exact_mod_cast hle0) hfl) hfl (by exact_mod_cast hle0)
  · have hge1 : l1 ≤ l := hgap l hgt0
    refine le_trans ?_ (le_max_right _ _)
    rw [gammaOpt_le_gammaOpt_iff_witDenomG_le hCa hCt hσ (one_ne_zero (α := ℝ)) hκI
      hNa hNp hl hlJ (hl0.trans hl01) hl1,
      ← witDenomGReal_natCast Ca Ct 1 κI Np J (hl0.trans hl01),
      ← witDenomGReal_natCast Ca Ct 1 κI Np J hl]
    exact hmono.monotoneOn hce (hce.trans (by exact_mod_cast hge1)) (by exact_mod_cast hge1)

/-- The closed-form optimal WIT deployment index `l₁⋆` lies in `{1, ..., J}`. -/
theorem witOptimalIndex_mem_Icc {Ca Ct σSq κI : ℝ} (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI)
    {Na Np J : ℕ} (hJ : 1 ≤ J) (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1) :
    1 ≤ witOptimalIndex Ca Ct σSq κI Na Np J ∧ witOptimalIndex Ca Ct σSq κI Na Np J ≤ J := by
  rw [witOptimalIndex_def]
  by_cases hJ1 : J ≤ 1
  · rw [ite_eq_left hJ1]; omega
  · rw [ite_eq_right hJ1]
    have hJ2 : 2 ≤ J := by omega
    by_cases hlt_ab : Ca < Ct
    · rw [ite_eq_left hlt_ab]
      by_cases hthr : (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)
      · rw [ite_eq_left hthr]; omega
      · rw [ite_eq_right hthr]
        have ⟨hgt1, hltJ⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp hJ2 hlt
          (fun h ↦ hthr h.2) (fun h ↦ by linarith [h.1])
        exact witArgMaxPair_bounds (Nat.le_floor (by exact_mod_cast hgt1.le))
          (Nat.floor_le_ceil _) (Nat.ceil_le.mpr hltJ.le)
    · rw [ite_eq_right hlt_ab]
      by_cases heq_ab : Ca = Ct
      · rw [ite_eq_left heq_ab]
        exact witArgMaxPair_bounds (by omega) (by omega) (by omega)
      · rw [ite_eq_right heq_ab]
        have hgt_ab : Ct < Ca := lt_of_le_of_ne (not_lt.mp hlt_ab) (Ne.symm heq_ab)
        by_cases hthr : (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)
        · rw [ite_eq_left hthr]; omega
        · rw [ite_eq_right hthr]
          have ⟨hgt1, hltJ⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp hJ2 hlt
            (fun h ↦ hlt_ab h.1) (fun h ↦ hthr h.2)
          exact witArgMaxPair_bounds (Nat.le_floor (by exact_mod_cast hgt1.le))
            (Nat.floor_le_ceil _) (Nat.ceil_le.mpr hltJ.le)

/-- Proposition 1 (`Proposition: WIT`): `witOptimalIndex` globally maximizes `gammaOpt` over all
candidate AIRS deployment indices `l ∈ {1, ..., J}`. -/
theorem witOptimalIndex_global_max {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J l : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hl : 1 ≤ l) (hlJ : l ≤ J) :
    gammaOpt Ca Ct σSq κI Na Np J l ≤
      gammaOpt Ca Ct σSq κI Na Np J (witOptimalIndex Ca Ct σSq κI Na Np J) := by
  have hJ : 1 ≤ J := hl.trans hlJ
  by_cases hJ1 : J ≤ 1
  · have hl_eq : l = 1 := by omega
    have hopt_eq : witOptimalIndex Ca Ct σSq κI Na Np J = 1 := by
      rw [witOptimalIndex_def, ite_eq_left hJ1]
    rw [hl_eq, hopt_eq]
  · have hJ2 : 2 ≤ J := by omega
    have hanti := witDenomGReal_strictAntiOn_Iic hCa hCt (one_ne_zero (α := ℝ)) hκI hNp hJ hlt
    have hmono := witDenomGReal_strictMonoOn_Ici hCa hCt (one_ne_zero (α := ℝ)) hκI hNp hJ hlt
    rw [witOptimalIndex_def, ite_eq_right hJ1]
    by_cases hlt_ab : Ca < Ct
    · rw [ite_eq_left hlt_ab]
      by_cases hthr : (Ca / Ct) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)
      · rw [ite_eq_left hthr]
        have hJ_le : (J : ℝ) ≤ witContinuousOptIndex Ca Ct κI Np J :=
          (case1_threshold_iff_le_lTilde hCa hCt hκI hNp hJ2 hlt).mp hthr
        rw [gammaOpt_le_gammaOpt_iff_witDenomG_le hCa hCt hσ (one_ne_zero (α := ℝ)) hκI hNa hNp
          hl hlJ hJ le_rfl,
          ← witDenomGReal_natCast Ca Ct 1 κI Np J hJ, ← witDenomGReal_natCast Ca Ct 1 κI Np J hl]
        exact hanti.antitoneOn (le_trans (by exact_mod_cast hlJ) hJ_le) hJ_le
          (by exact_mod_cast hlJ)
      · rw [ite_eq_right hthr]
        have ⟨hgt1, hltJ⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp hJ2 hlt
          (fun h ↦ hthr h.2) (fun h ↦ by linarith [h.1])
        set lTilde := witContinuousOptIndex Ca Ct κI Np J
        refine witArgMaxPair_global_max_of_bracket hCa hCt hσ hκI hNa hNp hlt hl hlJ
          (Nat.le_floor (by exact_mod_cast hgt1.le)) (Nat.floor_le_ceil _)
          (Nat.ceil_le.mpr hltJ.le) (Nat.floor_le (by linarith)) (Nat.le_ceil lTilde)
          fun k hk ↦ Nat.ceil_le.mpr
            (lt_of_lt_of_le (Nat.lt_floor_add_one lTilde) (by exact_mod_cast hk)).le
    · rw [ite_eq_right hlt_ab]
      by_cases heq_ab : Ca = Ct
      · rw [ite_eq_left heq_ab]
        have hlT_mid : witContinuousOptIndex Ca Ct κI Np J = ((J : ℝ) + 1) / 2 := by
          rw [witContinuousOptIndex_def, heq_ab, div_self hCt.ne', Real.log_one, zero_div, add_zero]
        have hfl_le : (((J + 1) / 2 : ℕ) : ℝ) ≤ witContinuousOptIndex Ca Ct κI Np J := by
          rw [hlT_mid]
          have hmul2 : ((J + 1) / 2) * 2 ≤ J + 1 := Nat.div_mul_le_self (J + 1) 2
          have hcast : (((J + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast hmul2
          push_cast at hcast; linarith
        have hce_ge : witContinuousOptIndex Ca Ct κI Np J ≤ (((J + 2) / 2 : ℕ) : ℝ) := by
          rw [hlT_mid]
          have hcast : ((J + 1 : ℕ) : ℝ) ≤ 2 * (((J + 2) / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : J + 1 ≤ 2 * ((J + 2) / 2))
          push_cast at hcast; linarith
        exact witArgMaxPair_global_max_of_bracket hCa hCt hσ hκI hNa hNp hlt hl hlJ
          (by omega) (by omega) (by omega) hfl_le hce_ge (fun k hk ↦ by omega)
      · rw [ite_eq_right heq_ab]
        have hgt_ab : Ct < Ca := lt_of_le_of_ne (not_lt.mp hlt_ab) (Ne.symm heq_ab)
        by_cases hthr : (Ct / Ca) ^ ((1 : ℝ) / (2 * ((J : ℝ) - 1))) * κI⁻¹ ≤ (Np : ℝ)
        · rw [ite_eq_left hthr]
          have h1_ge : witContinuousOptIndex Ca Ct κI Np J ≤ 1 :=
            (case3_threshold_iff_lTilde_le hCa hCt hκI hNp hJ2 hlt).mp hthr
          have hl_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
          rw [gammaOpt_le_gammaOpt_iff_witDenomG_le hCa hCt hσ (one_ne_zero (α := ℝ)) hκI hNa hNp
            hl hlJ le_rfl hJ,
            ← witDenomGReal_natCast Ca Ct 1 κI Np J le_rfl,
            ← witDenomGReal_natCast Ca Ct 1 κI Np J hl, Nat.cast_one]
          exact hmono.monotoneOn h1_ge (h1_ge.trans hl_real) hl_real
        · rw [ite_eq_right hthr]
          have ⟨hgt1, hltJ⟩ := witContinuousOptIndex_bounds_of_interior hCa hCt hκI hNp hJ2 hlt
            (fun h ↦ hlt_ab h.1) (fun h ↦ hthr h.2)
          set lTilde := witContinuousOptIndex Ca Ct κI Np J
          refine witArgMaxPair_global_max_of_bracket hCa hCt hσ hκI hNa hNp hlt hl hlJ
            (Nat.le_floor (by exact_mod_cast hgt1.le)) (Nat.floor_le_ceil _)
            (Nat.ceil_le.mpr hltJ.le) (Nat.floor_le (by linarith)) (Nat.le_ceil lTilde)
            fun k hk ↦ Nat.ceil_le.mpr
              (lt_of_lt_of_le (Nat.lt_floor_add_one lTilde) (by exact_mod_cast hk)).le

/-- Joint optimality of `witOptimalIndex` and optimal BS/IRS beamforming over all feasible
`(l, η, θ, w)`. -/
theorem receivedSnr_le_gammaOpt_witOptimal {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 < Pa) (hPt : 0 < Pt) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {J l Na Np M : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hM : 1 ≤ M)
    (hlt : (Np : ℝ) * κI < 1) (hl : 1 ≤ l) (hlJ : l ≤ J)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (hη : airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η ≤
      gammaOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J
        (witOptimalIndex (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J) :=
  (receivedSnr_le_gammaOpt hσ hPa.le hl hlJ hh hsIn hsOut θ w η hη hw).trans
    (witOptimalIndex_global_max (channelConstCa_pos hPa hNa hκU)
      (channelConstCt_pos hPt hM hκB) hσ hκI hNa hNp hlt hl hlJ)

end WitOptimalIndex

end Papers.arxiv_2301_05469
