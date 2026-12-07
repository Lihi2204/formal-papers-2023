module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v2),
   https://arxiv.org/abs/2301.05469v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_05469.AllPassiveBenchmark
public import Papers.arxiv_2301_05469.WitOptimization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wireless Power Transfer (WPT) Active-IRS Deployment Optimization

This module formalizes the WPT active-IRS deployment optimization problem (P2), the strict
monotonicity of the harvested power `Q(l)` with respect to the active-IRS index `l` proving that
deploying the active IRS at the final surface `l₂⋆ = J` is globally optimal, the large-$N_p$
asymptotic scaling of `Q(l)`, and analytical performance comparisons against the middle-deployment
benchmark (Scheme 1) and all-passive-IRS benchmark (Scheme 2) for `arXiv:2301.05469v2` under
standard Lean axioms.

## Main declarations

* **Effective-gain reformulation and continuous derivative**: `powerOpt_eq_effectiveGainF`,
  `powerOptReal`, `powerOptReal_def`, `powerOptReal_natCast`, `hasDerivAt_powerOptReal`,
  `powerOpt_deriv_paperEq_counterexample`, `strictMono_powerOptReal`.
* **Global optimality of `l₂⋆ = J` (Proposition 2)**: `wptOptimalIndex`, `wptOptimalIndex_def`,
  `powerOpt_strictMono`, `powerOpt_le_powerOpt_J`, `receivedPowerWpt_le_powerOpt_J`.
* **Large-$N_p$ harvested-power scaling**: `tendsto_powerOpt_ratio_of_one_lt`, `powerOpt_one_eq`,
  `tendsto_powerOpt_one_ratio`, `powerOpt_asymptotic_one_paperEq_counterexample`,
  `powerOpt_le_asymptotic`, `powerOpt_isBigO`.
* **WPT benchmark comparisons**: `powerOptimalAirs`, `powerOptimalAirs_def`, `powerOptimalAirs_eq`,
  `powerMidAirs`, `powerMidAirs_def`, `powerMidAirs_eq`, `wptMidResidualRho1`,
  `wptMidResidualRho1_def`, `powerOptimalAirs_div_powerMidAirs_eq`,
  `wptMidResidualRho1_paperEq_counterexample`, `tendsto_powerOptimalAirs_div_powerMidAirs`,
  `wptMidHighSnrRatio_strictMono_J`, `wptMidHighSnrRatio_strictAnti_Np`,
  `wptAllPassiveResidualRho2`, `wptAllPassiveResidualRho2_def`,
  `powerOptimalAirs_div_powerPassive_eq`, `tendsto_powerOptimalAirs_div_powerPassive`,
  `wptPassiveHighSnrRatio_strictAnti_Np`, `wptHighSnrOutperformsAllPassive_iff`,
  `powerPassive_lt_powerOptimalAirs_eventually_of_lt`.

## Source correspondence

Corresponds to Sections IV.A (asymptotic scaling), IV.B, IV.C, and IV.D of
`Deployment_CL_final.tex` (`arXiv:2301.05469v2`):
* Equation (26): `tendsto_powerOpt_ratio_of_one_lt`, `powerOpt_one_eq`,
  `tendsto_powerOpt_one_ratio`, `powerOpt_asymptotic_one_paperEq_counterexample`,
  `powerOpt_le_asymptotic`, `powerOpt_isBigO`.
* Equation (27): `powerOpt_eq_effectiveGainF`.
* Proposition 2: `hasDerivAt_powerOptReal`, `wptOptimalIndex`,
  `powerOpt_strictMono`, `powerOpt_le_powerOpt_J`, `receivedPowerWpt_le_powerOpt_J`.
* Equations (28)--(33) and Section IV.D.1/IV.D.2 monotonicity: `powerOptimalAirs`,
  `powerOptimalAirs_eq`, `powerMidAirs`, `powerMidAirs_eq`, `wptMidResidualRho1`,
  `powerOptimalAirs_div_powerMidAirs_eq`, `tendsto_powerOptimalAirs_div_powerMidAirs`,
  `wptMidHighSnrRatio_strictMono_J`, `wptMidHighSnrRatio_strictAnti_Np`,
  `wptAllPassiveResidualRho2`, `powerOptimalAirs_div_powerPassive_eq`,
  `tendsto_powerOptimalAirs_div_powerPassive`, `wptPassiveHighSnrRatio_strictAnti_Np`,
  `wptHighSnrOutperformsAllPassive_iff`, `powerPassive_lt_powerOptimalAirs_eventually_of_lt`.

## Formalization Notes

* Equation (26) (`\label{Eq:power-Np}`, lines 390--393 of `Deployment_CL_final.tex`,
  `arXiv:2301.05469v2`): at $l = 1$, $(N_p \kappa_I)^{2(l-1)} = 1$, so both terms in the
  numerator of $Q(1)$ scale as $(N_p \kappa_I)^{2(J-1)}$ while the denominator is $C_t +
  \sigma^2$; consequently $Q(1) / (C_a N_a (N_p \kappa_I)^{2(J-1)}) \to (C_t N_a + \sigma^2) /
  (N_a (C_t + \sigma^2)) \neq 1$ when $N_a \neq 1$ and $\sigma^2 > 0$. Verified by
  `powerOpt_one_eq`, `tendsto_powerOpt_one_ratio`, and
  `powerOpt_asymptotic_one_paperEq_counterexample`, while the big-O scaling
  $Q(l) = \mathcal{O}(N_p^{2(J-l)})$ holds uniformly for all $1 \le l \le J$ via
  `powerOpt_le_asymptotic` and `powerOpt_isBigO`.
* Proof of Proposition 2 (`\label{Proposition: WPT}`, line 421 of `Deployment_CL_final.tex`,
  `arXiv:2301.05469v2`): the derivative numerator writes $C_t^2 N_a f^2(l) + 2 C_t \sigma^2 f(l) +
  \sigma^4 \kappa_B^2$ instead of $C_t^2 N_a f^2(l) + 2 C_t \sigma^2 \kappa_B^2 f(l) + \sigma^4
  \kappa_B^4$ (omitting a factor of $\kappa_B^2$ on the last two terms). Verified by
  `hasDerivAt_powerOptReal` and `powerOpt_deriv_paperEq_counterexample`.
* Equation (30) (`\label{NEq:power-optimal-mid}`, lines 478--481 of `Deployment_CL_final.tex`,
  `arXiv:2301.05469v2`): the numerator of $\rho_1$ writes $(1 - N_p \kappa_I)^{J-1}$ instead of
  $1 - (N_p \kappa_I)^{J-1}$. Verified by `powerOptimalAirs_div_powerMidAirs_eq` and
  `wptMidResidualRho1_paperEq_counterexample`.
-/

public section

namespace Papers.arxiv_2301_05469

open Asymptotics Filter Topology
open scoped BigOperators

/-! ### Private Algebraic and Limit Helpers -/

section PrivateHelpers

private lemma tendsto_natCast_mul_pow_neg_atTop_wpt {κI : ℝ} (hκI : 0 < κI) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun Np : ℕ ↦ (((Np : ℝ) * κI) ^ k)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Np : ℕ ↦ (Np : ℝ) * κI) atTop atTop :=
    Tendsto.atTop_mul_const hκI tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun Np : ℕ ↦ ((Np : ℝ) * κI) ^ k) atTop atTop :=
    (tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hk)).comp h1
  exact tendsto_inv_atTop_zero.comp h2

end PrivateHelpers

/-! ### 1. Effective-Gain Reformulation (Eq. 27) and Continuous Derivative -/

section WptEffectiveGain

/-- Exact reformulation of `powerOpt` in terms of `effectiveGainF` (Equation 27). -/
theorem powerOpt_eq_effectiveGainF (Ca Ct σSq κB κI : ℝ) (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Na Np J l : ℕ} (hNp : 1 ≤ Np) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    powerOpt Ca Ct σSq κI Na Np J l =
      (Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
          (Ct * (Na : ℝ) * effectiveGainF κB κI Np l + σSq * κB ^ 2)) /
        ((Ct / κB ^ 2) * effectiveGainF κB κI Np l ^ 2 + σSq * effectiveGainF κB κI Np l) := by
  have hb : (Np : ℝ) * κI ≠ 0 := (mul_pos (Nat.cast_pos.mpr hNp) hκI).ne'
  have hκB2 : κB ^ 2 ≠ 0 := pow_ne_zero 2 hκB
  have hpow_l : ((Np : ℝ) * κI) ^ (2 * (l - 1)) ≠ 0 := pow_ne_zero _ hb
  have hpow_split : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [powerOpt_def, effectiveGainF_def, hpow_split]
  field_simp [hκB2, hpow_l]

/-- Continuous relaxation `Q(x)` on `x ∈ ℝ` of the WPT harvested power objective. -/
noncomputable def powerOptReal (Ca Ct σSq κB κI x : ℝ) (Na Np J : ℕ) : ℝ :=
  (Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
      (Ct * (Na : ℝ) * effectiveGainFReal κB κI x Np + σSq * κB ^ 2)) /
    ((Ct / κB ^ 2) * effectiveGainFReal κB κI x Np ^ 2 + σSq * effectiveGainFReal κB κI x Np)

/-- Definitional unfolding of `powerOptReal`. -/
theorem powerOptReal_def (Ca Ct σSq κB κI x : ℝ) (Na Np J : ℕ) :
    powerOptReal Ca Ct σSq κB κI x Na Np J =
      (Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
          (Ct * (Na : ℝ) * effectiveGainFReal κB κI x Np + σSq * κB ^ 2)) /
        ((Ct / κB ^ 2) * effectiveGainFReal κB κI x Np ^ 2 +
          σSq * effectiveGainFReal κB κI x Np) := by rfl

/-- `powerOptReal` agrees with `powerOpt` at natural-number indices `1 ≤ l ≤ J`. -/
theorem powerOptReal_natCast (Ca Ct σSq κB κI : ℝ) (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Na Np J l : ℕ} (hNp : 1 ≤ Np) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    powerOptReal Ca Ct σSq κB κI (l : ℝ) Na Np J = powerOpt Ca Ct σSq κI Na Np J l := by
  rw [powerOptReal_def, effectiveGainFReal_natCast κB κI Np hl,
    ← powerOpt_eq_effectiveGainF Ca Ct σSq κB κI hκB hκI hNp hl hlJ]

/-- Derivative of `powerOptReal` with respect to `x` (repaired proof of Proposition 2, line 421,
with the missing `κB ^ 2` factor on the last two numerator terms restored):
`d/dx Q(x) = -Ca * (Np * κI)^(2*(J-1)) *`
`((Ct^2 * Na * f(x)^2 + 2 * Ct * σ² * κB^2 * f(x) + σ⁴ * κB^4) /`
`(κB^2 * ((Ct / κB^2) * f(x)^2 + σ² * f(x))^2)) * f'(x)`. -/
theorem hasDerivAt_powerOptReal {Ca Ct σSq κB κI : ℝ}
    (hCt : 0 < Ct) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Na Np : ℕ} (hNp : 1 ≤ Np) (J : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ powerOptReal Ca Ct σSq κB κI t Na Np J)
      (-Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
        ((Ct ^ 2 * (Na : ℝ) * effectiveGainFReal κB κI x Np ^ 2 +
            2 * Ct * σSq * κB ^ 2 * effectiveGainFReal κB κI x Np + σSq ^ 2 * κB ^ 4) /
          (κB ^ 2 * ((Ct / κB ^ 2) * effectiveGainFReal κB κI x Np ^ 2 +
            σSq * effectiveGainFReal κB κI x Np) ^ 2)) *
        (2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np)) x := by
  let f : ℝ → ℝ := fun t ↦ effectiveGainFReal κB κI t Np
  let fp : ℝ := 2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np
  have hf : HasDerivAt f fp x := hasDerivAt_effectiveGainFReal hκI hNp x
  have hfx_pos : 0 < f x := effectiveGainFReal_pos hκB hκI hNp x
  have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
  let u : ℝ → ℝ := fun t ↦ Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
    (Ct * (Na : ℝ) * f t + σSq * κB ^ 2)
  let up : ℝ := Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) * (Ct * (Na : ℝ) * fp)
  let v : ℝ → ℝ := fun t ↦ (Ct / κB ^ 2) * f t ^ 2 + σSq * f t
  let vp : ℝ := (Ct / κB ^ 2) * (2 * f x * fp) + σSq * fp
  have hu : HasDerivAt u up x :=
    (((hf.const_mul (Ct * (Na : ℝ))).add_const (σSq * κB ^ 2)).const_mul
      (Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1))))
  have hfsq : HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * fp) x := by
    convert hf.mul hf using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · ring
  have hv : HasDerivAt v vp x :=
    (hfsq.const_mul (Ct / κB ^ 2)).add (hf.const_mul σSq)
  have hv_ne : v x ≠ 0 := by dsimp only [v]; positivity
  have hquot := hu.div hv hv_ne
  convert hquot using 1
  · ext t; exact powerOptReal_def Ca Ct σSq κB κI t Na Np J
  · dsimp only [u, up, v, vp, f, fp]
    field_simp [hκB2.ne', hv_ne]
    ring

/-- Concrete witness (`Ca = Ct = σ² = 1, κB = 2, κI = 1/2, Na = Np = J = 1, x = 1`) showing
that omitting the `κB ^ 2` factor on the last two numerator terms in the derivative of
`powerOptReal` yields a different value (`(7 / 8) * log 2` vs `2 * log 2`). -/
theorem powerOpt_deriv_paperEq_counterexample :
    deriv (fun t ↦ powerOptReal 1 1 1 2 (1 / 2) t 1 1 1) 1 ≠
      -1 * ((1 : ℝ) * (1 / 2)) ^ (2 * (1 - 1)) *
        ((1 ^ 2 * (1 : ℝ) * effectiveGainFReal 2 (1 / 2) 1 1 ^ 2 +
            2 * 1 * 1 * effectiveGainFReal 2 (1 / 2) 1 1 + 1 ^ 2 * 2 ^ 2) /
          (2 ^ 2 * ((1 / 2 ^ 2) * effectiveGainFReal 2 (1 / 2) 1 1 ^ 2 +
            1 * effectiveGainFReal 2 (1 / 2) 1 1) ^ 2)) *
        (2 * Real.log ((1 : ℝ) * (1 / 2)) * effectiveGainFReal 2 (1 / 2) 1 1) := by
  rw [(hasDerivAt_powerOptReal one_pos one_pos (by norm_num) (by norm_num) le_rfl 1 1).deriv]
  have hf1 : effectiveGainFReal 2 (1 / 2) 1 1 = 4 := by
    rw [effectiveGainFReal_def]; norm_num
  have hlog_ne : Real.log ((1 : ℝ) * (1 / 2)) ≠ 0 :=
    (Real.log_neg (by norm_num) (by norm_num)).ne
  rw [hf1]
  intro heq
  have hlin : (2 : ℝ) * Real.log ((1 : ℝ) * (1 / 2)) =
      (7 / 8 : ℝ) * Real.log ((1 : ℝ) * (1 / 2)) := by
    linarith [heq]
  exact hlog_ne (by linarith)

/-- `powerOptReal` is strictly increasing on `ℝ` when `0 < Np * κI < 1` and `Ca, Ct, σ² > 0`. -/
theorem strictMono_powerOptReal {Ca Ct σSq κB κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI)
    {Na Np : ℕ} (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1) (J : ℕ) :
    StrictMono (fun x ↦ powerOptReal Ca Ct σSq κB κI x Na Np J) := by
  refine strictMono_of_deriv_pos (fun x ↦ ?_)
  rw [(hasDerivAt_powerOptReal hCt hσ hκB hκI hNp J x).deriv]
  have hb : 0 < (Np : ℝ) * κI := mul_pos (Nat.cast_pos.mpr hNp) hκI
  have hlog_neg : Real.log ((Np : ℝ) * κI) < 0 := Real.log_neg hb hlt
  have hfx_pos : 0 < effectiveGainFReal κB κI x Np := effectiveGainFReal_pos hκB hκI hNp x
  have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
  have hnum_pos : 0 < Ct ^ 2 * (Na : ℝ) * effectiveGainFReal κB κI x Np ^ 2 +
      2 * Ct * σSq * κB ^ 2 * effectiveGainFReal κB κI x Np + σSq ^ 2 * κB ^ 4 := by positivity
  have hden_pos : 0 < κB ^ 2 * ((Ct / κB ^ 2) * effectiveGainFReal κB κI x Np ^ 2 +
      σSq * effectiveGainFReal κB κI x Np) ^ 2 := by positivity
  have hfp_neg : 2 * Real.log ((Np : ℝ) * κI) * effectiveGainFReal κB κI x Np < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hfx_pos
  have hfront_neg : -Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
      ((Ct ^ 2 * (Na : ℝ) * effectiveGainFReal κB κI x Np ^ 2 +
          2 * Ct * σSq * κB ^ 2 * effectiveGainFReal κB κI x Np + σSq ^ 2 * κB ^ 4) /
        (κB ^ 2 * ((Ct / κB ^ 2) * effectiveGainFReal κB κI x Np ^ 2 +
          σSq * effectiveGainFReal κB κI x Np) ^ 2)) < 0 := by
    have hpos : 0 < Ca * ((Np : ℝ) * κI) ^ (2 * (J - 1)) *
        ((Ct ^ 2 * (Na : ℝ) * effectiveGainFReal κB κI x Np ^ 2 +
            2 * Ct * σSq * κB ^ 2 * effectiveGainFReal κB κI x Np + σSq ^ 2 * κB ^ 4) /
          (κB ^ 2 * ((Ct / κB ^ 2) * effectiveGainFReal κB κI x Np ^ 2 +
            σSq * effectiveGainFReal κB κI x Np) ^ 2)) := by positivity
    linarith
  exact mul_pos_of_neg_of_neg hfront_neg hfp_neg

end WptEffectiveGain

/-! ### 2. Global Optimality of `l₂⋆ = J` for WPT (Proposition 2) -/

section WptOptimalIndex

/-- Closed-form optimal AIRS deployment index `l₂⋆ = J` for WPT (Proposition 2). -/
def wptOptimalIndex (J : ℕ) : ℕ := J

/-- Definitional unfolding of `wptOptimalIndex`. -/
theorem wptOptimalIndex_def (J : ℕ) : wptOptimalIndex J = J := by rfl

/-- `powerOpt` is strictly increasing in `l ∈ {1, ..., J}` when `0 < Np * κI < 1` and
`Ca, Ct, σ² > 0`. -/
theorem powerOpt_strictMono {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J l₁ l₂ : ℕ} (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hl₁ : 1 ≤ l₁) (h12 : l₁ < l₂) (hl₂J : l₂ ≤ J) :
    powerOpt Ca Ct σSq κI Na Np J l₁ < powerOpt Ca Ct σSq κI Na Np J l₂ := by
  have hmono := strictMono_powerOptReal hCa hCt hσ (one_ne_zero (α := ℝ)) hκI (Na := Na) hNp hlt J
  rw [← powerOptReal_natCast Ca Ct σSq 1 κI one_ne_zero hκI hNp hl₁ (h12.le.trans hl₂J),
    ← powerOptReal_natCast Ca Ct σSq 1 κI one_ne_zero hκI hNp (hl₁.trans h12.le) hl₂J]
  exact hmono (by exact_mod_cast h12)

/-- Proposition 2 (`Proposition: WPT`): deploying the active IRS at the final surface `l₂⋆ = J`
globally maximizes WPT harvested power `Q(l)` over all `l ∈ {1, ..., J}`. -/
theorem powerOpt_le_powerOpt_J {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np J l : ℕ} (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hl : 1 ≤ l) (hlJ : l ≤ J) :
    powerOpt Ca Ct σSq κI Na Np J l ≤ powerOpt Ca Ct σSq κI Na Np J (wptOptimalIndex J) := by
  rw [wptOptimalIndex_def]
  rcases eq_or_lt_of_le hlJ with rfl | hltJ
  · exact le_rfl
  · exact (powerOpt_strictMono hCa hCt hσ hκI hNp hlt hl hltJ le_rfl).le

/-- Joint optimality of `l₂⋆ = J` and optimal BS/IRS beamforming for WPT harvested power over
all feasible `(l, η, θ, w)`. -/
theorem receivedPowerWpt_le_powerOpt_J {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 < Pa) (hPt : 0 < Pt) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {J l Na Np M : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hM : 1 ≤ M)
    (hlt : (Np : ℝ) * κI < 1) (hl : 1 ≤ l) (hlJ : l ≤ J)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (hη : airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η ≤
      powerOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J
        (wptOptimalIndex J) :=
  (receivedPowerWpt_le_powerOpt hσ hPa.le hl hlJ hh hsIn hsOut θ w η hη hw).trans
    (powerOpt_le_powerOpt_J (channelConstCa_pos hPa hNa hκU)
      (channelConstCt_pos hPt hM hκB) hσ hκI hNp hlt hl hlJ)

end WptOptimalIndex

/-! ### 3. Large-`Np` Asymptotic Scaling of Harvested Power (`Eq:power-Np`) -/

section WptAsymptotics

/-- Equation (26) for `1 < l ≤ J`: `Q(l) / (Ca * Na * (Np * κI) ^ (2 * (J - l))) → 1`
as `Np → ∞`. -/
theorem tendsto_powerOpt_ratio_of_one_lt {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na J l : ℕ} (hNa : 1 ≤ Na) (hl : 1 < l) (hlJ : l ≤ J) :
    Tendsto
      (fun Np : ℕ ↦
        powerOpt Ca Ct σSq κI Na Np J l /
          (Ca * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - l))))
      atTop (𝓝 1) := by
  have ht1 : Tendsto (fun Np : ℕ ↦ (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_mul_pow_neg_atTop_wpt hκI (by omega)
  have hnum_lim :
      Tendsto
        (fun Np : ℕ ↦
          Ct * (Na : ℝ) + σSq * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)
        atTop (𝓝 (Ct * (Na : ℝ))) := by
    have hlim :
        Tendsto
          (fun Np : ℕ ↦
            Ct * (Na : ℝ) + σSq * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)
          atTop (𝓝 (Ct * (Na : ℝ) + σSq * 0)) :=
      tendsto_const_nhds.add (ht1.const_mul σSq)
    simpa only [mul_zero, add_zero] using hlim
  have hden_lim :
      Tendsto
        (fun Np : ℕ ↦
          Ct * (Na : ℝ) + σSq * (Na : ℝ) * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)
        atTop (𝓝 (Ct * (Na : ℝ))) := by
    have hlim :
        Tendsto
          (fun Np : ℕ ↦
            Ct * (Na : ℝ) + (σSq * (Na : ℝ)) * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)
          atTop (𝓝 (Ct * (Na : ℝ) + (σSq * (Na : ℝ)) * 0)) :=
      tendsto_const_nhds.add (ht1.const_mul (σSq * (Na : ℝ)))
    have hlim' :
        Tendsto
          (fun Np : ℕ ↦
            Ct * (Na : ℝ) + (σSq * (Na : ℝ)) * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹)
          atTop (𝓝 (Ct * (Na : ℝ))) := by
      simpa only [mul_zero, add_zero] using hlim
    exact hlim'.congr (fun Np ↦ by ring)
  have hquot :
      Tendsto
        (fun Np : ℕ ↦
          (Ct * (Na : ℝ) + σSq * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹) /
            (Ct * (Na : ℝ) + σSq * (Na : ℝ) * (((Np : ℝ) * κI) ^ (2 * (l - 1)))⁻¹))
        atTop (𝓝 1) := by
    have hNa_ne : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (Ct * (Na : ℝ)) / (Ct * (Na : ℝ)) = 1 := div_self (by positivity)
    have hden0 : Ct * (Na : ℝ) ≠ 0 := by positivity
    rw [← h1]
    exact hnum_lim.div hden_lim hden0
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Np hNp
  have hb : (Np : ℝ) * κI ≠ 0 := (mul_pos (Nat.cast_pos.mpr hNp) hκI).ne'
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [powerOpt_def, hpow1]
  field_simp [hb, hCa.ne', hCt.ne', hσ.ne', (Nat.cast_ne_zero.mpr (by omega : Na ≠ 0))]

/-- Exact closed-form evaluation of `Q(1)` showing `Q(1) = Θ(Np ^ (2 * (J - 1)))` with prefactor
`Ca * (Ct * Na + σ²) / (Ct + σ²)`. -/
theorem powerOpt_one_eq (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    powerOpt Ca Ct σSq κI Na Np J 1 =
      (Ca * (Ct * (Na : ℝ) + σSq) / (Ct + σSq)) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) := by
  rw [powerOpt_def, Nat.sub_self, pow_zero, mul_one]
  ring

/-- Exact large-`Np` asymptotic ratio at `l = 1` (`1 ≤ J`):
`Q(1) / ((Ca * (Ct * Na + σ²) / (Ct + σ²)) * (Np * κI) ^ (2 * (J - 1))) → 1` as `Np → ∞`
(repaired Equation 26 at `l = 1`). -/
theorem tendsto_powerOpt_one_ratio {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    (Na : ℕ) {J : ℕ} (hJ : 1 ≤ J) :
    Tendsto
      (fun Np : ℕ ↦
        powerOpt Ca Ct σSq κI Na Np J 1 /
          ((Ca * (Ct * (Na : ℝ) + σSq) / (Ct + σSq)) * ((Np : ℝ) * κI) ^ (2 * (J - 1))))
      atTop (𝓝 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Np hNp
  have hpref : Ca * (Ct * (Na : ℝ) + σSq) / (Ct + σSq) ≠ 0 := by positivity
  have hpow : ((Np : ℝ) * κI) ^ (2 * (k + 1 - 1)) ≠ 0 :=
    pow_ne_zero _ (mul_pos (Nat.cast_pos.mpr hNp) hκI).ne'
  rw [powerOpt_one_eq, div_self (mul_ne_zero hpref hpow)]

/-- Concrete witness (`Ca = 1, Ct = 1, σSq = 1, κI = 1, Na = 2, J = 2, l = 1`) showing that at
`l = 1` the ratio `Q(1) / (Ca * Na * (Np * κI) ^ (2 * (J - 1)))` in Equation (26) converges to
`3 / 4` rather than `1`. -/
theorem powerOpt_asymptotic_one_paperEq_counterexample :
    Tendsto
      (fun Np : ℕ ↦
        powerOpt 1 1 1 1 2 Np 2 1 / (1 * (2 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (2 - 1))))
      atTop (𝓝 (3 / 4 : ℝ)) ∧
    ¬ Tendsto
      (fun Np : ℕ ↦
        powerOpt 1 1 1 1 2 Np 2 1 / (1 * (2 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (2 - 1))))
      atTop (𝓝 1) := by
  have h1 := tendsto_powerOpt_one_ratio one_pos one_pos one_pos one_pos 2 (by decide : 1 ≤ 2)
  have h34 :
      Tendsto
        (fun Np : ℕ ↦
          powerOpt 1 1 1 1 2 Np 2 1 / (1 * (2 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (2 - 1))))
        atTop (𝓝 (3 / 4 : ℝ)) := by
    have hmul := h1.const_mul (3 / 4 : ℝ)
    rw [mul_one] at hmul
    refine hmul.congr fun Np ↦ ?_
    have hring : (3 / 4 : ℝ) *
        (powerOpt 1 1 1 1 2 Np 2 1 /
          ((1 * (1 * (2 : ℝ) + 1) / (1 + 1)) * ((Np : ℝ) * 1) ^ (2 * (2 - 1)))) =
        powerOpt 1 1 1 1 2 Np 2 1 / (1 * (2 : ℝ) * ((Np : ℝ) * 1) ^ (2 * (2 - 1))) := by ring
    exact hring
  refine ⟨h34, fun hnot ↦ ?_⟩
  have heq : (3 / 4 : ℝ) = 1 := tendsto_nhds_unique h34 hnot
  norm_num at heq

/-- Non-asymptotic upper bound `Q(l) ≤ Ca * (Na + 1) * (Np * κI) ^ (2 * (J - l))` for
`1 ≤ l ≤ J`. -/
theorem powerOpt_le_asymptotic {Ca Ct σSq κI : ℝ}
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    (Na Np : ℕ) {J l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) :
    powerOpt Ca Ct σSq κI Na Np J l ≤
      Ca * ((Na : ℝ) + 1) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
  have hb : 0 ≤ (Np : ℝ) * κI := by positivity
  have hpow1 : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      ((Np : ℝ) * κI) ^ (2 * (l - 1)) * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [powerOpt_def, hpow1, div_le_iff₀ (by positivity)]
  have hdiff :
      (Ca * ((Na : ℝ) + 1) * ((Np : ℝ) * κI) ^ (2 * (J - l))) *
          (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq) -
        (Ca * Ct * (Na : ℝ) * (((Np : ℝ) * κI) ^ (2 * (l - 1)) *
          ((Np : ℝ) * κI) ^ (2 * (J - l))) +
          σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l))) =
      Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) *
        ((Na : ℝ) * σSq + Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1))) := by ring
  linarith [show 0 ≤ Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) *
    ((Na : ℝ) * σSq + Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1))) by positivity]

/-- Uniform big-O scaling `Q(l) = O(Np ^ (2 * (J - l)))` as `Np → ∞` for all `1 ≤ l ≤ J`
(Equation 26). -/
theorem powerOpt_isBigO {Ca Ct σSq κI : ℝ}
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 < σSq) (hκI : 0 ≤ κI)
    (Na J l : ℕ) (hl : 1 ≤ l) (hlJ : l ≤ J) :
    (fun Np : ℕ ↦ powerOpt Ca Ct σSq κI Na Np J l) =O[atTop]
      (fun Np : ℕ ↦ (Np : ℝ) ^ (2 * (J - l))) := by
  refine IsBigO.of_bound (Ca * ((Na : ℝ) + 1) * κI ^ (2 * (J - l))) ?_
  refine .of_forall fun Np ↦ ?_
  have hnn : 0 ≤ powerOpt Ca Ct σSq κI Na Np J l := powerOpt_nonneg hCa hCt hσ.le Na Np J l
  have hp_nn : 0 ≤ (Np : ℝ) ^ (2 * (J - l)) := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hp_nn]
  calc
    powerOpt Ca Ct σSq κI Na Np J l
      ≤ Ca * ((Na : ℝ) + 1) * ((Np : ℝ) * κI) ^ (2 * (J - l)) :=
        powerOpt_le_asymptotic hCa hCt hσ hκI Na Np hl hlJ
    _ = (Ca * ((Na : ℝ) + 1) * κI ^ (2 * (J - l))) * (Np : ℝ) ^ (2 * (J - l)) := by
        rw [mul_pow]; ring

end WptAsymptotics

/-! ### 4. WPT Performance Comparisons (Schemes 1 and 2) -/

section WptPerformanceComparison

/-- Maximum harvested RF power `Q_A⋆ = Q(J)` under the optimal AIRS deployment `l₂⋆ = J`
(Equation 28). -/
noncomputable def powerOptimalAirs (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) : ℝ :=
  powerOpt Ca Ct σSq κI Na Np J J

/-- Definitional unfolding of `powerOptimalAirs`. -/
theorem powerOptimalAirs_def (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    powerOptimalAirs Ca Ct σSq κI Na Np J = powerOpt Ca Ct σSq κI Na Np J J := by rfl

/-- Closed-form expression
`Q_A⋆ = Ca * (Ct * Na * (Np * κI)^(2*(J-1)) + σ²) / (Ct * (Np * κI)^(2*(J-1)) + σ²)`
(Equation 28). -/
theorem powerOptimalAirs_eq (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    powerOptimalAirs Ca Ct σSq κI Na Np J =
      (Ca * (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + σSq)) /
        (Ct * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + σSq) := by
  rw [powerOptimalAirs_def, powerOpt_def, Nat.sub_self, pow_zero, mul_one]
  ring

/-- Harvested RF power `Q_A^{mid} = Q((J + 1) / 2)` under the middle-deployment benchmark
(Scheme 1, Equation 29). -/
noncomputable def powerMidAirs (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) : ℝ :=
  powerOpt Ca Ct σSq κI Na Np J ((J + 1) / 2)

/-- Definitional unfolding of `powerMidAirs`. -/
theorem powerMidAirs_def (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    powerMidAirs Ca Ct σSq κI Na Np J = powerOpt Ca Ct σSq κI Na Np J ((J + 1) / 2) := by rfl

/-- Closed-form expression for `Q_A^{mid}` when `J = 2 * m + 1` is odd (Equation 29). -/
theorem powerMidAirs_eq (Ca Ct σSq κI : ℝ) (Na Np m : ℕ) :
    powerMidAirs Ca Ct σSq κI Na Np (2 * m + 1) =
      (Ca * (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (2 * m + 1 - 1)) +
          σSq * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1))) /
        (Ct * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) + σSq) := by
  have hmid : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h1 : 2 * (2 * m + 1 - (m + 1)) = 2 * m + 1 - 1 := by omega
  have h2 : 2 * (m + 1 - 1) = 2 * m + 1 - 1 := by omega
  rw [powerMidAirs_def, hmid, powerOpt_def, h1, h2]
  ring

/-- Repaired residual term `ρ₁` in Equation (30) comparing `Q_A⋆` against `Q_A^{mid}`, using
`1 - (Np * κI) ^ (J - 1)` in place of `(1 - Np * κI) ^ (J - 1)`. -/
noncomputable def wptMidResidualRho1 (Ct σSq κI : ℝ) (Na Np J : ℕ) : ℝ :=
  (σSq * Ct * ((Np : ℝ) * κI) ^ (J - 1) * (1 - ((Np : ℝ) * κI) ^ (J - 1)) * (1 - (Na : ℝ))) /
    (Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1)) +
      Ct * σSq * ((Np : ℝ) * κI) ^ (J - 1) * ((Na : ℝ) + ((Np : ℝ) * κI) ^ (J - 1)) +
      σSq ^ 2)

/-- Definitional unfolding of `wptMidResidualRho1`. -/
theorem wptMidResidualRho1_def (Ct σSq κI : ℝ) (Na Np J : ℕ) :
    wptMidResidualRho1 Ct σSq κI Na Np J =
      (σSq * Ct * ((Np : ℝ) * κI) ^ (J - 1) * (1 - ((Np : ℝ) * κI) ^ (J - 1)) * (1 - (Na : ℝ))) /
        (Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1)) +
          Ct * σSq * ((Np : ℝ) * κI) ^ (J - 1) * ((Na : ℝ) + ((Np : ℝ) * κI) ^ (J - 1)) +
          σSq ^ 2) := by rfl

/-- Exact ratio `Q_A⋆ / Q_A^{mid} = ((Np * κI) ^ (J - 1))⁻¹ * (1 + ρ₁)` for odd `J = 2 * m + 1`
(repaired Equation 30). -/
theorem powerOptimalAirs_div_powerMidAirs_eq {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np m : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) :
    let J := 2 * m + 1
    powerOptimalAirs Ca Ct σSq κI Na Np J / powerMidAirs Ca Ct σSq κI Na Np J =
      (((Np : ℝ) * κI) ^ (J - 1))⁻¹ * (1 + wptMidResidualRho1 Ct σSq κI Na Np J) := by
  dsimp only
  set J := 2 * m + 1
  have hb : (Np : ℝ) * κI ≠ 0 := (mul_pos (Nat.cast_pos.mpr hNp) hκI).ne'
  have hmid_val : (J + 1) / 2 = m + 1 := by omega
  have hJ1 : J - 1 = 2 * m := by omega
  have hJm1 : J - (m + 1) = m := by omega
  have hm1 : m + 1 - 1 = m := by omega
  rw [powerOptimalAirs_eq, powerMidAirs_def, hmid_val, powerOpt_def, wptMidResidualRho1_def,
    hJ1, hJm1, hm1]
  have hpow2m : ((Np : ℝ) * κI) ^ (2 * (2 * m)) = (((Np : ℝ) * κI) ^ (2 * m)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have hpow3m : ((Np : ℝ) * κI) ^ (3 * (2 * m)) = (((Np : ℝ) * κI) ^ (2 * m)) ^ 3 := by
    rw [← pow_mul]; congr 1; omega
  have hpow_m : ((Np : ℝ) * κI) ^ (2 * m) = (((Np : ℝ) * κI) ^ m) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  rw [hpow2m, hpow3m, hpow_m]
  have hx : ((Np : ℝ) * κI) ^ m ≠ 0 := pow_ne_zero _ hb
  have hd1 : Ct * (((Np : ℝ) * κI) ^ m) ^ 2 ^ 2 + σSq ≠ 0 := by positivity
  have hd2 : Ca * Ct * (Na : ℝ) * (((Np : ℝ) * κI) ^ m) ^ 2 ^ 2 +
      σSq * Ca * (((Np : ℝ) * κI) ^ m) ^ 2 ≠ 0 := by
    have : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    positivity
  have hd3 : Ct ^ 2 * (Na : ℝ) * (((Np : ℝ) * κI) ^ m) ^ 2 ^ 3 +
      Ct * σSq * (((Np : ℝ) * κI) ^ m) ^ 2 * ((Na : ℝ) + (((Np : ℝ) * κI) ^ m) ^ 2) +
      σSq ^ 2 ≠ 0 := by positivity
  field_simp [hx, hd1, hd2, hd3]
  ring

/-- Concrete witness (`Ct = σ² = 1, κI = 1/2, Na = 2, Np = 1, J = 3`) showing that writing
`(1 - Np * κI) ^ (J - 1)` instead of `1 - (Np * κI) ^ (J - 1)` in Equation (30) gives `-2/51`
instead of `-2/17` (`-6/51`). -/
theorem wptMidResidualRho1_paperEq_counterexample :
    wptMidResidualRho1 1 1 (1 / 2) 2 1 3 ≠
      (1 * 1 * ((1 : ℝ) * (1 / 2)) ^ (3 - 1) *
          (1 - (1 : ℝ) * (1 / 2)) ^ (3 - 1) * (1 - (2 : ℝ))) /
        (1 ^ 2 * (2 : ℝ) * ((1 : ℝ) * (1 / 2)) ^ (3 * (3 - 1)) +
          1 * 1 * ((1 : ℝ) * (1 / 2)) ^ (3 - 1) * ((2 : ℝ) + ((1 : ℝ) * (1 / 2)) ^ (3 - 1)) +
          1 ^ 2) := by
  rw [wptMidResidualRho1_def]
  norm_num

/-- High-SNR limit (`σ² → 0⁺`) of `Q_A⋆ / Q_A^{mid}` equals `((Np * κI) ^ (J - 1))⁻¹`
(Equation 30). -/
theorem tendsto_powerOptimalAirs_div_powerMidAirs {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Na Np m : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) :
    let J := 2 * m + 1
    Tendsto
      (fun σSq : ℝ ↦ powerOptimalAirs Ca Ct σSq κI Na Np J / powerMidAirs Ca Ct σSq κI Na Np J)
      (𝓝[>] 0)
      (𝓝 ((((Np : ℝ) * κI) ^ (J - 1))⁻¹)) := by
  dsimp only
  set J := 2 * m + 1
  set x := ((Np : ℝ) * κI) ^ (J - 1)
  have hx : 0 < x := pow_pos (mul_pos (Nat.cast_pos.mpr hNp) hκI) _
  have hden0 : 0 < Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1)) := by
    have : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    positivity
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrho_num :
      Tendsto
        (fun σSq : ℝ ↦
          σSq * Ct * ((Np : ℝ) * κI) ^ (J - 1) *
            (1 - ((Np : ℝ) * κI) ^ (J - 1)) * (1 - (Na : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
    have hlim := (((hid.mul_const Ct).mul_const (((Np : ℝ) * κI) ^ (J - 1))).mul_const
      (1 - ((Np : ℝ) * κI) ^ (J - 1))).mul_const (1 - (Na : ℝ))
    simpa only [zero_mul] using hlim
  have hrho_den :
      Tendsto
        (fun σSq : ℝ ↦
          Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1)) +
            Ct * σSq * ((Np : ℝ) * κI) ^ (J - 1) * ((Na : ℝ) + ((Np : ℝ) * κI) ^ (J - 1)) +
            σSq ^ 2)
        (𝓝[>] 0) (𝓝 (Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1)))) := by
    have hmid_term :
        Tendsto
          (fun σSq : ℝ ↦
            Ct * σSq * ((Np : ℝ) * κI) ^ (J - 1) * ((Na : ℝ) + ((Np : ℝ) * κI) ^ (J - 1)))
          (𝓝[>] 0) (𝓝 0) := by
      have hlim := ((hid.const_mul Ct).mul_const (((Np : ℝ) * κI) ^ (J - 1))).mul_const
        ((Na : ℝ) + ((Np : ℝ) * κI) ^ (J - 1))
      simpa only [mul_zero, zero_mul] using hlim
    have hsq_term : Tendsto (fun σSq : ℝ ↦ σSq ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hid.pow 2
    have hlim := ((tendsto_const_nhds
      (x := Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1)))).add hmid_term).add hsq_term
    simpa only [add_zero] using hlim
  have hrho : Tendsto (fun σSq : ℝ ↦ wptMidResidualRho1 Ct σSq κI Na Np J) (𝓝[>] 0) (𝓝 0) := by
    simp only [wptMidResidualRho1_def]
    have h0 : (0 : ℝ) / (Ct ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (3 * (J - 1))) = 0 := zero_div _
    conv_rhs => rw [← h0]
    exact hrho_num.div hrho_den hden0.ne'
  have hlim : Tendsto (fun σSq : ℝ ↦ x⁻¹ * (1 + wptMidResidualRho1 Ct σSq κI Na Np J))
      (𝓝[>] 0) (𝓝 x⁻¹) := by
    have hlim0 := (tendsto_const_nhds (x := x⁻¹)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hrho)
    simpa only [add_zero, mul_one] using hlim0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σSq hσ
  exact (powerOptimalAirs_div_powerMidAirs_eq hCa hCt hσ hκI hNa hNp).symm

/-- In the high-SNR regime (`σ² → 0⁺`), the WPT performance ratio `((Np * κI) ^ (J - 1))⁻¹` over
Scheme 1 is strictly increasing in `J` when `0 < Np * κI < 1` (Section IV.D.1). -/
theorem wptMidHighSnrRatio_strictMono_J {κI : ℝ} (hκI : 0 < κI)
    {Np J₁ J₂ : ℕ} (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1)
    (hJ₁ : 1 ≤ J₁) (h12 : J₁ < J₂) :
    (((Np : ℝ) * κI) ^ (J₁ - 1))⁻¹ < (((Np : ℝ) * κI) ^ (J₂ - 1))⁻¹ := by
  have hx : 0 < (Np : ℝ) * κI := mul_pos (Nat.cast_pos.mpr hNp) hκI
  exact inv_strictAnti₀ (pow_pos hx _) (pow_lt_pow_right_of_lt_one₀ hx hlt (by omega))

/-- In the high-SNR regime (`σ² → 0⁺`), the WPT performance ratio `((Np * κI) ^ (J - 1))⁻¹` over
Scheme 1 is strictly decreasing in `Np` when `2 ≤ J` (Section IV.D.1). -/
theorem wptMidHighSnrRatio_strictAnti_Np {κI : ℝ} (hκI : 0 < κI)
    {J Np₁ Np₂ : ℕ} (hJ : 2 ≤ J) (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂) :
    (((Np₂ : ℝ) * κI) ^ (J - 1))⁻¹ < (((Np₁ : ℝ) * κI) ^ (J - 1))⁻¹ := by
  have hx₁ : 0 < (Np₁ : ℝ) * κI := mul_pos (Nat.cast_pos.mpr hNp₁) hκI
  have hx12 : (Np₁ : ℝ) * κI < (Np₂ : ℝ) * κI :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hκI
  exact inv_strictAnti₀ (pow_pos hx₁ _) (pow_lt_pow_left₀ hx12 hx₁.le (by omega))

/-- Residual term `ρ₂` in Equation (32) comparing `Q_A⋆` against the all-PIRS benchmark `Q_P`. -/
noncomputable def wptAllPassiveResidualRho2 (Ct σSq κI : ℝ) (Na Np J : ℕ) : ℝ :=
  (σSq * (1 - (Na : ℝ))) /
    (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + (Na : ℝ) * σSq)

/-- Definitional unfolding of `wptAllPassiveResidualRho2`. -/
theorem wptAllPassiveResidualRho2_def (Ct σSq κI : ℝ) (Na Np J : ℕ) :
    wptAllPassiveResidualRho2 Ct σSq κI Na Np J =
      (σSq * (1 - (Na : ℝ))) /
        (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + (Na : ℝ) * σSq) := by rfl

/-- Exact ratio `Q_A⋆ / Q_P` comparing optimal WPT harvested power against the all-PIRS benchmark
(first equality in Equation 32). -/
theorem powerOptimalAirs_div_powerPassive_eq {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) :
    let Ca := channelConstCa Pa Na κU
    let Ct := channelConstCt Pt M κB
    powerOptimalAirs Ca Ct σSq κI Na Np J / powerPassive Pt Pa κB κI κU M Na Np J =
      ((Ca * (Na : ℝ)) /
          ((Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2))) *
        (1 + wptAllPassiveResidualRho2 Ct σSq κI Na Np J) := by
  dsimp only
  set Ca := channelConstCa Pa Na κU
  set Ct := channelConstCt Pt M κB
  have hb : (Np : ℝ) * κI ≠ 0 := (mul_pos (Nat.cast_pos.mpr hNp) hκI).ne'
  have hNp_ne : (Np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNa_ne : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [powerOptimalAirs_eq, powerPassive_def, wptAllPassiveResidualRho2_def,
    show 2 * J = 2 + 2 * (J - 1) by omega, pow_add, mul_pow]
  dsimp only [Ca, Ct]
  rw [channelConstCa_def, channelConstCt_def]
  have hd1 : Ct * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + σSq ≠ 0 := by
    dsimp only [Ct]; rw [channelConstCt_def]; positivity
  have hd2 : (Pt + (Na : ℝ) * Pa) * (M : ℝ) * κB ^ 2 * κU ^ 2 * (Np : ℝ) ^ 2 *
      ((Np : ℝ) ^ (2 * (J - 1)) * κI ^ (2 * (J - 1))) ≠ 0 := by positivity
  have hd3 : (Np : ℝ) ^ 2 * (Np : ℝ) ^ (2 * (J - 1)) * κI ^ (2 * (J - 1)) *
      (Pt * (M : ℝ) * κB ^ 2 * κU ^ 2 + Pa * (Na : ℝ) * κU ^ 2 * (M : ℝ) * κB ^ 2) ≠ 0 := by
    positivity
  have hd4 : Pt * (M : ℝ) * κB ^ 2 * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) +
      (Na : ℝ) * σSq ≠ 0 := by positivity
  field_simp [hb, hNp_ne, hM_ne, hNa_ne, hPt.ne', hPa.ne', hσ.ne', hκB, hκI.ne', hκU,
    hd1, hd2, hd3, hd4]
  ring

/-- High-SNR limit (`σ² → 0⁺`) of `Q_A⋆ / Q_P` (Equation 32). -/
theorem tendsto_powerOptimalAirs_div_powerPassive {Pt Pa κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) :
    let Ca := channelConstCa Pa Na κU
    let Ct := channelConstCt Pt M κB
    Tendsto
      (fun σSq : ℝ ↦
        powerOptimalAirs Ca Ct σSq κI Na Np J / powerPassive Pt Pa κB κI κU M Na Np J)
      (𝓝[>] 0)
      (𝓝 ((Ca * (Na : ℝ)) /
        ((Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2)))) := by
  dsimp only
  set Ca := channelConstCa Pa Na κU
  set Ct := channelConstCt Pt M κB
  have hCt : 0 < Ct := channelConstCt_pos hPt hM hκB
  have hb : 0 < (Np : ℝ) * κI := mul_pos (Nat.cast_pos.mpr hNp) hκI
  have hden0 : 0 < Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) := by
    have : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    positivity
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrho_num : Tendsto (fun σSq : ℝ ↦ σSq * (1 - (Na : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const (1 - (Na : ℝ))
  have hrho_den :
      Tendsto
        (fun σSq : ℝ ↦ Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + (Na : ℝ) * σSq)
        (𝓝[>] 0) (𝓝 (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)))) := by
    have hlim := (tendsto_const_nhds
      (x := Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)))).add (hid.const_mul (Na : ℝ))
    simpa only [mul_zero, add_zero] using hlim
  have hrho :
      Tendsto (fun σSq : ℝ ↦ wptAllPassiveResidualRho2 Ct σSq κI Na Np J) (𝓝[>] 0) (𝓝 0) := by
    simp only [wptAllPassiveResidualRho2_def]
    have h0 : (0 : ℝ) / (Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1))) = 0 := zero_div _
    conv_rhs => rw [← h0]
    exact hrho_num.div hrho_den hden0.ne'
  set c := (Ca * (Na : ℝ)) /
    ((Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2))
  have hlim : Tendsto (fun σSq : ℝ ↦ c * (1 + wptAllPassiveResidualRho2 Ct σSq κI Na Np J))
      (𝓝[>] 0) (𝓝 c) := by
    have hlim0 := (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hrho)
    simpa only [add_zero, mul_one] using hlim0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σSq hσ
  exact (powerOptimalAirs_div_powerPassive_eq hPt hPa hσ hκB hκI hκU hM hNa hNp hJ).symm

/-- In the high-SNR regime (`σ² → 0⁺`), the WPT performance ratio over the all-PIRS benchmark
(Scheme 2) is strictly decreasing in `Np` (Section IV.D.2). -/
theorem wptPassiveHighSnrRatio_strictAnti_Np {Pt Pa κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na J Np₁ Np₂ : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hJ : 1 ≤ J)
    (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂) :
    let Ca := channelConstCa Pa Na κU
    let Ct := channelConstCt Pt M κB
    (Ca * (Na : ℝ)) /
        ((Np₂ : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2)) <
      (Ca * (Na : ℝ)) /
        ((Np₁ : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2)) := by
  dsimp only
  set Ca := channelConstCa Pa Na κU
  set Ct := channelConstCt Pt M κB
  have hCa : 0 < Ca := channelConstCa_pos hPa hNa hκU
  have hCt : 0 < Ct := channelConstCt_pos hPt hM hκB
  have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNp₁_pos : (0 : ℝ) < (Np₁ : ℝ) := Nat.cast_pos.mpr hNp₁
  have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
  have hκU2 : 0 < κU ^ 2 := sq_pos_of_ne_zero hκU
  have hpow_lt : (Np₁ : ℝ) ^ (2 * J) < (Np₂ : ℝ) ^ (2 * J) :=
    pow_lt_pow_left₀ (Nat.cast_lt.mpr h12) hNp₁_pos.le (by omega)
  have htail_pos : 0 < κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2) := by
    positivity
  have hden₁_pos :
      0 < (Np₁ : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2) := by
    positivity
  have hden_lt :
      (Np₁ : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2) <
        (Np₂ : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2) := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hpow_lt htail_pos
  exact div_lt_div_of_pos_left (mul_pos hCa hNa_pos) hden₁_pos hden_lt

/-- Threshold characterization (Equation 33): in the high-SNR limit, `Q_A⋆ / Q_P > 1` if and only
if `Np < (Na^2 * Pa / (Pt * M * κB^2 + Pa * Na * M * κB^2)) ^ (1 / (2 * J)) *`
`κI ^ ((1 - J) / J)`. -/
theorem wptHighSnrOutperformsAllPassive_iff {Pt Pa κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) :
    let Ca := channelConstCa Pa Na κU
    let Ct := channelConstCt Pt M κB
    1 < (Ca * (Na : ℝ)) /
        ((Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) * (Ct * κU ^ 2 + Ca * (M : ℝ) * κB ^ 2)) ↔
      (Np : ℝ) <
        (((Na : ℝ) ^ 2 * Pa) / (Pt * (M : ℝ) * κB ^ 2 + Pa * (Na : ℝ) * (M : ℝ) * κB ^ 2)) ^
            ((1 : ℝ) / (2 * (J : ℝ))) *
          κI ^ ((1 - (J : ℝ)) / (J : ℝ)) := by
  dsimp only
  rw [channelConstCa_def, channelConstCt_def]
  have hNp_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have h2J_pos : (0 : ℝ) < 2 * (J : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
  have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
  have hκU2 : 0 < κU ^ 2 := sq_pos_of_ne_zero hκU
  set B := ((Na : ℝ) ^ 2 * Pa) / (Pt * (M : ℝ) * κB ^ 2 + Pa * (Na : ℝ) * (M : ℝ) * κB ^ 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hden_pos : 0 < (Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) *
      (Pt * (M : ℝ) * κB ^ 2 * κU ^ 2 + Pa * (Na : ℝ) * κU ^ 2 * (M : ℝ) * κB ^ 2) := by
    positivity
  rw [one_lt_div hden_pos]
  have hfactor :
      (Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) *
          (Pt * (M : ℝ) * κB ^ 2 * κU ^ 2 + Pa * (Na : ℝ) * κU ^ 2 * (M : ℝ) * κB ^ 2) <
        Pa * (Na : ℝ) * κU ^ 2 * (Na : ℝ) ↔
      (Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) < B := by
    have hdenomB : 0 < Pt * (M : ℝ) * κB ^ 2 + Pa * (Na : ℝ) * (M : ℝ) * κB ^ 2 := by positivity
    dsimp only [B]
    rw [lt_div_iff₀ hdenomB]
    constructor
    · intro h
      have h1 : ((Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) *
          (Pt * (M : ℝ) * κB ^ 2 + Pa * (Na : ℝ) * (M : ℝ) * κB ^ 2)) * κU ^ 2 <
          ((Na : ℝ) ^ 2 * Pa) * κU ^ 2 := by
        convert h using 1 <;> ring
      exact lt_of_mul_lt_mul_right h1 hκU2.le
    · intro h
      have h1 := mul_lt_mul_of_pos_right h hκU2
      convert h1 using 1 <;> ring
  rw [hfactor]
  have hrpow_iff :
      (Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) < B ↔
        (Np : ℝ) < B ^ ((1 : ℝ) / (2 * (J : ℝ))) * κI ^ ((1 - (J : ℝ)) / (J : ℝ)) := by
    have hrhs_pos : 0 < B ^ ((1 : ℝ) / (2 * (J : ℝ))) * κI ^ ((1 - (J : ℝ)) / (J : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hκI _)
    rw [← Real.rpow_lt_rpow_iff hNp_pos.le hrhs_pos.le h2J_pos,
      Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hκI.le _),
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hκI.le]
    have h1 : (1 / (2 * (J : ℝ))) * (2 * (J : ℝ)) = 1 := one_div_mul_cancel h2J_pos.ne'
    have h2 : ((1 - (J : ℝ)) / (J : ℝ)) * (2 * (J : ℝ)) = -((2 * (J - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hJ, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hJ_pos.ne']
      ring
    have h3 : (2 : ℝ) * (J : ℝ) = ((2 * J : ℕ) : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_one, h2, h3, Real.rpow_neg hκI.le, Real.rpow_natCast, Real.rpow_natCast,
      ← div_eq_mul_inv, (lt_div_iff₀ (pow_pos hκI _)).symm]
  exact hrpow_iff

/-- High-SNR outperformance corollary (Equation 33): whenever `Np` satisfies the strict
threshold inequality of `wptHighSnrOutperformsAllPassive_iff`, the high-SNR limit of
`Q_A⋆ / Q_P` exceeds `1`, and `Q_P < Q_A⋆` holds for all sufficiently small `σ² > 0`. -/
theorem powerPassive_lt_powerOptimalAirs_eventually_of_lt {Pt Pa κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J)
    (hlt : (Np : ℝ) <
      (((Na : ℝ) ^ 2 * Pa) / (Pt * (M : ℝ) * κB ^ 2 + Pa * (Na : ℝ) * (M : ℝ) * κB ^ 2)) ^
          ((1 : ℝ) / (2 * (J : ℝ))) *
        κI ^ ((1 - (J : ℝ)) / (J : ℝ))) :
    ∀ᶠ σSq : ℝ in 𝓝[>] 0,
      powerPassive Pt Pa κB κI κU M Na Np J <
        powerOptimalAirs (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J := by
  have hc : 1 <
      (channelConstCa Pa Na κU * (Na : ℝ)) /
        ((Np : ℝ) ^ (2 * J) * κI ^ (2 * (J - 1)) *
          (channelConstCt Pt M κB * κU ^ 2 + channelConstCa Pa Na κU * (M : ℝ) * κB ^ 2)) :=
    (wptHighSnrOutperformsAllPassive_iff hPt hPa hκB hκI hκU hM hNa hNp hJ).mpr hlt
  have hlim := tendsto_powerOptimalAirs_div_powerPassive hPt hPa hκB hκI hκU hM hNa hNp hJ
  have hev : ∀ᶠ σSq : ℝ in 𝓝[>] 0,
      1 < powerOptimalAirs (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J /
        powerPassive Pt Pa κB κI κU M Na Np J :=
    hlim (Ioi_mem_nhds hc)
  have hP_pos : 0 < powerPassive Pt Pa κB κI κU M Na Np J := by
    rw [powerPassive_def]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
    have hNp_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
    have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
    have hκU2 : 0 < κU ^ 2 := sq_pos_of_ne_zero hκU
    positivity
  exact hev.mono fun σSq hdiv ↦ (one_lt_div hP_pos).mp hdiv

end WptPerformanceComparison

end Papers.arxiv_2301_05469
