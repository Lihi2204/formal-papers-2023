module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v2), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2303_04683.TypicalUtilities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power-Only Baseline Optimization and Single-User Rate Calculus (App. C & D.2–D.4)

Formalizes the single-user power-allocation baseline subproblem ("Optimizing $\bm{p}$ only",
Appendix C.1 `\label{algo:p_n_only}`), its utility-specific stationarity characterizations and
proofs (Appendix D.2–D.4, Lemmas 10–12), single-user bandwidth-slice rate inversion
(`minBandwidthGivenP`), and uniform objective upper bounds of `arXiv:2303.04683v2`.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork.chiSNR`, `deriv_userUEE_power_eq_zero_iff`,
  `exists_max_powerOnly`
* `Papers.arxiv_2303_04683.FDMANetwork.type1_stationary_iff_lambertW`,
  `type1_userUEE_max_at_max_minPower_stationary`, `exists_type1_lambertW_root`
* `Papers.arxiv_2303_04683.FDMANetwork.type2_stationary_iff_repaired_eq`,
  `type2_userUEE_max_at_max_minPower_stationary`, `exists_type2_repaired_root`,
  `type2_repaired_iff_unscaled`
* `Papers.arxiv_2303_04683.FDMANetwork.type3StationaryChi`, `type3StationaryPower`,
  `type3_userUEE_max_at_max_minPower_stationary`
* `Papers.arxiv_2303_04683.FDMANetwork.minBandwidthGivenP`,
  `transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP`,
  `bddAbove_weightedSumUEE_feasibleSetP1`
* `Papers.arxiv_2303_04683.exists_counterexample_lemma11_unscaled`,
  `Papers.arxiv_2303_04683.exists_counterexample_lemma12_proof_eq_abd3`

## Source correspondence

* Appendix C.1 & D.2 Lemma 10 (`\label{lem-optPgivenB-type1}`, Eq. 44
  `\label{eq-optPgivenB-type1}`): `FDMANetwork.type1_stationary_iff_lambertW`,
  `FDMANetwork.type1_userUEE_max_at_max_minPower_stationary`,
  `FDMANetwork.exists_type1_lambertW_root`.
* Appendix C.1 & D.3 Lemma 11 (`\label{lem-optPgivenB-type2}`, Eq. 45
  `\label{eq-optPgivenB-type2}` / `\label{abd2}`): `FDMANetwork.type2_stationary_iff_repaired_eq`,
  `FDMANetwork.type2_userUEE_max_at_max_minPower_stationary`,
  `FDMANetwork.exists_type2_repaired_root`, `FDMANetwork.type2_repaired_iff_unscaled`.
* Appendix C.1 & D.4 Lemma 12:
  `FDMANetwork.type3StationaryChi`, `FDMANetwork.type3StationaryPower`,
  `FDMANetwork.type3StationaryPower_gt_secPowerGivenB`,
  `FDMANetwork.deriv_userUEE_type3StationaryPower_eq_zero`,
  `FDMANetwork.type3_userUEE_max_at_max_minPower_stationary`.
* Appendix C.2–C.3 single-user bandwidth threshold & uniform UEE upper bound:
  `logb_two_sub_div_pos`, `FDMANetwork.minBandwidthGivenP`,
  `FDMANetwork.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP`,
  `FDMANetwork.bddAbove_weightedSumUEE_feasibleSetP1`.

## Formalization Notes

1. Lemma 11 (`\label{lem-optPgivenB-type2}`, Eq. 45 / `\label{abd2}`): omits the factor $a_n$ on
   $(\sigma_n^2 B_n - g_n p_n^{\mathrm{cir}}) / (\chi_n \sigma_n^2 \ln 2)$; see
   `exists_counterexample_lemma11_unscaled`.
2. Appendix D.4 Lemma 12 proof (`\label{abd3}`, line 3967): drops $W(\cdot)$ inside $\exp(\dots)$;
   see `exists_counterexample_lemma12_proof_eq_abd3`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. Power-Slice Derivative and SNR Auxiliary $\chi_n$ (Appendix D.1–D.4) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Auxiliary shifted signal-to-noise ratio
$\chi_n(p_n, B_n) := 1 + \frac{g_n p_n}{\sigma_n^2 B_n}$. -/
def chiSNR (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) : ℝ :=
  1 + sys.channelGain n * p / (sys.noisePSD n * B)

/-- Definitional unfolding of `chiSNR`. -/
theorem chiSNR_def (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.chiSNR n p B = 1 + sys.channelGain n * p / (sys.noisePSD n * B) := rfl

/-- Inversion identity $p = (\chi_n(p, B) - 1) \frac{\sigma_n^2 B}{g_n}$ for $B > 0$. -/
theorem power_eq_of_chiSNR (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (p : ℝ) {B : ℝ} (hB : 0 < B) :
    p = (sys.chiSNR n p B - 1) * (sys.noisePSD n * B / sys.channelGain n) := by
  rw [chiSNR_def]; field_simp [(hwf.channelGain_pos n).ne', (hwf.noisePSD_pos n).ne', hB.ne']; ring

/-- Evaluating `chiSNR` at $p = (\chi - 1) \frac{\sigma_n^2 B}{g_n}$ recovers $\chi$ for $B > 0$. -/
theorem chiSNR_of_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (χ : ℝ) {B : ℝ} (hB : 0 < B) :
    sys.chiSNR n ((χ - 1) * (sys.noisePSD n * B / sys.channelGain n)) B = χ := by
  rw [chiSNR_def]; field_simp [(hwf.channelGain_pos n).ne', (hwf.noisePSD_pos n).ne', hB.ne']; ring

/-- Partial derivative of $q \mapsto r_n(q, B)$ at $p \ge 0$ for fixed $B > 0$. -/
theorem hasDerivAt_transmissionRate_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    HasDerivAt (fun q ↦ sys.transmissionRate n q B)
      (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2)) p := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden1 : 0 < 1 + sys.channelGain n * p / (sys.noisePSD n * B) := by positivity
  have hden2 : 0 < sys.noisePSD n * B + sys.channelGain n * p := by positivity
  have hin : HasDerivAt (fun q : ℝ ↦ (q, B)) (1, 0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p B)
  refine ((sys.hasFDerivAt_transmissionRate hwf n hp hB).comp_hasDerivAt p hin).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero]
  field_simp [hσ.ne', hB.ne', hlog2.ne', hden1.ne', hden2.ne']

private lemma hasDerivAt_userUEE_power_of_differentiableAt (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p B : ℝ} (hB : 0 < B)
    (hp : sys.secPowerGivenB n B < p)
    (hf : DifferentiableAt ℝ (sys.utilityFun n) (sys.secrecyRate n p B)) :
    HasDerivAt (fun q ↦ sys.userUEE n q B)
      ((deriv (sys.utilityFun n) (sys.secrecyRate n p B) *
          (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2)) *
          (p + sys.circuitPower n) -
        sys.utilityFun n (sys.secrecyRate n p B)) / (p + sys.circuitPower n) ^ 2) p := by
  have hp0 : 0 ≤ p := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp.le
  have hrs_d : HasDerivAt (fun q : ℝ ↦ sys.secrecyRate n q B)
      (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2)) p := by
    simpa [secrecyRate_def] using
      (sys.hasDerivAt_transmissionRate_power hwf n hp0 hB).sub_const (sys.eavesdropRate n)
  have hu : HasDerivAt (fun q ↦ sys.utilityFun n (sys.secrecyRate n q B))
      (deriv (sys.utilityFun n) (sys.secrecyRate n p B) *
        (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2))) p :=
    HasDerivAt.comp p hf.hasDerivAt hrs_d
  have hd_pos : 0 < p + sys.circuitPower n := add_pos_of_nonneg_of_pos hp0 (hwf.circuitPower_pos n)
  have hd : HasDerivAt (fun q : ℝ ↦ q + sys.circuitPower n) 1 p := (hasDerivAt_id p).add_const _
  rw [funext fun q ↦ sys.userUEE_def n q B]; simpa only [mul_one] using hu.fun_div hd hd_pos.ne'

/-- Partial derivative of $q \mapsto \varphi_n(q, B)$ at any $p > p_n^{\sec}(B)$ for $B > 0$. -/
theorem hasDerivAt_userUEE_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p B : ℝ}
    (hB : 0 < B) (hp : sys.secPowerGivenB n B < p) :
    HasDerivAt (fun q ↦ sys.userUEE n q B)
      ((deriv (sys.utilityFun n) (sys.secrecyRate n p B) *
          (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2)) *
          (p + sys.circuitPower n) -
        sys.utilityFun n (sys.secrecyRate n p B)) / (p + sys.circuitPower n) ^ 2) p := by
  have hp0 : 0 ≤ p := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp.le
  have hrs := (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp0 hB).mpr hp
  exact sys.hasDerivAt_userUEE_power_of_differentiableAt hwf hcond1 n hB hp
    (hcond2.differentiableOn_Ioi n _ hrs)

private lemma deriv_userUEE_power_eq_zero_iff_of_differentiableAt (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p B : ℝ} (hB : 0 < B)
    (hp : sys.secPowerGivenB n B < p)
    (hf : DifferentiableAt ℝ (sys.utilityFun n) (sys.secrecyRate n p B)) :
    deriv (fun q : ℝ ↦ sys.userUEE n q B) p = 0 ↔
      deriv (sys.utilityFun n) (sys.secrecyRate n p B) *
        (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2)) *
        (p + sys.circuitPower n) = sys.utilityFun n (sys.secrecyRate n p B) := by
  have hp0 : 0 ≤ p := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp.le
  have hd_pos : 0 < p + sys.circuitPower n := add_pos_of_nonneg_of_pos hp0 (hwf.circuitPower_pos n)
  rw [(sys.hasDerivAt_userUEE_power_of_differentiableAt hwf hcond1 n hB hp hf).deriv,
    div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (sq_pos_of_pos hd_pos).ne', Or.inl⟩

/-- Power-slice stationarity characterization $\nabla_{p_n} \varphi_n(p, B) = 0$ for
$p > p_n^{\sec}(B)$ and $B > 0$. -/
theorem deriv_userUEE_power_eq_zero_iff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p B : ℝ}
    (hB : 0 < B) (hp : sys.secPowerGivenB n B < p) :
    deriv (fun q : ℝ ↦ sys.userUEE n q B) p = 0 ↔
      deriv (sys.utilityFun n) (sys.secrecyRate n p B) *
        (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * p) * Real.log 2)) *
        (p + sys.circuitPower n) = sys.utilityFun n (sys.secrecyRate n p B) := by
  have hp0 : 0 ≤ p := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp.le
  have hrs := (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp0 hB).mpr hp
  exact sys.deriv_userUEE_power_eq_zero_iff_of_differentiableAt hwf hcond1 n hB hp
    (hcond2.differentiableOn_Ioi n _ hrs)

/-- Existence of a single-user power-slice maximizer $p^* \ge p_n^{\min}(B)$ of
$\varphi_n(\cdot, B)$ over $[p_n^{\min}(B), \infty)$ when $f_n$ is right-continuous at $0$ with
$f_n(0) = 0$. -/
theorem exists_max_powerOnly (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B)
    (hcont0 : ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0)
    (hf0 : sys.utilityFun n 0 = 0) :
    ∃ pOpt : ℝ, sys.minPowerGivenB n B ≤ pOpt ∧
      ∀ p' : ℝ, sys.minPowerGivenB n B ≤ p' →
        sys.userUEE n p' B ≤ sys.userUEE n pOpt B := by
  obtain ⟨pBar, hpBar, hstat⟩ :=
    sys.exists_stationary_power_userUEE_of_map_zero hwf hcond1 hcond2 n hB hcont0 hf0
  exact ⟨max (sys.minPowerGivenB n B) pBar, le_max_left _ _,
    sys.userUEE_max_at_max_minPower_stationary hwf hcond1 hcond2 n (Or.inr hcont0) hB hpBar hstat⟩

private def withConstUtility (sys : FDMANetwork N) (f : ℝ → ℝ) : FDMANetwork N :=
  { sys with utilityFun := fun _ ↦ f }

private lemma isWellFormed_withConstUtility {sys : FDMANetwork N} (hwf : sys.IsWellFormed)
    (f : ℝ → ℝ) : (sys.withConstUtility f).IsWellFormed :=
  ⟨hwf.bTotal_pos, hwf.channelGain_pos, hwf.noisePSD_pos, hwf.circuitPower_pos,
    hwf.priorityWeight_pos⟩

private lemma userUEE_withConstUtility (sys : FDMANetwork N) (n : Fin N) {f : ℝ → ℝ}
    (hfun : sys.utilityFun n = f) : (sys.withConstUtility f).userUEE n = sys.userUEE n := by
  ext q B; simp [withConstUtility, userUEE_def, secrecyRate_def, transmissionRate_def, hfun]

private lemma minPowerGivenB_withConstUtility (sys : FDMANetwork N) (n : Fin N) (f : ℝ → ℝ)
    (B : ℝ) : (sys.withConstUtility f).minPowerGivenB n B = sys.minPowerGivenB n B := by
  simp [minPowerGivenB_def, withConstUtility]

/-! ### 2. Lemma 10 — Type 1 Stationary Power and Optimality (Appendix C.1 & D.2) -/

/-- For logarithmic utility $f_n(x) = \kappa \ln(1 + a x)$ with $\kappa, a > 0$, an interior power
$\bar{p} > p_n^{\sec}(B)$ is stationary for $\varphi_n(\cdot, B)$ if and only if
$\ln(1 + a r_{n,\mathrm{s}}(\bar{p}, B))$ equals the Lambert-$W$ expression. -/
theorem type1_stationary_iff_lambertW (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B pBar : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hfun : sys.utilityFun n = type1Utility 0 κ a) (hB : 0 < B)
    (hpBar : sys.secPowerGivenB n B < pBar) :
    deriv (fun q : ℝ ↦ sys.userUEE n q B) pBar = 0 ↔
      Real.log (1 + a * sys.secrecyRate n pBar B) =
        Real.lambertW (a * sys.channelGain n * B /
          ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2) *
          (pBar + sys.circuitPower n)) := by
  have hp0 : 0 ≤ pBar := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hpBar.le
  have hrs := (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp0 hB).mpr hpBar
  have hf : DifferentiableAt ℝ (sys.utilityFun n) (sys.secrecyRate n pBar B) :=
    hfun ▸ differentiableAt_type1Utility ha hrs
  rw [sys.deriv_userUEE_power_eq_zero_iff_of_differentiableAt hwf hcond1 n hB hpBar hf, hfun,
    deriv_type1Utility ha hrs, type1Utility_def, zero_add]
  set rs := sys.secrecyRate n pBar B
  set z := a * sys.channelGain n * B /
    ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2) * (pBar + sys.circuitPower n)
  set u := Real.log (1 + a * rs)
  have h1ars : 1 < 1 + a * rs := by linarith [mul_pos ha hrs]
  have h1ars_pos : 0 < 1 + a * rs := zero_lt_one.trans h1ars
  have hu_ge : -1 ≤ u := by linarith [Real.log_pos h1ars]
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hpcir := hwf.circuitPower_pos n; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hz_ge : -Real.exp (-1) ≤ z := (neg_neg_of_pos (Real.exp_pos (-1))).le.trans hz_pos.le
  have halg : κ * a / (1 + a * rs) *
      (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
      (pBar + sys.circuitPower n) = κ * u ↔ u * Real.exp u = z := by
    rw [Real.exp_log h1ars_pos, mul_comm u (1 + a * rs), show κ * a / (1 + a * rs) *
      (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
      (pBar + sys.circuitPower n) = κ * z / (1 + a * rs) by dsimp [z]; ring,
      div_eq_iff h1ars_pos.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ hκ.ne' (by linarith), fun h ↦ by linear_combination κ * h.symm⟩
  rw [halg, ← Real.lambertW_eq_iff hz_ge hu_ge, eq_comm]

/-- If $\bar{p} > p_n^{\sec}(B)$ solves the Lambert-$W$ stationarity equation for
$f_n(x) = \kappa \ln(1 + a x)$ with $\kappa, a, B > 0$, then $\max\{p_n^{\min}(B), \bar{p}\}$
maximizes $\varphi_n(\cdot, B)$ over $[p_n^{\min}(B), \infty)$. -/
theorem type1_userUEE_max_at_max_minPower_stationary (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B pBar : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hfun : sys.utilityFun n = type1Utility 0 κ a) (hB : 0 < B)
    (hpBar : sys.secPowerGivenB n B < pBar)
    (hroot : Real.log (1 + a * sys.secrecyRate n pBar B) =
      Real.lambertW (a * sys.channelGain n * B /
        ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2) *
        (pBar + sys.circuitPower n))) :
    ∀ p : ℝ, sys.minPowerGivenB n B ≤ p →
      sys.userUEE n p B ≤ sys.userUEE n (max (sys.minPowerGivenB n B) pBar) B := by
  let sysn := sys.withConstUtility (type1Utility 0 κ a)
  have hcond2_n : sysn.Condition2 := sysn.condition2_of_type1Utility (fun _ ↦ 0) (fun _ ↦ κ)
    (fun _ ↦ a) (fun _ ↦ hκ) (fun _ ↦ ha) (fun _ ↦ rfl)
  have huee : sysn.userUEE n = sys.userUEE n := sys.userUEE_withConstUtility n hfun
  have hm : sysn.minPowerGivenB n B = sys.minPowerGivenB n B :=
    sys.minPowerGivenB_withConstUtility n _ B
  have hstat : deriv (fun q : ℝ ↦ sysn.userUEE n q B) pBar = 0 := by
    rw [huee]; exact (sys.type1_stationary_iff_lambertW hwf hcond1 n hκ ha hfun hB hpBar).mpr hroot
  have hmax := sysn.userUEE_max_at_max_minPower_stationary
    (isWellFormed_withConstUtility hwf _) hcond1 hcond2_n n
    (Or.inr continuousWithinAt_type1Utility_zero) hB hpBar hstat
  intro p hp; rw [← huee, ← hm]; exact hmax p (by rwa [hm])

/-- Existence of an interior power $\bar{p} > p_n^{\sec}(B)$ solving the Lambert-$W$ stationarity
equation for $f_n(x) = \kappa \ln(1 + a x)$ when $\kappa, a, B > 0$. -/
theorem exists_type1_lambertW_root (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hfun : sys.utilityFun n = type1Utility 0 κ a) (hB : 0 < B) :
    ∃ pBar > sys.secPowerGivenB n B,
      Real.log (1 + a * sys.secrecyRate n pBar B) =
        Real.lambertW (a * sys.channelGain n * B /
          ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2) *
          (pBar + sys.circuitPower n)) := by
  let sysn := sys.withConstUtility (type1Utility 0 κ a)
  have hcond2_n : sysn.Condition2 := sysn.condition2_of_type1Utility (fun _ ↦ 0) (fun _ ↦ κ)
    (fun _ ↦ a) (fun _ ↦ hκ) (fun _ ↦ ha) (fun _ ↦ rfl)
  obtain ⟨pBar, hpBar, hstat⟩ := sysn.exists_stationary_power_userUEE_of_map_zero
    (isWellFormed_withConstUtility hwf _) hcond1 hcond2_n n hB
    continuousWithinAt_type1Utility_zero (by simp [sysn, withConstUtility, type1Utility_def])
  rw [sys.userUEE_withConstUtility n hfun] at hstat
  exact ⟨pBar, hpBar, (sys.type1_stationary_iff_lambertW hwf hcond1 n hκ ha hfun hB hpBar).mp hstat⟩

/-! ### 3. Repaired Lemma 11 — Type 2 Stationary Power & Optimality (Appendix C.1 & D.3) -/

/-- For exponential utility $f_n(x) = \kappa (1 - e^{-a x})$ with $\kappa, a > 0$, an interior
power $\bar{p} > p_n^{\sec}(B)$ is stationary for $\varphi_n(\cdot, B)$ if and only if the
$a$-scaled SNR equation in `chiSNR` holds. -/
theorem type2_stationary_iff_repaired_eq (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B pBar : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hfun : sys.utilityFun n = type2Utility κ κ a) (hB : 0 < B)
    (hpBar : sys.secPowerGivenB n B < pBar) :
    deriv (fun q : ℝ ↦ sys.userUEE n q B) pBar = 0 ↔
      (sys.chiSNR n pBar B) ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
        a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
          (sys.chiSNR n pBar B * sys.noisePSD n * Real.log 2) =
      a * B / Real.log 2 + 1 := by
  have hp0 : 0 ≤ pBar := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hpBar.le
  have hf : DifferentiableAt ℝ (sys.utilityFun n) (sys.secrecyRate n pBar B) :=
    hfun ▸ differentiableAt_type2Utility κ κ a _
  rw [sys.deriv_userUEE_power_eq_zero_iff_of_differentiableAt hwf hcond1 n hB hpBar hf, hfun,
    deriv_type2Utility, type2Utility_def]
  set χ := sys.chiSNR n pBar B; set rs := sys.secrecyRate n pBar B
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hχ_pos : 0 < χ := by dsimp [χ, chiSNR]; positivity
  have hexp_rs : Real.exp (a * rs) =
      χ ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) := by
    have hrs_eq : a * rs = Real.log χ * (a * B / Real.log 2) + (-a * sys.eavesdropRate n) := by
      dsimp [rs, χ]; rw [secrecyRate_def, transmissionRate_def, Real.logb, ← chiSNR_def]; ring
    rw [hrs_eq, Real.exp_add, ← Real.rpow_def_of_pos hχ_pos]
  have hden_eq : sys.noisePSD n * B + sys.channelGain n * pBar = χ * sys.noisePSD n * B := by
    dsimp [χ]; rw [chiSNR_def]; field_simp [hσ.ne', hB.ne']
  have hfrac : a * (sys.channelGain n * B /
        ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
        (pBar + sys.circuitPower n) =
      a * B / Real.log 2 - a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
        (χ * sys.noisePSD n * Real.log 2) := by
    rw [hden_eq, sys.power_eq_of_chiSNR hwf n pBar hB, show sys.chiSNR n pBar B = χ from rfl]
    field_simp [hg.ne', hχ_pos.ne', hσ.ne', hB.ne', hlog2.ne']; ring
  have hexp_inv : Real.exp (-a * rs) * Real.exp (a * rs) = 1 := by rw [← Real.exp_add]; simp
  have hrhs_fac : κ - κ * Real.exp (-a * rs) =
      (κ * Real.exp (-a * rs)) * (Real.exp (a * rs) - 1) := by
    calc κ - κ * Real.exp (-a * rs)
        = κ * (Real.exp (-a * rs) * Real.exp (a * rs)) - κ * Real.exp (-a * rs) := by
          rw [hexp_inv, mul_one]
      _ = (κ * Real.exp (-a * rs)) * (Real.exp (a * rs) - 1) := by ring
  have hlhs_fac : κ * a * Real.exp (-a * rs) *
      (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
      (pBar + sys.circuitPower n) =
      (κ * Real.exp (-a * rs)) * (a * (sys.channelGain n * B /
        ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
        (pBar + sys.circuitPower n)) := by ring
  rw [hlhs_fac, hrhs_fac, mul_right_inj' (mul_ne_zero hκ.ne' (Real.exp_ne_zero _)), hfrac, hexp_rs]
  constructor <;> intro h <;> linarith

/-- If $\bar{p} > p_n^{\sec}(B)$ satisfies the $a$-scaled exponential-utility stationarity equation
for $f_n(x) = \kappa (1 - e^{-a x})$ with $\kappa, a, B > 0$, then $\max\{p_n^{\min}(B), \bar{p}\}$
maximizes $\varphi_n(\cdot, B)$ over $[p_n^{\min}(B), \infty)$. -/
theorem type2_userUEE_max_at_max_minPower_stationary (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B pBar : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hfun : sys.utilityFun n = type2Utility κ κ a) (hB : 0 < B)
    (hpBar : sys.secPowerGivenB n B < pBar)
    (hroot : (sys.chiSNR n pBar B) ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
      a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
        (sys.chiSNR n pBar B * sys.noisePSD n * Real.log 2) = a * B / Real.log 2 + 1) :
    ∀ p : ℝ, sys.minPowerGivenB n B ≤ p →
      sys.userUEE n p B ≤ sys.userUEE n (max (sys.minPowerGivenB n B) pBar) B := by
  let sysn := sys.withConstUtility (type2Utility κ κ a)
  have hcond2_n : sysn.Condition2 := sysn.condition2_of_type2Utility (fun _ ↦ κ) (fun _ ↦ κ)
    (fun _ ↦ a) (fun _ ↦ hκ) (fun _ ↦ ha) (fun _ ↦ rfl)
  have huee : sysn.userUEE n = sys.userUEE n := sys.userUEE_withConstUtility n hfun
  have hm : sysn.minPowerGivenB n B = sys.minPowerGivenB n B :=
    sys.minPowerGivenB_withConstUtility n _ B
  have hstat : deriv (fun q : ℝ ↦ sysn.userUEE n q B) pBar = 0 := by
    rw [huee]
    exact (sys.type2_stationary_iff_repaired_eq hwf hcond1 n hκ ha hfun hB hpBar).mpr hroot
  have hmax := sysn.userUEE_max_at_max_minPower_stationary
    (isWellFormed_withConstUtility hwf _) hcond1 hcond2_n n
    (Or.inr continuousWithinAt_type2Utility_zero) hB hpBar hstat
  intro p hp; rw [← huee, ← hm]; exact hmax p (by rwa [hm])

/-- Existence of an interior power $\bar{p} > p_n^{\sec}(B)$ solving the $a$-scaled
exponential-utility stationarity equation for $f_n(x) = \kappa (1 - e^{-a x})$ when
$\kappa, a, B > 0$. -/
theorem exists_type2_repaired_root (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (hfun : sys.utilityFun n = type2Utility κ κ a) (hB : 0 < B) :
    ∃ pBar > sys.secPowerGivenB n B,
      (sys.chiSNR n pBar B) ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
        a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
          (sys.chiSNR n pBar B * sys.noisePSD n * Real.log 2) = a * B / Real.log 2 + 1 := by
  let sysn := sys.withConstUtility (type2Utility κ κ a)
  have hcond2_n : sysn.Condition2 := sysn.condition2_of_type2Utility (fun _ ↦ κ) (fun _ ↦ κ)
    (fun _ ↦ a) (fun _ ↦ hκ) (fun _ ↦ ha) (fun _ ↦ rfl)
  obtain ⟨pBar, hpBar, hstat⟩ := sysn.exists_stationary_power_userUEE_of_map_zero
    (isWellFormed_withConstUtility hwf _) hcond1 hcond2_n n hB
    continuousWithinAt_type2Utility_zero (by simp [sysn, withConstUtility, type2Utility_def])
  rw [sys.userUEE_withConstUtility n hfun] at hstat
  exact ⟨pBar, hpBar,
    (sys.type2_stationary_iff_repaired_eq hwf hcond1 n hκ ha hfun hB hpBar).mp hstat⟩

private lemma type2_repaired_lhs_eq_unscaled_lhs_iff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (a B : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    χ ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
        a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
          (χ * sys.noisePSD n * Real.log 2) =
      χ ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
        (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
          (χ * sys.noisePSD n * Real.log 2) ↔
      a = 1 ∨ sys.noisePSD n * B = sys.channelGain n * sys.circuitPower n := by
  have hden : 0 < χ * sys.noisePSD n * Real.log 2 :=
    mul_pos (mul_pos hχ (hwf.noisePSD_pos n)) (Real.log_pos one_lt_two)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsub : (a - 1) * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
        (χ * sys.noisePSD n * Real.log 2) = 0 := by rw [sub_mul, one_mul, sub_div]; linarith
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right hden.ne')).imp
      sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl | hbal)
    · simp
    · simp [hbal]

/-- The $a$-scaled exponential-utility stationarity equation agrees with its unscaled counterpart
for all $\chi > 0$ if and only if $a = 1$ or $\sigma_n^2 B = g_n p_n^{\mathrm{cir}}$. -/
theorem type2_repaired_iff_unscaled (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    (∀ χ > 0,
      (χ ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
          a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
            (χ * sys.noisePSD n * Real.log 2) = a * B / Real.log 2 + 1 ↔
        χ ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate n) +
          (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
            (χ * sys.noisePSD n * Real.log 2) = a * B / Real.log 2 + 1)) ↔
      a = 1 ∨ sys.noisePSD n * B = sys.channelGain n * sys.circuitPower n := by
  refine ⟨fun hall ↦ ?_, fun hcond χ hχ ↦ by
    rw [(sys.type2_repaired_lhs_eq_unscaled_lhs_iff hwf n a B hχ).mpr hcond]⟩
  let sysn := sys.withConstUtility (type2Utility 1 1 a)
  obtain ⟨pBar, hpBar, hroot⟩ := sysn.exists_type2_repaired_root
    (isWellFormed_withConstUtility hwf _) hcond1 n one_pos ha rfl hB
  have hp0 : 0 ≤ pBar := (sysn.secPowerGivenB_nonneg (isWellFormed_withConstUtility hwf _)
    hcond1 n hB).trans hpBar.le
  have hχ_pos : 0 < sys.chiSNR n pBar B := by
    have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n; rw [chiSNR_def]; positivity
  have hroot_sys : (sys.chiSNR n pBar B) ^ (a * B / Real.log 2) *
      Real.exp (-a * sys.eavesdropRate n) +
      a * (sys.noisePSD n * B - sys.channelGain n * sys.circuitPower n) /
        (sys.chiSNR n pBar B * sys.noisePSD n * Real.log 2) = a * B / Real.log 2 + 1 := hroot
  exact (sys.type2_repaired_lhs_eq_unscaled_lhs_iff hwf n a B hχ_pos).mp
    (hroot_sys.trans ((hall (sys.chiSNR n pBar B) hχ_pos).mp hroot_sys).symm)

end FDMANetwork

private lemma one_half_lt_log_two_and_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h1
  have h3 := Real.log_lt_log two_pos
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
  rw [Real.log_exp] at h3; exact ⟨by linarith, h3⟩

/-- Counterexample on a well-formed $1$-user exponential-utility network showing that a solution
$\chi > 1$ of the unscaled SNR equation (omitting the factor $a$) can exceed $p_0^{\min}(B)$, have
non-zero power derivative, and fail to maximize $\varphi_0(\cdot, B)$ over
$[p_0^{\min}(B), \infty)$. -/
theorem exists_counterexample_lemma11_unscaled :
    ∃ (sys : FDMANetwork 1) (κ a B χ : ℝ),
      0 < κ ∧ 0 < a ∧ a < 1 ∧ 0 < B ∧ 1 < χ ∧
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
      sys.utilityFun 0 = type2Utility κ κ a ∧
      χ ^ (a * B / Real.log 2) * Real.exp (-a * sys.eavesdropRate 0) +
        (sys.noisePSD 0 * B - sys.channelGain 0 * sys.circuitPower 0) /
          (χ * sys.noisePSD 0 * Real.log 2) = a * B / Real.log 2 + 1 ∧
      sys.minPowerGivenB 0 B < (χ - 1) * (sys.noisePSD 0 * B / sys.channelGain 0) ∧
      deriv (fun q : ℝ ↦ sys.userUEE 0 q B)
        ((χ - 1) * (sys.noisePSD 0 * B / sys.channelGain 0)) ≠ 0 ∧
      ∃ pFeas ≥ sys.minPowerGivenB 0 B,
        sys.userUEE 0
          (max (sys.minPowerGivenB 0 B) ((χ - 1) * (sys.noisePSD 0 * B / sys.channelGain 0))) B <
        sys.userUEE 0 pFeas B := by
  let sys : FDMANetwork 1 :=
    { bTotal := 2, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 4, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type2Utility 1 1 (1 / 2) }
  have hwf : sys.IsWellFormed :=
    ⟨by norm_num, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ by norm_num, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ one_pos)
  have hcond2 : sys.Condition2 := sys.condition2_of_type2Utility (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 1 / 2) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (fun _ ↦ rfl)
  obtain ⟨hlog2_gt, hlog2_lt⟩ := one_half_lt_log_two_and_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let h : ℝ → ℝ := fun x ↦ x ^ ((1 / 2 : ℝ) / Real.log 2) - 3 / (x * Real.log 2)
  set T : ℝ := (1 / 2 : ℝ) / Real.log 2 + 1
  have hh_cont : ContinuousOn h (Icc (2 : ℝ) 16) := by
    have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) / Real.log 2)) (Icc 2 16) :=
      (Real.continuous_exp.comp_continuousOn ((continuousOn_id.log fun x hx ↦ by
        dsimp; linarith [hx.1]).mul continuousOn_const)).congr fun x hx ↦ by
        dsimp; exact Real.rpow_def_of_pos (show 0 < x by linarith [hx.1]) ((1 / 2 : ℝ) / Real.log 2)
    exact hrpow.sub (continuousOn_const.div (continuousOn_id.mul continuousOn_const)
      fun _ hx ↦ mul_ne_zero (by linarith [hx.1]) hlog2.ne')
  have hh2_lt : h 2 < T := by
    have hrpow2 : (2 : ℝ) ^ ((1 / 2 : ℝ) / Real.log 2) = Real.exp (1 / 2) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp [hlog2.ne']
    have hexp_lt2 : Real.exp (1 / 2) < 2 := by
      simpa only [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hlog2_gt
    have hdiv_gt : (3 / 2 : ℝ) < 3 / (2 * Real.log 2) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hT_gt : (3 / 2 : ℝ) < T := by
      dsimp [T]; linarith [(lt_div_iff₀ hlog2).mpr (by linarith : (1 / 2 : ℝ) * Real.log 2 < 1 / 2)]
    dsimp [h]; rw [hrpow2]; linarith
  have hh16_gt : T < h 16 := by
    have hrpow16 : (16 : ℝ) ^ ((1 / 2 : ℝ) / Real.log 2) = Real.exp 2 := by
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16), h16]
      congr 1; field_simp [hlog2.ne']; ring
    have hexp2_gt3 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hdiv_lt : 3 / (16 * Real.log 2) < 3 / 8 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hT_lt2 : T < 2 := by dsimp [T]; linarith [(div_lt_one hlog2).mpr hlog2_gt]
    dsimp [h]; rw [hrpow16]; linarith
  obtain ⟨χ, hχ_mem, hχ_eq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 16) hh_cont
    ⟨hh2_lt.le, hh16_gt.le⟩
  have hχ_gt2 : 2 < χ := lt_of_le_of_ne hχ_mem.1 fun heq ↦ by rw [← heq] at hχ_eq; linarith
  have hunscaled_eq : χ ^ ((1 / 2 : ℝ) * 1 / Real.log 2) * Real.exp (-(1 / 2 : ℝ) * 0) +
      (1 * 1 - 1 * 4) / (χ * 1 * Real.log 2) = (1 / 2 : ℝ) * 1 / Real.log 2 + 1 := by
    dsimp [h, T] at hχ_eq; rw [show (1 * 1 - 1 * 4 : ℝ) = -3 by norm_num, neg_div]
    simp only [mul_one, mul_zero, Real.exp_zero]; linarith
  set pU : ℝ := (χ - 1) * (sys.noisePSD 0 * 1 / sys.channelGain 0)
  have hpU_eq : pU = χ - 1 := by simp [pU, sys]
  have hpmin : sys.minPowerGivenB 0 1 = 1 := by simp [sys, FDMANetwork.minPowerGivenB_def]; norm_num
  have hpsec : sys.secPowerGivenB 0 1 = 0 := by simp [sys, FDMANetwork.secPowerGivenB_def]
  have hpmin_lt : sys.minPowerGivenB 0 1 < pU := by rw [hpmin, hpU_eq]; linarith
  have hpsec_lt : sys.secPowerGivenB 0 1 < pU := by rw [hpsec, hpU_eq]; linarith
  have hchi_pU : sys.chiSNR 0 pU 1 = χ := sys.chiSNR_of_power hwf 0 χ one_pos
  have hderiv_ne : deriv (fun q : ℝ ↦ sys.userUEE 0 q 1) pU ≠ 0 := fun h0 ↦ by
    have hrep := (sys.type2_stationary_iff_repaired_eq hwf hcond1 0 one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) rfl one_pos hpsec_lt).mp h0
    rw [hchi_pU] at hrep; simp only [sys] at hrep
    have hor := (sys.type2_repaired_lhs_eq_unscaled_lhs_iff hwf 0 (1 / 2) 1
      (by linarith : 0 < χ)).mp (by simpa [sys] using hrep.trans hunscaled_eq.symm)
    simp only [sys] at hor
    rcases hor with ha1 | hbal
    · norm_num at ha1
    · norm_num at hbal
  have hnot_max : ∃ pFeas ≥ sys.minPowerGivenB 0 1,
      sys.userUEE 0 (max (sys.minPowerGivenB 0 1) pU) 1 < sys.userUEE 0 pFeas 1 := by
    by_contra hmax; push Not at hmax; rw [max_eq_right hpmin_lt.le] at hmax
    have hloc : IsLocalMax (fun q : ℝ ↦ sys.userUEE 0 q 1) pU := by
      filter_upwards [Ioi_mem_nhds hpmin_lt] with q hq using hmax q (mem_Ioi.mp hq).le
    exact hderiv_ne hloc.deriv_eq_zero
  exact ⟨sys, 1, 1 / 2, 1, χ, one_pos, by norm_num, by norm_num, one_pos, by linarith,
    hwf, hcond1, hcond2, rfl, by simpa [sys] using hunscaled_eq, hpmin_lt, hderiv_ne, hnot_max⟩

/-! ### 4. Lemma 12 — Type 3 Closed-Form Lambert-$W$ Power & Optimality (Appendix C.1 & D.4) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Closed-form Lambert-$W$ shifted SNR $\chi_n$ for power-law utility $f_n(x) = \kappa x^a$. -/
def type3StationaryChi (sys : FDMANetwork N) (n : Fin N) (a B : ℝ) : ℝ :=
  Real.exp (a + sys.eavesdropRate n * Real.log 2 / B +
    Real.lambertW ((a * sys.channelGain n * sys.circuitPower n / (sys.noisePSD n * B) - a) *
      Real.exp (-a - sys.eavesdropRate n * Real.log 2 / B)))

/-- Definitional unfolding of `type3StationaryChi`. -/
theorem type3StationaryChi_def (sys : FDMANetwork N) (n : Fin N) (a B : ℝ) :
    sys.type3StationaryChi n a B =
      Real.exp (a + sys.eavesdropRate n * Real.log 2 / B +
        Real.lambertW ((a * sys.channelGain n * sys.circuitPower n / (sys.noisePSD n * B) - a) *
          Real.exp (-a - sys.eavesdropRate n * Real.log 2 / B))) := rfl

/-- Closed-form stationary transmission power $(\chi_n - 1) \frac{\sigma_n^2 B}{g_n}$ associated
with `type3StationaryChi`. -/
def type3StationaryPower (sys : FDMANetwork N) (n : Fin N) (a B : ℝ) : ℝ :=
  (sys.type3StationaryChi n a B - 1) * (sys.noisePSD n * B / sys.channelGain n)

/-- Definitional unfolding of `type3StationaryPower`. -/
theorem type3StationaryPower_def (sys : FDMANetwork N) (n : Fin N) (a B : ℝ) :
    sys.type3StationaryPower n a B =
      (sys.type3StationaryChi n a B - 1) * (sys.noisePSD n * B / sys.channelGain n) := rfl

private lemma type3_lambertW_arg_bounds (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {a B : ℝ} (ha0 : 0 < a) (_ha1 : a < 1) (hB : 0 < B) :
    -Real.exp (-1) ≤
        (a * sys.channelGain n * sys.circuitPower n / (sys.noisePSD n * B) - a) *
          Real.exp (-a - sys.eavesdropRate n * Real.log 2 / B) ∧
      -a < Real.lambertW
        ((a * sys.channelGain n * sys.circuitPower n / (sys.noisePSD n * B) - a) *
          Real.exp (-a - sys.eavesdropRate n * Real.log 2 / B)) := by
  set c := sys.eavesdropRate n * Real.log 2 / B
  set d := a * sys.channelGain n * sys.circuitPower n / (sys.noisePSD n * B)
  set z := (d - a) * Real.exp (-a - c)
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hpc := hwf.circuitPower_pos n
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (hcond1 n).2.2 (Real.log_pos one_lt_two).le) hB.le
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have ha_exp_ge : -Real.exp (-1) ≤ (-a) * Real.exp (-a) := by
    have h2 := mul_le_mul_of_nonneg_right
      (show a ≤ Real.exp (a - 1) by linarith [Real.add_one_le_exp (a - 1)]) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show a - 1 + -a = -1 by ring] at h2; linarith
  have hexp_c_le1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz_gt : (-a) * Real.exp (-a) < z := by
    dsimp [z]; rw [show -a - c = -a + -c by ring, Real.exp_add]
    have hd_pos_mul : 0 < d * (Real.exp (-a) * Real.exp (-c)) := by positivity
    nlinarith [hexp_c_le1, mul_neg_of_neg_of_pos (by linarith : -a < 0) (Real.exp_pos (-a))]
  have hz_ge : -Real.exp (-1) ≤ z := ha_exp_ge.trans hz_gt.le
  have hW_lt := Real.lambertW_strictMonoOn ha_exp_ge hz_ge hz_gt
  rw [Real.lambertW_mul_exp_self (by linarith : -1 ≤ -a)] at hW_lt
  exact ⟨hz_ge, hW_lt⟩

/-- For $0 < a < 1$ and $B > 0$, `type3StationaryPower` strictly exceeds $p_n^{\sec}(B)$. -/
theorem type3StationaryPower_gt_secPowerGivenB (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {a B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hB : 0 < B) :
    sys.secPowerGivenB n B < sys.type3StationaryPower n a B := by
  obtain ⟨_, hW_gt⟩ := sys.type3_lambertW_arg_bounds hwf hcond1 n ha0 ha1 hB
  have hchi_gt : (2 : ℝ) ^ (sys.eavesdropRate n / B) < sys.type3StationaryChi n a B := by
    rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * (sys.eavesdropRate n / B) =
      sys.eavesdropRate n * Real.log 2 / B by ring, type3StationaryChi_def]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [secPowerGivenB_def, type3StationaryPower_def,
    show ((2 : ℝ) ^ (sys.eavesdropRate n / B) - 1) * sys.noisePSD n * B / sys.channelGain n =
      ((2 : ℝ) ^ (sys.eavesdropRate n / B) - 1) * (sys.noisePSD n * B / sys.channelGain n) by ring]
  exact mul_lt_mul_of_pos_right (by linarith)
    (div_pos (mul_pos (hwf.noisePSD_pos n) hB) (hwf.channelGain_pos n))

/-- For power-law utility $f_n(x) = \kappa x^a$ with $0 < a < 1$ and $B > 0$,
`type3StationaryPower` satisfies $\nabla_{p_n} \varphi_n(\bar{p}, B) = 0$. -/
theorem deriv_userUEE_type3StationaryPower_eq_zero (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hfun : sys.utilityFun n = type3Utility κ a) (hB : 0 < B) :
    deriv (fun q : ℝ ↦ sys.userUEE n q B) (sys.type3StationaryPower n a B) = 0 := by
  set pBar := sys.type3StationaryPower n a B; set χ := sys.type3StationaryChi n a B
  have hpBar_sec := sys.type3StationaryPower_gt_secPowerGivenB hwf hcond1 n ha0 ha1 hB
  have hp0 : 0 ≤ pBar := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hpBar_sec.le
  have hrs := (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp0 hB).mpr hpBar_sec
  have hf : DifferentiableAt ℝ (sys.utilityFun n) (sys.secrecyRate n pBar B) :=
    hfun ▸ differentiableAt_type3Utility hrs
  rw [sys.deriv_userUEE_power_eq_zero_iff_of_differentiableAt hwf hcond1 n hB hpBar_sec hf, hfun,
    deriv_type3Utility hrs, type3Utility_def]
  obtain ⟨hz_ge, _⟩ := sys.type3_lambertW_arg_bounds hwf hcond1 n ha0 ha1 hB
  set c := sys.eavesdropRate n * Real.log 2 / B
  set d := a * sys.channelGain n * sys.circuitPower n / (sys.noisePSD n * B)
  set z := (d - a) * Real.exp (-a - c); set w := Real.lambertW z
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hχ_pos : 0 < χ := by dsimp [χ, type3StationaryChi]; exact Real.exp_pos _
  have hw_eq : w * Real.exp w = z := Real.lambertW_mul_exp hz_ge
  have hlog_chi : Real.log χ = a + c + w := by
    dsimp [χ, type3StationaryChi, c, d, z, w]; exact Real.log_exp _
  have hw_div : (d - a) / χ = w := by
    have hχ_exp : χ = Real.exp (a + c) * Real.exp w := by
      dsimp [χ, type3StationaryChi, c, d, z, w]; rw [Real.exp_add]
    rw [hχ_exp, div_eq_iff (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))]
    have hz_def : d - a = z * Real.exp (a + c) := by
      dsimp [z]; rw [show -a - c = -(a + c) by ring, Real.exp_neg]
      field_simp [(Real.exp_ne_zero (a + c))]
    rw [hz_def, ← hw_eq]; ring
  have hchi_pBar : sys.chiSNR n pBar B = χ := sys.chiSNR_of_power hwf n χ hB
  have hrs_val : sys.secrecyRate n pBar B = (B / Real.log 2) * (a + (d - a) / χ) := by
    rw [secrecyRate_def, transmissionRate_def, Real.logb, ← chiSNR_def, hchi_pBar, hlog_chi, hw_div]
    dsimp [c]; field_simp [hB.ne', hlog2.ne']; ring
  have hlhs_val : a * (sys.channelGain n * B /
        ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
        (pBar + sys.circuitPower n) = sys.secrecyRate n pBar B := by
    have hden : sys.noisePSD n * B + sys.channelGain n * pBar = χ * sys.noisePSD n * B := by
      have h := hchi_pBar; rw [chiSNR_def] at h; field_simp [hσ.ne', hB.ne'] at h; linarith
    rw [hden, hrs_val, show pBar = (χ - 1) * (sys.noisePSD n * B / sys.channelGain n) from rfl]
    dsimp [d]; field_simp [hg.ne', hχ_pos.ne', hσ.ne', hB.ne', hlog2.ne']; ring
  calc κ * a * sys.secrecyRate n pBar B ^ (a - 1) *
        (sys.channelGain n * B / ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
        (pBar + sys.circuitPower n)
      = κ * (sys.secrecyRate n pBar B ^ (a - 1) * (a * (sys.channelGain n * B /
          ((sys.noisePSD n * B + sys.channelGain n * pBar) * Real.log 2)) *
          (pBar + sys.circuitPower n))) := by ring
    _ = κ * sys.secrecyRate n pBar B ^ a := by
          rw [hlhs_val, ← Real.rpow_add_one hrs.ne' (a - 1), sub_add_cancel]

/-- For power-law utility $f_n(x) = \kappa x^a$ with $\kappa > 0$, $0 < a < 1$, and $B > 0$,
$\max\{p_n^{\min}(B), \mathrm{type3StationaryPower}\ n\ a\ B\}$ maximizes $\varphi_n(\cdot, B)$
over $[p_n^{\min}(B), \infty)$. -/
theorem type3_userUEE_max_at_max_minPower_stationary (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {κ a B : ℝ} (hκ : 0 < κ) (ha0 : 0 < a) (ha1 : a < 1)
    (hfun : sys.utilityFun n = type3Utility κ a) (hB : 0 < B) :
    ∀ p : ℝ, sys.minPowerGivenB n B ≤ p →
      sys.userUEE n p B ≤
        sys.userUEE n (max (sys.minPowerGivenB n B) (sys.type3StationaryPower n a B)) B := by
  let sysn := sys.withConstUtility (type3Utility κ a)
  have hwf_n := isWellFormed_withConstUtility hwf (type3Utility κ a)
  have hcond2_n : sysn.Condition2 := sysn.condition2_of_type3Utility (fun _ ↦ κ) (fun _ ↦ a)
    (fun _ ↦ hκ) (fun _ ↦ ha0) (fun _ ↦ ha1) (fun _ ↦ rfl)
  have huee : sysn.userUEE n = sys.userUEE n := sys.userUEE_withConstUtility n hfun
  have hm : sysn.minPowerGivenB n B = sys.minPowerGivenB n B :=
    sys.minPowerGivenB_withConstUtility n _ B
  have ht3 : sysn.type3StationaryPower n a B = sys.type3StationaryPower n a B := by
    simp [sysn, type3StationaryPower_def, type3StationaryChi_def, withConstUtility]
  have hpBar_sec := sysn.type3StationaryPower_gt_secPowerGivenB hwf_n hcond1 n ha0 ha1 hB
  have hstat := sysn.deriv_userUEE_type3StationaryPower_eq_zero hwf_n hcond1 n ha0 ha1 rfl hB
  have hmax := sysn.userUEE_max_at_max_minPower_stationary hwf_n hcond1 hcond2_n n
    (Or.inr (continuousWithinAt_type3Utility_zero ha0)) hB hpBar_sec hstat
  intro p hp; rw [← huee, ← hm, ← ht3]; exact hmax p (by rwa [hm])

end FDMANetwork

/-- Counterexample on a well-formed $1$-user power-law network showing that omitting
`Real.lambertW` inside the outer exponential yields a candidate power above $p_0^{\min}(B)$ with
non-zero derivative that fails to maximize $\varphi_0(\cdot, B)$ over $[p_0^{\min}(B), \infty)$. -/
theorem exists_counterexample_lemma12_proof_eq_abd3 :
    ∃ (sys : FDMANetwork 1) (κ a B : ℝ),
      0 < κ ∧ 0 < a ∧ a < 1 ∧ 0 < B ∧
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
      sys.utilityFun 0 = type3Utility κ a ∧
      (let χAbd3 : ℝ := Real.exp (a + sys.eavesdropRate 0 * Real.log 2 / B +
        (a * sys.channelGain 0 * sys.circuitPower 0 / (sys.noisePSD 0 * B) - a) *
          Real.exp (-a - sys.eavesdropRate 0 * Real.log 2 / B))
       let pAbd3 : ℝ := (χAbd3 - 1) * (sys.noisePSD 0 * B / sys.channelGain 0)
       sys.minPowerGivenB 0 B < pAbd3 ∧
       deriv (fun q : ℝ ↦ sys.userUEE 0 q B) pAbd3 ≠ 0 ∧
       ∃ pFeas ≥ sys.minPowerGivenB 0 B,
         sys.userUEE 0 (max (sys.minPowerGivenB 0 B) pAbd3) B < sys.userUEE 0 pFeas B) := by
  let sys : FDMANetwork 1 :=
    { bTotal := 2, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 3, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type3Utility 1 (1 / 2) }
  have hwf : sys.IsWellFormed :=
    ⟨by norm_num, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ by norm_num, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ one_pos)
  have hcond2 : sys.Condition2 := sys.condition2_of_type3Utility (fun _ ↦ 1) (fun _ ↦ 1 / 2)
    (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ rfl)
  set z : ℝ := Real.exp (-1 / 2)
  have hz_pos : 0 < z := Real.exp_pos _
  have hz_gt_half : (1 / 2 : ℝ) < z := by
    dsimp [z]; linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  let χAbd3 : ℝ := Real.exp ((1 / 2 : ℝ) + sys.eavesdropRate 0 * Real.log 2 / 1 +
    ((1 / 2 : ℝ) * sys.channelGain 0 * sys.circuitPower 0 / (sys.noisePSD 0 * 1) - 1 / 2) *
      Real.exp (-(1 / 2 : ℝ) - sys.eavesdropRate 0 * Real.log 2 / 1))
  let pAbd3 : ℝ := (χAbd3 - 1) * (sys.noisePSD 0 * 1 / sys.channelGain 0)
  have hχ_eq : χAbd3 = Real.exp (1 / 2 + z) := by dsimp [χAbd3, z, sys]; norm_num
  have hp_eq : pAbd3 = χAbd3 - 1 := by simp [pAbd3, sys]
  have hpmin : sys.minPowerGivenB 0 1 = 1 := by
    simp [sys, FDMANetwork.minPowerGivenB_def]; norm_num
  have hpsec : sys.secPowerGivenB 0 1 = 0 := by simp [sys, FDMANetwork.secPowerGivenB_def]
  have hχ_gt2 : 2 < χAbd3 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [hχ_eq]; exact he1.trans (Real.exp_lt_exp.mpr (by linarith))
  have hpmin_lt : sys.minPowerGivenB 0 1 < pAbd3 := by rw [hpmin, hp_eq]; linarith
  have hpsec_lt : sys.secPowerGivenB 0 1 < pAbd3 := by rw [hpsec, hp_eq]; linarith
  have hderiv_ne : deriv (fun q : ℝ ↦ sys.userUEE 0 q 1) pAbd3 ≠ 0 := fun h0 ↦ by
    have hrs_pos : 0 < sys.secrecyRate 0 pAbd3 1 :=
      (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf 0 (by rw [hp_eq]; linarith) one_pos).mpr
        hpsec_lt
    have hstat := (sys.deriv_userUEE_power_eq_zero_iff hwf hcond1 hcond2 0 one_pos hpsec_lt).mp h0
    simp only [deriv_type3Utility hrs_pos, type3Utility_def, sys, one_mul, mul_one] at hstat
    have hr_pow : sys.secrecyRate 0 pAbd3 1 ^ ((1 / 2 : ℝ) - 1) *
        sys.secrecyRate 0 pAbd3 1 = sys.secrecyRate 0 pAbd3 1 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hrs_pos.ne']; norm_num
    rw [show 1 / 2 * sys.secrecyRate 0 pAbd3 1 ^ ((1 / 2 : ℝ) - 1) *
        (1 / ((1 + pAbd3) * Real.log 2)) * (pAbd3 + 3) =
      sys.secrecyRate 0 pAbd3 1 ^ ((1 / 2 : ℝ) - 1) *
        (1 / 2 * (1 / ((1 + pAbd3) * Real.log 2)) * (pAbd3 + 3)) by ring, ← hr_pow] at hstat
    have h1 := mul_left_cancel₀ (Real.rpow_pos_of_pos hrs_pos ((1 / 2 : ℝ) - 1)).ne' hstat
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrs_val : sys.secrecyRate 0 pAbd3 1 = (1 / 2 + z) / Real.log 2 := by
      simp only [FDMANetwork.secrecyRate_def, FDMANetwork.transmissionRate_def, Real.logb, sys,
        one_mul, div_one, sub_zero, hp_eq, add_sub_cancel, hχ_eq, Real.log_exp]
    rw [hrs_val, hp_eq] at h1
    have h1' : (1 / 2 + 1 / χAbd3) / Real.log 2 = (1 / 2 + z) / Real.log 2 := by
      rw [← h1, show 1 + (χAbd3 - 1) = χAbd3 by ring]; field_simp [hlog2.ne']; ring
    have hχ_inv : 1 / χAbd3 = z := by linarith [(div_left_inj₀ hlog2.ne').mp h1']
    have hprod : χAbd3 * z = 1 := by rw [← hχ_inv]; field_simp [(by linarith : χAbd3 ≠ 0)]
    rw [hχ_eq, Real.exp_add] at hprod
    have hinv : Real.exp (1 / 2 : ℝ) * z = 1 := by dsimp [z]; rw [← Real.exp_add]; norm_num
    have hexp_z : Real.exp z = 1 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith [Real.add_one_lt_exp hz_pos.ne']
  have hnot_max : ∃ pFeas ≥ sys.minPowerGivenB 0 1,
      sys.userUEE 0 (max (sys.minPowerGivenB 0 1) pAbd3) 1 < sys.userUEE 0 pFeas 1 := by
    by_contra hmax; push Not at hmax; rw [max_eq_right hpmin_lt.le] at hmax
    have hloc : IsLocalMax (fun q : ℝ ↦ sys.userUEE 0 q 1) pAbd3 := by
      filter_upwards [Ioi_mem_nhds hpmin_lt] with q hq using hmax q (mem_Ioi.mp hq).le
    exact hderiv_ne hloc.deriv_eq_zero
  exact ⟨sys, 1, 1 / 2, 1, one_pos, by norm_num, by norm_num, one_pos, hwf, hcond1, hcond2, rfl,
    hpmin_lt, hderiv_ne, hnot_max⟩

/-! ### 5. Single-User Bandwidth-Slice Rate Inversion and Uniform Objective Bounds (App. C.2–C.3) -/

/-- Strict positivity of $\log_2(1 + x) - \frac{x}{(1 + x) \ln 2} > 0$ for $x > 0$. -/
theorem logb_two_sub_div_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.logb 2 (1 + x) - x / ((1 + x) * Real.log 2) :=
  logb_two_one_add_sub_div_pos hx

/-- Derivative of $t \mapsto \log_2(1 + t) - \frac{t}{(1 + t) \ln 2}$ for $t > -1$. -/
theorem hasDerivAt_logb_two_sub_div {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + t) - t / ((1 + t) * Real.log 2))
      (x / ((1 + x) ^ 2 * Real.log 2)) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
    simpa using h1.log hx1.ne'
  have hinv := (hasDerivAt_const x (1 : ℝ)).div h1 hx1.ne'
  have hcomb : HasDerivAt (fun t : ℝ ↦ (Real.log (1 + t) + 1 / (1 + t) - 1) / Real.log 2)
      (x / ((1 + x) ^ 2 * Real.log 2)) x := by
    refine (((hlog.add hinv).sub_const 1).div_const (Real.log 2)).congr_deriv ?_
    field_simp [hx1.ne', hlog2.ne']; ring
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  have ht1 : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
  rw [Real.logb]; field_simp [ht1, hlog2.ne']; ring

/-- Strict monotonicity of $t \mapsto \log_2(1 + t) - \frac{t}{(1 + t) \ln 2}$ on $(0, \infty)$. -/
theorem strictMonoOn_logb_two_sub_div :
    StrictMonoOn (fun t : ℝ ↦ Real.logb 2 (1 + t) - t / ((1 + t) * Real.log 2)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_logb_two_sub_div (by linarith [mem_Ioi.mp ht])).continuousAt
      |>.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_logb_two_sub_div (by linarith [mem_Ioi.mp ht])).deriv]
  have ht0 : 0 < t := ht; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity

namespace FDMANetwork

variable {N : ℕ}

/-- Partial derivative of $b \mapsto r_n(p, b)$ for $p \ge 0$ and $B > 0$. -/
theorem hasDerivAt_transmissionRate_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    HasDerivAt (fun b : ℝ ↦ sys.transmissionRate n p b)
      (Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) -
        (sys.channelGain n * p / (sys.noisePSD n * B)) /
          ((1 + sys.channelGain n * p / (sys.noisePSD n * B)) * Real.log 2)) B := by
  have hin : HasDerivAt (fun b : ℝ ↦ (p, b)) (0, 1) B :=
    (hasDerivAt_const B p).prodMk (hasDerivAt_id B)
  exact ((sys.hasFDerivAt_transmissionRate hwf n hp hB).comp_hasDerivAt B hin).congr_deriv (by simp)

/-- For $p > 0$, $B \mapsto r_n(p, B)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_transmissionRate_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun b : ℝ ↦ sys.transmissionRate n p b) (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun _ hb ↦
    (sys.hasDerivAt_transmissionRate_bandwidth hwf n hp.le hb).continuousAt.continuousWithinAt)
    fun b hb ↦ ?_
  rw [interior_Ioi] at hb; rw [(sys.hasDerivAt_transmissionRate_bandwidth hwf n hp.le hb).deriv]
  exact logb_two_sub_div_pos
    (div_pos (mul_pos (hwf.channelGain_pos n) hp) (mul_pos (hwf.noisePSD_pos n) hb))

/-- Strict asymptotic upper cap $r_n(p, B) < \frac{g_n p}{\sigma_n^2 \ln 2}$ for $p > 0, B > 0$. -/
theorem transmissionRate_lt_asymptotic_cap (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    sys.transmissionRate n p B < sys.channelGain n * p / (sys.noisePSD n * Real.log 2) := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set x := sys.channelGain n * p / (sys.noisePSD n * B)
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog_lt : Real.log (1 + x) < x := by
    linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by linarith : 1 + x ≠ 1)]
  rw [transmissionRate_def, Real.logb,
    ← show x = sys.channelGain n * p / (sys.noisePSD n * B) from rfl]
  refine (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog_lt hlog2) hB).trans_eq ?_
  dsimp [x]; field_simp [hB.ne', hσ.ne', hlog2.ne']

/-- Right-hand limit $\lim_{B \to 0^+} r_n(p, B) = 0$ for $p \ge 0$. -/
theorem tendsto_transmissionRate_bandwidth_zero_right (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun b : ℝ ↦ sys.transmissionRate n p b) (𝓝[Ioi 0] 0) (𝓝 0) := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c := sys.channelGain n * p / sys.noisePSD n; have hc : 0 ≤ c := by dsimp [c]; positivity
  set K := 2 * Real.sqrt (1 + c) / Real.log 2
  have hupper : Tendsto (fun b : ℝ ↦ K * Real.sqrt b) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hs := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.sqrt_zero] at hs; simpa using hs.const_mul K
  have hev : ∀ᶠ b in 𝓝[Ioi 0] (0 : ℝ), b ∈ Ioo (0 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds one_pos] with b hb1 hb0 using ⟨hb0, hb1⟩
  refine squeeze_zero' (hev.mono fun b hb ↦ ?_) (hev.mono fun b hb ↦ ?_) hupper
  · rw [transmissionRate_def]
    exact mul_nonneg hb.1.le (Real.logb_nonneg one_lt_two
      (by linarith [div_nonneg (mul_nonneg hg.le hp) (mul_pos hσ hb.1).le]))
  · have hb0 := hb.1; have hu_pos : 0 < (1 + c) / b := div_pos (by linarith) hb0
    have hle_u : 1 + c / b ≤ (1 + c) / b := by rw [add_div]; linarith [(one_le_div hb0).mpr hb.2.le]
    have hlog_u : Real.log ((1 + c) / b) ≤ 2 * Real.sqrt ((1 + c) / b) := by
      have hsq : (Real.sqrt ((1 + c) / b)) ^ 2 = (1 + c) / b := Real.sq_sqrt hu_pos.le
      have hlog_sq : Real.log ((1 + c) / b) = 2 * Real.log (Real.sqrt ((1 + c) / b)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; ring
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)]
    have hlog_le : Real.log (1 + c / b) ≤ 2 * Real.sqrt (1 + c) / Real.sqrt b :=
      (Real.log_le_log (by positivity) hle_u).trans
        (hlog_u.trans_eq (by rw [Real.sqrt_div (by linarith : 0 ≤ 1 + c), mul_div_assoc]))
    rw [transmissionRate_def, show sys.channelGain n * p / (sys.noisePSD n * b) = c / b by
      dsimp [c]; ring, Real.logb]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog2.le) hb0.le).trans_eq
      ?_
    rw [show b * ((2 * Real.sqrt (1 + c) / Real.sqrt b) / Real.log 2) = K * (b / Real.sqrt b) by
      dsimp [K]; ring, Real.div_sqrt]

/-- Infinite-bandwidth limit $\lim_{B \to \infty} r_n(p, B) = \frac{g_n p}{\sigma_n^2 \ln 2}$. -/
theorem tendsto_transmissionRate_bandwidth_atTop (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (p : ℝ) :
    Tendsto (fun b : ℝ ↦ sys.transmissionRate n p b) atTop
      (𝓝 (sys.channelGain n * p / (sys.noisePSD n * Real.log 2))) := by
  set c := sys.channelGain n * p / sys.noisePSD n
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + c * t) / Real.log 2
  have hφ_deriv : HasDerivAt φ (c / Real.log 2) 0 := by
    simpa [φ] using (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1 |>.log (by norm_num))
      |>.div_const (Real.log 2)
  have hinv : Tendsto (fun b : ℝ ↦ b⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      eventually_gt_atTop (0 : ℝ) |>.mono fun _ hb ↦ inv_ne_zero hb.ne'⟩
  rw [← show c / Real.log 2 = sys.channelGain n * p / (sys.noisePSD n * Real.log 2) by
    dsimp [c]; ring]
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).comp hinv).congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [zero_add, show φ 0 = 0 by simp [φ], sub_zero, inv_inv, smul_eq_mul]
  simp only [φ, transmissionRate_def, Real.logb]
  congr 3; dsimp [c]; field_simp [(hwf.noisePSD_pos n).ne', hb.ne']

/-- Minimum required bandwidth $B_n^{\min}(p_n)$ solving $r_n(p_n, B_n^{\min}) = r_n^{\min}$ when a
positive solution exists, with fallback $0$ otherwise. -/
def minBandwidthGivenP (sys : FDMANetwork N) (n : Fin N) (p : ℝ) : ℝ := by
  classical
  exact if h : ∃ B > 0, sys.transmissionRate n p B = sys.minRate n then Classical.choose h else 0

/-- Exact existence criterion for $B > 0$ solving $r_n(p, B) = r_n^{\min}$ when $p > 0$. -/
theorem exists_bandwidth_transmissionRate_eq_minRate_iff (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p : ℝ} (hp : 0 < p) :
    (∃ B > 0, sys.transmissionRate n p B = sys.minRate n) ↔
      sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2) := by
  refine ⟨fun ⟨B, hB, hreq⟩ ↦ hreq ▸ sys.transmissionRate_lt_asymptotic_cap hwf n hp hB,
    fun hcap ↦ ?_⟩
  obtain ⟨B₁, hB₁_pos, hB₁_lt⟩ := ((eventually_nhdsWithin_of_forall fun _ hb ↦ hb).and
    ((sys.tendsto_transmissionRate_bandwidth_zero_right hwf n hp.le).eventually
      (Iio_mem_nhds (hcond1 n).2.1))).exists
  obtain ⟨B₂, hB₂_pos, hB₂_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((sys.tendsto_transmissionRate_bandwidth_atTop hwf n p).eventually
      (Ioi_mem_nhds hcap))).exists
  have hsmono := sys.strictMonoOn_transmissionRate_bandwidth hwf n hp
  have hle12 : B₁ ≤ B₂ := by
    by_contra hgt; push Not at hgt; linarith [hsmono hB₂_pos hB₁_pos hgt]
  have hcont : ContinuousOn (fun b : ℝ ↦ sys.transmissionRate n p b) (Icc B₁ B₂) := fun _ hb ↦
    (sys.hasDerivAt_transmissionRate_bandwidth hwf n hp.le
      (lt_of_lt_of_le hB₁_pos hb.1)).continuousAt.continuousWithinAt
  obtain ⟨B, hB_mem, hB_eq⟩ := intermediate_value_Icc hle12 hcont ⟨hB₁_lt.le, hB₂_gt.le⟩
  exact ⟨B, lt_of_lt_of_le hB₁_pos hB_mem.1, hB_eq⟩

/-- Uniqueness of $B > 0$ solving $r_n(p, B) = r_n^{\min}$ below the asymptotic cap. -/
theorem existsUnique_bandwidth_transmissionRate_eq_minRate (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p : ℝ} (hp : 0 < p)
    (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2)) :
    ∃! B : ℝ, 0 < B ∧ sys.transmissionRate n p B = sys.minRate n := by
  obtain ⟨B, hB, heq⟩ :=
    (sys.exists_bandwidth_transmissionRate_eq_minRate_iff hwf hcond1 n hp).mpr hcap
  exact ⟨B, ⟨hB, heq⟩, fun B' ⟨hB', heq'⟩ ↦
    (sys.strictMonoOn_transmissionRate_bandwidth hwf n hp).injOn hB' hB (heq'.trans heq.symm)⟩

/-- Any pair $(p, B_0)$ with $p \ge 0$, $B_0 > 0$, and $r_n(p, B_0) \ge r_n^{\min}$ satisfies
$p > 0$ and $r_n^{\min} < \frac{g_n p}{\sigma_n^2 \ln 2}$. -/
theorem minRate_lt_asymptotic_cap_of_rate_ge_minRate (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p B₀ : ℝ}
    (hp : 0 ≤ p) (hB₀ : 0 < B₀) (hrate : sys.minRate n ≤ sys.transmissionRate n p B₀) :
    0 < p ∧ sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2) := by
  have hp_pos := sys.power_pos_of_rate_ge_minRate hcond1 n hp hrate
  exact ⟨hp_pos, hrate.trans_lt (sys.transmissionRate_lt_asymptotic_cap hwf n hp_pos hB₀)⟩

/-- Specification of `minBandwidthGivenP` when $r_n^{\min} < \frac{g_n p}{\sigma_n^2 \ln 2}$. -/
theorem minBandwidthGivenP_pos_and_eq (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {p : ℝ} (hp : 0 < p)
    (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2)) :
    0 < sys.minBandwidthGivenP n p ∧
      sys.transmissionRate n p (sys.minBandwidthGivenP n p) = sys.minRate n := by
  classical
  have hex := (sys.exists_bandwidth_transmissionRate_eq_minRate_iff hwf hcond1 n hp).mpr hcap
  simp only [minBandwidthGivenP, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Equivalence $r_n(p, B) \ge r_n^{\min} \iff B \ge B_n^{\min}(p)$ for $B > 0$. -/
theorem transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p B : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (hB : 0 < B) :
    sys.minRate n ≤ sys.transmissionRate n p B ↔ sys.minBandwidthGivenP n p ≤ B := by
  obtain ⟨hBmin_pos, hBmin_eq⟩ := sys.minBandwidthGivenP_pos_and_eq hwf hcond1 n hp hcap
  rw [← hBmin_eq]
  exact (sys.strictMonoOn_transmissionRate_bandwidth hwf n hp).le_iff_le hBmin_pos hB

/-- Uniform upper bound on `weightedSumUEE` over all feasible points with non-negative secrecy
rates, proved under `IsWellFormed` and `Condition2` alone. -/
theorem bddAbove_weightedSumUEE_nonnegSecrecy (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) :
    BddAbove ((fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ sys.weightedSumUEE z.1 z.2) ''
      {z ∈ sys.feasibleSetP1 | ∀ n : Fin N, 0 ≤ sys.secrecyRate n (z.1 n) (z.2 n)}) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M₀ : Fin N → ℝ := fun n ↦
    max |sys.utilityFun n 0| |sys.utilityFun n 1| +
      deriv (sys.utilityFun n) 1 * |sys.eavesdropRate n|
  let M₁ : Fin N → ℝ := fun n ↦
    deriv (sys.utilityFun n) 1 * (sys.channelGain n / (sys.noisePSD n * Real.log 2))
  refine ⟨∑ n : Fin N, sys.priorityWeight n * (M₀ n / sys.circuitPower n + M₁ n), ?_⟩
  rintro _ ⟨⟨p, B⟩, ⟨⟨hp, hB, _, _⟩, hrs_nn⟩, rfl⟩
  dsimp only; rw [weightedSumUEE_def]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (hwf.priorityWeight_pos n).le
  set r := sys.secrecyRate n (p n) (B n); have hrs_n : 0 ≤ r := hrs_nn n
  have hpcir := hwf.circuitPower_pos n
  have hden : 0 < p n + sys.circuitPower n := add_pos_of_nonneg_of_pos (hp n) hpcir
  have hd1_pos := hcond2.deriv_pos n 1 zero_lt_one
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hM₀_nn : 0 ≤ M₀ n := by dsimp [M₀]; positivity
  have hM₁_nn : 0 ≤ M₁ n := by dsimp [M₁]; positivity
  have hfn_le : sys.utilityFun n r ≤ M₀ n + M₁ n * p n := by
    have hre_nn : 0 ≤ deriv (sys.utilityFun n) 1 * |sys.eavesdropRate n| := by positivity
    have hp_term_nn : 0 ≤ M₁ n * p n := mul_nonneg hM₁_nn (hp n)
    rcases eq_or_lt_of_le hrs_n with hr0 | hr_pos
    · rw [← hr0]; dsimp [M₀]
      linarith [le_abs_self (sys.utilityFun n 0),
        le_max_left |sys.utilityFun n 0| |sys.utilityFun n 1|]
    · rcases le_or_gt r 1 with hr_le1 | hr_gt1
      · have hle1 := (hcond2.monotoneOn_Ioi n) hr_pos zero_lt_one hr_le1
        dsimp [M₀]
        linarith [le_abs_self (sys.utilityFun n 1),
          le_max_right |sys.utilityFun n 0| |sys.utilityFun n 1|]
      · have hgrad := concaveOn_le_add_fderiv (hcond2.concaveOn_Ioi n)
          (x₁ := (1 : ℝ)) zero_lt_one (x₂ := r) hr_pos (hcond2.differentiableOn_Ioi n 1 zero_lt_one)
        rw [fderiv_eq_smul_deriv, smul_eq_mul] at hgrad
        set x := sys.channelGain n * p n / (sys.noisePSD n * B n)
        have h1x : 0 < 1 + x := by dsimp [x]; have := hp n; have := hB n; positivity
        have htr_le : sys.transmissionRate n (p n) (B n) ≤
            sys.channelGain n / (sys.noisePSD n * Real.log 2) * p n := by
          rw [transmissionRate_def, Real.logb]
          have hlog_le : Real.log (1 + x) ≤ x :=
            (Real.log_le_sub_one_of_pos h1x).trans_eq (add_sub_cancel_left 1 x)
          refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            hlog_le hlog2.le) (hB n).le).trans_eq ?_
          dsimp [x]; field_simp [(hB n).ne', hσ.ne', hlog2.ne']
        have hr_le : r ≤ sys.channelGain n / (sys.noisePSD n * Real.log 2) * p n +
            |sys.eavesdropRate n| := by
          dsimp [r]; rw [secrecyRate_def, sub_eq_add_neg]
          exact add_le_add htr_le (neg_le_abs (sys.eavesdropRate n))
        have hm := mul_le_mul_of_nonneg_left hr_le hd1_pos.le
        have hu1 : sys.utilityFun n 1 ≤ max |sys.utilityFun n 0| |sys.utilityFun n 1| :=
          (le_abs_self _).trans (le_max_right _ _)
        have hsub : deriv (sys.utilityFun n) 1 * (r - 1) ≤ deriv (sys.utilityFun n) 1 * r :=
          mul_le_mul_of_nonneg_left (sub_le_self r zero_le_one) hd1_pos.le
        calc sys.utilityFun n r
            ≤ sys.utilityFun n 1 + (r - 1) * deriv (sys.utilityFun n) 1 := hgrad
          _ = sys.utilityFun n 1 + deriv (sys.utilityFun n) 1 * (r - 1) := by ring
          _ ≤ max |sys.utilityFun n 0| |sys.utilityFun n 1| +
              deriv (sys.utilityFun n) 1 * r := add_le_add hu1 hsub
          _ ≤ max |sys.utilityFun n 0| |sys.utilityFun n 1| +
              deriv (sys.utilityFun n) 1 *
                (sys.channelGain n / (sys.noisePSD n * Real.log 2) * p n +
                  |sys.eavesdropRate n|) := add_le_add le_rfl hm
          _ = M₀ n + M₁ n * p n := by dsimp [M₀, M₁]; ring
  rw [userUEE_def]
  have hdiv := div_le_div_of_nonneg_right hfn_le hden.le
  rw [add_div, mul_div_assoc] at hdiv
  have hpart1 : M₀ n / (p n + sys.circuitPower n) ≤ M₀ n / sys.circuitPower n :=
    div_le_div_of_nonneg_left hM₀_nn hpcir (by linarith [hp n])
  have hpart2 : M₁ n * (p n / (p n + sys.circuitPower n)) ≤ M₁ n :=
    mul_le_of_le_one_right hM₁_nn
      ((div_le_one hden).mpr (le_add_of_nonneg_right hpcir.le))
  exact hdiv.trans (add_le_add hpart1 hpart2)

/-- Uniform upper bound on `weightedSumUEE` across `feasibleSetP1` under `IsWellFormed`,
`Condition1`, and `Condition2`. -/
theorem bddAbove_weightedSumUEE_feasibleSetP1 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) :
    BddAbove ((fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ sys.weightedSumUEE z.1 z.2) ''
      sys.feasibleSetP1) := by
  refine (sys.bddAbove_weightedSumUEE_nonnegSecrecy hwf hcond2).mono (image_mono ?_)
  exact fun z hz ↦ ⟨hz, fun n ↦ (sys.secrecyRate_nonneg_of_condition1 hcond1 n (hz.2.2.2 n)).2⟩

end FDMANetwork

end Papers.arxiv_2303_04683
