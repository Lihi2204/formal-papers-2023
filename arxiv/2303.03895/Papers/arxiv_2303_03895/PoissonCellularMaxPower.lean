module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_03895.ConditionalAoI
public import Papers.arxiv_2303_03895.PoissonCellularApprox
public import Papers.arxiv_2303_03895.PoissonCellularAvg
public import Papers.arxiv_2303_03895.PoissonCellularKernel
public import Papers.arxiv_2303_03895.RayleighSIR
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Average Age of Information Under Maximum Transmit Power Constraint in Poisson Cellular Networks

Formalizes the uplink Poisson cellular network under Frame Slotted ALOHA (FSA) with fractional
power control truncated at maximum power `P_max`, proved under standard Lean axioms:

- `maxPowerCellularFactor`, `maxPowerCellularMuOfMeasure`, `maxPowerCellularMuOfMeasure_sum_dirac`,
  `maxPower_cellular_cond_success_prob_eq_muOfMeasure`: spatial counting-measure representation.
- `maxPowerCapConst`, `maxPower_snr_radial_eq`, `gThetaMaxPower`, `gThetaMaxUncapped`,
  `gThetaMaxCapCorr`, `gThetaMaxPower_eq_uncapped_add_capCorr_of_le`,
  `gThetaMaxPower_eq_uncapped_add_capCorr_of_ge`, `gThetaMaxPower_le_gTheta_zero_of_ge`,
  `gThetaMaxPower_le_const_mul_max`: cap threshold `C_ε`, radial-mark reduction, piecewise split,
  and comparison bounds.
- `maxPower_cellular_mean_mu_given_r`, `maxPower_cellular_mean_inv_mu_given_r`,
  `maxPower_cellular_cond_avg_aoi_given_r`, `maxPowerAvgAoIFormula`, `maxPowerAvgAoIPiecewise`,
  `maxPower_cellular_avg_aoi`, `maxPower_cellular_avg_aoi_piecewise`,
  `maxPower_cellular_inv_mu_eq_top`: conditional/unconditional moments, AoI, and divergence.
- `gThetaPrintedUncapped`, `gThetaPrintedCapCorr`, `maxPowerAvgAoIPrinted`,
  `maxPower_cellular_source_erratum_counterexample`: printed formulas and PPP counterexample.

## Source correspondence
- Section V-B.5 (`FSA_final_1.tex` lines 1042–1076) in `arXiv:2303.03895v1`.

## Formalization Notes
- In `arXiv:2303.03895v1` Section V-B.5 (lines 1056–1075), the printed average AoI omits
  `(lam_s / lam_d) * (η / F)` (and sign `-` in the first moment), writes `(F^2 - 1) / 12` instead
  of `(F^2 - 1) / (12 * F)`, substitutes `m = 0` (and `1` on `[C_ε, ∞)`) and `b = -1` instead of
  `m = 1 - η / F` and `b = 1`, includes a spurious `1 - exp(-(48/25) * z * q)` factor, inverts the
  cap-correction signal-to-interference terms, and writes lower limits `C_ε * z^n` instead of
  `q > C_ε / z` and `s ∈ (C_ε / (z * q), 1)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

private lemma maxPowerTransmit_eq_min (P_tx P_max α ε R : ℝ) :
    maxPowerTransmit P_tx P_max α ε R = min (P_tx * R ^ (α * ε)) P_max :=
  maxPowerTransmit_def P_tx P_max α ε R

private lemma maxPowerTransmit_pos {P_tx P_max α ε R : ℝ}
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hR : 0 < R) :
    0 < maxPowerTransmit P_tx P_max α ε R := by
  rw [maxPowerTransmit_eq_min]; exact lt_min (mul_pos hPtx (Real.rpow_pos_of_pos hR _)) hPmax

@[fun_prop]
private lemma measurable_maxPowerTransmit (P_tx P_max α ε : ℝ) :
    Measurable (maxPowerTransmit P_tx P_max α ε) := by
  rw [funext (maxPowerTransmit_eq_min P_tx P_max α ε)]; fun_prop

/-! ### Section 1: Spatial Counting-Measure Representation Under Maximum Power Control -/

/-- Per-interferer conditional success factor under `maxPowerTransmit P_tx P_max α ε`. -/
def maxPowerCellularFactor (F : ℕ) (η P_tx P_max r α ε θ : ℝ) (p : Plane × ℝ) : ℝ :=
  1 - (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
    (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α))

/-- Definitional equation for `maxPowerCellularFactor`. -/
theorem maxPowerCellularFactor_def (F : ℕ) (η P_tx P_max r α ε θ : ℝ) (p : Plane × ℝ) :
    maxPowerCellularFactor F η P_tx P_max r α ε θ p =
      1 - (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) := by rfl

/-- Conditional success probability functional under truncated maximum-power control. -/
def maxPowerCellularMuOfMeasure (F : ℕ) (η P_tx P_max r α ε θ : ℝ) (ξ : Measure (Plane × ℝ)) : ℝ :=
  Real.exp (∫ p,
    Real.log (if 0 < p.2 then maxPowerCellularFactor F η P_tx P_max r α ε θ p else 1) ∂ξ)

/-- Definitional equation for `maxPowerCellularMuOfMeasure`. -/
theorem maxPowerCellularMuOfMeasure_def (F : ℕ) (η P_tx P_max r α ε θ : ℝ)
    (ξ : Measure (Plane × ℝ)) :
    maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ ξ = Real.exp (∫ p,
      Real.log (if 0 < p.2 then maxPowerCellularFactor F η P_tx P_max r α ε θ p else 1) ∂ξ) := by
  rfl

private lemma abs_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    |Real.log (1 - u)| ≤ 2 * u := by
  have h1u : 0 < 1 - u := by linarith
  rw [abs_of_nonpos (Real.log_nonpos h1u.le (by linarith)), neg_le]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr ((by nlinarith :
      (1 : ℝ) ≤ (1 - u) * (1 + 2 * u)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * u)]) h1u.le)))

/-- Counting-measure bridge identifying `maxPowerCellularMuOfMeasure` on a countable sum of marked
Dirac masses with the infinite product of `maxPowerCellularFactor`. -/
theorem maxPowerCellularMuOfMeasure_sum_dirac {F : ℕ} (hF : 1 ≤ F) {η P_tx P_max r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → Plane} {R : ℕ → ℝ} (hx : ∀ i, x i ≠ 0) (hR : ∀ i, 0 < R i)
    (hx_sum : Summable (fun i ↦ ‖x i‖ ^ (-α))) :
    maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ
        (Measure.sum (fun i ↦ Measure.dirac (x i, R i))) =
      ∏' i, maxPowerCellularFactor F η P_tx P_max r α ε θ (x i, R i) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have hP₀ : 0 < maxPowerTransmit P_tx P_max α ε r := maxPowerTransmit_pos hPtx hPmax hr
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  let u : Plane × ℝ → ℝ := fun p ↦
    if 0 < p.2 then maxPowerCellularFactor F η P_tx P_max r α ε θ p else 1
  have hu_sm : StronglyMeasurable fun p ↦ Real.log (u p) := by
    have hmf : Measurable (maxPowerCellularFactor F η P_tx P_max r α ε θ) := by
      rw [funext (maxPowerCellularFactor_def F η P_tx P_max r α ε θ)]; fun_prop
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      hmf measurable_const).log.stronglyMeasurable
  let d (i : ℕ) : ℝ := (η / (F : ℝ)) / (1 + ‖x i‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
    (θ * maxPowerTransmit P_tx P_max α ε (R i) * r ^ α))
  have hd_nn (i : ℕ) : 0 ≤ d i := div_nonneg (div_nonneg hη0 hFpos.le) (by
    have := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax (hR i); positivity)
  have hu_pos (i : ℕ) : 0 < maxPowerCellularFactor F η P_tx P_max r α ε θ (x i, R i) := by
    rw [maxPowerCellularFactor_def]
    have hxα : 0 < ‖x i‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx i)) α
    have hPi := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax (hR i)
    have hQ : 0 < ‖x i‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε (R i) * r ^ α) := by positivity
    linarith [(div_lt_one (by linarith)).mpr (by linarith [(div_le_one hFpos).mpr hηF] :
      η / (F : ℝ) < 1 + _)]
  have hd_sum : Summable d :=
    (hx_sum.mul_left (θ * P_max * r ^ α / maxPowerTransmit P_tx P_max α ε r)).of_nonneg_of_le
      hd_nn fun i ↦ by
        have hPi := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax (hR i)
        have hPi_le : maxPowerTransmit P_tx P_max α ε (R i) ≤ P_max := by
          rw [maxPowerTransmit_eq_min]; exact min_le_right _ _
        have hxα : 0 < ‖x i‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx i)) α
        have hQ : 0 < ‖x i‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
            (θ * maxPowerTransmit P_tx P_max α ε (R i) * r ^ α) := by positivity
        calc d i ≤ 1 / (‖x i‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
                (θ * maxPowerTransmit P_tx P_max α ε (R i) * r ^ α)) :=
              div_le_div₀ zero_le_one ((div_le_one hFpos).mpr hηF) hQ (by linarith)
          _ = (θ * maxPowerTransmit P_tx P_max α ε (R i) * r ^ α /
                maxPowerTransmit P_tx P_max α ε r) * ‖x i‖ ^ (-α) := by
              rw [Real.rpow_neg (norm_nonneg (x i))]
              field_simp [hθ.ne', hPi.ne', hrα.ne', hP₀.ne', hxα.ne']
          _ ≤ (θ * P_max * r ^ α / maxPowerTransmit P_tx P_max α ε r) * ‖x i‖ ^ (-α) := by
              have := Real.rpow_nonneg (norm_nonneg (x i)) (-α); gcongr
  have hu_pt (i : ℕ) : u (x i, R i) = maxPowerCellularFactor F η P_tx P_max r α ε θ (x i, R i) :=
    ite_eq_left_iff.mpr (fun h ↦ absurd (hR i) h)
  have hlog_sum : Summable (fun i ↦ |Real.log (u (x i, R i))|) := by
    refine Summable.of_norm_bounded_eventually (hd_sum.mul_left 2) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hd_sum.tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
    rw [Real.norm_of_nonneg (abs_nonneg _), hu_pt, maxPowerCellularFactor_def]
    exact abs_log_one_sub_le_two_mul (hd_nn i) hi.le
  have hnorm (i : ℕ) : ∫ p, ‖Real.log (u p)‖ ∂Measure.dirac (x i, R i) =
      |Real.log (u (x i, R i))| := by rw [integral_dirac' _ _ hu_sm.norm, Real.norm_eq_abs]
  have hint : Integrable (fun p ↦ Real.log (u p))
      (Measure.sum (fun i ↦ Measure.dirac (x i, R i))) := by
    refine integrable_sum_measure (fun i ↦ integrable_dirac' hu_sm (by simp)) ?_
    simp_rw [hnorm]; exact hlog_sum
  rw [maxPowerCellularMuOfMeasure_def]
  change Real.exp (∫ p, Real.log (u p) ∂Measure.sum (fun i ↦ Measure.dirac (x i, R i))) = _
  rw [integral_sum_measure hint]; simp_rw [integral_dirac' _ _ hu_sm, hu_pt]
  exact Real.rexp_tsum_eq_tprod hu_pos (by simpa only [hu_pt] using hlog_sum.of_abs)

/-- Conditional transmission success probability under truncated maximum-power control expressed
via `maxPowerCellularMuOfMeasure`. -/
theorem maxPower_cellular_cond_success_prob_eq_muOfMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η P_tx P_max r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η ≤ F) (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hr : 0 < r) (hθ : 0 < θ)
    {x : ℕ → Plane} {R : ℕ → ℝ} (hx : ∀ i, x i ≠ 0) (hR : ∀ i, 0 < R i)
    (hx_sum : Summable (fun i ↦ ‖x i‖ ^ (-α))) {h₀ : Ω → ℝ}
    (hh₀ : HasLaw h₀ (ProbabilityTheory.expMeasure 1) P) {hn : ℕ → Ω → ℝ × ℝ}
    (hhn : ∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod (fsaActiveMeasure F η)) P)
    (hindep₀ : IndepFun h₀ (fun ω i ↦ hn i ω) P) (hindep : iIndepFun hn P) :
    P.real {ω | θ * (∑' i, maxPowerTransmit P_tx P_max α ε (R i) * (hn i ω).1 *
          (hn i ω).2 * ‖x i‖ ^ (-α)) < maxPowerTransmit P_tx P_max α ε r * h₀ ω * r ^ (-α)} =
      maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ
        (Measure.sum (fun i ↦ Measure.dirac (x i, R i))) := by
  rw [maxPower_cellular_cond_success_prob hF hη0 hηF hPtx hPmax hr hθ hx hR hx_sum hh₀ hhn
    hindep₀ hindep, maxPowerCellularMuOfMeasure_sum_dirac hF hη0 hηF hPtx hPmax hr hθ hx hR hx_sum]
  simp_rw [maxPowerCellularFactor_def]

/-! ### Section 2: Dimensionless Cap Constant `C_ε` and Capped Auxiliary Integrals -/

/-- Dimensionless cap threshold `C_ε = (5 / 4) * lam_d * π * (P_max / P_tx) ^ ((2 / α) / ε)`. -/
def maxPowerCapConst (lam_d P_tx P_max α ε : ℝ) : ℝ :=
  (5 / 4) * lam_d * Real.pi * (P_max / P_tx) ^ ((2 / α) / ε)

/-- Definitional equation for `maxPowerCapConst`. -/
theorem maxPowerCapConst_def (lam_d P_tx P_max α ε : ℝ) :
    maxPowerCapConst lam_d P_tx P_max α ε =
      (5 / 4) * lam_d * Real.pi * (P_max / P_tx) ^ ((2 / α) / ε) := by rfl

/-- Strict positivity of `maxPowerCapConst` for positive density and power parameters. -/
theorem maxPowerCapConst_pos {lam_d P_tx P_max α ε : ℝ}
    (hld : 0 < lam_d) (hPtx : 0 < P_tx) (hPmax : 0 < P_max) :
    0 < maxPowerCapConst lam_d P_tx P_max α ε := by
  rw [maxPowerCapConst_def]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hPmax hPtx) _)

private lemma maxPowerTransmit_eq_mul_min {lam_d P_tx P_max α ε u : ℝ}
    (hld : 0 < lam_d) (hPtx : 0 < P_tx) (hPmax : 0 < P_max)
    (hα : 0 < α) (hε : 0 < ε) (hu : 0 ≤ u) :
    maxPowerTransmit P_tx P_max α ε u = P_max * min ((((5 / 4) * lam_d * Real.pi * u ^ 2) /
      maxPowerCapConst lam_d P_tx P_max α ε) ^ (α * ε / 2)) 1 := by
  have hc : 0 < (5 / 4) * lam_d * Real.pi := by positivity
  have hp : 0 < P_max / P_tx := div_pos hPmax hPtx
  have hdiv : (((5 / 4) * lam_d * Real.pi * u ^ 2) /
      maxPowerCapConst lam_d P_tx P_max α ε) ^ (α * ε / 2) = P_tx * u ^ (α * ε) / P_max := by
    rw [maxPowerCapConst_def, mul_div_mul_left _ _ hc.ne',
      Real.div_rpow (sq_nonneg u) (Real.rpow_nonneg hp.le _),
      ← Real.rpow_natCast u 2, ← Real.rpow_mul hu, ← Real.rpow_mul hp.le,
      show ((2 : ℕ) : ℝ) * (α * ε / 2) = α * ε by push_cast; ring,
      show ((2 / α) / ε) * (α * ε / 2) = 1 by field_simp [hα.ne', hε.ne'], Real.rpow_one]
    field_simp [hPtx.ne', hPmax.ne']
  rw [maxPowerTransmit_eq_min, hdiv, mul_min_of_nonneg _ _ hPmax.le, mul_one,
    mul_div_cancel₀ _ hPmax.ne']

/-- Algebraic reduction of the radial-mark signal-to-interference term under `maxPowerTransmit`. -/
theorem maxPower_snr_radial_eq {lam_d P_tx P_max θ α ε r q s : ℝ}
    (hld : 0 < lam_d) (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ)
    (hα : 0 < α) (hε : 0 < ε) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    (r * Real.sqrt q) ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε (r * Real.sqrt q * Real.sqrt s) * r ^ α) =
      (q ^ (α / 2) * min ((((5 / 4) * lam_d * Real.pi * r ^ 2) /
          maxPowerCapConst lam_d P_tx P_max α ε) ^ (α * ε / 2)) 1) /
        (θ * min ((((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s /
          maxPowerCapConst lam_d P_tx P_max α ε) ^ (α * ε / 2)) 1) := by
  have hsq : (5 / 4) * lam_d * Real.pi * (r * Real.sqrt q * Real.sqrt s) ^ 2 =
      ((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq.le, Real.sq_sqrt hs.le]; ring
  have hqpow : (r * Real.sqrt q) ^ α = r ^ α * q ^ (α / 2) := by
    rw [Real.mul_rpow hr.le (Real.sqrt_nonneg q), Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
    congr 2; ring
  have hC : 0 < maxPowerCapConst lam_d P_tx P_max α ε := maxPowerCapConst_pos hld hPtx hPmax
  have hm2 : 0 < min ((((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s /
      maxPowerCapConst lam_d P_tx P_max α ε) ^ (α * ε / 2)) 1 :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one
  rw [maxPowerTransmit_eq_mul_min hld hPtx hPmax hα hε hr.le,
    maxPowerTransmit_eq_mul_min hld hPtx hPmax hα hε (by positivity), hsq, hqpow]
  field_simp [hPmax.ne', hθ.ne', (Real.rpow_pos_of_pos hr α).ne', hm2.ne']

/-- Unified auxiliary cellular double integral `g_θ^{C_ε}(m, z; α, ε)` under maximum-power
control. -/
def gThetaMaxPower (θ α ε C_ε m z : ℝ) : ℝ :=
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
    (q * Real.exp (-(z * q * s))) / ((m + (q ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
      (θ * min ((z * q * s / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * q))))

/-- Definitional equation for `gThetaMaxPower`. -/
theorem gThetaMaxPower_def (θ α ε C_ε m z : ℝ) :
    gThetaMaxPower θ α ε C_ε m z = (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ),
      ∫ s in Set.Ioo (0 : ℝ) 1, (q * Real.exp (-(z * q * s))) /
        ((m + (q ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
          (θ * min ((z * q * s / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * q)))) := by rfl

private lemma gThetaMaxPower_integrand_bounds {θ C_ε m z : ℝ} (α ε : ℝ)
    (hθ : 0 < θ) (hC : 0 < C_ε) (hm : 0 < m) (hz : 0 < z)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :
    0 < (p.1 * Real.exp (-(z * p.1 * p.2))) /
        ((m + (p.1 ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
          (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * p.1)))) ∧
      (p.1 * Real.exp (-(z * p.1 * p.2))) /
        ((m + (p.1 ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
          (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * p.1)))) ≤
        (p.1 * Real.exp (-(z * p.1 * p.2))) /
          ((m + p.1 ^ (α * (1 - (0 : ℝ)) / 2) /
            ((θ / min ((z / C_ε) ^ (α * ε / 2)) 1) * p.2 ^ (α * (0 : ℝ) / 2))) *
            (1 - Real.exp (-(z * p.1)))) := by
  have hq : 0 < p.1 := hp.1
  have hs0 : 0 < p.2 := hp.2.1
  have h1 : 0 < 1 - Real.exp (-(z * p.1)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  let κ : ℝ := min ((z / C_ε) ^ (α * ε / 2)) 1
  have hκ : 0 < κ := lt_min (Real.rpow_pos_of_pos (div_pos hz hC) _) zero_lt_one
  have hm2 : 0 < min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1 :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one
  have hsnr_pos : 0 < (p.1 ^ (α / 2) * κ) / (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hq _) hκ) (mul_pos hθ hm2)
  have hsnr_le : p.1 ^ (α * (1 - (0 : ℝ)) / 2) / ((θ / κ) * p.2 ^ (α * (0 : ℝ) / 2)) ≤
      (p.1 ^ (α / 2) * κ) / (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1) := by
    rw [sub_zero, mul_one, mul_zero, zero_div, Real.rpow_zero, mul_one,
      show p.1 ^ (α / 2) / (θ / κ) = (p.1 ^ (α / 2) * κ) / (θ * 1) by field_simp [hθ.ne', hκ.ne']]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hθ hm2)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ.le)
  exact ⟨div_pos (mul_pos hq (Real.exp_pos _)) (mul_pos (by linarith) h1),
    div_le_div_of_nonneg_left (mul_nonneg hq.le (Real.exp_nonneg _))
      (mul_pos (add_pos_of_pos_of_nonneg hm (by positivity)) h1)
      (mul_le_mul_of_nonneg_right (by linarith) h1.le)⟩

/-- Nonnegativity of `gThetaMaxPower` for positive parameters. -/
theorem gThetaMaxPower_nonneg {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hC : 0 < C_ε) (hm : 0 < m) (hz : 0 < z) :
    0 ≤ gThetaMaxPower θ α ε C_ε m z := by
  rw [gThetaMaxPower_def]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun q hq ↦
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      (gThetaMaxPower_integrand_bounds α ε hθ hC hm hz (p := (q, s)) ⟨hq, hs⟩).1.le)

/-- Measurability of `z ↦ gThetaMaxPower θ α ε C_ε m z`. -/
@[fun_prop]
theorem measurable_gThetaMaxPower (θ α ε C_ε m : ℝ) :
    Measurable (fun z : ℝ ↦ gThetaMaxPower θ α ε C_ε m z) := by
  simp_rw [gThetaMaxPower_def]
  refine (measurable_const.mul (measurable_id.pow_const 2)).mul ?_
  have hfm : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2 * Real.exp (-(p.1.1 * p.1.2 * p.2))) /
      ((m + (p.1.2 ^ (α / 2) * min ((p.1.1 / C_ε) ^ (α * ε / 2)) 1) /
        (θ * min ((p.1.1 * p.1.2 * p.2 / C_ε) ^ (α * ε / 2)) 1)) *
        (1 - Real.exp (-(p.1.1 * p.1.2)))) := by fun_prop
  exact ((hfm.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).integral_prod_right
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable

/-- Joint integrability of the `gThetaMaxPower` integrand on `(0, ∞) × (0, 1)`. -/
theorem integrableOn_gThetaMaxPower_integrand {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hC : 0 < C_ε) (hm : 0 < m) (hz : 0 < z) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(z * p.1 * p.2))) /
      ((m + (p.1 ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
        (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * p.1)))))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
  have hκ : 0 < min ((z / C_ε) ^ (α * ε / 2)) 1 :=
    lt_min (Real.rpow_pos_of_pos (div_pos hz hC) _) zero_lt_one
  refine (integrableOn_gTheta_integrand (div_pos hθ hκ) hα le_rfl hm hz).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Eventually.of_forall fun p hp ↦ ?_))
  have hb := gThetaMaxPower_integrand_bounds α ε hθ hC hm hz hp
  rw [Real.norm_of_nonneg hb.1.le]; exact hb.2

private lemma iterated_setIntegral_eq_prod {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)) :
    (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1, f (q, s)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, f p := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← setIntegral_prod _ hf,
    Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- Strict positivity of `gThetaMaxPower` for positive parameters and `2 < α`. -/
theorem gThetaMaxPower_pos {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hC : 0 < C_ε) (hm : 0 < m) (hz : 0 < z) :
    0 < gThetaMaxPower θ α ε C_ε m z := by
  have hint := integrableOn_gThetaMaxPower_integrand (ε := ε) hθ hα hC hm hz
  rw [gThetaMaxPower_def, iterated_setIntegral_eq_prod hint]
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff'
      (measurableSet_Ioi.prod measurableSet_Ioo)).mpr (Eventually.of_forall fun p hp ↦
        (gThetaMaxPower_integrand_bounds α ε hθ hC hm hz hp).1.le)) hint,
    Set.inter_eq_right.mpr fun p hp ↦ (gThetaMaxPower_integrand_bounds α ε hθ hC hm hz hp).1.ne',
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioo]
  simp

/-- Uncapped baseline double integral `g_θ^{C_ε}((m, a), z; α, ε)` over `(0, ∞) × (0, 1)`. -/
def gThetaMaxUncapped (θ α ε C_ε m a z : ℝ) : ℝ :=
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
    (q * Real.exp (-(z * q * s))) /
      ((m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ a) *
        (1 - Real.exp (-(z * q))))

/-- Definitional equation for `gThetaMaxUncapped`. -/
theorem gThetaMaxUncapped_def (θ α ε C_ε m a z : ℝ) :
    gThetaMaxUncapped θ α ε C_ε m a z = (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ),
      ∫ s in Set.Ioo (0 : ℝ) 1, (q * Real.exp (-(z * q * s))) /
        ((m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ a) *
          (1 - Real.exp (-(z * q)))) := by rfl

/-- Repaired cap-correction double integral on `{q > C_ε / z} × {s ∈ (C_ε / (z * q), 1)}`. -/
def gThetaMaxCapCorr (θ α ε C_ε m a z : ℝ) : ℝ :=
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (C_ε / z), ∫ s in Set.Ioo (C_ε / (z * q)) 1,
    ((q * Real.exp (-(z * q * s))) / (1 - Real.exp (-(z * q)))) *
      (1 / (m + q ^ (α / 2) / (θ * (C_ε / z) ^ a)) -
        1 / (m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ (α * ε / 2 - a)))

/-- Definitional equation for `gThetaMaxCapCorr`. -/
theorem gThetaMaxCapCorr_def (θ α ε C_ε m a z : ℝ) :
    gThetaMaxCapCorr θ α ε C_ε m a z = (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (C_ε / z),
      ∫ s in Set.Ioo (C_ε / (z * q)) 1,
        ((q * Real.exp (-(z * q * s))) / (1 - Real.exp (-(z * q)))) *
          (1 / (m + q ^ (α / 2) / (θ * (C_ε / z) ^ a)) -
            1 / (m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) *
              (C_ε / z) ^ (α * ε / 2 - a))) := by rfl

private lemma div_mul_eq_div_mul_one_div (x B D : ℝ) :
    x / (B * D) = (x / D) * (1 / B) := by rw [mul_comm B D, ← div_div, div_eq_mul_one_div]

private lemma mul_div_div_eq (c x B D : ℝ) :
    (x * (c / B)) / D = c * (x / (B * D)) := by
  rw [← mul_div_assoc, div_div, mul_comm x c, mul_div_assoc]

private lemma integrableOn_s_bounded {m z q : ℝ} (hm : 0 < m) (hz : 0 < z) (hq : 0 < q)
    {S : ℝ → ℝ} (hSm : Measurable S) (hS0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ S s) :
    IntegrableOn (fun s ↦ (q * Real.exp (-(z * q * s))) /
      ((m + S s) * (1 - Real.exp (-(z * q))))) (Set.Ioo 0 1) := by
  have h1 : 0 < 1 - Real.exp (-(z * q)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hfin : volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  refine (integrableOn_const (C := q / (m * (1 - Real.exp (-(z * q))))) hfin.ne).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ ?_))
  have hSd := hS0 s hs
  have hzqs : 0 < z * q * s := mul_pos (mul_pos hz hq) hs.1
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hq.le (Real.exp_nonneg _))
    (mul_nonneg (by linarith) h1.le))]
  simpa only [mul_one] using div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hq.le) (mul_pos hm h1)
    (mul_le_mul_of_nonneg_right (by linarith) h1.le)

private lemma gThetaMaxPower_eq_uncapped_add_capCorr_aux {θ α ε C_ε m a₁ a₂ z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε : 0 ≤ ε) (hC : 0 < C_ε) (hm : 0 < m) (hz : 0 < z)
    (hmin_z : min ((z / C_ε) ^ (α * ε / 2)) 1 = (C_ε / z) ^ (-a₂)) (ha₁ : a₁ = α * ε / 2 - a₂) :
    gThetaMaxPower θ α ε C_ε m z =
      gThetaMaxUncapped θ α ε C_ε m a₁ z + gThetaMaxCapCorr θ α ε C_ε m a₂ z := by
  have hα0 : 0 < α := by linarith
  have hαε : 0 ≤ α * ε / 2 := by positivity
  have hCz : 0 < C_ε / z := div_pos hC hz
  let f₁ (p : ℝ × ℝ) : ℝ := (p.1 * Real.exp (-(z * p.1 * p.2))) /
    ((m + (p.1 ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
      (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * p.1))))
  let f₂ (p : ℝ × ℝ) : ℝ := (p.1 * Real.exp (-(z * p.1 * p.2))) /
    ((m + (p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) * (C_ε / z) ^ a₁) *
      (1 - Real.exp (-(z * p.1))))
  let capFn (q s : ℝ) : ℝ := ((q * Real.exp (-(z * q * s))) / (1 - Real.exp (-(z * q)))) *
    (1 / (m + q ^ (α / 2) / (θ * (C_ε / z) ^ a₂)) -
      1 / (m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ (α * ε / 2 - a₂)))
  have hf₁_int := integrableOn_gThetaMaxPower_integrand (ε := ε) hθ hα hC hm hz
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 0 ×ˢ Set.Ioo 0 1) :=
    (integrableOn_gTheta_integrand (div_pos hθ (Real.rpow_pos_of_pos hCz a₁)) hα hε hm hz).congr_fun
      (fun p _ ↦ by
        dsimp only [f₂]; congr 3; field_simp [hθ.ne', (Real.rpow_pos_of_pos hCz a₁).ne'])
      (measurableSet_Ioi.prod measurableSet_Ioo)
  have hq₁_int : IntegrableOn (fun q ↦ ∫ s in Set.Ioo (0 : ℝ) 1, f₁ (q, s)) (Set.Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf₁_int
    exact hf₁_int.integral_prod_left
  have hq₂_int : IntegrableOn (fun q ↦ ∫ s in Set.Ioo (0 : ℝ) 1, f₂ (q, s)) (Set.Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf₂_int
    exact hf₂_int.integral_prod_left
  have hslice : ∀ q ∈ Set.Ioi (0 : ℝ),
      (∫ s in Set.Ioo (0 : ℝ) 1, f₁ (q, s)) - (∫ s in Set.Ioo (0 : ℝ) 1, f₂ (q, s)) =
        (Set.Ioi (C_ε / z)).indicator
          (fun q ↦ ∫ s in Set.Ioo (C_ε / (z * q)) 1, capFn q s) q := fun q hq ↦ by
    have hq0 : 0 < q := hq.out
    have hs₁ : IntegrableOn (fun s ↦ f₁ (q, s)) (Set.Ioo 0 1) :=
      integrableOn_s_bounded hm hz hq0 (by fun_prop) fun s hs ↦ by
        have hs0 : 0 < s := hs.1
        have hm1 : 0 < min ((z / C_ε) ^ (α * ε / 2)) 1 :=
          lt_min (Real.rpow_pos_of_pos (div_pos hz hC) _) zero_lt_one
        have hm2 : 0 < min ((z * q * s / C_ε) ^ (α * ε / 2)) 1 :=
          lt_min (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one
        positivity
    have hs₂ : IntegrableOn (fun s ↦ f₂ (q, s)) (Set.Ioo 0 1) :=
      integrableOn_s_bounded hm hz hq0 (by fun_prop) fun s hs ↦
        mul_nonneg (div_nonneg (Real.rpow_nonneg hq0.le _)
          (mul_nonneg hθ.le (Real.rpow_nonneg hs.1.le _))) (Real.rpow_nonneg hCz.le _)
    have hpt : EqOn (fun s ↦ f₁ (q, s) - f₂ (q, s))
        ((Set.Ioo (C_ε / (z * q)) 1).indicator (capFn q)) (Set.Ioo 0 1) := fun s hs ↦ by
      have hs0 : 0 < s := hs.1
      by_cases hsC : C_ε / (z * q) < s
      · rw [Set.indicator_of_mem (s := Set.Ioo (C_ε / (z * q)) 1) ⟨hsC, hs.2⟩]
        have hgt : C_ε < z * q * s := (div_lt_iff₀' (mul_pos hz hq0)).mp hsC
        have hm_s : min ((z * q * s / C_ε) ^ (α * ε / 2)) 1 = 1 :=
          min_eq_right (Real.one_le_rpow ((one_lt_div hC).mpr hgt).le hαε)
        have hcap : (q ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) / (θ * 1) =
            q ^ (α / 2) / (θ * (C_ε / z) ^ a₂) := by
          rw [hmin_z, mul_one, Real.rpow_neg hCz.le]
          field_simp [hθ.ne', (Real.rpow_pos_of_pos hCz a₂).ne']
        dsimp only [f₁, f₂, capFn]
        rw [hm_s, hcap, ha₁, div_mul_eq_div_mul_one_div (q * Real.exp (-(z * q * s))),
          div_mul_eq_div_mul_one_div (q * Real.exp (-(z * q * s))), ← mul_sub]
      · rw [Set.indicator_of_notMem (s := Set.Ioo (C_ε / (z * q)) 1) fun h ↦ hsC h.1]
        have hle : z * q * s ≤ C_ε := (le_div_iff₀' (mul_pos hz hq0)).mp (not_lt.mp hsC)
        have hm_s : min ((z * q * s / C_ε) ^ (α * ε / 2)) 1 = (z * q * s / C_ε) ^ (α * ε / 2) :=
          min_eq_left (Real.rpow_le_one (by positivity) ((div_le_one hC).mpr hle) hαε)
        have hsb : (z * q * s / C_ε) ^ (α * ε / 2) =
            (C_ε / z) ^ (-(α * ε / 2)) * q ^ (α * ε / 2) * s ^ (α * ε / 2) := by
          rw [show z * q * s / C_ε = ((C_ε / z)⁻¹ * q) * s by field_simp [hz.ne', hC.ne'],
            Real.mul_rpow (by positivity) hs0.le, Real.mul_rpow (by positivity) hq0.le,
            Real.inv_rpow hCz.le, ← Real.rpow_neg hCz.le]
        have hqs : q ^ (α / 2) = q ^ (α * (1 - ε) / 2) * q ^ (α * ε / 2) := by
          rw [← Real.rpow_add hq0]; congr 1; ring
        have hcs : (C_ε / z) ^ (-a₂) / (C_ε / z) ^ (-(α * ε / 2)) = (C_ε / z) ^ a₁ := by
          rw [← Real.rpow_sub hCz, ha₁]; congr 1; ring
        have hsnr : (q ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
            (θ * min ((z * q * s / C_ε) ^ (α * ε / 2)) 1) =
              (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ a₁ := by
          rw [hmin_z, hm_s, hsb, hqs, ← hcs]
          field_simp [hθ.ne', (Real.rpow_pos_of_pos hq0 _).ne', (Real.rpow_pos_of_pos hs0 _).ne',
            (Real.rpow_pos_of_pos hCz _).ne']
        dsimp only [f₁, f₂]; rw [hsnr, sub_self]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (C_ε / (z * q)) 1 = Set.Ioo (C_ε / (z * q)) 1 :=
      Set.inter_eq_right.mpr fun _ hs ↦ ⟨lt_trans (by positivity) hs.1, hs.2⟩
    rw [← integral_sub hs₁ hs₂, setIntegral_congr_fun measurableSet_Ioo hpt,
      setIntegral_indicator measurableSet_Ioo, hinter]
    by_cases hqC : C_ε / z < q
    · have hqm : q ∈ Set.Ioi (C_ε / z) := hqC
      rw [Set.indicator_of_mem hqm]
    · rw [Set.indicator_of_notMem (M := ℝ) (s := Set.Ioi (C_ε / z))
          (show q ∉ Set.Ioi (C_ε / z) from hqC)
          (fun q ↦ ∫ s in Set.Ioo (C_ε / (z * q)) 1, capFn q s),
        Set.Ioo_eq_empty_of_le ((one_le_div (mul_pos hz hq0)).mpr
          ((le_div_iff₀' hz).mp (not_lt.mp hqC))), setIntegral_empty]
  have hout : (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1, f₁ (q, s)) -
      (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1, f₂ (q, s)) =
        ∫ q in Set.Ioi (C_ε / z), ∫ s in Set.Ioo (C_ε / (z * q)) 1, capFn q s := by
    rw [← integral_sub hq₁_int hq₂_int, setIntegral_congr_fun measurableSet_Ioi hslice,
      setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hCz.le)]
  rw [gThetaMaxPower_def, gThetaMaxUncapped_def, gThetaMaxCapCorr_def]
  dsimp only [f₁, f₂, capFn] at hout
  linarith [congrArg ((4 / 5) * z ^ 2 * ·) hout]

/-- Piecewise decomposition of `gThetaMaxPower` on the uncapped typical-link regime `0 < z ≤ C_ε`.
-/
theorem gThetaMaxPower_eq_uncapped_add_capCorr_of_le {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε : 0 ≤ ε) (hC : 0 < C_ε) (hm : 0 < m)
    (hz : 0 < z) (hle : z ≤ C_ε) :
    gThetaMaxPower θ α ε C_ε m z =
      gThetaMaxUncapped θ α ε C_ε m 0 z + gThetaMaxCapCorr θ α ε C_ε m (α * ε / 2) z := by
  have hα0 : 0 < α := by linarith
  refine gThetaMaxPower_eq_uncapped_add_capCorr_aux hθ hα hε hC hm hz ?_ (by ring)
  rw [min_eq_left (Real.rpow_le_one (div_pos hz hC).le ((div_le_one hC).mpr hle) (by positivity)),
    Real.rpow_neg (div_pos hC hz).le, ← Real.inv_rpow (div_pos hC hz).le, inv_div]

/-- Piecewise decomposition of `gThetaMaxPower` on the saturated typical-link regime `C_ε ≤ z`. -/
theorem gThetaMaxPower_eq_uncapped_add_capCorr_of_ge {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε : 0 ≤ ε) (hC : 0 < C_ε) (hm : 0 < m) (hge : C_ε ≤ z) :
    gThetaMaxPower θ α ε C_ε m z =
      gThetaMaxUncapped θ α ε C_ε m (α * ε / 2) z + gThetaMaxCapCorr θ α ε C_ε m 0 z := by
  have hα0 : 0 < α := by linarith
  refine gThetaMaxPower_eq_uncapped_add_capCorr_aux hθ hα hε hC hm (lt_of_lt_of_le hC hge)
    ?_ (by ring)
  rw [min_eq_right (Real.one_le_rpow ((one_le_div hC).mpr hge) (by positivity)), neg_zero,
    Real.rpow_zero]

private lemma gThetaMaxPower_le_gTheta_zero_scaled {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hC : 0 < C_ε) (hm : 0 < m) (hz : 0 < z) :
    gThetaMaxPower θ α ε C_ε m z ≤ gTheta (θ / min ((z / C_ε) ^ (α * ε / 2)) 1) α 0 m z := by
  have hκ : 0 < min ((z / C_ε) ^ (α * ε / 2)) 1 :=
    lt_min (Real.rpow_pos_of_pos (div_pos hz hC) _) zero_lt_one
  have hint_max := integrableOn_gThetaMaxPower_integrand (ε := ε) hθ hα hC hm hz
  have hint_0 := integrableOn_gTheta_integrand (div_pos hθ hκ) hα le_rfl hm hz
  rw [gThetaMaxPower_def, gTheta_def, iterated_setIntegral_eq_prod hint_max,
    iterated_setIntegral_eq_prod hint_0]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_max hint_0
    (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦
      (gThetaMaxPower_integrand_bounds α ε hθ hC hm hz hp).2) (by positivity)

/-- Sharp upper bound `gThetaMaxPower θ α ε C_ε m z ≤ gTheta θ α 0 m z` for `C_ε ≤ z`. -/
theorem gThetaMaxPower_le_gTheta_zero_of_ge {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε : 0 ≤ ε) (hC : 0 < C_ε) (hm : 0 < m) (hge : C_ε ≤ z) :
    gThetaMaxPower θ α ε C_ε m z ≤ gTheta θ α 0 m z := by
  have hα0 : 0 < α := by linarith
  have hκ : min ((z / C_ε) ^ (α * ε / 2)) 1 = 1 :=
    min_eq_right (Real.one_le_rpow ((one_le_div hC).mpr hge) (by positivity))
  simpa only [hκ, div_one] using
    gThetaMaxPower_le_gTheta_zero_scaled (ε := ε) hθ hα hC hm (lt_of_lt_of_le hC hge)

private lemma setIntegral_exp_neg_mul_Ioo {y a : ℝ} (hy : 0 < y) (ha1 : a ≤ 1) :
    ∫ s in Set.Ioo a 1, Real.exp (-(y * s)) = (Real.exp (-(y * a)) - Real.exp (-y)) / y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1]
  have hderiv : ∀ s ∈ Set.uIcc a 1,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-(y * t)) / y) (Real.exp (-(y * s))) s := fun s _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -(y * t)) (-y) s :=
      (((hasDerivAt_id s).const_mul y).neg).congr_deriv (by ring)
    exact (hd.exp.neg.div_const y).congr_deriv (by field_simp [hy.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable), mul_one]; ring

private lemma integral_inv_add_rpow_div {θ α m : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) :
    IntegrableOn (fun q : ℝ ↦ 1 / (m + q ^ (α / 2) / θ)) (Set.Ioi 0) ∧
      ∫ q in Set.Ioi (0 : ℝ), 1 / (m + q ^ (α / 2) / θ) =
        m ^ (2 / α - 1) * omegaDelta θ α := by
  let δ : ℝ := 2 / α
  have hα0 : 0 < α := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one hα0).mpr hα
  have himg : (fun u : ℝ ↦ (θ * u) ^ δ) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext q
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (mul_pos hθ hu.out) δ, fun hq ↦
      ⟨q ^ δ⁻¹ / θ, div_pos (Real.rpow_pos_of_pos hq.out δ⁻¹) hθ, ?_⟩⟩
    dsimp only
    rw [mul_div_cancel₀ _ hθ.ne', ← Real.rpow_mul hq.out.le, inv_mul_cancel₀ hδ0.ne', Real.rpow_one]
  have hinj : Set.InjOn (fun u : ℝ ↦ (θ * u) ^ δ) (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have h1 := congrArg (· ^ δ⁻¹) h
    rw [← Real.rpow_mul (mul_pos hθ hu₁.out).le, ← Real.rpow_mul (mul_pos hθ hu₂.out).le,
      mul_inv_cancel₀ hδ0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact mul_left_cancel₀ hθ.ne' h1
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ (θ * t) ^ δ) (δ * θ ^ δ * u ^ (δ - 1)) (Set.Ioi 0) u := by
    intro u hu
    have hlin : HasDerivAt (fun t : ℝ ↦ θ * t) θ u := by simpa using (hasDerivAt_id u).const_mul θ
    refine ((hlin.rpow_const (Or.inl (mul_pos hθ hu.out).ne')).congr_deriv ?_).hasDerivWithinAt
    have hθpow : θ * θ ^ (δ - 1) = θ ^ δ := by
      calc θ * θ ^ (δ - 1) = θ ^ (1 : ℝ) * θ ^ (δ - 1) := by rw [Real.rpow_one]
        _ = θ ^ δ := by rw [← Real.rpow_add hθ]; congr 1; ring
    rw [Real.mul_rpow hθ.le hu.out.le,
      show θ * δ * (θ ^ (δ - 1) * u ^ (δ - 1)) = δ * (θ * θ ^ (δ - 1)) * u ^ (δ - 1) by ring,
      hθpow]
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      |δ * θ ^ δ * u ^ (δ - 1)| • (1 / (m + ((θ * u) ^ δ) ^ (α / 2) / θ)) =
        (δ * θ ^ δ) * (u ^ (δ - 1) / (u + m)) := fun u hu ↦ by
    have hpow : ((θ * u) ^ δ) ^ (α / 2) = θ * u := by
      rw [← Real.rpow_mul (mul_pos hθ hu.out).le,
        show δ * (α / 2) = 1 by dsimp [δ]; field_simp [hα0.ne'], Real.rpow_one]
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hu.out.le _)),
      hpow, mul_div_cancel_left₀ _ hθ.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact IntegrableOn.congr_fun ((integrableOn_rpow_div_add hδ0 hδ1 hm).const_mul (δ * θ ^ δ))
      (fun u hu ↦ (hpt u hu).symm) measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      integral_rpow_div_add_gamma hδ0 hδ1 hm, omegaDelta_def]
    have hG1 : δ * Real.Gamma δ = Real.Gamma (1 + δ) := by
      rw [add_comm, Real.Gamma_add_one hδ0.ne']
    dsimp only [δ] at hG1 ⊢
    rw [show (2 / α * θ ^ (2 / α)) * (m ^ (2 / α - 1) * (Real.Gamma (2 / α) *
        Real.Gamma (1 - 2 / α))) = m ^ (2 / α - 1) * θ ^ (2 / α) * Real.Gamma (1 - 2 / α) *
        (2 / α * Real.Gamma (2 / α)) by ring, hG1]; ring

private lemma gTheta_zero_eq {θ α m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) (hz : 0 < z) :
    gTheta θ α 0 m z = (4 / 5) * m ^ (2 / α - 1) * omegaDelta θ α * z := by
  rw [gTheta_def]
  have hinner : ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
      (q * Real.exp (-(z * q * s))) /
        ((m + q ^ (α * (1 - 0) / 2) / (θ * s ^ (α * 0 / 2))) * (1 - Real.exp (-(z * q)))) =
        (1 / z) * ∫ q in Set.Ioi (0 : ℝ), 1 / (m + q ^ (α / 2) / θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    have hq0 : 0 < q := hq.out
    have h1 : 0 < 1 - Real.exp (-(z * q)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hs_eq : (fun s : ℝ ↦ (q * Real.exp (-(z * q * s))) /
        ((m + q ^ (α * (1 - 0) / 2) / (θ * s ^ (α * 0 / 2))) * (1 - Real.exp (-(z * q))))) =
          fun s ↦ (q / ((m + q ^ (α / 2) / θ) * (1 - Real.exp (-(z * q))))) *
            Real.exp (-(z * q * s)) := by
      ext s; rw [sub_zero, mul_one, mul_zero, zero_div, Real.rpow_zero, mul_one]; ring
    rw [hs_eq, integral_const_mul, setIntegral_exp_neg_mul_Ioo (mul_pos hz hq0) zero_le_one,
      mul_zero, neg_zero, Real.exp_zero]
    generalize 1 - Real.exp (-(z * q)) = D at h1 ⊢
    field_simp [hz.ne', hq0.ne', h1.ne', (add_pos hm (by positivity : 0 < q ^ (α / 2) / θ)).ne']
  rw [hinner, (integral_inv_add_rpow_div hθ hα hm).2]; field_simp [hz.ne']

/-- Global piecewise-linear upper bound on `gThetaMaxPower` for `0 ≤ ε ≤ 1` and `0 < z`. -/
theorem gThetaMaxPower_le_const_mul_max {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 < C_ε) (hm : 0 < m)
    (hz : 0 < z) :
    gThetaMaxPower θ α ε C_ε m z ≤
      (4 / 5) * m ^ (2 / α - 1) * omegaDelta θ α * max C_ε z := by
  have hα0 : 0 < α := by linarith
  by_cases hge : C_ε ≤ z
  · rw [max_eq_right hge, ← gTheta_zero_eq hθ hα hm hz]
    exact gThetaMaxPower_le_gTheta_zero_of_ge hθ hα hε0 hC hm hge
  · have hle : z ≤ C_ε := (not_le.mp hge).le
    have hκ_eq : min ((z / C_ε) ^ (α * ε / 2)) 1 = (z / C_ε) ^ (α * ε / 2) :=
      min_eq_left (Real.rpow_le_one (div_pos hz hC).le ((div_le_one hC).mpr hle) (by positivity))
    have hpow : (θ / (z / C_ε) ^ (α * ε / 2)) ^ (2 / α) * z ≤ θ ^ (2 / α) * C_ε := by
      rw [Real.div_rpow hθ.le (Real.rpow_nonneg (div_pos hz hC).le _),
        ← Real.rpow_mul (div_pos hz hC).le,
        show (α * ε / 2) * (2 / α) = ε by field_simp [hα0.ne']]
      have h1 : z / (z / C_ε) ^ ε = C_ε * ((z / C_ε) ^ (1 : ℝ) / (z / C_ε) ^ ε) := by
        rw [Real.rpow_one]; field_simp [hC.ne']
      rw [div_mul_eq_mul_div, mul_div_assoc, h1, ← Real.rpow_sub (div_pos hz hC)]
      have hrle : (z / C_ε) ^ (1 - ε) ≤ 1 :=
        Real.rpow_le_one (div_pos hz hC).le ((div_le_one hC).mpr hle) (sub_nonneg.mpr hε1)
      have hcle : C_ε * (z / C_ε) ^ (1 - ε) ≤ C_ε := by
        simpa using mul_le_mul_of_nonneg_left hrle hC.le
      exact mul_le_mul_of_nonneg_left hcle (Real.rpow_nonneg hθ.le _)
    have hG : 0 ≤ (4 / 5) * m ^ (2 / α - 1) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α) := by
      have := Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one hα0).mpr hα))
      have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 2 / α)
      positivity
    refine (gThetaMaxPower_le_gTheta_zero_scaled hθ hα hC hm hz).trans ?_
    rw [hκ_eq, gTheta_zero_eq (div_pos hθ (Real.rpow_pos_of_pos (div_pos hz hC) _)) hα hm hz,
      max_eq_left hle, omegaDelta_def, omegaDelta_def]
    nlinarith [mul_le_mul_of_nonneg_left hpow hG]

private lemma gThetaMaxPower_linear_lower_bound {θ α ε C_ε m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε : 0 ≤ ε) (hC : 0 < C_ε) (hm : 0 < m) (hge : C_ε ≤ z) :
    (4 / 5) * Real.exp (-C_ε) * m ^ (2 / α - 1) * omegaDelta θ α * z - 4 / (5 * m) ≤
      gThetaMaxPower θ α ε C_ε m z := by
  have hα0 : 0 < α := by linarith
  have hαε : 0 ≤ α * ε / 2 := by positivity
  have hz : 0 < z := lt_of_lt_of_le hC hge
  let f (p : ℝ × ℝ) : ℝ := (p.1 * Real.exp (-(z * p.1 * p.2))) /
    ((m + (p.1 ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
      (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1)) * (1 - Real.exp (-(z * p.1))))
  have hf_int := integrableOn_gThetaMaxPower_integrand (ε := ε) hθ hα hC hm hz
  have hq_int : IntegrableOn (fun q ↦ ∫ s in Set.Ioo (0 : ℝ) 1, f (q, s)) (Set.Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_int
    exact hf_int.integral_prod_left
  have hm1 : min ((z / C_ε) ^ (α * ε / 2)) 1 = 1 :=
    min_eq_right (Real.one_le_rpow ((one_le_div hC).mpr hge) hαε)
  have hbase := integral_inv_add_rpow_div hθ hα hm
  have hint_exp : IntegrableOn (fun q : ℝ ↦ (1 / m) * Real.exp (-z * q)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -z) (by linarith) 0).const_mul _
  have hint_lhs : IntegrableOn (fun q : ℝ ↦ (1 / z) *
      (Real.exp (-C_ε) * (1 / (m + q ^ (α / 2) / θ)) - (1 / m) * Real.exp (-z * q))) (Set.Ioi 0) :=
    ((hbase.1.const_mul (Real.exp (-C_ε))).sub hint_exp).const_mul (1 / z)
  have hmono := setIntegral_mono_on hint_lhs hq_int measurableSet_Ioi fun q hq ↦ by
    have hq0 : 0 < q := hq.out
    have hqα_nn : 0 ≤ q ^ (α / 2) / θ := div_nonneg (Real.rpow_nonneg hq0.le _) hθ.le
    by_cases hqC : q ≤ C_ε / z
    · have hzq : z * q ≤ C_ε := (le_div_iff₀' hz).mp hqC
      have h1 : Real.exp (-C_ε) * (1 / (m + q ^ (α / 2) / θ)) ≤ Real.exp (-z * q) * (1 / m) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (div_le_div_of_nonneg_left zero_le_one hm (by linarith)) (by positivity)
          (Real.exp_nonneg _)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
        (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          (gThetaMaxPower_integrand_bounds α ε hθ hC hm hz (p := (q, s)) ⟨hq0, hs⟩).1.le)
    · have hzq : C_ε < z * q := (div_lt_iff₀' hz).mp (not_le.mp hqC)
      have hc_lt1 : C_ε / (z * q) < 1 := (div_lt_one (by positivity)).mpr hzq
      have hs_int : IntegrableOn (fun s ↦ f (q, s)) (Set.Ioo 0 1) :=
        integrableOn_s_bounded hm hz hq0 (by fun_prop) fun s hs ↦ by
          have hs0 : 0 < s := hs.1
          have hm2 : 0 < min ((z * q * s / C_ε) ^ (α * ε / 2)) 1 :=
            lt_min (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one
          positivity
      have hmono_s := setIntegral_mono_set hs_int
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦
          (gThetaMaxPower_integrand_bounds α ε hθ hC hm hz (p := (q, s)) ⟨hq0, hs⟩).1.le))
        (Eventually.of_forall fun s (hs : s ∈ Set.Ioo (C_ε / (z * q)) 1) ↦
          ⟨lt_trans (by positivity) hs.1, hs.2⟩)
      have heval_s : ∫ s in Set.Ioo (C_ε / (z * q)) 1, f (q, s) =
          (1 / z) * (((Real.exp (-C_ε) - Real.exp (-(z * q))) / (1 - Real.exp (-(z * q)))) /
            (m + q ^ (α / 2) / θ)) := by
        have hcs : EqOn (fun s ↦ f (q, s))
            (fun s ↦ (q / ((m + q ^ (α / 2) / θ) * (1 - Real.exp (-(z * q))))) *
              Real.exp (-(z * q * s))) (Set.Ioo (C_ε / (z * q)) 1) := fun s hs ↦ by
          have hgt : C_ε < z * q * s := (div_lt_iff₀' (mul_pos hz hq0)).mp hs.1
          have hm2 : min ((z * q * s / C_ε) ^ (α * ε / 2)) 1 = 1 :=
            min_eq_right (Real.one_le_rpow ((one_lt_div hC).mpr hgt).le hαε)
          dsimp only [f]; rw [hm1, hm2, mul_one, mul_one]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcs, integral_const_mul,
          setIntegral_exp_neg_mul_Ioo (mul_pos hz hq0) hc_lt1.le,
          mul_div_cancel₀ _ (mul_pos hz hq0).ne']
        have h1 : 0 < 1 - Real.exp (-(z * q)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
        generalize 1 - Real.exp (-(z * q)) = D at h1 ⊢
        generalize Real.exp (-C_ε) - Real.exp (-(z * q)) = N
        field_simp [hz.ne', hq0.ne', h1.ne', (by linarith : m + q ^ (α / 2) / θ ≠ 0)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (heval_s ▸ hmono_s)
      have hsub_nn : 0 ≤ Real.exp (-C_ε) - Real.exp (-(z * q)) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith : -(z * q) ≤ -C_ε))
      have hden_pos : 0 < 1 - Real.exp (-(z * q)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith : -(z * q) < 0))
      have hstep := div_le_div_of_nonneg_right
        (le_div_self hsub_nn hden_pos (by linarith [Real.exp_pos (-(z * q))]))
        (by linarith : 0 ≤ m + q ^ (α / 2) / θ)
      have hexp_dom :
          Real.exp (-(z * q)) / (m + q ^ (α / 2) / θ) ≤ (1 / m) * Real.exp (-z * q) := by
        rw [neg_mul, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hm (by linarith)
      rw [sub_div] at hstep
      linarith [show Real.exp (-C_ε) * (1 / (m + q ^ (α / 2) / θ)) =
        Real.exp (-C_ε) / (m + q ^ (α / 2) / θ) by ring]
  rw [integral_const_mul, integral_sub (hbase.1.const_mul _) hint_exp, integral_const_mul,
    hbase.2, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero,
    Real.exp_zero] at hmono
  rw [gThetaMaxPower_def]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (4 / 5) * z ^ 2))
  field_simp [hz.ne', hm.ne']; ring_nf; exact le_rfl

/-! ### Section 3: Conditional and Unconditional Moments, Repaired AoI, and Divergence -/

private def maxPowerFactorClean (F : ℕ) (η P_tx P_max r α ε θ : ℝ) (p : Plane × ℝ) : ℝ :=
  if 0 < p.2 then maxPowerCellularFactor F η P_tx P_max r α ε θ p else 1

private lemma measurable_maxPowerFactorClean (F : ℕ) (η P_tx P_max r α ε θ : ℝ) :
    Measurable (maxPowerFactorClean F η P_tx P_max r α ε θ) := by
  have hmf : Measurable (maxPowerCellularFactor F η P_tx P_max r α ε θ) := by
    rw [funext (maxPowerCellularFactor_def F η P_tx P_max r α ε θ)]; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) hmf measurable_const

private lemma maxPowerFactorClean_bounds {F : ℕ} (hF : 1 ≤ F) {η P_tx P_max r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η < F) (hPtx : 0 < P_tx) (hPmax : 0 < P_max)
    (hr : 0 < r) (hθ : 0 < θ) (p : Plane × ℝ) :
    0 < maxPowerFactorClean F η P_tx P_max r α ε θ p ∧
      maxPowerFactorClean F η P_tx P_max r α ε θ p ≤ 1 := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  dsimp only [maxPowerFactorClean]
  split_ifs with hp
  · rw [maxPowerCellularFactor_def]
    have hP₀ := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax hr
    have hPp := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax hp
    have hQ : 0 ≤ ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hP₀.le)
        (mul_pos (mul_pos hθ hPp) (Real.rpow_pos_of_pos hr α)).le
    have hlt : (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) < 1 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith [(div_lt_one hFpos).mpr hηF])
    have hnn : 0 ≤ (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) :=
      div_nonneg (div_nonneg hη0 hFpos.le) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma maxPower_cellularMarkedIntensity_integral_frac
    {lam_s lam_d P_tx P_max θ α ε c m r : ℝ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d) (hPtx : 0 < P_tx) (hPmax : 0 < P_max)
    (hθ : 0 < θ) (hα : 2 < α) (hε : 0 < ε) (hm : 0 < m) (hr : 0 < r) :
    Integrable (fun p : Plane × ℝ ↦
        if 0 < p.2 then c / (m + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
          (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) else 0)
        (cellularMarkedIntensity lam_s lam_d hld) ∧
      ∫ p : Plane × ℝ, (if 0 < p.2 then c / (m + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
          (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) else 0)
          ∂cellularMarkedIntensity lam_s lam_d hld =
        (lam_s / lam_d) * c * gThetaMaxPower θ α ε
          (maxPowerCapConst lam_d P_tx P_max α ε) m ((5 / 4) * lam_d * Real.pi * r ^ 2) := by
  let z : ℝ := (5 / 4) * lam_d * Real.pi * r ^ 2
  let C_ε : ℝ := maxPowerCapConst lam_d P_tx P_max α ε
  have hz : 0 < z := by positivity
  have hC : 0 < C_ε := maxPowerCapConst_pos hld hPtx hPmax
  let ψ (x : ℝ × ℝ) : ℝ := if 0 < x.2 then c / (m + x.1 ^ α * maxPowerTransmit P_tx P_max α ε r /
    (θ * maxPowerTransmit P_tx P_max α ε x.2 * r ^ α)) else 0
  have hψ : Measurable ψ := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const
  have hint_g := integrableOn_gThetaMaxPower_integrand (ε := ε) hθ hα hC hm hz
  have hpt_ψ {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :
      (p.1 * Real.exp (-(z * p.1 * p.2)) *
        ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
        (1 - Real.exp (-(z * p.1))) = c * ((p.1 * Real.exp (-(z * p.1 * p.2))) /
          ((m + (p.1 ^ (α / 2) * min ((z / C_ε) ^ (α * ε / 2)) 1) /
            (θ * min ((z * p.1 * p.2 / C_ε) ^ (α * ε / 2)) 1)) *
            (1 - Real.exp (-(z * p.1))))) := by
    have hps : 0 < r * Real.sqrt p.1 * Real.sqrt p.2 :=
      mul_pos (mul_pos hr (Real.sqrt_pos.mpr hp.1)) (Real.sqrt_pos.mpr hp.2.1)
    dsimp only [ψ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hps h),
      maxPower_snr_radial_eq hld hPtx hPmax hθ (by linarith) hε hr hp.1 hp.2.1]
    exact mul_div_div_eq c _ _ _
  have hint_ψ := IntegrableOn.congr_fun (hint_g.const_mul c) (fun _ hp ↦ (hpt_ψ hp).symm)
    (measurableSet_Ioi.prod measurableSet_Ioo)
  refine ⟨(integrable_cellular_radial_iff hlams hld hr hψ).mpr hint_ψ, ?_⟩
  change ∫ p : Plane × ℝ, ψ (‖p.1‖, p.2) ∂cellularMarkedIntensity lam_s lam_d hld = _
  rw [integral_cellular_radial_reduction hlams hld hr hψ hint_ψ, gThetaMaxPower_def]
  dsimp only [z, C_ε] at hint_ψ hint_g hpt_ψ ⊢
  rw [iterated_setIntegral_eq_prod hint_ψ, iterated_setIntegral_eq_prod hint_g,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun _ hp ↦ hpt_ψ hp,
    integral_const_mul]
  ring

private lemma voronoi_sqrt_pos_sq {lam_d z : ℝ} (hld : 0 < lam_d) (hz : 0 < z) :
    0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) ∧
      (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z :=
  ⟨Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)), by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']⟩

section GivenR

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
  {lam_s lam_d P_tx P_max θ α ε η r : ℝ} {F : ℕ}
  (hlams : 0 < lam_s) (hld : 0 < lam_d)
  (hM : IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
  (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α) (hε : 0 < ε)
  (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r)
include hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr

private lemma maxPower_cellular_mu_pgfl :
    Integrable (fun ω ↦ maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)) P ∧
      ∫ ω, maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω) ∂P =
        Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
          gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) 1
            ((5 / 4) * lam_d * Real.pi * r ^ 2)) := by
  have hfrac := maxPower_cellularMarkedIntensity_integral_frac (c := η / (F : ℝ)) (m := 1)
    hlams hld hPtx hPmax hθ hα hε zero_lt_one hr
  have hpt : (fun p : Plane × ℝ ↦ 1 - maxPowerFactorClean F η P_tx P_max r α ε θ p) =
      fun p ↦ if 0 < p.2 then (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) else 0 := by
    ext p; dsimp only [maxPowerFactorClean]; split_ifs <;> [rw [maxPowerCellularFactor_def]; skip]
      <;> ring
  have hpgfl := poisson_pgfl_le_one hM (measurable_maxPowerFactorClean F η P_tx P_max r α ε θ)
    (fun p ↦ (maxPowerFactorClean_bounds hF hη0.le hηF hPtx hPmax hr hθ p).1)
    (fun p ↦ (maxPowerFactorClean_bounds hF hη0.le hηF hPtx hPmax hr hθ p).2) (hpt ▸ hfrac.1)
  have hmu_eq : (fun ω ↦ maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)) =
      fun ω ↦ Real.exp (∫ p, Real.log (maxPowerFactorClean F η P_tx P_max r α ε θ p) ∂M ω) := rfl
  refine ⟨hmu_eq ▸ hpgfl.2.1, ?_⟩
  rw [hmu_eq, hpgfl.2.2, hpt, hfrac.2]; congr 1; ring

/-- Integrability of `ω ↦ maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)` given `r > 0`.
-/
theorem integrable_maxPower_cellular_mu_given_r :
    Integrable (fun ω ↦ maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)) P :=
  (maxPower_cellular_mu_pgfl hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr).1

/-- Conditional first moment `E[μ₀^Φ | r]` under `cellularMarkedIntensity` with `maxPowerTransmit`.
-/
theorem maxPower_cellular_mean_mu_given_r :
    ∫ ω, maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω) ∂P =
      Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
        gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) 1
          ((5 / 4) * lam_d * Real.pi * r ^ 2)) :=
  (maxPower_cellular_mu_pgfl hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr).2

private lemma maxPower_cellular_inv_mu_pgfl :
    Integrable (fun ω ↦ (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹) P ∧
      ∫ ω, (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹ ∂P =
        Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) (1 - η / (F : ℝ))
            ((5 / 4) * lam_d * Real.pi * r ^ 2)) := by
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηF)
  have hfrac := maxPower_cellularMarkedIntensity_integral_frac (c := η / (F : ℝ))
    (m := 1 - η / (F : ℝ)) hlams hld hPtx hPmax hθ hα hε h1β hr
  have hpt : (fun p : Plane × ℝ ↦ (maxPowerFactorClean F η P_tx P_max r α ε θ p)⁻¹ - 1) =
      fun p ↦ if 0 < p.2 then (η / (F : ℝ)) /
        (1 - η / (F : ℝ) + ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
          (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)) else 0 := by
    ext p; dsimp only [maxPowerFactorClean]
    split_ifs with hp
    · rw [maxPowerCellularFactor_def]
      set β : ℝ := η / (F : ℝ)
      set Q : ℝ := ‖p.1‖ ^ α * maxPowerTransmit P_tx P_max α ε r /
        (θ * maxPowerTransmit P_tx P_max α ε p.2 * r ^ α)
      have hP₀ := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax hr
      have hPp := maxPowerTransmit_pos (α := α) (ε := ε) hPtx hPmax hp
      have hQ : 0 ≤ Q := div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hP₀.le)
        (mul_pos (mul_pos hθ hPp) (Real.rpow_pos_of_pos hr α)).le
      field_simp [(by linarith : 1 + Q ≠ 0), (by linarith : 1 - β + Q ≠ 0),
        (by linarith : 1 + Q - β ≠ 0)]; ring
    · norm_num
  have hpgfl := poisson_pgfl_ge_one hM
    (v := fun p ↦ (maxPowerFactorClean F η P_tx P_max r α ε θ p)⁻¹)
    (measurable_maxPowerFactorClean F η P_tx P_max r α ε θ).inv
    (fun p ↦ (one_le_inv₀ (maxPowerFactorClean_bounds hF hη0.le hηF hPtx hPmax hr hθ p).1).mpr
      (maxPowerFactorClean_bounds hF hη0.le hηF hPtx hPmax hr hθ p).2) (hpt ▸ hfrac.1)
  have hinv_eq : (fun ω ↦ (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹) =
      fun ω ↦ Real.exp (∫ p, Real.log (maxPowerFactorClean F η P_tx P_max r α ε θ p)⁻¹ ∂M ω) := by
    ext ω; rw [maxPowerCellularMuOfMeasure_def, ← Real.exp_neg, ← integral_neg]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.log_inv _).symm)
  refine ⟨hinv_eq ▸ hpgfl.2.1, ?_⟩
  rw [hinv_eq, hpgfl.2.2, hpt, hfrac.2]

/-- Integrability of `ω ↦ (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹` given
`r > 0`. -/
theorem integrable_maxPower_cellular_inv_mu_given_r :
    Integrable (fun ω ↦ (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹) P :=
  (maxPower_cellular_inv_mu_pgfl hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr).1

/-- Conditional inverse moment `E[(μ₀^Φ)⁻¹ | r]` under `cellularMarkedIntensity` with
`maxPowerTransmit`. -/
theorem maxPower_cellular_mean_inv_mu_given_r :
    ∫ ω, (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹ ∂P =
      Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
        gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) (1 - η / (F : ℝ))
          ((5 / 4) * lam_d * Real.pi * r ^ 2)) :=
  (maxPower_cellular_inv_mu_pgfl hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr).2

/-- Conditional average AoI `E[conditionalAvgAoI F η (μ₀^Φ) | r]` given `r > 0` under
`maxPowerTransmit`. -/
theorem maxPower_cellular_cond_avg_aoi_given_r :
    ∫ ω, conditionalAvgAoI F η (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)) ∂P =
      (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
          Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
            gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) 1
              ((5 / 4) * lam_d * Real.pi * r ^ 2)) +
        ((F : ℝ) / η) *
          Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
            gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) (1 - η / (F : ℝ))
              ((5 / 4) * lam_d * Real.pi * r ^ 2)) + (1 - (F : ℝ)) / 2 := by
  let := hM.isProbabilityMeasure
  have h1 := maxPower_cellular_mu_pgfl hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr
  have h2 := maxPower_cellular_inv_mu_pgfl hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η
  let b : ℝ := (F : ℝ) / η
  let c : ℝ := (1 - (F : ℝ)) / 2
  have hrew : (fun ω ↦ conditionalAvgAoI F η
        (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))) =
      fun ω ↦ (a * maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω) +
        b * (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹) + c := by
    ext ω; rw [conditionalAvgAoI_def]; dsimp only [a, b, c]; ring
  rw [hrew, integral_add
      (f := fun ω ↦ a * maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω) +
        b * (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹) (g := fun _ ↦ c)
      ((h1.1.const_mul a).add (h2.1.const_mul b)) (integrable_const c),
    integral_add (h1.1.const_mul a) (h2.1.const_mul b), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, h1.2, h2.2]

end GivenR

/-- Outer exponential integrability of `z ↦ exp(-z + c * gThetaMaxPower θ α ε C_ε m z)` on `(0, ∞)`
for `0 < ε ≤ 1` when `c * ((4 / 5) * m ^ (2 / α - 1) * omegaDelta θ α) < 1`. -/
theorem integrableOn_exp_neg_add_const_mul_gThetaMaxPower {θ α ε C_ε m c : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 < C_ε) (hm : 0 < m)
    (hlt : c * ((4 / 5) * m ^ (2 / α - 1) * omegaDelta θ α) < 1) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c * gThetaMaxPower θ α ε C_ε m z)) (Set.Ioi 0) := by
  by_cases hc : c ≤ 0
  · refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith [gThetaMaxPower_nonneg (α := α) (ε := ε) hθ hC hm hz.out]
  · have hc0 : 0 < c := not_le.mp hc
    let k : ℝ := (4 / 5) * m ^ (2 / α - 1) * omegaDelta θ α
    have hk : 0 ≤ k := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hm.le _))
      (omegaDelta_pos hθ hα).le
    refine ((integrableOn_exp_neg_add_mul hlt).const_mul (Real.exp (c * k * C_ε))).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ ?_))
    have hz0 : 0 < z := hz.out
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have hg := (gThetaMaxPower_le_const_mul_max hθ hα hε0.le hε1 hC hm hz0).trans
      (mul_le_mul_of_nonneg_left (max_le (by linarith : C_ε ≤ C_ε + z) (by linarith)) hk)
    dsimp only [k] at hg ⊢
    nlinarith [mul_le_mul_of_nonneg_left hg hc0.le]

section Unconditional

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
  {lam_s lam_d P_tx P_max θ α ε η : ℝ} {F : ℕ}

/-- Unconditional first moment `E[μ₀^Φ]` averaged over `voronoiSensorMeasure lam_d`. -/
theorem maxPower_cellular_mean_mu (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α) (hε : 0 < ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω) ∂P)
        ∂voronoiSensorMeasure lam_d =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) *
        gThetaMaxPower θ α ε (maxPowerCapConst lam_d P_tx P_max α ε) 1 z) := by
  rw [integral_voronoiSensorMeasure_eq_exp_integral hld]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  obtain ⟨hr0, hz_eq⟩ := voronoi_sqrt_pos_sq hld hz.out
  rw [maxPower_cellular_mean_mu_given_r hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr0,
    hz_eq, ← Real.exp_add]; congr 1; ring

/-- Unified `(0, ∞)` formula for the average AoI under truncated maximum-power control. -/
def maxPowerAvgAoIFormula (lam_s lam_d P_tx P_max θ α ε η : ℝ) (F : ℕ) : ℝ :=
  let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
  (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
        Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z) +
      ((F : ℝ) / η) * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
        gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z))) + (1 - (F : ℝ)) / 2

/-- Definitional equation for `maxPowerAvgAoIFormula`. -/
theorem maxPowerAvgAoIFormula_def (lam_s lam_d P_tx P_max θ α ε η : ℝ) (F : ℕ) :
    maxPowerAvgAoIFormula lam_s lam_d P_tx P_max θ α ε η F =
      let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
            Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z) +
          ((F : ℝ) / η) * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
            gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z))) + (1 - (F : ℝ)) / 2 := by rfl

/-- Repaired piecewise `(0, C_ε]` + `(C_ε, ∞)` formula for the average AoI under `maxPowerTransmit`.
-/
def maxPowerAvgAoIPiecewise (lam_s lam_d P_tx P_max θ α ε η : ℝ) (F : ℕ) : ℝ :=
  let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
  let β := η / (F : ℝ)
  (1 - (F : ℝ)) / 2 + (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
      ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z - (lam_s / lam_d) * β *
          (gThetaMaxUncapped θ α ε C_ε 1 0 z + gThetaMaxCapCorr θ α ε C_ε 1 (α * ε / 2) z))) +
        (∫ z in Set.Ioi C_ε, Real.exp (-z - (lam_s / lam_d) * β *
          (gThetaMaxUncapped θ α ε C_ε 1 (α * ε / 2) z + gThetaMaxCapCorr θ α ε C_ε 1 0 z)))) +
    ((F : ℝ) / η) *
      ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + (lam_s / lam_d) * β *
          (gThetaMaxUncapped θ α ε C_ε (1 - β) 0 z +
            gThetaMaxCapCorr θ α ε C_ε (1 - β) (α * ε / 2) z))) +
        (∫ z in Set.Ioi C_ε, Real.exp (-z + (lam_s / lam_d) * β *
          (gThetaMaxUncapped θ α ε C_ε (1 - β) (α * ε / 2) z +
            gThetaMaxCapCorr θ α ε C_ε (1 - β) 0 z))))

/-- Definitional equation for `maxPowerAvgAoIPiecewise`. -/
theorem maxPowerAvgAoIPiecewise_def (lam_s lam_d P_tx P_max θ α ε η : ℝ) (F : ℕ) :
    maxPowerAvgAoIPiecewise lam_s lam_d P_tx P_max θ α ε η F =
      let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
      let β := η / (F : ℝ)
      (1 - (F : ℝ)) / 2 + (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
          ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z - (lam_s / lam_d) * β *
              (gThetaMaxUncapped θ α ε C_ε 1 0 z + gThetaMaxCapCorr θ α ε C_ε 1 (α * ε / 2) z))) +
            (∫ z in Set.Ioi C_ε, Real.exp (-z - (lam_s / lam_d) * β *
              (gThetaMaxUncapped θ α ε C_ε 1 (α * ε / 2) z + gThetaMaxCapCorr θ α ε C_ε 1 0 z)))) +
        ((F : ℝ) / η) *
          ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + (lam_s / lam_d) * β *
              (gThetaMaxUncapped θ α ε C_ε (1 - β) 0 z +
                gThetaMaxCapCorr θ α ε C_ε (1 - β) (α * ε / 2) z))) +
            (∫ z in Set.Ioi C_ε, Real.exp (-z + (lam_s / lam_d) * β *
              (gThetaMaxUncapped θ α ε C_ε (1 - β) (α * ε / 2) z +
                gThetaMaxCapCorr θ α ε C_ε (1 - β) 0 z)))) := by rfl

private lemma integrableOn_maxPower_aoi_pair (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hlt : (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1) < 1) :
    let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + -((lam_s / lam_d) * (η / (F : ℝ))) *
        gThetaMaxPower θ α ε C_ε 1 z)) (Set.Ioi 0) ∧
      IntegrableOn (fun z : ℝ ↦ Real.exp (-z + ((lam_s / lam_d) * (η / (F : ℝ))) *
        gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z)) (Set.Ioi 0) := by
  have hC : 0 < maxPowerCapConst lam_d P_tx P_max α ε := maxPowerCapConst_pos hld hPtx hPmax
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηF)
  have hpos : 0 < ((lam_s / lam_d) * (η / (F : ℝ))) *
      ((4 / 5) * (1 : ℝ) ^ (2 / α - 1) * omegaDelta θ α) :=
    mul_pos (by positivity) (mul_pos (by norm_num) (omegaDelta_pos hθ hα))
  exact ⟨integrableOn_exp_neg_add_const_mul_gThetaMaxPower hθ hα hε0 hε1 hC zero_lt_one
    (by linarith), integrableOn_exp_neg_add_const_mul_gThetaMaxPower hθ hα hε0 hε1 hC h1β
    (by linarith)⟩

private lemma integral_Ioi_split_piecewise {C_ε m c : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε) (hC : 0 < C_ε) (hm : 0 < m)
    (hint : IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c * gThetaMaxPower θ α ε C_ε m z))
      (Set.Ioi 0)) :
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * gThetaMaxPower θ α ε C_ε m z) =
      (∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + c *
          (gThetaMaxUncapped θ α ε C_ε m 0 z + gThetaMaxCapCorr θ α ε C_ε m (α * ε / 2) z))) +
        (∫ z in Set.Ioi C_ε, Real.exp (-z + c *
          (gThetaMaxUncapped θ α ε C_ε m (α * ε / 2) z + gThetaMaxCapCorr θ α ε C_ε m 0 z))) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hC.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hC.le))]
  exact congrArg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      rw [gThetaMaxPower_eq_uncapped_add_capCorr_of_le hθ hα hε0 hC hm hz.1 hz.2])
    (setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [gThetaMaxPower_eq_uncapped_add_capCorr_of_ge hθ hα hε0 hC hm hz.out.le])

/-- Equivalence of `maxPowerAvgAoIFormula` and `maxPowerAvgAoIPiecewise` in the subcritical
contention regime. -/
theorem maxPowerAvgAoIFormula_eq_piecewise (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hlt : (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1) < 1) :
    maxPowerAvgAoIFormula lam_s lam_d P_tx P_max θ α ε η F =
      maxPowerAvgAoIPiecewise lam_s lam_d P_tx P_max θ α ε η F := by
  let C_ε : ℝ := maxPowerCapConst lam_d P_tx P_max α ε
  have hC : 0 < C_ε := maxPowerCapConst_pos hld hPtx hPmax
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηF)
  obtain ⟨hint1, hint2⟩ := integrableOn_maxPower_aoi_pair hlams hld hPtx hPmax hθ hα hε0 hε1 hF
    hη0 hηF hlt
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η
  let b : ℝ := (F : ℝ) / η
  have hrew : EqOn (fun z : ℝ ↦ Real.exp (-z) *
        (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z) +
          b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
            gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z)))
      (fun z ↦ a * Real.exp (-z + -((lam_s / lam_d) * (η / (F : ℝ))) *
          gThetaMaxPower θ α ε C_ε 1 z) +
        b * Real.exp (-z + ((lam_s / lam_d) * (η / (F : ℝ))) *
          gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z)) (Set.Ioi 0) := fun z _ ↦ by
    dsimp only; rw [Real.exp_add (-z), Real.exp_add (-z),
      show -((lam_s / lam_d) * (η / (F : ℝ))) * gThetaMaxPower θ α ε C_ε 1 z =
        -(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z by ring]; ring
  rw [maxPowerAvgAoIFormula_def, maxPowerAvgAoIPiecewise_def]; dsimp only
  change (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
      (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z) +
        b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z))) + (1 - (F : ℝ)) / 2 =
    (1 - (F : ℝ)) / 2 + a * (_ + _) + b * (_ + _)
  rw [setIntegral_congr_fun measurableSet_Ioi hrew,
    integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul, integral_const_mul,
    integral_Ioi_split_piecewise hθ hα hε0.le hC zero_lt_one hint1,
    integral_Ioi_split_piecewise hθ hα hε0.le hC h1β hint2]
  have heq1 : ∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + -((lam_s / lam_d) * (η / (F : ℝ))) *
        (gThetaMaxUncapped θ α ε C_ε 1 0 z + gThetaMaxCapCorr θ α ε C_ε 1 (α * ε / 2) z)) =
      ∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) *
        (gThetaMaxUncapped θ α ε C_ε 1 0 z + gThetaMaxCapCorr θ α ε C_ε 1 (α * ε / 2) z)) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by congr 1; ring
  have heq2 : ∫ z in Set.Ioi C_ε, Real.exp (-z + -((lam_s / lam_d) * (η / (F : ℝ))) *
        (gThetaMaxUncapped θ α ε C_ε 1 (α * ε / 2) z + gThetaMaxCapCorr θ α ε C_ε 1 0 z)) =
      ∫ z in Set.Ioi C_ε, Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) *
        (gThetaMaxUncapped θ α ε C_ε 1 (α * ε / 2) z + gThetaMaxCapCorr θ α ε C_ε 1 0 z)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 1; ring
  dsimp only [C_ε] at heq1 heq2 ⊢; rw [heq1, heq2]; ring

/-- Exact average AoI over the typical link under `maxPowerTransmit` in the subcritical regime
(unified form). -/
theorem maxPower_cellular_avg_aoi (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hlt : (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1) < 1) :
    ∫ r, (∫ ω, conditionalAvgAoI F η
          (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d =
      maxPowerAvgAoIFormula lam_s lam_d P_tx P_max θ α ε η F := by
  let C_ε : ℝ := maxPowerCapConst lam_d P_tx P_max α ε
  obtain ⟨hint1', hint2'⟩ := integrableOn_maxPower_aoi_pair hlams hld hPtx hPmax hθ hα hε0 hε1 hF
    hη0 hηF hlt
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η
  let b : ℝ := (F : ℝ) / η
  let c : ℝ := (1 - (F : ℝ)) / 2
  have hint12 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) *
      (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z) +
        b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint1'.const_mul a).add (hint2'.const_mul b)) (fun z _ ↦ by
      dsimp only [Pi.add_apply]; rw [Real.exp_add (-z), Real.exp_add (-z),
        show -((lam_s / lam_d) * (η / (F : ℝ))) * gThetaMaxPower θ α ε C_ε 1 z =
          -(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z by ring]; ring)
      measurableSet_Ioi
  have hcongr : Set.EqOn (fun z : ℝ ↦ Real.exp (-z) *
        ∫ ω, conditionalAvgAoI F η (maxPowerCellularMuOfMeasure F η P_tx P_max
          (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω)) ∂P)
      (fun z ↦ Real.exp (-z) *
          (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gThetaMaxPower θ α ε C_ε 1 z) +
            b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
              gThetaMaxPower θ α ε C_ε (1 - η / (F : ℝ)) z)) + c * Real.exp (-z))
      (Set.Ioi 0) := fun z hz ↦ by
    obtain ⟨hr0, hz_eq⟩ := voronoi_sqrt_pos_sq hld hz.out
    dsimp only
    rw [maxPower_cellular_cond_avg_aoi_given_r hlams hld hM hPtx hPmax hθ hα hε0 hF hη0 hηF hr0,
      hz_eq]
    dsimp only [a, b, c, C_ε]; ring
  rw [integral_voronoiSensorMeasure_eq_exp_integral hld,
    setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add hint12 ((integrableOn_exp_neg_Ioi 0).const_mul c),
    integral_const_mul, integral_exp_neg_Ioi_zero, mul_one, maxPowerAvgAoIFormula_def]

/-- Exact average AoI over the typical link under `maxPowerTransmit` in repaired piecewise form. -/
theorem maxPower_cellular_avg_aoi_piecewise (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hlt : (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1) < 1) :
    ∫ r, (∫ ω, conditionalAvgAoI F η
          (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d =
      maxPowerAvgAoIPiecewise lam_s lam_d P_tx P_max θ α ε η F := by
  rw [maxPower_cellular_avg_aoi hlams hld hM hPtx hPmax hθ hα hε0 hε1 hF hη0 hηF hlt,
    maxPowerAvgAoIFormula_eq_piecewise hlams hld hPtx hPmax hθ hα hε0 hε1 hF hη0 hηF hlt]

/-- Divergence of the unconditional expected inverse success probability to `⊤` under
`maxPowerTransmit` when the saturated contention coefficient is at least `1`. -/
theorem maxPower_cellular_inv_mu_eq_top (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hPtx : 0 < P_tx) (hPmax : 0 < P_max) (hθ : 0 < θ) (hα : 2 < α) (hε : 0 < ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hge : 1 ≤ (4 / 5) * Real.exp (-maxPowerCapConst lam_d P_tx P_max α ε) * (lam_s / lam_d) *
      omegaDelta θ α * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1)) :
    ∫⁻ r, (∫⁻ ω, ENNReal.ofReal (maxPowerCellularMuOfMeasure F η P_tx P_max r α ε θ (M ω))⁻¹ ∂P)
        ∂voronoiSensorMeasure lam_d = ⊤ := by
  let C_ε : ℝ := maxPowerCapConst lam_d P_tx P_max α ε
  have hC : 0 < C_ε := maxPowerCapConst_pos hld hPtx hPmax
  let m : ℝ := 1 - η / (F : ℝ)
  have hm : 0 < m := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηF)
  let c : ℝ := (lam_s / lam_d) * (η / (F : ℝ))
  have hc : 0 < c := by positivity
  rw [lintegral_voronoiSensorMeasure_eq_exp_lintegral hld]
  have hcongr : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-z)) *
        (∫⁻ ω, ENNReal.ofReal (maxPowerCellularMuOfMeasure F η P_tx P_max
          (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω))⁻¹ ∂P) =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-z + c * gThetaMaxPower θ α ε C_ε m z)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    obtain ⟨hr0, hz_eq⟩ := voronoi_sqrt_pos_sq hld hz.out
    have hint := integrable_maxPower_cellular_inv_mu_given_r hlams hld hM hPtx hPmax hθ hα hε
      hF hη0 hηF hr0
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (maxPowerCellularMuOfMeasure F η P_tx P_max
        (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω))⁻¹ :=
      Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.zero_apply]; rw [maxPowerCellularMuOfMeasure_def]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      maxPower_cellular_mean_inv_mu_given_r hlams hld hM hPtx hPmax hθ hα hε hF hη0 hηF hr0,
      hz_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rw [hcongr]
  refine top_unique ?_
  let K₀ : ℝ := c * (4 / (5 * m))
  have hfloor : ∫⁻ _ : ℝ in Set.Ioi C_ε, ENNReal.ofReal (Real.exp (-K₀)) ≤
      ∫⁻ z in Set.Ioi C_ε, ENNReal.ofReal (Real.exp (-z + c * gThetaMaxPower θ α ε C_ε m z)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_
    have hz_ge : C_ε ≤ z := hz.out.le
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left
      (gThetaMaxPower_linear_lower_bound hθ hα hε.le hC hm hz_ge) hc.le
    have hslope : 1 ≤ c * ((4 / 5) * Real.exp (-C_ε) * m ^ (2 / α - 1) * omegaDelta θ α) := by
      dsimp only [c, m, C_ε]; linarith
    dsimp only [K₀]; nlinarith [mul_le_mul_of_nonneg_right hslope (lt_of_lt_of_le hC hz_ge).le]
  have htop : ∫⁻ _ : ℝ in Set.Ioi C_ε, ENNReal.ofReal (Real.exp (-K₀)) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
  exact htop ▸ hfloor.trans (lintegral_mono_set (Set.Ioi_subset_Ioi hC.le))

end Unconditional

/-! ### Section 4: Printed Maximum-Power Formula and Source Erratum Counterexample -/

/-- Printed uncapped auxiliary integral carrying the spurious factor `1 - exp(-(48/25) * z * q)`.
-/
def gThetaPrintedUncapped (θ α ε C_ε m a z : ℝ) : ℝ :=
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
    (q * Real.exp (-(z * q * s)) * (1 - Real.exp (-(48 / 25) * z * q))) /
      ((m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ a) *
        (1 - Real.exp (-(z * q))))

/-- Definitional equation for `gThetaPrintedUncapped`. -/
theorem gThetaPrintedUncapped_def (θ α ε C_ε m a z : ℝ) :
    gThetaPrintedUncapped θ α ε C_ε m a z = (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ),
      ∫ s in Set.Ioo (0 : ℝ) 1,
        (q * Real.exp (-(z * q * s)) * (1 - Real.exp (-(48 / 25) * z * q))) /
          ((m + (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (C_ε / z) ^ a) *
            (1 - Real.exp (-(z * q)))) := by rfl

/-- Printed cap-correction auxiliary integral over `(C_ε * z^n, ∞) × (C_ε * z^n, 1)`. -/
def gThetaPrintedCapCorr (θ α ε C_ε : ℝ) (n : ℤ) (m a : ℝ) (b : ℤ) (z : ℝ) : ℝ :=
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (C_ε * z ^ n), ∫ s in Set.Ioo (C_ε * z ^ n) 1,
    ((q * Real.exp (-(z * q * s)) * (1 - Real.exp (-(48 / 25) * z * q))) /
      (1 - Real.exp (-(z * q)))) *
      (1 / (m + θ * q ^ (-α / 2) * (C_ε / z) ^ a) ^ b -
        1 / (m + θ * s ^ (α * ε / 2) * q ^ (α * (ε - 1) / 2) * (C_ε / z) ^ (a - ε / (2 / α))) ^ b)

/-- Definitional equation for `gThetaPrintedCapCorr`. -/
theorem gThetaPrintedCapCorr_def (θ α ε C_ε : ℝ) (n : ℤ) (m a : ℝ) (b : ℤ) (z : ℝ) :
    gThetaPrintedCapCorr θ α ε C_ε n m a b z = (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (C_ε * z ^ n),
      ∫ s in Set.Ioo (C_ε * z ^ n) 1,
        ((q * Real.exp (-(z * q * s)) * (1 - Real.exp (-(48 / 25) * z * q))) /
          (1 - Real.exp (-(z * q)))) * (1 / (m + θ * q ^ (-α / 2) * (C_ε / z) ^ a) ^ b -
            1 / (m + θ * s ^ (α * ε / 2) * q ^ (α * (ε - 1) / 2) *
              (C_ε / z) ^ (a - ε / (2 / α))) ^ b) := by rfl

/-- Printed maximum-power cellular average AoI expression omitting `lam_s / lam_d`. -/
def maxPowerAvgAoIPrinted (lam_d P_tx P_max θ α ε η : ℝ) (F : ℕ) : ℝ :=
  let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
  let δ := 2 / α
  (1 - (F : ℝ)) / 2 + (((F : ℝ) ^ 2 - 1) / 12) * η *
      ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 1 0 z +
          gThetaPrintedCapCorr θ α ε C_ε 1 1 (ε / δ) 1 z)) +
        (∫ z in Set.Ioi C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 1 (ε / δ) z +
          gThetaPrintedCapCorr θ α ε C_ε (-1) 1 0 1 z))) +
    ((F : ℝ) / η) *
      ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 0 0 z +
          gThetaPrintedCapCorr θ α ε C_ε 1 0 (ε / δ) (-1) z)) +
        (∫ z in Set.Ioi C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 0 (ε / δ) z +
          gThetaPrintedCapCorr θ α ε C_ε (-1) 1 0 (-1) z)))

/-- Definitional equation for `maxPowerAvgAoIPrinted`. -/
theorem maxPowerAvgAoIPrinted_def (lam_d P_tx P_max θ α ε η : ℝ) (F : ℕ) :
    maxPowerAvgAoIPrinted lam_d P_tx P_max θ α ε η F =
      let C_ε := maxPowerCapConst lam_d P_tx P_max α ε
      let δ := 2 / α
      (1 - (F : ℝ)) / 2 + (((F : ℝ) ^ 2 - 1) / 12) * η *
          ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 1 0 z +
              gThetaPrintedCapCorr θ α ε C_ε 1 1 (ε / δ) 1 z)) +
            (∫ z in Set.Ioi C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 1 (ε / δ) z +
              gThetaPrintedCapCorr θ α ε C_ε (-1) 1 0 1 z))) +
        ((F : ℝ) / η) *
          ((∫ z in Set.Ioc (0 : ℝ) C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 0 0 z +
              gThetaPrintedCapCorr θ α ε C_ε 1 0 (ε / δ) (-1) z)) +
            (∫ z in Set.Ioi C_ε, Real.exp (-z + gThetaPrintedUncapped θ α ε C_ε 0 (ε / δ) z +
              gThetaPrintedCapCorr θ α ε C_ε (-1) 1 0 (-1) z))) := by rfl

private lemma isPoissonRandomMeasure_cellularMarkedPoissonLaw (lam_s lam_d : ℝ) (hld : 0 < lam_d) :
    IsPoissonRandomMeasure (cellularMarkedIntensity lam_s lam_d hld).poissonLaw id
      (cellularMarkedIntensity lam_s lam_d hld) :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw _ hf

private lemma contention_lt_one_witness {lam_s : ℝ} (hls : lam_s ≤ 1 / 10) :
    (4 / 5) * (lam_s / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℕ)) *
      (1 - (1 / 2 : ℝ) / (1 : ℕ)) ^ ((2 : ℝ) / 4 - 1) < 1 := by
  have hω : omegaDelta 1 4 = Real.pi / 2 := by
    rw [omegaDelta_def, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.one_rpow, one_mul,
      show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, show 1 + (1 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at hrefl
    linear_combination (1 / 2 : ℝ) * hrefl
  have hpow : (1 - (1 / 2 : ℝ) / (1 : ℕ)) ^ ((2 : ℝ) / 4 - 1) = Real.sqrt 2 := by
    norm_num; rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv,
      inv_inv]
  rw [hω, hpow]; simp only [Nat.cast_one, div_one]
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi : Real.pi * Real.sqrt 2 < 8 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  linarith [mul_le_mul_of_nonneg_right hls (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg 2))]

private lemma witness_aoi_eval {lam_s : ℝ} (hls0 : 0 < lam_s) (hls : lam_s ≤ 1 / 10) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + (lam_s / 2) *
      gThetaMaxPower 1 4 (1 / 2) (maxPowerCapConst 1 1 1 4 (1 / 2)) (1 / 2) z)) (Set.Ioi 0) ∧
    ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
          (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
        ∂(cellularMarkedIntensity lam_s 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 =
      2 * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + (lam_s / 2) *
        gThetaMaxPower 1 4 (1 / 2) (maxPowerCapConst 1 1 1 4 (1 / 2)) (1 / 2) z) := by
  have hM := isPoissonRandomMeasure_cellularMarkedPoissonLaw lam_s 1 zero_lt_one
  have hlt := contention_lt_one_witness hls
  have hC : 0 < maxPowerCapConst 1 1 1 4 (1 / 2) :=
    maxPowerCapConst_pos zero_lt_one zero_lt_one zero_lt_one
  refine ⟨integrableOn_exp_neg_add_const_mul_gThetaMaxPower zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) hC (by norm_num) (by
      have heq : (lam_s / 2) * ((4 / 5) * (1 / 2 : ℝ) ^ (2 / (4 : ℝ) - 1) * omegaDelta 1 4) =
          (4 / 5) * (lam_s / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℕ)) *
            (1 - (1 / 2 : ℝ) / (1 : ℕ)) ^ ((2 : ℝ) / 4 - 1) := by
        simp only [Nat.cast_one]; norm_num; ring
      linarith), ?_⟩
  have havg := maxPower_cellular_avg_aoi (ε := 1 / 2) hls0 zero_lt_one hM zero_lt_one zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) hlt
  simp only [id_eq] at havg
  rw [havg, maxPowerAvgAoIFormula_def]; dsimp only
  simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, zero_add, add_zero, div_one,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Real.exp_add]; norm_num; ring

/-- Erratum counterexample on genuine Poisson cellular point processes: at `(lam_d, P_tx, P_max,
θ, α, ε, η, F) = (1, 1, 1, 1, 4, 1/2, 1/2, 1)`, both `lam_s = 1 / 20` and `lam_s = 1 / 10` lie in
the subcritical finite-AoI regime, the true cellular average AoI under `maxPowerTransmit` is
strictly smaller at `lam_s = 1 / 20` than at `lam_s = 1 / 10`, and hence at least one sensor
density strictly disagrees with the `lam_s`-independent `maxPowerAvgAoIPrinted`. -/
theorem maxPower_cellular_source_erratum_counterexample :
    IsPoissonRandomMeasure (cellularMarkedIntensity (1 / 20) 1 zero_lt_one).poissonLaw id
      (cellularMarkedIntensity (1 / 20) 1 zero_lt_one) ∧
    IsPoissonRandomMeasure (cellularMarkedIntensity (1 / 10) 1 zero_lt_one).poissonLaw id
      (cellularMarkedIntensity (1 / 10) 1 zero_lt_one) ∧
    ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
          (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
        ∂(cellularMarkedIntensity (1 / 20) 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 <
      ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
            (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
          ∂(cellularMarkedIntensity (1 / 10) 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 ∧
    ∃ lam_s ∈ ({(1 / 20 : ℝ), (1 / 10 : ℝ)} : Set ℝ),
      0 < lam_s ∧
      (4 / 5) * (lam_s / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℕ)) *
        (1 - (1 / 2 : ℝ) / (1 : ℕ)) ^ ((2 : ℝ) / 4 - 1) < 1 ∧
      ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
            (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
          ∂(cellularMarkedIntensity lam_s 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 ≠
        maxPowerAvgAoIPrinted 1 1 1 1 4 (1 / 2) (1 / 2) 1 := by
  have hw₁ := witness_aoi_eval (lam_s := 1 / 20) (by norm_num) (by norm_num)
  have hw₂ := witness_aoi_eval (lam_s := 1 / 10) (by norm_num) le_rfl
  have hC : 0 < maxPowerCapConst 1 1 1 4 (1 / 2) :=
    maxPowerCapConst_pos zero_lt_one zero_lt_one zero_lt_one
  have hstrict : ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
          (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
        ∂(cellularMarkedIntensity (1 / 20) 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 <
      ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
          (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
        ∂(cellularMarkedIntensity (1 / 10) 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 := by
    rw [hw₁.2, hw₂.2]
    have hpt : ∀ z ∈ Set.Ioi (0 : ℝ), 0 < Real.exp (-z + ((1 / 10 : ℝ) / 2) *
          gThetaMaxPower 1 4 (1 / 2) (maxPowerCapConst 1 1 1 4 (1 / 2)) (1 / 2) z) -
        Real.exp (-z + ((1 / 20 : ℝ) / 2) *
          gThetaMaxPower 1 4 (1 / 2) (maxPowerCapConst 1 1 1 4 (1 / 2)) (1 / 2) z) := fun z hz ↦ by
      have hg := gThetaMaxPower_pos (ε := 1 / 2) zero_lt_one (by norm_num : (2 : ℝ) < 4)
        hC (by norm_num : (0 : ℝ) < 1 / 2) hz.out
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hdiff_pos : 0 < ∫ z in Set.Ioi (0 : ℝ),
        (Real.exp (-z + ((1 / 10 : ℝ) / 2) *
            gThetaMaxPower 1 4 (1 / 2) (maxPowerCapConst 1 1 1 4 (1 / 2)) (1 / 2) z) -
          Real.exp (-z + ((1 / 20 : ℝ) / 2) *
            gThetaMaxPower 1 4 (1 / 2) (maxPowerCapConst 1 1 1 4 (1 / 2)) (1 / 2) z)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ (hpt z hz).le))
        (hw₂.1.sub hw₁.1), Set.inter_eq_right.mpr fun z hz ↦ (hpt z hz).ne', Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    rw [integral_sub hw₂.1 hw₁.1] at hdiff_pos; linarith
  refine ⟨isPoissonRandomMeasure_cellularMarkedPoissonLaw (1 / 20) 1 zero_lt_one,
    isPoissonRandomMeasure_cellularMarkedPoissonLaw (1 / 10) 1 zero_lt_one, hstrict, ?_⟩
  by_cases heq : ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
        (maxPowerCellularMuOfMeasure 1 (1 / 2) 1 1 r 4 (1 / 2) 1 ω)
      ∂(cellularMarkedIntensity (1 / 20) 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 =
    maxPowerAvgAoIPrinted 1 1 1 1 4 (1 / 2) (1 / 2) 1
  · exact ⟨1 / 10, Or.inr rfl, by norm_num, contention_lt_one_witness le_rfl,
      fun h₂ ↦ hstrict.ne (heq.trans h₂.symm)⟩
  · exact ⟨1 / 20, Or.inl rfl, by norm_num, contention_lt_one_witness (by norm_num), heq⟩

end Papers.arxiv_2303_03895
