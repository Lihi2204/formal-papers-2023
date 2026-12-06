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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2303_03895.ConditionalAoI
public import Papers.arxiv_2303_03895.PoissonCellularApprox
public import Papers.arxiv_2303_03895.PoissonCellularAvg
public import Papers.arxiv_2303_03895.PoissonCellularKernel
public import Papers.arxiv_2303_03895.RayleighSIR
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Special Cases of Average Age of Information in Poisson Cellular Networks

Protocol and power-control specializations of the average Age of Information (AoI) in uplink
Poisson cellular networks under Frame Slotted ALOHA (FSA), proved under standard Lean axioms.

## Main declarations

- `cellularSAAvgAoIFormula`, `cellularAvgAoIFormula_one`, `cellular_sa_avg_aoi`: Slotted ALOHA
  (`F = 1`) cellular average AoI formula and PPP specialization.
- `cellularQ2`, `cellular_avg_aoi_eq_sa_add_Q2`, `cellularQ2_two_neg_iff`, `cellularQ2_two_neg`:
  effective-update-rate (`β = η / F`) decomposition and `F = 2` negativity criterion.
- `gTheta_zero_eps`, `cellular_voronoi_no_power_control_avg_aoi_lt_one`,
  `cellular_voronoi_no_power_control_inv_mu_eq_top`,
  `cellular_voronoi_vs_nearestBS_no_power_control_discrepancy`: no-power-control (`ε = 0`)
  evaluation and comparison between Voronoi and nearest-base-station cellular models.
- `fullInvIntegral`, `fullInvIntegral_pos`, `gTheta_one_eps`, `cellular_full_inv_avg_aoi`,
  `cellularFullInvPrinted`, `cellular_full_inv_source_erratum_counterexample`: full-path-inversion
  (`ε = 1`) cellular average AoI and source-erratum counterexamples.

## Source correspondence & Formalization Notes

- Section V-B.1 Eq. (30) (`FSA_final_1.tex` lines 972–978), Section V-B.2 Eq. (31)–(32)
  (`FSA_final_1.tex` lines 985–997), and full-path-inversion (`ε = 1`) Section V-B.4 Eq. (34)
  (`FSA_final_1.tex` lines 1029–1033) of `arXiv:2303.03895v1`.
- Specializing Theorem 5 (`FSA_final_1.tex` lines 932–946) at `ε = 0` retains the Voronoi factor
  `4 / 5` from `gTheta`, whereas Section V-B.3 Eq. (33) (`FSA_final_1.tex` lines 1007–1021) omits
  `4 / 5` (matching `PoissonCellularApprox.lean`); compared in
  `cellular_voronoi_vs_nearestBS_no_power_control_discrepancy`.
- In the printed `ε = 1` display Eq. (34) (`FSA_final_1.tex` lines 1030–1032), the denominators
  write `s ^ δ / θ` instead of `1 / (θ * s ^ (α / 2))` (causing divergence to `⊤`) and the first
  exponential carries `+ (4 / 5)` instead of `- (4 / 5)`; repaired in `cellular_full_inv_avg_aoi`
  and refuted in `cellular_full_inv_source_erratum_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Slotted ALOHA (`F = 1`) Specialization -/

/-- Analytical formula for the average AoI over the typical link in a Poisson cellular network
under the Slotted ALOHA (`F = 1`) update protocol at update rate `β`. -/
def cellularSAAvgAoIFormula (lam_s lam_d θ α ε β : ℝ) : ℝ :=
  (1 / β) * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + (lam_s / lam_d) * β * gTheta θ α ε (1 - β) z)

/-- Defining equation for `cellularSAAvgAoIFormula`. -/
theorem cellularSAAvgAoIFormula_def (lam_s lam_d θ α ε β : ℝ) :
    cellularSAAvgAoIFormula lam_s lam_d θ α ε β = (1 / β) * ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z + (lam_s / lam_d) * β * gTheta θ α ε (1 - β) z) := by rfl

/-- At unit frame size `F = 1`, `cellularAvgAoIFormula` reduces unconditionally to
`cellularSAAvgAoIFormula`. -/
theorem cellularAvgAoIFormula_one (lam_s lam_d θ α ε η : ℝ) :
    cellularAvgAoIFormula lam_s lam_d θ α ε η 1 = cellularSAAvgAoIFormula lam_s lam_d θ α ε η := by
  rw [cellularAvgAoIFormula_def, cellularSAAvgAoIFormula_def]
  simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, zero_add, div_one, add_zero]
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Real.exp_add]; ring

/-- Average AoI over the typical link in a Poisson cellular network under Slotted ALOHA (`F = 1`),
identifying both `E[(η * μ₀^Φ)⁻¹]` and `E[conditionalAvgAoI 1 η (μ₀^Φ)]` with
`cellularSAAvgAoIFormula`. -/
theorem cellular_sa_avg_aoi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∫ r, (∫ ω, (η * cellularMuOfMeasure 1 η r α ε θ (M ω))⁻¹ ∂P) ∂voronoiSensorMeasure lam_d =
        cellularSAAvgAoIFormula lam_s lam_d θ α ε η ∧
      ∫ r, (∫ ω, conditionalAvgAoI 1 η (cellularMuOfMeasure 1 η r α ε θ (M ω)) ∂P)
          ∂voronoiSensorMeasure lam_d = cellularSAAvgAoIFormula lam_s lam_d θ α ε η := by
  have hcond : ∫ r, (∫ ω, conditionalAvgAoI 1 η (cellularMuOfMeasure 1 η r α ε θ (M ω)) ∂P)
      ∂voronoiSensorMeasure lam_d = cellularSAAvgAoIFormula lam_s lam_d θ α ε η := by
    rw [cellular_avg_aoi hlams hld hM hθ hα hε0 hε1 le_rfl hη0 (by simpa using hη1),
      cellularAvgAoIFormula_one]
  exact ⟨by simpa only [← one_div, ← conditionalAvgAoI_one] using hcond, hcond⟩

/-! ### Section 2: Effective Update Rate `β = η / F` and `Q₂` Decomposition -/

/-- Frame-size correction term `Q₂` relating the Poisson cellular FSA average AoI at frame size
`F` and update probability `η` to Slotted ALOHA at effective update rate `β = η / F`. -/
def cellularQ2 (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  (((F : ℝ) ^ 2 - 1) / 12) * (η / (F : ℝ)) *
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z)) + (1 - (F : ℝ)) / 2

/-- Defining equation for `cellularQ2`. -/
theorem cellularQ2_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularQ2 lam_s lam_d θ α ε η F = (((F : ℝ) ^ 2 - 1) / 12) * (η / (F : ℝ)) *
        (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z)) +
      (1 - (F : ℝ)) / 2 := by rfl

/-- Exact decomposition of the Poisson cellular FSA average AoI formula into the Slotted ALOHA
average AoI at effective update rate `β = η / F` plus `cellularQ2`. -/
theorem cellular_avg_aoi_eq_sa_add_Q2
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    cellularAvgAoIFormula lam_s lam_d θ α ε η F =
      cellularSAAvgAoIFormula lam_s lam_d θ α ε (η / (F : ℝ)) +
        cellularQ2 lam_s lam_d θ α ε η F := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / 12) * (η / (F : ℝ))
  let b : ℝ := 1 / (η / (F : ℝ))
  have hint1 : IntegrableOn (fun z : ℝ ↦
      a * Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_add_const_mul_gTheta
      (-(lam_s / lam_d * (η / (F : ℝ)))) hθ hα hε0 hε1 zero_lt_one).const_mul a)
      (fun _ _ ↦ by congr 2; ring) measurableSet_Ioi
  have hint2 : IntegrableOn (fun z : ℝ ↦ b * Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
      gTheta θ α ε (1 - η / (F : ℝ)) z)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_add_const_mul_gTheta
      (lam_s / lam_d * (η / (F : ℝ))) hθ hα hε0 hε1 h1β).const_mul b
  rw [cellularAvgAoIFormula_def, cellularSAAvgAoIFormula_def, cellularQ2_def,
    setIntegral_congr_fun measurableSet_Ioi (g := fun z ↦
      a * Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) +
        b * Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z))
      fun z _ ↦ by
        dsimp only [a, b]
        have ha : (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η =
            (((F : ℝ) ^ 2 - 1) / 12) * (η / (F : ℝ)) := by field_simp [hFpos.ne']
        have hb : (F : ℝ) / η = 1 / (η / (F : ℝ)) := by field_simp [hFpos.ne', hη0.ne']
        rw [ha, hb, sub_eq_add_neg (-z), Real.exp_add (-z), Real.exp_add (-z)]; ring,
    integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  dsimp only [a, b]; ring

/-- Exact equivalence for negativity of `cellularQ2` at frame size `F = 2` when `0 < lam_d` and
`0 < η`. -/
theorem cellularQ2_two_neg_iff {lam_s lam_d θ α ε η : ℝ} (hld : 0 < lam_d) (hη0 : 0 < η) :
    cellularQ2 lam_s lam_d θ α ε η 2 < 0 ↔
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z - (lam_s / (2 * lam_d)) * η * gTheta θ α ε 1 z)) < 4 / η := by
  rw [cellularQ2_def]; push_cast
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun z ↦ Real.exp (-z - (lam_s / (2 * lam_d)) * η * gTheta θ α ε 1 z))
    fun z _ ↦ by
      congr 1
      rw [show (lam_s / lam_d) * (η / 2) = (lam_s / (2 * lam_d)) * η by field_simp [hld.ne']]]
  set I : ℝ := ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-z - (lam_s / (2 * lam_d)) * η * gTheta θ α ε 1 z)
  rw [show ((2 : ℝ) ^ 2 - 1) / 12 * (η / 2) * I + (1 - 2) / 2 = (η / 8) * I - 1 / 2 by ring]
  have hη8 : 0 < η / 8 := by positivity
  refine ⟨fun hlt ↦ ((lt_div_iff₀ hη8).mpr (show I * (η / 8) < 1 / 2 by linarith)).trans_eq
    (by field_simp [hη0.ne']; norm_num), fun hlt ↦ ?_⟩
  have h1 : I * (η / 8) < (4 / η) * (η / 8) := mul_lt_mul_of_pos_right hlt hη8
  have h2 : (4 / η) * (η / 8) = 1 / 2 := by field_simp [hη0.ne']; norm_num
  linarith

/-- Unconditional negativity of `cellularQ2` at frame size `F = 2` whenever `0 ≤ lam_s`,
`0 < lam_d`, `0 < θ`, `2 < α`, `0 ≤ ε`, and `0 < η < 4`. -/
theorem cellularQ2_two_neg {lam_s lam_d θ α ε η : ℝ}
    (hlams : 0 ≤ lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hη0 : 0 < η) (hη4 : η < 4) :
    cellularQ2 lam_s lam_d θ α ε η 2 < 0 := by
  rw [cellularQ2_two_neg_iff hld hη0]
  have hle_ae : ∀ᵐ z ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Real.exp (-z - (lam_s / (2 * lam_d)) * η * gTheta θ α ε 1 z) ≤ Real.exp (-z) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ by
      have hc : 0 ≤ (lam_s / (2 * lam_d)) * η * gTheta θ α ε 1 z :=
        mul_nonneg (mul_nonneg (div_nonneg hlams (mul_pos two_pos hld).le) hη0.le)
          (gTheta_nonneg hθ hα hε0 zero_lt_one hz)
      exact Real.exp_le_exp.mpr (by linarith))
  have hint : IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z - (lam_s / (2 * lam_d)) * η * gTheta θ α ε 1 z)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) (hle_ae.mono fun _ hz ↦ by
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  exact (integral_mono_ae hint (integrableOn_exp_neg_Ioi 0) hle_ae).trans_lt
    (integral_exp_neg_Ioi_zero.trans_lt ((one_lt_div hη0).mpr hη4))

/-! ### Section 3: No Power Control (`ε = 0`) and Nearest-Base-Station Comparison -/

private lemma setIntegral_Ioo_exp_neg_mul {a b c : ℝ} (hab : a ≤ b) (hc : c ≠ 0) :
    ∫ s in Set.Ioo a b, Real.exp (-(c * s)) =
      (Real.exp (-(c * a)) - Real.exp (-(c * b))) / c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-(c * t)) / c) (Real.exp (-(c * s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(c * t)) (-(c * 1)) s :=
      HasDerivAt.neg ((hasDerivAt_id s).const_mul c)
    exact ((hlin.exp.neg).div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(c * t))).intervalIntegrable a b)]
  ring

private lemma rpow_delta_image_Ioi {δ : ℝ} (hδ : 0 < δ) :
    (fun u : ℝ ↦ u ^ δ) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext q
  refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ Real.rpow_pos_of_pos hu δ,
    fun hq ↦ ⟨q ^ δ⁻¹, Real.rpow_pos_of_pos hq δ⁻¹, ?_⟩⟩
  dsimp only; rw [← Real.rpow_mul hq.out.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]

private lemma rpow_delta_injOn_Ioi {δ : ℝ} (hδ : 0 < δ) :
    Set.InjOn (fun u : ℝ ↦ u ^ δ) (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
  have h := congrArg (fun q : ℝ ↦ q ^ δ⁻¹) heq
  dsimp only at h
  rwa [← Real.rpow_mul hu₁.out.le, ← Real.rpow_mul hu₂.out.le,
    mul_inv_cancel₀ hδ.ne', Real.rpow_one, Real.rpow_one] at h

/-- Closed-form evaluation of `gTheta θ α 0 m z` in the no-power-control (`ε = 0`) regime,
showing linear growth in `z` with the Voronoi factor `4 / 5`. -/
theorem gTheta_zero_eps {θ α m z : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) (hz : 0 < z) :
    gTheta θ α 0 m z = (4 / 5) * m ^ (2 / α - 1) * omegaDelta θ α * z := by
  have hα0 : 0 < α := by linarith
  let δ : ℝ := 2 / α
  have hδ0 : 0 < δ := div_pos zero_lt_two hα0
  have hδ1 : δ < 1 := (div_lt_one hα0).mpr hα
  rw [gTheta_def, setIntegral_congr_fun measurableSet_Ioi
    (g := fun q ↦ (1 / z) * (θ / (q ^ (α / 2) + m * θ))) fun q hq ↦ by
      have hq0 : 0 < q := hq
      have hzq : 0 < z * q := mul_pos hz hq0
      have hden1 : 0 < 1 - Real.exp (-(z * q)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hden2 : 0 < m + q ^ (α / 2) / θ :=
        add_pos_of_pos_of_nonneg hm (div_nonneg (Real.rpow_nonneg hq0.le _) hθ.le)
      have hden2' : 0 < q ^ (α / 2) + m * θ :=
        add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hq0 _) (mul_pos hm hθ).le
      rw [setIntegral_congr_fun measurableSet_Ioo
        (g := fun s ↦ (q / ((m + q ^ (α / 2) / θ) * (1 - Real.exp (-(z * q))))) *
          Real.exp (-((z * q) * s)))
        (fun _ _ ↦ by rw [sub_zero, mul_one, mul_zero, zero_div, Real.rpow_zero, mul_one]; ring),
        integral_const_mul, setIntegral_Ioo_exp_neg_mul zero_le_one hzq.ne',
        mul_zero, neg_zero, Real.exp_zero, mul_one]
      set E : ℝ := Real.exp (-(z * q))
      have h1E : 1 - E ≠ 0 := hden1.ne'
      field_simp [hz.ne', hq0.ne', hθ.ne', h1E, hden2.ne', hden2'.ne']; ring,
    integral_const_mul, ← rpow_delta_image_Ioi hδ0,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.out.ne')).hasDerivWithinAt)
      (rpow_delta_injOn_Ioi hδ0),
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun u ↦ (θ * δ) * (u ^ (δ - 1) / (u + m * θ))) fun u hu ↦ by
        have hu0 : 0 < u := hu
        have hpow : (u ^ δ) ^ (α / 2) = u := by
          rw [← Real.rpow_mul hu0.le, show δ * (α / 2) = 1 by dsimp [δ]; field_simp [hα0.ne'],
            Real.rpow_one]
        rw [smul_eq_mul, abs_of_pos (mul_pos hδ0 (Real.rpow_pos_of_pos hu0 _)), hpow]; ring,
    integral_const_mul, integral_rpow_div_add_gamma hδ0 hδ1 (mul_pos hm hθ),
    Real.mul_rpow hm.le hθ.le, omegaDelta_def]
  have hθ_pow : θ * θ ^ (δ - 1) = θ ^ δ := by
    rw [← Real.rpow_one_add' hθ.le (by linarith)]; congr 1; ring
  have hgam : δ * Real.Gamma δ = Real.Gamma (1 + δ) := by
    rw [add_comm 1 δ, Real.Gamma_add_one hδ0.ne']
  dsimp only [δ] at hθ_pow hgam ⊢
  calc (4 / 5) * z ^ 2 * (1 / z * (θ * (2 / α) *
        (m ^ (2 / α - 1) * θ ^ (2 / α - 1) * (Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α)))))
      = ((4 / 5) * z ^ 2 * (1 / z)) * m ^ (2 / α - 1) * (θ * θ ^ (2 / α - 1)) *
          Real.Gamma (1 - 2 / α) * ((2 / α) * Real.Gamma (2 / α)) := by ring
    _ = (4 / 5) * m ^ (2 / α - 1) *
          (θ ^ (2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α)) * z := by
        rw [hθ_pow, hgam, show (4 / 5) * z ^ 2 * (1 / z) = (4 / 5) * z by field_simp [hz.ne']]
        ring

private lemma integral_Ioi_linear_exp_combo_local {a b c : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) :
    ∫ z in Set.Ioi (0 : ℝ), a * f z + b * g z + c * Real.exp (-z) =
      a * (∫ z in Set.Ioi (0 : ℝ), f z) + b * (∫ z in Set.Ioi (0 : ℝ), g z) + c := by
  rw [integral_add (f := fun z ↦ a * f z + b * g z) (g := fun z ↦ c * Real.exp (-z))
      ((hf.const_mul a).add (hg.const_mul b)) ((integrableOn_exp_neg_Ioi 0).const_mul c),
    integral_add (f := fun z ↦ a * f z) (g := fun z ↦ b * g z) (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_neg_Ioi_zero, mul_one]

private lemma voronoi_sqrt_pos_sq {lam_d z : ℝ} (hld : 0 < lam_d) (hz : 0 < z) :
    0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) ∧
      (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z :=
  ⟨Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)),
    by rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']⟩

/-- Exact no-power-control (`ε = 0`) average AoI over the typical link in the Voronoi cellular
model (`voronoiSensorMeasure` and `cellularMarkedIntensity`) when the `4 / 5`-weighted spatial
contention factor is strictly below `1`. -/
theorem cellular_voronoi_no_power_control_avg_aoi_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hlt : (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1) < 1) :
    ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α 0 θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d =
      ((F : ℝ) / η) /
          (1 - (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
            (1 - η / (F : ℝ)) ^ (2 / α - 1)) +
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) /
          (1 + (4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α) +
        (1 - (F : ℝ)) / 2 := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  let c₁ : ℝ := (4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α
  let c₂ : ℝ := (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
    (1 - η / (F : ℝ)) ^ (2 / α - 1)
  have hc₁ : 0 < c₁ := mul_pos
    (mul_pos (mul_pos (by norm_num) (div_pos hlams hld)) (div_pos hη0 hFpos))
    (omegaDelta_pos hθ hα)
  rw [integral_voronoiSensorMeasure_eq_exp_integral hld,
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun z ↦ (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) * Real.exp (-z + (-c₁) * z) +
        ((F : ℝ) / η) * Real.exp (-z + c₂ * z) + ((1 - (F : ℝ)) / 2) * Real.exp (-z))
      fun z hz ↦ by
        obtain ⟨hr0, hz_eq⟩ := voronoi_sqrt_pos_sq hld hz
        rw [cellular_cond_avg_aoi_given_r hlams hld hM hθ hα le_rfl hF hη0 hηF hr0, hz_eq,
          gTheta_zero_eps hθ hα zero_lt_one hz, gTheta_zero_eps hθ hα h1β hz,
          Real.one_rpow, mul_one]
        have h1 : Real.exp (-z) *
            Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * ((4 / 5) * omegaDelta θ α * z)) =
            Real.exp (-z + (-c₁) * z) := by rw [← Real.exp_add]; congr 1; dsimp only [c₁]; ring
        have h2 : Real.exp (-z) * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
            ((4 / 5) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * omegaDelta θ α * z)) =
            Real.exp (-z + c₂ * z) := by rw [← Real.exp_add]; congr 1; dsimp only [c₂]; ring
        linear_combination (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) * h1 + ((F : ℝ) / η) * h2,
    integral_Ioi_linear_exp_combo_local (integrableOn_exp_neg_add_mul (by linarith))
      (integrableOn_exp_neg_add_mul hlt),
    integral_exp_neg_add_mul_eq_inv (by linarith), integral_exp_neg_add_mul_eq_inv hlt,
    show 1 - (-c₁) = 1 + c₁ by ring, ← div_eq_mul_inv, ← div_eq_mul_inv]
  dsimp only [c₁, c₂]; ring

/-- Divergence of the unconditional expected inverse transmission success probability in the
Voronoi cellular no-power-control (`ε = 0`) regime when the `4 / 5`-weighted spatial contention
factor is at least `1`. -/
theorem cellular_voronoi_no_power_control_inv_mu_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hge : 1 ≤ (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1)) :
    ∫⁻ r, (∫⁻ ω, ENNReal.ofReal (cellularMuOfMeasure F η r α 0 θ (M ω))⁻¹ ∂P)
        ∂voronoiSensorMeasure lam_d = ⊤ := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  let c₂ : ℝ := (4 / 5) * (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
    (1 - η / (F : ℝ)) ^ (2 / α - 1)
  rw [lintegral_voronoiSensorMeasure_eq_exp_lintegral hld,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun z ↦ ENNReal.ofReal (Real.exp (-z + c₂ * z)))
      fun z hz ↦ by
        obtain ⟨hr0, hz_eq⟩ := voronoi_sqrt_pos_sq hld hz
        have hint := integrable_cellular_inv_mu_given_r hlams hld hM hθ hα le_rfl hF hη0 hηF hr0
        have hnn : 0 ≤ᵐ[P] fun ω ↦
            (cellularMuOfMeasure F η (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α 0 θ (M ω))⁻¹ :=
          Eventually.of_forall fun _ ↦ by dsimp only; rw [cellularMuOfMeasure_def]; positivity
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
          cellular_mean_inv_mu_given_r hlams hld hM hθ hα le_rfl hF hη0 hηF hr0, hz_eq,
          gTheta_zero_eps hθ hα h1β hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; dsimp only [c₂]; ring]
  refine top_unique ?_
  have hvol : ∫⁻ _ : ℝ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) = ⊤ := by
    rw [setLIntegral_one, Real.volume_Ioi]
  exact hvol ▸ setLIntegral_mono' measurableSet_Ioi fun z hz ↦ by
    have hz0 : 0 < z := hz
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by dsimp only [c₂] at *; nlinarith))

private lemma isPoissonRandomMeasure_poissonLaw_local
    (Λ : Measure (Plane × ℝ)) [SigmaFinite Λ] :
    TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw _ hf

private lemma omegaDelta_one_four_eq : omegaDelta 1 4 = Real.pi / 2 := by
  rw [omegaDelta_def, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.one_rpow, one_mul,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, show 1 + (1 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at hrefl
  linear_combination (1 / 2 : ℝ) * hrefl

/-- Explicit genuine-carrier comparison at `(lam_s, lam_d, θ, α, η, F) = (1 / 4, 1, 1, 4, 1 / 2, 1)`
showing that the `ε = 0` Voronoi cellular average AoI carries the factor `4 / 5` and is strictly
smaller than the `4 / 5`-free nearest-base-station marked-PPP formula. -/
theorem cellular_voronoi_vs_nearestBS_no_power_control_discrepancy :
    TauCeti.Probability.IsPoissonRandomMeasure
      (cellularMarkedIntensity (1 / 4) 1 zero_lt_one).poissonLaw id
      (cellularMarkedIntensity (1 / 4) 1 zero_lt_one) ∧
    TauCeti.Probability.IsPoissonRandomMeasure
      (indepMarkedIntensity (1 / 4) 1).poissonLaw id (indepMarkedIntensity (1 / 4) 1) ∧
    ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2) (cellularMuOfMeasure 1 (1 / 2) r 4 0 1 ω)
        ∂(indepMarkedIntensity (1 / 4) 1).poissonLaw) ∂nearestBSMeasure 1 =
      ((1 : ℝ) / (1 / 2)) /
          (1 - ((1 / 4 : ℝ) / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℝ)) *
            (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1)) +
        (((1 : ℝ) ^ 2 - 1) / (12 * (1 : ℝ)) * (1 / 2)) /
          (1 + ((1 / 4 : ℝ) / 1) * ((1 / 2 : ℝ) / (1 : ℝ)) * omegaDelta 1 4) +
        (1 - (1 : ℝ)) / 2 ∧
    ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2) (cellularMuOfMeasure 1 (1 / 2) r 4 0 1 ω)
        ∂(cellularMarkedIntensity (1 / 4) 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 <
      ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2) (cellularMuOfMeasure 1 (1 / 2) r 4 0 1 ω)
          ∂(indepMarkedIntensity (1 / 4) 1).poissonLaw) ∂nearestBSMeasure 1 := by
  have hMv :=
    isPoissonRandomMeasure_poissonLaw_local (cellularMarkedIntensity (1 / 4) 1 zero_lt_one)
  have hMi := isPoissonRandomMeasure_poissonLaw_local (indepMarkedIntensity (1 / 4) 1)
  have hsqrt2 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]
  have hsqrt2_lt : Real.sqrt 2 < 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_lt_one : ((1 / 4 : ℝ) / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℝ)) *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) < 1 := by
    rw [omegaDelta_one_four_eq]; norm_num; rw [hsqrt2]; nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hc_pos : 0 < ((1 / 4 : ℝ) / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℝ)) *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (omegaDelta_pos zero_lt_one (by norm_num)))
      (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hc_vor : (4 / 5) * ((1 / 4 : ℝ) / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℝ)) *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) < 1 := by linarith
  have h_indep := cellular_no_power_control_avg_aoi_lt_one (θ := 1) (α := 4) (η := 1 / 2) (F := 1)
    hMi (by norm_num) zero_lt_one zero_lt_one (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one] using hc_lt_one)
  have h_vor := cellular_voronoi_no_power_control_avg_aoi_lt_one
    (θ := 1) (α := 4) (η := 1 / 2) (F := 1) (by norm_num) zero_lt_one hMv zero_lt_one
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by simpa only [Nat.cast_one] using hc_vor)
  simp only [id_eq] at h_indep h_vor
  refine ⟨hMv, hMi, by simpa only [Nat.cast_one] using h_indep, ?_⟩
  rw [h_vor, h_indep]; simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, add_zero]
  set c : ℝ := ((1 / 4 : ℝ) / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℝ)) *
    (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1)
  rw [show (4 / 5 : ℝ) * ((1 / 4 : ℝ) / 1) * omegaDelta 1 4 * ((1 / 2 : ℝ) / (1 : ℝ)) *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) = (4 / 5) * c by dsimp only [c]; ring]
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

/-! ### Section 4: Full Path Inversion (`ε = 1`) and Source-Erratum Counterexamples -/

/-- Dimensionless double integral appearing in the repaired full-path-inversion (`ε = 1`)
cellular average AoI formula, with `1 / (θ * s ^ (α / 2))` in the denominator. -/
def fullInvIntegral (θ α m : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
    (y * Real.exp (-(y * s))) / ((m + 1 / (θ * s ^ (α / 2))) * (1 - Real.exp (-y)))

/-- Defining equation for `fullInvIntegral`. -/
theorem fullInvIntegral_def (θ α m : ℝ) :
    fullInvIntegral θ α m = ∫ y in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
      (y * Real.exp (-(y * s))) / ((m + 1 / (θ * s ^ (α / 2))) * (1 - Real.exp (-y))) := by rfl

private lemma fullInvIntegral_ge_inv {θ α m : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) :
    1 / (m + 1 / (θ * (1 / 2 : ℝ) ^ (α / 2))) ≤ fullInvIntegral θ α m := by
  have hα0 : 0 < α := by linarith
  let M : ℝ := m + 1 / (θ * (1 / 2 : ℝ) ^ (α / 2))
  have hM : 0 < M :=
    add_pos hm (div_pos one_pos (mul_pos hθ (Real.rpow_pos_of_pos (by norm_num) _)))
  let F : ℝ × ℝ → ℝ := fun p ↦
    (p.1 * Real.exp (-(p.1 * p.2))) / ((m + 1 / (θ * p.2 ^ (α / 2))) * (1 - Real.exp (-p.1)))
  let G : ℝ × ℝ → ℝ := fun p ↦ (p.1 * Real.exp (-(p.1 * p.2))) / (M * (1 - Real.exp (-p.1)))
  have hF_int : IntegrableOn F (Set.Ioi 0 ×ˢ Set.Ioo 0 1) :=
    (integrableOn_gTheta_integrand hθ hα zero_le_one hm zero_lt_one).congr_fun
      (fun _ _ ↦ by simp only [F, one_mul, mul_one, sub_self, mul_zero, zero_div, Real.rpow_zero])
      (measurableSet_Ioi.prod measurableSet_Ioo)
  have hF_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)] F :=
    (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Eventually.of_forall fun p hp ↦ div_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _))
        (mul_nonneg (add_pos_of_pos_of_nonneg hm
          (div_nonneg zero_le_one (mul_nonneg hθ.le (Real.rpow_nonneg hp.2.1.le _)))).le
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hp.1.out]))).le))
  have hsub_set : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1 ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1 :=
    Set.prod_mono Subset.rfl (Set.Ioo_subset_Ioo_left (by norm_num))
  have hF_sub : IntegrableOn F (Set.Ioi 0 ×ˢ Set.Ioo (1 / 2) 1) := hF_int.mono_set hsub_set
  have hGF_le : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1, 0 ≤ G p ∧ G p ≤ F p := by
    intro p hp
    have hy0 : 0 < p.1 := hp.1
    have hs_half : (1 / 2 : ℝ) < p.2 := hp.2.1
    have hden1 : 0 < 1 - Real.exp (-p.1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hinv_le : 1 / (θ * p.2 ^ (α / 2)) ≤ 1 / (θ * (1 / 2 : ℝ) ^ (α / 2)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hθ (Real.rpow_pos_of_pos (by norm_num) _))
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) hs_half.le (by positivity)) hθ.le)
    have hnum_nn : 0 ≤ p.1 * Real.exp (-(p.1 * p.2)) := mul_nonneg hy0.le (Real.exp_nonneg _)
    exact ⟨div_nonneg hnum_nn (mul_pos hM hden1).le, div_le_div_of_nonneg_left hnum_nn
      (mul_pos (add_pos hm (div_pos one_pos (mul_pos hθ (Real.rpow_pos_of_pos (by linarith) _))))
        hden1) (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hden1.le)⟩
  have hG_int : IntegrableOn G (Set.Ioi 0 ×ˢ Set.Ioo (1 / 2) 1) :=
    hF_sub.mono' (by dsimp only [G]; fun_prop : Measurable G).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr (Eventually.of_forall
        fun p hp ↦ by rw [Real.norm_of_nonneg (hGF_le p hp).1]; exact (hGF_le p hp).2))
  have hG_prod : Integrable G
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hy_eval : ∀ y ∈ Set.Ioi (0 : ℝ),
      (1 / (2 * M)) * Real.exp (-(1 / 2 : ℝ) * y) ≤ ∫ s in Set.Ioo (1 / 2 : ℝ) 1, G (y, s) := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [setIntegral_congr_fun measurableSet_Ioo
      (g := fun s ↦ (y / (M * (1 - Real.exp (-y)))) * Real.exp (-(y * s)))
      (fun _ _ ↦ by dsimp only [G]; ring), integral_const_mul,
      setIntegral_Ioo_exp_neg_mul (by norm_num) hy0.ne', mul_one]
    set u : ℝ := Real.exp (-(1 / 2 : ℝ) * y)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [show Real.exp (-(y * (1 / 2))) = u by dsimp only [u]; congr 1; ring,
      show Real.exp (-y) = u * u by dsimp only [u]; rw [← Real.exp_add]; congr 1; ring]
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu_lt1).ne'
    have h1pu : 0 < 1 + u := by linarith
    rw [show (y / (M * (1 - u * u))) * ((u - u * u) / y) = u / (M * (1 + u)) by
      rw [show 1 - u * u = (1 - u) * (1 + u) by ring, show u - u * u = u * (1 - u) by ring]
      field_simp [hy0.ne', hM.ne', h1u, h1pu.ne'], show (1 / (2 * M)) * u = u / (M * 2) by ring]
    exact div_le_div_of_nonneg_left hu_pos.le (mul_pos hM h1pu)
      (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  calc 1 / M
      = ∫ y in Set.Ioi (0 : ℝ), (1 / (2 * M)) * Real.exp (-(1 / 2 : ℝ) * y) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0,
          mul_zero, Real.exp_zero]; field_simp [hM.ne']
    _ ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1, G p :=
        (setIntegral_mono_on
          ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul (1 / (2 * M)))
          hG_prod.integral_prod_left measurableSet_Ioi hy_eval).trans_eq (by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
              ← setIntegral_prod _ hG_int, Measure.prod_restrict, ← Measure.volume_eq_prod])
    _ ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1, F p :=
        setIntegral_mono_on hG_int hF_sub (measurableSet_Ioi.prod measurableSet_Ioo)
          fun p hp ↦ (hGF_le p hp).2
    _ ≤ fullInvIntegral θ α m :=
        (setIntegral_mono_set hF_int hF_nn hsub_set.eventuallySubset).trans_eq (by
          rw [fullInvIntegral_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
            ← setIntegral_prod _ hF_int, Measure.prod_restrict, ← Measure.volume_eq_prod])

/-- Strict positivity of `fullInvIntegral θ α m` for `0 < θ`, `2 < α`, and `0 < m`. -/
theorem fullInvIntegral_pos {θ α m : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) :
    0 < fullInvIntegral θ α m :=
  (div_pos one_pos (add_pos hm (div_pos one_pos
    (mul_pos hθ (Real.rpow_pos_of_pos (by norm_num) _))))).trans_le
    (fullInvIntegral_ge_inv hθ hα hm)

/-- In the full-path-inversion (`ε = 1`) regime, `gTheta θ α 1 m z` is independent of `z > 0`
and equals `(4 / 5) * fullInvIntegral θ α m`. -/
theorem gTheta_one_eps {θ α m z : ℝ} (hz : 0 < z) :
    gTheta θ α 1 m z = (4 / 5) * fullInvIntegral θ α m := by
  rw [gTheta_def, fullInvIntegral_def]
  have himg : (fun y : ℝ ↦ y / z) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext q
    refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ div_pos hy.out hz, fun hq ↦ ⟨z * q, mul_pos hz hq.out, ?_⟩⟩
    field_simp [hz.ne']
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t / z) (1 / z) (Set.Ioi 0) y :=
    fun y _ ↦ by simpa using ((hasDerivAt_id y).div_const z).hasDerivWithinAt
  have hinj : Set.InjOn (fun y : ℝ ↦ y / z) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ by field_simp [hz.ne'] at h; exact h
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun q : ℝ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, (q * Real.exp (-(z * q * s))) /
      ((m + q ^ (α * (1 - 1) / 2) / (θ * s ^ (α * 1 / 2))) * (1 - Real.exp (-(z * q)))))
  rw [himg] at hsub
  rw [hsub, setIntegral_congr_fun measurableSet_Ioi
    (g := fun y ↦ (1 / z ^ 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
      (y * Real.exp (-(y * s))) / ((m + 1 / (θ * s ^ (α / 2))) * (1 - Real.exp (-y))))
    fun y _ ↦ by
      dsimp only
      rw [smul_eq_mul, abs_of_pos (div_pos one_pos hz), ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one,
        show z * (y / z) * s = y * s by field_simp [hz.ne'],
        show z * (y / z) = y by field_simp [hz.ne']]
      field_simp [hz.ne'], integral_const_mul]
  field_simp [hz.ne']

/-- Repaired exact average AoI over the typical link in a Poisson cellular network under full
path inversion (`ε = 1`). -/
theorem cellular_full_inv_avg_aoi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α 1 θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d =
      (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
          Real.exp (-(4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) * fullInvIntegral θ α 1) +
        ((F : ℝ) / η) * Real.exp ((4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
          fullInvIntegral θ α (1 - η / (F : ℝ))) + (1 - (F : ℝ)) / 2 := by
  let K : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
      Real.exp (-(4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) * fullInvIntegral θ α 1) +
    ((F : ℝ) / η) * Real.exp ((4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
      fullInvIntegral θ α (1 - η / (F : ℝ)))
  rw [cellular_avg_aoi hlams hld hM hθ hα zero_lt_one le_rfl hF hη0 hηF,
    cellularAvgAoIFormula_def,
    setIntegral_congr_fun measurableSet_Ioi (g := fun z ↦ K * Real.exp (-z)) fun z hz ↦ by
      rw [gTheta_one_eps hz, gTheta_one_eps hz]; dsimp only [K]
      rw [show -(lam_s / lam_d) * (η / (F : ℝ)) * ((4 / 5) * fullInvIntegral θ α 1) =
          -(4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) * fullInvIntegral θ α 1 by ring,
        show (lam_s / lam_d) * (η / (F : ℝ)) *
            ((4 / 5) * fullInvIntegral θ α (1 - η / (F : ℝ))) =
          (4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
            fullInvIntegral θ α (1 - η / (F : ℝ)) by ring]; ring,
    integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- Printed full-path-inversion (`ε = 1`) cellular average AoI expression carrying `+ (4 / 5)` in
both exponentials and `s ^ (2 / α) / θ` in both denominators. -/
def cellularFullInvPrinted (lam_s lam_d θ α η : ℝ) (F : ℕ) : ℝ :=
  (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η * Real.exp ((4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
      ∫ z in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (z * Real.exp (-(z * s))) / ((1 + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))) +
    ((F : ℝ) / η) * Real.exp ((4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
      ∫ z in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (z * Real.exp (-(z * s))) / ((1 - η / (F : ℝ) + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))) +
    (1 - (F : ℝ)) / 2

/-- Defining equation for `cellularFullInvPrinted`. -/
theorem cellularFullInvPrinted_def (lam_s lam_d θ α η : ℝ) (F : ℕ) :
    cellularFullInvPrinted lam_s lam_d θ α η F =
      (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
          Real.exp ((4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
            ∫ z in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
              (z * Real.exp (-(z * s))) / ((1 + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))) +
        ((F : ℝ) / η) * Real.exp ((4 / 5) * (lam_s / lam_d) * (η / (F : ℝ)) *
          ∫ z in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
            (z * Real.exp (-(z * s))) /
              ((1 - η / (F : ℝ) + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))) +
        (1 - (F : ℝ)) / 2 := by rfl

private lemma fullInvPrinted_slice_int_and_lower {θ α m z : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) (hz : 0 < z) :
    IntegrableOn (fun s : ℝ ↦
        (z * Real.exp (-(z * s))) / ((m + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))) (Set.Ioo 0 1) ∧
      1 / (m + 1 / θ) ≤ ∫ s in Set.Ioo (0 : ℝ) 1,
        (z * Real.exp (-(z * s))) / ((m + s ^ (2 / α) / θ) * (1 - Real.exp (-z))) := by
  have hδ0 : 0 < 2 / α := div_pos zero_lt_two (by linarith)
  have hden1 : 0 < 1 - Real.exp (-z) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hmθ : 0 < m + 1 / θ := add_pos hm (div_pos one_pos hθ)
  let f : ℝ → ℝ := fun s ↦ (z * Real.exp (-(z * s))) / ((m + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))
  let g : ℝ → ℝ := fun s ↦ (z * Real.exp (-(z * s))) / ((m + 1 / θ) * (1 - Real.exp (-z)))
  have hf_int : IntegrableOn f (Set.Ioo 0 1) := by
    refine (integrableOn_const (C := z / (m * (1 - Real.exp (-z))))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      (by dsimp only [f]; fun_prop : Measurable f).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦ ?_))
    have hpow_nn : 0 ≤ s ^ (2 / α) / θ := div_nonneg (Real.rpow_nonneg hs.1.le _) hθ.le
    have hexp_le : Real.exp (-(z * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz.le hs.1.le))
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hz.le (Real.exp_nonneg _))
      (mul_pos (by linarith) hden1).le)]
    exact div_le_div₀ hz.le (by nlinarith) (mul_pos hm hden1)
      (mul_le_mul_of_nonneg_right (by linarith) hden1.le)
  have hg_int : IntegrableOn g (Set.Ioo 0 1) := by
    rw [show g = fun s ↦ (z / ((m + 1 / θ) * (1 - Real.exp (-z)))) * Real.exp (-(z * s)) by
      ext s; dsimp only [g]; ring]
    exact (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(z * s))).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).const_mul _
  have hg_val : ∫ s in Set.Ioo (0 : ℝ) 1, g s = 1 / (m + 1 / θ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
      (g := fun s ↦ (z / ((m + 1 / θ) * (1 - Real.exp (-z)))) * Real.exp (-(z * s)))
      (fun _ _ ↦ by dsimp only [g]; ring), integral_const_mul,
      setIntegral_Ioo_exp_neg_mul zero_le_one hz.ne', mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hz.ne', hmθ.ne', hden1.ne']
  refine ⟨hf_int, hg_val ▸ setIntegral_mono_on hg_int hf_int measurableSet_Ioo fun s hs ↦ ?_⟩
  have hdiv_le : s ^ (2 / α) / θ ≤ 1 / θ :=
    div_le_div_of_nonneg_right (Real.rpow_le_one hs.1.le hs.2.le hδ0.le) hθ.le
  exact div_le_div_of_nonneg_left (mul_nonneg hz.le (Real.exp_nonneg _))
    (mul_pos (add_pos_of_pos_of_nonneg hm (div_nonneg (Real.rpow_nonneg hs.1.le _) hθ.le)) hden1)
    (mul_le_mul_of_nonneg_right (by linarith) hden1.le)

private lemma lintegral_and_not_integrableOn_fullInvPrinted {θ α m : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (hm : 0 < m) :
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((p.1 * Real.exp (-(p.1 * p.2))) /
          ((m + p.2 ^ (2 / α) / θ) * (1 - Real.exp (-p.1)))) = ⊤ ∧
      ¬ IntegrableOn (fun p : ℝ × ℝ ↦
          (p.1 * Real.exp (-(p.1 * p.2))) / ((m + p.2 ^ (2 / α) / θ) * (1 - Real.exp (-p.1))))
        (Set.Ioi 0 ×ˢ Set.Ioo 0 1) ∧
      (∫ z in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (z * Real.exp (-(z * s))) / ((m + s ^ (2 / α) / θ) * (1 - Real.exp (-z)))) = 0 := by
  have hc_pos : 0 < 1 / (m + 1 / θ) := div_pos one_pos (add_pos hm (div_pos one_pos hθ))
  let H : ℝ × ℝ → ℝ := fun p ↦
    (p.1 * Real.exp (-(p.1 * p.2))) / ((m + p.2 ^ (2 / α) / θ) * (1 - Real.exp (-p.1)))
  have hH_nn : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, 0 ≤ H p := fun p hp ↦
    div_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _))
      (mul_pos (add_pos_of_pos_of_nonneg hm (div_nonneg (Real.rpow_nonneg hp.2.1.le _) hθ.le))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hp.1.out])))).le
  have hconst_top : ∫⁻ _ : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (m + 1 / θ)) = ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  have hlin_top : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H p) = ⊤ := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
      lintegral_prod _ (by dsimp only [H]; fun_prop : Measurable _).aemeasurable]
    refine top_unique (hconst_top ▸ setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_)
    obtain ⟨hf_int, hle⟩ := fullInvPrinted_slice_int_and_lower hθ hα hm hz
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun s hs ↦ hH_nn (z, s) ⟨hz, hs⟩))]
    exact ENNReal.ofReal_le_ofReal hle
  have hnot_int2d : ¬ IntegrableOn H (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := fun hint ↦ by
    have hfin := hint.2
    rw [HasFiniteIntegral, setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      fun p hp ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hH_nn p hp)], hlin_top] at hfin
    exact lt_irrefl ⊤ hfin
  have hnot_int1d :
      ¬ IntegrableOn (fun z : ℝ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, H (z, s)) (Set.Ioi 0) := fun hint ↦ by
    have hfin := (hint.mono' measurable_const.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ by
        have hle := (fullInvPrinted_slice_int_and_lower hθ hα hm hz).2
        rwa [Real.norm_of_nonneg hc_pos.le]))).2
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi
      fun _ _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc_pos.le], hconst_top] at hfin
    exact lt_irrefl ⊤ hfin
  exact ⟨hlin_top, hnot_int2d, integral_undef hnot_int1d⟩

/-- Erratum counterexample for the printed full-path-inversion (`ε = 1`) equation:
(a) for all `0 < θ`, `2 < α`, `0 < m`, the printed nonnegative double integral with
`s ^ (2 / α) / θ` in the denominator equals `⊤` and fails `IntegrableOn`; and
(b) on `(cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw`, the true full-inversion cellular
average AoI strictly exceeds `cellularFullInvPrinted` both at `(η, F) = (1 / 2, 1)` and at
`(η, F) = (1, 2)`, and at `(η, F) = (1, 2)` is also strictly smaller than the formula retaining
the printed `+ (4 / 5)` sign in the first exponential after repairing the denominator. -/
theorem cellular_full_inv_source_erratum_counterexample :
    TauCeti.Probability.IsPoissonRandomMeasure
      (cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw id
      (cellularMarkedIntensity 1 1 zero_lt_one) ∧
    (∀ {θ α m : ℝ}, 0 < θ → 2 < α → 0 < m →
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((p.1 * Real.exp (-(p.1 * p.2))) /
          ((m + p.2 ^ (2 / α) / θ) * (1 - Real.exp (-p.1)))) = ⊤) ∧
    (∀ {θ α m : ℝ}, 0 < θ → 2 < α → 0 < m → ¬ IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(p.1 * p.2))) / ((m + p.2 ^ (2 / α) / θ) * (1 - Real.exp (-p.1))))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) ∧
    cellularFullInvPrinted 1 1 1 4 (1 / 2) 1 <
      ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2) (cellularMuOfMeasure 1 (1 / 2) r 4 1 1 ω)
          ∂(cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 ∧
    cellularFullInvPrinted 1 1 1 4 1 2 <
      ∫ r, (∫ ω, conditionalAvgAoI 2 1 (cellularMuOfMeasure 2 1 r 4 1 1 ω)
          ∂(cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 ∧
    ∫ r, (∫ ω, conditionalAvgAoI 2 1 (cellularMuOfMeasure 2 1 r 4 1 1 ω)
        ∂(cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw) ∂voronoiSensorMeasure 1 <
      (((2 : ℝ) ^ 2 - 1) / (12 * (2 : ℝ))) * 1 *
          Real.exp ((4 / 5) * (1 / 1) * (1 / (2 : ℝ)) * fullInvIntegral 1 4 1) +
        ((2 : ℝ) / 1) *
          Real.exp ((4 / 5) * (1 / 1) * (1 / (2 : ℝ)) * fullInvIntegral 1 4 (1 - 1 / (2 : ℝ))) +
        (1 - (2 : ℝ)) / 2 := by
  have hM := isPoissonRandomMeasure_poissonLaw_local (cellularMarkedIntensity 1 1 zero_lt_one)
  have hdiv1 := lintegral_and_not_integrableOn_fullInvPrinted
    (θ := 1) (α := 4) (m := 1) zero_lt_one (by norm_num) zero_lt_one
  have hdiv_half := lintegral_and_not_integrableOn_fullInvPrinted
    (θ := 1) (α := 4) (m := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
  have havg1 := cellular_full_inv_avg_aoi (θ := 1) (α := 4) (η := 1 / 2) (F := 1)
    zero_lt_one zero_lt_one hM zero_lt_one (by norm_num) le_rfl (by norm_num) (by norm_num)
  have havg2 := cellular_full_inv_avg_aoi (θ := 1) (α := 4) (η := 1) (F := 2)
    zero_lt_one zero_lt_one hM zero_lt_one (by norm_num) (by decide) zero_lt_one (by norm_num)
  simp only [id_eq] at havg1 havg2
  have hJ1_pos : 0 < fullInvIntegral 1 4 1 :=
    fullInvIntegral_pos zero_lt_one (by norm_num) zero_lt_one
  have hJhalf_pos : 0 < fullInvIntegral 1 4 (1 / 2) :=
    fullInvIntegral_pos zero_lt_one (by norm_num) (by norm_num)
  have hJhalf_ge : (2 / 9 : ℝ) ≤ fullInvIntegral 1 4 (1 / 2) := by
    have hge := fullInvIntegral_ge_inv (θ := 1) (α := 4) (m := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / ((1 / 2 : ℝ) + 1 / (1 * (1 / 2 : ℝ) ^ ((4 : ℝ) / 2))) = 2 / 9 by
      norm_num]
  refine ⟨hM, fun hθ hα hm ↦ (lintegral_and_not_integrableOn_fullInvPrinted hθ hα hm).1,
    fun hθ hα hm ↦ (lintegral_and_not_integrableOn_fullInvPrinted hθ hα hm).2.1, ?_, ?_, ?_⟩
  · rw [havg1, cellularFullInvPrinted_def]; simp only [Nat.cast_one]
    rw [show (1 : ℝ) - (1 / 2 : ℝ) / 1 = 1 / 2 by norm_num, hdiv_half.2.2]
    norm_num; exact hJhalf_pos
  · rw [havg2, cellularFullInvPrinted_def]; simp only [Nat.cast_ofNat]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hdiv1.2.2, hdiv_half.2.2]
    simp only [mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(4 / 5 : ℝ) * (1 / 1) * (1 / 2) * fullInvIntegral 1 4 1),
      Real.add_one_le_exp ((4 / 5 : ℝ) * (1 / 1) * (1 / 2) * fullInvIntegral 1 4 (1 / 2))]
  · rw [havg2]; simp only [Nat.cast_ofNat]
    linarith [Real.exp_lt_exp.mpr (show -(4 / 5 : ℝ) * (1 / 1) * (1 / 2) * fullInvIntegral 1 4 1 <
      (4 / 5 : ℝ) * (1 / 1) * (1 / 2) * fullInvIntegral 1 4 1 by linarith)]

end Papers.arxiv_2303_03895
