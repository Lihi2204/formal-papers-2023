module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09647.Defs
import Papers.arxiv_2303_09647.StageSequential
import Papers.arxiv_2303_09647.MultiStreamSearch
import Papers.arxiv_2303_09647.MultiStreamWald
import Papers.arxiv_2303_09647.CostApproxDerivs
public import Papers.arxiv_2303_09647.CostOptimization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# End-to-End Synthesis, Section IV Asymptotics, and Section V Gaussian-Gamma Benchmark

End-to-end synthesis of Problem 1, Problem 2, and Algorithm 1 on a canonical infinite-product
probability space (`searchProductMeasure`), Section IV relative-overshoot and regime discussions,
explicit instantiation on the Section V Gaussian-Gamma benchmark (`N(0, 3/2)` vs `N(0, 1)`,
`π = 1/10`, `ε = 1/100`, `λ_k ~ Gamma(a, 1)`), and compiling counterexamples for the source
statement discrepancies documented in `Papers/arxiv-2303.09647/README.md`
(`## Formalization Notes`) for Matthew Ubl, Benjamin D. Robinson, and Matthew T. Hale, *Anomaly
Search Over Many Sequences With Switching Costs* (`arXiv:2303.09647v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.09647».one_lt_deltaUStar_iff`, `gammaUStar_pos_iff`,
  `gammaUStar_nonpos_iff`, `gammaLStar_nonpos`, `gammaLStar_neg`,
  `tendsto_costApprox_nhdsGT_zero_atTop`, `not_convexOn_Icc_of_eq_costApprox_Ioo`,
  `strongConvexOn_measureCostApprox_Ioo`, `existsUnique_isMinOn_measureCostApprox_prod`:
  Problem 2 threshold sign equivalences, `0⁺` boundary blowup, and `measureCostApprox` API.
* `Papers.«arxiv-2303.09647».condExp_relOvershoot_stageTargetEvent_bounds`,
  `condExp_relOvershoot_stageNominalEvent_bounds`, `tendsto_div_gammaUStar_nhdsGT_zero`,
  `tendsto_div_neg_gammaLStar_atTop`, `strictMonoOn_bmBeta_deltaL`,
  `tendsto_bmBeta_deltaLStar_atTop`, `tendsto_toReal_klDiv_gaussianReal_one`,
  `overshoot_gaussianReal_le_half_log`: Section IV-A/B/C relative overshoot and asymptotic bounds.
* `Papers.«arxiv-2303.09647».searchProductMeasure`, `searchH`, `searchX`, `searchCost`,
  `stageTargetProb_pos_of_ne`, `totalObservationsENNReal_eq_ofReal_totalObservations`,
  `problem1_and_problem2_synthesis`, `algStep_immediate_halt_of_one_sub_pi_le_eps`:
  canonical infinite-stream probability space, automatic positivity of stage target probability,
  and full end-to-end Problem 1 + Problem 2 + Algorithm 1 theorem.
* `Papers.«arxiv-2303.09647».nominalGauss`, `targetGauss`, `deltaUStar_benchmark_eq`,
  `gammaUStar_benchmark_bounds`, `benchmark_synthesis`, `benchmark_zero_switching_cost`,
  `not_convexOn_Ioc_benchmark`, `bmApprox_lt_costApprox_of_bl_pos`:
  Section V Gaussian-Gamma benchmark instantiation and compiling `Formalization Notes` witnesses.

## Source correspondence

* Problem 1, Eqs. (8)–(10), Problem 2, and Propositions 1–2 regime checks:
  `main.tex` lines 225–356.
* Section IV-A/B/C Brownian-motion overshoot justification: `main.tex` lines 384–419.
* Section V Gaussian-Gamma numerical benchmark (`N(0, 1.5)` vs `N(0, 1)`, `π = 0.1`, `ε = 0.01`,
  `Gamma(a, 1)`): `main.tex` lines 420–438.

## Formalization notes

See `Papers/arxiv-2303.09647/README.md` (`## Formalization Notes`) for
`not_convexOn_Ioc_benchmark`, `not_convexOn_Icc_of_eq_costApprox_Ioo`,
`bmApprox_lt_costApprox_of_bl_pos`, and `gammaUStar_benchmark_bounds`.
-/

public section

namespace Papers.arxiv_2303_09647

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section III-IV threshold equivalences, `0⁺` blowup, and `measureCostApprox` API -/

section ThresholdAndCostAPI

private lemma one_add_pi_mul_pos {π δU : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hδU : 0 ≤ δU) :
    0 < 1 + π * (δU - 1) := by
  nlinarith [hπ.1, hπ.2]

/-- Characterization `1 < deltaUStar π ε ↔ ε < 1 - π` for `π, ε ∈ (0, 1)`
(`main.tex` line 317). -/
theorem one_lt_deltaUStar_iff {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    1 < deltaUStar π ε ↔ ε < 1 - π := by
  rw [deltaUStar_def, div_mul_div_comm, one_lt_div (mul_pos hπ.1 hε.1)]
  constructor <;> intro h <;> nlinarith

/-- Characterization `0 < gammaUStar π ε ↔ ε < 1 - π` for `π, ε ∈ (0, 1)`. -/
theorem gammaUStar_pos_iff {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    0 < gammaUStar π ε ↔ ε < 1 - π := by
  rw [gammaUStar_def, Real.log_pos_iff (deltaUStar_pos hπ hε).le, one_lt_deltaUStar_iff hπ hε]

/-- Characterization `gammaUStar π ε ≤ 0 ↔ 1 - π ≤ ε` for `π, ε ∈ (0, 1)`. -/
theorem gammaUStar_nonpos_iff {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    gammaUStar π ε ≤ 0 ↔ 1 - π ≤ ε := by
  rw [← not_lt, gammaUStar_pos_iff hπ hε, not_lt]

/-- Nonpositivity `gammaLStar π D₀ D₁ bl ≤ 0` for `π ∈ (0, 1)`, `0 < D₀`, `0 < D₁`, and
`0 ≤ bl`. -/
theorem gammaLStar_nonpos {π D₀ D₁ bl : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hD₀ : 0 < D₀)
    (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) :
    gammaLStar π D₀ D₁ bl ≤ 0 := by
  have hmem := deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl
  rw [gammaLStar_def]
  exact Real.log_nonpos hmem.1.le hmem.2

/-- Strict negativity `gammaLStar π D₀ D₁ bl < 0` when switching cost `0 < bl`. -/
theorem gammaLStar_neg {π D₀ D₁ bl : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hD₀ : 0 < D₀)
    (hD₁ : 0 < D₁) (hbl : 0 < bl) :
    gammaLStar π D₀ D₁ bl < 0 := by
  have hmem := deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl
  rw [gammaLStar_def]
  exact Real.log_neg hmem.1 hmem.2

/-- Left-endpoint divergence `costApprox π D₀ D₁ bl δL δU → +∞` as `δL → 0⁺` for `π ∈ (0, 1)`,
`0 < D₀`, `0 < D₁`, `0 ≤ bl`, and `1 < δU`. -/
theorem tendsto_costApprox_nhdsGT_zero_atTop {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδU : 1 < δU) :
    Tendsto (fun δL ↦ costApprox π D₀ D₁ bl δL δU) (𝓝[>] 0) atTop := by
  have hq : 0 < 1 + π * (δU - 1) := one_add_pi_mul_pos hπ (by linarith)
  have hc : 0 < ((1 - π) / D₀) * ((δU - 1) / (1 + π * (δU - 1))) :=
    mul_pos (div_pos (sub_pos.mpr hπ.2) hD₀) (div_pos (sub_pos.mpr hδU) hq)
  have hlog : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hmain : Tendsto (fun x : ℝ ↦ ((1 - π) / D₀) * ((δU - 1) / (1 + π * (δU - 1))) *
      (-Real.log x) + (((1 - π) / (-D₀)) * (Real.log δU / (1 + π * (δU - 1))) +
      (π / D₁) * ((δU * Real.log δU - (δU - 1)) / (1 + π * (δU - 1))))) (𝓝[>] 0) atTop :=
    (hlog.const_mul_atTop hc).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hmain
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have h1 : Real.log δU / (1 + π * (δU - 1)) -
      ((δU - 1) / (1 + π * (δU - 1))) * (-Real.log x) ≥
      (Real.log δU + ((δU - 1) / (1 - x)) * Real.log x) / (1 + π * (δU - 1)) := by
    have hdiv : (-Real.log x) ≤ (-Real.log x) / (1 - x) :=
      le_div_self (neg_nonneg.mpr hlog_neg.le) h1x_pos (sub_le_self 1 hx.1.le)
    have hmul : ((δU - 1) / (1 + π * (δU - 1))) * (-Real.log x) ≤
        ((δU - 1) / (1 + π * (δU - 1))) * ((-Real.log x) / (1 - x)) :=
      mul_le_mul_of_nonneg_left hdiv (div_nonneg (sub_pos.mpr hδU).le hq.le)
    calc (Real.log δU + ((δU - 1) / (1 - x)) * Real.log x) / (1 + π * (δU - 1))
        = Real.log δU / (1 + π * (δU - 1)) -
            ((δU - 1) / (1 + π * (δU - 1))) * ((-Real.log x) / (1 - x)) := by ring
      _ ≤ Real.log δU / (1 + π * (δU - 1)) -
            ((δU - 1) / (1 + π * (δU - 1))) * (-Real.log x) := by linarith
  have ht1 : ((1 - π) / (-D₀)) * (Real.log δU / (1 + π * (δU - 1))) +
      ((1 - π) / D₀) * ((δU - 1) / (1 + π * (δU - 1))) * (-Real.log x) ≤
      costTerm1 π D₀ x δU := by
    rw [costTerm1_def]
    have hcoef : (1 - π) / (-D₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hπ.2).le
      (neg_nonpos.mpr hD₀.le)
    have hmul := mul_le_mul_of_nonpos_left h1 hcoef
    have heq : (1 - π) / (-D₀) *
        (Real.log δU / (1 + π * (δU - 1)) - (δU - 1) / (1 + π * (δU - 1)) * -Real.log x) =
        (1 - π) / (-D₀) * (Real.log δU / (1 + π * (δU - 1))) +
          (1 - π) / D₀ * ((δU - 1) / (1 + π * (δU - 1))) * -Real.log x := by
      rw [div_neg]; ring
    linarith
  have ht2 : (π / D₁) * ((δU * Real.log δU - (δU - 1)) / (1 + π * (δU - 1))) ≤
      costTerm2 π D₁ x δU := by
    rw [costTerm2_def]
    have hxdiv : -1 ≤ x * Real.log x / (1 - x) := by
      have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx.1) (inv_ne_one.mpr hx.2.ne)
      rw [Real.log_inv] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hx.1
      have hx0 : x ≠ 0 := hx.1.ne'
      have hrew : x * (x⁻¹ - 1) = 1 - x := by field_simp
      rw [mul_neg, hrew] at hmul
      rw [le_div_iff₀ h1x_pos]
      linarith
    have hnum : δU * Real.log δU - (δU - 1) ≤
        δU * Real.log δU + x * ((δU - 1) / (1 - x)) * Real.log x := by
      have heq : x * ((δU - 1) / (1 - x)) * Real.log x =
          (δU - 1) * (x * Real.log x / (1 - x)) := by ring
      have hm := mul_le_mul_of_nonneg_left hxdiv (sub_pos.mpr hδU).le
      rw [heq]
      linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hq.le)
      (div_pos hπ.1 hD₁).le
  have ht3 : 0 ≤ costTerm3 π bl x δU := by
    rw [costTerm3_def]
    exact div_nonneg (mul_nonneg hbl (div_nonneg (by linarith [hx.2]) h1x_pos.le)) hq.le
  rw [costApprox_def]
  linarith

/-- No function agreeing with `costApprox π D₀ D₁ bl · δU` on `(0, 1)` can be convex on `[0, 1]`
when `0 < bl` and `1 < δU` (`main.tex` line 327). -/
theorem not_convexOn_Icc_of_eq_costApprox_Ioo {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) (F : ℝ → ℝ)
    (hF : ∀ x ∈ Set.Ioo 0 1, F x = costApprox π D₀ D₁ bl x δU) :
    ¬ ConvexOn ℝ (Set.Icc 0 1) F := fun hconv ↦
  not_convexOn_Ioc_of_eq_costApprox_Ioo hπ hbl hδU F hF
    (hconv.subset Ioc_subset_Icc_self (convex_Ioc 0 1))

/-- Strong convexity of `δL ↦ measureCostApprox μ₀ μ₁ π bl δL δU` on `(0, 1)` for distinct
probability measures with finite KL divergences (`main.tex` line 337). -/
theorem strongConvexOn_measureCostApprox_Ioo {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {π bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hbl : 0 ≤ bl) (hδU : 1 < δU) :
    StrongConvexOn (Set.Ioo 0 1)
      (strongConvexityModulus π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl δU)
      (fun δL ↦ measureCostApprox μ₀ μ₁ π bl δL δU) := by
  have hD₀ : 0 < (klDiv μ₀ μ₁).toReal := ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne) hkl₀
  have hD₁ : 0 < (klDiv μ₁ μ₀).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne.symm) hkl₁
  simpa only [measureCostApprox_def] using strongConvexOn_costApprox_Ioo hπ hD₀ hD₁ hbl hδU

/-- Unique joint global minimizer of `measureCostApprox μ₀ μ₁ π bl` over
`(0, 1) × [deltaUStar π ε, ∞)` (Problem 2 + Propositions 1-2). -/
theorem existsUnique_isMinOn_measureCostApprox_prod {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {π bl ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hbl : 0 < bl) (hε : ε ∈ Set.Ioo 0 1)
    (hεπ : ε < 1 - π) :
    ∃! p : ℝ × ℝ, p ∈ Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε) ∧
      IsMinOn (Function.uncurry (measureCostApprox μ₀ μ₁ π bl))
        (Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε)) p := by
  have hD₀ : 0 < (klDiv μ₀ μ₁).toReal := ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne) hkl₀
  have hD₁ : 0 < (klDiv μ₁ μ₀).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne.symm) hkl₁
  have heq : Function.uncurry (measureCostApprox μ₀ μ₁ π bl) =
      Function.uncurry (costApprox π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl) := by
    ext ⟨x, y⟩; exact measureCostApprox_def _ _ _ _ x y
  rw [heq]
  exact existsUnique_isMinOn_costApprox_prod hπ hD₀ hD₁ hbl hε hεπ

end ThresholdAndCostAPI

/-! ### Section IV relative overshoot bounds, `bmBeta` monotonicity, and Gaussian KL limits -/

section SectionIVAsymptotics

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Relative upper-threshold overshoot bound (`main.tex` line 392): when `γL ≤ 0 < γU`,
`0 ≤ E[(Λ_{t̂} - γU) / γU | Λ_{t̂} ≥ γU] ≤ E[llr(X_{t̂-1}) | Λ_{t̂} ≥ γU] / γU`. -/
theorem condExp_relOvershoot_stageTargetEvent_bounds
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hint_sv : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X)
      (stageStoppingTime μ₀ μ₁ X γL γU)) (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hpos : 0 < P.real (stageTargetEvent μ₀ μ₁ X γL γU)) :
    0 ≤ (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        ((stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) /
          γU) ∂P) / P.real (stageTargetEvent μ₀ μ₁ X γL γU) ∧
      (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        ((stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) /
          γU) ∂P) / P.real (stageTargetEvent μ₀ μ₁ X γL γU) ≤
        ((∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) ∂P) /
          P.real (stageTargetEvent μ₀ μ₁ X γL γU)) / γU := by
  obtain ⟨hnn, hle⟩ := condExp_overshoot_stageTargetEvent_bounds hX hL hU hint_sv hint_inc hpos
  have heq : (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        ((stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) /
          γU) ∂P) / P.real (stageTargetEvent μ₀ μ₁ X γL γU) =
      ((∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P) /
          P.real (stageTargetEvent μ₀ μ₁ X γL γU)) / γU := by
    simp_rw [div_eq_mul_inv, integral_mul_const]
    ring
  rw [heq]
  exact ⟨div_nonneg hnn hU.le, div_le_div_of_nonneg_right hle hU.le⟩

/-- Relative lower-threshold overshoot bound (`main.tex` line 392): when `γL < 0 < γU`,
`0 ≤ E[(Λ_{t̂} - γL) / γL | Λ_{t̂} < γL] ≤ E[-llr(X_{t̂-1}) | Λ_{t̂} < γL] / (-γL)`. -/
theorem condExp_relOvershoot_stageNominalEvent_bounds
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hL : γL < 0) (hU : 0 < γU)
    (hint_sv : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X)
      (stageStoppingTime μ₀ μ₁ X γL γU)) (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hpos : 0 < P.real (stageNominalEvent μ₀ μ₁ X γL γU)) :
    0 ≤ (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        ((stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γL) /
          γL) ∂P) / P.real (stageNominalEvent μ₀ μ₁ X γL γU) ∧
      (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        ((stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γL) /
          γL) ∂P) / P.real (stageNominalEvent μ₀ μ₁ X γL γU) ≤
        ((∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (-llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω)) ∂P) /
          P.real (stageNominalEvent μ₀ μ₁ X γL γU)) / (-γL) := by
  obtain ⟨hnn, hle⟩ :=
    condExp_overshoot_stageNominalEvent_bounds hX hL.le hU hint_sv hint_inc hpos
  have hnegL : 0 < -γL := neg_pos.mpr hL
  have heq : (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        ((stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γL) /
          γL) ∂P) / P.real (stageNominalEvent μ₀ μ₁ X γL γU) =
      ((∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P) /
          P.real (stageNominalEvent μ₀ μ₁ X γL γU)) / (-γL) := by
    have hfun : (fun ω ↦ (stoppedValue (stageStatistic μ₀ μ₁ X)
        (stageStoppingTime μ₀ μ₁ X γL γU) ω - γL) / γL) =
        fun ω ↦ (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
          (stageStoppingTime μ₀ μ₁ X γL γU) ω) * (-γL)⁻¹ := by
      ext ω; field_simp [hL.ne, hnegL.ne']; ring
    rw [hfun, integral_mul_const, div_eq_mul_inv]
    ring
  rw [heq]
  exact ⟨div_nonneg hnn hnegL.le, div_le_div_of_nonneg_right hle hnegL.le⟩

/-- Relative upper-overshoot scale factor `C / gammaUStar π ε → 0` as `ε → 0⁺`
(`main.tex` line 406). -/
theorem tendsto_div_gammaUStar_nhdsGT_zero {π : ℝ} (hπ : π ∈ Set.Ioo 0 1) (C : ℝ) :
    Tendsto (fun ε ↦ C / gammaUStar π ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_gammaUStar_nhdsGT_zero hπ)

/-- Relative lower-overshoot scale factor `C / (-gammaLStar π D₀ D₁ bl) → 0` as `bl → +∞`
(`main.tex` line 413). -/
theorem tendsto_div_neg_gammaLStar_atTop {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (C : ℝ) :
    Tendsto (fun bl ↦ C / (-gammaLStar π D₀ D₁ bl)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp
    (tendsto_gammaLStar_atTop hπ hD₀ hD₁))

/-- For fixed `1 < δU`, `δL ↦ bmBeta δL δU` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_bmBeta_deltaL {δU : ℝ} (hδU : 1 < δU) :
    StrictMonoOn (fun δL ↦ bmBeta δL δU) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [bmBeta_def, bmBeta_def, ← mul_div_assoc, ← mul_div_assoc]
  have hdx : 0 < δU - x := by linarith [hx.2]
  have hdy : 0 < δU - y := by linarith [hy.2]
  rw [div_lt_div_iff₀ hdx hdy]
  have hpos : 0 < (y - x) * (δU - 1) * δU :=
    mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hδU)) (by linarith)
  linarith

/-- Vanishing false-negative rate `bmBeta (deltaLStar π D₀ D₁ bl) δU → 0` as `bl → +∞`
(`main.tex` line 412). -/
theorem tendsto_bmBeta_deltaLStar_atTop {π D₀ D₁ δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) :
    Tendsto (fun bl ↦ bmBeta (deltaLStar π D₀ D₁ bl) δU) atTop (𝓝 0) := by
  have hlim := tendsto_deltaLStar_atTop hπ hD₀ hD₁
  have hfac : Tendsto (fun δL : ℝ ↦ δL * ((δU - 1) / (δU - δL))) (𝓝 0)
      (𝓝 ((0 : ℝ) * ((δU - 1) / (δU - 0)))) :=
    tendsto_id.mul (tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by linarith))
  have h0 : (0 : ℝ) * ((δU - 1) / (δU - 0)) = 0 := by ring
  rw [h0] at hfac
  exact (hfac.comp hlim).congr fun bl ↦ (bmBeta_def _ _).symm

/-- When `|llr μ₁ μ₀ x| ≤ M` everywhere, conditional upper-threshold overshoot is bounded by `M`. -/
theorem condExp_overshoot_stageTargetEvent_le_of_bound
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU M : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hM : ∀ x, |llr μ₁ μ₀ x| ≤ M)
    (hint_sv : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X)
      (stageStoppingTime μ₀ μ₁ X γL γU)) (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hpos : 0 < P.real (stageTargetEvent μ₀ μ₁ X γL γU)) :
    (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P) /
      P.real (stageTargetEvent μ₀ μ₁ X γL γU) ≤ M := by
  have hle := (condExp_overshoot_stageTargetEvent_bounds hX hL hU hint_sv hint_inc hpos).2
  have hbound : ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
      llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) ∂P ≤
      M * P.real (stageTargetEvent μ₀ μ₁ X γL γU) := by
    have hconst : M * P.real (stageTargetEvent μ₀ μ₁ X γL γU) =
        ∫ _ in stageTargetEvent μ₀ μ₁ X γL γU, M ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on hint_inc (integrableOn_const (measure_ne_top P _))
      (measurableSet_stageTargetEvent μ₀ μ₁ hX γL γU) fun ω _ ↦ (abs_le.mp (hM _)).2
  exact hle.trans ((div_le_iff₀ hpos).mpr hbound)

/-- When `|llr μ₁ μ₀ x| ≤ M` everywhere, conditional lower-threshold overshoot is bounded by `M`. -/
theorem condExp_overshoot_stageNominalEvent_le_of_bound
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU M : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hM : ∀ x, |llr μ₁ μ₀ x| ≤ M)
    (hint_sv : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X)
      (stageStoppingTime μ₀ μ₁ X γL γU)) (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hpos : 0 < P.real (stageNominalEvent μ₀ μ₁ X γL γU)) :
    (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P) /
      P.real (stageNominalEvent μ₀ μ₁ X γL γU) ≤ M := by
  have hle := (condExp_overshoot_stageNominalEvent_bounds hX hL hU hint_sv hint_inc hpos).2
  have hbound : ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
      (-llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω)) ∂P ≤
      M * P.real (stageNominalEvent μ₀ μ₁ X γL γU) := by
    have hconst : M * P.real (stageNominalEvent μ₀ μ₁ X γL γU) =
        ∫ _ in stageNominalEvent μ₀ μ₁ X γL γU, M ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on hint_inc.neg (integrableOn_const (measure_ne_top P _))
      (measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU) fun ω _ ↦
        neg_le.mp (abs_le.mp (hM _)).1
  exact hle.trans ((div_le_iff₀ hpos).mpr hbound)

/-- As `v → 1⁺`, both KL divergences between `N(0, v)` and `N(0, 1)` vanish (`main.tex` line
399). -/
theorem tendsto_toReal_klDiv_gaussianReal_one :
    Tendsto (fun v : ℝ≥0 ↦ (klDiv (gaussianReal 0 v) (gaussianReal 0 1)).toReal) (𝓝[>] 1)
        (𝓝 0) ∧
      Tendsto (fun v : ℝ≥0 ↦ (klDiv (gaussianReal 0 1) (gaussianReal 0 v)).toReal) (𝓝[>] 1)
        (𝓝 0) := by
  have h0 : Tendsto (fun v : ℝ ↦ (2 : ℝ)⁻¹ * (Real.log (1 / v) + v / 1 - 1)) (𝓝 1) (𝓝 0) := by
    have hinv : ContinuousAt (fun v : ℝ ↦ (1 : ℝ) / v) 1 :=
      (continuousAt_const (y := (1 : ℝ))).div (continuousAt_id (x := (1 : ℝ))) one_ne_zero
    have hcont : ContinuousAt
        (fun v : ℝ ↦ (2 : ℝ)⁻¹ * (Real.log ((1 : ℝ) / v) + v / (1 : ℝ) - 1)) 1 :=
      (continuousAt_const (y := (2 : ℝ)⁻¹)).mul
        (((hinv.log (by norm_num)).add
          ((continuousAt_id (x := (1 : ℝ))).div_const (1 : ℝ))).sub
          (continuousAt_const (y := (1 : ℝ))))
    simpa using hcont.tendsto
  have h1 : Tendsto (fun v : ℝ ↦ (2 : ℝ)⁻¹ * (Real.log (v / 1) + 1 / v - 1)) (𝓝 1) (𝓝 0) := by
    have hdiv1 : ContinuousAt (fun v : ℝ ↦ v / (1 : ℝ)) 1 :=
      (continuousAt_id (x := (1 : ℝ))).div_const (1 : ℝ)
    have hinv : ContinuousAt (fun v : ℝ ↦ (1 : ℝ) / v) 1 :=
      (continuousAt_const (y := (1 : ℝ))).div (continuousAt_id (x := (1 : ℝ))) one_ne_zero
    have hcont : ContinuousAt
        (fun v : ℝ ↦ (2 : ℝ)⁻¹ * (Real.log (v / (1 : ℝ)) + (1 : ℝ) / v - 1)) 1 :=
      (continuousAt_const (y := (2 : ℝ)⁻¹)).mul
        (((hdiv1.log (by norm_num)).add hinv).sub (continuousAt_const (y := (1 : ℝ))))
    simpa using hcont.tendsto
  have hv_coe : Tendsto (fun v : ℝ≥0 ↦ (v : ℝ)) (𝓝[>] (1 : ℝ≥0)) (𝓝 1) :=
    NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · refine (h0.comp hv_coe).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : v ≠ 0 := ((zero_lt_one : (0 : ℝ≥0) < 1).trans hv).ne'
    simpa [one_ne_zero, sub_zero] using
      (toReal_klDiv_gaussianReal 0 0 hv0 one_ne_zero).symm
  · refine (h1.comp hv_coe).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : v ≠ 0 := ((zero_lt_one : (0 : ℝ≥0) < 1).trans hv).ne'
    simpa [one_ne_zero, sub_zero] using
      (toReal_klDiv_gaussianReal 0 0 one_ne_zero hv0).symm

/-- For `0 < v₁ ≤ v₀`, the log-likelihood ratio of `N(0, v₁)` vs `N(0, v₀)` is bounded
`volume`-a.e. by `2⁻¹ * Real.log (v₀ / v₁)`, which vanishes as `v₀ → v₁⁺`. -/
theorem overshoot_gaussianReal_le_half_log {v₁ v₀ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv_le : v₁ ≤ v₀) :
    ∀ᵐ x ∂volume, llr (gaussianReal 0 v₁) (gaussianReal 0 v₀) x ≤ 2⁻¹ * Real.log (v₀ / v₁) := by
  have hv₀ : v₀ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hv₁) hv_le).ne'
  filter_upwards [llr_gaussianReal_ae_volume 0 0 hv₁ hv₀] with x hx
  rw [hx]
  have h1 : 0 < (v₁ : ℝ) := hv₁.bot_lt
  have hle : (v₁ : ℝ) ≤ (v₀ : ℝ) := hv_le
  have hfrac : (x - 0) ^ 2 / (2 * (v₀ : ℝ)) ≤ (x - 0) ^ 2 / (2 * (v₁ : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  linarith [hfrac]

end SectionIVAsymptotics

/-! ### Canonical infinite-stream product space and end-to-end synthesis -/

section EndToEndSynthesis

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Canonical infinite-product probability space `Measure.infinitePi` carrying independent pairs
`((H_k, X_k), λ_k)` of stream hypothesis-trajectory pairs (`streamMixtureMeasure μ₀ μ₁ π`) and
switching costs (`L`). -/
noncomputable def searchProductMeasure (μ₀ μ₁ : Measure 𝒳) (π : ℝ) (L : Measure ℝ) :
    Measure (ℕ → (Bool × (ℕ → 𝒳)) × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (streamMixtureMeasure μ₀ μ₁ π).prod L

theorem searchProductMeasure_def (μ₀ μ₁ : Measure 𝒳) (π : ℝ) (L : Measure ℝ) :
    searchProductMeasure μ₀ μ₁ π L =
      Measure.infinitePi fun _ : ℕ ↦ (streamMixtureMeasure μ₀ μ₁ π).prod L := by rfl

/-- True hypothesis flag `H_k` (`true` for `H₁`, `false` for `H₀`) on the `k`-th stream. -/
def searchH (k : ℕ) (ω : ℕ → (Bool × (ℕ → 𝒳)) × ℝ) : Bool := (ω k).1.1

/-- Observation `X^k_n` at step `n` of stream `k`. -/
def searchX (k n : ℕ) (ω : ℕ → (Bool × (ℕ → 𝒳)) × ℝ) : 𝒳 := (ω k).1.2 n

/-- Switching cost `λ_k` incurred when switching away from stream `k`. -/
def searchCost (k : ℕ) (ω : ℕ → (Bool × (ℕ → 𝒳)) × ℝ) : ℝ := (ω k).2

/-- `searchProductMeasure` is a probability measure whenever `μ₀, μ₁, L` are probability measures
and `π ∈ [0, 1]`. -/
theorem isProbabilityMeasure_searchProductMeasure (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (L : Measure ℝ)
    [IsProbabilityMeasure L] :
    IsProbabilityMeasure (searchProductMeasure μ₀ μ₁ π L) := by
  have hmix : IsProbabilityMeasure (streamMixtureMeasure μ₀ μ₁ π) :=
    isProbabilityMeasure_streamMixtureMeasure μ₀ μ₁ hπ
  have hprod : IsProbabilityMeasure ((streamMixtureMeasure μ₀ μ₁ π).prod L) := inferInstance
  rw [searchProductMeasure_def]
  infer_instance

private lemma measurable_searchH (k : ℕ) : Measurable (searchH (𝒳 := 𝒳) k) :=
  measurable_fst.comp (measurable_fst.comp (measurable_pi_apply k))

private lemma measurable_searchX (k n : ℕ) : Measurable (searchX (𝒳 := 𝒳) k n) :=
  (measurable_pi_apply n).comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply k)))

private lemma measurable_searchCost (k : ℕ) : Measurable (searchCost (𝒳 := 𝒳) k) :=
  measurable_snd.comp (measurable_pi_apply k)

private lemma iIndepFun_searchStages (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (L : Measure ℝ)
    [IsProbabilityMeasure L] :
    iIndepFun (fun k ω ↦ ((searchH k ω, fun n ↦ searchX k n ω), searchCost k ω))
      (searchProductMeasure μ₀ μ₁ π L) := by
  have hmix := isProbabilityMeasure_streamMixtureMeasure μ₀ μ₁ hπ
  rw [searchProductMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (z : (Bool × (ℕ → 𝒳)) × ℝ) ↦ z) fun _ ↦ measurable_id

private lemma map_searchStage_cost (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (L : Measure ℝ)
    [IsProbabilityMeasure L] (k : ℕ) :
    (searchProductMeasure μ₀ μ₁ π L).map
        (fun ω ↦ ((searchH k ω, fun n ↦ searchX k n ω), searchCost k ω)) =
      (streamMixtureMeasure μ₀ μ₁ π).prod L := by
  have hmix := isProbabilityMeasure_streamMixtureMeasure μ₀ μ₁ hπ
  rw [searchProductMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ (streamMixtureMeasure μ₀ μ₁ π).prod L) k

private lemma map_searchStage (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (L : Measure ℝ)
    [IsProbabilityMeasure L] (k : ℕ) :
    (searchProductMeasure μ₀ μ₁ π L).map
        (fun ω ↦ (searchH k ω, fun n ↦ searchX k n ω)) =
      streamMixtureMeasure μ₀ μ₁ π := by
  have : IsProbabilityMeasure (streamMixtureMeasure μ₀ μ₁ π) :=
    isProbabilityMeasure_streamMixtureMeasure μ₀ μ₁ hπ
  have hcomp : (fun ω ↦ (searchH (𝒳 := 𝒳) k ω, fun n ↦ searchX k n ω)) =
      Prod.fst ∘ fun ω ↦ ((searchH k ω, fun n ↦ searchX k n ω), searchCost k ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (((measurable_searchH k).prodMk
    (measurable_pi_iff.mpr (measurable_searchX k))).prodMk (measurable_searchCost k)),
    map_searchStage_cost μ₀ μ₁ hπ L k, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_searchCost (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (L : Measure ℝ)
    [IsProbabilityMeasure L] (k : ℕ) :
    (searchProductMeasure μ₀ μ₁ π L).map (searchCost (𝒳 := 𝒳) k) = L := by
  have : IsProbabilityMeasure (streamMixtureMeasure μ₀ μ₁ π) :=
    isProbabilityMeasure_streamMixtureMeasure μ₀ μ₁ hπ
  have hcomp : (searchCost (𝒳 := 𝒳) k) =
      Prod.snd ∘ fun ω ↦ ((searchH k ω, fun n ↦ searchX k n ω), searchCost k ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (((measurable_searchH k).prodMk
    (measurable_pi_iff.mpr (measurable_searchX k))).prodMk (measurable_searchCost k)),
    map_searchStage_cost μ₀ μ₁ hπ L k, Measure.map_snd_prod, measure_univ, one_smul]

private lemma indepFun_searchStage_cost (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (L : Measure ℝ)
    [IsProbabilityMeasure L] (k : ℕ) :
    IndepFun (fun ω ↦ (searchH k ω, fun n ↦ searchX k n ω)) (searchCost k)
      (searchProductMeasure μ₀ μ₁ π L) := by
  have : IsProbabilityMeasure (searchProductMeasure μ₀ μ₁ π L) :=
    isProbabilityMeasure_searchProductMeasure μ₀ μ₁ hπ L
  rw [indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_searchH k).prodMk (measurable_pi_iff.mpr (measurable_searchX k))).aemeasurable
    (measurable_searchCost k).aemeasurable,
    map_searchStage_cost μ₀ μ₁ hπ L k, map_searchStage μ₀ μ₁ hπ L k, map_searchCost μ₀ μ₁ hπ L k]

/-- Automatic positivity of target-stage detection probability `P₁(stageTargetEvent)` whenever
`μ₀ ≠ μ₁`, `klDiv μ₁ μ₀ ≠ ⊤`, and `γL ≤ 0 < γU` (proved via Wald's identity). -/
theorem stageTargetProb_pos_of_ne {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (hne : μ₀ ≠ μ₁) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤) {γL γU : ℝ}
    (hL : γL ≤ 0) (hU : 0 < γU) :
    0 < (Measure.infinitePi fun _ : ℕ ↦ μ₁).real
      (stageTargetEvent μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU) := by
  let P₁ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  let coordX : ℕ → (ℕ → 𝒳) → 𝒳 := fun n s ↦ s n
  have hcoordX : ∀ n, Measurable (coordX n) := fun n ↦ measurable_pi_apply n
  have hindep₁ : iIndepFun coordX P₁ :=
    iIndepFun_infinitePi (X := fun _ (x : 𝒳) ↦ x) fun _ ↦ measurable_id
  have hmap₁ : ∀ n, P₁.map (coordX n) = μ₁ := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
  have h10 : μ₁ ≪ μ₀ := (klDiv_ne_top_iff.mp hkl₁).1
  have hZ0 : P₁.real {s | llr μ₁ μ₀ (coordX 0 s) = 0} < 1 := by
    have hs : MeasurableSet {x : 𝒳 | llr μ₁ μ₀ x = 0} :=
      (measurableSet_singleton 0).preimage (measurable_llr μ₁ μ₀)
    have heq : {s : ℕ → 𝒳 | llr μ₁ μ₀ (coordX 0 s) = 0} =
        coordX 0 ⁻¹' {x : 𝒳 | llr μ₁ μ₀ x = 0} := rfl
    rw [heq, ← map_measureReal_apply (hcoordX 0) hs, hmap₁ 0]
    exact measureReal_llr_eq_zero_lt_one_target h10 hne
  have hident₁ : ∀ n, IdentDistrib (coordX n) (coordX 0) P₁ P₁ := fun n ↦
    { aemeasurable_fst := (hcoordX n).aemeasurable
      aemeasurable_snd := (hcoordX 0).aemeasurable
      map_eq := (hmap₁ n).trans (hmap₁ 0).symm }
  have hLU : γL ≤ γU := hL.trans hU.le
  have hτ₁ : ∫⁻ s, ENat.toENNReal (stageStoppingTime μ₀ μ₁ coordX γL γU s) ∂P₁ ≠ ⊤ :=
    lintegral_stageStoppingTime_ne_top hcoordX hindep₁ hident₁ hZ0 hLU
  have hfin₁ : ∀ᵐ s ∂P₁, stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤ :=
    ae_ne_top_stageStoppingTime hcoordX hindep₁ hident₁ hZ0 hLU
  have hwald := integral_stoppedValue_stageStatistic_target hkl₁ hcoordX hindep₁ hmap₁ hτ₁
  have hD₁ : 0 < (klDiv μ₁ μ₀).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne.symm) hkl₁
  have hEt_pos : 1 ≤ ∫ s, ((stageStoppingTime μ₀ μ₁ coordX γL γU s).untopA : ℝ) ∂P₁ := by
    have hae_ge : (fun _ : ℕ → 𝒳 ↦ (1 : ℝ)) ≤ᵐ[P₁]
        fun s ↦ ((stageStoppingTime μ₀ μ₁ coordX γL γU s).untopA : ℝ) := by
      filter_upwards [hfin₁] with s hs
      have h1 := one_le_stageStoppingTime (μ₀ := μ₀) (μ₁ := μ₁) (X := coordX) hL hU s
      lift stageStoppingTime μ₀ μ₁ coordX γL γU s to ℕ using hs with n hn
      change (1 : ℝ) ≤ (n : ℝ)
      exact_mod_cast WithTop.coe_le_coe.mp h1
    have hint_t := integrable_untopA_stageStoppingTime hcoordX hindep₁ hident₁ hZ0 hLU
    simpa using integral_mono_ae (integrable_const 1) hint_t hae_ge
  have hSV_pos : 0 < ∫ s, stoppedValue (stageStatistic μ₀ μ₁ coordX)
      (stageStoppingTime μ₀ μ₁ coordX γL γU) s ∂P₁ := by
    rw [hwald]
    exact mul_pos hD₁ (lt_of_lt_of_le zero_lt_one hEt_pos)
  by_contra hle
  push Not at hle
  have hzero : P₁.real (stageTargetEvent μ₀ μ₁ coordX γL γU) = 0 :=
    le_antisymm hle measureReal_nonneg
  have hnom_one : P₁.real (stageNominalEvent μ₀ μ₁ coordX γL γU) = 1 := by
    linarith [measureReal_stageTargetEvent_add_nominal_eq_one P₁ μ₀ μ₁ hcoordX hLU hfin₁]
  have hae_nom : ∀ᵐ s ∂P₁, s ∈ stageNominalEvent μ₀ μ₁ coordX γL γU := by
    rw [ae_iff]
    have hmeasN := measurableSet_stageNominalEvent μ₀ μ₁ hcoordX γL γU
    have hcompl : P₁.real (stageNominalEvent μ₀ μ₁ coordX γL γU)ᶜ = 0 := by
      rw [measureReal_compl hmeasN, hnom_one, probReal_univ, sub_self]
    exact (measureReal_eq_zero_iff (measure_ne_top P₁ _)).mp hcompl
  have hae_le : stoppedValue (stageStatistic μ₀ μ₁ coordX)
      (stageStoppingTime μ₀ μ₁ coordX γL γU) ≤ᵐ[P₁] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_nom] with s hs
    exact (mem_stageNominalEvent_iff.mp hs).2.le.trans hL
  have hint_sv := integrable_stoppedValue_stageStatistic_target hkl₁ hcoordX hindep₁ hmap₁ hτ₁
  have hSV_le : ∫ s, stoppedValue (stageStatistic μ₀ μ₁ coordX)
      (stageStoppingTime μ₀ μ₁ coordX γL γU) s ∂P₁ ≤ 0 := by
    simpa using integral_mono_ae hint_sv (integrable_const 0) hae_le
  linarith

/-- Identification of `totalObservationsENNReal` with `ENNReal.ofReal (totalObservations ...)`
on finite trajectories (`Defs.lean` line 244). -/
theorem totalObservationsENNReal_eq_ofReal_totalObservations {Ω' : Type*}
    (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω' → 𝒳) (γL γU : ℝ) {ω : Ω'}
    (hfirst : firstTargetIdx μ₀ μ₁ X γL γU ω ≠ ⊤)
    (hvis : ∀ k ≤ (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA,
      stageStoppingTime μ₀ μ₁ (X k) γL γU ω ≠ ⊤) :
    totalObservationsENNReal μ₀ μ₁ X γL γU ω =
      ENNReal.ofReal (totalObservations μ₀ μ₁ X γL γU ω) := by
  obtain ⟨K, hK⟩ := WithTop.ne_top_iff_exists.mp hfirst
  have huntopK : (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA = K := by rw [← hK]; rfl
  rw [totalObservationsENNReal_def, totalObservations_def, huntopK]
  rw [tsum_eq_sum (s := Finset.range (K + 1))]
  · have hsum : ∑ k ∈ Finset.range (K + 1),
        ({ω' : Ω' | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω'}.indicator
          (fun ω' ↦ ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X k) γL γU ω')) ω) =
        ∑ k ∈ Finset.range (K + 1),
          ENNReal.ofReal (((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmem : ω ∈ {ω' : Ω' | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω'} := by
        simp only [mem_ofPred_eq, ← hK]
        exact Nat.cast_le.mpr hk_le
      rw [indicator_of_mem hmem]
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hvis k (huntopK ▸ hk_le))
      have huntop_t : (stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA = t := by rw [← ht]; rfl
      rw [huntop_t, ← ht, ENNReal.ofReal_natCast]
      change ENat.toENNReal (t : ENat) = (t : ℝ≥0∞)
      simp
    rw [hsum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]
  · intro k hk
    have hnot : ω ∉ {ω' : Ω' | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω'} := by
      simp only [mem_ofPred_eq, ← hK]
      intro hle
      exact Finset.mem_range.not.mp hk (Nat.lt_succ_iff.mpr (Nat.cast_le.mp hle))
    exact indicator_of_notMem hnot _

/-- Conditional expectation identity bridging `streamMixtureMeasure` to `priorExpectation`
for Eqs. (5) and (6) (`main.tex` lines 248-249). -/
theorem priorCondExp_eq_condExp_streamMixtureMeasure (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (E : Set (ℕ → 𝒳))
    {f : (ℕ → 𝒳) → ℝ} (hf₀ : Integrable f (Measure.infinitePi fun _ : ℕ ↦ μ₀))
    (hf₁ : Integrable f (Measure.infinitePi fun _ : ℕ ↦ μ₁)) :
    (∫ s in E, f s ∂(streamMixtureMeasure μ₀ μ₁ π).map Prod.snd) /
        ((streamMixtureMeasure μ₀ μ₁ π).map Prod.snd).real E =
      priorExpectation π
          (∫ s in E, f s ∂Measure.infinitePi fun _ : ℕ ↦ μ₀)
          (∫ s in E, f s ∂Measure.infinitePi fun _ : ℕ ↦ μ₁) /
        priorExpectation π
          ((Measure.infinitePi fun _ : ℕ ↦ μ₀).real E)
          ((Measure.infinitePi fun _ : ℕ ↦ μ₁).real E) := by
  let P₀ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let P₁ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  rw [map_snd_streamMixtureMeasure, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure
      (hf₀.integrableOn.smul_measure ENNReal.ofReal_ne_top)
      (hf₁.integrableOn.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hπ.2), ENNReal.toReal_ofReal hπ.1,
    smul_eq_mul, smul_eq_mul, priorExpectation_def, priorExpectation_def]
  have hm : (ENNReal.ofReal (1 - π) • P₀ + ENNReal.ofReal π • P₁).real E =
      π * P₁.real E + (1 - π) * P₀.real E := by
    rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hπ.2), ENNReal.toReal_ofReal hπ.1]
    simp only [Measure.real]
    ring
  rw [hm]
  ring

private lemma searchProduct_problem1_data {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤)
    (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤) {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hεπ : ε < 1 - π) {L : Measure ℝ} [IsProbabilityMeasure L] (hL_int : Integrable id L)
    (hbl : 0 ≤ ∫ x, x ∂L) :
    let bl := ∫ x, x ∂L
    let γL := gammaLStar π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl
    let γU := gammaUStar π ε
    let P := searchProductMeasure μ₀ μ₁ π L
    γL ≤ 0 ∧ 0 < γU ∧
      P.real (falseAlarmEvent μ₀ μ₁ searchH searchX γL γU) ≤ ε ∧
      Integrable (totalObservations μ₀ μ₁ searchX γL γU) P ∧
      Integrable (totalSwitchingCost μ₀ μ₁ searchX searchCost γL γU) P ∧
      ∫ ω, (totalObservations μ₀ μ₁ searchX γL γU ω +
          totalSwitchingCost μ₀ μ₁ searchX searchCost γL γU ω) ∂P =
        (∫ ω, ((streamsVisited μ₀ μ₁ searchX γL γU ω).untopA : ℝ) ∂P) *
            ∫ ω, ((stageStoppingTime μ₀ μ₁ (searchX 0) γL γU ω).untopA : ℝ) ∂P +
          (∫ ω, ((firstTargetIdx μ₀ μ₁ searchX γL γU ω).untopA : ℝ) ∂P) * bl ∧
      (∀ᵐ ω ∂P, ∃ N : ℕ, (∀ M ≥ N, (algStep μ₀ μ₁ searchX γL γU ω)^[M] algInitState =
          (algStep μ₀ μ₁ searchX γL γU ω)^[N] algInitState) ∧
        algHalted γU ((algStep μ₀ μ₁ searchX γL γU ω)^[N] algInitState)) := by
  intro bl γL γU P
  have hD₀ : 0 < (klDiv μ₀ μ₁).toReal := ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne) hkl₀
  have hD₁ : 0 < (klDiv μ₁ μ₀).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne.symm) hkl₁
  have hγL : γL ≤ 0 := gammaLStar_nonpos hπ hD₀ hD₁ hbl
  have hγU : 0 < γU := (gammaUStar_pos_iff hπ hε).mpr hεπ
  have hLU : γL ≤ γU := hγL.trans hγU.le
  have hπ_cc : π ∈ Set.Icc 0 1 := ⟨hπ.1.le, hπ.2.le⟩
  have : IsProbabilityMeasure P := isProbabilityMeasure_searchProductMeasure μ₀ μ₁ hπ_cc L
  have h01 : μ₀ ≪ μ₁ := (klDiv_ne_top_iff.mp hkl₀).1
  have h10 : μ₁ ≪ μ₀ := (klDiv_ne_top_iff.mp hkl₁).1
  let P₀ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let P₁ : Measure (ℕ → 𝒳) := Measure.infinitePi fun _ : ℕ ↦ μ₁
  let coordX : ℕ → (ℕ → 𝒳) → 𝒳 := fun n s ↦ s n
  have hcoordX : ∀ n, Measurable (coordX n) := fun n ↦ measurable_pi_apply n
  have hindep₀ : iIndepFun coordX P₀ :=
    iIndepFun_infinitePi (X := fun _ (x : 𝒳) ↦ x) fun _ ↦ measurable_id
  have hindep₁ : iIndepFun coordX P₁ :=
    iIndepFun_infinitePi (X := fun _ (x : 𝒳) ↦ x) fun _ ↦ measurable_id
  have hmap₀ : ∀ n, P₀.map (coordX n) = μ₀ := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) n
  have hmap₁ : ∀ n, P₁.map (coordX n) = μ₁ := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
  have hident₀ : ∀ n, IdentDistrib (coordX n) (coordX 0) P₀ P₀ := fun n ↦
    ⟨(hcoordX n).aemeasurable, (hcoordX 0).aemeasurable, (hmap₀ n).trans (hmap₀ 0).symm⟩
  have hident₁ : ∀ n, IdentDistrib (coordX n) (coordX 0) P₁ P₁ := fun n ↦
    ⟨(hcoordX n).aemeasurable, (hcoordX 0).aemeasurable, (hmap₁ n).trans (hmap₁ 0).symm⟩
  have hs_meas : MeasurableSet {x : 𝒳 | llr μ₁ μ₀ x = 0} :=
    (measurableSet_singleton 0).preimage (measurable_llr μ₁ μ₀)
  have hZ0₀ : P₀.real {s | llr μ₁ μ₀ (coordX 0 s) = 0} < 1 := by
    have heq : {s : ℕ → 𝒳 | llr μ₁ μ₀ (coordX 0 s) = 0} =
        coordX 0 ⁻¹' {x : 𝒳 | llr μ₁ μ₀ x = 0} := rfl
    rw [heq, ← map_measureReal_apply (hcoordX 0) hs_meas, hmap₀ 0]
    exact measureReal_llr_eq_zero_lt_one_nominal h01 hne
  have hZ0₁ : P₁.real {s | llr μ₁ μ₀ (coordX 0 s) = 0} < 1 := by
    have heq : {s : ℕ → 𝒳 | llr μ₁ μ₀ (coordX 0 s) = 0} =
        coordX 0 ⁻¹' {x : 𝒳 | llr μ₁ μ₀ x = 0} := rfl
    rw [heq, ← map_measureReal_apply (hcoordX 0) hs_meas, hmap₁ 0]
    exact measureReal_llr_eq_zero_lt_one_target h10 hne
  have hstop₀ : ∀ᵐ s ∂P₀, stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤ :=
    ae_ne_top_stageStoppingTime hcoordX hindep₀ hident₀ hZ0₀ hLU
  have hstop₁ : ∀ᵐ s ∂P₁, stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤ :=
    ae_ne_top_stageStoppingTime hcoordX hindep₁ hident₁ hZ0₁ hLU
  have hβ_pos : 0 < P₁.real (stageTargetEvent μ₀ μ₁ coordX γL γU) :=
    stageTargetProb_pos_of_ne hne hkl₁ hγL hγU
  have h1β : 1 - stageFNR P₁ μ₀ μ₁ coordX γL γU =
      P₁.real (stageTargetEvent μ₀ μ₁ coordX γL γU) :=
    one_sub_stageFNR_eq hcoordX hLU hstop₁
  have hpos : 0 < (1 - π) * stageFPR P₀ μ₀ μ₁ coordX γL γU +
      π * (1 - stageFNR P₁ μ₀ μ₁ coordX γL γU) := by
    have hα_nn : 0 ≤ stageFPR P₀ μ₀ μ₁ coordX γL γU := by
      rw [stageFPR_def]; exact measureReal_nonneg
    have h1 : 0 ≤ (1 - π) * stageFPR P₀ μ₀ μ₁ coordX γL γU :=
      mul_nonneg (sub_pos.mpr hπ.2).le hα_nn
    have h2 : 0 < π * (1 - stageFNR P₁ μ₀ μ₁ coordX γL γU) := by
      rw [h1β]; exact mul_pos hπ.1 hβ_pos
    linarith
  have hindep_stages := iIndepFun_searchStages μ₀ μ₁ hπ_cc L
  have hindep_HX : iIndepFun (fun k ω ↦ (searchH k ω, fun n ↦ searchX k n ω)) P :=
    hindep_stages.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hindep_X : iIndepFun (fun k ω n ↦ searchX k n ω) P :=
    hindep_HX.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hmap_HX : ∀ k, P.map (fun ω ↦ (searchH k ω, fun n ↦ searchX k n ω)) =
      streamMixtureMeasure μ₀ μ₁ π := map_searchStage μ₀ μ₁ hπ_cc L
  have hident_X : ∀ k, IdentDistrib (fun ω n ↦ searchX (𝒳 := 𝒳) k n ω)
      (fun ω n ↦ searchX 0 n ω) P P := fun k ↦ by
    have hmapX : ∀ j, P.map (fun ω n ↦ searchX (𝒳 := 𝒳) j n ω) =
        (streamMixtureMeasure μ₀ μ₁ π).map Prod.snd := fun j ↦ by
      have hcomp : (fun ω n ↦ searchX (𝒳 := 𝒳) j n ω) =
          Prod.snd ∘ fun ω ↦ (searchH j ω, fun n ↦ searchX j n ω) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd
        ((measurable_searchH j).prodMk (measurable_pi_iff.mpr (measurable_searchX j))), hmap_HX j]
    exact ⟨(measurable_pi_iff.mpr (measurable_searchX k)).aemeasurable,
      (measurable_pi_iff.mpr (measurable_searchX 0)).aemeasurable,
      (hmapX k).trans (hmapX 0).symm⟩
  have hδU_le : deltaUStar π ε ≤ Real.exp γU := by
    rw [show γU = Real.log (deltaUStar π ε) from gammaUStar_def π ε,
      Real.exp_log (deltaUStar_pos hπ hε)]
  have hFA : P.real (falseAlarmEvent μ₀ μ₁ searchH searchX γL γU) ≤ ε :=
    measureReal_falseAlarmEvent_le_eps h01 measurable_searchH measurable_searchX
      hindep_HX hmap_HX hπ hε hLU hδU_le hstop₀ hpos
  have hp_val := measureReal_stageTargetEvent_of_map_streamMixtureMeasure
    measurable_searchH measurable_searchX hmap_HX hπ_cc hLU hstop₁
  have hp_eq : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (searchX k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (searchX 0) γL γU) := fun k ↦
    (hp_val k).trans (hp_val 0).symm
  have hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (searchX 0) γL γU) := by
    rw [hp_val 0]; exact hpos
  have hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ (searchX 0) γL γU ω) ∂P ≠ ⊤ := by
    let g_enn : (ℕ → 𝒳) → ℝ≥0∞ :=
      fun s ↦ ENat.toENNReal (stageStoppingTime μ₀ μ₁ coordX γL γU s)
    have hg_meas : Measurable g_enn :=
      (measurable_of_countable fun t : WithTop ℕ ↦ ENat.toENNReal t).comp
        (measurable_stageStoppingTime μ₀ μ₁ hcoordX γL γU)
    have hcomp : (fun ω ↦ ENat.toENNReal (stageStoppingTime μ₀ μ₁ (searchX 0) γL γU ω)) =
        fun ω ↦ (g_enn ∘ Prod.snd) (searchH 0 ω, fun n ↦ searchX 0 n ω) := by
      ext ω
      change ENat.toENNReal (stageStoppingTime μ₀ μ₁ (searchX 0) γL γU ω) =
        ENat.toENNReal (stageStoppingTime μ₀ μ₁ coordX γL γU (fun n ↦ searchX 0 n ω))
      rw [stageStoppingTime_comp_stream]
    have hZ0 : Measurable (fun ω ↦ (searchH (𝒳 := 𝒳) 0 ω, fun n ↦ searchX 0 n ω)) :=
      (measurable_searchH 0).prodMk (measurable_pi_iff.mpr (measurable_searchX 0))
    rw [hcomp, ← lintegral_map (hg_meas.comp measurable_snd) hZ0, hmap_HX 0]
    simp only [Function.comp_apply]
    rw [lintegral_streamMixtureMeasure_snd μ₀ μ₁ π hg_meas]
    have hlt0 : ∫⁻ s, g_enn s ∂P₀ ≠ ⊤ :=
      lintegral_stageStoppingTime_ne_top hcoordX hindep₀ hident₀ hZ0₀ hLU
    have hlt1 : ∫⁻ s, g_enn s ∂P₁ ≠ ⊤ :=
      lintegral_stageStoppingTime_ne_top hcoordX hindep₁ hident₁ hZ0₁ hLU
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt0,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt1⟩
  have hae_stage : ∀ k : ℕ, ∀ᵐ ω ∂P,
      stageStoppingTime μ₀ μ₁ (searchX k) γL γU ω ≠ ⊤ := fun k ↦ by
    have hmix_ne_top : ∀ᵐ s ∂((streamMixtureMeasure μ₀ μ₁ π).map Prod.snd),
        stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤ := by
      rw [map_snd_streamMixtureMeasure, ae_iff, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]
      have h0_null : P₀ {s | ¬ stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤} = 0 :=
        ae_iff.mp hstop₀
      have h1_null : P₁ {s | ¬ stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤} = 0 :=
        ae_iff.mp hstop₁
      change ENNReal.ofReal (1 - π) * P₀ {s | ¬ stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤} +
        ENNReal.ofReal π * P₁ {s | ¬ stageStoppingTime μ₀ μ₁ coordX γL γU s ≠ ⊤} = 0
      rw [h0_null, h1_null, mul_zero, mul_zero, add_zero]
    have hZ_k : Measurable (fun ω ↦ (searchH (𝒳 := 𝒳) k ω, fun n ↦ searchX k n ω)) :=
      (measurable_searchH k).prodMk (measurable_pi_iff.mpr (measurable_searchX k))
    have hmap_Xk : P.map (fun ω n ↦ searchX (𝒳 := 𝒳) k n ω) =
        (streamMixtureMeasure μ₀ μ₁ π).map Prod.snd := by
      have hcomp : (fun ω n ↦ searchX (𝒳 := 𝒳) k n ω) =
          Prod.snd ∘ fun ω ↦ (searchH k ω, fun n ↦ searchX k n ω) := rfl
      rw [hcomp, ← Measure.map_map measurable_snd hZ_k, hmap_HX k]
    have hpre : ∀ ω, stageStoppingTime μ₀ μ₁ (searchX k) γL γU ω =
        stageStoppingTime μ₀ μ₁ coordX γL γU (fun n ↦ searchX k n ω) := fun ω ↦
      stageStoppingTime_comp_stream μ₀ μ₁ (searchX k) γL γU ω
    refine (QuasiMeasurePreserving.ae
      ⟨(measurable_pi_iff.mpr (measurable_searchX k)).aemeasurable,
        hmap_Xk.absolutelyContinuous⟩ hmix_ne_top).mono fun ω hω ↦ ?_
    rwa [hpre ω]
  have hmap_sc : ∀ k, P.map (searchCost (𝒳 := 𝒳) k) = L := map_searchCost μ₀ μ₁ hπ_cc L
  have hident_sc : ∀ k, IdentDistrib (searchCost (𝒳 := 𝒳) k) (searchCost 0) P P := fun k ↦
    ⟨(measurable_searchCost k).aemeasurable, (measurable_searchCost 0).aemeasurable,
      (hmap_sc k).trans (hmap_sc 0).symm⟩
  have hsc0 : Integrable (searchCost (𝒳 := 𝒳) 0) P := by
    rw [← hmap_sc 0] at hL_int
    exact hL_int.comp_measurable (measurable_searchCost 0)
  have hsc0_eq : ∫ ω, searchCost (𝒳 := 𝒳) 0 ω ∂P = bl := by
    change ∫ ω, id (searchCost (𝒳 := 𝒳) 0 ω) ∂P = bl
    rw [← integral_map (measurable_searchCost 0).aemeasurable aestronglyMeasurable_id, hmap_sc 0]
    rfl
  have hindep_sc : ∀ k, IndepFun (fun ω (j : Fin (k + 1)) n ↦ searchX j n ω)
      (searchCost k) P := fun k ↦
    indepFun_prefixStreams_switchCost measurable_searchH measurable_searchX measurable_searchCost
      hindep_stages (indepFun_searchStage_cost μ₀ μ₁ hπ_cc L) k
  have hint_obs := integrable_totalObservations measurable_searchX hindep_X hident_X hp_pos hτ₀
  have hint_sc := integrable_totalSwitchingCost measurable_searchX hindep_X hp_eq hp_pos hLU
    hae_stage hident_sc hsc0 hindep_sc
  have hwald_sum := integral_totalObservations_add_totalSwitchingCost_eq measurable_searchX
    hindep_X hident_X hp_pos hLU hτ₀ hident_sc hsc0 hindep_sc
  rw [hsc0_eq] at hwald_sum
  have hae_first : ∀ᵐ ω ∂P, firstTargetIdx μ₀ μ₁ searchX γL γU ω ≠ ⊤ :=
    ae_ne_top_firstTargetIdx measurable_searchX hindep_X hp_eq hp_pos
  have hae_alg : ∀ᵐ ω ∂P, ∃ N : ℕ,
      (∀ M ≥ N, (algStep μ₀ μ₁ searchX γL γU ω)^[M] algInitState =
        (algStep μ₀ μ₁ searchX γL γU ω)^[N] algInitState) ∧
      algHalted γU ((algStep μ₀ μ₁ searchX γL γU ω)^[N] algInitState) := by
    filter_upwards [hae_first, ae_all_iff.mpr hae_stage] with ω hfirst hstages
    have hterm := algStep_iterate_terminal μ₀ μ₁ searchX hγL hγU ω hfirst
      (fun j _ ↦ hstages j)
    refine ⟨_, fun M hM ↦ (hterm.1 M hM).trans (hterm.1 _ le_rfl).symm, hterm.2.1⟩
  exact ⟨hγL, hγU, hFA, hint_obs, hint_sc, hwald_sum, hae_alg⟩

/-- End-to-end synthesis of Problem 1, Problem 2, and Algorithm 1 on `searchProductMeasure`:
for any distinct probability laws `μ₀, μ₁` with finite KL divergences, `π ∈ (0, 1)`,
`ε ∈ (0, 1 - π)`, and any switching-cost probability law `L` with positive finite mean `bl`,
setting `γL = gammaLStar π D₀ D₁ bl` and `γU = gammaUStar π ε` satisfies `γL < 0 < γU`, achieves
Problem 1 error-rate feasibility `P(falseAlarmEvent) ≤ ε`, satisfies the multi-stream Wald
objective decomposition `E[τ + s] = E[k_τ] E[t̂] + E[k_τ - 1] bl`, drives `algStep` to
almost-sure finite termination, and uniquely solves the Problem 2 approximate-cost optimization
problem. -/
theorem problem1_and_problem2_synthesis {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤)
    (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤) {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hεπ : ε < 1 - π) {L : Measure ℝ} [IsProbabilityMeasure L] (hL_int : Integrable id L)
    (hbl : 0 < ∫ x, x ∂L) :
    let bl := ∫ x, x ∂L
    let γL := gammaLStar π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl
    let γU := gammaUStar π ε
    let δL := deltaLStar π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl
    let δU := deltaUStar π ε
    let P := searchProductMeasure μ₀ μ₁ π L
    γL < 0 ∧ 0 < γU ∧
      P.real (falseAlarmEvent μ₀ μ₁ searchH searchX γL γU) ≤ ε ∧
      Integrable (totalObservations μ₀ μ₁ searchX γL γU) P ∧
      Integrable (totalSwitchingCost μ₀ μ₁ searchX searchCost γL γU) P ∧
      ∫ ω, (totalObservations μ₀ μ₁ searchX γL γU ω +
          totalSwitchingCost μ₀ μ₁ searchX searchCost γL γU ω) ∂P =
        (∫ ω, ((streamsVisited μ₀ μ₁ searchX γL γU ω).untopA : ℝ) ∂P) *
            ∫ ω, ((stageStoppingTime μ₀ μ₁ (searchX 0) γL γU ω).untopA : ℝ) ∂P +
          (∫ ω, ((firstTargetIdx μ₀ μ₁ searchX γL γU ω).untopA : ℝ) ∂P) * bl ∧
      (∀ᵐ ω ∂P, ∃ N : ℕ, (∀ M ≥ N, (algStep μ₀ μ₁ searchX γL γU ω)^[M] algInitState =
          (algStep μ₀ μ₁ searchX γL γU ω)^[N] algInitState) ∧
        algHalted γU ((algStep μ₀ μ₁ searchX γL γU ω)^[N] algInitState)) ∧
      (∃! p : ℝ × ℝ, p ∈ Set.Ioo 0 1 ×ˢ Set.Ici δU ∧
        IsMinOn (Function.uncurry (measureCostApprox μ₀ μ₁ π bl))
          (Set.Ioo 0 1 ×ˢ Set.Ici δU) p) ∧
      IsMinOn (Function.uncurry (measureCostApprox μ₀ μ₁ π bl))
        (Set.Ioo 0 1 ×ˢ Set.Ici δU) (δL, δU) := by
  intro bl γL γU δL δU P
  have hD₀ : 0 < (klDiv μ₀ μ₁).toReal := ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne) hkl₀
  have hD₁ : 0 < (klDiv μ₁ μ₀).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne.symm) hkl₁
  have hγL : γL < 0 := gammaLStar_neg hπ hD₀ hD₁ hbl
  have hp1 := searchProduct_problem1_data hne hkl₀ hkl₁ hπ hε hεπ hL_int hbl.le
  have hmin_eu := existsUnique_isMinOn_measureCostApprox_prod hne hkl₀ hkl₁ hπ hbl hε hεπ
  have hmin_pt : IsMinOn (Function.uncurry (measureCostApprox μ₀ μ₁ π bl))
      (Set.Ioo 0 1 ×ˢ Set.Ici δU) (δL, δU) := by
    intro q hq
    change measureCostApprox μ₀ μ₁ π bl δL δU ≤ measureCostApprox μ₀ μ₁ π bl q.1 q.2
    rw [measureCostApprox_def, measureCostApprox_def]
    exact costApprox_deltaLStar_deltaUStar_le hπ hD₀ hD₁ hbl hε hεπ hq.1 hq.2
  exact ⟨hγL, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1, hp1.2.2.2.2.2.1,
    hp1.2.2.2.2.2.2, hmin_eu, hmin_pt⟩

/-- Immediate termination threshold (`main.tex` line 317): when `1 - π ≤ ε`, `gammaUStar π ε ≤ 0`,
so Algorithm 1 halts immediately at `algInitState` (`t = 0`, `0` observations) and random
selection of stream `0` incurs false-alarm probability `1 - π ≤ ε`. -/
theorem algStep_immediate_halt_of_one_sub_pi_le_eps {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hge : 1 - π ≤ ε) (L : Measure ℝ) [IsProbabilityMeasure L]
    (X : ℕ → ℕ → (ℕ → (Bool × (ℕ → 𝒳)) × ℝ) → 𝒳) (γL : ℝ) :
    let γU := gammaUStar π ε
    let P := searchProductMeasure μ₀ μ₁ π L
    γU ≤ 0 ∧
      (∀ ω, algHalted γU algInitState ∧ algStep μ₀ μ₁ X γL γU ω algInitState = algInitState) ∧
      P.real {ω | searchH (𝒳 := 𝒳) 0 ω = false} = 1 - π ∧
      P.real {ω | searchH (𝒳 := 𝒳) 0 ω = false} ≤ ε := by
  intro γU P
  have hγU : γU ≤ 0 := (gammaUStar_nonpos_iff hπ hε).mpr hge
  have hπ_cc : π ∈ Set.Icc 0 1 := ⟨hπ.1.le, hπ.2.le⟩
  have hmap₀ : P.map (fun ω ↦ (searchH (𝒳 := 𝒳) 0 ω, fun n ↦ searchX 0 n ω)) =
      streamMixtureMeasure μ₀ μ₁ π := map_searchStage μ₀ μ₁ hπ_cc L 0
  have hprob : P.real {ω | searchH (𝒳 := 𝒳) 0 ω = false} = 1 - π := by
    have hZ : Measurable (fun ω ↦ (searchH (𝒳 := 𝒳) 0 ω, fun n ↦ searchX 0 n ω)) :=
      (measurable_searchH 0).prodMk (measurable_pi_iff.mpr (measurable_searchX 0))
    have hE : MeasurableSet {p : Bool × (ℕ → 𝒳) | p.1 = false} :=
      measurable_fst (measurableSet_singleton false)
    have hpre : (fun ω ↦ (searchH (𝒳 := 𝒳) 0 ω, fun n ↦ searchX 0 n ω)) ⁻¹'
        {p : Bool × (ℕ → 𝒳) | p.1 = false} = {ω | searchH (𝒳 := 𝒳) 0 ω = false} := rfl
    rw [← hpre, ← map_measureReal_apply hZ hE, hmap₀]
    exact measureReal_streamMixtureMeasure_fst_eq_false μ₀ μ₁ hπ.2.le
  refine ⟨hγU, fun ω ↦ ⟨?_, ?_⟩, hprob, hprob ▸ hge⟩
  · rw [algHalted_iff, algInitState_stat]; exact hγU
  · exact algStep_of_halted (by rw [algInitState_stat]; exact hγU)

end EndToEndSynthesis

/-! ### Section V Gaussian-Gamma benchmark and Formalization Notes counterexamples -/

section BenchmarkAndNotes

/-- Nominal stream distribution `F₀ = N(0, 1.5)` (`main.tex` line 423). -/
noncomputable def nominalGauss : Measure ℝ := gaussianReal 0 (3 / 2)

/-- Target stream distribution `F₁ = N(0, 1)` (`main.tex` line 423). -/
noncomputable def targetGauss : Measure ℝ := gaussianReal 0 1

theorem nominalGauss_def : nominalGauss = gaussianReal 0 (3 / 2) := by rfl

theorem targetGauss_def : targetGauss = gaussianReal 0 1 := by rfl

theorem isProbabilityMeasure_nominalGauss : IsProbabilityMeasure nominalGauss := by
  rw [nominalGauss_def]; infer_instance

theorem isProbabilityMeasure_targetGauss : IsProbabilityMeasure targetGauss := by
  rw [targetGauss_def]; infer_instance

/-- Distinctness of `N(0, 1.5)` and `N(0, 1)`. -/
theorem nominalGauss_ne_targetGauss : nominalGauss ≠ targetGauss := by
  rw [nominalGauss_def, targetGauss_def, ne_eq, gaussianReal_ext_iff]
  norm_num

/-- Mutual absolute continuity of `N(0, 1.5)` and `N(0, 1)`. -/
theorem nominalGauss_ac_targetGauss : nominalGauss ≪ targetGauss := by
  rw [nominalGauss_def, targetGauss_def]
  exact gaussianReal_absolutelyContinuous_gaussianReal 0 0 (by norm_num) one_ne_zero

theorem targetGauss_ac_nominalGauss : targetGauss ≪ nominalGauss := by
  rw [nominalGauss_def, targetGauss_def]
  exact gaussianReal_absolutelyContinuous_gaussianReal 0 0 one_ne_zero (by norm_num)

/-- Finite KL divergences `D(N(0, 1.5) ‖ N(0, 1))` and `D(N(0, 1) ‖ N(0, 1.5))`. -/
theorem klDiv_nominalGauss_targetGauss_ne_top : klDiv nominalGauss targetGauss ≠ ⊤ := by
  rw [nominalGauss_def, targetGauss_def]
  exact klDiv_gaussianReal_ne_top (by norm_num) one_ne_zero

theorem klDiv_targetGauss_nominalGauss_ne_top : klDiv targetGauss nominalGauss ≠ ⊤ := by
  rw [nominalGauss_def, targetGauss_def]
  exact klDiv_gaussianReal_ne_top one_ne_zero (by norm_num)

theorem toReal_klDiv_nominalGauss_targetGauss :
    (klDiv nominalGauss targetGauss).toReal = 2⁻¹ * (Real.log (2 / 3) + 1 / 2) := by
  rw [nominalGauss_def, targetGauss_def, toReal_klDiv_gaussianReal 0 0 (by norm_num) one_ne_zero]
  norm_num; ring

theorem toReal_klDiv_targetGauss_nominalGauss :
    (klDiv targetGauss nominalGauss).toReal = 2⁻¹ * (Real.log (3 / 2) - 1 / 3) := by
  rw [nominalGauss_def, targetGauss_def, toReal_klDiv_gaussianReal 0 0 one_ne_zero (by norm_num)]
  norm_num; ring

/-- Exact Section V optimal upper threshold `deltaUStar (1 / 10) (1 / 100) = 891`. -/
theorem deltaUStar_benchmark_eq : deltaUStar (1 / 10) (1 / 100) = 891 := by
  rw [deltaUStar_def]; norm_num

/-- Exact Section V log-scale threshold `gammaUStar (1 / 10) (1 / 100) = log 891` and numerical
bounds `6.792 < gammaUStar (1 / 10) (1 / 100) < 6.793 < 6.794` (comparing against the stated
`6.794` in `main.tex` line 423). -/
theorem gammaUStar_benchmark_bounds :
    gammaUStar (1 / 10) (1 / 100) = Real.log 891 ∧
      6.792 < gammaUStar (1 / 10) (1 / 100) ∧
      gammaUStar (1 / 10) (1 / 100) < 6.793 ∧
      gammaUStar (1 / 10) (1 / 100) < 6.794 := by
  have heq : gammaUStar (1 / 10) (1 / 100) = Real.log 891 := by
    rw [gammaUStar_def, deltaUStar_benchmark_eq]
  have h891 : Real.log 891 =
      2 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 + Real.log (99 / 100) := by
    have hprod : (891 : ℝ) = (2 ^ 2 * 3 ^ 2 * 5 ^ 2) * (99 / 100) := by norm_num
    rw [hprod, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  have hlog_hi : Real.log (99 / 100) ≤ -1 / 100 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 99 / 100)]
  have hlog_lo : -1 / 99 ≤ Real.log (99 / 100) := by
    have hinv : Real.log ((99 / 100 : ℝ)⁻¹) ≤ (99 / 100 : ℝ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_inv] at hinv
    linarith
  have hgt : 6.792 < Real.log 891 := by
    rw [h891]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9, hlog_lo]
  have hlt : Real.log 891 < 6.793 := by
    rw [h891]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9, hlog_hi]
  exact ⟨heq, heq ▸ hgt, heq ▸ hlt, heq ▸ lt_trans hlt (by norm_num)⟩

/-- End-to-end instantiation of `problem1_and_problem2_synthesis` on the Section V Gaussian-Gamma
benchmark (`nominalGauss = N(0, 1.5)`, `targetGauss = N(0, 1)`, `π = 1/10`, `ε = 1/100`,
`L = gammaMeasure a 1` with `0 < a`, mean switching cost `bl = a`). -/
theorem benchmark_synthesis {a : ℝ} (ha : 0 < a) :
    let γL := gammaLStar (1 / 10) (klDiv nominalGauss targetGauss).toReal
      (klDiv targetGauss nominalGauss).toReal a
    let γU := gammaUStar (1 / 10) (1 / 100)
    let δL := deltaLStar (1 / 10) (klDiv nominalGauss targetGauss).toReal
      (klDiv targetGauss nominalGauss).toReal a
    let L := gammaMeasure a 1
    let P := searchProductMeasure nominalGauss targetGauss (1 / 10) L
    ∫ x, x ∂L = a ∧
      γL < 0 ∧ 0 < γU ∧
      P.real (falseAlarmEvent nominalGauss targetGauss searchH searchX γL γU) ≤ 1 / 100 ∧
      Integrable (totalObservations nominalGauss targetGauss searchX γL γU) P ∧
      Integrable (totalSwitchingCost nominalGauss targetGauss searchX searchCost γL γU) P ∧
      ∫ ω, (totalObservations nominalGauss targetGauss searchX γL γU ω +
          totalSwitchingCost nominalGauss targetGauss searchX searchCost γL γU ω) ∂P =
        (∫ ω, ((streamsVisited nominalGauss targetGauss searchX γL γU ω).untopA : ℝ) ∂P) *
            ∫ ω, ((stageStoppingTime nominalGauss targetGauss (searchX 0) γL γU ω).untopA : ℝ)
              ∂P +
          (∫ ω, ((firstTargetIdx nominalGauss targetGauss searchX γL γU ω).untopA : ℝ) ∂P) * a ∧
      (∀ᵐ ω ∂P, ∃ N : ℕ, (∀ M ≥ N,
          (algStep nominalGauss targetGauss searchX γL γU ω)^[M] algInitState =
            (algStep nominalGauss targetGauss searchX γL γU ω)^[N] algInitState) ∧
        algHalted γU ((algStep nominalGauss targetGauss searchX γL γU ω)^[N] algInitState)) ∧
      (∃! p : ℝ × ℝ, p ∈ Set.Ioo 0 1 ×ˢ Set.Ici 891 ∧
        IsMinOn (Function.uncurry (measureCostApprox nominalGauss targetGauss (1 / 10) a))
          (Set.Ioo 0 1 ×ˢ Set.Ici 891) p) ∧
      IsMinOn (Function.uncurry (measureCostApprox nominalGauss targetGauss (1 / 10) a))
        (Set.Ioo 0 1 ×ˢ Set.Ici 891) (δL, 891) := by
  have : IsProbabilityMeasure nominalGauss := isProbabilityMeasure_nominalGauss
  have : IsProbabilityMeasure targetGauss := isProbabilityMeasure_targetGauss
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have hL_int : Integrable id (gammaMeasure a 1) :=
    (TauCeti.Probability.memLp_id_gammaMeasure ha one_pos).integrable one_le_two
  have hmean : ∫ x, x ∂gammaMeasure a 1 = a := by
    rw [TauCeti.Probability.integral_id_gammaMeasure ha one_pos, div_one]
  have hbl' : 0 < ∫ x, x ∂gammaMeasure a 1 := hmean.symm ▸ ha
  have hsynth := problem1_and_problem2_synthesis nominalGauss_ne_targetGauss
    klDiv_nominalGauss_targetGauss_ne_top klDiv_targetGauss_nominalGauss_ne_top
    (by norm_num : (1 / 10 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (1 / 100 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num : (1 / 100 : ℝ) < 1 - 1 / 10) hL_int hbl'
  dsimp only at hsynth ⊢
  rw [hmean, deltaUStar_benchmark_eq] at hsynth
  exact ⟨hmean, hsynth.1, hsynth.2.1, hsynth.2.2.1, hsynth.2.2.2.1, hsynth.2.2.2.2.1,
    hsynth.2.2.2.2.2.1, hsynth.2.2.2.2.2.2.1, hsynth.2.2.2.2.2.2.2.1,
    hsynth.2.2.2.2.2.2.2.2⟩

/-- End-to-end Section V benchmark instantiation at the zero-switching-cost endpoint `a = 0`
(`main.tex` lines 217, 337, 423, 431), using `L = Measure.dirac 0` (`bl = 0`, `γL = 0`, `δL = 1`,
`δU = 891`, `γU = log 891`): establishes Problem 1 feasibility, Wald decomposition, almost-sure
halting of `algStep`, and unique optimality of `δL = 1` on `(0, 1]` for
`costApproxZeroSwitchExt`. -/
theorem benchmark_zero_switching_cost :
    let γL := gammaLStar (1 / 10) (klDiv nominalGauss targetGauss).toReal
      (klDiv targetGauss nominalGauss).toReal 0
    let γU := gammaUStar (1 / 10) (1 / 100)
    let δL := deltaLStar (1 / 10) (klDiv nominalGauss targetGauss).toReal
      (klDiv targetGauss nominalGauss).toReal 0
    let L : Measure ℝ := Measure.dirac 0
    let P := searchProductMeasure nominalGauss targetGauss (1 / 10) L
    ∫ x, x ∂L = 0 ∧
      γL = 0 ∧ δL = 1 ∧ 0 < γU ∧
      P.real (falseAlarmEvent nominalGauss targetGauss searchH searchX γL γU) ≤ 1 / 100 ∧
      Integrable (totalObservations nominalGauss targetGauss searchX γL γU) P ∧
      Integrable (totalSwitchingCost nominalGauss targetGauss searchX searchCost γL γU) P ∧
      ∫ ω, (totalObservations nominalGauss targetGauss searchX γL γU ω +
          totalSwitchingCost nominalGauss targetGauss searchX searchCost γL γU ω) ∂P =
        (∫ ω, ((streamsVisited nominalGauss targetGauss searchX γL γU ω).untopA : ℝ) ∂P) *
          ∫ ω, ((stageStoppingTime nominalGauss targetGauss (searchX 0) γL γU ω).untopA : ℝ)
            ∂P ∧
      (∀ᵐ ω ∂P, ∃ N : ℕ, (∀ M ≥ N,
          (algStep nominalGauss targetGauss searchX γL γU ω)^[M] algInitState =
            (algStep nominalGauss targetGauss searchX γL γU ω)^[N] algInitState) ∧
        algHalted γU ((algStep nominalGauss targetGauss searchX γL γU ω)^[N] algInitState)) ∧
      (∃! x : ℝ, x ∈ Set.Ioc 0 1 ∧
        IsMinOn (fun t ↦ costApproxZeroSwitchExt (1 / 10) (klDiv nominalGauss targetGauss).toReal
          (klDiv targetGauss nominalGauss).toReal t 891) (Set.Ioc 0 1) x) ∧
      IsMinOn (fun t ↦ costApproxZeroSwitchExt (1 / 10) (klDiv nominalGauss targetGauss).toReal
        (klDiv targetGauss nominalGauss).toReal t 891) (Set.Ioc 0 1) 1 := by
  have : IsProbabilityMeasure nominalGauss := isProbabilityMeasure_nominalGauss
  have : IsProbabilityMeasure targetGauss := isProbabilityMeasure_targetGauss
  have hL_int : Integrable id (Measure.dirac (0 : ℝ)) := integrable_dirac (by norm_num)
  have hmean : ∫ x, x ∂(Measure.dirac (0 : ℝ)) = 0 := by simp
  have hbl0 : 0 ≤ ∫ x, x ∂(Measure.dirac (0 : ℝ)) := hmean.symm ▸ le_rfl
  have hp1 := searchProduct_problem1_data nominalGauss_ne_targetGauss
    klDiv_nominalGauss_targetGauss_ne_top klDiv_targetGauss_nominalGauss_ne_top
    (by norm_num : (1 / 10 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (1 / 100 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num : (1 / 100 : ℝ) < 1 - 1 / 10) hL_int hbl0
  dsimp only at hp1
  rw [hmean] at hp1
  have hD₀ : 0 < (klDiv nominalGauss targetGauss).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr nominalGauss_ne_targetGauss)
      klDiv_nominalGauss_targetGauss_ne_top
  have hD₁ : 0 < (klDiv targetGauss nominalGauss).toReal :=
    ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr nominalGauss_ne_targetGauss.symm)
      klDiv_targetGauss_nominalGauss_ne_top
  have hγL0 : gammaLStar (1 / 10) (klDiv nominalGauss targetGauss).toReal
      (klDiv targetGauss nominalGauss).toReal 0 = 0 :=
    gammaLStar_zero (by norm_num) hD₀ hD₁
  have hδL1 : deltaLStar (1 / 10) (klDiv nominalGauss targetGauss).toReal
      (klDiv targetGauss nominalGauss).toReal 0 = 1 :=
    deltaLStar_zero (by norm_num) hD₀ hD₁
  have hmin := existsUnique_isMinOn_costApproxZeroSwitchExt_Ioc
    (π := 1 / 10) (D₀ := (klDiv nominalGauss targetGauss).toReal)
    (D₁ := (klDiv targetGauss nominalGauss).toReal) (δU := 891)
    (by norm_num) hD₀ hD₁ (by norm_num)
  have hmin1 : IsMinOn (fun t ↦ costApproxZeroSwitchExt (1 / 10)
      (klDiv nominalGauss targetGauss).toReal (klDiv targetGauss nominalGauss).toReal t 891)
      (Set.Ioc 0 1) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact le_rfl
    · exact (costApproxZeroSwitchExt_one_lt (by norm_num) hD₀ hD₁ ⟨ht.1, hlt⟩
        (by norm_num)).le
  have hwald0 := hp1.2.2.2.2.2.1
  rw [mul_zero, add_zero] at hwald0
  exact ⟨hmean, hγL0, hδL1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1, hwald0,
    hp1.2.2.2.2.2.2, hmin, hmin1⟩

/-- Explicit Section V witness of the Proposition 2 boundary domain note (`main.tex` line 337):
at `(nominalGauss, targetGauss, π = 1/10, bl = 1, δU = 891)`, no function agreeing with
`measureCostApprox` on `(0, 1)` can be convex on `(0, 1]`. -/
theorem not_convexOn_Ioc_benchmark (F : ℝ → ℝ)
    (hF : ∀ x ∈ Set.Ioo 0 1, F x = measureCostApprox nominalGauss targetGauss (1 / 10) 1 x 891) :
    ¬ ConvexOn ℝ (Set.Ioc 0 1) F :=
  not_convexOn_Ioc_of_eq_costApprox_Ioo
    (π := 1 / 10) (D₀ := (klDiv nominalGauss targetGauss).toReal)
    (D₁ := (klDiv targetGauss nominalGauss).toReal) (δU := 891)
    (by norm_num) one_pos (by norm_num) F (fun x hx ↦ by
      simpa only [measureCostApprox_def] using hF x hx)

/-- Strict `+ bl` offset between the Problem 1 expected observation-plus-switching cost using
`k_τ - 1` switches and Eq. (10) `costApprox` whenever `0 < bl` (`main.tex` lines 270, 304–305). -/
theorem bmApprox_lt_costApprox_of_bl_pos {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 ≤ δU) :
    expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) *
        bmStageStoppingTimeApprox π D₀ D₁ (bmAlpha δL δU) (bmBeta δL δU)
          (Real.log δL) (Real.log δU) +
      (expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) - 1) * bl <
      costApprox π D₀ D₁ bl δL δU := by
  rw [costApprox_sub_bl_eq_bmApprox hπ hδL hδU]
  linarith

end BenchmarkAndNotes

end Papers.arxiv_2303_09647
