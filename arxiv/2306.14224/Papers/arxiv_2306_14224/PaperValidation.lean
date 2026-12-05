module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Kernel.WithDensity
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Papers.arxiv_2306_14224.RiskAsymptotics

/-!
# Intended-Domain Non-Vacuity & Source Discrepancy Counterexamples

Validation module for Łukasz Stettner, *Long run stochastic control problems with general
discounting* (`arXiv:2306.14224`):

1. `Papers.«arxiv-2306.14224».intended_domain_nonvacuous`: constructs a genuine non-degenerate
   continuous controlled Markov process on $E = U = [0, 1]$ with `[TietzeExtension U]`, Lebesgue
   reference measure $\eta = \mathrm{Leb}|_{[0,1]}$, state-and-action-dependent transition density
   $p((x, a), y) = 1 + \frac{1}{2}(x - \frac{1}{2})(a - \frac{1}{2})(y - \frac{1}{2}) \in
   [\frac{1}{2}, \frac{3}{2}] \subset [\frac{1}{2}, 2]$, non-constant reward $c(x, a) = x a$, and
   hyperbolic discounting $\phi(i) = (1 + i)^{-1}$, proving that all standing and theorem-level
   hypotheses of `thm1`, `thm2`, `prop1`, `thm3`, `cor6`, `thm4`, `prop5`, `thm5`, and
   `SatisfiesB2` are jointly inhabited.
2. `Papers.«arxiv-2306.14224».erratum_cor1_cor3_unnormalized_span`: counterexample to the
   unscaled bound $\|w\|_{sp} \le (1 - \Delta)^{-1}$ in Corollaries 1 and 3 (`Ge.tex`, lines 188
   and 286).
3. `Papers.«arxiv-2306.14224».erratum_prop1_prop5_thm5_disconnected_control`: counterexample on
   connected $E = [0, 1]$ and compact disconnected $U = \{0, 1\} \subset \mathbb{R}$ showing
   that Proposition 1 (`Ge.tex`, line 334), Proposition 5 (`Ge.tex`, line 591), and Theorem 5
   (`Ge.tex`, line 709) require `[TietzeExtension U]` (or convexity/retract structure on $U$).
4. `Papers.«arxiv-2306.14224».erratum_prop4_cor7_nonuniform_B1`: counterexample on a 3-state
   compact model showing that single-action `(B.1)` (`Ge.tex`, line 440) does not yield the
   uniform-in-action bound $\|w_i\|_{sp} \le \|\gamma c\|_{sp} + \ln K$ in Proposition 4
   (`Ge.tex`, line 555) and Corollary 7 (`Ge.tex`, line 776) unless `(B.1)` holds across pairs of
   actions $(x, a)$ and $(x', a')$.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology Interval

namespace Papers.arxiv_2306_14224

/-! ### 1. Intended-Domain Joint Non-Vacuity on $E = U = [0, 1]$ -/

section NonVacuity

/-- Compact convex unit interval $[0, 1]$ used as state and action space. -/
abbrev UnitSeg : Type := Set.Icc (0 : ℝ) 1

/-- Left endpoint $0 \in [0, 1]$. -/
def unitSegZero : UnitSeg := ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Right endpoint $1 \in [0, 1]$. -/
def unitSegOne : UnitSeg := ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Normalized Lebesgue measure restricted to $[0, 1]$. -/
def unitSegLebesgue : Measure UnitSeg :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val

private lemma measurableEmbedding_unitSegVal :
    MeasurableEmbedding (Subtype.val : UnitSeg → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma map_unitSegLebesgue :
    unitSegLebesgue.map (Subtype.val : UnitSeg → ℝ) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold unitSegLebesgue
  rw [measurableEmbedding_unitSegVal.map_comap, Subtype.range_coe,
    Measure.restrict_restrict_of_subset le_rfl]

instance instIsProbabilityMeasureUnitSegLebesgue :
    IsProbabilityMeasure unitSegLebesgue where
  measure_univ := by
    have h1 : (unitSegLebesgue.map (Subtype.val : UnitSeg → ℝ)) Set.univ =
        unitSegLebesgue Set.univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
    rw [← h1, map_unitSegLebesgue, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

private lemma integral_unitSegLebesgue_val (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Icc 0 1)) :
    ∫ y : UnitSeg, f y.1 ∂unitSegLebesgue = ∫ y in (0 : ℝ)..1, f y := by
  have hf_map : AEStronglyMeasurable f (unitSegLebesgue.map (Subtype.val : UnitSeg → ℝ)) := by
    rw [map_unitSegLebesgue]
    exact hf.aestronglyMeasurable
  have h1 : ∫ y : UnitSeg, f y.1 ∂unitSegLebesgue =
      ∫ y in Set.Icc (0 : ℝ) 1, f y := by
    rw [← map_unitSegLebesgue, integral_map measurable_subtype_coe.aemeasurable hf_map]
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Smooth state- and action-dependent transition density on $[0, 1]^3$. -/
def smoothTiltDensity (q : UnitSeg × UnitSeg) (y : UnitSeg) : ℝ :=
  1 + (1 / 2) * (q.1.1 - 1 / 2) * (q.2.1 - 1 / 2) * (y.1 - 1 / 2)

private lemma smoothTiltDensity_bounds (q : UnitSeg × UnitSeg) (y : UnitSeg) :
    1 / 2 ≤ smoothTiltDensity q y ∧ smoothTiltDensity q y ≤ 2 := by
  have hx : |q.1.1 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [q.1.2.1, q.1.2.2]
  have ha : |q.2.1 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [q.2.2.1, q.2.2.2]
  have hy : |y.1 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [y.2.1, y.2.2]
  have hprod : |(1 / 2 : ℝ) * (q.1.1 - 1 / 2) * (q.2.1 - 1 / 2) * (y.1 - 1 / 2)| ≤ 1 / 16 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc
      (1 / 2 : ℝ) * |q.1.1 - 1 / 2| * |q.2.1 - 1 / 2| * |y.1 - 1 / 2|
        ≤ (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2) := by gcongr
      _ = 1 / 16 := by norm_num
  have habs := abs_le.mp hprod
  unfold smoothTiltDensity
  constructor <;> linarith

private lemma integral_smoothTiltDensity_eq_one (q : UnitSeg × UnitSeg) :
    ∫ y : UnitSeg, smoothTiltDensity q y ∂unitSegLebesgue = 1 := by
  let α : ℝ := (1 / 2) * (q.1.1 - 1 / 2) * (q.2.1 - 1 / 2)
  have heq : (fun y : UnitSeg ↦ smoothTiltDensity q y) =
      fun y : UnitSeg ↦ 1 + α * (y.1 - 1 / 2) := by
    ext y; unfold smoothTiltDensity; rfl
  have hint_y : Integrable (fun y : UnitSeg ↦ y.1) unitSegLebesgue :=
    Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]
        exact y.2.2)
  have hint_sub_fn : Integrable (fun y : UnitSeg ↦ α * (y.1 - 1 / 2)) unitSegLebesgue :=
    (hint_y.sub (integrable_const (1 / 2))).const_mul α
  rw [heq, integral_add (integrable_const 1) hint_sub_fn,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hint_sub : ∫ y : UnitSeg, (y.1 - 1 / 2) ∂unitSegLebesgue = 0 := by
    rw [integral_unitSegLebesgue_val (fun z : ℝ ↦ z - 1 / 2)
      ((continuous_id.sub continuous_const).integrableOn_Icc),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦ y).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
      integral_id, intervalIntegral.integral_const]
    norm_num
  rw [hint_sub, mul_zero, add_zero]

private lemma integral_const_unitSeg (c : ℝ) :
    ∫ _ : UnitSeg, c ∂unitSegLebesgue = c := by
  simp

/-- Controlled Markov kernel on $[0, 1]$ with density `smoothTiltDensity` against
`unitSegLebesgue`. -/
def smoothTiltKernel : Kernel (UnitSeg × UnitSeg) UnitSeg :=
  (Kernel.const (UnitSeg × UnitSeg) unitSegLebesgue).withDensity
    (fun q y ↦ ENNReal.ofReal (smoothTiltDensity q y))

private lemma measurable_smoothTiltDensity :
    Measurable (Function.uncurry smoothTiltDensity) := by
  unfold Function.uncurry smoothTiltDensity
  fun_prop

private lemma measurable_ennreal_smoothTiltDensity :
    Measurable (Function.uncurry fun q y ↦ ENNReal.ofReal (smoothTiltDensity q y)) :=
  ENNReal.measurable_ofReal.comp measurable_smoothTiltDensity

instance instIsMarkovKernelSmoothTiltKernel :
    IsMarkovKernel smoothTiltKernel where
  isProbabilityMeasure q := by
    refine ⟨?_⟩
    unfold smoothTiltKernel
    rw [Kernel.withDensity_apply' _ measurable_ennreal_smoothTiltDensity,
      Kernel.const_apply, setLIntegral_univ]
    have hnn : 0 ≤ᵐ[unitSegLebesgue] smoothTiltDensity q :=
      ae_of_all _ fun y ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (smoothTiltDensity_bounds q y).1
    have hint : Integrable (smoothTiltDensity q) unitSegLebesgue :=
      Integrable.of_bound
        (measurable_smoothTiltDensity.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        2 (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (smoothTiltDensity_bounds q y).1)]
          exact (smoothTiltDensity_bounds q y).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_smoothTiltDensity_eq_one q, ENNReal.ofReal_one]

/-- Verification that `(smoothTiltKernel, unitSegLebesgue, smoothTiltDensity, 2)` satisfies
`(A.3)`. -/
lemma satisfiesA3_smoothTiltKernel :
    SatisfiesA3 smoothTiltKernel unitSegLebesgue smoothTiltDensity 2 where
  isProb := instIsProbabilityMeasureUnitSegLebesgue
  M_pos := by norm_num
  measurable_density := measurable_smoothTiltDensity
  continuous_density y := by
    unfold smoothTiltDensity
    fun_prop
  density_lower q y := by
    simpa using (smoothTiltDensity_bounds q y).1
  density_upper q y := (smoothTiltDensity_bounds q y).2
  kernel_eq q B hB := by
    unfold smoothTiltKernel
    rw [Kernel.withDensity_apply' _ measurable_ennreal_smoothTiltDensity, Kernel.const_apply]

/-- Non-constant continuous reward $c(x, a) = x a$ on $[0, 1]^2$. -/
def prodUnitReward : (UnitSeg × UnitSeg) →ᵇ ℝ where
  toFun q := q.1.1 * q.2.1
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2, fun q₁ q₂ ↦ by
    have h1 : 0 ≤ q₁.1.1 * q₁.2.1 ∧ q₁.1.1 * q₁.2.1 ≤ 1 :=
      ⟨mul_nonneg q₁.1.2.1 q₁.2.2.1,
        (mul_le_mul q₁.1.2.2 q₁.2.2.2 q₁.2.2.1 zero_le_one).trans_eq (one_mul 1)⟩
    have h2 : 0 ≤ q₂.1.1 * q₂.2.1 ∧ q₂.1.1 * q₂.2.1 ≤ 1 :=
      ⟨mul_nonneg q₂.1.2.1 q₂.2.2.1,
        (mul_le_mul q₂.1.2.2 q₂.2.2.2 q₂.2.2.1 zero_le_one).trans_eq (one_mul 1)⟩
    rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩

private instance instTietzeExtensionUnitSeg : TietzeExtension.{0, 0} UnitSeg :=
  TopologicalSpace.tietzeExtension_unitInterval

/-- **Joint intended-domain non-vacuity**: on the continuous state and compact convex control
spaces $E = U = [0, 1]$ (which satisfy `[TietzeExtension U]`), with Lebesgue reference measure
$\eta = \mathrm{Leb}|_{[0, 1]}$, non-degenerate state- and action-dependent density
$p((x, a), y) = 1 + \frac{1}{2}(x - \frac{1}{2})(a - \frac{1}{2})(y - \frac{1}{2})$,
non-constant reward $c(x, a) = x a$, and hyperbolic discount $\phi(i) = (1 + i)^{-1}$, all
standing and regime hypotheses of the paper (`(A.1)`, `(A.2)`, `(A.3)`, uniform and single-action
`(B.1)`, small-risk `(B.2)` for $\gamma = 1/2$, general discounting, and `[TietzeExtension U]`)
hold simultaneously, and `thm5` applies cleanly. -/
theorem intended_domain_nonvacuous :
    TietzeExtension.{0, 0} UnitSeg ∧
    SatisfiesA3 smoothTiltKernel unitSegLebesgue smoothTiltDensity 2 ∧
    SatisfiesA1 smoothTiltKernel (ProbabilityTheory.dobrushinCoeff smoothTiltKernel) ∧
    SatisfiesA2 smoothTiltKernel ∧
    SatisfiesB1Uniform smoothTiltKernel 4 ∧
    SatisfiesB1 smoothTiltKernel 4 ∧
    SatisfiesB2 prodUnitReward (ProbabilityTheory.dobrushinCoeff smoothTiltKernel) (1 / 2) ∧
    IsGeneralDiscount (hyperbolicDiscount 1 1) ∧
    smoothTiltDensity (unitSegZero, unitSegZero) unitSegZero ≠
      smoothTiltDensity (unitSegOne, unitSegOne) unitSegOne ∧
    prodUnitReward (unitSegZero, unitSegZero) ≠ prodUnitReward (unitSegOne, unitSegOne) ∧
    Tendsto (fun γ : ℝ ↦ riskDiscountedValue smoothTiltKernel (hyperbolicDiscount 1 1)
      prodUnitReward γ 0 unitSegZero) (𝓝[<] 0)
      (𝓝 (avgValue smoothTiltKernel prodUnitReward unitSegZero)) := by
  have hA3 : SatisfiesA3 smoothTiltKernel unitSegLebesgue smoothTiltDensity 2 :=
    satisfiesA3_smoothTiltKernel
  have hA1 : SatisfiesA1 smoothTiltKernel (ProbabilityTheory.dobrushinCoeff smoothTiltKernel) :=
    hA3.satisfiesA1
  have hA2 : SatisfiesA2 smoothTiltKernel := hA3.satisfiesA2
  have hB1U : SatisfiesB1Uniform smoothTiltKernel 4 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using SatisfiesA3.satisfiesB1Uniform_sq hA3
  have hB1 : SatisfiesB1 smoothTiltKernel 4 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using SatisfiesA3.satisfiesB1_sq hA3
  have hφ : IsGeneralDiscount (hyperbolicDiscount 1 1) :=
    hyperbolicDiscount_isGeneralDiscount zero_lt_one zero_lt_one le_rfl
  have hB2 : SatisfiesB2 prodUnitReward
      (ProbabilityTheory.dobrushinCoeff smoothTiltKernel) (1 / 2) := by
    rw [SatisfiesB2_def]
    have hΔ_le : ProbabilityTheory.dobrushinCoeff smoothTiltKernel ≤ 1 / 2 := by
      have h1 := hA3.dobrushinCoeff_le
      linarith
    have hspan_le :
        rawSpan (fun q : UnitSeg × UnitSeg ↦ (1 / 2 : ℝ) * prodUnitReward q) ≤ 1 / 2 := by
      refine rawSpan_le_of_forall_sub_le fun q₁ q₂ ↦ ?_
      have h1 : 0 ≤ prodUnitReward q₁ ∧ prodUnitReward q₁ ≤ 1 :=
        ⟨mul_nonneg q₁.1.2.1 q₁.2.2.1,
          (mul_le_mul q₁.1.2.2 q₁.2.2.2 q₁.2.2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have h2 : 0 ≤ prodUnitReward q₂ ∧ prodUnitReward q₂ ≤ 1 :=
        ⟨mul_nonneg q₂.1.2.1 q₂.2.2.1,
          (mul_le_mul q₂.1.2.2 q₂.2.2.2 q₂.2.2.1 zero_le_one).trans_eq (one_mul 1)⟩
      linarith
    have hexp_lt :
        Real.exp (rawSpan (fun q : UnitSeg × UnitSeg ↦ (1 / 2 : ℝ) * prodUnitReward q)) < 2 := by
      have h1 : Real.exp (rawSpan (fun q : UnitSeg × UnitSeg ↦ (1 / 2 : ℝ) * prodUnitReward q)) ≤
          Real.exp (1 / 2) := Real.exp_le_exp.mpr hspan_le
      have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
        linarith [Real.exp_one_lt_d9]
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    nlinarith [hA1.nonneg,
      Real.exp_pos (rawSpan (fun q : UnitSeg × UnitSeg ↦ (1 / 2 : ℝ) * prodUnitReward q))]
  have hp0_val : smoothTiltDensity (unitSegZero, unitSegZero) unitSegZero = 15 / 16 := by
    unfold smoothTiltDensity unitSegZero; norm_num
  have hp1_val : smoothTiltDensity (unitSegOne, unitSegOne) unitSegOne = 17 / 16 := by
    unfold smoothTiltDensity unitSegOne; norm_num
  have hp_ne : smoothTiltDensity (unitSegZero, unitSegZero) unitSegZero ≠
      smoothTiltDensity (unitSegOne, unitSegOne) unitSegOne := by
    rw [hp0_val, hp1_val]; norm_num
  have hc0_val : prodUnitReward (unitSegZero, unitSegZero) = 0 := by
    simp [prodUnitReward, unitSegZero]
  have hc1_val : prodUnitReward (unitSegOne, unitSegOne) = 1 := by
    simp [prodUnitReward, unitSegOne]
  have hc_ne : prodUnitReward (unitSegZero, unitSegZero) ≠
      prodUnitReward (unitSegOne, unitSegOne) := by
    rw [hc0_val, hc1_val]; norm_num
  exact ⟨inferInstance, hA3, hA1, hA2, hB1U, hB1, hB2, hφ, hp_ne, hc_ne,
    (thm5 hA3 hφ prodUnitReward 0 unitSegZero).1⟩

end NonVacuity

/-! ### 2. Counterexample 1: Missing $\|c\|_{sp}$ Factor in Corollaries 1 & 3 -/

section Erratum1

/-- Uniform 2-state Markov kernel on `Bool` ($\Delta = 0$). -/
def uniformBoolKernel : Kernel (Bool × Unit) Bool :=
  Kernel.const (Bool × Unit) ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false)

instance instIsMarkovKernelUniformBoolKernel :
    IsMarkovKernel uniformBoolKernel where
  isProbabilityMeasure _ := by
    refine ⟨?_⟩
    unfold uniformBoolKernel
    rw [Kernel.const_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Bounded continuous reward $c(x, ()) = 10 \cdot \mathbf{1}_{x = \mathrm{true}}$ on `Bool`. -/
def boolScaleReward : (Bool × Unit) →ᵇ ℝ where
  toFun q := if q.1 then 10 else 0
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := ⟨10, fun q₁ q₂ ↦ by
    cases q₁.1 <;> cases q₂.1 <;> simp [Real.dist_eq]⟩

/-- **Erratum 1 counterexample (`Ge.tex`, Corollaries 1 & 3, lines 188 & 286)**: on
$E = \mathrm{Bool}$, $U = \mathrm{Unit}$, uniform kernel $\mathbb{P}(x, \cdot) =
\frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ ($\Delta = 0$, so `(A.1)`
and `(A.2)` hold), and reward $c(x, ()) = 10 \cdot \mathbf{1}_{x = \mathrm{true}}$
($\|c\|_{sp} = 10$), every solution $(w, \lambda)$ to the Poisson equation has
$\|w\|_{sp} = 10 > 1 = (1 - \Delta)^{-1}$, whereas the corrected bound is
$\|c\|_{sp} / (1 - \Delta) = 10$. -/
theorem erratum_cor1_cor3_unnormalized_span :
    SatisfiesA1 uniformBoolKernel 0 ∧
    SatisfiesA2 uniformBoolKernel ∧
    ∀ (w : Bool → ℝ) (lam : ℝ),
      (∀ x : Bool,
        w x = boolScaleReward (x, ()) - lam + ∫ y, w y ∂uniformBoolKernel (x, ())) →
      1 / (1 - 0) < rawSpan w ∧ rawSpan w ≤ rawSpan boolScaleReward / (1 - 0) := by
  have hA1 : SatisfiesA1 uniformBoolKernel 0 := by
    refine ⟨le_rfl, zero_lt_one,
      le_antisymm ?_ (ProbabilityTheory.dobrushinCoeff_nonneg uniformBoolKernel)⟩
    rw [ProbabilityTheory.dobrushinCoeff_def]
    refine ENNReal.toReal_le_of_le_ofReal le_rfl ?_
    rw [ProbabilityTheory.ennrealDobrushinCoeff_def]
    refine iSup₂_le fun q₁ q₂ ↦ iSup₂_le fun D _ ↦ ?_
    have hq : uniformBoolKernel q₁ = uniformBoolKernel q₂ := rfl
    rw [hq, tsub_self]
    simp
  have hA2 : SatisfiesA2 uniformBoolKernel := fun _ ↦ continuous_of_discreteTopology
  refine ⟨hA1, hA2, fun w lam hpois ↦ ?_⟩
  have hpt : uniformBoolKernel (true, ()) = uniformBoolKernel (false, ()) := rfl
  have hdiff : w true - w false = 10 := by
    have ht := hpois true
    have hf := hpois false
    rw [hpt] at ht
    simp only [boolScaleReward, BoundedContinuousFunction.coe_mk, ↓reduceIte,
      Bool.false_eq_true] at ht hf
    linarith
  have hbddA : BddAbove (Set.range w) := Set.Finite.bddAbove (Set.finite_range w)
  have hbddB : BddBelow (Set.range w) := Set.Finite.bddBelow (Set.finite_range w)
  have hsup : ⨆ z : Bool, w z = w true := by
    refine le_antisymm (ciSup_le fun z ↦ by cases z <;> linarith) (le_ciSup hbddA true)
  have hinf : ⨅ z : Bool, w z = w false := by
    refine le_antisymm (ciInf_le hbddB false) (le_ciInf fun z ↦ by cases z <;> linarith)
  have hspan_w : rawSpan w = 10 := by
    rw [rawSpan_def, hsup, hinf, hdiff]
  have hspan_c : rawSpan boolScaleReward = 10 := by
    have hbddAc : BddAbove (Set.range boolScaleReward) := boolScaleReward.isBounded_range.bddAbove
    have hbddBc : BddBelow (Set.range boolScaleReward) := boolScaleReward.isBounded_range.bddBelow
    have hsupc : ⨆ q : Bool × Unit, boolScaleReward q = 10 := by
      refine le_antisymm (ciSup_le fun q ↦ by
        rcases q with ⟨_ | _, _⟩ <;> simp [boolScaleReward])
        (le_ciSup_of_le hbddAc (true, ()) (by simp [boolScaleReward]))
    have hinfc : ⨅ q : Bool × Unit, boolScaleReward q = 0 := by
      refine le_antisymm (ciInf_le_of_le hbddBc (false, ()) (by simp [boolScaleReward]))
        (le_ciInf fun q ↦ by rcases q with ⟨_ | _, _⟩ <;> simp [boolScaleReward])
    rw [rawSpan_def, hsupc, hinfc]; norm_num
  rw [hspan_w, hspan_c]
  constructor <;> norm_num

end Erratum1

/-! ### 3. Counterexample 2: Disconnected Action Space $U = \{0, 1\} \subset \mathbb{R}$ -/

section Erratum2

/-- Compact disconnected 2-point metric action space $\{0, 1\} \subset \mathbb{R}$. -/
abbrev TwoPt : Type := ({(0 : ℝ), 1} : Set ℝ)

/-- Action $0 \in \{0, 1\}$. -/
def twoPtZero : TwoPt := ⟨0, by simp⟩

/-- Action $1 \in \{0, 1\}$. -/
def twoPtOne : TwoPt := ⟨1, by simp⟩

private instance instCompactSpaceTwoPt : CompactSpace TwoPt :=
  isCompact_iff_compactSpace.mp (((Set.finite_singleton (1 : ℝ)).insert 0).isCompact)

private instance instDiscreteTopologyTwoPt : DiscreteTopology TwoPt :=
  Finite.instDiscreteTopology

/-- I.i.d. Lebesgue transition kernel on $[0, 1] \times \{0, 1\}$. -/
def iidUnitSegKernel : Kernel (UnitSeg × TwoPt) UnitSeg :=
  Kernel.const (UnitSeg × TwoPt) unitSegLebesgue

instance instIsMarkovKernelIidUnitSegKernel :
    IsMarkovKernel iidUnitSegKernel where
  isProbabilityMeasure _ := instIsProbabilityMeasureUnitSegLebesgue

/-- Continuous signed reward $c(x, 1) = 2x - 1$, $c(x, 0) = 1 - 2x$. -/
def signAbsReward : (UnitSeg × TwoPt) →ᵇ ℝ where
  toFun q := if q.2 = twoPtOne then (2 * q.1.1 - 1) else (1 - 2 * q.1.1)
  continuous_toFun := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro q hq
    have hcl : IsClopen {p : UnitSeg × TwoPt | p.2 = twoPtOne} :=
      (isClopen_discrete ({twoPtOne} : Set TwoPt)).preimage continuous_snd
    rw [hcl.frontier_eq] at hq
    exact False.elim hq
  map_bounded' := ⟨2, fun q₁ q₂ ↦ by
    rcases q₁ with ⟨x₁, ⟨a₁, ha₁⟩⟩
    rcases q₂ with ⟨x₂, ⟨a₂, ha₂⟩⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;>
      simp only [twoPtOne, Subtype.mk.injEq, zero_ne_one, ↓reduceIte,
        Real.dist_eq, abs_le] <;>
      constructor <;> linarith [x₁.2.1, x₁.2.2, x₂.2.1, x₂.2.2]⟩

private instance instConnectedSpaceUnitSeg : ConnectedSpace UnitSeg :=
  Subtype.connectedSpace ⟨(isConnected_Icc zero_le_one).1, (isConnected_Icc zero_le_one).2⟩

/-- **Erratum 2 counterexample (`Ge.tex`, Proposition 1 line 334, Proposition 5 line 591,
Theorem 5 line 709)**: on the connected compact Polish state space $E = [0, 1]$ and compact
disconnected metric action space $U = \{0, 1\} \subset \mathbb{R}$, with i.i.d. Lebesgue kernel
$\mathbb{P}^a(x, \cdot) = \mathrm{Leb}|_{[0,1]}$ (satisfying `(A.3)` with $M = 1$) and continuous
reward $c(x, 1) = 2x - 1$ and $c(x, 0) = 1 - 2x$, every continuous stationary policy
$u \in C(E, U)$ is constant with $\lambda^u = 0$, whereas the measurable stationary policy
$u^*(x) = \mathbf{1}_{1/2 \le x}$ achieves $\lambda \ge 1/2 > 0$. Hence Proposition 1 (and
likewise Proposition 5 and Theorem 5 for $\gamma < 0$) fails without `[TietzeExtension U]`. -/
theorem erratum_prop1_prop5_thm5_disconnected_control :
    SatisfiesA3 iidUnitSegKernel unitSegLebesgue (fun _ _ ↦ 1) 1 ∧
    (⨆ u : C(UnitSeg, TwoPt),
      avgReward iidUnitSegKernel signAbsReward unitSegZero
        (AdmissibleStrategy.ofStationary u u.continuous.measurable)) <
      avgValue iidUnitSegKernel signAbsReward unitSegZero := by
  have hA3 : SatisfiesA3 iidUnitSegKernel unitSegLebesgue (fun _ _ ↦ 1) 1 :=
    { isProb := instIsProbabilityMeasureUnitSegLebesgue
      M_pos := zero_lt_one
      measurable_density := measurable_const
      continuous_density := fun _ ↦ continuous_const
      density_lower := fun _ _ ↦ by norm_num
      density_upper := fun _ _ ↦ le_rfl
      kernel_eq := fun q B hB ↦ by
        unfold iidUnitSegKernel
        rw [Kernel.const_apply, ENNReal.ofReal_one, setLIntegral_one] }
  have hA1 := hA3.satisfiesA1
  have hint_2id : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ ↦ 2 * z) volume a b := fun a b ↦
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hcont_zero : ∀ u : C(UnitSeg, TwoPt),
      avgReward iidUnitSegKernel signAbsReward unitSegZero
        (AdmissibleStrategy.ofStationary u u.continuous.measurable) = 0 := by
    intro u
    have hconst : u = ContinuousMap.const UnitSeg (u unitSegZero) := by
      ext y
      have hcl : IsClopen {x : UnitSeg | u x = u unitSegZero} :=
        (isClopen_discrete ({u unitSegZero} : Set TwoPt)).preimage u.continuous
      have huniv : {x : UnitSeg | u x = u unitSegZero} = Set.univ :=
        hcl.eq_univ ⟨unitSegZero, rfl⟩
      exact congrArg Subtype.val (Set.eq_univ_iff_forall.mp huniv y)
    have h_int_eq : ∀ b : TwoPt, ∫ y : UnitSeg, signAbsReward (y, b) ∂unitSegLebesgue = 0 := by
      rintro ⟨b, hb⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · have heq :
            (fun y : UnitSeg ↦ signAbsReward (y, ⟨0, hb⟩)) = fun y : UnitSeg ↦ 1 - 2 * y.1 := by
          ext y; simp [signAbsReward, twoPtOne]
        rw [heq, integral_unitSegLebesgue_val (fun z : ℝ ↦ 1 - 2 * z)
          ((continuous_const.sub (continuous_const.mul continuous_id)).integrableOn_Icc),
          intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) (hint_2id 0 1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        norm_num
      · have heq :
            (fun y : UnitSeg ↦ signAbsReward (y, ⟨1, hb⟩)) = fun y : UnitSeg ↦ 2 * y.1 - 1 := by
          ext y; simp [signAbsReward, twoPtOne]
        rw [heq, integral_unitSegLebesgue_val (fun z : ℝ ↦ 2 * z - 1)
          (((continuous_const.mul continuous_id).sub continuous_const).integrableOn_Icc),
          intervalIntegral.integral_sub (hint_2id 0 1) (continuous_const.intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
        norm_num
    obtain ⟨w, lam, _, hpois, hval⟩ := cor3 hA1 signAbsReward u u.continuous.measurable
    rw [(hval unitSegZero).1]
    have h_int_const : ∫ y : UnitSeg, signAbsReward (y, u unitSegZero) ∂unitSegLebesgue = 0 :=
      h_int_eq (u unitSegZero)
    have hint_pois : ∫ y : UnitSeg, w y ∂unitSegLebesgue =
        ∫ y : UnitSeg,
          (signAbsReward (y, u y) - lam + ∫ z : UnitSeg, w z ∂iidUnitSegKernel (y, u y))
          ∂unitSegLebesgue :=
      integral_congr_ae (ae_of_all _ hpois)
    have h_rhs_eq :
        ∫ y : UnitSeg,
          (signAbsReward (y, u y) - lam + ∫ z : UnitSeg, w z ∂iidUnitSegKernel (y, u y))
          ∂unitSegLebesgue =
        (∫ y : UnitSeg, signAbsReward (y, u unitSegZero) ∂unitSegLebesgue) - lam +
          ∫ z : UnitSeg, w z ∂unitSegLebesgue := by
      have heq_fn :
          (fun y : UnitSeg ↦
            signAbsReward (y, u y) - lam + ∫ z : UnitSeg, w z ∂iidUnitSegKernel (y, u y)) =
          fun y : UnitSeg ↦
            signAbsReward (y, u unitSegZero) + (-lam + ∫ z : UnitSeg, w z ∂unitSegLebesgue) := by
        ext y
        have huy : u y = u unitSegZero := by rw [hconst]; rfl
        have hPy : iidUnitSegKernel (y, u unitSegZero) = unitSegLebesgue := rfl
        rw [huy, hPy]
        ring
      have hint_u0 :
          Integrable (fun y : UnitSeg ↦ signAbsReward (y, u unitSegZero)) unitSegLebesgue :=
        (signAbsReward.compContinuous ⟨fun y ↦ (y, u unitSegZero), by fun_prop⟩).integrable
          (μ := unitSegLebesgue)
      rw [heq_fn, integral_add hint_u0 (integrable_const (μ := unitSegLebesgue) _),
        integral_const_unitSeg]
      ring
    rw [h_rhs_eq, h_int_const] at hint_pois
    linarith
  have hsup_zero :
      (⨆ u : C(UnitSeg, TwoPt),
        avgReward iidUnitSegKernel signAbsReward unitSegZero
          (AdmissibleStrategy.ofStationary u u.continuous.measurable)) = 0 := by
    have : Nonempty C(UnitSeg, TwoPt) := ⟨ContinuousMap.const UnitSeg twoPtZero⟩
    simp_rw [hcont_zero]
    exact ciSup_const
  let u_star : UnitSeg → TwoPt := fun x ↦ if 1 / 2 ≤ x.1 then twoPtOne else twoPtZero
  have hu_star_meas : Measurable u_star :=
    Measurable.ite (measurableSet_Ici.preimage measurable_subtype_coe)
      measurable_const measurable_const
  have h_int_cstar : ∫ y : UnitSeg, signAbsReward (y, u_star y) ∂unitSegLebesgue = 1 / 2 := by
    have heq_abs :
        (fun y : UnitSeg ↦ signAbsReward (y, u_star y)) = fun y : UnitSeg ↦ |2 * y.1 - 1| := by
      ext y
      dsimp only [u_star, signAbsReward, BoundedContinuousFunction.coe_mk]
      split_ifs with hy
      · exact (abs_of_nonneg (by linarith : 0 ≤ 2 * y.1 - 1)).symm
      · simp_all
      · exfalso
        have h01 : twoPtZero = twoPtOne := by assumption
        exact zero_ne_one (congrArg Subtype.val h01)
      · rw [abs_of_neg (by linarith : 2 * y.1 - 1 < 0)]
        ring
    have hcont_abs : Continuous (fun z : ℝ ↦ |2 * z - 1|) :=
      ((continuous_const.mul continuous_id).sub continuous_const).abs
    rw [heq_abs, integral_unitSegLebesgue_val (fun z : ℝ ↦ |2 * z - 1|)
      hcont_abs.integrableOn_Icc]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (hcont_abs.intervalIntegrable 0 (1 / 2))
      (hcont_abs.intervalIntegrable (1 / 2) 1)
    rw [← hsplit]
    have hleft :
        ∫ z in (0 : ℝ)..(1 / 2), |2 * z - 1| = ∫ z in (0 : ℝ)..(1 / 2), (1 - 2 * z) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [abs_of_nonpos (by linarith [(Set.mem_Icc.mp hz).2])]
      ring
    have hright :
        ∫ z in (1 / 2 : ℝ)..1, |2 * z - 1| = ∫ z in (1 / 2 : ℝ)..1, (2 * z - 1) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      exact abs_of_nonneg (by linarith [(Set.mem_Icc.mp hz).1])
    rw [hleft, hright,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (1 / 2))
        (hint_2id 0 (1 / 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_sub (hint_2id (1 / 2) 1)
        (continuous_const.intervalIntegrable (1 / 2) 1),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  have hval_ge : 1 / 2 ≤ avgValue iidUnitSegKernel signAbsReward unitSegZero := by
    obtain ⟨w_v, lam_v, _, _, _, hbell_v, _, hval_v⟩ :=
      cor1 hA1 hA3.satisfiesA2 signAbsReward
    rw [(hval_v unitSegZero).1]
    have hpt_le : ∀ y : UnitSeg,
        signAbsReward (y, u_star y) + (-lam_v + ∫ z : UnitSeg, w_v z ∂unitSegLebesgue) ≤ w_v y := by
      intro y
      have hbell := hbell_v y
      let f : TwoPt → ℝ := fun a ↦
        signAbsReward (y, a) - lam_v + ∫ z : UnitSeg, w_v z ∂iidUnitSegKernel (y, a)
      have hsup_ge : f (u_star y) ≤ ⨆ a : TwoPt, f a :=
        le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) (u_star y)
      dsimp only [f] at hsup_ge
      have hPy : iidUnitSegKernel (y, u_star y) = unitSegLebesgue := rfl
      rw [hPy] at hsup_ge
      linarith
    have hint_cs : Integrable (fun y : UnitSeg ↦ signAbsReward (y, u_star y)) unitSegLebesgue :=
      Integrable.of_bound
        ((signAbsReward.continuous.measurable.comp
          (measurable_id.prodMk hu_star_meas)).aestronglyMeasurable)
        ‖signAbsReward‖ (ae_of_all _ fun y ↦ signAbsReward.norm_coe_le_norm _)
    have hint_wv : Integrable (fun y : UnitSeg ↦ w_v y) unitSegLebesgue :=
      w_v.integrable (μ := unitSegLebesgue)
    have hint_le :
        ∫ y : UnitSeg,
          (signAbsReward (y, u_star y) + (-lam_v + ∫ z : UnitSeg, w_v z ∂unitSegLebesgue))
          ∂unitSegLebesgue ≤
        ∫ y : UnitSeg, w_v y ∂unitSegLebesgue :=
      integral_mono (hint_cs.add (integrable_const (μ := unitSegLebesgue) _)) hint_wv hpt_le
    rw [integral_add hint_cs (integrable_const (μ := unitSegLebesgue) _),
      integral_const_unitSeg, h_int_cstar] at hint_le
    linarith
  refine ⟨hA3, ?_⟩
  rw [hsup_zero]
  exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le hval_ge

end Erratum2

/-! ### 4. Counterexample 3: Single-Action `(B.1)` in Proposition 4 & Corollary 7 -/

section Erratum3

/-- 3-state controlled Markov kernel $\mathbb{P}^a(x, \cdot) = \frac{1}{2}\delta_0 +
\frac{1}{2}\delta_a$. -/
def threeStateKernel : Kernel (Fin 3 × Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun q : Fin 3 × Fin 3 ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac q.2

instance instIsMarkovKernelThreeStateKernel :
    IsMarkovKernel threeStateKernel where
  isProbabilityMeasure q := by
    refine ⟨?_⟩
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac q.2) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Bounded continuous reward $c(x, a) = \frac{1}{2} \mathbf{1}_{a = 2}$ on `Fin 3 × Fin 3`. -/
def stateTwoReward : (Fin 3 × Fin 3) →ᵇ ℝ where
  toFun q := if q.2 = 2 then 1 / 2 else 0
  continuous_toFun := continuous_of_discreteTopology
  map_bounded' := ⟨1 / 2, fun q₁ q₂ ↦ by
    fin_cases q₁ <;> fin_cases q₂ <;> simp [Real.dist_eq]⟩

/-- **Erratum 3 counterexample (`Ge.tex`, Proposition 4 line 555 & Corollary 7 line 776)**:
on $E = U = \mathrm{Fin}\,3$ with $\mathbb{P}^a(x, \cdot) = \frac{1}{2}\delta_0 +
\frac{1}{2}\delta_a$, condition `(A.1)` holds ($\Delta = 1/2$) and single-action condition `(B.1)`
(`Ge.tex`, line 440) holds with $K = 1$ ($\ln K = 0$) because $\mathbb{P}^a(x, \cdot)$ is
independent of $x$. Yet for $\gamma = 1$, $u(x) = x$, and $c(x, a) = \frac{1}{2}\mathbf{1}_{a = 2}$
($\|\gamma c\|_{sp} + \ln K = 1/2$), the normalized stationary multiplicative Poisson solution
($\inf_y w(y) = 0$) satisfies $w(2) > 1 > 1/2$. -/
theorem erratum_prop4_cor7_nonuniform_B1 :
    SatisfiesA1 threeStateKernel (1 / 2) ∧
    SatisfiesB1 threeStateKernel 1 ∧
    ∀ (w : Fin 3 → ℝ) (lam : ℝ),
      (⨅ y : Fin 3, w y = 0) →
      (∀ x : Fin 3,
        Real.exp (w x) =
          Real.exp (1 * stateTwoReward (x, (id : Fin 3 → Fin 3) x) - lam) *
            ∫ y, Real.exp (w y) ∂threeStateKernel (x, (id : Fin 3 → Fin 3) x)) →
      rawSpan (fun q : Fin 3 × Fin 3 ↦ (1 : ℝ) * stateTwoReward q) + Real.log 1 < rawSpan w := by
  have hP_eval : ∀ (q : Fin 3 × Fin 3) (D : Set (Fin 3)),
      threeStateKernel q D =
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac q.2) D := fun _ _ ↦ rfl
  have hA1 : SatisfiesA1 threeStateKernel (1 / 2) := by
    refine ⟨by norm_num, by norm_num, le_antisymm ?_ ?_⟩
    · rw [ProbabilityTheory.dobrushinCoeff_def]
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
      rw [ProbabilityTheory.ennrealDobrushinCoeff_def]
      refine iSup₂_le fun q₁ q₂ ↦ iSup₂_le fun D _ ↦ ?_
      change threeStateKernel q₁ D - threeStateKernel q₂ D ≤ ENNReal.ofReal (1 / 2)
      rw [hP_eval, hP_eval]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
      by_cases h0 : (0 : Fin 3) ∈ D <;> by_cases h1 : q₁.2 ∈ D <;> by_cases h2 : q₂.2 ∈ D <;>
        simp [h0, h1, h2]
    · have hsub : (threeStateKernel (0, 2) ({2} : Set (Fin 3))).toReal -
          (threeStateKernel (0, 1) ({2} : Set (Fin 3))).toReal ≤
          ProbabilityTheory.dobrushinCoeff threeStateKernel := by
        have h1 : threeStateKernel (0, 2) ({2} : Set (Fin 3)) -
            threeStateKernel (0, 1) ({2} : Set (Fin 3)) ≤
            ProbabilityTheory.ennrealDobrushinCoeff threeStateKernel := by
          rw [ProbabilityTheory.ennrealDobrushinCoeff_def]
          exact le_iSup_of_le (0, 2) (le_iSup_of_le (0, 1)
            (le_iSup_of_le ({2} : Set (Fin 3)) (le_iSup_of_le (measurableSet_singleton _) le_rfl)))
        have h2 := ENNReal.toReal_mono
          (ProbabilityTheory.ennrealDobrushinCoeff_ne_top threeStateKernel) h1
        rw [ENNReal.toReal_sub_of_le (by
          rw [hP_eval, hP_eval]
          simp) (measure_ne_top _ _), ← ProbabilityTheory.dobrushinCoeff_def] at h2
        exact h2
      have hval : (threeStateKernel (0, 2) ({2} : Set (Fin 3))).toReal -
          (threeStateKernel (0, 1) ({2} : Set (Fin 3))).toReal = 1 / 2 := by
        rw [hP_eval, hP_eval]
        simp
      linarith
  have hint_eval : ∀ (w : Fin 3 → ℝ) (q : Fin 3 × Fin 3),
      ∫ y : Fin 3, Real.exp (w y) ∂threeStateKernel q =
        (1 / 2) * Real.exp (w 0) + (1 / 2) * Real.exp (w q.2) := by
    intro w q
    change ∫ y : Fin 3, Real.exp (w y) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 3) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac q.2) = _
    rw [integral_add_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    · simp
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hB1 : SatisfiesB1 threeStateKernel 1 :=
    { one_le := le_rfl
      ratio_le := fun w x x' a ↦ by
        have hP : threeStateKernel (x, a) = threeStateKernel (x', a) := rfl
        change (∫ y, Real.exp (w y) ∂threeStateKernel (x, a)) /
          (∫ y, Real.exp (w y) ∂threeStateKernel (x', a)) ≤ 1
        rw [hP, div_self (by rw [hint_eval]; positivity)] }
  refine ⟨hA1, hB1, fun w lam hinf hpois ↦ ?_⟩
  have hp0 := hpois 0
  have hp1 := hpois 1
  have hp2 := hpois 2
  rw [hint_eval] at hp0 hp1 hp2
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  dsimp only [id_eq, stateTwoReward, BoundedContinuousFunction.coe_mk] at hp0 hp1 hp2
  simp only [h02, h12, ↓reduceIte, one_mul, zero_sub] at hp0 hp1 hp2
  have hlam : lam = 0 := by
    have h1 : Real.exp (w 0) = Real.exp (-lam) * Real.exp (w 0) := by linarith
    have h2 : Real.exp (-lam) = 1 :=
      mul_right_cancel₀ (Real.exp_pos (w 0)).ne' (by linarith)
    have h3 : -lam = 0 := Real.exp_injective (h2.trans Real.exp_zero.symm)
    linarith
  simp only [hlam, neg_zero, Real.exp_zero, one_mul] at hp1
  have hw1 : w 1 = w 0 := Real.exp_injective (by linarith)
  simp only [hlam, sub_zero] at hp2
  have he12_gt : 3 / 2 < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have he12_lt : Real.exp (1 / 2) < 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have hratio : 3 * Real.exp (w 0) < Real.exp (w 2) := by
    have h1 : (1 - (1 / 2) * Real.exp (1 / 2)) * Real.exp (w 2) =
        ((1 / 2) * Real.exp (1 / 2)) * Real.exp (w 0) := by linarith
    have hden_pos : 0 < 1 - (1 / 2) * Real.exp (1 / 2) := by linarith
    have hnum_gt : 3 * (1 - (1 / 2) * Real.exp (1 / 2)) < (1 / 2) * Real.exp (1 / 2) := by
      linarith
    nlinarith [Real.exp_pos (w 0), Real.exp_pos (w 2)]
  have hbddB : BddBelow (Set.range w) := Set.Finite.bddBelow (Set.finite_range w)
  have hbddA : BddAbove (Set.range w) := Set.Finite.bddAbove (Set.finite_range w)
  have hw0_eq : w 0 = 0 := by
    have hinf_eq : ⨅ y : Fin 3, w y = w 0 := by
      refine le_antisymm (ciInf_le hbddB 0) (le_ciInf fun y ↦ ?_)
      fin_cases y
      · exact le_rfl
      · exact hw1.ge
      · have h2 : Real.exp (w 0) ≤ Real.exp (w ⟨2, by decide⟩) := by
          change Real.exp (w 0) ≤ Real.exp (w 2)
          linarith [Real.exp_pos (w 0)]
        exact Real.exp_le_exp.mp h2
    linarith
  have hw2_gt : 1 < w 2 := by
    rw [hw0_eq, Real.exp_zero, mul_one] at hratio
    have he1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    exact Real.exp_lt_exp.mp (he1_lt.trans hratio)
  have hspan_c : rawSpan (fun q : Fin 3 × Fin 3 ↦ (1 : ℝ) * stateTwoReward q) = 1 / 2 := by
    have hbddAc : BddAbove (Set.range fun q : Fin 3 × Fin 3 ↦ (1 : ℝ) * stateTwoReward q) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hbddBc : BddBelow (Set.range fun q : Fin 3 × Fin 3 ↦ (1 : ℝ) * stateTwoReward q) :=
      Set.Finite.bddBelow (Set.finite_range _)
    have hsupc : ⨆ q : Fin 3 × Fin 3, (1 : ℝ) * stateTwoReward q = 1 / 2 := by
      refine le_antisymm (ciSup_le fun q ↦ by
        fin_cases q <;> simp [stateTwoReward])
        (le_ciSup_of_le hbddAc (0, 2) (by simp [stateTwoReward]))
    have hinfc : ⨅ q : Fin 3 × Fin 3, (1 : ℝ) * stateTwoReward q = 0 := by
      refine le_antisymm (ciInf_le_of_le hbddBc (0, 0) (by simp [stateTwoReward]))
        (le_ciInf fun q ↦ by fin_cases q <;> simp [stateTwoReward])
    rw [rawSpan_def, hsupc, hinfc]; norm_num
  have hw2_le_sup : w 2 ≤ ⨆ z : Fin 3, w z := le_ciSup hbddA 2
  rw [hspan_c, Real.log_one, add_zero, rawSpan_def]
  linarith

end Erratum3

end Papers.arxiv_2306_14224
