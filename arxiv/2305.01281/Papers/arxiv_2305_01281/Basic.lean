module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Importance-Weighted Least Squares Linear Aggregation: Foundations

Formalizes the statistical setup, regression functions, standing domain-adaptation assumptions
(covariate shift, bounded density ratio, bounded labels), and the Cucker–Smale and
importance-weighted excess-risk identities from `arXiv:2305.01281v1`.

## Main declarations
- `targetRisk`, `sourceRisk`: expected squared-loss target and source risks.
- `regressionFn`, `targetRegressionFn`, `sourceRegressionFn`: conditional-expectation regression
  functions `x ↦ ∫ y, y ∂(ρ.condKernel x)`.
- `HasCovariateShift`, `HasBoundedDensityRatio`, `HasBoundedLabels`: standing assumptions.
- `targetRisk_sub_eq_integral_sq`, `targetRisk_sub_eq_iw_integral_sq`: excess-risk and
  importance-weighted risk identities (`\label{eq:objective_wo_assumptions}`,
  `\label{eq:core_representation}`).

## Source correspondence
- Section 2 (`\label{sec:summary}`): setup, standing assumptions, Eqs. (1)–(2).
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

public section

section RisksAndRegression

section Risks

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup Y]

/-- Expected squared-loss target risk `∫ z, ‖f z.1 - z.2‖ ^ 2 ∂q` of `f : X → Y`. -/
noncomputable def targetRisk (q : Measure (X × Y)) (f : X → Y) : ℝ :=
  ∫ z : X × Y, ‖f z.1 - z.2‖ ^ 2 ∂q

theorem targetRisk_def (q : Measure (X × Y)) (f : X → Y) :
    targetRisk q f = ∫ z : X × Y, ‖f z.1 - z.2‖ ^ 2 ∂q := by
  rw [targetRisk]

/-- Target risk is always nonnegative. -/
theorem targetRisk_nonneg (q : Measure (X × Y)) (f : X → Y) : 0 ≤ targetRisk q f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected squared-loss source risk `∫ z, ‖f z.1 - z.2‖ ^ 2 ∂p` of `f : X → Y`. -/
noncomputable def sourceRisk (p : Measure (X × Y)) (f : X → Y) : ℝ :=
  ∫ z : X × Y, ‖f z.1 - z.2‖ ^ 2 ∂p

theorem sourceRisk_def (p : Measure (X × Y)) (f : X → Y) :
    sourceRisk p f = ∫ z : X × Y, ‖f z.1 - z.2‖ ^ 2 ∂p := by
  rw [sourceRisk]

/-- The source risk functional agrees definitionally with `targetRisk` for any joint measure. -/
theorem sourceRisk_eq_targetRisk (p : Measure (X × Y)) (f : X → Y) :
    sourceRisk p f = targetRisk p f := by
  rw [sourceRisk_def, targetRisk_def]

end Risks

section Regression

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [StandardBorelSpace Y]

/-- Conditional regression function `x ↦ ∫ y, y ∂(ρ.condKernel x)` of a finite joint measure. -/
noncomputable def regressionFn (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (x : X) : Y :=
  ∫ y, y ∂(ρ.condKernel x)

theorem regressionFn_def (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (x : X) :
    regressionFn ρ x = ∫ y, y ∂(ρ.condKernel x) := by
  rw [regressionFn]

/-- Target regression function `f_q(x) = ∫ y, y ∂(q.condKernel x)`. -/
noncomputable def targetRegressionFn (q : Measure (X × Y)) [IsFiniteMeasure q] (x : X) : Y :=
  regressionFn q x

theorem targetRegressionFn_def (q : Measure (X × Y)) [IsFiniteMeasure q] (x : X) :
    targetRegressionFn q x = regressionFn q x := by
  rw [targetRegressionFn]

/-- Source regression function `f_p(x) = ∫ y, y ∂(p.condKernel x)`. -/
noncomputable def sourceRegressionFn (p : Measure (X × Y)) [IsFiniteMeasure p] (x : X) : Y :=
  regressionFn p x

theorem sourceRegressionFn_def (p : Measure (X × Y)) [IsFiniteMeasure p] (x : X) :
    sourceRegressionFn p x = regressionFn p x := by
  rw [sourceRegressionFn]

end Regression

end RisksAndRegression

section Assumptions

section CovariateShift

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- **Covariate shift assumption**: the source and target conditional label distributions agree
`p.fst`-almost everywhere (`p(y | x) = q(y | x)`). -/
def HasCovariateShift (p q : Measure (X × Y)) [IsFiniteMeasure p] [IsFiniteMeasure q] : Prop :=
  ∀ᵐ x ∂p.fst, p.condKernel x = q.condKernel x

@[simp, grind =]
theorem hasCovariateShift_iff (p q : Measure (X × Y)) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    HasCovariateShift p q ↔ ∀ᵐ x ∂p.fst, p.condKernel x = q.condKernel x :=
  Iff.rfl

/-- Under covariate shift, `sourceRegressionFn p =ᵐ[p.fst] targetRegressionFn q`. -/
theorem HasCovariateShift.sourceRegressionFn_ae_eq [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p q : Measure (X × Y)} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hcs : HasCovariateShift p q) :
    ∀ᵐ x ∂p.fst, sourceRegressionFn p x = targetRegressionFn q x := by
  filter_upwards [hcs] with x hx
  rw [sourceRegressionFn_def, targetRegressionFn_def, regressionFn_def, regressionFn_def, hx]

end CovariateShift

section DensityRatio

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Bounded density ratio assumption**: `q.fst` has a measurable density `β : X → [0, B]`
with respect to `p.fst`. -/
def HasBoundedDensityRatio (p q : Measure (X × Y)) (β : X → ℝ) (B : ℝ) : Prop :=
  Measurable β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x ≤ B) ∧
    q.fst = p.fst.withDensity (fun x ↦ ENNReal.ofReal (β x))

theorem hasBoundedDensityRatio_iff (p q : Measure (X × Y)) (β : X → ℝ) (B : ℝ) :
    HasBoundedDensityRatio p q β B ↔
      Measurable β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x ≤ B) ∧
        q.fst = p.fst.withDensity (fun x ↦ ENNReal.ofReal (β x)) :=
  Iff.rfl

/-- When `X` is nonempty, `HasBoundedDensityRatio p q β B` implies `0 ≤ B`. -/
theorem HasBoundedDensityRatio.nonneg_B [Nonempty X] {p q : Measure (X × Y)} {β : X → ℝ} {B : ℝ}
    (hbdr : HasBoundedDensityRatio p q β B) : 0 ≤ B :=
  let ⟨x⟩ := ‹Nonempty X›
  (hbdr.2.1 x).trans (hbdr.2.2.1 x)

/-- Under `HasBoundedDensityRatio`, the target marginal `q.fst` is absolutely continuous with
respect to the source marginal `p.fst`. -/
theorem HasBoundedDensityRatio.absolutelyContinuous {p q : Measure (X × Y)} {β : X → ℝ} {B : ℝ}
    (hbdr : HasBoundedDensityRatio p q β B) : q.fst ≪ p.fst :=
  hbdr.2.2.2 ▸ withDensity_absolutelyContinuous p.fst _

/-- Importance-sampling change of variables `∫ x, φ x ∂q.fst = ∫ x, β x • φ x ∂p.fst`. -/
theorem HasBoundedDensityRatio.integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : Measure (X × Y)} {β : X → ℝ} {B : ℝ}
    (hbdr : HasBoundedDensityRatio p q β B) (φ : X → E) :
    ∫ x, φ x ∂q.fst = ∫ x, β x • φ x ∂p.fst := by
  rcases hbdr with ⟨hmeas, hnonneg, _, hwd⟩
  rw [hwd, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnonneg x)]

end DensityRatio

section BoundedLabels

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup Y]

/-- **Bounded labels assumption**: label norms are bounded by `y₀` almost surely under `ρ`. -/
def HasBoundedLabels (ρ : Measure (X × Y)) (y₀ : ℝ) : Prop :=
  ∀ᵐ z ∂ρ, ‖z.2‖ ≤ y₀

@[simp, grind =]
theorem hasBoundedLabels_iff (ρ : Measure (X × Y)) (y₀ : ℝ) :
    HasBoundedLabels ρ y₀ ↔ ∀ᵐ z ∂ρ, ‖z.2‖ ≤ y₀ :=
  Iff.rfl

/-- Disintegrating `HasBoundedLabels ρ y₀` gives `‖y‖ ≤ y₀` `ρ.condKernel x`-a.e. for
`ρ.fst`-a.e. `x`. -/
theorem HasBoundedLabels.ae_condKernel_norm_le [BorelSpace Y] [StandardBorelSpace Y]
    {ρ : Measure (X × Y)} [IsFiniteMeasure ρ] {y₀ : ℝ}
    (hbl : HasBoundedLabels ρ y₀) :
    ∀ᵐ x ∂ρ.fst, ∀ᵐ y ∂(ρ.condKernel x), ‖y‖ ≤ y₀ := by
  have ht : MeasurableSet {y : Y | y₀ < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hprod : Set.univ ×ˢ {y : Y | y₀ < ‖y‖} = {z : X × Y | y₀ < ‖z.2‖} := by
    ext z
    simp
  have hzero : ρ (Set.univ ×ˢ {y : Y | y₀ < ‖y‖}) = 0 := by
    rw [hprod]
    rw [hasBoundedLabels_iff, ae_iff] at hbl
    convert hbl using 2
    ext z
    simp [not_le]
  have hlint : ∫⁻ x, ρ.condKernel x {y : Y | y₀ < ‖y‖} ∂ρ.fst = 0 := by
    rw [← setLIntegral_univ,
      Measure.setLIntegral_condKernel_eq_measure_prod MeasurableSet.univ ht, hzero]
  have hae := (lintegral_eq_zero_iff (Kernel.measurable_coe ρ.condKernel ht)).1 hlint
  filter_upwards [hae] with x hx
  rw [ae_iff]
  convert hx using 2
  ext y
  simp [not_le]

/-- Under `HasBoundedLabels ρ y₀` and `[IsProbabilityMeasure ρ]`, `‖regressionFn ρ x‖ ≤ y₀`
for `ρ.fst`-a.e. `x`. -/
theorem HasBoundedLabels.ae_norm_regressionFn_le [NormedSpace ℝ Y] [BorelSpace Y]
    [StandardBorelSpace Y]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {y₀ : ℝ}
    (hbl : HasBoundedLabels ρ y₀) :
    ∀ᵐ x ∂ρ.fst, ‖regressionFn ρ x‖ ≤ y₀ := by
  filter_upwards [hbl.ae_condKernel_norm_le] with x hx
  have h_int : Integrable (fun _ : Y ↦ y₀) (ρ.condKernel x) := integrable_const y₀
  calc
    ‖regressionFn ρ x‖ = ‖∫ y, y ∂(ρ.condKernel x)‖ := by rw [regressionFn_def]
    _ ≤ ∫ y, ‖y‖ ∂(ρ.condKernel x) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Y, y₀ ∂(ρ.condKernel x) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        h_int hx
    _ = y₀ := by simp

/-- Under covariate shift and bounded density ratio, `HasBoundedLabels p y₀` transfers to
`HasBoundedLabels q y₀`. -/
theorem HasBoundedLabels.of_covariateShift_of_boundedDensityRatio [BorelSpace Y]
    [StandardBorelSpace Y]
    {p q : Measure (X × Y)} [IsFiniteMeasure p] [IsFiniteMeasure q] {y₀ : ℝ}
    (hbl : HasBoundedLabels p y₀) (hcs : HasCovariateShift p q)
    {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B) :
    HasBoundedLabels q y₀ := by
  have ht : MeasurableSet {y : Y | y₀ < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hae_p : ∀ᵐ x ∂p.fst, q.condKernel x {y : Y | y₀ < ‖y‖} = 0 := by
    filter_upwards [hbl.ae_condKernel_norm_le, hcs] with x hx hkx
    rw [← hkx]
    rw [ae_iff] at hx
    convert hx using 2
    ext y
    simp [not_le]
  have hae_q : ∀ᵐ x ∂q.fst, q.condKernel x {y : Y | y₀ < ‖y‖} = 0 :=
    hbdr.absolutelyContinuous.ae_le hae_p
  have hlint : ∫⁻ x, q.condKernel x {y : Y | y₀ < ‖y‖} ∂q.fst = 0 :=
    lintegral_eq_zero_iff (Kernel.measurable_coe q.condKernel ht) |>.2 hae_q
  have hprod : q (Set.univ ×ˢ {y : Y | y₀ < ‖y‖}) = 0 := by
    rw [← Measure.setLIntegral_condKernel_eq_measure_prod MeasurableSet.univ ht,
      setLIntegral_univ, hlint]
  rw [hasBoundedLabels_iff, ae_iff]
  convert hprod using 2
  ext z
  simp [not_le]

end BoundedLabels

end Assumptions

section ExcessRiskIdentities

section SndHelpers

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup Y] [TopologicalSpace.SeparableSpace Y] [BorelSpace Y]

/-- First-moment integrability of label coordinates under `HasBoundedLabels`. -/
theorem integrable_snd_of_hasBoundedLabels {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {y₀ : ℝ} (hbl : HasBoundedLabels ρ y₀) :
    Integrable (fun z : X × Y ↦ z.2) ρ :=
  Integrable.of_bound measurable_snd.aestronglyMeasurable y₀ hbl

private lemma integrable_norm_sq_snd_of_hasBoundedLabels {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {y₀ : ℝ} (hbl : HasBoundedLabels ρ y₀) :
    Integrable (fun z : X × Y ↦ ‖z.2‖ ^ 2) ρ := by
  refine Integrable.of_bound
    ((continuous_pow 2).comp_aestronglyMeasurable
      (continuous_norm.comp_aestronglyMeasurable measurable_snd.aestronglyMeasurable))
    (y₀ ^ 2) ?_
  filter_upwards [hbl] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hz 2

private lemma integrable_sub_sq_of_sq_integrable {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {y₀ : ℝ} (hbl : HasBoundedLabels ρ y₀)
    {g : X → Y} (hg_meas : AEStronglyMeasurable g ρ.fst)
    (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) ρ.fst) :
    Integrable (fun z : X × Y ↦ ‖g z.1 - z.2‖ ^ 2) ρ := by
  have hqmp : QuasiMeasurePreserving Prod.fst ρ ρ.fst :=
    ⟨measurable_fst.aemeasurable, by change ρ.fst ≪ ρ.fst; exact Measure.AbsolutelyContinuous.rfl⟩
  have hg_meas' : AEStronglyMeasurable (fun z : X × Y ↦ g z.1) ρ :=
    hg_meas.comp_quasiMeasurePreserving hqmp
  have hg_norm_sq_meas : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2) ρ.fst :=
    (continuous_pow 2).comp_aestronglyMeasurable (continuous_norm.comp_aestronglyMeasurable hg_meas)
  have hg_sq' : Integrable (fun z : X × Y ↦ ‖g z.1‖ ^ 2) ρ :=
    (integrable_map_measure hg_norm_sq_meas measurable_fst.aemeasurable).1 hg_sq
  have hy_sq : Integrable (fun z : X × Y ↦ ‖z.2‖ ^ 2) ρ :=
    integrable_norm_sq_snd_of_hasBoundedLabels hbl
  refine Integrable.mono' ((hg_sq'.add hy_sq).const_mul 2)
    ((continuous_pow 2).comp_aestronglyMeasurable
      (continuous_norm.comp_aestronglyMeasurable
        (hg_meas'.sub measurable_snd.aestronglyMeasurable)))
    ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖g z.1 - z.2‖ ≤ ‖g z.1‖ + ‖z.2‖ := norm_sub_le _ _
  have h2 : (‖g z.1‖ + ‖z.2‖) ^ 2 ≤ 2 * (‖g z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖g z.1‖ - ‖z.2‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end SndHelpers

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [TopologicalSpace.SeparableSpace Y]
  [BorelSpace Y]

/-- Second-moment integrability of `regressionFn ρ` under `HasBoundedLabels`. -/
theorem integrable_regressionFn_sq [StandardBorelSpace Y]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {y₀ : ℝ} (hbl : HasBoundedLabels ρ y₀) :
    Integrable (fun x ↦ ‖regressionFn ρ x‖ ^ 2) ρ.fst := by
  have hy_int : Integrable (fun z : X × Y ↦ z.2) ρ := integrable_snd_of_hasBoundedLabels hbl
  have hreg_eq : (fun x ↦ ∫ y, y ∂(ρ.condKernel x)) = regressionFn ρ :=
    funext fun x ↦ (regressionFn_def ρ x).symm
  have hreg_meas : AEStronglyMeasurable (regressionFn ρ) ρ.fst :=
    hreg_eq ▸ hy_int.integral_condKernel.aestronglyMeasurable
  refine Integrable.of_bound
    ((continuous_pow 2).comp_aestronglyMeasurable
      (continuous_norm.comp_aestronglyMeasurable hreg_meas))
    (y₀ ^ 2) ?_
  filter_upwards [hbl.ae_norm_regressionFn_le] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

/-- **Cucker–Smale excess-risk identity** (`\label{eq:objective_wo_assumptions}`):
`targetRisk q f - targetRisk q (targetRegressionFn q)` equals
`∫ x, ‖f x - targetRegressionFn q x‖ ^ 2 ∂q.fst`. -/
theorem targetRisk_sub_eq_integral_sq [CompleteSpace Y]
    {q : Measure (X × Y)} [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    {f : X → Y} (hf_meas : AEStronglyMeasurable f q.fst)
    (hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) q.fst) :
    targetRisk q f - targetRisk q (targetRegressionFn q) =
      ∫ x, ‖f x - targetRegressionFn q x‖ ^ 2 ∂q.fst := by
  have hy_int : Integrable (fun z : X × Y ↦ z.2) q := integrable_snd_of_hasBoundedLabels hbl
  have hf_sub_int : Integrable (fun z : X × Y ↦ ‖f z.1 - z.2‖ ^ 2) q :=
    integrable_sub_sq_of_sq_integrable hbl hf_meas hf_sq
  have hreg_eq : (fun x ↦ ∫ y, y ∂(q.condKernel x)) = targetRegressionFn q :=
    funext fun x ↦ (targetRegressionFn_def q x ▸ regressionFn_def q x).symm
  have hreg_meas : AEStronglyMeasurable (targetRegressionFn q) q.fst :=
    hreg_eq ▸ hy_int.integral_condKernel.aestronglyMeasurable
  have hreg_sq : Integrable (fun x ↦ ‖targetRegressionFn q x‖ ^ 2) q.fst :=
    integrable_regressionFn_sq hbl
  have hreg_sub_int : Integrable (fun z : X × Y ↦ ‖targetRegressionFn q z.1 - z.2‖ ^ 2) q :=
    integrable_sub_sq_of_sq_integrable hbl hreg_meas hreg_sq
  have h_diff_int :
      Integrable (fun z : X × Y ↦ ‖f z.1 - z.2‖ ^ 2 - ‖targetRegressionFn q z.1 - z.2‖ ^ 2) q :=
    hf_sub_int.sub hreg_sub_int
  have h_pt (x : X) (y : Y) :
      ‖f x - y‖ ^ 2 - ‖targetRegressionFn q x - y‖ ^ 2 =
        ‖f x - targetRegressionFn q x‖ ^ 2 +
          2 * ⟪f x - targetRegressionFn q x, targetRegressionFn q x - y⟫_ℝ := by
    have hsplit : f x - y = (f x - targetRegressionFn q x) + (targetRegressionFn q x - y) := by
      abel
    rw [hsplit, norm_add_sq_real]
    ring
  rw [targetRisk_def, targetRisk_def, ← integral_sub hf_sub_int hreg_sub_int,
    ← Measure.integral_condKernel h_diff_int]
  refine integral_congr_ae ?_
  filter_upwards [hy_int.condKernel_ae] with x hyx
  simp_rw [h_pt x]
  have h_const_int : Integrable (fun _ : Y ↦ ‖f x - targetRegressionFn q x‖ ^ 2) (q.condKernel x) :=
    integrable_const _
  let L : Y →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (f x - targetRegressionFn q x)
  have hL_eq :
      (fun y : Y ↦ 2 * ⟪f x - targetRegressionFn q x, targetRegressionFn q x - y⟫_ℝ) =
        fun y ↦ L (targetRegressionFn q x - y) := by
    ext y
    dsimp only [L]
    rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have h_int_sub : Integrable (fun y : Y ↦ targetRegressionFn q x - y) (q.condKernel x) :=
    (integrable_const (targetRegressionFn q x)).sub hyx
  have h_cross_int :
      Integrable (fun y : Y ↦ 2 * ⟪f x - targetRegressionFn q x, targetRegressionFn q x - y⟫_ℝ)
        (q.condKernel x) :=
    hL_eq ▸ L.integrable_comp h_int_sub
  rw [integral_add h_const_int h_cross_int, integral_const, probReal_univ, one_smul]
  have h_cross_zero :
      ∫ y : Y, 2 * ⟪f x - targetRegressionFn q x, targetRegressionFn q x - y⟫_ℝ ∂(q.condKernel x) =
        0 := by
    rw [hL_eq, L.integral_comp_comm h_int_sub, integral_sub (integrable_const _) hyx,
      integral_const, probReal_univ, one_smul]
    have hself : ∫ y, y ∂(q.condKernel x) = targetRegressionFn q x := by
      rw [targetRegressionFn_def, regressionFn_def]
    rw [hself, sub_self, map_zero]
  rw [h_cross_zero, add_zero]

/-- Excess risk relative to any `fReg : X → Y` agreeing `q.fst`-a.e. with `targetRegressionFn q`. -/
theorem targetRisk_sub_eq_integral_sq_of_ae_eq [CompleteSpace Y]
    {q : Measure (X × Y)} [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    {f fReg : X → Y} (hf_meas : AEStronglyMeasurable f q.fst)
    (hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) q.fst)
    (hfReg_eq : ∀ᵐ x ∂q.fst, fReg x = targetRegressionFn q x) :
    targetRisk q f - targetRisk q fReg = ∫ x, ‖f x - fReg x‖ ^ 2 ∂q.fst := by
  have hqmp : QuasiMeasurePreserving Prod.fst q q.fst :=
    ⟨measurable_fst.aemeasurable, by change q.fst ≪ q.fst; exact Measure.AbsolutelyContinuous.rfl⟩
  have h_risk_eq : targetRisk q fReg = targetRisk q (targetRegressionFn q) := by
    refine integral_congr_ae ?_
    filter_upwards [hqmp.ae hfReg_eq] with z hz
    rw [hz]
  have h_int_eq :
      ∫ x, ‖f x - fReg x‖ ^ 2 ∂q.fst = ∫ x, ‖f x - targetRegressionFn q x‖ ^ 2 ∂q.fst := by
    refine integral_congr_ae ?_
    filter_upwards [hfReg_eq] with x hx
    rw [hx]
  rw [h_risk_eq, h_int_eq]
  exact targetRisk_sub_eq_integral_sq hbl hf_meas hf_sq

/-- **Importance-weighted excess-risk representation** (`\label{eq:core_representation}`):
under covariate shift and bounded density ratio `β`,
`targetRisk q f - targetRisk q (targetRegressionFn q)` equals
`∫ x, β x * ‖f x - sourceRegressionFn p x‖ ^ 2 ∂p.fst`. -/
theorem targetRisk_sub_eq_iw_integral_sq [CompleteSpace Y] {p q : Measure (X × Y)}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {f : X → Y} (hf_meas : AEStronglyMeasurable f q.fst)
    (hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) q.fst) :
    targetRisk q f - targetRisk q (targetRegressionFn q) =
      ∫ x, β x * ‖f x - sourceRegressionFn p x‖ ^ 2 ∂p.fst := by
  rw [targetRisk_sub_eq_integral_sq hbl hf_meas hf_sq,
    hbdr.integral_eq (fun x ↦ ‖f x - targetRegressionFn q x‖ ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [hcs.sourceRegressionFn_ae_eq] with x hx
  simp [smul_eq_mul, hx]

end ExcessRiskIdentities

end

end Papers.arxiv_2305_01281
