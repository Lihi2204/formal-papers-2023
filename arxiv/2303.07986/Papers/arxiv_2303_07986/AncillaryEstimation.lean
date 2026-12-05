module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Vexler, Alan D. Hutson, "A
   Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
   Applications", arXiv:2303.07986, https://arxiv.org/abs/2303.07986. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07986.SufficiencyPower
public import PaperLib.Statistics.Nonparametric.SampleVarianceMoments
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Ancillary-Based Correlation Ratio Unbiasedness and Monte Carlo Variance Reduction

Formalizes the bivariate normal correlation-ratio estimator and Monte Carlo swindle variance
decomposition in Section 3.1 (`\label{sc311}`, `Paper.tex:416-431`) of Albert Vexler and Alan D.
Hutson, *"A Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
Applications"*, `arXiv:2303.07986`, verified under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2303-07986».corrRatioEstimator`,
  `Papers.«arxiv-2303-07986».corrRatioEstimator_unbiased`: general linear-regression ratio
  estimator $\sum_{i=1}^n X_i Y_i / \sum_{i=1}^n X_i^2$ and its unbiasedness when $\varepsilon$ is
  independent of $X$ with mean zero.
- `Papers.«arxiv-2303-07986».bivNormalStdMeasure`,
  `Papers.«arxiv-2303-07986».isAncillaryStat_bivNormal_sumSq_fst`,
  `Papers.«arxiv-2303-07986».isAncillaryStat_bivNormal_sumSq_snd`,
  `Papers.«arxiv-2303-07986».corrRatioEstimator_bivNormal_unbiased`: $n$-sample standard bivariate
  normal product measure, ancillarity of $U_1 = \sum X_i^2$ and $U_2 = \sum Y_i^2$, and
  unconditional unbiasedness $\mathbb{E}_\rho[\sum X_i Y_i / U_1] = \rho$ for $n \ge 2$.
- `Papers.«arxiv-2303-07986».monteCarloSwindle_variance_eq`,
  `Papers.«arxiv-2303-07986».monteCarloSwindle_centralSampleMedian_gaussian`: Monte Carlo swindle
  variance decomposition $\mathrm{Var}(M) = \mathrm{Var}(M - \bar{X}) + \mathrm{Var}(\bar{X})$ and
  its Gaussian sample-median instantiation
  $\mathrm{Var}(M) = \mathrm{Var}(M - \bar{X}) + \sigma^2 / n$.

## Source correspondence

- `Paper.tex` lines 416–431 (`\label{sc311}`; `Paper.tex:420` writes $j \in [1, 1]$ where the
  preceding sentence defines both $U_1 = \sum_{i=1}^n X_i^2$ and $U_2 = \sum_{i=1}^n Y_i^2$; both
  ancillarity statements are formalized here).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07986

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

section AncillaryEstimation

private lemma memLp_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp X p P := by
  have hmap : MemLp (id : ℝ → ℝ) p (P.map X) := by
    rw [hX.map_eq]; exact memLp_id_gaussianReal' p hp
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable hX.aemeasurable).mp hmap

private lemma integral_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ∂P = μ := by
  change ∫ ω, id (X ω) ∂P = μ
  rw [← integral_map hX.aemeasurable aestronglyMeasurable_id, hX.map_eq]
  exact integral_id_gaussianReal

private lemma variance_of_hasLaw_gaussian_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    variance X P = σ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hXv : HasLaw X (gaussianReal μ v) P := hX
  rw [← variance_id_map hXv.aemeasurable, hXv.map_eq, variance_id_gaussianReal]
  rfl

/-- Ratio correlation estimator $\sum_{i=1}^n x_i y_i / \sum_{i=1}^n x_i^2$. -/
@[expose] def corrRatioEstimator {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ i, x i * y i) / (∑ i, x i ^ 2)

/-- Unbiasedness of `corrRatioEstimator` when $Y_i = \rho X_i + \varepsilon_i$ with $\varepsilon_i$
mean-zero and independent of $X$. -/
theorem corrRatioEstimator_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Y ε : Fin n → Ω → ℝ} {ρ : ℝ}
    (hX : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hε_int : ∀ i, Integrable (ε i) P) (hε_zero : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hwt_int : ∀ i, Integrable (fun ω ↦ X i ω / ∑ j, X j ω ^ 2) P)
    (hindep : ∀ i, IndepFun (fun ω j ↦ X j ω) (ε i) P)
    (hsum_ne : ∀ᵐ ω ∂P, ∑ i, X i ω ^ 2 ≠ 0)
    (hmodel : ∀ i ω, Y i ω = ρ * X i ω + ε i ω) :
    ∫ ω, corrRatioEstimator (X · ω) (Y · ω) ∂P = ρ := by
  have hwt_meas : ∀ i, Measurable (fun ω ↦ X i ω / ∑ j, X j ω ^ 2) := fun i ↦
    (hX i).div (Finset.measurable_sum _ fun j _ ↦ (hX j).pow_const 2)
  have hind_wt : ∀ i, IndepFun (fun ω ↦ X i ω / ∑ j, X j ω ^ 2) (ε i) P := fun i ↦ by
    have hφ : Measurable (fun v : Fin n → ℝ ↦ v i / ∑ j, v j ^ 2) :=
      (measurable_pi_apply i).div (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).pow_const 2)
    exact (hindep i).comp hφ measurable_id
  have hterm_zero : ∀ i, ∫ ω, (X i ω / ∑ j, X j ω ^ 2) * ε i ω ∂P = 0 := fun i ↦ by
    change ∫ ω, ((fun ω ↦ X i ω / ∑ j, X j ω ^ 2) * ε i) ω ∂P = 0
    rw [(hind_wt i).integral_mul_eq_mul_integral
      (hwt_meas i).aestronglyMeasurable (hε_meas i).aestronglyMeasurable, hε_zero i, mul_zero]
  have hae : (fun ω ↦ corrRatioEstimator (X · ω) (Y · ω)) =ᵐ[P]
      fun ω ↦ ρ + ∑ i : Fin n, (X i ω / ∑ j, X j ω ^ 2) * ε i ω := by
    filter_upwards [hsum_ne] with ω hω
    simp only [corrRatioEstimator, hmodel]
    have hnum : ∑ i : Fin n, X i ω * (ρ * X i ω + ε i ω) =
        ρ * (∑ i : Fin n, X i ω ^ 2) + ∑ i : Fin n, X i ω * ε i ω := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ hω, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_int_and_eq : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ ∑ i ∈ s, (X i ω / ∑ j, X j ω ^ 2) * ε i ω) P ∧
      ∫ ω, (∑ i ∈ s, (X i ω / ∑ j, X j ω ^ 2) * ε i ω) ∂P = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      · simp only [Finset.sum_empty, integral_zero]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int : Integrable (fun ω ↦ (X a ω / ∑ j, X j ω ^ 2) * ε a ω) P :=
        (hind_wt a).integrable_mul (hwt_int a) (hε_int a)
      refine ⟨ha_int.add ih.1, ?_⟩
      rw [integral_add ha_int ih.1, hterm_zero a, ih.2, add_zero]
  obtain ⟨hsum_int, hsum_zero⟩ := hsum_int_and_eq Finset.univ
  rw [integral_congr_ae hae, integral_add (integrable_const ρ) hsum_int,
    integral_const, smul_eq_mul, probReal_univ, one_mul, hsum_zero, add_zero]

/-- Product law of $n$ independent standard bivariate normal pairs $(X_i, Y_i)$ with means $0$,
unit variances, and correlation parameter $\rho$. -/
@[expose] def bivNormalStdMeasure (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ : Fin n ↦
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2))

private instance instIsProbabilityMeasureBivNormal (n : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (bivNormalStdMeasure n ρ) := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  have hm : Measurable
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2)) := by fun_prop
  let _ : IsProbabilityMeasure (((gaussianReal (0 : ℝ) 1).prod (gaussianReal 0 1)).map
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact Measure.pi.instIsProbabilityMeasure _

private lemma map_fst_bivNormalStdMeasure (n : ℕ) (ρ : ℝ) :
    (bivNormalStdMeasure n ρ).map (fun xy i ↦ (xy i).1) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  have hm : Measurable
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2)) := by fun_prop
  let _ : IsProbabilityMeasure (((gaussianReal (0 : ℝ) 1).prod (gaussianReal 0 1)).map
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  unfold bivNormalStdMeasure
  rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
  congr 1; funext _
  rw [Measure.map_map measurable_fst hm]
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_bivNormalStdMeasure (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (bivNormalStdMeasure n ρ).map (fun xy i ↦ (xy i).2) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  have hm : Measurable
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2)) := by fun_prop
  let _ : IsProbabilityMeasure (((gaussianReal (0 : ℝ) 1).prod (gaussianReal 0 1)).map
      (fun zw : ℝ × ℝ ↦ (zw.1, ρ * zw.1 + Real.sqrt (1 - ρ ^ 2) * zw.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have hab : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring
  unfold bivNormalStdMeasure
  rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
  congr 1; funext _
  rw [Measure.map_map measurable_snd hm]
  exact gaussianReal_map_linear_combination ρ (Real.sqrt (1 - ρ ^ 2)) hab

/-- In the $n$-sample standard bivariate normal model, $U_1 = \sum_{i=1}^n X_i^2$ is ancillary with
respect to the correlation parameter $\rho$. -/
theorem isAncillaryStat_bivNormal_sumSq_fst (n : ℕ) (ρ₀ ρ₁ : ℝ) :
    IsAncillaryStat (bivNormalStdMeasure n ρ₀) (bivNormalStdMeasure n ρ₁)
      (fun xy ↦ ∑ i : Fin n, (xy i).1 ^ 2) := by
  have hcomp : (fun xy : Fin n → ℝ × ℝ ↦ ∑ i : Fin n, (xy i).1 ^ 2) =
      (fun z : Fin n → ℝ ↦ ∑ i : Fin n, z i ^ 2) ∘ (fun xy i ↦ (xy i).1) := rfl
  rw [isAncillaryStat_iff, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_fst_bivNormalStdMeasure, map_fst_bivNormalStdMeasure]

/-- In the $n$-sample standard bivariate normal model with $\rho_0, \rho_1 \in [-1, 1]$,
$U_2 = \sum_{i=1}^n Y_i^2$ is ancillary with respect to the correlation parameter $\rho$. -/
theorem isAncillaryStat_bivNormal_sumSq_snd (n : ℕ) {ρ₀ ρ₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Icc (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Icc (-1 : ℝ) 1) :
    IsAncillaryStat (bivNormalStdMeasure n ρ₀) (bivNormalStdMeasure n ρ₁)
      (fun xy ↦ ∑ i : Fin n, (xy i).2 ^ 2) := by
  have hcomp : (fun xy : Fin n → ℝ × ℝ ↦ ∑ i : Fin n, (xy i).2 ^ 2) =
      (fun z : Fin n → ℝ ↦ ∑ i : Fin n, z i ^ 2) ∘ (fun xy i ↦ (xy i).2) := rfl
  rw [isAncillaryStat_iff, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_snd_bivNormalStdMeasure n hρ₁, map_snd_bivNormalStdMeasure n hρ₀]

private lemma pi_prod_eq_map (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin n ↦ μ.prod μ) =
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)).map
        (fun p i ↦ (p.1 i, p.2 i)) := by
  let C : Set (Set (ℝ × ℝ)) :=
    image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
  have huniv_C : univ ∈ C :=
    univ_prod_univ ▸ mem_image2_of_mem
      (mem_ofPred.mpr MeasurableSet.univ) (mem_ofPred.mpr MeasurableSet.univ)
  have hspan : ∀ _ : Fin n, (μ.prod μ).FiniteSpanningSetsIn C := fun _ ↦
    { set := fun _ ↦ univ
      set_mem := fun _ ↦ huniv_C
      finite := fun _ ↦ measure_lt_top _ _
      spanning := iUnion_const univ }
  refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod) hspan
    fun s hs ↦ ?_
  choose A hA B hB hab using fun i ↦ mem_image2.mp (hs i)
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) := by
    fun_prop
  have hms : MeasurableSet (univ.pi s) :=
    MeasurableSet.univ_pi fun i ↦ hab i ▸ (hA i).prod (hB i)
  have hpre : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' univ.pi s =
      (univ.pi A) ×ˢ (univ.pi B) := by
    ext p; simp [← hab, forall_and]
  rw [Measure.map_apply hm hms, hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← hab i, Measure.prod_prod]

private lemma integrable_fst_div_sq_add_sq :
    Integrable (fun p : ℝ × ℝ ↦ p.1 / (p.1 ^ 2 + p.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let _ : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal _ _
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∧ |p.2| ≤ |p.1|}
  have hS : MeasurableSet S :=
    (measurable_fst (measurableSet_singleton (0 : ℝ)).compl).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable
        (continuous_abs.comp continuous_fst).measurable)
  let h0 : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (|p.1|⁻¹)
  have hh0_meas : Measurable h0 := (measurable_fst.norm.inv.ennreal_ofReal).indicator hS
  have hpdf_le : ∀ y : ℝ, gaussianPDF 0 1 y ≤ 1 := fun y ↦ by
    rw [gaussianPDF]; refine ENNReal.ofReal_le_one.mpr ?_; rw [gaussianPDFReal]
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsq : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2pi
    have hexp : Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ hsq)).trans hexp
  have hμ_le_vol : ∀ A : Set ℝ, MeasurableSet A → μ A ≤ volume A := fun A hA ↦ by
    rw [show μ = volume.withDensity (gaussianPDF 0 1) from
      gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hA]
    calc ∫⁻ y in A, gaussianPDF 0 1 y ∂volume
        ≤ ∫⁻ _ in A, 1 ∂volume := lintegral_mono fun y ↦ hpdf_le y
      _ = volume A := setLIntegral_one A
  have hinner : ∀ x : ℝ, ∫⁻ y, h0 (x, y) ∂μ ≤ 2 := fun x ↦ by
    by_cases hx : x = 0
    · simp [h0, S, hx]
    · have hind_y : (fun y ↦ h0 (x, y)) =
          (Icc (-|x|) |x|).indicator (fun _ ↦ ENNReal.ofReal (|x|⁻¹)) := by
        ext y
        by_cases hy : |y| ≤ |x|
        · have hm1 : (x, y) ∈ S := ⟨hx, hy⟩
          have hm2 : y ∈ Icc (-|x|) |x| := abs_le.mp hy
          rw [show h0 (x, y) = ENNReal.ofReal (|x|⁻¹) from
              indicator_of_mem hm1 (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1|⁻¹)),
            indicator_of_mem hm2]
        · have hm1 : (x, y) ∉ S := fun h ↦ hy h.2
          have hm2 : y ∉ Icc (-|x|) |x| := fun h ↦ hy (abs_le.mpr h)
          rw [show h0 (x, y) = 0 from
              indicator_of_notMem hm1 (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1|⁻¹)),
            indicator_of_notMem hm2]
      have hne : |x| ≠ 0 := abs_ne_zero.mpr hx
      rw [hind_y, lintegral_indicator measurableSet_Icc, setLIntegral_const]
      calc ENNReal.ofReal (|x|⁻¹) * μ (Icc (-|x|) |x|)
          ≤ ENNReal.ofReal (|x|⁻¹) * volume (Icc (-|x|) |x|) :=
            mul_le_mul_of_nonneg_left (hμ_le_vol _ measurableSet_Icc) zero_le
        _ = ENNReal.ofReal (|x|⁻¹) * ENNReal.ofReal (2 * |x|) := by
            rw [Real.volume_Icc]; ring_nf
        _ = 2 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg x)),
              show |x|⁻¹ * (2 * |x|) = 2 by rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one],
              ENNReal.ofReal_ofNat]
  have hpt : ∀ p : ℝ × ℝ, ‖p.1 / (p.1 ^ 2 + p.2 ^ 2)‖ₑ ≤ h0 p + h0 p.swap := fun p ↦ by
    have hden_abs : |p.1 ^ 2 + p.2 ^ 2| = p.1 ^ 2 + p.2 ^ 2 := abs_of_nonneg (by positivity)
    rw [Real.eNorm_eq_ofReal_abs, abs_div, hden_abs]
    by_cases hp1 : p.1 = 0
    · simp [hp1]
    · rcases le_or_gt |p.2| |p.1| with hle | hgt
      · have hmem : p ∈ S := ⟨hp1, hle⟩
        have hval : h0 p = ENNReal.ofReal (|p.1|⁻¹) :=
          indicator_of_mem hmem (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1|⁻¹))
        have hdom : |p.1| / (p.1 ^ 2 + p.2 ^ 2) ≤ |p.1|⁻¹ := by
          have h1 : |p.1| / (p.1 ^ 2 + p.2 ^ 2) ≤ |p.1| / p.1 ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero hp1)
              (le_add_of_nonneg_right (sq_nonneg _))
          exact h1.trans_eq (by
            rw [← sq_abs, sq, div_mul_eq_div_div, div_self (abs_ne_zero.mpr hp1), one_div])
        calc ENNReal.ofReal (|p.1| / (p.1 ^ 2 + p.2 ^ 2))
            ≤ ENNReal.ofReal (|p.1|⁻¹) := ENNReal.ofReal_le_ofReal hdom
          _ = h0 p := hval.symm
          _ ≤ h0 p + h0 p.swap := le_self_add
      · have hp2 : p.2 ≠ 0 := abs_pos.mp ((abs_pos.mpr hp1).trans hgt)
        have hmem : p.swap ∈ S := ⟨hp2, hgt.le⟩
        have hval : h0 p.swap = ENNReal.ofReal (|p.2|⁻¹) :=
          indicator_of_mem hmem (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1|⁻¹))
        have hdom : |p.1| / (p.1 ^ 2 + p.2 ^ 2) ≤ |p.2|⁻¹ := by
          have h1 : |p.1| / (p.1 ^ 2 + p.2 ^ 2) ≤ |p.2| / p.2 ^ 2 :=
            (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero hp2)
              (le_add_of_nonneg_left (sq_nonneg _))).trans
              (div_le_div_of_nonneg_right hgt.le (sq_nonneg _))
          exact h1.trans_eq (by
            rw [← sq_abs, sq, div_mul_eq_div_div, div_self (abs_ne_zero.mpr hp2), one_div])
        calc ENNReal.ofReal (|p.1| / (p.1 ^ 2 + p.2 ^ 2))
            ≤ ENNReal.ofReal (|p.2|⁻¹) := ENNReal.ofReal_le_ofReal hdom
          _ = h0 p.swap := hval.symm
          _ ≤ h0 p + h0 p.swap := le_add_self
  refine ⟨(measurable_fst.div ((measurable_fst.pow_const 2).add
      (measurable_snd.pow_const 2))).aestronglyMeasurable, ?_⟩
  have hint1 : ∫⁻ p, h0 p ∂(μ.prod μ) ≤ 2 := by
    rw [lintegral_prod _ hh0_meas.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, h0 (x, y) ∂μ ∂μ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂μ := lintegral_mono hinner
      _ = 2 := by simp
  have hint2 : ∫⁻ p, h0 p.swap ∂(μ.prod μ) ≤ 2 := by
    rw [lintegral_prod_symm (fun p ↦ h0 p.swap) (hh0_meas.comp measurable_swap).aemeasurable]
    calc ∫⁻ y, ∫⁻ x, (fun p : ℝ × ℝ ↦ h0 p.swap) (x, y) ∂μ ∂μ
        ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂μ := lintegral_mono fun y ↦ hinner y
      _ = 2 := by simp
  rw [HasFiniteIntegral]
  calc ∫⁻ p, ‖p.1 / (p.1 ^ 2 + p.2 ^ 2)‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ p, (h0 p + h0 p.swap) ∂(μ.prod μ) := lintegral_mono hpt
    _ = (∫⁻ p, h0 p ∂(μ.prod μ)) + ∫⁻ p, h0 p.swap ∂(μ.prod μ) :=
        lintegral_add_left hh0_meas _
    _ ≤ 2 + 2 := add_le_add hint1 hint2
    _ < ⊤ := by norm_num

/-- Unconditional unbiasedness $\mathbb{E}_\rho[\sum_{i=1}^n X_i Y_i / \sum_{i=1}^n X_i^2] = \rho$
of `corrRatioEstimator` in the $n$-sample ($n \ge 2$) standard bivariate normal model. -/
theorem corrRatioEstimator_bivNormal_unbiased {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    ∫ xy, corrRatioEstimator (fun i ↦ (xy i).1) (fun i ↦ (xy i).2)
      ∂bivNormalStdMeasure n ρ = ρ := by
  let μ : Measure ℝ := gaussianReal 0 1
  let _ : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal _ _
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let Q : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := Pn.prod Pn
  have hlaw_coord : ∀ j : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z j) μ Pn :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) j).hasLaw
  have hbiv : bivNormalStdMeasure n ρ =
      Q.map (fun p i ↦ (p.1 i, ρ * p.1 i + Real.sqrt (1 - ρ ^ 2) * p.2 i)) := by
    unfold bivNormalStdMeasure
    rw [← Measure.pi_map_pi (fun _ ↦ by fun_prop), pi_prod_eq_map,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hm_est : Measurable (fun xy : Fin n → ℝ × ℝ ↦
      corrRatioEstimator (fun i ↦ (xy i).1) (fun i ↦ (xy i).2)) := by
    unfold corrRatioEstimator; fun_prop
  rw [hbiv, integral_map (by fun_prop) hm_est.aestronglyMeasurable]
  have hwt_Pn : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ ↦ z i / ∑ j, z j ^ 2) Pn := fun i ↦ by
    let k : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hik : i ≠ k := by
      by_cases h0 : i = ⟨0, by omega⟩
      · simp [k, h0, Fin.ext_iff]
      · simp [k, h0]
    have hind_ik : IndepFun (fun z : Fin n → ℝ ↦ z i) (fun z ↦ z k) Pn :=
      (iIndepFun_pi (fun _ : Fin n ↦ measurable_id.aemeasurable)).indepFun hik
    have hpair_map : Pn.map (fun z : Fin n → ℝ ↦ (z i, z k)) = μ.prod μ := by
      rw [hind_ik.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
          (measurable_pi_apply k).aemeasurable,
        (hlaw_coord i).map_eq, (hlaw_coord k).map_eq]
    have hdom_int : Integrable (fun z : Fin n → ℝ ↦ z i / (z i ^ 2 + z k ^ 2)) Pn := by
      have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 / (p.1 ^ 2 + p.2 ^ 2))
          (Pn.map (fun z : Fin n → ℝ ↦ (z i, z k))) := by
        rw [hpair_map]; exact integrable_fst_div_sq_add_sq
      exact (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).mp h1
    refine hdom_int.mono ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((measurable_pi_apply i).div
        (Finset.measurable_sum _ fun j _ ↦
          (measurable_pi_apply j).pow_const 2)).aestronglyMeasurable
    · have hd1 : |∑ j : Fin n, z j ^ 2| = ∑ j : Fin n, z j ^ 2 :=
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hd2 : |z i ^ 2 + z k ^ 2| = z i ^ 2 + z k ^ 2 := abs_of_nonneg (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, hd1, hd2]
      by_cases hzi : z i = 0
      · simp [hzi]
      · have hsub : z i ^ 2 + z k ^ 2 ≤ ∑ j : Fin n, z j ^ 2 := by
          rw [← Finset.sum_pair (f := fun j ↦ z j ^ 2) hik]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ sq_nonneg _
        exact div_le_div_of_nonneg_left (abs_nonneg _)
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hzi) (sq_nonneg _)) hsub
  have hsum_ne_Pn : ∀ᵐ z ∂Pn, ∑ j : Fin n, z j ^ 2 ≠ 0 := by
    let i0 : Fin n := ⟨0, by omega⟩
    have h0_null : Pn ((fun z : Fin n → ℝ ↦ z i0) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply i0) (measurableSet_singleton 0),
        (hlaw_coord i0).map_eq]
      have hns : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      exact @measure_singleton _ _ _ hns 0
    refine measure_eq_zero_iff_ae_notMem.mp
      (measure_mono_null (s := {z : Fin n → ℝ | ∑ j, z j ^ 2 = 0}) (fun z hz ↦ ?_) h0_null)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (z j)).mp hz
    exact sq_eq_zero_iff.mp (hall i0 (Finset.mem_univ i0))
  have hind_fs : IndepFun (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) Prod.snd Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable,
      (measurePreserving_fst (μ := Pn) (ν := Pn)).map_eq,
      (measurePreserving_snd (μ := Pn) (ν := Pn)).map_eq]
    exact Measure.map_id
  let s : ℝ := Real.sqrt (1 - ρ ^ 2)
  refine corrRatioEstimator_unbiased (P := Q)
    (X := fun i p ↦ p.1 i) (Y := fun i p ↦ ρ * p.1 i + s * p.2 i)
    (ε := fun i p ↦ s * p.2 i)
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun i ↦ (measurable_const_mul s).comp ((measurable_pi_apply i).comp measurable_snd))
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ?_ (fun _ _ ↦ rfl)
  · have hz : Integrable (fun z : Fin n → ℝ ↦ z i) Pn :=
      (memLp_of_hasLaw_gaussian (hlaw_coord i) (by simp : (1 : ℝ≥0∞) ≠ ∞)).integrable le_rfl
    have hsnd : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i) Q :=
      (integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable
        measurable_snd.aemeasurable).mp
        (by rwa [(measurePreserving_snd (μ := Pn) (ν := Pn)).map_eq])
    exact hsnd.const_mul s
  · have hlaw_snd : HasLaw (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i) μ Q :=
      (hlaw_coord i).comp (measurePreserving_snd (μ := Pn) (ν := Pn)).hasLaw
    rw [integral_const_mul, integral_of_hasLaw_gaussian hlaw_snd, mul_zero]
  · have hwt_m : Measurable (fun z : Fin n → ℝ ↦ z i / ∑ j, z j ^ 2) :=
      (measurable_pi_apply i).div
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
    exact (integrable_map_measure hwt_m.aestronglyMeasurable
      measurable_fst.aemeasurable).mp
      (by rw [(measurePreserving_fst (μ := Pn) (ν := Pn)).map_eq]; exact hwt_Pn i)
  · exact hind_fs.comp measurable_id ((measurable_const_mul s).comp (measurable_pi_apply i))
  · exact (measurePreserving_fst (μ := Pn) (ν := Pn)).quasiMeasurePreserving.ae hsum_ne_Pn

/-- Variance decomposition for Monte Carlo variance reduction: when $M - \bar{X}$ is independent of
$\bar{X}$, $\mathrm{Var}(M) = \mathrm{Var}(M - \bar{X}) + \mathrm{Var}(\bar{X})$. -/
theorem monteCarloSwindle_variance_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ} {X : ι → Ω → ℝ}
    (hM : MemLp M 2 P) (hX : ∀ i, MemLp (X i) 2 P)
    (hind : IndepFun (fun ω ↦ M ω - sampleMean (X · ω)) (fun ω ↦ sampleMean (X · ω)) P) :
    variance M P =
      variance (fun ω ↦ M ω - sampleMean (X · ω)) P + variance (fun ω ↦ sampleMean (X · ω)) P := by
  have hm_mean : MemLp (fun ω ↦ sampleMean (X · ω)) 2 P := memLp_sampleMean hX
  have hm_diff : MemLp (fun ω ↦ M ω - sampleMean (X · ω)) 2 P := hM.sub hm_mean
  have hdecomp : M = (fun ω ↦ M ω - sampleMean (X · ω)) + (fun ω ↦ sampleMean (X · ω)) :=
    funext fun ω ↦ by simp
  have hvar_eq : variance M P =
      variance ((fun ω ↦ M ω - sampleMean (X · ω)) + (fun ω ↦ sampleMean (X · ω))) P :=
    congrArg (fun f ↦ variance f P) hdecomp
  rw [hvar_eq, variance_add hm_diff hm_mean, hind.covariance_eq_zero hm_diff hm_mean, mul_zero,
    add_zero]

/-- Concrete Gaussian instantiation of the Monte Carlo swindle variance decomposition on
`centralSampleMedian`: for i.i.d. $\mathcal{N}(\mu, \sigma^2)$ observations $X_1, \dots, X_n$
($n \ge 1$), $\mathrm{Var}(M) = \mathrm{Var}(M - \bar{X}) + \sigma^2 / n$. -/
theorem monteCarloSwindle_centralSampleMedian_gaussian {Ω : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ} {μ σ : ℝ}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    variance (fun ω ↦ centralSampleMedian (X · ω)) P =
      variance (fun ω ↦ centralSampleMedian (X · ω) - sampleMean (X · ω)) P +
        σ ^ 2 / (n : ℝ) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX_L2 : ∀ i, MemLp (X i) 2 P :=
    fun i ↦ memLp_of_hasLaw_gaussian (hX i) (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hsum_s : ∀ s : Finset (Fin n), MemLp (fun ω ↦ ∑ i ∈ s, ‖X i ω‖) 2 P := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hX_L2 a).norm.add ih
  have hsum_L2 : MemLp (fun ω ↦ ∑ i : Fin n, ‖X i ω‖) 2 P := hsum_s Finset.univ
  have hM_aem : AEMeasurable (fun ω ↦ centralSampleMedian (X · ω)) P :=
    measurable_centralSampleMedian.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  have hM_L2 : MemLp (fun ω ↦ centralSampleMedian (X · ω)) 2 P := by
    refine hsum_L2.mono hM_aem.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hle_i : ∀ i : Fin n, ‖X i ω‖ ≤ ∑ j : Fin n, ‖X j ω‖ := fun i ↦
      Finset.single_le_sum (f := fun j ↦ ‖X j ω‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), Real.norm_eq_abs, abs_le]
    refine ⟨le_centralSampleMedian_of_forall_le fun i ↦ ?_,
      centralSampleMedian_le_of_forall_le fun i ↦ ?_⟩
    · linarith [hle_i i, neg_abs_le (X i ω), Real.norm_eq_abs (X i ω)]
    · linarith [hle_i i, le_abs_self (X i ω), Real.norm_eq_abs (X i ω)]
  have hind0 := indepFun_sub_sampleMean_sampleMean_of_iIndepFun hind hX
  have hind_med : IndepFun
      (fun ω ↦ centralSampleMedian (X · ω) - sampleMean (X · ω))
      (fun ω ↦ sampleMean (X · ω)) P := by
    have hcomp := hind0.comp measurable_centralSampleMedian measurable_id
    have heq : ((centralSampleMedian : (Fin n → ℝ) → ℝ) ∘
        fun ω i ↦ X i ω - sampleMean (X · ω)) =
        fun ω ↦ centralSampleMedian (X · ω) - sampleMean (X · ω) := by
      funext ω; dsimp only [Function.comp_apply]
      have hsub : (fun i ↦ X i ω - sampleMean (X · ω)) =
          fun i ↦ X i ω + (-sampleMean (X · ω)) := funext fun _ ↦ sub_eq_add_neg _ _
      rw [hsub, centralSampleMedian_add_const, ← sub_eq_add_neg]
    simpa only [heq, Function.id_comp] using hcomp
  have hident : ∀ i : Fin n, IdentDistrib (X i) (X 0) P P := fun i ↦
    { aemeasurable_fst := (hX i).aemeasurable
      aemeasurable_snd := (hX 0).aemeasurable
      map_eq := (hX i).map_eq.trans (hX 0).map_eq.symm }
  rw [monteCarloSwindle_variance_eq hM_L2 hX_L2 hind_med,
    variance_sampleMean hind hident (hX_L2 0), variance_of_hasLaw_gaussian_sq (hX 0),
    Fintype.card_fin]

end AncillaryEstimation

end Papers.arxiv_2303_07986
