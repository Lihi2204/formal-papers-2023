module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał G. Ciszewski, Jakob Söhl, Ton Leenen, Bart van Trigt, and Geurt Jongbloed, "Testing for no
effect in regression problems: a permutation approach", arXiv:2305.02685 (v3),
https://arxiv.org/abs/2305.02685v3. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Statistics.Dependence.Concordance.GradeCorrelation
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Papers.arxiv_2305_02685.PermutationInvariance
public import Papers.arxiv_2305_02685.RegressionModels
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Simulation Scenarios and Pesarin's Linear Regression Permutation Test

Formalizes the simulation scenarios, rank-correlation comparisons, and linear-regression
permutation test comparison of Appendix A (`main.tex`, lines 518–812) of
Ciszewski, Söhl, Leenen, van Trigt, and Jongbloed (`arXiv:2305.02685v3`), building on the
hypothesis classes $\mathcal{F}_{\mathrm{LR}}$ (`linearRegressionClass`) and
$\mathcal{F}_{\mathrm{NN}}$ (`feedforwardNetClass`) defined in `RegressionModels.lean`:

- **Simulation Scenario 1 (Independent predictors & response)**: When $X_1, X_2 \sim
  \mathcal{N}(0, 1)$ and $Y \sim \mathrm{Unif}[0, 1]$ are mutually independent, $H_0$ holds for
  every measurable class $\mathcal{F}$ and Pearson correlation, Spearman grade correlation, and
  Kendall's $\tau$ all vanish (`scenario1_null_and_zero_correlations`).
- **Simulation Scenarios 2 & 3 (Symmetric nonlinear dependence
  $Y = \log|X_1| + X_2^2 + \epsilon$)**: General reflection-symmetry vanishing
  (`pearsonCorr_eq_zero_of_map_neg_eq`, `kendallTauFun_eq_zero_of_map_neg_eq`,
  `spearmanGradeCorr_eq_zero_of_map_neg_eq`), showing that $(-X_2, Y) \stackrel{d}{=} (X_2, Y)$
  forces zero Pearson, Spearman, and Kendall correlation between $X_2$ and $Y$
  (`scenario23_zero_correlations`), while $X_2$ and $Y$ are genuinely dependent
  (`scenario23_not_indepFun`) and $H_0$ fails for both $\mathcal{F}_{\mathrm{LR}}$ and
  $\mathcal{F}_{\mathrm{NN}}(30, 30, 30)$ (`scenario23_not_null_linear`,
  `scenario23_not_null_neuralNet`).
- **Simulation Scenario 4 (Bivariate normal with correlation $\rho \in [0, 1]$)**: Exact
  correlation $\rho$, independence equivalence $\rho = 0$, and $H_0$ equivalence $\rho = 0$
  (`scenario4_bivariateGaussian_properties`).
- **Pesarin's linear regression test $T^*_\beta = \sum_{i=1}^n X_i Y_i$**: Factorization through
  $\{(f(x_i), y_i)\}_{i=1}^n$ (`pesarinTestStat_factors_through_evalFamily`) and exact algebraic and
  permutation-order equivalence with simple linear regression $R^2$
  (`simpleLinearRegression_rSquared_eq_pesarinTestStat`,
  `simpleLinearRegression_rSquared_le_iff_pesarin`).

## Source correspondence

- `main.tex` (`arXiv:2305.02685v3`, Appendix A):
  - Simulation scenarios (`lines 541–785`): `scenario1_null_and_zero_correlations`,
    `scenario23_zero_correlations`, `scenario23_not_indepFun`, `scenario23_not_null_linear`,
    `scenario23_not_null_neuralNet`, `scenario4_bivariateGaussian_properties`.
  - Pesarin comparison (`lines 788–812`): `pesarinTestStat`,
    `pesarinTestStat_factors_through_evalFamily`, `simpleLinearOLS`,
    `simpleLinearOLS_isEmpiricalRiskMinimizer`,
    `simpleLinearRegression_rSquared_eq_pesarinTestStat`,
    `simpleLinearRegression_rSquared_le_iff_pesarin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Simulation Scenarios 1–4 and Rank Correlation Comparisons (Appendix A) -/

section SimulationScenarios

/-- Symmetry-vanishing of Pearson correlation: if $(-X, Y)$ has the same joint distribution as
$(X, Y)$, then $\mathrm{Corr}(X, Y) = 0$. -/
theorem pearsonCorr_eq_zero_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hsym : μ.map (fun ω ↦ (-X ω, Y ω)) = μ.map (fun ω ↦ (X ω, Y ω))) :
    pearsonCorr X Y μ = 0 := by
  have hpi : ∀ (U V : Ω → ℝ), Measurable U → Measurable V →
      pearsonCorr U V μ = pearsonCorr Prod.fst Prod.snd (μ.map fun ω ↦ (U ω, V ω)) := by
    intro U V hU hV
    rw [pearsonCorr_def, pearsonCorr_def,
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        (hU.prodMk hV).aemeasurable,
      variance_map measurable_fst.aemeasurable (hU.prodMk hV).aemeasurable,
      variance_map measurable_snd.aemeasurable (hU.prodMk hV).aemeasurable]
    rfl
  have heq : pearsonCorr (-X) Y μ = pearsonCorr X Y μ := by
    rw [hpi (-X) Y hX.neg hY, hpi X Y hX hY]
    simp only [Pi.neg_apply]
    rw [hsym]
  rw [pearsonCorr_neg_left] at heq
  linarith

/-- Symmetry-vanishing of population Kendall's $\tau$: if $(-X, Y)$ has the same joint
distribution as $(X, Y)$, then $\tau_K(X, Y) = 0$. -/
theorem kendallTauFun_eq_zero_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hsym : μ.map (fun ω ↦ (-X ω, Y ω)) = μ.map (fun ω ↦ (X ω, Y ω))) :
    kendallTauFun X Y μ = 0 := by
  have hmap : (μ.map fun ω ↦ (X ω, Y ω)).map (Prod.map Neg.neg id) =
      μ.map fun ω ↦ (X ω, Y ω) := by
    rw [Measure.map_map (measurable_neg.prodMap measurable_id) (hX.prodMk hY)]
    exact hsym
  have hneg := kendallTau_map_prodMap_of_strictAnti_strictMono
    (μ.map fun ω ↦ (X ω, Y ω)) (fun _ _ h ↦ neg_lt_neg h) strictMono_id
  rw [hmap, ← kendallTauFun_def] at hneg
  linarith

/-- Symmetry-vanishing of population Spearman grade correlation: if $(-X, Y)$ has the same joint
distribution as $(X, Y)$ and $X$ has an atom-free marginal law, then $\rho_S(X, Y) = 0$. -/
theorem spearmanGradeCorr_eq_zero_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (μ.map X)]
    (hsym : μ.map (fun ω ↦ (-X ω, Y ω)) = μ.map (fun ω ↦ (X ω, Y ω))) :
    spearmanGradeCorr X Y μ = 0 := by
  have hmapX : μ.map (-X) = μ.map X := by
    have hfst := congrArg Measure.fst hsym
    simp only [← Pi.neg_apply] at hfst
    rw [Measure.fst_map_prodMk hX.neg hY, Measure.fst_map_prodMk hX hY] at hfst
    exact hfst
  have hcdf_neg : ∀ x : ℝ, cdf (μ.map (-X)) (-x) = 1 - cdf (μ.map X) x := by
    intro x
    rw [hmapX, cdf_eq_real, cdf_eq_real]
    have hpre : (-X) ⁻¹' Set.Iic (-x) = X ⁻¹' Set.Ici x := by
      ext ω
      simp
    have h1 : (μ.map X).real (Set.Iic (-x)) = (μ.map X).real (Set.Ici x) := by
      conv_lhs => rw [← hmapX]
      rw [Measure.real, Measure.map_apply hX.neg measurableSet_Iic, hpre,
        ← Measure.map_apply hX measurableSet_Ici, ← Measure.real]
    have hcompl : (Set.Ici x) = (Set.Iio x)ᶜ := Set.compl_Iio.symm
    have hiio : (μ.map X).real (Set.Iio x) = (μ.map X).real (Set.Iic x) := by
      refine measureReal_eq_measureReal_of_null_sdiff Set.Iio_subset_Iic_self ?_
      have hsdiff : Set.Iic x \ Set.Iio x = {x} := by
        ext t
        simp [le_antisymm_iff]
      rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    rw [h1, hcompl, measureReal_compl measurableSet_Iio, probReal_univ, hiio]
  have hU_memLp : MemLp (cdf (μ.map X) ∘ X) 2 μ :=
    (μ.map X).memLp_cdf_comp hX.aemeasurable 2
  have hcomp_eq : (cdf (μ.map (-X)) ∘ (-X)) = fun ω ↦ -(cdf (μ.map X) (X ω)) + 1 := by
    ext ω
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [hcdf_neg (X ω)]
    ring
  have heq_neg : spearmanGradeCorr (-X) Y μ = -spearmanGradeCorr X Y μ := by
    rw [spearmanGradeCorr_def, spearmanGradeCorr_def, hcomp_eq]
    change pearsonCorr (fun ω ↦ (-cdf (μ.map X) ∘ X) ω + 1) _ μ = _
    rw [pearsonCorr_add_const_left hU_memLp.neg 1, pearsonCorr_neg_left]
  have hpi : ∀ (U V : Ω → ℝ), Measurable U → Measurable V →
      spearmanGradeCorr U V μ =
        pearsonCorr (cdf (μ.map U) ∘ Prod.fst) (cdf (μ.map V) ∘ Prod.snd)
          (μ.map fun ω ↦ (U ω, V ω)) := by
    intro U V hU hV
    rw [spearmanGradeCorr_def, pearsonCorr_def, pearsonCorr_def,
      covariance_map
        ((monotone_cdf (μ.map U)).measurable.comp measurable_fst).aestronglyMeasurable
        ((monotone_cdf (μ.map V)).measurable.comp measurable_snd).aestronglyMeasurable
        (hU.prodMk hV).aemeasurable,
      variance_map ((monotone_cdf (μ.map U)).measurable.comp measurable_fst).aemeasurable
        (hU.prodMk hV).aemeasurable,
      variance_map ((monotone_cdf (μ.map V)).measurable.comp measurable_snd).aemeasurable
        (hU.prodMk hV).aemeasurable]
    rfl
  have heq_sym : spearmanGradeCorr (-X) Y μ = spearmanGradeCorr X Y μ := by
    rw [hpi (-X) Y hX.neg hY, hpi X Y hX hY, hmapX]
    simp only [Pi.neg_apply]
    rw [hsym]
  linarith

/-- **Simulation Scenario 1 (Appendix A, `lines 541–550`)**:
Let $X_1, X_2 \sim \mathcal{N}(0, 1)$ and $Y \sim \mathrm{Unif}[0, 1]$ be mutually independent
random variables. Then $H_0$ holds for every measurable class $\mathcal{F}$ (in particular
$\mathcal{F}_{\mathrm{LR}}$ and $\mathcal{F}_{\mathrm{NN}}(30, 30, 30)$), and Pearson
correlation, Spearman grade correlation, and Kendall's $\tau$ all vanish between each predictor
and $Y$. -/
theorem scenario1_null_and_zero_correlations
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ X₂ Y : Ω → ℝ} (hX₁ : HasLaw X₁ (gaussianReal 0 1) μ)
    (hX₂ : HasLaw X₂ (gaussianReal 0 1) μ)
    (hY : HasLaw Y (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, Y] i) μ) :
    (∀ (ℱ : Set ((Fin 2 → ℝ) → ℝ)), (∀ f ∈ ℱ, Measurable f) →
      RegressionNullHypothesis ℱ (fun ω ↦ ![X₁ ω, X₂ ω]) Y μ) ∧
    pearsonCorr X₁ Y μ = 0 ∧ pearsonCorr X₂ Y μ = 0 ∧
    spearmanGradeCorr X₁ Y μ = 0 ∧ spearmanGradeCorr X₂ Y μ = 0 ∧
    kendallTauFun X₁ Y μ = 0 ∧ kendallTauFun X₂ Y μ = 0 := by
  have h12 : IndepFun (fun ω ↦ ![X₁ ω, X₂ ω]) Y μ := by
    have hp := hIndep.indepFun_prodMk₀ (fun i ↦ match i with
      | 0 => hX₁.aemeasurable
      | 1 => hX₂.aemeasurable
      | 2 => hY.aemeasurable) 0 1 2 (by decide) (by decide)
    let g : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦ by fin_cases i <;> fun_prop
    have hcomp : (fun ω ↦ ![X₁ ω, X₂ ω]) = g ∘ fun ω ↦ (X₁ ω, X₂ ω) := by
      ext ω i
      fin_cases i <;> rfl
    rw [hcomp]
    exact hp.comp hg measurable_id
  have h1Y : IndepFun X₁ Y μ := hIndep.indepFun (by decide : (0 : Fin 3) ≠ 2)
  have h2Y : IndepFun X₂ Y μ := hIndep.indepFun (by decide : (1 : Fin 3) ≠ 2)
  have hX₁_memLp : MemLp X₁ 2 μ := hX₁.memLp (memLp_id_gaussianReal 2)
  have hX₂_memLp : MemLp X₂ 2 μ := hX₂.memLp (memLp_id_gaussianReal 2)
  have hY_memLp : MemLp Y 2 μ := by
    refine hY.memLp (MemLp.of_bound aestronglyMeasurable_id 1 ?_)
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], ht.2⟩
  have hU₁_memLp : MemLp (cdf (μ.map X₁) ∘ X₁) 2 μ :=
    (μ.map X₁).memLp_cdf_comp hX₁.aemeasurable 2
  have hU₂_memLp : MemLp (cdf (μ.map X₂) ∘ X₂) 2 μ :=
    (μ.map X₂).memLp_cdf_comp hX₂.aemeasurable 2
  have hUY_memLp : MemLp (cdf (μ.map Y) ∘ Y) 2 μ :=
    (μ.map Y).memLp_cdf_comp hY.aemeasurable 2
  refine ⟨fun ℱ hℱ ↦ RegressionNullHypothesis.of_indepFun hℱ h12.symm,
    h1Y.pearsonCorr_eq_zero hX₁_memLp hY_memLp,
    h2Y.pearsonCorr_eq_zero hX₂_memLp hY_memLp, ?_, ?_,
    h1Y.kendallTauFun_eq_zero hX₁.aemeasurable hY.aemeasurable,
    h2Y.kendallTauFun_eq_zero hX₂.aemeasurable hY.aemeasurable⟩
  · rw [spearmanGradeCorr_def]
    exact (h1Y.comp (monotone_cdf (μ.map X₁)).measurable
      (monotone_cdf (μ.map Y)).measurable).pearsonCorr_eq_zero hU₁_memLp hUY_memLp
  · rw [spearmanGradeCorr_def]
    exact (h2Y.comp (monotone_cdf (μ.map X₂)).measurable
      (monotone_cdf (μ.map Y)).measurable).pearsonCorr_eq_zero hU₂_memLp hUY_memLp

private lemma scenario23_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₁ X₂ ε : Ω → ℝ} {v₂ : ℝ≥0}
    (hX₁ : Measurable X₁) (hX₂ : HasLaw X₂ (gaussianReal 0 v₂) μ)
    (hX₂_meas : Measurable X₂) (hε : Measurable ε)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, ε] i) μ) :
    let Y : Ω → ℝ := fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω
    μ.map (fun ω ↦ (-X₂ ω, Y ω)) = μ.map (fun ω ↦ (X₂ ω, Y ω)) := by
  intro Y
  have hpair_indep : IndepFun X₂ (fun ω ↦ (X₁ ω, ε ω)) μ := by
    have hp := hIndep.indepFun_prodMk (fun i ↦ match i with
      | 0 => hX₁
      | 1 => hX₂_meas
      | 2 => hε) 0 2 1 (by decide) (by decide)
    exact hp.symm
  have hnegX₂ : μ.map (-X₂) = μ.map X₂ := by
    rw [show -X₂ = (fun x ↦ -x) ∘ X₂ from rfl, ← Measure.map_map measurable_neg hX₂_meas,
      hX₂.map_eq, gaussianReal_map_neg, neg_zero]
  have hjoint_pair : μ.map (fun ω ↦ (-X₂ ω, (X₁ ω, ε ω))) =
      μ.map (fun ω ↦ (X₂ ω, (X₁ ω, ε ω))) := by
    simp only [← Pi.neg_apply]
    rw [hpair_indep.neg_left.map_prod_eq_prod_map_map hX₂_meas.neg.aemeasurable
        (hX₁.prodMk hε).aemeasurable,
      hpair_indep.map_prod_eq_prod_map_map hX₂_meas.aemeasurable (hX₁.prodMk hε).aemeasurable,
      hnegX₂]
  let Φ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1, Real.log |q.2.1| + q.1 ^ 2 + q.2.2)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk
      (((Real.measurable_log.comp (continuous_abs.measurable.comp
        (measurable_fst.comp measurable_snd))).add
        (measurable_fst.pow_const 2)).add (measurable_snd.comp measurable_snd))
  have hcongr := congrArg (Measure.map Φ) hjoint_pair
  simp only [← Pi.neg_apply] at hcongr
  rw [Measure.map_map hΦ (hX₂_meas.neg.prodMk (hX₁.prodMk hε)),
    Measure.map_map hΦ (hX₂_meas.prodMk (hX₁.prodMk hε))] at hcongr
  have hL : (Φ ∘ fun ω ↦ ((-X₂) ω, (X₁ ω, ε ω))) = fun ω ↦ (-X₂ ω, Y ω) := by
    ext ω <;> simp [Φ, Y]
  have hR : (Φ ∘ fun ω ↦ (X₂ ω, (X₁ ω, ε ω))) = fun ω ↦ (X₂ ω, Y ω) := rfl
  rwa [hL, hR] at hcongr

private lemma gaussianReal_Ioo_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : ℝ} (hlr : l < r) :
    0 < gaussianReal m v (Set.Ioo l r) := by
  have hpre : Real.toEReal ⁻¹' Set.Ioo (l : EReal) (r : EReal) = Set.Ioo l r := by
    ext x
    simp
  rw [← hpre]
  exact TauCeti.Probability.gaussianReal_preimage_Ioo_pos m hv (EReal.coe_lt_coe_iff.2 hlr)

/-- **Simulation Scenarios 2 & 3 — Zero Rank/Linear Correlations under Reflection Symmetry
(Appendix A, `lines 590–692`)**:
For $X_1 \sim \mathcal{N}(a, 1)$, $X_2 \sim \mathcal{N}(0, v_2)$ ($v_2 > 0$), $\epsilon \sim
\mathcal{N}(0, v_\epsilon)$ mutually independent and $Y = \log|X_1| + X_2^2 + \epsilon$,
reflection symmetry $(-X_2, Y) \stackrel{d}{=} (X_2, Y)$ forces Pearson correlation, Spearman
grade correlation, and Kendall's $\tau$ between $X_2$ and $Y$ to vanish identically. -/
theorem scenario23_zero_correlations
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ X₂ ε : Ω → ℝ} {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0)
    (hX₁ : Measurable X₁) (hX₂ : HasLaw X₂ (gaussianReal 0 v₂) μ)
    (hX₂_meas : Measurable X₂) (hε : Measurable ε)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, ε] i) μ) :
    let Y : Ω → ℝ := fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω
    pearsonCorr X₂ Y μ = 0 ∧ spearmanGradeCorr X₂ Y μ = 0 ∧ kendallTauFun X₂ Y μ = 0 := by
  intro Y
  have hY_meas : Measurable Y :=
    ((Real.measurable_log.comp (continuous_abs.measurable.comp hX₁)).add
      (hX₂_meas.pow_const 2)).add hε
  have hsym := scenario23_map_neg_eq hX₁ hX₂ hX₂_meas hε hIndep
  have hnull : NullSingletonClass (μ.map X₂) := by
    rw [hX₂.map_eq]
    exact nullSingletonClass_gaussianReal hv₂
  exact ⟨pearsonCorr_eq_zero_of_map_neg_eq hX₂_meas hY_meas hsym,
    spearmanGradeCorr_eq_zero_of_map_neg_eq hX₂_meas hY_meas hsym,
    kendallTauFun_eq_zero_of_map_neg_eq hX₂_meas hY_meas hsym⟩

/-- **Simulation Scenarios 2 & 3 — Genuine Nonlinear Dependence (Appendix A, `lines 590–692`)**:
Despite having zero Pearson, Spearman, and Kendall correlation, $X_2$ and $Y = \log|X_1| + X_2^2
+ \epsilon$ are **not** independent whenever $v_2 > 0$. -/
theorem scenario23_not_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ X₂ ε : Ω → ℝ} {v₂ : ℝ≥0} (hv₂ : 0 < v₂)
    (hX₁ : Measurable X₁) (hX₂ : HasLaw X₂ (gaussianReal 0 v₂) μ)
    (hX₂_meas : Measurable X₂) (hε : Measurable ε)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, ε] i) μ) :
    ¬ IndepFun X₂ (fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω) μ := by
  intro hindYX
  let Z : Ω → ℝ := fun ω ↦ Real.log |X₁ ω| + ε ω
  have hZ_meas : Measurable Z :=
    (Real.measurable_log.comp (continuous_abs.measurable.comp hX₁)).add hε
  have hY_eq : (fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω) = fun ω ↦ Z ω + X₂ ω ^ 2 := by
    ext ω
    simp [Z]
    ring
  rw [hY_eq] at hindYX
  have hZX₂ : IndepFun Z X₂ μ := by
    have hp := hIndep.indepFun_prodMk (fun i ↦ match i with
      | 0 => hX₁
      | 1 => hX₂_meas
      | 2 => hε) 0 2 1 (by decide) (by decide)
    have hcomp : Z = (fun p : ℝ × ℝ ↦ Real.log |p.1| + p.2) ∘
        fun ω ↦ (![X₁, X₂, ε] 0 ω, ![X₁, X₂, ε] 2 ω) := by
      ext ω
      simp [Z]
    rw [hcomp]
    exact hp.comp
      ((Real.measurable_log.comp (continuous_abs.measurable.comp measurable_fst)).add
        measurable_snd)
      measurable_id
  let φ : ℝ → ℂ := fun t ↦ ∫ ω, Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂μ
  have hφ_cont : Continuous φ := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun t ↦ (by fun_prop : Measurable fun ω ↦
        Complex.exp ((t * Z ω : ℝ) * Complex.I)).aestronglyMeasurable)
      (fun t ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (integrable_const 1)
      (Filter.Eventually.of_forall fun ω ↦ by fun_prop)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hφ0 : φ 0 = 1 := by
    simp [φ]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.1 hφ_cont 0 (1 / 2) (by norm_num)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hφt_ne : φ t ≠ 0 := by
    have hdist : dist (φ t) (φ 0) < 1 / 2 := hδ_ball t (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      dsimp only [t]
      linarith)
    rw [hφ0, Complex.dist_eq] at hdist
    intro hzero
    rw [hzero, zero_sub, norm_neg, norm_one] at hdist
    linarith
  let f₁ : Ω → ℂ := fun ω ↦ Complex.exp ((t * Z ω : ℝ) * Complex.I)
  let f₂ : Ω → ℂ := fun ω ↦ Complex.exp ((t * X₂ ω ^ 2 : ℝ) * Complex.I)
  let f₂' : Ω → ℂ := fun ω ↦ Complex.exp ((-(t * X₂ ω ^ 2) : ℝ) * Complex.I)
  let gY : Ω → ℂ := fun ω ↦ Complex.exp ((t * (Z ω + X₂ ω ^ 2) : ℝ) * Complex.I)
  have hf₁_meas : Measurable f₁ := by fun_prop
  have hf₂_meas : Measurable f₂ := by fun_prop
  have hf₂'_meas : Measurable f₂' := by fun_prop
  have hgY_meas : Measurable gY := by fun_prop
  have hf₁_int : Integrable f₁ μ :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hf₂_int : Integrable f₂ μ :=
    Integrable.of_bound hf₂_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hf₂'_int : Integrable f₂' μ :=
    Integrable.of_bound hf₂'_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hgY_int : Integrable gY μ :=
    Integrable.of_bound hgY_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hmap_exp1 : Measurable fun z : ℝ ↦ Complex.exp ((t * z : ℝ) * Complex.I) := by fun_prop
  have hmap_exp2 : Measurable fun x : ℝ ↦ Complex.exp ((t * x ^ 2 : ℝ) * Complex.I) := by fun_prop
  have hmap_exp2' : Measurable fun x : ℝ ↦ Complex.exp ((-(t * x ^ 2) : ℝ) * Complex.I) := by
    fun_prop
  have hind_f₁f₂ : IndepFun f₁ f₂ μ := hZX₂.comp hmap_exp1 hmap_exp2
  have hind_gYf₂' : IndepFun gY f₂' μ := hindYX.symm.comp hmap_exp1 hmap_exp2'
  have hmul1 : (∫ ω, gY ω ∂μ) = (∫ ω, f₁ ω ∂μ) * (∫ ω, f₂ ω ∂μ) := by
    have heq : gY = fun ω ↦ f₁ ω * f₂ ω := by
      ext ω
      simp only [gY, f₁, f₂, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [heq]
    exact hind_f₁f₂.integral_fun_mul_eq_mul_integral
      hf₁_int.aestronglyMeasurable hf₂_int.aestronglyMeasurable
  have hmul2 : (∫ ω, f₁ ω ∂μ) = (∫ ω, gY ω ∂μ) * (∫ ω, f₂' ω ∂μ) := by
    have heq : f₁ = fun ω ↦ gY ω * f₂' ω := by
      ext ω
      simp only [gY, f₁, f₂', ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [heq]
    exact hind_gYf₂'.integral_fun_mul_eq_mul_integral
      hgY_int.aestronglyMeasurable hf₂'_int.aestronglyMeasurable
  have hprod_eq : (∫ ω, f₂ ω ∂μ) * (∫ ω, f₂' ω ∂μ) = 1 := by
    have hφ_eq : φ t = φ t * ((∫ ω, f₂ ω ∂μ) * (∫ ω, f₂' ω ∂μ)) := by
      change (∫ ω, f₁ ω ∂μ) = (∫ ω, f₁ ω ∂μ) * ((∫ ω, f₂ ω ∂μ) * (∫ ω, f₂' ω ∂μ))
      rw [← mul_assoc, ← hmul1, ← hmul2]
    exact mul_left_cancel₀ hφt_ne (by simpa [mul_one] using hφ_eq.symm)
  have hprod_fubini : (∫ ω, f₂ ω ∂μ) * (∫ ω, f₂' ω ∂μ) =
      ∫ p : Ω × Ω, Complex.exp ((t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
    rw [← integral_prod_mul f₂ f₂']
    congr 1
    ext p
    simp only [f₂, f₂', ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod_fubini] at hprod_eq
  have hre_eq : (∫ p : Ω × Ω, Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2)) ∂(μ.prod μ)) = 1 := by
    have hcos_eq : (fun p : Ω × Ω ↦ Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2))) =
        fun p : Ω × Ω ↦
          RCLike.re (Complex.exp ((t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2) : ℝ) * Complex.I)) := by
      ext p
      exact (Complex.exp_ofReal_mul_I_re _).symm
    have hint_prod : Integrable
        (fun p : Ω × Ω ↦ Complex.exp ((t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2) : ℝ) * Complex.I))
        (μ.prod μ) :=
      Integrable.of_bound (by fun_prop : Measurable fun p : Ω × Ω ↦
        Complex.exp ((t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2) : ℝ) * Complex.I)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    rw [hcos_eq, integral_re hint_prod]
    exact congrArg RCLike.re hprod_eq
  have hcos_int_zero :
      (∫ p : Ω × Ω, (1 - Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2))) ∂(μ.prod μ)) = 0 := by
    have hint_cos : Integrable
        (fun p : Ω × Ω ↦ Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2))) (μ.prod μ) :=
      Integrable.of_bound (by fun_prop : Measurable fun p : Ω × Ω ↦
        Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ (Real.abs_cos_le_one _))
    rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul,
      hre_eq, sub_self]
  have hae_zero : ∀ᵐ p : Ω × Ω ∂(μ.prod μ),
      1 - Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2)) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun p ↦ sub_nonneg.2 (Real.cos_le_one _)) ?_).1
      hcos_int_zero
    exact (integrable_const 1).sub
      (Integrable.of_bound (by fun_prop : Measurable fun p : Ω × Ω ↦
        Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ Real.abs_cos_le_one _))
  let b : ℝ := min 1 (Real.sqrt (π / t))
  have hb_pos : 0 < b := lt_min zero_lt_one (Real.sqrt_pos.2 (div_pos Real.pi_pos ht_pos))
  let a : ℝ := b / 2
  have ha_pos : 0 < a := half_pos hb_pos
  have hab : a < b := half_lt_self hb_pos
  have hrect_pos : 0 < (μ.prod μ) ((X₂ ⁻¹' Set.Ioo 0 a) ×ˢ (X₂ ⁻¹' Set.Ioo a b)) := by
    rw [Measure.prod_prod, ← Measure.map_apply hX₂_meas measurableSet_Ioo,
      ← Measure.map_apply hX₂_meas measurableSet_Ioo, hX₂.map_eq]
    exact ENNReal.mul_pos
      (gaussianReal_Ioo_pos 0 hv₂.ne' ha_pos).ne'
      (gaussianReal_Ioo_pos 0 hv₂.ne' hab).ne'
  have hsub_null : ((X₂ ⁻¹' Set.Ioo 0 a) ×ˢ (X₂ ⁻¹' Set.Ioo a b)) ⊆
      {p : Ω × Ω | 1 - Real.cos (t * (X₂ p.1 ^ 2 - X₂ p.2 ^ 2)) ≠ 0} := by
    rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    have hsq1 : X₂ ω₁ ^ 2 < X₂ ω₂ ^ 2 := by nlinarith
    have hsq2 : X₂ ω₂ ^ 2 - X₂ ω₁ ^ 2 < b ^ 2 := by nlinarith
    have hb2 : b ^ 2 ≤ π / t := by
      calc b ^ 2 ≤ (Real.sqrt (π / t)) ^ 2 :=
            sq_le_sq' (by linarith [min_le_right 1 (Real.sqrt (π / t))])
              (min_le_right 1 (Real.sqrt (π / t)))
        _ = π / t := Real.sq_sqrt (div_pos Real.pi_pos ht_pos).le
    have harg_neg : t * (X₂ ω₁ ^ 2 - X₂ ω₂ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg ht_pos (sub_neg.2 hsq1)
    have harg_gt : -π < t * (X₂ ω₁ ^ 2 - X₂ ω₂ ^ 2) := by
      have h1 : t * (X₂ ω₂ ^ 2 - X₂ ω₁ ^ 2) < t * (π / t) :=
        mul_lt_mul_of_pos_left (hsq2.trans_le hb2) ht_pos
      rw [mul_div_cancel₀ _ ht_pos.ne'] at h1
      have harg_eq : t * (X₂ ω₁ ^ 2 - X₂ ω₂ ^ 2) = -(t * (X₂ ω₂ ^ 2 - X₂ ω₁ ^ 2)) := by ring
      rw [harg_eq]
      exact neg_lt_neg h1
    have hcos_lt : Real.cos (t * (X₂ ω₁ ^ 2 - X₂ ω₂ ^ 2)) < 1 := by
      rw [← Real.cos_neg, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    linarith
  exact hrect_pos.ne' (measure_mono_null hsub_null (ae_iff.1 hae_zero))

/-- In Scenarios 2 & 3 ($Y = \log|X_1| + X_2^2 + \epsilon$ with $v_2 > 0$), the null hypothesis
$H_0$ fails for the linear regression class $\mathcal{F}_{\mathrm{LR}}$ (`¬ H_0`). -/
theorem scenario23_not_null_linear
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ X₂ ε : Ω → ℝ} {v₂ : ℝ≥0} (hv₂ : 0 < v₂)
    (hX₁ : Measurable X₁) (hX₂ : HasLaw X₂ (gaussianReal 0 v₂) μ)
    (hX₂_meas : Measurable X₂) (hε : Measurable ε)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, ε] i) μ) :
    ¬ RegressionNullHypothesis (linearRegressionClass 2)
      (fun ω ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![X₁ ω, X₂ ω])
      (fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω) μ := by
  intro hnull
  have hf : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∈ linearRegressionClass 2 :=
    ⟨EuclideanSpace.single 1 1, 0, funext fun x ↦ by
      simp [EuclideanSpace.inner_single_left, add_zero]⟩
  have hind := (hnull.indepFun_eval hf).symm
  change IndepFun X₂ (fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω) μ at hind
  exact scenario23_not_indepFun hv₂ hX₁ hX₂ hX₂_meas hε hIndep hind

/-- In Scenarios 2 & 3 ($Y = \log|X_1| + X_2^2 + \epsilon$ with $v_2 > 0$), the null hypothesis
$H_0$ fails for the 3-layer ReLU neural network class $\mathcal{F}_{\mathrm{NN}}(30, 30, 30)$. -/
theorem scenario23_not_null_neuralNet
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ X₂ ε : Ω → ℝ} {v₂ : ℝ≥0} (hv₂ : 0 < v₂)
    (hX₁ : Measurable X₁) (hX₂ : HasLaw X₂ (gaussianReal 0 v₂) μ)
    (hX₂_meas : Measurable X₂) (hε : Measurable ε)
    (hIndep : iIndepFun (fun i : Fin 3 ↦ ![X₁, X₂, ε] i) μ) :
    ¬ RegressionNullHypothesis (feedforwardNetClass NeuralNetwork.relu 2 [30, 30, 30])
      (fun ω ↦ ![X₁ ω, X₂ ω])
      (fun ω ↦ Real.log |X₁ ω| + X₂ ω ^ 2 + ε ω) μ := by
  intro hnull
  have hf : (fun x : Fin 2 → ℝ ↦ x 1) ∈
      feedforwardNetClass NeuralNetwork.relu 2 [30, 30, 30] :=
    coord_mem_feedforwardNetClass_relu 2 [30, 30, 30] (fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega) 1
  have hind := (hnull.indepFun_eval hf).symm
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hind
  exact scenario23_not_indepFun hv₂ hX₁ hX₂ hX₂_meas hε hIndep hind

/-- Bivariate normal covariance matrix $\Sigma(\rho) = \begin{pmatrix} 1 & \rho \\ \rho & 1
\end{pmatrix}$ (Simulation Scenario 4, Appendix A, `lines 744–785`). -/
@[expose, nolint defsWithUnderscore] def bivariateCorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

lemma bivariateCorrMatrix_def (ρ : ℝ) :
    bivariateCorrMatrix ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ :=
  rfl

lemma bivariateCorrMatrix_posSemidef {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateCorrMatrix ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bivariateCorrMatrix]
  · have h1m : 0 ≤ (1 - ρ) * (1 + ρ) :=
      mul_nonneg (by linarith [hρ.2]) (by linarith [hρ.1])
    simp only [dotProduct, Matrix.mulVec, bivariateCorrMatrix, Matrix.of_apply, Fin.sum_univ_two,
      star_trivial, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    nlinarith [sq_nonneg (u 0 + ρ * u 1), sq_nonneg (u 1), mul_nonneg h1m (sq_nonneg (u 1))]

/-- **Simulation Scenario 4 (Appendix A, `lines 744–785`)**:
For $(X, Y) \sim \mathcal{N}\!\left(\begin{bmatrix} 0 \\ 0 \end{bmatrix},
\begin{bmatrix} 1 & \rho \\ \rho & 1 \end{bmatrix}\right)$ with $\rho \in [0, 1]$ (more generally
$\rho \in [-1, 1]$):
1. The Pearson correlation of $X$ and $Y$ equals $\rho$.
2. $X$ and $Y$ are independent if and only if $\rho = 0$.
3. The null hypothesis $H_0$ for $\mathcal{F}_{\mathrm{LR}}$ holds if and only if $\rho = 0$. -/
theorem scenario4_bivariateGaussian_properties {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (bivariateCorrMatrix ρ)
    let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 1
    pearsonCorr X Y P = ρ ∧
    (IndepFun X Y P ↔ ρ = 0) ∧
    (RegressionNullHypothesis (linearRegressionClass 1)
      (fun z ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ X z) Y P ↔ ρ = 0) := by
  intro P X Y
  have hS : (bivariateCorrMatrix ρ).PosSemidef := bivariateCorrMatrix_posSemidef hρ
  have hcov_mat : TauCeti.covMatrix P = bivariateCorrMatrix ρ :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS
  have hX_memLp : MemLp X 2 P :=
    (IsGaussian.hasGaussianLaw_id (μ := P).map_fun
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)).memLp_two
  have hY_memLp : MemLp Y 2 P :=
    (IsGaussian.hasGaussianLaw_id (μ := P).map_fun
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)).memLp_two
  have hcov01 : cov[X, Y; P] = ρ := by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hcov_mat
    simpa [TauCeti.covMatrix_apply, bivariateCorrMatrix, X, Y] using h01
  have hvar0 : Var[X; P] = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hcov_mat
    rw [TauCeti.covMatrix_apply, covariance_self hX_memLp.aemeasurable] at h00
    simpa [bivariateCorrMatrix, X] using h00
  have hvar1 : Var[Y; P] = 1 := by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hcov_mat
    rw [TauCeti.covMatrix_apply, covariance_self hY_memLp.aemeasurable] at h11
    simpa [bivariateCorrMatrix, Y] using h11
  have hcorr : pearsonCorr X Y P = ρ := by
    rw [pearsonCorr_def, hcov01, hvar0, hvar1]
    norm_num
  have hind : IndepFun X Y P ↔ ρ = 0 := by
    refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← hcorr]
      exact h.pearsonCorr_eq_zero hX_memLp hY_memLp
    · subst h0
      let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
      let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
      have hAB : A * bivariateCorrMatrix 0 * B.transpose = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [A, B, bivariateCorrMatrix, Matrix.mul_apply]
      have himg := (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff
        (0 : EuclideanSpace ℝ (Fin 2)) hS A B).2 hAB
      let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v 0
      have hcompA : (π₀ ∘ fun z ↦ A.toEuclideanLin z) = X := by
        ext z
        simp [π₀, A, X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hcompB : (π₀ ∘ fun z ↦ B.toEuclideanLin z) = Y := by
        ext z
        simp [π₀, B, Y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hres := himg.comp (by fun_prop : Measurable π₀) (by fun_prop : Measurable π₀)
      dsimp only [P]
      rwa [hcompA, hcompB] at hres
  refine ⟨hcorr, hind, ?_⟩
  let X₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ X z
  refine ⟨fun hnull ↦ ?_, fun h0 ↦ ?_⟩
  · have hf : (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∈ linearRegressionClass 1 :=
      ⟨EuclideanSpace.single 0 1, 0, funext fun v ↦ by
        simp [EuclideanSpace.inner_single_left, add_zero]⟩
    have hYX := hnull.indepFun_eval hf
    have hcomp : (fun z ↦ (X₁ z) 0) = X := rfl
    rw [hcomp] at hYX
    exact hind.1 hYX.symm
  · have hXY : IndepFun Y X P := (hind.2 h0).symm
    have htoLp : Measurable fun t : ℝ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t :=
      (WithLp.measurable_toLp (p := 2) (X := Fin 1 → ℝ)).comp
        (measurable_pi_iff.2 fun _ ↦ measurable_id)
    have hYX₁ : IndepFun Y X₁ P := hXY.comp measurable_id htoLp
    exact RegressionNullHypothesis.of_indepFun
      (fun _ hf ↦ measurable_of_mem_linearRegressionClass hf) hYX₁

end SimulationScenarios

/-! ### 2. Pesarin's Linear Regression Permutation Test $T^*_\beta$ (Appendix A) -/

section PesarinComparison

/-- Pesarin's permutation test statistic for linear regression (Appendix A, `line 793` of
`arXiv:2305.02685v3`):
$$T^*_\beta(x, y) = \sum_{i=1}^n x_i y_i.$$ -/
@[expose, nolint defsWithUnderscore] def pesarinTestStat {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

lemma pesarinTestStat_def {n : ℕ} (x y : Fin n → ℝ) :
    pesarinTestStat x y = ∑ i : Fin n, x i * y i :=
  rfl

/-- Factorization of Pesarin's test statistic $T^*_\beta$ through $\{(f(x_i), y_i)\}_{i=1}^n$
whenever $\mathrm{id} \in \mathcal{F}$ (Appendix A, `line 797`: "the test statistic can be
chosen freely as long as it can be calculated using the sample $\{(f(x_i), y_i)\}_i$"). -/
theorem pesarinTestStat_factors_through_evalFamily {n : ℕ} {ℱ : Set (ℝ → ℝ)}
    (hid : (id : ℝ → ℝ) ∈ ℱ) (x y : Fin n → ℝ) :
    pesarinTestStat x y =
      ∑ i : Fin n, (evalFamily ℱ (x i) ⟨id, hid⟩) * y i :=
  rfl

/-- Simple 1D affine predictor $u \mapsto \hat{\alpha} + \hat{\beta} u$ fitted by ordinary least
squares on $(x, y) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore] noncomputable def simpleLinearOLS {n : ℕ} (x y : Fin n → ℝ)
    (u : ℝ) : ℝ :=
  let βHat := (∑ i : Fin n, (x i - Statistics.sampleMean x) * (y i - Statistics.sampleMean y)) /
    Statistics.totalSumSquares x
  let αHat := Statistics.sampleMean y - βHat * Statistics.sampleMean x
  αHat + βHat * u

lemma simpleLinearOLS_def {n : ℕ} (x y : Fin n → ℝ) :
    simpleLinearOLS x y = fun u ↦
      let βHat :=
        (∑ i : Fin n, (x i - Statistics.sampleMean x) * (y i - Statistics.sampleMean y)) /
          Statistics.totalSumSquares x
      let αHat := Statistics.sampleMean y - βHat * Statistics.sampleMean x
      αHat + βHat * u :=
  rfl

/-- Ordinary least squares optimality of `simpleLinearOLS x y` over the 1D affine function class
$\{u \mapsto \alpha + \beta u : \alpha, \beta \in \mathbb{R}\}$ whenever
$0 < \mathrm{TSS}(x)$. -/
theorem simpleLinearOLS_isEmpiricalRiskMinimizer {n : ℕ} {x y : Fin n → ℝ}
    (htssX : 0 < Statistics.totalSumSquares x) :
    IsEmpiricalRiskMinimizer
      {f : ℝ → ℝ | ∃ α β : ℝ, f = fun u ↦ α + β * u}
      quadraticLoss x y (simpleLinearOLS x y) := by
  let xBar := Statistics.sampleMean x
  let yBar := Statistics.sampleMean y
  let Sxy := ∑ i : Fin n, (x i - xBar) * (y i - yBar)
  let Sxx := Statistics.totalSumSquares x
  let βHat := Sxy / Sxx
  let αHat := yBar - βHat * xBar
  have hSxx_ne : Sxx ≠ 0 := htssX.ne'
  refine ⟨⟨αHat, βHat, rfl⟩, ?_⟩
  rintro _ ⟨α, β, rfl⟩
  have hdev_x : ∑ i : Fin n, (x i - xBar) = 0 := Statistics.sum_sub_sampleMean_eq_zero x
  have hdev_y : ∑ i : Fin n, (y i - yBar) = 0 := Statistics.sum_sub_sampleMean_eq_zero y
  have hdecomp : ∀ (a b : ℝ),
      empiricalRisk quadraticLoss (fun u ↦ a + b * u) x y =
        ∑ i : Fin n, ((y i - yBar) - b * (x i - xBar)) ^ 2 +
          (n : ℝ) * ((yBar - a) - b * xBar) ^ 2 := by
    intro a b
    rw [empiricalRisk_def]
    have hterm : ∀ i : Fin n,
        (y i - (a + b * x i)) ^ 2 =
          ((y i - yBar) - b * (x i - xBar)) ^ 2 + ((yBar - a) - b * xBar) ^ 2 +
            2 * ((yBar - a) - b * xBar) * ((y i - yBar) - b * (x i - xBar)) := fun i ↦ by
      ring
    simp only [quadraticLoss_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hdev_y, hdev_x, mul_zero, sub_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hslope : ∀ b : ℝ,
      ∑ i : Fin n, ((y i - yBar) - b * (x i - xBar)) ^ 2 =
        Statistics.totalSumSquares y - Sxy ^ 2 / Sxx + (b - βHat) ^ 2 * Sxx := by
    intro b
    have hterm : ∀ i : Fin n,
        ((y i - yBar) - b * (x i - xBar)) ^ 2 =
          (y i - yBar) ^ 2 - 2 * b * ((x i - xBar) * (y i - yBar)) +
            b ^ 2 * (x i - xBar) ^ 2 := fun i ↦ by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Statistics.totalSumSquares_def y, ← Statistics.totalSumSquares_def x]
    change Statistics.totalSumSquares y - 2 * b * Sxy + b ^ 2 * Sxx =
      Statistics.totalSumSquares y - Sxy ^ 2 / Sxx + (b - Sxy / Sxx) ^ 2 * Sxx
    field_simp [hSxx_ne]
    ring
  change empiricalRisk quadraticLoss (fun u ↦ αHat + βHat * u) x y ≤
    empiricalRisk quadraticLoss (fun u ↦ α + β * u) x y
  rw [hdecomp αHat βHat, hdecomp α β, hslope βHat, hslope β]
  have h1 : (yBar - αHat) - βHat * xBar = 0 := by
    dsimp [αHat]
    ring
  rw [h1, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, add_zero]
  have h2 : 0 ≤ (β - βHat) ^ 2 * Sxx := mul_nonneg (sq_nonneg _) htssX.le
  have h3 : 0 ≤ (n : ℝ) * ((yBar - α) - β * xBar) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- **Exact algebraic and permutation-order link between $R^2$ and Pesarin's $T^*_\beta$
(Appendix A, `lines 793–812`)**:
For 1D simple linear regression with intercept on $(x, y)$ where $0 < \mathrm{TSS}(x)$ and
$0 < \mathrm{TSS}(y)$,
$$R^2(x, y) = \frac{\big(T^*_\beta(x, y) - n \bar{x} \bar{y}\big)^2}
{\mathrm{TSS}(x)\,\mathrm{TSS}(y)}.$$
In particular, since $\overline{y \circ \tau} = \bar{y}$ and $\mathrm{TSS}(y \circ \tau) =
\mathrm{TSS}(y)$ for every permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$, $R^2(x, y \circ
\tau)$ is a strictly monotone function of $|T^*_\beta(x, y \circ \tau) - n \bar{x} \bar{y}|$. -/
theorem simpleLinearRegression_rSquared_eq_pesarinTestStat {n : ℕ}
    {x y : Fin n → ℝ} (htssX : 0 < Statistics.totalSumSquares x)
    (htssY : 0 < Statistics.totalSumSquares y) :
    sampleRSquared (simpleLinearOLS x y) x y =
      (pesarinTestStat x y - (n : ℝ) * Statistics.sampleMean x * Statistics.sampleMean y) ^ 2 /
        (Statistics.totalSumSquares x * Statistics.totalSumSquares y) := by
  let xBar := Statistics.sampleMean x
  let yBar := Statistics.sampleMean y
  let Sxy := ∑ i : Fin n, (x i - xBar) * (y i - yBar)
  let Sxx := Statistics.totalSumSquares x
  let Syy := Statistics.totalSumSquares y
  let βHat := Sxy / Sxx
  let αHat := yBar - βHat * xBar
  have hSxx_ne : Sxx ≠ 0 := htssX.ne'
  have hSyy_ne : Syy ≠ 0 := htssY.ne'
  have hSxy_eq : Sxy = pesarinTestStat x y - (n : ℝ) * xBar * yBar := by
    have hdev_x : ∑ i : Fin n, (x i - xBar) = 0 := Statistics.sum_sub_sampleMean_eq_zero x
    have hdev_y : ∑ i : Fin n, (y i - yBar) = 0 := Statistics.sum_sub_sampleMean_eq_zero y
    have hterm : ∀ i : Fin n,
        (x i - xBar) * (y i - yBar) =
          x i * y i - xBar * yBar - yBar * (x i - xBar) - xBar * (y i - yBar) := fun i ↦ by
      ring
    simp_rw [Sxy, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hdev_x, hdev_y, mul_zero,
      sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      pesarinTestStat_def]
    ring
  have hrss : (∑ i : Fin n, (y i - simpleLinearOLS x y (x i)) ^ 2) = Syy - Sxy ^ 2 / Sxx := by
    have hterm : ∀ i : Fin n,
        (y i - simpleLinearOLS x y (x i)) ^ 2 =
          (y i - yBar) ^ 2 - 2 * βHat * ((x i - xBar) * (y i - yBar)) +
            βHat ^ 2 * (x i - xBar) ^ 2 := fun i ↦ by
      dsimp [simpleLinearOLS, αHat, βHat, Sxy, Sxx, xBar, yBar]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Statistics.totalSumSquares_def y, ← Statistics.totalSumSquares_def x]
    change Syy - 2 * (Sxy / Sxx) * Sxy + (Sxy / Sxx) ^ 2 * Sxx = Syy - Sxy ^ 2 / Sxx
    field_simp [hSxx_ne]
    ring
  rw [sampleRSquared_def, hrss, ← Statistics.totalSumSquares_def y, hSxy_eq]
  change 1 - (Syy - (pesarinTestStat x y - (n : ℝ) * xBar * yBar) ^ 2 / Sxx) / Syy =
    (pesarinTestStat x y - (n : ℝ) * xBar * yBar) ^ 2 / (Sxx * Syy)
  field_simp [hSxx_ne, hSyy_ne]
  ring

/-- Permutation-invariance of the denominator and centering shift in `simpleLinearOLS`, giving
exact equivalence between $R^2$ ordering and centered $|T^*_\beta|$ ordering across permutations
$\sigma, \tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem simpleLinearRegression_rSquared_le_iff_pesarin {n : ℕ}
    {x y : Fin n → ℝ} (htssX : 0 < Statistics.totalSumSquares x)
    (htssY : 0 < Statistics.totalSumSquares y) (σ τ : Equiv.Perm (Fin n)) :
    sampleRSquared (simpleLinearOLS x (y ∘ σ)) x (y ∘ σ) ≤
      sampleRSquared (simpleLinearOLS x (y ∘ τ)) x (y ∘ τ) ↔
    |pesarinTestStat x (y ∘ σ) - (n : ℝ) * Statistics.sampleMean x * Statistics.sampleMean y| ≤
      |pesarinTestStat x (y ∘ τ) -
        (n : ℝ) * Statistics.sampleMean x * Statistics.sampleMean y| := by
  have htssσ : 0 < Statistics.totalSumSquares (y ∘ σ) := by
    rwa [Statistics.totalSumSquares_comp_equiv]
  have htssτ : 0 < Statistics.totalSumSquares (y ∘ τ) := by
    rwa [Statistics.totalSumSquares_comp_equiv]
  rw [simpleLinearRegression_rSquared_eq_pesarinTestStat htssX htssσ,
    simpleLinearRegression_rSquared_eq_pesarinTestStat htssX htssτ,
    Statistics.sampleMean_comp_equiv, Statistics.sampleMean_comp_equiv,
    Statistics.totalSumSquares_comp_equiv, Statistics.totalSumSquares_comp_equiv]
  have hden : 0 < Statistics.totalSumSquares x * Statistics.totalSumSquares y :=
    mul_pos htssX htssY
  rw [div_le_div_iff_of_pos_right hden, sq_le_sq]

end PesarinComparison

end Papers.arxiv_2305_02685
