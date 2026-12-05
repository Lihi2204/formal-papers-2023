module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_06552.Consistency
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Hypothesis Testing for No Overall Intervention Effect in LAGO Trials

Formalizes Section 5 (`\section{Hypothesis testing}`) of Bing,
Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`):

1. **Multi-Component Wald Chi-Squared Test for $H_0 : \boldsymbol{\beta}_1^* = 0$**: projection
   `treatmentProjMat`, covariance block `treatmentSubmatrix`, Wald statistic `lagoWaldStat`,
   asymptotic $\chi^2_p$ distribution (`tendstoInDistribution_lagoWaldStat_chiSquared`), and
   asymptotic size $\alpha$ (`tendsto_measureReal_lagoWaldStat_gt_quantile`).
2. **c-LAGO Implied Nulls ($\tilde{H}_0 : \mu_0 = \mu_1$ and $\gamma = 0$)**: intervention
   invariance (`glmMean_eq_of_treatmentCoeff_eq_zero`) and vanishing covariate-adjusted
   group-indicator effect $\gamma$ (`cLagoArmIntervention`, `cLagoGroupEffect`,
   `link_glmMean_cLagoArmIntervention`, `cLagoGroupEffect_eq_zero_of_treatmentCoeff_eq_zero`).
3. **Cross-Stage Outcome Independence Under $H_0$**: unconditional mutual independence and
   intervention-invariant marginal laws across all $K$ stages
   (`iIndepFun_outcomes_of_treatmentCoeff_eq_zero`) and two-stage specialization
   (`indepFun_stage1_stage2_outcomes_of_treatmentCoeff_eq_zero`).
4. **Two-Sample $Z$-Test in Homogeneous c-LAGO**: arm sizes/means (`cLagoArmSampleSize`,
   `cLagoArmMean`), pooled statistic `cLagoTwoSampleZ`, standard normal limit
   (`tendstoInDistribution_cLagoTwoSampleZ`), and two-sided asymptotic level $\alpha$
   (`tendsto_measureReal_abs_cLagoTwoSampleZ_gt_quantile`).

## Main declarations

* `Papers.arxiv_2307_06552.treatmentProjMat`, `Papers.arxiv_2307_06552.treatmentSubmatrix`,
  `Papers.arxiv_2307_06552.lagoWaldStat`,
  `Papers.arxiv_2307_06552.tendstoInDistribution_sqrt_treatmentCoeff`,
  `Papers.arxiv_2307_06552.tendstoInDistribution_lagoWaldStat_chiSquared`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_lagoWaldStat_gt_quantile`.
* `Papers.arxiv_2307_06552.glmMean_eq_of_treatmentCoeff_eq_zero`,
  `Papers.arxiv_2307_06552.cLagoArmIntervention`, `Papers.arxiv_2307_06552.cLagoGroupEffect`,
  `Papers.arxiv_2307_06552.cLagoGroupEffect_eq_zero_of_treatmentCoeff_eq_zero`.
* `Papers.arxiv_2307_06552.iIndepFun_outcomes_of_treatmentCoeff_eq_zero`,
  `Papers.arxiv_2307_06552.indepFun_stage1_stage2_outcomes_of_treatmentCoeff_eq_zero`.
* `Papers.arxiv_2307_06552.cLagoArmSampleSize`, `Papers.arxiv_2307_06552.cLagoArmMean`,
  `Papers.arxiv_2307_06552.cLagoTwoSampleZ`,
  `Papers.arxiv_2307_06552.tendstoInDistribution_cLagoTwoSampleZ`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_abs_cLagoTwoSampleZ_gt_quantile`.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`), Section
`\ref{testing section}`:
* L360–361: `treatmentProjMat`, `treatmentSubmatrix`, `lagoWaldStat`,
  `tendstoInDistribution_sqrt_treatmentCoeff`, `tendstoInDistribution_lagoWaldStat_chiSquared`,
  `tendstoInDistribution_lagoWaldStat_chiSquared_of_posDef`,
  `tendsto_measureReal_lagoWaldStat_gt_quantile`, `tendsto_measureReal_lagoWaldStat_le_quantile`.
* L362–363, L366–367: `glmMean_eq_baseline_of_treatmentCoeff_eq_zero`,
  `glmMean_eq_of_treatmentCoeff_eq_zero`, `cLagoArmIntervention`, `cLagoGroupEffect`,
  `link_glmMean_cLagoArmIntervention`, `link_glmMean_cLagoArmIntervention_zero`,
  `cLagoGroupEffect_eq_zero_of_treatmentCoeff_eq_zero`.
* L364, L367: `iIndepFun_outcomes_of_treatmentCoeff_eq_zero`,
  `indepFun_stage1_stage2_outcomes_of_treatmentCoeff_eq_zero`.
* L364–365: `cLagoArmSampleSize`, `cLagoArmMean`, `cLagoTwoSampleZ`,
  `tendsto_cLagoArmSampleSize_atTop_of_ratio_pos`, `tendstoInDistribution_cLagoTwoSampleZ`,
  `tendsto_measureReal_abs_cLagoTwoSampleZ_gt_quantile`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. Multi-Component Wald Chi-Squared Test for $H_0 : \boldsymbol{\beta}_1^* = 0$ -/

section WaldChiSquaredTest

/-- Coordinate projection matrix $P_1 \in \mathbb{R}^{p \times (1 + p + q)}$ extracting the
treatment-effect subvector $\boldsymbol{\beta}_1 \in \mathbb{R}^p$ from a full GLM parameter vector
$\boldsymbol{\beta} = (\beta_0, \boldsymbol{\beta}_1^T, \boldsymbol{\beta}_2^T)^T$. -/
def treatmentProjMat (p q : ℕ) : Matrix (Fin p) (ParamIdx p q) ℝ :=
  Matrix.of fun l idx ↦ if idx = Sum.inr (Sum.inl l) then 1 else 0

/-- Definitional unfolding of `treatmentProjMat`. -/
theorem treatmentProjMat_def (p q : ℕ) :
    treatmentProjMat p q =
      Matrix.of fun l idx ↦ if idx = Sum.inr (Sum.inl l) then 1 else 0 := by rfl

/-- Entrywise evaluation of `treatmentProjMat`. -/
@[simp]
theorem treatmentProjMat_apply (p q : ℕ) (l : Fin p) (idx : ParamIdx p q) :
    treatmentProjMat p q l idx = if idx = Sum.inr (Sum.inl l) then 1 else 0 := by rfl

/-- Applying the Euclidean linear map of `treatmentProjMat p q` extracts `treatmentCoeff`. -/
@[simp]
theorem toEuclideanLin_treatmentProjMat {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) :
    (treatmentProjMat p q).toEuclideanLin β = treatmentCoeff β := by
  ext l
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    treatmentProjMat_apply]

/-- Principal $p \times p$ treatment covariance submatrix $\Sigma_{11}$ of $S$. -/
def treatmentSubmatrix {p q : ℕ} (S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun l₁ l₂ ↦ S (Sum.inr (Sum.inl l₁)) (Sum.inr (Sum.inl l₂))

/-- Definitional unfolding of `treatmentSubmatrix`. -/
theorem treatmentSubmatrix_def {p q : ℕ} (S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ) :
    treatmentSubmatrix S =
      Matrix.of fun l₁ l₂ ↦ S (Sum.inr (Sum.inl l₁)) (Sum.inr (Sum.inl l₂)) := by rfl

/-- Entrywise evaluation of `treatmentSubmatrix`. -/
@[simp]
theorem treatmentSubmatrix_apply {p q : ℕ} (S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ)
    (l₁ l₂ : Fin p) :
    treatmentSubmatrix S l₁ l₂ = S (Sum.inr (Sum.inl l₁)) (Sum.inr (Sum.inl l₂)) := by rfl

/-- Congruence identity $P_1 S P_1^T = S_{11}$. -/
theorem treatmentProjMat_mul_mul_transpose {p q : ℕ} (S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ) :
    treatmentProjMat p q * S * (treatmentProjMat p q)ᵀ = treatmentSubmatrix S := by
  ext l₁ l₂; simp [Matrix.mul_apply, treatmentProjMat_apply, treatmentSubmatrix_apply]

/-- If `S.PosSemidef`, then `(treatmentSubmatrix S).PosSemidef`. -/
theorem posSemidef_treatmentSubmatrix {p q : ℕ} {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    (hS : S.PosSemidef) : (treatmentSubmatrix S).PosSemidef := by
  rw [← treatmentProjMat_mul_mul_transpose]; exact posSemidef_mul_mul_transpose hS _

/-- If `S.PosDef`, then `(treatmentSubmatrix S).PosDef`. -/
theorem posDef_treatmentSubmatrix {p q : ℕ} {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    (hS : S.PosDef) : (treatmentSubmatrix S).PosDef := by
  have hinj : Function.Injective (fun l : Fin p ↦ (Sum.inr (Sum.inl l) : ParamIdx p q)) :=
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have heq : treatmentSubmatrix S =
      S.submatrix (fun l ↦ Sum.inr (Sum.inl l)) (fun l ↦ Sum.inr (Sum.inl l)) := by
    ext l₁ l₂; simp
  rw [heq]; exact hS.submatrix hinj

/-- Continuity of `treatmentSubmatrix`. -/
theorem continuous_treatmentSubmatrix {p q : ℕ} :
    Continuous (treatmentSubmatrix (p := p) (q := q)) :=
  continuous_matrix fun l₁ l₂ ↦
    (continuous_id (X := Matrix (ParamIdx p q) (ParamIdx p q) ℝ)).matrix_elem
      (Sum.inr (Sum.inl l₁)) (Sum.inr (Sum.inl l₂))

/-- Multi-component LAGO Wald chi-squared test statistic
$W_n = n \, \hat{\boldsymbol{\beta}}_1^T \hat{\Sigma}_{11}^{-1} \hat{\boldsymbol{\beta}}_1$ for
evaluating $H_0 : \boldsymbol{\beta}_1^* = 0$. -/
def lagoWaldStat {p q : ℕ} (n : ℕ) (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ) : ℝ :=
  (n : ℝ) * mahalanobisForm (treatmentSubmatrix SHat) (treatmentCoeff βHat)

/-- Definitional unfolding of `lagoWaldStat`. -/
theorem lagoWaldStat_def {p q : ℕ} (n : ℕ) (βHat : EuclideanSpace ℝ (ParamIdx p q))
    (SHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ) :
    lagoWaldStat n βHat SHat =
      (n : ℝ) * mahalanobisForm (treatmentSubmatrix SHat) (treatmentCoeff βHat) := by rfl

/-- Representation of `lagoWaldStat` as `mahalanobisForm` at
$\sqrt{n}\,\hat{\boldsymbol{\beta}}_1$. -/
theorem lagoWaldStat_eq_mahalanobisForm_sqrt {p q : ℕ} (n : ℕ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) (SHat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ) :
    lagoWaldStat n βHat SHat =
      mahalanobisForm (treatmentSubmatrix SHat) (Real.sqrt (n : ℝ) • treatmentCoeff βHat) := by
  rw [mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg n), lagoWaldStat_def]

/-- Under $H_0 : \mathrm{treatmentCoeff}\;\beta^* = 0$, `lagoWaldStat` equals
`ProbabilityTheory.compositeWaldStat` for `treatmentCoeff`. -/
theorem lagoWaldStat_eq_compositeWaldStat_of_treatmentCoeff_eq_zero {Ω : Type*} {p q : ℕ}
    (n : ℕ) {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (βHat : Ω → EuclideanSpace ℝ (ParamIdx p q))
    (SHat : Ω → Matrix (ParamIdx p q) (ParamIdx p q) ℝ) (ω : Ω) :
    lagoWaldStat n (βHat ω) (SHat ω) =
      compositeWaldStat (Real.sqrt (n : ℝ)) treatmentCoeff βStar βHat
        (fun ω' ↦ treatmentSubmatrix (SHat ω')) ω := by
  rw [compositeWaldStat_eq_mahalanobisForm, hH0, sub_zero, lagoWaldStat_eq_mahalanobisForm_sqrt]

/-- **Null Gaussian limit of $\sqrt{n}\,\hat{\boldsymbol{\beta}}_1$**. -/
theorem tendstoInDistribution_sqrt_treatmentCoeff
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} {p q : ℕ} {n : ι → ℕ} {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    {βHat : ∀ m, Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)} {U : Ω'' → EuclideanSpace ℝ (Fin p)}
    (hS_psd : S.PosSemidef) (hH0 : treatmentCoeff βStar = 0)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m : ℝ) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hU : HasLaw U (multivariateGaussian 0 (treatmentSubmatrix S)) P'') :
    TendstoInDistribution (fun m ω ↦ Real.sqrt (n m : ℝ) • treatmentCoeff (βHat m ω))
      l U P P'' := by
  let L := LinearMap.toContinuousLinearMap (treatmentProjMat p q).toEuclideanLin
  have hcomp : (fun m ω ↦ Real.sqrt (n m : ℝ) • treatmentCoeff (βHat m ω)) =
      fun m ω ↦ L (Real.sqrt (n m : ℝ) • (βHat m ω - βStar)) := by
    ext m ω r; simp [L, map_smul, map_sub, toEuclideanLin_treatmentProjMat, hH0]
  have hLZ_map : P'.map (fun ω' ↦ L (Z ω')) = multivariateGaussian 0 (treatmentSubmatrix S) := by
    let aff := fun x : EuclideanSpace ℝ (ParamIdx p q) ↦ (treatmentProjMat p q).toEuclideanLin x + 0
    have hfun : (fun ω' ↦ L (Z ω')) = aff ∘ Z := by ext ω'; simp [L, aff]
    have haff : Measurable aff := by
      have : aff = fun x ↦ L x + 0 := by ext x; simp [L, aff]
      exact this ▸ L.continuous.measurable.add_const 0
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable haff.aemeasurable hZ.aemeasurable, hZ.map_eq,
      map_affine_multivariateGaussian 0 hS_psd (treatmentProjMat p q) 0, map_zero, add_zero,
      treatmentProjMat_mul_mul_transpose]
  rw [hcomp]
  exact (tendstoInDistribution_congr_target_law (L.measurable.comp_aemeasurable hZ.aemeasurable)
    hU.aemeasurable (hLZ_map.trans hU.map_eq.symm)).mp (hAN.continuous_comp L.continuous)

private lemma measurable_mahalanobisForm_uncurry {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Measurable (fun p : Matrix κ κ ℝ × EuclideanSpace ℝ κ ↦ mahalanobisForm p.1 p.2) := by
  have hval : (fun p : Matrix κ κ ℝ × EuclideanSpace ℝ κ ↦ mahalanobisForm p.1 p.2) =
      fun p ↦ ∑ r : κ, ∑ c : κ, p.2 r * (p.1⁻¹ r c * p.2 c) := by
    ext p
    simp only [mahalanobisForm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hval]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ fun c _ ↦ ?_
  have hp2 : ∀ k : κ, Measurable (fun p : Matrix κ κ ℝ × EuclideanSpace ℝ κ ↦ p.2 k) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) k).measurable.comp measurable_snd
  have hp1rc : Measurable (fun p : Matrix κ κ ℝ × EuclideanSpace ℝ κ ↦ p.1⁻¹ r c) :=
    ((TauCeti.measurable_matrix_inv (m := κ) (𝕜 := ℝ)).eval_matrix (i := r) (j := c)).comp
      measurable_fst
  exact (hp2 r).mul (hp1rc.mul (hp2 c))

private lemma tendstoInDistribution_mahalanobisForm_chiSquared_aux
    {ι κ Ω' Ω'' : Type*} [Fintype κ] [DecidableEq κ] {Ω : ι → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {M₀ : Matrix κ κ ℝ}
    {U : ∀ m, Ω m → EuclideanSpace ℝ κ} {MHat : ∀ m, Ω m → Matrix κ κ ℝ}
    {U₀ : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → ℝ} (hM₀ : M₀.PosDef)
    (hU : TendstoInDistribution U l U₀ P P') (hU₀ : HasLaw U₀ (multivariateGaussian 0 M₀) P')
    (hMHat_meas : ∀ m, AEMeasurable (MHat m) (P m))
    (hMHat_conv : ∀ r c : κ, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |MHat m ω r c - M₀ r c|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card κ)) P'') :
    TendstoInDistribution (fun m ω ↦ mahalanobisForm (MHat m ω) (U m ω)) l W P P'' := by
  have hcont : Continuous (mahalanobisForm M₀) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hM₀)]; fun_prop
  have hLaw₀ := hasLaw_mahalanobisForm_multivariateGaussian_zero hM₀ hU₀
  have hAEM : ∀ m, AEMeasurable (fun ω ↦ mahalanobisForm (MHat m ω) (U m ω)) (P m) := fun m ↦ by
    change AEMeasurable ((fun p : Matrix κ κ ℝ × EuclideanSpace ℝ κ ↦
      mahalanobisForm p.1 p.2) ∘ fun ω ↦ (MHat m ω, U m ω)) (P m)
    exact measurable_mahalanobisForm_uncurry.comp_aemeasurable
      ((hMHat_meas m).prodMk (hU.forall_aemeasurable m))
  have hSlutsky := tendstoInDistribution_of_tendsto_measure_dist_ge
    (hU.continuous_comp (g := mahalanobisForm M₀) hcont) hAEM fun ε hε ↦ by
      simpa only [Real.dist_eq, raoScoreStat_eq_mahalanobisForm, Function.comp_apply] using
        tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge hM₀ hU hMHat_conv hε
  exact (tendstoInDistribution_congr_target_law hLaw₀.aemeasurable hW.aemeasurable
    (hLaw₀.map_eq.trans hW.map_eq.symm)).mp hSlutsky

/-- **Asymptotic $\chi^2_p$ distribution of the LAGO Wald test statistic under $H_0$**
(Section `\ref{testing section}`, lines 360–361). -/
theorem tendstoInDistribution_lagoWaldStat_chiSquared
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ} {n : ι → ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} {βHat : ∀ m, Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {SHat : ∀ m, Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)} {W : Ω'' → ℝ}
    (hS_psd : S.PosSemidef) (hS₁₁ : (treatmentSubmatrix S).PosDef)
    (hH0 : treatmentCoeff βStar = 0)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m : ℝ) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hSHat_meas : ∀ m, AEMeasurable (SHat m) (P m))
    (hSHat_conv : ∀ r c : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SHat m ω r c - S r c|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (p : ℝ)) P'') :
    TendstoInDistribution (fun m ω ↦ lagoWaldStat (n m) (βHat m ω) (SHat m ω)) l W P P'' := by
  have hU₀ : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (multivariateGaussian 0 (treatmentSubmatrix S))
      (multivariateGaussian 0 (treatmentSubmatrix S)) := HasLaw.id
  have hMain := tendstoInDistribution_mahalanobisForm_chiSquared_aux hS₁₁
    (tendstoInDistribution_sqrt_treatmentCoeff hS_psd hH0 hAN hZ hU₀) hU₀
    (fun m ↦ continuous_treatmentSubmatrix.measurable.comp_aemeasurable (hSHat_meas m))
    (fun l₁ l₂ ε hε ↦ hSHat_conv (Sum.inr (Sum.inl l₁)) (Sum.inr (Sum.inl l₂)) ε hε)
    (by simpa only [Fintype.card_fin] using hW)
  have hEq : (fun m ω ↦ lagoWaldStat (n m) (βHat m ω) (SHat m ω)) = fun m ω ↦
      mahalanobisForm (treatmentSubmatrix (SHat m ω))
        (Real.sqrt (n m : ℝ) • treatmentCoeff (βHat m ω)) :=
    funext₂ fun m ω ↦ lagoWaldStat_eq_mahalanobisForm_sqrt (n m) (βHat m ω) (SHat m ω)
  rwa [hEq]

/-- Specialization of `tendstoInDistribution_lagoWaldStat_chiSquared` when `S` is `PosDef`. -/
theorem tendstoInDistribution_lagoWaldStat_chiSquared_of_posDef
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ} {n : ι → ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} {βHat : ∀ m, Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {SHat : ∀ m, Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)} {W : Ω'' → ℝ}
    (hS : S.PosDef) (hH0 : treatmentCoeff βStar = 0)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m : ℝ) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hSHat_meas : ∀ m, AEMeasurable (SHat m) (P m))
    (hSHat_conv : ∀ r c : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SHat m ω r c - S r c|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (p : ℝ)) P'') :
    TendstoInDistribution (fun m ω ↦ lagoWaldStat (n m) (βHat m ω) (SHat m ω)) l W P P'' :=
  tendstoInDistribution_lagoWaldStat_chiSquared hS.posSemidef (posDef_treatmentSubmatrix hS)
    hH0 hAN hZ hSHat_meas hSHat_conv hW

private lemma hasLaw_mahalanobisForm_treatmentSubmatrix {p q : ℕ}
    {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ} (hS₁₁ : (treatmentSubmatrix S).PosDef) :
    HasLaw (fun x ↦ mahalanobisForm (treatmentSubmatrix S) x) (chiSquaredMeasure (p : ℝ))
      (multivariateGaussian 0 (treatmentSubmatrix S)) := by
  simpa only [Fintype.card_fin, id_eq] using hasLaw_mahalanobisForm_multivariateGaussian_zero hS₁₁
    (HasLaw.id (μ := multivariateGaussian 0 (treatmentSubmatrix S)))

/-- **Asymptotic level-$\alpha$ rejection calibration of the LAGO Wald chi-squared test**
(Section `\ref{testing section}`, lines 360–361). -/
theorem tendsto_measureReal_lagoWaldStat_gt_quantile
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ} {n : ι → ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} {βHat : ∀ m, Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {SHat : ∀ m, Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)} {α : ℝ}
    (hp : 0 < p) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hS_psd : S.PosSemidef) (hS₁₁ : (treatmentSubmatrix S).PosDef)
    (hH0 : treatmentCoeff βStar = 0)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m : ℝ) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hSHat_meas : ∀ m, AEMeasurable (SHat m) (P m))
    (hSHat_conv : ∀ r c : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SHat m ω r c - S r c|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real
      (chiSquaredRejectSet (p : ℝ) α (fun ω ↦ lagoWaldStat (n m) (βHat m ω) (SHat m ω))))
      l (𝓝 α) :=
  tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr hp) hα₀ hα₁
    (tendstoInDistribution_lagoWaldStat_chiSquared hS_psd hS₁₁ hH0 hAN hZ hSHat_meas hSHat_conv
      (hasLaw_mahalanobisForm_treatmentSubmatrix hS₁₁))
    (hasLaw_mahalanobisForm_treatmentSubmatrix hS₁₁)

/-- **Asymptotic $(1 - \alpha)$ acceptance probability of the LAGO Wald chi-squared test** under
$H_0 : \mathrm{treatmentCoeff}\;\boldsymbol{\beta}^* = 0$. -/
theorem tendsto_measureReal_lagoWaldStat_le_quantile
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {p q : ℕ} {n : ι → ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} {βHat : ∀ m, Ω m → EuclideanSpace ℝ (ParamIdx p q)}
    {S : Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {SHat : ∀ m, Ω m → Matrix (ParamIdx p q) (ParamIdx p q) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (ParamIdx p q)} {α : ℝ}
    (hp : 0 < p) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hS_psd : S.PosSemidef) (hS₁₁ : (treatmentSubmatrix S).PosDef)
    (hH0 : treatmentCoeff βStar = 0)
    (hAN : TendstoInDistribution
      (fun m ω ↦ Real.sqrt (n m : ℝ) • (βHat m ω - βStar)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hSHat_meas : ∀ m, AEMeasurable (SHat m) (P m))
    (hSHat_conv : ∀ r c : ParamIdx p q, ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |SHat m ω r c - S r c|}) l (𝓝 0)) :
    Tendsto (fun m ↦ (P m).real
      (chiSquaredAcceptSet (p : ℝ) α (fun ω ↦ lagoWaldStat (n m) (βHat m ω) (SHat m ω))))
      l (𝓝 (1 - α)) :=
  tendsto_measureReal_le_chiSquaredQuantile (Nat.cast_pos.mpr hp) hα₀ hα₁
    (tendstoInDistribution_lagoWaldStat_chiSquared hS_psd hS₁₁ hH0 hAN hZ hSHat_meas hSHat_conv
      (hasLaw_mahalanobisForm_treatmentSubmatrix hS₁₁))
    (hasLaw_mahalanobisForm_treatmentSubmatrix hS₁₁)

end WaldChiSquaredTest

/-! ### 2. c-LAGO Implied Null Hypotheses ($\tilde{H}_0 : \mu_0 = \mu_1$ and $\gamma = 0$) -/

section CLagoNullReductions

/-- Under $H_0 : \mathrm{treatmentCoeff}\;\beta^* = 0$, the linear predictor
$\langle (1, a^T, z^T)^T, \beta^* \rangle$ reduces to $\beta_0^* + \langle z, \beta_2^* \rangle$
for every intervention $a$. -/
theorem inner_designVec_of_treatmentCoeff_eq_zero {p q : ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (a : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    ⟪designVec a z, βStar⟫_ℝ = intercept βStar + ⟪z, covariateCoeff βStar⟫_ℝ := by
  rw [inner_designVec, hH0, inner_zero_left, add_zero, real_inner_comm (covariateCoeff βStar) z]

/-- Under $H_0 : \mathrm{treatmentCoeff}\;\beta^* = 0$, the GLM conditional mean
`glmMean h a z βStar` equals the intervention-free baseline mean
$h(\beta_0^* + \langle z, \beta_2^* \rangle)$. -/
theorem glmMean_eq_baseline_of_treatmentCoeff_eq_zero {p q : ℕ} (h : ℝ → ℝ)
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (a : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    glmMean h a z βStar = h (intercept βStar + ⟪z, covariateCoeff βStar⟫_ℝ) := by
  rw [glmMean_def, inner_designVec_of_treatmentCoeff_eq_zero hH0]

/-- **Implied equal-group-mean null $\tilde{H}_0 : \mu_0 = \mu_1$** (Section
`\ref{testing section}`, lines 362–363): if `treatmentCoeff βStar = 0`, then for any control
intervention `a₀`, any treatment intervention `a₁`, and any center covariate `z`,
`glmMean h a₀ z βStar = glmMean h a₁ z βStar`. -/
theorem glmMean_eq_of_treatmentCoeff_eq_zero {p q : ℕ} (h : ℝ → ℝ)
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (a₀ a₁ : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    glmMean h a₀ z βStar = glmMean h a₁ z βStar := by
  rw [glmMean_eq_baseline_of_treatmentCoeff_eq_zero h hH0 a₀ z,
    glmMean_eq_baseline_of_treatmentCoeff_eq_zero h hH0 a₁ z]

/-- Arm-indexed intervention package $(1 - R) a_0 + R a_1$ in a c-LAGO study with group indicator
$R \in \mathbb{R}$ ($R = 0$ for the control group $a_0$ and $R = 1$ for the intervention group
$a_1$). -/
def cLagoArmIntervention {p : ℕ} (a₀ a₁ : EuclideanSpace ℝ (Fin p)) (R : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  (1 - R) • a₀ + R • a₁

/-- Definitional unfolding of `cLagoArmIntervention`. -/
theorem cLagoArmIntervention_def {p : ℕ} (a₀ a₁ : EuclideanSpace ℝ (Fin p)) (R : ℝ) :
    cLagoArmIntervention a₀ a₁ R = (1 - R) • a₀ + R • a₁ := by rfl

/-- At $R = 0$ (control group), `cLagoArmIntervention a₀ a₁ 0 = a₀`. -/
@[simp]
theorem cLagoArmIntervention_zero {p : ℕ} (a₀ a₁ : EuclideanSpace ℝ (Fin p)) :
    cLagoArmIntervention a₀ a₁ 0 = a₀ := by
  simp [cLagoArmIntervention_def]

/-- At $R = 1$ (intervention group), `cLagoArmIntervention a₀ a₁ 1 = a₁`. -/
@[simp]
theorem cLagoArmIntervention_one {p : ℕ} (a₀ a₁ : EuclideanSpace ℝ (Fin p)) :
    cLagoArmIntervention a₀ a₁ 1 = a₁ := by
  simp [cLagoArmIntervention_def]

/-- Scalar group-indicator contrast $\gamma = \langle a_1 - a_0, \boldsymbol{\beta}_1 \rangle$
comparing intervention arm $a_1$ against control arm $a_0$ in the covariate-adjusted c-LAGO
link-scale model. -/
def cLagoGroupEffect {p q : ℕ} (a₀ a₁ : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (ParamIdx p q)) : ℝ :=
  ⟪a₁ - a₀, treatmentCoeff β⟫_ℝ

/-- Definitional unfolding of `cLagoGroupEffect`. -/
theorem cLagoGroupEffect_def {p q : ℕ} (a₀ a₁ : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    cLagoGroupEffect a₀ a₁ β = ⟪a₁ - a₀, treatmentCoeff β⟫_ℝ := by rfl

/-- Exact linear-predictor decomposition for `cLagoArmIntervention`:
$\langle (1, a(R)^T, z^T)^T, \beta \rangle = (\beta_0 + \langle a_0, \beta_1 \rangle) +
\langle z, \beta_2 \rangle + \gamma R$. -/
theorem inner_designVec_cLagoArmIntervention {p q : ℕ}
    (a₀ a₁ : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (ParamIdx p q)) (R : ℝ) :
    ⟪designVec (cLagoArmIntervention a₀ a₁ R) z, β⟫_ℝ =
      (intercept β + ⟪a₀, treatmentCoeff β⟫_ℝ) + ⟪z, covariateCoeff β⟫_ℝ +
        cLagoGroupEffect a₀ a₁ β * R := by
  rw [inner_designVec, cLagoArmIntervention_def, cLagoGroupEffect_def,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
    real_inner_comm (treatmentCoeff β) a₀, real_inner_comm (treatmentCoeff β) a₁,
    real_inner_comm (covariateCoeff β) z]
  ring

/-- Link-scale covariate-adjusted c-LAGO model identity: when $g$ is a left inverse of $h$,
$g(\mathrm{glmMean}\;h\;(a(R))\;z\;\beta) = (\beta_0 + \langle a_0, \beta_1 \rangle) +
\langle z, \beta_2 \rangle + \gamma R$. -/
theorem link_glmMean_cLagoArmIntervention {p q : ℕ} {g h : ℝ → ℝ}
    (hgh : Function.LeftInverse g h) (a₀ a₁ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) (R : ℝ) :
    g (glmMean h (cLagoArmIntervention a₀ a₁ R) z β) =
      (intercept β + ⟪a₀, treatmentCoeff β⟫_ℝ) + ⟪z, covariateCoeff β⟫_ℝ +
        cLagoGroupEffect a₀ a₁ β * R := by
  rw [glmMean_def, hgh _, inner_designVec_cLagoArmIntervention]

/-- Untreated-control ($a_0 = 0$) specialization matching Section `\ref{testing section}`, line 367
verbatim: $g(E(Y \mid R, z; \beta)) = \beta_0 + \langle z, \beta_2 \rangle + \gamma R$. -/
theorem link_glmMean_cLagoArmIntervention_zero {p q : ℕ} {g h : ℝ → ℝ}
    (hgh : Function.LeftInverse g h) (a₁ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) (R : ℝ) :
    g (glmMean h (cLagoArmIntervention 0 a₁ R) z β) =
      intercept β + ⟪z, covariateCoeff β⟫_ℝ + cLagoGroupEffect 0 a₁ β * R := by
  simpa using link_glmMean_cLagoArmIntervention hgh 0 a₁ z β R

/-- **Covariate-adjusted group-indicator null $\gamma = 0$** (Section `\ref{testing section}`,
lines 366–367): under $H_0 : \mathrm{treatmentCoeff}\;\beta^* = 0$, the group effect
`cLagoGroupEffect a₀ a₁ βStar` vanishes and the linear predictor is invariant across all arm
indicators $R$ (in particular $R = 0$ and $R = 1$). -/
theorem cLagoGroupEffect_eq_zero_of_treatmentCoeff_eq_zero {p q : ℕ}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (a₀ a₁ : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) (R : ℝ) :
    cLagoGroupEffect a₀ a₁ βStar = 0 ∧
      ⟪designVec (cLagoArmIntervention a₀ a₁ R) z, βStar⟫_ℝ =
        intercept βStar + ⟪z, covariateCoeff βStar⟫_ℝ := by
  refine ⟨?_, inner_designVec_of_treatmentCoeff_eq_zero hH0 _ z⟩
  rw [cLagoGroupEffect_def, hH0, inner_zero_right]

end CLagoNullReductions

/-! ### 3. Cross-Stage Outcome Independence Under $H_0 : \boldsymbol{\beta}_1^* = 0$ -/

section CrossStageNullIndependence

/-- **Unconditional patient-level outcome independence and invariant marginal laws across all $K$
stages under $H_0 : \boldsymbol{\beta}_1^* = 0$**
(Section `\ref{testing section}`, lines 364, 367). -/
theorem iIndepFun_outcomes_of_treatmentCoeff_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K p q : ℕ} {J : Fin K → ℕ}
    (h : ℝ → ℝ) {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (N : (k : Fin K) → Fin (J k) → ℕ) (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ k : Fin K, Ω → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ k, Measurable (X_rec k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (ε Y : ∀ (k : Fin K) (j : Fin (J k)), Fin (N k j) → Ω → ℝ)
    (hε_meas : ∀ k j i, Measurable (ε k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hY_eq : ∀ k j i ω,
      Y k j i ω = glmMean h (hAdh k j (X_rec k ω j)) (z k j) βStar + ε k j i ω)
    (hCI : ∀ k : Fin K, CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N (finCastPred k m) j)) ↦
              Y (finCastPred k m) r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh k j (X_rec k ω j)),
          fun r : (Σ j : Fin (J k), Fin (N k j)) ↦ Y k r.1 r.2 ω)) inferInstance)
      (hX_meas k).comap_le P)
    (hCondLaw : ∀ (k : Fin K) (s : Set ((Σ j : Fin (J k), Fin (N k j)) → ℝ)), MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘
        (fun ω (r : Σ j : Fin (J k), Fin (N k j)) ↦ ε k r.1 r.2 ω) |
        (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
          (X_rec k)] =ᵐ[P]
        fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N k j)) ↦
          ν_center k r.1)).real s) :
    iIndepFun (fun idx : (Σ k : Fin K, Σ j : Fin (J k), Fin (N k j)) ↦
      Y idx.1 idx.2.1 idx.2.2) P ∧
    ∀ (k : Fin K) (j : Fin (J k)) (i : Fin (N k j)),
      Measure.map (Y k j i) P =
        (ν_center k j).map (fun e ↦ h (intercept βStar + ⟪z k j, covariateCoeff βStar⟫_ℝ) + e) := by
  have hY_null : ∀ k j i ω,
      Y k j i ω = h (intercept βStar + ⟪z k j, covariateCoeff βStar⟫_ℝ) + ε k j i ω :=
    fun k j i ω ↦ by rw [hY_eq k j i ω, glmMean_eq_baseline_of_treatmentCoeff_eq_zero h hH0]
  have hhAdh_m : ∀ m,
      Measurable (fun (x : Fin (J m) → EuclideanSpace ℝ (Fin p)) j ↦ hAdh m j (x j)) :=
    fun m ↦
      measurable_pi_iff.mpr fun j ↦ (hhAdh_cont m j).measurable.comp (measurable_pi_apply j)
  have hCI_err : ∀ k : Fin K, CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N (finCastPred k m) j)) ↦
              ε (finCastPred k m) r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N k j)) ↦ ε k r.1 r.2 ω) inferInstance)
      (hX_meas k).comap_le P := fun k ↦
    condIndep_errors_of_condIndep_outcomes
      (α := fun m ↦ Fin (J m) → EuclideanSpace ℝ (Fin p))
      (δ := fun m ↦ Fin (J m) → EuclideanSpace ℝ (Fin p))
      (ι := fun m ↦ Σ j : Fin (J m), Fin (N m j)) X_rec hX_meas
      (fun m x j ↦ hAdh m j (x j)) hhAdh_m
      (fun m _ r ↦ h (intercept βStar + ⟪z m r.1, covariateCoeff βStar⟫_ℝ))
      (fun _ ↦ measurable_const)
      (fun m ω r ↦ ε m r.1 r.2 ω) (fun m ω r ↦ Y m r.1 r.2 ω)
      (fun m ↦ measurable_pi_iff.mpr fun r ↦ hε_meas m r.1 r.2)
      (fun m ω r ↦ hY_null m r.1 r.2 ω) k (hCI k)
  obtain ⟨hErrIndep, hErrLaw⟩ := iIndepFun_all_errors J N X_rec hX_meas
    (fun m x j ↦ hAdh m j (x j)) hhAdh_m ε hε_meas ν_center hCI_err hCondLaw
  refine ⟨?_, fun k j i ↦ ?_⟩
  · have hcomp : (fun idx : (Σ k : Fin K, Σ j : Fin (J k), Fin (N k j)) ↦
        Y idx.1 idx.2.1 idx.2.2) = fun idx ω ↦
          h (intercept βStar + ⟪z idx.1 idx.2.1, covariateCoeff βStar⟫_ℝ) +
            ε idx.1 idx.2.1 idx.2.2 ω := by ext idx ω; exact hY_null idx.1 idx.2.1 idx.2.2 ω
    rw [hcomp]
    exact hErrIndep.comp
      (fun idx e ↦ h (intercept βStar + ⟪z idx.1 idx.2.1, covariateCoeff βStar⟫_ℝ) + e)
      (fun _ ↦ measurable_const_add _)
  · have hfun : Y k j i =
        (fun e ↦ h (intercept βStar + ⟪z k j, covariateCoeff βStar⟫_ℝ) + e) ∘ ε k j i := by
      ext ω; exact hY_null k j i ω
    rw [hfun, ← Measure.map_map (measurable_const_add _) (hε_meas k j i), hErrLaw k j i]

/-- **Two-stage unconditional independence between stage 1 and stage 2 outcomes under
$H_0 : \boldsymbol{\beta}_1^* = 0$** (Section `\ref{testing section}`, line 364). -/
theorem indepFun_stage1_stage2_outcomes_of_treatmentCoeff_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q J₁ J₂ : ℕ}
    (h : ℝ → ℝ) {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (N₁ : Fin J₁ → ℕ) (N₂ : Fin J₂ → ℕ)
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : Ω → (Fin J₂ → EuclideanSpace ℝ (Fin p))) (hX₂_meas : Measurable X₂)
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (ε₁ Y₁ : ∀ j : Fin J₁, Fin (N₁ j) → Ω → ℝ) (ε₂ Y₂ : ∀ j : Fin J₂, Fin (N₂ j) → Ω → ℝ)
    (hε₁_meas : ∀ j i, Measurable (ε₁ j i)) (hε₂_meas : ∀ j i, Measurable (ε₂ j i))
    (ν₂ : Fin J₂ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hY₁_eq : ∀ j i ω, Y₁ j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ j i ω)
    (hY₂_eq : ∀ j i ω, Y₂ j i ω = glmMean h (hAdh₂ j (X₂ ω j)) (z₂ j) βStar + ε₂ j i ω)
    (hCI : CondIndep
      ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap X₂)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
          fun r : (Σ j : Fin J₁, Fin (N₁ j)) ↦ Y₁ r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ ω j)),
          fun r : (Σ j : Fin J₂, Fin (N₂ j)) ↦ Y₂ r.1 r.2 ω)) inferInstance)
      hX₂_meas.comap_le P)
    (hCondLaw₂ : ∀ (s : Set ((Σ j : Fin J₂, Fin (N₂ j)) → ℝ)), MeasurableSet s →
      P[s.indicator (fun _ ↦ (1 : ℝ)) ∘
        (fun ω (r : Σ j : Fin J₂, Fin (N₂ j)) ↦ ε₂ r.1 r.2 ω) |
        (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap X₂] =ᵐ[P]
        fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ j)) ↦ ν₂ r.1)).real s) :
    IndepFun
      (fun ω (r : Σ j : Fin J₁, Fin (N₁ j)) ↦ Y₁ r.1 r.2 ω)
      (fun ω (r : Σ j : Fin J₂, Fin (N₂ j)) ↦ Y₂ r.1 r.2 ω) P := by
  have hY₁_null : ∀ j i ω,
      Y₁ j i ω = h (intercept βStar + ⟪z₁ j, covariateCoeff βStar⟫_ℝ) + ε₁ j i ω :=
    fun j i ω ↦ by rw [hY₁_eq j i ω, glmMean_eq_baseline_of_treatmentCoeff_eq_zero h hH0]
  have hY₂_null : ∀ j i ω,
      Y₂ j i ω = h (intercept βStar + ⟪z₂ j, covariateCoeff βStar⟫_ℝ) + ε₂ j i ω :=
    fun j i ω ↦ by rw [hY₂_eq j i ω, glmMean_eq_baseline_of_treatmentCoeff_eq_zero h hH0]
  have hCI_err := condIndep_errors2_of_condIndep_outcomes2
    (α₂ := Fin J₂ → EuclideanSpace ℝ (Fin p)) (δ₁ := Fin J₁ → EuclideanSpace ℝ (Fin p))
    (δ₂ := Fin J₂ → EuclideanSpace ℝ (Fin p))
    (ι₁ := Σ j : Fin J₁, Fin (N₁ j)) (ι₂ := Σ j : Fin J₂, Fin (N₂ j))
    X₂ hX₂_meas (fun j ↦ hAdh₁ j (x₁ j)) (fun x j ↦ hAdh₂ j (x j))
    (measurable_pi_iff.mpr fun j ↦ (hhAdh₂_cont j).measurable.comp (measurable_pi_apply j))
    (fun r ↦ h (intercept βStar + ⟪z₁ r.1, covariateCoeff βStar⟫_ℝ))
    (fun _ r ↦ h (intercept βStar + ⟪z₂ r.1, covariateCoeff βStar⟫_ℝ)) measurable_const
    (fun ω r ↦ ε₁ r.1 r.2 ω) (fun ω r ↦ ε₂ r.1 r.2 ω)
    (measurable_pi_iff.mpr fun r ↦ hε₁_meas r.1 r.2)
    (measurable_pi_iff.mpr fun r ↦ hε₂_meas r.1 r.2)
    (fun ω r ↦ Y₁ r.1 r.2 ω) (fun ω r ↦ Y₂ r.1 r.2 ω)
    (fun ω r ↦ hY₁_null r.1 r.2 ω) (fun ω r ↦ hY₂_null r.1 r.2 ω) hCI
  have hH_meas : Measurable (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
      fun r : (Σ j : Fin J₁, Fin (N₁ j)) ↦ ε₁ r.1 r.2 ω)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun r ↦ hε₁_meas r.1 r.2)
  have hE₂_meas : Measurable (fun ω (r : Σ j : Fin J₂, Fin (N₂ j)) ↦ ε₂ r.1 r.2 ω) :=
    measurable_pi_iff.mpr fun r ↦ hε₂_meas r.1 r.2
  have hIndepErr := (indepFun_of_condIndep_of_condExp_eq_const hX₂_meas hH_meas hE₂_meas
    hCI_err hCondLaw₂).symm
  let ψ₁ : ((Fin J₁ → EuclideanSpace ℝ (Fin p)) × ((Σ j : Fin J₁, Fin (N₁ j)) → ℝ)) ×
      (Fin J₂ → EuclideanSpace ℝ (Fin p)) → ((Σ j : Fin J₁, Fin (N₁ j)) → ℝ) :=
    fun p r ↦ h (intercept βStar + ⟪z₁ r.1, covariateCoeff βStar⟫_ℝ) + p.1.2 r
  let ψ₂ : ((Σ j : Fin J₂, Fin (N₂ j)) → ℝ) → ((Σ j : Fin J₂, Fin (N₂ j)) → ℝ) :=
    fun e r ↦ h (intercept βStar + ⟪z₂ r.1, covariateCoeff βStar⟫_ℝ) + e r
  have hψ₁ : Measurable ψ₁ := measurable_pi_iff.mpr fun r ↦
    (measurable_const_add _).comp
      ((measurable_pi_apply r).comp (measurable_snd.comp measurable_fst))
  have hψ₂ : Measurable ψ₂ :=
    measurable_pi_iff.mpr fun r ↦ (measurable_const_add _).comp (measurable_pi_apply r)
  have hEq₁ : (fun ω (r : Σ j : Fin J₁, Fin (N₁ j)) ↦ Y₁ r.1 r.2 ω) =
      ψ₁ ∘ (fun ω ↦ (((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : (Σ j : Fin J₁, Fin (N₁ j)) ↦ ε₁ r.1 r.2 ω), X₂ ω)) := by
    ext ω r; exact hY₁_null r.1 r.2 ω
  have hEq₂ : (fun ω (r : Σ j : Fin J₂, Fin (N₂ j)) ↦ Y₂ r.1 r.2 ω) =
      ψ₂ ∘ (fun ω (r : Σ j : Fin J₂, Fin (N₂ j)) ↦ ε₂ r.1 r.2 ω) := by
    ext ω r; exact hY₂_null r.1 r.2 ω
  rw [hEq₁, hEq₂]; exact hIndepErr.comp hψ₁ hψ₂

end CrossStageNullIndependence

/-! ### 4. Two-Sample $Z$-Test Asymptotic Level $\alpha$ in Homogeneous c-LAGO -/

section TwoSampleZTest

/-- Total participants assigned to arm `b : Bool` across all $K$ stages and centers. -/
def cLagoArmSampleSize {K : ℕ} {J : Fin K → ℕ} (arm : (k : Fin K) → Fin (J k) → Bool)
    (b : Bool) (N : (k : Fin K) → Fin (J k) → ℕ) : ℕ :=
  ∑ k : Fin K, ∑ j : Fin (J k), if arm k j = b then N k j else 0

/-- Definitional unfolding of `cLagoArmSampleSize`. -/
theorem cLagoArmSampleSize_def {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (b : Bool) (N : (k : Fin K) → Fin (J k) → ℕ) :
    cLagoArmSampleSize arm b N =
      ∑ k : Fin K, ∑ j : Fin (J k), if arm k j = b then N k j else 0 := by rfl

/-- The intervention and control arm sample sizes partition `totalSampleSize J N`. -/
theorem cLagoArmSampleSize_true_add_false {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (N : (k : Fin K) → Fin (J k) → ℕ) :
    cLagoArmSampleSize arm true N + cLagoArmSampleSize arm false N = totalSampleSize J N := by
  simp only [cLagoArmSampleSize_def, totalSampleSize_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  cases arm k j <;> simp

/-- Pooled sample mean of outcomes in arm `b : Bool` across all $K$ stages and centers. -/
def cLagoArmMean {K : ℕ} {J : Fin K → ℕ} (arm : (k : Fin K) → Fin (J k) → Bool)
    (b : Bool) (N : (k : Fin K) → Fin (J k) → ℕ)
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (N k j) → ℝ) : ℝ :=
  (∑ k : Fin K, ∑ j : Fin (J k), if arm k j = b then ∑ i : Fin (N k j), Y k j i else 0) /
    (cLagoArmSampleSize arm b N : ℝ)

/-- Definitional unfolding of `cLagoArmMean`. -/
theorem cLagoArmMean_def {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (b : Bool) (N : (k : Fin K) → Fin (J k) → ℕ)
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (N k j) → ℝ) :
    cLagoArmMean arm b N Y =
      (∑ k : Fin K, ∑ j : Fin (J k), if arm k j = b then ∑ i : Fin (N k j), Y k j i else 0) /
        (cLagoArmSampleSize arm b N : ℝ) := by rfl

/-- Pooled two-sample $Z$-test statistic
$Z_n = (\bar{Y}_1 - \bar{Y}_0) / (\hat{\sigma}\sqrt{n_1^{-1} + n_0^{-1}})$. -/
def cLagoTwoSampleZ {K : ℕ} {J : Fin K → ℕ} (arm : (k : Fin K) → Fin (J k) → Bool)
    (N : (k : Fin K) → Fin (J k) → ℕ)
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (N k j) → ℝ) (σHat : ℝ) : ℝ :=
  (cLagoArmMean arm true N Y - cLagoArmMean arm false N Y) /
    (σHat * Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm true N : ℝ) +
      (1 : ℝ) / (cLagoArmSampleSize arm false N : ℝ)))

/-- Definitional unfolding of `cLagoTwoSampleZ`. -/
theorem cLagoTwoSampleZ_def {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (N : (k : Fin K) → Fin (J k) → ℕ)
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (N k j) → ℝ) (σHat : ℝ) :
    cLagoTwoSampleZ arm N Y σHat =
      (cLagoArmMean arm true N Y - cLagoArmMean arm false N Y) /
        (σHat * Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm true N : ℝ) +
          (1 : ℝ) / (cLagoArmSampleSize arm false N : ℝ))) := by rfl

/-- Divergence of `cLagoArmSampleSize arm b (N n)` when total sample size diverges and at least
one center in arm `b` has positive limiting proportion. -/
theorem tendsto_cLagoArmSampleSize_atTop_of_ratio_pos
    {κ : Type*} {l : Filter κ} {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (b : Bool) (N : κ → (k : Fin K) → Fin (J k) → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop)
    {α : (k : Fin K) → Fin (J k) → ℝ}
    (hArm : ∃ (k : Fin K) (j : Fin (J k)), arm k j = b ∧ 0 < α k j ∧
      Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ)) l (𝓝 (α k j))) :
    Tendsto (fun n ↦ cLagoArmSampleSize arm b (N n)) l atTop := by
  obtain ⟨k₀, j₀, hb, hα₀, hRatio₀⟩ := hArm
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_of_ratio_pos hα₀ htot hRatio₀)
  rw [cLagoArmSampleSize_def]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k ↦ ∑ j : Fin (J k), if arm k j = b then N n k j else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j ↦ if arm k₀ j = b then N n k₀ j else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
  simp [hb]

private lemma measureReal_gt_eq_one_sub_le_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    P.real {ω | c < X ω} = 1 - P.real {ω | X ω ≤ c} := by
  have hle : (P.map X).real (Iic c) = P.real {ω | X ω ≤ c} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX measurableSet_Iic, ← measureReal_def]
    rfl
  have hgt : (P.map X).real (Ioi c) = P.real {ω | c < X ω} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX measurableSet_Ioi, ← measureReal_def]
    rfl
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [← hle, ← hgt, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- **Two-sided asymptotic level-$\alpha$ calibration for standard normal test statistics**: if
`T m` converges in distribution to `W ~ gaussianReal 0 1`, then for `α ∈ (0, 1)`,
`(P m).real {ω | stdNormalQuantile (1 - α / 2) < |T m ω|} → α`. -/
theorem tendsto_measureReal_abs_gt_stdNormalQuantile
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {T : ∀ m, Ω m → ℝ} {W : Ω' → ℝ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hT : TendstoInDistribution T l W P P')
    (hW : HasLaw W (gaussianReal 0 1) P') :
    Tendsto (fun m ↦ (P m).real {ω | stdNormalQuantile (1 - α / 2) < |T m ω|}) l (𝓝 α) := by
  let q : ℝ := stdNormalQuantile (1 - α / 2)
  have hq_nonneg : 0 ≤ q := by
    rw [← stdNormalQuantile_one_half]
    exact (strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith : 1 / 2 < 1 - α / 2)).le
  have hAbs := hT.continuous_comp continuous_abs
  have hMapAbs : P'.map (fun ω' ↦ |W ω'|) = (gaussianReal 0 1).map abs := by
    have hcomp : (fun ω' ↦ |W ω'|) = abs ∘ W := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable continuous_abs.measurable.aemeasurable
      hW.aemeasurable, hW.map_eq]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let _ : NullSingletonClass (P'.map (fun ω' ↦ |W ω'|)) := ⟨fun y ↦ by
    rw [hMapAbs, Measure.map_apply continuous_abs.measurable (measurableSet_singleton y)]
    have hsub : abs ⁻¹' ({y} : Set ℝ) ⊆ {y} ∪ {-y} := fun x hx ↦ by
      simp only [mem_preimage, mem_singleton_iff, mem_union] at hx ⊢
      exact eq_or_eq_neg_of_abs_eq hx
    exact measure_mono_null hsub
      (measure_union_null (measure_singleton y) (measure_singleton (-y)))⟩
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hAbs.tendsto
    (Measure.continuous_cdf_of_noAtoms (P'.map (fun ω' ↦ |W ω'|))).continuousAt (x := q)
  simp only [ProbabilityMeasure.coe_mk] at hcdf
  have hlim : cdf (P'.map (fun ω' ↦ |W ω'|)) q = 1 - α := by
    rw [hMapAbs, cdf_eq_real, measureReal_def,
      Measure.map_apply continuous_abs.measurable measurableSet_Iic]
    have hpre : abs ⁻¹' Iic q = Icc (-q) q := by ext x; simp [abs_le]
    have hIcc : (gaussianReal 0 1).real (Icc (-q) q) =
        cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q) := by
      rw [← (gaussianReal 0 1).measureReal_Ioc_eq_cdf_sub (by linarith)]
      have hunion : Icc (-q) q = {-q} ∪ Ioc (-q) q := by
        ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm (fun hlt ↦ ⟨hlt, h2⟩),
          fun h ↦ h.elim (fun hx ↦ ⟨hx.ge, hx ▸ by linarith⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
      rw [hunion, measureReal_def, measure_union (by simp) measurableSet_Ioc,
        measure_singleton (-q), zero_add, ← measureReal_def]
    rw [← measureReal_def, hpre, hIcc, TauCeti.Probability.cdf_gaussianReal_zero_one_neg q,
      cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)]
    ring
  change Tendsto (fun m ↦ (cdf (Measure.map (fun ω ↦ |T m ω|) (P m)) : ℝ → ℝ) q) l
    (𝓝 ((cdf (P'.map (fun ω' ↦ |W ω'|)) : ℝ → ℝ) q)) at hcdf
  rw [hlim] at hcdf
  have hle : Tendsto (fun m ↦ (P m).real {ω | |T m ω| ≤ q}) l (𝓝 (1 - α)) :=
    hcdf.congr fun m ↦ Measure.cdf_map (P m) (fun ω ↦ |T m ω|) (hAbs.forall_aemeasurable m) q
  have hgt : Tendsto (fun m ↦ (P m).real {ω | q < |T m ω|}) l (𝓝 (1 - (1 - α))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hle).congr fun m ↦
      (measureReal_gt_eq_one_sub_le_aux (hAbs.forall_aemeasurable m) q).symm
  rw [sub_sub_cancel] at hgt
  exact hgt

private lemma cLagoArmMean_sub_eq_weighted_sum {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (N : (k : Fin K) → Fin (J k) → ℕ)
    (hn₁ : 0 < cLagoArmSampleSize arm true N) (hn₀ : 0 < cLagoArmSampleSize arm false N)
    (μ₀ : ℝ) (ε Y : (k : Fin K) → (j : Fin (J k)) → Fin (N k j) → ℝ)
    (hY : ∀ k j i, Y k j i = μ₀ + ε k j i) :
    cLagoArmMean arm true N Y - cLagoArmMean arm false N Y =
      ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N k j),
        (if arm k j = true then (cLagoArmSampleSize arm true N : ℝ)⁻¹
          else -(cLagoArmSampleSize arm false N : ℝ)⁻¹) * ε k j i := by
  have hArm : ∀ b : Bool, 0 < cLagoArmSampleSize arm b N →
      cLagoArmMean arm b N Y = μ₀ + ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N k j),
        (if arm k j = b then (cLagoArmSampleSize arm b N : ℝ)⁻¹ * ε k j i else 0) := by
    intro b hb
    have hb_ne : (cLagoArmSampleSize arm b N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
    have hsum : (∑ k : Fin K, ∑ j : Fin (J k), if arm k j = b then ∑ i : Fin (N k j), Y k j i
        else 0) = μ₀ * (cLagoArmSampleSize arm b N : ℝ) +
          ∑ k : Fin K, ∑ j : Fin (J k), if arm k j = b then ∑ i : Fin (N k j), ε k j i else 0 := by
      have hcell : ∀ k j, (if arm k j = b then ∑ i : Fin (N k j), Y k j i else 0) =
          (if arm k j = b then μ₀ * (N k j : ℝ) else 0) +
            (if arm k j = b then ∑ i : Fin (N k j), ε k j i else 0) := fun k j ↦ by
        by_cases hkj : arm k j = b
        · simp [hkj, hY, Finset.sum_add_distrib, mul_comm (N k j : ℝ) μ₀]
        · simp [hkj]
      simp_rw [hcell, Finset.sum_add_distrib]; congr 1
      rw [cLagoArmSampleSize_def, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hkj : arm k j = b <;> simp [hkj]
    rw [cLagoArmMean_def, hsum, add_div, mul_div_cancel_right₀ μ₀ hb_ne, div_eq_inv_mul,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : arm k j = b <;> simp [hkj, Finset.mul_sum]
  rw [hArm true hn₁, hArm false hn₀, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases arm k j <;> simp [neg_mul]

private lemma sum_sq_arm_weights {K : ℕ} {J : Fin K → ℕ}
    (arm : (k : Fin K) → Fin (J k) → Bool) (N : (k : Fin K) → Fin (J k) → ℕ)
    (hn₁ : 0 < cLagoArmSampleSize arm true N) (hn₀ : 0 < cLagoArmSampleSize arm false N) :
    let s : ℝ := Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm true N : ℝ) +
      (1 : ℝ) / (cLagoArmSampleSize arm false N : ℝ))
    (∑ k : Fin K, ∑ j : Fin (J k), ∑ _i : Fin (N k j),
      ((if arm k j = true then (cLagoArmSampleSize arm true N : ℝ)⁻¹
        else -(cLagoArmSampleSize arm false N : ℝ)⁻¹) / s) ^ 2) = 1 := by
  intro s
  have hn₁_pos : (0 : ℝ) < cLagoArmSampleSize arm true N := Nat.cast_pos.mpr hn₁
  have hn₀_pos : (0 : ℝ) < cLagoArmSampleSize arm false N := Nat.cast_pos.mpr hn₀
  have hrad_pos : 0 < (1 : ℝ) / (cLagoArmSampleSize arm true N : ℝ) +
      (1 : ℝ) / (cLagoArmSampleSize arm false N : ℝ) := by positivity
  have hs_sq : s ^ 2 = (cLagoArmSampleSize arm true N : ℝ)⁻¹ +
      (cLagoArmSampleSize arm false N : ℝ)⁻¹ := by
    dsimp only [s]; rw [Real.sq_sqrt hrad_pos.le, one_div, one_div]
  have hnum : (∑ k : Fin K, ∑ j : Fin (J k), ∑ _i : Fin (N k j),
      (if arm k j = true then (cLagoArmSampleSize arm true N : ℝ)⁻¹
        else -(cLagoArmSampleSize arm false N : ℝ)⁻¹) ^ 2) =
      (cLagoArmSampleSize arm true N : ℝ)⁻¹ + (cLagoArmSampleSize arm false N : ℝ)⁻¹ := by
    have hsplit : ∀ k j, (∑ _i : Fin (N k j),
        (if arm k j = true then (cLagoArmSampleSize arm true N : ℝ)⁻¹
          else -(cLagoArmSampleSize arm false N : ℝ)⁻¹) ^ 2) =
        (if arm k j = true then (N k j : ℝ) else 0) * (cLagoArmSampleSize arm true N : ℝ)⁻¹ ^ 2 +
        (if arm k j = false then (N k j : ℝ) else 0) *
          (cLagoArmSampleSize arm false N : ℝ)⁻¹ ^ 2 := fun k j ↦ by cases arm k j <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcast : ∀ b : Bool, (∑ k : Fin K, ∑ j : Fin (J k),
        if arm k j = b then (N k j : ℝ) else 0) = (cLagoArmSampleSize arm b N : ℝ) := fun b ↦ by
      rw [cLagoArmSampleSize_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hkj : arm k j = b <;> simp [hkj]
    rw [hcast true, hcast false]; field_simp [hn₁_pos.ne', hn₀_pos.ne']
  have hdiv : (∑ k : Fin K, ∑ j : Fin (J k), ∑ _i : Fin (N k j),
      ((if arm k j = true then (cLagoArmSampleSize arm true N : ℝ)⁻¹
        else -(cLagoArmSampleSize arm false N : ℝ)⁻¹) / s) ^ 2) =
      (∑ k : Fin K, ∑ j : Fin (J k), ∑ _i : Fin (N k j),
        (if arm k j = true then (cLagoArmSampleSize arm true N : ℝ)⁻¹
          else -(cLagoArmSampleSize arm false N : ℝ)⁻¹) ^ 2) / s ^ 2 := by
    simp_rw [div_pow]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_div]
  rw [hdiv, hnum, hs_sq, div_self (by positivity)]

private lemma sum_range_dite_equiv {α : Type*} [Fintype α] (e : α ≃ Fin (Fintype.card α))
    (f : α → ℝ) :
    (∑ r ∈ Finset.range (Fintype.card α),
      if hr : r < Fintype.card α then f (e.symm ⟨r, hr⟩) else 0) = ∑ idx : α, f idx := by
  refine Finset.sum_bij (fun r hr ↦ e.symm ⟨r, Finset.mem_range.mp hr⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.mk.inj (e.symm.injective h))
    (fun idx _ ↦ ⟨(e idx).1, Finset.mem_range.mpr (e idx).isLt, by simp⟩)
    fun r hr ↦ by simp [Finset.mem_range.mp hr]

/-- **Asymptotic standard normality of the pooled two-sample $Z$-test in homogeneous c-LAGO under
$H_0 : \boldsymbol{\beta}_1^* = 0$** (Section `\ref{testing section}`, lines 364–365). -/
theorem tendstoInDistribution_cLagoTwoSampleZ
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K p q : ℕ} {J : Fin K → ℕ}
    (h : ℝ → ℝ) {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (arm : (k : Fin K) → Fin (J k) → Bool) (N : ℕ → (k : Fin K) → Fin (J k) → ℕ)
    (hn₁ : Tendsto (fun n ↦ cLagoArmSampleSize arm true (N n)) atTop atTop)
    (hn₀ : Tendsto (fun n ↦ cLagoArmSampleSize arm false (N n)) atTop atTop)
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    {μ₀ : ℝ} (hBase : ∀ k j, h (intercept βStar + ⟪z k j, covariateCoeff βStar⟫_ℝ) = μ₀)
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (ε Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {σ : ℝ} (hσ : 0 < σ) (hν_var : ∀ k j, ∫ e, e ^ 2 ∂(ν_center k j) = σ ^ 2)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              Y n (finCastPred k m) r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)),
          fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k r.1 r.2 ω)) inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K) (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s)
    {σHat : ∀ n, Ω n → ℝ} (hσHat_meas : ∀ n, AEMeasurable (σHat n) (P n))
    (hσHat_conv : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |σHat n ω - σ|}) atTop (𝓝 0))
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ cLagoTwoSampleZ arm (N n) (fun k j i ↦ Y n k j i ω) (σHat n ω))
      atTop W P P' := by
  let ι : ℕ → Type := fun n ↦ Σ k : Fin K, Σ j : Fin (J k), Fin (N n k j)
  let e : ∀ n, ι n ≃ Fin (Fintype.card (ι n)) := fun n ↦ Fintype.equivFin (ι n)
  let m_len : ℕ → ℕ := fun n ↦ Fintype.card (ι n)
  let s_scale : ℕ → ℝ := fun n ↦ Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm true (N n) : ℝ) +
    (1 : ℝ) / (cLagoArmSampleSize arm false (N n) : ℝ))
  let c_wt : ∀ n, ι n → ℝ := fun n idx ↦
    (if arm idx.1 idx.2.1 = true then (cLagoArmSampleSize arm true (N n) : ℝ)⁻¹
      else -(cLagoArmSampleSize arm false (N n) : ℝ)⁻¹) / s_scale n
  let X_arr : (n : ℕ) → ℕ → Ω n → ℝ := fun n r ω ↦
    if hr : r < m_len n then
      c_wt n ((e n).symm ⟨r, hr⟩) *
        ε n ((e n).symm ⟨r, hr⟩).1 ((e n).symm ⟨r, hr⟩).2.1 ((e n).symm ⟨r, hr⟩).2.2 ω
    else 0
  have hY_null : ∀ n k j i ω, Y n k j i ω = μ₀ + ε n k j i ω := fun n k j i ω ↦ by
    rw [hY_eq n k j i ω, glmMean_eq_baseline_of_treatmentCoeff_eq_zero h hH0, hBase k j]
  have hY_m : ∀ n k j i, Measurable (Y n k j i) := fun n k j i ↦ by
    rw [funext (hY_null n k j i)]; exact (measurable_const_add μ₀).comp (hε_meas n k j i)
  have hAllErr : ∀ n, iIndepFun (fun idx : ι n ↦ ε n idx.1 idx.2.1 idx.2.2) (P n) ∧
      ∀ (k : Fin K) (j : Fin (J k)) (i : Fin (N n k j)),
        Measure.map (ε n k j i) (P n) = ν_center k j := fun n ↦ by
    obtain ⟨hYI, hYL⟩ := iIndepFun_outcomes_of_treatmentCoeff_eq_zero h hH0 (N n) z (X_rec n)
      (hX_meas n) hAdh hhAdh_cont (ε n) (Y n) (hε_meas n) ν_center (hY_eq n) (hCI n) (hCondLaw n)
    refine ⟨?_, fun k j i ↦ ?_⟩
    · have hEq : (fun idx : ι n ↦ ε n idx.1 idx.2.1 idx.2.2) =
          fun idx ω ↦ Y n idx.1 idx.2.1 idx.2.2 ω - μ₀ := by
        ext idx ω; rw [hY_null, add_sub_cancel_left]
      rw [hEq]; exact hYI.comp (fun _ y ↦ y - μ₀) (fun _ ↦ measurable_sub_const _)
    · have hEq : ε n k j i = (fun y ↦ y - μ₀) ∘ Y n k j i := by
        ext ω; simp [hY_null]
      have hid : (fun y ↦ y - μ₀) ∘ (fun e ↦ μ₀ + e) = id := funext fun e ↦ add_sub_cancel_left μ₀ e
      rw [hEq, ← Measure.map_map (measurable_sub_const μ₀) (hY_m n k j i), hYL k j i, hBase k j,
        Measure.map_map (measurable_sub_const μ₀) (measurable_const_add μ₀), hid, Measure.map_id]
  have hε_bdd' : ∀ n k j i ω, |ε n k j i ω| ≤ max C_err 0 :=
    fun n k j i ω ↦ (hε_bdd n k j i ω).trans (le_max_left _ _)
  have hMemLp : ∀ n r, r < m_len n → MemLp (X_arr n r) 2 (P n) := fun n r hr ↦ by
    let idx := (e n).symm ⟨r, hr⟩
    have hmeas : AEStronglyMeasurable (X_arr n r) (P n) := by
      simp only [X_arr, hr, ↓reduceDIte]
      exact (measurable_const_mul _).comp (hε_meas n idx.1 idx.2.1 idx.2.2) |>.aestronglyMeasurable
    refine MemLp.of_bound hmeas (|c_wt n idx| * max C_err 0) (ae_of_all _ fun ω ↦ ?_)
    simp only [X_arr, hr, ↓reduceDIte, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hε_bdd' n idx.1 idx.2.1 idx.2.2 ω) (abs_nonneg _)
  have hWtArm : ∀ b : Bool, ∀ (n : ℕ) (idx : ι n),
      0 < cLagoArmSampleSize arm true (N n) → 0 < cLagoArmSampleSize arm false (N n) →
      arm idx.1 idx.2.1 = b →
      |c_wt n idx| ≤ (Real.sqrt (cLagoArmSampleSize arm b (N n) : ℝ))⁻¹ := by
    intro b n idx h1 h0 hkj
    have hbr : (0 : ℝ) < cLagoArmSampleSize arm b (N n) :=
      Nat.cast_pos.mpr (by cases b <;> assumption)
    have hs_ge : Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm b (N n) : ℝ)) ≤ s_scale n := by
      apply Real.sqrt_le_sqrt
      cases b
      · exact le_add_of_nonneg_left (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
    have hsq_pos : 0 < Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm b (N n) : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hdiv := div_le_div_of_nonneg_left (a := (cLagoArmSampleSize arm b (N n) : ℝ)⁻¹)
      (by positivity) hsq_pos hs_ge
    have hsimp : (cLagoArmSampleSize arm b (N n) : ℝ)⁻¹ /
        Real.sqrt ((1 : ℝ) / (cLagoArmSampleSize arm b (N n) : ℝ)) =
        (Real.sqrt (cLagoArmSampleSize arm b (N n) : ℝ))⁻¹ := by
      rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
      field_simp [hbr.ne', (Real.sqrt_pos.mpr hbr).ne']
      exact Real.sq_sqrt hbr.le
    dsimp only [c_wt]
    cases b <;> simp only [hkj, abs_div, abs_neg, abs_inv, abs_of_pos hbr,
      abs_of_pos (hsq_pos.trans_le hs_ge), Bool.false_eq_true, ↓reduceIte] <;>
      exact hdiv.trans_eq hsimp
  have hWtBound : ∀ n (idx : ι n), 0 < cLagoArmSampleSize arm true (N n) →
      0 < cLagoArmSampleSize arm false (N n) → |c_wt n idx| ≤
        (Real.sqrt (cLagoArmSampleSize arm true (N n) : ℝ))⁻¹ +
          (Real.sqrt (cLagoArmSampleSize arm false (N n) : ℝ))⁻¹ := fun n idx h1 h0 ↦ by
    cases hkj : arm idx.1 idx.2.1
    · exact (hWtArm false n idx h1 h0 hkj).trans (le_add_of_nonneg_left (by positivity))
    · exact (hWtArm true n idx h1 h0 hkj).trans (le_add_of_nonneg_right (by positivity))
  have hLind : IsLindebergArray X_arr m_len P := by
    rw [isLindebergArray_iff]
    refine ⟨hMemLp, fun η hη ↦ ?_⟩
    have hInv : ∀ b : Bool, Tendsto (fun n ↦ cLagoArmSampleSize arm b (N n)) atTop atTop →
        Tendsto (fun n ↦ (Real.sqrt (cLagoArmSampleSize arm b (N n) : ℝ))⁻¹) atTop (𝓝 0) :=
      fun _ hb ↦ tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hb))
    have hBoundZero : Tendsto (fun n ↦ ((Real.sqrt (cLagoArmSampleSize arm true (N n) : ℝ))⁻¹ +
        (Real.sqrt (cLagoArmSampleSize arm false (N n) : ℝ))⁻¹) * max C_err 0) atTop (𝓝 0) := by
      simpa using ((hInv true hn₁).add (hInv false hn₀)).mul_const (max C_err 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn₁.eventually (eventually_gt_atTop 0), hn₀.eventually (eventually_gt_atTop 0),
      (tendsto_order.mp hBoundZero).2 η hη] with n hn₁_pos hn₀_pos hSmall
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hempty : {ω : Ω n | η < |X_arr n r ω|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, X_arr,
        Finset.mem_range.mp hr, ↓reduceDIte, abs_mul]
      exact (mul_le_mul (hWtBound n _ hn₁_pos hn₀_pos) (hε_bdd' n _ _ _ ω) (abs_nonneg _)
        (by positivity)).trans hSmall.le
    rw [hempty, setIntegral_empty]
  have hRowIndep : ∀ n, iIndepFun ((Finset.range (m_len n)).restrict (X_arr n)) (P n) := fun n ↦ by
    let g_emb : Finset.range (m_len n) → ι n := fun r ↦ (e n).symm ⟨r.1, Finset.mem_range.mp r.2⟩
    have hg_inj : Function.Injective g_emb := fun r₁ r₂ h ↦
      Subtype.ext (Fin.mk.inj ((e n).symm.injective h))
    refine (((hAllErr n).1.precomp hg_inj).comp (fun r x ↦ c_wt n (g_emb r) * x)
      (fun _ ↦ measurable_const_mul _)).congr fun r ↦ Filter.EventuallyEq.of_eq ?_
    ext ω; simp [X_arr, Finset.mem_range.mp r.2, g_emb]
  have hRowMean : ∀ n, ∀ r < m_len n, ∫ ω, X_arr n r ω ∂(P n) = 0 := fun n r hr ↦ by
    let idx := (e n).symm ⟨r, hr⟩
    have hInt0 : ∫ ω, ε n idx.1 idx.2.1 idx.2.2 ω ∂(P n) = 0 := by
      have hmap : ∫ ω, ε n idx.1 idx.2.1 idx.2.2 ω ∂(P n) =
          ∫ x : ℝ, x ∂(Measure.map (ε n idx.1 idx.2.1 idx.2.2) (P n)) :=
        (integral_map (hε_meas n idx.1 idx.2.1 idx.2.2).aemeasurable
          aestronglyMeasurable_id).symm
      rw [hmap, (hAllErr n).2 idx.1 idx.2.1 idx.2.2, hν_mean]
    simp only [X_arr, hr, ↓reduceDIte, integral_const_mul]
    rw [hInt0, mul_zero]
  let v_lim : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hRowVar : Tendsto (fun n ↦ ∑ r ∈ Finset.range (m_len n), ∫ ω, X_arr n r ω ^ 2 ∂(P n))
      atTop (𝓝 (v_lim : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn₁.eventually (eventually_gt_atTop 0),
      hn₀.eventually (eventually_gt_atTop 0)] with n hn₁_pos hn₀_pos
    symm
    have hVar_idx : ∀ idx : ι n, ∫ ω, (c_wt n idx * ε n idx.1 idx.2.1 idx.2.2 ω) ^ 2 ∂(P n) =
        c_wt n idx ^ 2 * σ ^ 2 := fun idx ↦ by
      have hrew : (fun ω ↦ (c_wt n idx * ε n idx.1 idx.2.1 idx.2.2 ω) ^ 2) =
          fun ω ↦ c_wt n idx ^ 2 * (ε n idx.1 idx.2.1 idx.2.2 ω) ^ 2 := funext fun _ ↦ mul_pow _ _ 2
      have hmap_sq : ∫ ω, (ε n idx.1 idx.2.1 idx.2.2 ω) ^ 2 ∂(P n) =
          ∫ x : ℝ, x ^ 2 ∂(Measure.map (ε n idx.1 idx.2.1 idx.2.2) (P n)) :=
        (integral_map (hε_meas n idx.1 idx.2.1 idx.2.2).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      rw [hrew, integral_const_mul, hmap_sq, (hAllErr n).2 idx.1 idx.2.1 idx.2.2, hν_var]
    have hbij : (∑ r ∈ Finset.range (m_len n), ∫ ω, X_arr n r ω ^ 2 ∂(P n)) =
        ∑ idx : ι n, c_wt n idx ^ 2 * σ ^ 2 := by
      have hsplit : (∑ r ∈ Finset.range (m_len n), ∫ ω, X_arr n r ω ^ 2 ∂(P n)) =
          ∑ r ∈ Finset.range (m_len n), if hr : r < m_len n then
            c_wt n ((e n).symm ⟨r, hr⟩) ^ 2 * σ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hlt := Finset.mem_range.mp hr
        simp only [X_arr, hlt, ↓reduceDIte, hVar_idx]
      rw [hsplit]
      exact sum_range_dite_equiv (e n) (fun idx ↦ c_wt n idx ^ 2 * σ ^ 2)
    rw [hbij, ← Finset.sum_mul]
    have hsigma_sum : (∑ idx : ι n, c_wt n idx ^ 2) =
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ _i : Fin (N n k j),
          ((if arm k j = true then (cLagoArmSampleSize arm true (N n) : ℝ)⁻¹
            else -(cLagoArmSampleSize arm false (N n) : ℝ)⁻¹) / s_scale n) ^ 2 := by
      simp only [ι]; rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Fintype.sum_sigma]
    rw [hsigma_sum, sum_sq_arm_weights arm (N n) hn₁_pos hn₀_pos, one_mul]; rfl
  let Z_lim : ℝ → ℝ := id
  have hZ_lim_law : HasLaw Z_lim (gaussianReal 0 v_lim) (gaussianReal 0 v_lim) := HasLaw.id
  have hCLT_arr := hLind.tendstoInDistribution_sum hRowIndep hRowMean hRowVar hZ_lim_law
  let X_num : ∀ n, Ω n → ℝ := fun n ω ↦
    (cLagoArmMean arm true (N n) (fun k j i ↦ Y n k j i ω) -
      cLagoArmMean arm false (N n) (fun k j i ↦ Y n k j i ω)) / s_scale n
  have hX_num_meas : ∀ n, AEMeasurable (X_num n) (P n) := fun n ↦ by
    have hArm_m : ∀ b : Bool,
        Measurable (fun ω ↦ cLagoArmMean arm b (N n) (fun k j i ↦ Y n k j i ω)) := fun b ↦ by
      simp only [cLagoArmMean_def]
      refine (Finset.measurable_sum Finset.univ fun k _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_).div_const _
      by_cases hkj : arm k j = b
      · simp only [hkj, ↓reduceIte]; exact Finset.measurable_sum Finset.univ fun i _ ↦ hY_m n k j i
      · simp [hkj, measurable_const]
    exact ((hArm_m true).sub (hArm_m false) |>.div_const _).aemeasurable
  have hCLT_num : TendstoInDistribution X_num atTop Z_lim P (gaussianReal 0 v_lim) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hCLT_arr hX_num_meas fun η hη ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn₁.eventually (eventually_gt_atTop 0),
      hn₀.eventually (eventually_gt_atTop 0)] with n hn₁_pos hn₀_pos
    symm
    have hEq_n : ∀ ω, X_num n ω = ∑ r ∈ Finset.range (m_len n), X_arr n r ω := fun ω ↦ by
      have hbij : (∑ r ∈ Finset.range (m_len n), X_arr n r ω) =
          ∑ idx : ι n, c_wt n idx * ε n idx.1 idx.2.1 idx.2.2 ω :=
        sum_range_dite_equiv (e n) (fun idx ↦ c_wt n idx * ε n idx.1 idx.2.1 idx.2.2 ω)
      rw [hbij]
      dsimp only [X_num]
      rw [cLagoArmMean_sub_eq_weighted_sum arm (N n) hn₁_pos hn₀_pos μ₀
        (fun k j i ↦ ε n k j i ω) (fun k j i ↦ Y n k j i ω) (fun k j i ↦ hY_null n k j i ω),
        Finset.sum_div]
      simp only [ι, c_wt]; rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_div, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hempty : {ω : Ω n | η ≤ dist (X_num n ω) (∑ r ∈ Finset.range (m_len n), X_arr n r ω)} =
        ∅ := by ext ω; simp [hEq_n ω, hη.not_ge]
    rw [hempty, measureReal_empty]
  have hZ_div := tendstoInDistribution_div_gaussianReal_std hσ hCLT_num hZ_lim_law hW
    hσHat_meas hσHat_conv
  have hFunEq : (fun n ω ↦ cLagoTwoSampleZ arm (N n) (fun k j i ↦ Y n k j i ω) (σHat n ω)) =
      fun n ω ↦ X_num n ω / σHat n ω := by
    ext n ω; dsimp only [cLagoTwoSampleZ, X_num, s_scale]; rw [div_div, mul_comm]
  rwa [hFunEq]

/-- **Asymptotic level-$\alpha$ rejection probability of the two-sample c-LAGO $Z$-test under
$H_0 : \boldsymbol{\beta}_1^* = 0$** (Section `\ref{testing section}`, lines 364–365). -/
theorem tendsto_measureReal_abs_cLagoTwoSampleZ_gt_quantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {K p q : ℕ} {J : Fin K → ℕ}
    (h : ℝ → ℝ) {βStar : EuclideanSpace ℝ (ParamIdx p q)} (hH0 : treatmentCoeff βStar = 0)
    (arm : (k : Fin K) → Fin (J k) → Bool) (N : ℕ → (k : Fin K) → Fin (J k) → ℕ)
    (hn₁ : Tendsto (fun n ↦ cLagoArmSampleSize arm true (N n)) atTop atTop)
    (hn₀ : Tendsto (fun n ↦ cLagoArmSampleSize arm false (N n)) atTop atTop)
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    {μ₀ : ℝ} (hBase : ∀ k j, h (intercept βStar + ⟪z k j, covariateCoeff βStar⟫_ℝ) = μ₀)
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (ε Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {σ : ℝ} (hσ : 0 < σ) (hν_var : ∀ k j, ∫ e, e ^ 2 ∂(ν_center k j) = σ ^ 2)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              Y n (finCastPred k m) r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)),
          fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k r.1 r.2 ω)) inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K) (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s)
    {σHat : ∀ n, Ω n → ℝ} (hσHat_meas : ∀ n, AEMeasurable (σHat n) (P n))
    (hσHat_conv : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |σHat n ω - σ|}) atTop (𝓝 0))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun n ↦ (P n).real
      {ω | stdNormalQuantile (1 - α / 2) <
        |cLagoTwoSampleZ arm (N n) (fun k j i ↦ Y n k j i ω) (σHat n ω)|})
      atTop (𝓝 α) :=
  tendsto_measureReal_abs_gt_stdNormalQuantile hα₀ hα₁
    (tendstoInDistribution_cLagoTwoSampleZ h hH0 arm N hn₁ hn₀ z hBase X_rec hX_meas hAdh
      hhAdh_cont ε Y hε_meas ν_center hν_mean hσ hν_var hε_bdd hY_eq hCI hCondLaw
      hσHat_meas hσHat_conv (HasLaw.id (μ := gaussianReal 0 1)))
    (HasLaw.id (μ := gaussianReal 0 1))

end TwoSampleZTest

end Papers.arxiv_2307_06552
