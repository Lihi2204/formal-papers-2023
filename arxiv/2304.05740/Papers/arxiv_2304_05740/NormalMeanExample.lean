module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin,
   "Possibility-theoretic statistical inference offers performance and probativeness
   assurances", arXiv:2304.05740, https://arxiv.org/abs/2304.05740, DOI:
   https://doi.org/10.1016/j.ijar.2023.109060. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05740.MayoSeverityComparison
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Cdf.QuantileConvergence

import Papers.arxiv_2304_05740.PerformanceAndProbativeness
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Normal Mean Illustration and Formalization Notes

Formalization of Section 5.1 (lines 638–715), Appendix A.1 nestedness note (lines 937–939), and
the Section 4.3 probing-uniqueness counterexample (lines 580–586) of Cella and Martin
(`arXiv:2304.05740`):

1. **Test-based IM (Section 5.1, lines 638–679)**: `normalMeanModel`
   ($\mathsf{N}(\theta, 1)$), `normalMeanStat`, `normalTestContour`, bridges
   `pvalLeft_normalMeanModel`, `pvalRight_normalMeanModel`,
   `testContour_normalMean_eq_normalTestContour` (using `ProbabilityTheory.stdNormalQuantile`),
   `isStronglyCalibratedContour_normalTestContour`, exact half-line capacities, Case 1 severity
   agreement (`im_vs_severity_case1_normalMean`), Case 2 symmetry coincidence and
   `mayoSeverityLe` / `im_vs_severity_case2_strict` instantiation (`mayoSeverityLe_normalMeanModel`,
   `mayoSeverityLe_normalMeanModel_eq_imUpperPossibility`, `im_vs_severity_case2_strict_151`),
   and numerical tail bounds at $\bar{y} = 152, 151$.
2. **Likelihood-based IM (lines 681–689)**: `normalMeanLikelihood`, `isMLE_normalMeanLikelihood`,
   `likelihoodContour_normalMean_eq_normalLikContour` linking `likelihoodContour` to
   `normalLikContour`, consonance, strong calibration, and strictly positive Case 2 support.
3. **Appendix A.1 nestedness discrepancy (lines 937–939)**: concrete z-test `normalZTest`
   (`normalZTest_iff_tailProb`) using `ProbabilityTheory.stdNormalQuantile`,
   `appendixCandidateCurve`, counterexample at $c = 1/2, \alpha = 3/4$, and sharp repairs
   (`appendix_normal_nestedness_repair`, `appendix_normal_nestedness_repair_shift`).
4. **Section 4.3 probing-uniqueness counterexample (lines 580–586)**: `hybridNormalContour` and
   `probing_uniqueness_counterexample`, showing that rejecting $H_0 = (-\infty, \theta_0]$ iff
   $\pval_y^\le(\theta_0) \le \alpha$ together with full Corollary 2 uniform probing error control
   does not force zero support on all supersets $H \supseteq H_0$ when $\pval_y^\le(\theta_0)$ is
   not small.

## Main declarations

- `normalMeanModel`, `normalMeanStat`, `normalTestContour`, `pvalLeft_normalMeanModel`,
  `pvalRight_normalMeanModel`, `testContour_normalMean_eq_normalTestContour`,
  `isStronglyCalibratedContour_normalTestContour`, `im_vs_severity_case1_normalMean`,
  `mayoSeverityLe_normalMeanModel`, `mayoSeverityLe_normalMeanModel_eq_imUpperPossibility`,
  `im_vs_severity_case2_strict_normalMean`, `im_vs_severity_case2_strict_151`,
  `normalTestContour_152_lt_005`, `normalTestContour_151_gt_005`
- `normalMeanLikelihood`, `normalLikContour`, `likelihoodContour_normalMean_eq_normalLikContour`,
  `imLowerPossibility_normalLikContour_Iic_case2_pos`
- `normalZTest`, `appendixCandidateCurve`, `normalZTest_iff_tailProb`,
  `appendix_normal_nestedness_counterexample`, `appendix_normal_nestedness_repair`,
  `appendix_normal_nestedness_repair_shift`
- `hybridNormalContour`, `isPossibilityContour_hybridNormalContour`,
  `isStronglyCalibratedContour_hybridNormalContour`, `probing_uniqueness_counterexample`

## Source correspondence & Formalization Notes

- `extended3.tex` Section 5.1 (lines 638–715), Section 4.3 (lines 580–586), and Appendix A.1
  (lines 937–939).
- **Appendix A.1 (`extended3.tex:937–939`)**: The text claims
  $\theta_y(\alpha) = \bar{y} - c \, z_{1-\alpha} \, \sigma \, n^{-1/2}$ avoids z-test rejection
  for all $\alpha \in [0, 1]$ and $c \in (0, 1]$. For $\alpha \in (1/2, 1)$, $z_{1-\alpha} < 0$,
  so any $c \in (0, 1)$ gives $c z_{1-\alpha} > z_{1-\alpha}$ and rejects $H_{\theta_y(\alpha)}$.
  Disproved at $c = 1/2, \alpha = 3/4$ and sharply repaired.
- **Section 4.3 (`extended3.tex:580–586`)**: `probing_uniqueness_counterexample` constructs a
  strongly calibrated possibility contour `hybridNormalContour` that agrees with $\pval_y^\le$ on
  $H_0 = (-\infty, \theta_0]$ and controls arbitrary data-dependent probing error at every
  $\alpha \in [0, 1]$, yet assigns support $> 9 / 10$ to $(-\infty, \theta_0 + 2] \supseteq H_0$
  when $y = \theta_0$ ($\pval_y^\le(\theta_0) = 1/2$).
-/

public section

namespace Papers.arxiv_2304_05740

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-- Normal mean sampling model $\mathsf{N}(\theta, 1)$ for the sample mean $\bar{Y}$. -/
noncomputable def normalMeanModel (θ : ℝ) : Measure ℝ := gaussianReal θ 1

lemma normalMeanModel_def (θ : ℝ) : normalMeanModel θ = gaussianReal θ 1 := by rfl
@[simp] lemma normalMeanModel_apply (θ : ℝ) : normalMeanModel θ = gaussianReal θ 1 := by rfl

local instance instIsProbabilityMeasureNormalMeanModel (θ : ℝ) :
    IsProbabilityMeasure (normalMeanModel θ) := by
  rw [normalMeanModel_def]; infer_instance

section NormalMeanTestIM

/-- Standardized CDF of `normalMeanModel θ`: $P_\theta(\bar{Y} \le x) = \Phi(x - \theta)$. -/
theorem cdf_normalMeanModel (θ x : ℝ) :
    cdf (normalMeanModel θ) x = cdf (gaussianReal 0 1) (x - θ) := by
  rw [normalMeanModel_def, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ one_ne_zero x]
  simp

/-- Upper-tail probability under `normalMeanModel θ`:
$P_\theta^{\mathrm{r}}(\bar{Y} > x) = \Phi(\theta - x)$. -/
theorem measureReal_Ioi_normalMeanModel (θ x : ℝ) :
    (normalMeanModel θ).real (Ioi x) = cdf (gaussianReal 0 1) (θ - x) := by
  rw [normalMeanModel_def, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf θ one_ne_zero x]
  simp

private lemma normalMeanModel_Ici_real (θ x : ℝ) :
    (normalMeanModel θ).real (Ici x) = 1 - cdf (gaussianReal 0 1) (x - θ) := by
  have hsing : (normalMeanModel θ).real {x} = 0 := by
    rw [normalMeanModel_def,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one θ one_ne_zero
        (l := x) (r := x) (s := {x}) le_rfl (by simp) (by simp), sub_self]
  have hunion : Ici x = Ioi x ∪ {x} := by
    ext Y; simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (by simp [eq_comm])
  rw [hunion, measureReal_union (by simp) (measurableSet_singleton x), hsing, add_zero,
    measureReal_Ioi_normalMeanModel, show θ - x = -(x - θ) by ring,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Location-shift test statistic $S(\bar{y}, \theta) = \bar{y} - \theta$ for the normal mean. -/
def normalMeanStat (ybar θ : ℝ) : ℝ := ybar - θ

lemma normalMeanStat_def (ybar θ : ℝ) : normalMeanStat ybar θ = ybar - θ := by rfl
@[simp] lemma normalMeanStat_apply (ybar θ : ℝ) : normalMeanStat ybar θ = ybar - θ := by rfl

private lemma stdNormalQuantile_neg_of_lt_half {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    ProbabilityTheory.stdNormalQuantile p < 0 := by
  rw [← ProbabilityTheory.stdNormalQuantile_one_half]
  exact ProbabilityTheory.strictMonoOn_stdNormalQuantile ⟨hp.1, by linarith [hp.2]⟩
    ⟨by norm_num, by norm_num⟩ hp.2

private lemma stdNormalQuantile_pos_of_half_lt {p : ℝ} (hp : p ∈ Ioo ((1 : ℝ) / 2) 1) :
    0 < ProbabilityTheory.stdNormalQuantile p := by
  rw [← ProbabilityTheory.stdNormalQuantile_one_half]
  exact ProbabilityTheory.strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hp.1], hp.2⟩ hp.1

/-- One-sided z-test possibility contour $\pi_y(\theta) = 1 - \Phi(\bar{y} - \theta)$. -/
noncomputable def normalTestContour (ybar θ : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) (ybar - θ)

lemma normalTestContour_def (ybar θ : ℝ) :
    normalTestContour ybar θ = 1 - cdf (gaussianReal 0 1) (ybar - θ) := by rfl

@[simp] lemma normalTestContour_apply (ybar θ : ℝ) :
    normalTestContour ybar θ = 1 - cdf (gaussianReal 0 1) (ybar - θ) := by rfl

/-- Strict positivity $0 < \pi_y(\theta)$ of `normalTestContour`. -/
theorem normalTestContour_pos (ybar θ : ℝ) : 0 < normalTestContour ybar θ :=
  sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (ybar - θ))

/-- Strict unit upper bound $\pi_y(\theta) < 1$ of `normalTestContour`. -/
theorem normalTestContour_lt_one (ybar θ : ℝ) : normalTestContour ybar θ < 1 :=
  sub_lt_self 1 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (ybar - θ))

/-- `normalTestContour ybar` is a bounded contour. -/
theorem isBoundedContour_normalTestContour (ybar : ℝ) : IsBoundedContour (normalTestContour ybar) :=
  isBoundedContour_iff.mpr fun θ ↦
    ⟨(normalTestContour_pos ybar θ).le, (normalTestContour_lt_one ybar θ).le⟩

/-- Strict monotonicity of $\theta \mapsto \pi_y(\theta)$ for `normalTestContour`. -/
theorem strictMono_normalTestContour (ybar : ℝ) : StrictMono (normalTestContour ybar) := by
  intro θ₁ θ₂ hlt
  have hcdf := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (sub_lt_sub_left hlt ybar)
  simp only [normalTestContour_apply]; linarith

/-- `normalTestContour ybar` is a `ProbabilityTheory.IsPossibilityContour`. -/
theorem isPossibilityContour_normalTestContour (ybar : ℝ) :
    IsPossibilityContour (normalTestContour ybar) := by
  have hsub : Tendsto (fun θ : ℝ ↦ ybar - θ) atTop atBot := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (tendsto_atBot_add_const_left atBot ybar tendsto_id).comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (normalTestContour ybar) atTop (𝓝 1) := by
    have heq : normalTestContour ybar = fun θ ↦ 1 - cdf (gaussianReal 0 1) (ybar - θ) := by
      ext θ; exact normalTestContour_apply ybar θ
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hsub)
  exact (isBoundedContour_normalTestContour ybar).isPossibilityContour_of_forall_lt_exists
    fun c hc ↦ (hlim.eventually (eventually_gt_nhds hc)).exists

/-- Left-sided p-value function of `normalMeanModel` and `normalMeanStat` equals
`normalTestContour`. -/
theorem pvalLeft_normalMeanModel (ybar θ : ℝ) :
    pvalLeft normalMeanModel normalMeanStat ybar θ = normalTestContour ybar θ := by
  have hset : {Y : ℝ | normalMeanStat ybar θ ≤ normalMeanStat Y θ} = Ici ybar := by
    ext Y; simp [normalMeanStat_apply]
  rw [pvalLeft_def, hset, normalMeanModel_Ici_real, normalTestContour_apply]

/-- The location-shift z-test contour built from `normalMeanStat` and critical values
`fun α ↦ ProbabilityTheory.stdNormalQuantile (1 - α)` equals `normalTestContour`. -/
theorem testContour_normalMean_eq_normalTestContour (ybar θ : ℝ) :
    testContour (locationShiftTest normalMeanStat
        (fun α ↦ ProbabilityTheory.stdNormalQuantile (1 - α))) ybar θ =
      normalTestContour ybar θ := by
  rw [← pvalLeft_normalMeanModel ybar θ]
  refine location_shift_testContour_eq_pvalLeft normalMeanModel normalMeanStat
    (cdf (gaussianReal 0 1)) (fun α ↦ ProbabilityTheory.stdNormalQuantile (1 - α)) ybar θ
    (fun Y ϑ ↦ by simp [normalMeanStat_apply])
    (fun t ↦ ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t⟩)
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)
    (fun t ↦ ?_)
    (fun α hα ↦ ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile
      (by linarith [hα.2]) (by linarith [hα.1]))
  have hset : {Y : ℝ | t ≤ normalMeanStat Y θ} = Ici (t + θ) := by
    ext Y; simp only [mem_ofPred_eq, mem_Ici, normalMeanStat_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, normalMeanModel_Ici_real]; ring_nf

/-- Strong calibration of `normalTestContour` under `normalMeanModel`. -/
theorem isStronglyCalibratedContour_normalTestContour :
    IsStronglyCalibratedContour normalMeanModel normalTestContour := by
  have heq : normalTestContour = pvalLeft normalMeanModel normalMeanStat := by
    ext ybar θ; exact (pvalLeft_normalMeanModel ybar θ).symm
  rw [heq]
  exact isStronglyCalibratedContour_pvalLeft normalMeanModel normalMeanStat
    fun θ ↦ (measurable_id.sub_const θ).aemeasurable

/-- Upper possibility $\overline{\Pi}_y((-\infty, \theta]) = 1 - \Phi(\bar{y} - \theta)$. -/
theorem imUpperPossibility_normalTestContour_Iic (ybar θ : ℝ) :
    imUpperPossibility (normalTestContour ybar) (Iic θ) =
      1 - cdf (gaussianReal 0 1) (ybar - θ) := by
  rw [imUpperPossibility_Iic_of_monotone (strictMono_normalTestContour ybar).monotone
    (isBoundedContour_normalTestContour ybar) θ, normalTestContour_apply]

/-- Upper possibility $\overline{\Pi}_y((\theta, \infty)) = 1$. -/
theorem imUpperPossibility_normalTestContour_Ioi (ybar θ : ℝ) :
    imUpperPossibility (normalTestContour ybar) (Ioi θ) = 1 :=
  imUpperPossibility_Ioi_of_monotone (strictMono_normalTestContour ybar).monotone
    (isBoundedContour_normalTestContour ybar)
    (isPossibilityContour_normalTestContour ybar).sSup_eq_one θ

/-- Lower possibility $\underline{\Pi}_y((\theta, \infty)) = \Phi(\bar{y} - \theta)$. -/
theorem imLowerPossibility_normalTestContour_Ioi (ybar θ : ℝ) :
    imLowerPossibility (normalTestContour ybar) (Ioi θ) = cdf (gaussianReal 0 1) (ybar - θ) := by
  rw [imLowerPossibility_Ioi_of_monotone (strictMono_normalTestContour ybar).monotone
    (isBoundedContour_normalTestContour ybar) θ, normalTestContour_apply]
  ring

/-- Lower possibility $\underline{\Pi}_y((-\infty, \theta]) = 0$. -/
theorem imLowerPossibility_normalTestContour_Iic (ybar θ : ℝ) :
    imLowerPossibility (normalTestContour ybar) (Iic θ) = 0 :=
  imLowerPossibility_Iic_of_monotone (strictMono_normalTestContour ybar).monotone
    (isBoundedContour_normalTestContour ybar)
    (isPossibilityContour_normalTestContour ybar).sSup_eq_one θ

/-- Case 2 symmetry coincidence: $\Phi(\theta - \bar{y}) =
\overline{\Pi}_y((-\infty, \theta])$. -/
theorem normalTestContour_case2_symmetry (ybar θ : ℝ) :
    cdf (gaussianReal 0 1) (θ - ybar) = imUpperPossibility (normalTestContour ybar) (Iic θ) := by
  rw [show θ - ybar = -(ybar - θ) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    imUpperPossibility_normalTestContour_Iic]

/-- Complement of the Case 2 symmetry identity:
$1 - \Phi(\theta - \bar{y}) = \underline{\Pi}_y((\theta, \infty))$. -/
theorem normalTestContour_case2_severity_compl (ybar θ : ℝ) :
    1 - cdf (gaussianReal 0 1) (θ - ybar) =
      imLowerPossibility (normalTestContour ybar) (Ioi θ) := by
  rw [show θ - ybar = -(ybar - θ) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    imLowerPossibility_normalTestContour_Ioi]; ring

/-- Case 1 exact agreement between Mayo's severity for $\{\Theta > \theta\}$ and
$\underline{\Pi}_y((\theta, \infty))$ in the normal mean model. -/
theorem im_vs_severity_case1_normalMean (ybar θ : ℝ) :
    mayoSeverityGt normalMeanModel normalMeanStat ybar θ =
      imLowerPossibility (normalTestContour ybar) (Ioi θ) := by
  have hcongr : pvalLeft normalMeanModel normalMeanStat ybar = normalTestContour ybar := by
    ext ϑ; exact pvalLeft_normalMeanModel ybar ϑ
  have hmeas : ∀ ϑ ∈ Iic θ,
      MeasurableSet {Y : ℝ | normalMeanStat ybar θ ≤ normalMeanStat Y θ} := fun ϑ _ ↦ by
    rw [show {Y : ℝ | normalMeanStat ybar θ ≤ normalMeanStat Y θ} = Ici ybar by
      ext Y; simp [normalMeanStat_apply]]; exact measurableSet_Ici
  have hle : ∀ ϑ ∈ Iic θ,
      (normalMeanModel ϑ).real {Y : ℝ | normalMeanStat ybar θ ≤ normalMeanStat Y θ} ≤
        pvalLeft normalMeanModel normalMeanStat ybar θ := fun ϑ hϑ ↦ by
    rw [show {Y : ℝ | normalMeanStat ybar θ ≤ normalMeanStat Y θ} =
        {Y : ℝ | normalMeanStat ybar ϑ ≤ normalMeanStat Y ϑ} by
      ext Y; simp [normalMeanStat_apply], ← pvalLeft_def, hcongr]
    exact (strictMono_normalTestContour ybar).monotone hϑ
  have hmono : Monotone (pvalLeft normalMeanModel normalMeanStat ybar) := by
    rw [hcongr]; exact (strictMono_normalTestContour ybar).monotone
  rw [im_vs_severity_case1 normalMeanModel normalMeanStat ybar θ hmeas hle hmono, hcongr]

/-- Right-sided p-value function of `normalMeanModel` and `normalMeanStat`:
$\pval_y^{\ge}(\theta) = \Phi(\bar{y} - \theta) = 1 - \Phi(\theta - \bar{y})$. -/
theorem pvalRight_normalMeanModel (ybar θ : ℝ) :
    pvalRight normalMeanModel normalMeanStat ybar θ = 1 - cdf (gaussianReal 0 1) (θ - ybar) := by
  have hset : {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ} = Iic ybar := by
    ext Y; simp [normalMeanStat_apply]
  have hcompl : (Ioi ybar)ᶜ = Iic ybar := compl_Ioi
  rw [pvalRight_def, hset, ← hcompl, probReal_compl_eq_one_sub measurableSet_Ioi,
    measureReal_Ioi_normalMeanModel]

/-- Case 2 Mayo severity for `normalMeanModel`:
$\sev_y(\{\Theta \le \theta\}) = \Phi(\theta - \bar{y})$ (Section 5.1, line 674). -/
theorem mayoSeverityLe_normalMeanModel (ybar θ : ℝ) :
    mayoSeverityLe normalMeanModel normalMeanStat ybar θ = cdf (gaussianReal 0 1) (θ - ybar) := by
  have hset : ∀ ϑ : ℝ, {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ} = Iic ybar :=
    fun _ ↦ by ext Y; simp [normalMeanStat_apply]
  have heval : ∀ ϑ : ℝ, (normalMeanModel ϑ).real (Iic ybar) =
      cdf (gaussianReal 0 1) (ybar - ϑ) := fun ϑ ↦ by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      measureReal_Ioi_normalMeanModel, show ϑ - ybar = -(ybar - ϑ) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
  have hcont : Continuous fun ϑ : ℝ ↦ cdf (gaussianReal 0 1) (ybar - ϑ) := by
    have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    exact hcdf.comp (continuous_const.sub continuous_id)
  have hmono : ∀ ϑ ∈ Ioi θ,
      (normalMeanModel ϑ).real {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ} ≤
        pvalRight normalMeanModel normalMeanStat ybar θ := fun ϑ (hϑ : θ < ϑ) ↦ by
    rw [hset ϑ, heval ϑ, pvalRight_normalMeanModel,
      show θ - ybar = -(ybar - θ) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      sub_sub_cancel]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (by linarith)
  have htend : Tendsto
      (fun ϑ ↦ (normalMeanModel ϑ).real {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ})
      (nhdsWithin θ (Ioi θ)) (𝓝 (pvalRight normalMeanModel normalMeanStat ybar θ)) := by
    have heq : (fun ϑ ↦ (normalMeanModel ϑ).real
        {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ}) =
        fun ϑ ↦ cdf (gaussianReal 0 1) (ybar - ϑ) := by
      ext ϑ; rw [hset ϑ, heval ϑ]
    have hlim : pvalRight normalMeanModel normalMeanStat ybar θ =
        cdf (gaussianReal 0 1) (ybar - θ) := by
      rw [pvalRight_normalMeanModel, show θ - ybar = -(ybar - θ) by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
    rw [heq, hlim]
    exact hcont.continuousWithinAt
  rw [mayoSeverityLe_eq_one_sub_pvalRight normalMeanModel normalMeanStat ybar θ
    (fun ϑ _ ↦ by rw [hset ϑ]; exact measurableSet_Iic) hmono htend,
    pvalRight_normalMeanModel, sub_sub_cancel]

/-- **Case 2 Symmetry Bridge (`extended3.tex:674, 677`)**: Mayo's Case 2 severity on
`normalMeanModel` equals the test-based IM upper possibility $\overline{\Pi}_y(\{\Theta \le
\theta\}) = \Phi(\theta - \bar{y})$. -/
theorem mayoSeverityLe_normalMeanModel_eq_imUpperPossibility (ybar θ : ℝ) :
    mayoSeverityLe normalMeanModel normalMeanStat ybar θ =
      imUpperPossibility (normalTestContour ybar) (Iic θ) := by
  rw [mayoSeverityLe_normalMeanModel, normalTestContour_case2_symmetry]

/-- Instantiation of `im_vs_severity_case2_strict` on `normalMeanModel` and `normalMeanStat`:
$\underline{\Pi}_y((-\infty, \theta]) = 0 < \sev_y(\{\Theta \le \theta\})$ for all $\bar{y},
\theta \in \mathbb{R}$. -/
theorem im_vs_severity_case2_strict_normalMean (ybar θ : ℝ) :
    imLowerPossibility (normalTestContour ybar) (Iic θ) = 0 ∧
      0 < mayoSeverityLe normalMeanModel normalMeanStat ybar θ := by
  have hcongr : pvalLeft normalMeanModel normalMeanStat ybar = normalTestContour ybar := by
    ext ϑ; exact pvalLeft_normalMeanModel ybar ϑ
  have hmono : Monotone (pvalLeft normalMeanModel normalMeanStat ybar) := by
    rw [hcongr]; exact (strictMono_normalTestContour ybar).monotone
  have hsup : sSup (range (pvalLeft normalMeanModel normalMeanStat ybar)) = 1 := by
    rw [hcongr]; exact (isPossibilityContour_normalTestContour ybar).sSup_eq_one
  have hset : ∀ ϑ : ℝ, {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ} = Iic ybar :=
    fun _ ↦ by ext Y; simp [normalMeanStat_apply]
  have heval : ∀ ϑ : ℝ, (normalMeanModel ϑ).real (Iic ybar) =
      cdf (gaussianReal 0 1) (ybar - ϑ) := fun ϑ ↦ by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      measureReal_Ioi_normalMeanModel, show ϑ - ybar = -(ybar - ϑ) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
  have hcont : Continuous fun ϑ : ℝ ↦ cdf (gaussianReal 0 1) (ybar - ϑ) := by
    have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    exact hcdf.comp (continuous_const.sub continuous_id)
  have hstoch : ∀ ϑ ∈ Ioi θ,
      (normalMeanModel ϑ).real {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ} ≤
        pvalRight normalMeanModel normalMeanStat ybar θ := fun ϑ (hϑ : θ < ϑ) ↦ by
    rw [hset ϑ, heval ϑ, pvalRight_normalMeanModel,
      show θ - ybar = -(ybar - θ) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      sub_sub_cancel]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (by linarith)
  have htend : Tendsto
      (fun ϑ ↦ (normalMeanModel ϑ).real {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ})
      (nhdsWithin θ (Ioi θ)) (𝓝 (pvalRight normalMeanModel normalMeanStat ybar θ)) := by
    have heq : (fun ϑ ↦ (normalMeanModel ϑ).real
        {Y : ℝ | normalMeanStat Y θ ≤ normalMeanStat ybar θ}) =
        fun ϑ ↦ cdf (gaussianReal 0 1) (ybar - ϑ) := by
      ext ϑ; rw [hset ϑ, heval ϑ]
    have hlim : pvalRight normalMeanModel normalMeanStat ybar θ =
        cdf (gaussianReal 0 1) (ybar - θ) := by
      rw [pvalRight_normalMeanModel, show θ - ybar = -(ybar - θ) by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
    rw [heq, hlim]
    exact hcont.continuousWithinAt
  have hpval : pvalRight normalMeanModel normalMeanStat ybar θ < 1 := by
    rw [pvalRight_normalMeanModel]
    exact sub_lt_self 1 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (θ - ybar))
  have hres := im_vs_severity_case2_strict normalMeanModel normalMeanStat ybar θ hmono hsup
    (fun ϑ _ ↦ by rw [hset ϑ]; exact measurableSet_Iic) hstoch htend hpval
  rwa [hcongr] at hres

/-- Concrete Case 2 instantiation at $\bar{y} = 151$ (`extended3.tex:673–678`): the null
$H_0 : \Theta \le 150$ is not rejected (`0.05 < \pi_{151}(150)`), the test-based IM assigns
zero necessity $\underline{\Pi}_{151}((-\infty, \theta]) = 0$, and Mayo's severity strictly
exceeds $0$ and equals $\overline{\Pi}_{151}((-\infty, \theta])$ for every $\theta \in \mathbb{R}$.
-/
theorem im_vs_severity_case2_strict_151 (θ : ℝ) :
    imLowerPossibility (normalTestContour 151) (Iic θ) = 0 ∧
      mayoSeverityLe normalMeanModel normalMeanStat 151 θ =
        imUpperPossibility (normalTestContour 151) (Iic θ) ∧
      0 < mayoSeverityLe normalMeanModel normalMeanStat 151 θ :=
  ⟨(im_vs_severity_case2_strict_normalMean 151 θ).1,
    mayoSeverityLe_normalMeanModel_eq_imUpperPossibility 151 θ,
    (im_vs_severity_case2_strict_normalMean 151 θ).2⟩

/-- Concrete Case 1 numerical bound: $\pi_{152}(150) < 0.05$. -/
theorem normalTestContour_152_lt_005 : normalTestContour 152 150 < 1 / 20 := by
  have hval : normalTestContour 152 150 = ∫ t in Ioi (2 : ℝ), gaussianPDFReal 0 1 t := by
    have hnorm : (0 - 2 : ℝ) / Real.sqrt ((1 : ℝ≥0) : ℝ) = -2 := by norm_num
    rw [normalTestContour_apply, show (152 : ℝ) - 150 = 2 by norm_num,
      ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← hnorm,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 2]
  let g : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.exp (2 - 2 * t)
  have hg_deriv : ∀ t ∈ Ici (2 : ℝ), HasDerivAt g (Real.exp (2 - 2 * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 - 2 * x) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
    convert (hlin.exp).const_mul (-(1 / 2 : ℝ)) using 1; ring
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ 2 - 2 * t) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ (eventually_ge_atTop ((2 - b) / 2)).mono fun t ht ↦ by linarith
    simpa [g] using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(1 / 2 : ℝ))
  have hint_exp := integrableOn_Ioi_deriv_of_nonneg' hg_deriv (fun t _ ↦ (Real.exp_pos _).le) hg_lim
  have hval_exp : ∫ t in Ioi (2 : ℝ), Real.exp (2 - 2 * t) = (1 / 2 : ℝ) * Real.exp (-2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv (fun t _ ↦ (Real.exp_pos _).le) hg_lim]
    simp only [g]; ring_nf
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hle_int : ∫ t in Ioi (2 : ℝ), gaussianPDFReal 0 1 t ≤
      (2 * Real.sqrt (2 * Real.pi) * Real.exp 2)⁻¹ := by
    calc ∫ t in Ioi (2 : ℝ), gaussianPDFReal 0 1 t
        ≤ ∫ t in Ioi (2 : ℝ), c * Real.exp (2 - 2 * t) := by
          refine setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
            (hint_exp.const_mul c) fun t ↦ ?_
          rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 2)])) (by positivity)
      _ = c * ((1 / 2 : ℝ) * Real.exp (-2)) := by rw [integral_const_mul, hval_exp]
      _ = (2 * Real.sqrt (2 * Real.pi) * Real.exp 2)⁻¹ := by rw [Real.exp_neg]; simp only [c]; ring
  have hsqrt_gt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d2])
  have hexp_ge : (5 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hdenom : (25 : ℝ) < 2 * Real.sqrt (2 * Real.pi) * Real.exp 2 := by
    have h1 : (5 : ℝ) < 2 * Real.sqrt (2 * Real.pi) := by linarith
    nlinarith
  have hlt25 : (2 * Real.sqrt (2 * Real.pi) * Real.exp 2)⁻¹ < (1 / 25 : ℝ) := by
    rw [one_div]; exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hdenom
  rw [hval]; linarith

/-- Concrete Case 2 numerical bound: $0.05 < \pi_{151}(150)$. -/
theorem normalTestContour_151_gt_005 : (1 / 20 : ℝ) < normalTestContour 151 150 := by
  have hval : normalTestContour 151 150 = (gaussianReal 0 1).real (Ioi 1) := by
    rw [normalTestContour_apply, Measure.measureReal_Ioi_eq_one_sub_cdf]; norm_num
  have hlow : (1 / 2 : ℝ) * gaussianPDFReal 0 1 (1 + 1 / 2) ≤ (gaussianReal 0 1).real (Ioi 1) :=
    TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
      (m := 0) (s := 1) (t := 1 / 2) 1 (by norm_num)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 13 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
  have hexp1 : Real.exp 1 ≤ 11 / 4 := by
    have hbd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd; linarith [(abs_sub_le_iff.mp hbd).1]
  have hexp8 : Real.exp (1 / 8) ≤ 5 / 4 := by
    have hbd := Real.exp_bound (x := (1 / 8 : ℝ)) (by norm_num) (n := 1) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd; linarith [(abs_sub_le_iff.mp hbd).1]
  have hexp98 : Real.exp (9 / 8) ≤ 55 / 16 := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 8 : ℝ)]
  have hprod : Real.sqrt (2 * Real.pi) * Real.exp (9 / 8) < (13 / 5) * (55 / 16) :=
    (mul_le_mul_of_nonneg_left hexp98 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hsqrt_lt (by norm_num))
  have hpdf_eq : (1 / 2 : ℝ) * gaussianPDFReal 0 1 (1 + 1 / 2) =
      (2 * Real.sqrt (2 * Real.pi) * Real.exp (9 / 8))⁻¹ := by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [show -((1 + 1 / 2 : ℝ) ^ 2) / 2 = -(9 / 8) by norm_num, Real.exp_neg]; ring
  have hlt : (1 / 20 : ℝ) < (2 * Real.sqrt (2 * Real.pi) * Real.exp (9 / 8))⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr (by linarith)
  rw [hval]; exact hlt.trans_le (hpdf_eq ▸ hlow)

end NormalMeanTestIM

section NormalMeanLikelihoodIM

/-- Holistic likelihood-based IM possibility contour for the normal mean:
$\pi_y(\theta) = 1 - |2 \Phi(|\bar{y} - \theta|) - 1|$. -/
noncomputable def normalLikContour (ybar θ : ℝ) : ℝ :=
  1 - |2 * cdf (gaussianReal 0 1) |ybar - θ| - 1|

lemma normalLikContour_def (ybar θ : ℝ) :
    normalLikContour ybar θ = 1 - |2 * cdf (gaussianReal 0 1) |ybar - θ| - 1| := by rfl

@[simp] lemma normalLikContour_apply (ybar θ : ℝ) :
    normalLikContour ybar θ = 1 - |2 * cdf (gaussianReal 0 1) |ybar - θ| - 1| := by rfl

private lemma half_le_cdf_abs (x : ℝ) : (1 : ℝ) / 2 ≤ cdf (gaussianReal 0 1) |x| := by
  calc (1 : ℝ) / 2 = cdf (gaussianReal 0 1) 0 :=
        (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm
    _ ≤ cdf (gaussianReal 0 1) |x| :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (abs_nonneg x)

/-- Two-sided tail representation $\pi_y(\theta) = 2 (1 - \Phi(|\bar{y} - \theta|))$. -/
theorem normalLikContour_eq_two_mul_one_sub_cdf (ybar θ : ℝ) :
    normalLikContour ybar θ = 2 * (1 - cdf (gaussianReal 0 1) |ybar - θ|) := by
  rw [normalLikContour_def, abs_of_nonneg (by linarith [half_le_cdf_abs (ybar - θ)])]; ring

/-- Strict positivity $0 < \pi_y(\theta)$ of `normalLikContour`. -/
theorem normalLikContour_pos (ybar θ : ℝ) : 0 < normalLikContour ybar θ := by
  rw [normalLikContour_eq_two_mul_one_sub_cdf]
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero |ybar - θ|]

/-- Unit upper bound $\pi_y(\theta) \le 1$ of `normalLikContour`. -/
theorem normalLikContour_le_one (ybar θ : ℝ) : normalLikContour ybar θ ≤ 1 := by
  rw [normalLikContour_eq_two_mul_one_sub_cdf]; linarith [half_le_cdf_abs (ybar - θ)]

/-- `normalLikContour ybar` is a bounded contour. -/
theorem isBoundedContour_normalLikContour (ybar : ℝ) : IsBoundedContour (normalLikContour ybar) :=
  isBoundedContour_iff.mpr fun θ ↦
    ⟨(normalLikContour_pos ybar θ).le, normalLikContour_le_one ybar θ⟩

/-- Mode normalization $\pi_y(\bar{y}) = 1$ at the sample mean $\bar{y}$. -/
theorem normalLikContour_self (ybar : ℝ) : normalLikContour ybar ybar = 1 := by
  rw [normalLikContour_eq_two_mul_one_sub_cdf, sub_self, abs_zero,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; ring

/-- Normalized Gaussian likelihood $L_y(\theta) = \exp(-(y - \theta)^2 / 2)$ for
$\mathsf{N}(\theta, 1)$. -/
noncomputable def normalMeanLikelihood (y θ : ℝ) : ℝ := Real.exp (-((y - θ) ^ 2) / 2)

lemma normalMeanLikelihood_def (y θ : ℝ) :
    normalMeanLikelihood y θ = Real.exp (-((y - θ) ^ 2) / 2) := by rfl

@[simp] lemma normalMeanLikelihood_apply (y θ : ℝ) :
    normalMeanLikelihood y θ = Real.exp (-((y - θ) ^ 2) / 2) := by rfl

/-- The sample mean `y` is a maximum likelihood estimator for `normalMeanLikelihood y`. -/
theorem isMLE_normalMeanLikelihood (y : ℝ) : IsMLE normalMeanLikelihood y y := by
  rw [isMLE_iff]
  refine ⟨by simp [normalMeanLikelihood_apply], fun θ ↦ ⟨(Real.exp_pos _).le, ?_⟩⟩
  rw [normalMeanLikelihood_apply, normalMeanLikelihood_apply, sub_self, zero_pow two_ne_zero,
    neg_zero, zero_div, Real.exp_zero, Real.exp_le_one_iff]
  nlinarith [sq_nonneg (y - θ)]

/-- Exact derivation of `normalLikContour` from `likelihoodContour` applied to
`normalMeanModel` and `normalMeanLikelihood`. -/
theorem likelihoodContour_normalMean_eq_normalLikContour (ybar θ : ℝ) :
    likelihoodContour normalMeanModel normalMeanLikelihood id ybar θ =
      normalLikContour ybar θ := by
  rw [likelihoodContour_def]
  have hrel : ∀ Y : ℝ,
      relativeLikelihood normalMeanLikelihood id Y θ = Real.exp (-((Y - θ) ^ 2) / 2) := fun Y ↦
    by rw [relativeLikelihood_def]; simp [normalMeanLikelihood_apply]
  have hset : {Y : ℝ | relativeLikelihood normalMeanLikelihood id Y θ ≤
      relativeLikelihood normalMeanLikelihood id ybar θ} =
      (Ioo (θ - |ybar - θ|) (θ + |ybar - θ|))ᶜ := by
    ext Y; simp only [mem_ofPred_eq, hrel, Real.exp_le_exp, mem_compl_iff, mem_Ioo]
    have hquad : -((Y - θ) ^ 2) / 2 ≤ -((ybar - θ) ^ 2) / 2 ↔ |ybar - θ| ≤ |Y - θ| := by
      rw [div_le_div_iff_of_pos_right (by norm_num), neg_le_neg_iff,
        ← sq_abs (ybar - θ), ← sq_abs (Y - θ), sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]
    rw [hquad, ← not_lt, abs_sub_lt_iff]
    exact ⟨fun h hlt ↦ h ⟨by linarith, by linarith⟩, fun h hlt ↦ h ⟨by linarith, by linarith⟩⟩
  rw [hset, probReal_compl_eq_one_sub measurableSet_Ioo, normalMeanModel_def,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one θ one_ne_zero
      (by linarith [abs_nonneg (ybar - θ)]) Subset.rfl Ioo_subset_Icc_self]
  have hup : (θ + |ybar - θ| - θ) / √((1 : ℝ≥0) : ℝ) = |ybar - θ| := by norm_num
  have hlo : (θ - |ybar - θ| - θ) / √((1 : ℝ≥0) : ℝ) = -|ybar - θ| := by norm_num
  rw [hup, hlo, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    normalLikContour_eq_two_mul_one_sub_cdf]; ring

/-- `normalLikContour ybar` is a `ProbabilityTheory.IsPossibilityContour`. -/
theorem isPossibilityContour_normalLikContour (ybar : ℝ) :
    IsPossibilityContour (normalLikContour ybar) := by
  have heq : normalLikContour ybar =
      likelihoodContour normalMeanModel normalMeanLikelihood id ybar := by
    ext θ; exact (likelihoodContour_normalMean_eq_normalLikContour ybar θ).symm
  rw [heq]
  exact isPossibilityContour_likelihoodContour normalMeanModel normalMeanLikelihood id
    isMLE_normalMeanLikelihood ybar

/-- Strong calibration of `normalLikContour` under `normalMeanModel`. -/
theorem isStronglyCalibratedContour_normalLikContour :
    IsStronglyCalibratedContour normalMeanModel normalLikContour := by
  have heq : normalLikContour = likelihoodContour normalMeanModel normalMeanLikelihood id := by
    ext ybar θ; exact (likelihoodContour_normalMean_eq_normalLikContour ybar θ).symm
  rw [heq]
  refine isStronglyCalibratedContour_likelihoodContour normalMeanModel normalMeanLikelihood id
    fun θ ↦ ?_
  have hrel : (fun y : ℝ ↦ relativeLikelihood normalMeanLikelihood id y θ) =
      fun y : ℝ ↦ Real.exp (-((y - θ) ^ 2) / 2) := by
    ext y; rw [relativeLikelihood_def]; simp [normalMeanLikelihood_apply]
  rw [hrel]; exact (Continuous.measurable (by fun_prop)).aemeasurable

private lemma normalLikContour_le_of_abs_le {ybar θ₁ θ₂ : ℝ} (h : |ybar - θ₂| ≤ |ybar - θ₁|) :
    normalLikContour ybar θ₁ ≤ normalLikContour ybar θ₂ := by
  rw [normalLikContour_eq_two_mul_one_sub_cdf, normalLikContour_eq_two_mul_one_sub_cdf]
  linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone h]

private lemma continuous_normalLikContour (ybar : ℝ) : Continuous (normalLikContour ybar) := by
  have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have heq : normalLikContour ybar = fun θ ↦ 2 * (1 - cdf (gaussianReal 0 1) |ybar - θ|) := by
    ext θ; exact normalLikContour_eq_two_mul_one_sub_cdf ybar θ
  rw [heq]; fun_prop

private lemma imUpperPossibility_normalLikContour_Ioi_of_ge {ybar θ : ℝ} (h : ybar ≤ θ) :
    imUpperPossibility (normalLikContour ybar) (Ioi θ) = normalLikContour ybar θ := by
  rw [imUpperPossibility_apply]
  refine le_antisymm ?_ ?_
  · refine ((isBoundedContour_normalLikContour ybar).possibilityMeasure_le_iff (Ioi θ)
      (normalLikContour_pos ybar θ).le).mpr fun ϑ (hϑ : θ < ϑ) ↦ normalLikContour_le_of_abs_le ?_
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (h.trans hϑ.le))]; linarith
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hev : ∀ᶠ ϑ in 𝓝[>] θ, ϑ ∈ Ioi θ ∧ c < normalLikContour ybar ϑ :=
      Filter.inter_mem self_mem_nhdsWithin
        ((continuous_normalLikContour ybar).continuousWithinAt.eventually (eventually_gt_nhds hc))
    obtain ⟨ϑ, hϑ_mem, hϑ_gt⟩ := hev.exists
    exact hϑ_gt.trans_le ((isBoundedContour_normalLikContour ybar).le_possibilityMeasure hϑ_mem)

/-- Exact piecewise upper possibility of $(-\infty, \theta]$ under `normalLikContour`. -/
theorem imUpperPossibility_normalLikContour_Iic (ybar θ : ℝ) :
    imUpperPossibility (normalLikContour ybar) (Iic θ) =
      if θ ≤ ybar then normalLikContour ybar θ else 1 := by
  rw [imUpperPossibility_apply]
  split_ifs with h
  · refine le_antisymm ?_
      ((isBoundedContour_normalLikContour ybar).le_possibilityMeasure (mem_Iic.mpr le_rfl))
    refine ((isBoundedContour_normalLikContour ybar).possibilityMeasure_le_iff (Iic θ)
      (normalLikContour_pos ybar θ).le).mpr fun ϑ (hϑ : ϑ ≤ θ) ↦ normalLikContour_le_of_abs_le ?_
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (hϑ.trans h))]; linarith
  · push Not at h
    refine le_antisymm
      (possibilityMeasure_le_one (isBoundedContour_normalLikContour ybar).le_one (Iic θ)) ?_
    calc (1 : ℝ) = normalLikContour ybar ybar := (normalLikContour_self ybar).symm
      _ ≤ possibilityMeasure (normalLikContour ybar) (Iic θ) :=
          (isBoundedContour_normalLikContour ybar).le_possibilityMeasure (mem_Iic.mpr h.le)

/-- Exact piecewise lower possibility of $(\theta, \infty)$ under `normalLikContour`. -/
theorem imLowerPossibility_normalLikContour_Ioi (ybar θ : ℝ) :
    imLowerPossibility (normalLikContour ybar) (Ioi θ) =
      if θ ≤ ybar then 1 - normalLikContour ybar θ else 0 := by
  rw [imLowerPossibility_eq_one_sub, compl_Ioi, imUpperPossibility_normalLikContour_Iic]
  split_ifs <;> ring

/-- Exact piecewise lower possibility of $(-\infty, \theta]$ under `normalLikContour`. -/
theorem imLowerPossibility_normalLikContour_Iic (ybar θ : ℝ) :
    imLowerPossibility (normalLikContour ybar) (Iic θ) =
      if θ ≤ ybar then 0 else 1 - normalLikContour ybar θ := by
  rw [imLowerPossibility_eq_one_sub, compl_Iic]
  split_ifs with h
  · rcases h.lt_or_eq with hlt | rfl
    · have hup : imUpperPossibility (normalLikContour ybar) (Ioi θ) = 1 := by
        rw [imUpperPossibility_apply]
        refine le_antisymm
          (possibilityMeasure_le_one (isBoundedContour_normalLikContour ybar).le_one (Ioi θ)) ?_
        calc (1 : ℝ) = normalLikContour ybar ybar := (normalLikContour_self ybar).symm
          _ ≤ possibilityMeasure (normalLikContour ybar) (Ioi θ) :=
              (isBoundedContour_normalLikContour ybar).le_possibilityMeasure hlt
      rw [hup, sub_self]
    · rw [imUpperPossibility_normalLikContour_Ioi_of_ge le_rfl, normalLikContour_self, sub_self]
  · push Not at h; rw [imUpperPossibility_normalLikContour_Ioi_of_ge h.le]

/-- Positive Case 2 support under `normalLikContour`: $\underline{\Pi}_y((-\infty, \theta]) > 0$
whenever $\bar{y} < \theta$. -/
theorem imLowerPossibility_normalLikContour_Iic_pos {ybar θ : ℝ} (h : ybar < θ) :
    0 < imLowerPossibility (normalLikContour ybar) (Iic θ) := by
  rw [imLowerPossibility_normalLikContour_Iic,
    ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h hle).elim,
    normalLikContour_eq_two_mul_one_sub_cdf]
  have hcdf : (1 : ℝ) / 2 < cdf (gaussianReal 0 1) |ybar - θ| :=
    (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm.trans_lt
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (abs_pos.mpr (sub_ne_zero.mpr h.ne)))
  linarith

/-- Concrete Case 2 instance ($\bar{y} = 151, \theta = 152$):
$\underline{\Pi}_{151}((-\infty, 152]) > 0$. -/
theorem imLowerPossibility_normalLikContour_Iic_case2_pos :
    0 < imLowerPossibility (normalLikContour 151) (Iic 152) :=
  imLowerPossibility_normalLikContour_Iic_pos (by norm_num)

end NormalMeanLikelihoodIM

section AppendixNormalNestednessErratum

/-- Upper-tail z-test rejection rule $\delta_\alpha^\theta(y) = 1$ iff
$z_{1-\alpha} \, \sigma / \sqrt{n} < \bar{y} - \theta$, using
`ProbabilityTheory.stdNormalQuantile`. -/
noncomputable def normalZTest (ybar σ n α θ : ℝ) : Prop :=
  ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n < ybar - θ

lemma normalZTest_def (ybar σ n α θ : ℝ) :
    normalZTest ybar σ n α θ =
      (ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n < ybar - θ) := by rfl

@[simp] lemma normalZTest_iff {ybar σ n α θ : ℝ} :
    normalZTest ybar σ n α θ ↔
      ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n < ybar - θ := by rfl

/-- Candidate nestedness curve $\theta_y(\alpha) = \bar{y} - c \, z_{1-\alpha} \, \sigma /
\sqrt{n}$ evaluated with `ProbabilityTheory.stdNormalQuantile`. -/
noncomputable def appendixCandidateCurve (ybar σ n c α : ℝ) : ℝ :=
  ybar - c * ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n

lemma appendixCandidateCurve_def (ybar σ n c α : ℝ) :
    appendixCandidateCurve ybar σ n c α =
      ybar - c * ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n := by rfl

@[simp] lemma appendixCandidateCurve_apply (ybar σ n c α : ℝ) :
    appendixCandidateCurve ybar σ n c α =
      ybar - c * ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n := by rfl

/-- Tail-probability characterization of `normalZTest` for $\sigma > 0$, $n > 0$, and
$\alpha \in (0, 1)$. -/
theorem normalZTest_iff_tailProb {ybar σ n α θ : ℝ} (hσ : 0 < σ) (hn : 0 < n)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    normalZTest ybar σ n α θ ↔
      (gaussianReal θ (σ ^ 2 / n).toNNReal).real (Ioi ybar) < α := by
  set v : ℝ≥0 := (σ ^ 2 / n).toNNReal
  have hv_pos : 0 < (v : ℝ) := by
    simpa [v, Real.coe_toNNReal _ (by positivity)] using div_pos (sq_pos_of_pos hσ) hn
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hsqrt : Real.sqrt (v : ℝ) = σ / Real.sqrt n := by
    rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have htail : (gaussianReal θ v).real (Ioi ybar) =
      1 - cdf (gaussianReal 0 1) ((ybar - θ) / (σ / Real.sqrt n)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf θ hv_ne ybar, hsqrt,
      show (θ - ybar) / (σ / Real.sqrt n) = -((ybar - θ) / (σ / Real.sqrt n)) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hscale_pos : 0 < σ / Real.sqrt n := div_pos hσ (Real.sqrt_pos.mpr hn)
  have h1α0 : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α1 : 1 - α < 1 := sub_lt_self 1 hα.1
  have hmul : ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n =
      ProbabilityTheory.stdNormalQuantile (1 - α) * (σ / Real.sqrt n) := by ring
  rw [normalZTest_iff, htail]
  constructor
  · intro hlt
    have hlt' := (lt_div_iff₀ hscale_pos).mpr
      (by linarith : ProbabilityTheory.stdNormalQuantile (1 - α) * (σ / Real.sqrt n) < ybar - θ)
    have hcdf := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) hlt'
    rw [ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile h1α0 h1α1] at hcdf; linarith
  · intro hlt
    have hcdf : cdf (gaussianReal 0 1) (ProbabilityTheory.stdNormalQuantile (1 - α)) <
        cdf (gaussianReal 0 1) ((ybar - θ) / (σ / Real.sqrt n)) := by
      rw [ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile h1α0 h1α1]; linarith
    have hlt' := (lt_div_iff₀ hscale_pos).mp
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hcdf)
    linarith

/-- Normal nestedness counterexample at $c = 1/2 \in (0, 1]$, $\alpha = 3/4 \in (1/2, 1)$. -/
theorem appendix_normal_nestedness_counterexample (ybar σ n : ℝ) (hσ : 0 < σ) (hn : 0 < n) :
    (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ (3 / 4 : ℝ) ∈ Ioo ((1 : ℝ) / 2) 1 ∧
      normalZTest ybar σ n (3 / 4) (appendixCandidateCurve ybar σ n (1 / 2) (3 / 4)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hz : ProbabilityTheory.stdNormalQuantile (1 - (3 / 4 : ℝ)) < 0 :=
    stdNormalQuantile_neg_of_lt_half ⟨by norm_num, by norm_num⟩
  rw [normalZTest_iff, appendixCandidateCurve_apply,
    show ybar - (ybar - 1 / 2 * ProbabilityTheory.stdNormalQuantile (1 - 3 / 4) * σ /
        Real.sqrt n) =
      (1 / 2 * ProbabilityTheory.stdNormalQuantile (1 - 3 / 4)) * (σ / Real.sqrt n) by ring,
    show ProbabilityTheory.stdNormalQuantile (1 - 3 / 4) * σ / Real.sqrt n =
      ProbabilityTheory.stdNormalQuantile (1 - 3 / 4) * (σ / Real.sqrt n) by ring]
  exact mul_lt_mul_of_pos_right (by linarith) (div_pos hσ (Real.sqrt_pos.mpr hn))

/-- Sharp sign characterization for `appendixCandidateCurve` when $\alpha \in (0, 1)$,
$\alpha \ne 1/2$. -/
theorem appendix_normal_nestedness_repair (ybar σ n c α : ℝ)
    (hσ : 0 < σ) (hn : 0 < n) (hα : α ∈ Ioo (0 : ℝ) 1) (hα_ne : α ≠ 1 / 2) :
    ¬ normalZTest ybar σ n α (appendixCandidateCurve ybar σ n c α) ↔
      (α < 1 / 2 → c ≤ 1) ∧ (1 / 2 < α → 1 ≤ c) := by
  rw [normalZTest_iff, appendixCandidateCurve_apply, not_lt,
    show ybar - (ybar - c * ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n) =
      (c * ProbabilityTheory.stdNormalQuantile (1 - α)) * (σ / Real.sqrt n) by ring,
    show ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n =
      ProbabilityTheory.stdNormalQuantile (1 - α) * (σ / Real.sqrt n) by ring,
    mul_le_mul_iff_left₀ (div_pos hσ (Real.sqrt_pos.mpr hn))]
  rcases lt_or_gt_of_ne hα_ne with hlt | hgt
  · have hz : 0 < ProbabilityTheory.stdNormalQuantile (1 - α) :=
      stdNormalQuantile_pos_of_half_lt ⟨by linarith, by linarith [hα.1]⟩
    exact ⟨fun hle ↦ ⟨fun _ ↦ le_of_mul_le_mul_right (by linarith) hz, fun _ ↦ by linarith⟩,
      fun ⟨hpos, _⟩ ↦ mul_le_of_le_one_left hz.le (hpos hlt)⟩
  · have hz : ProbabilityTheory.stdNormalQuantile (1 - α) < 0 :=
      stdNormalQuantile_neg_of_lt_half ⟨by linarith [hα.2], by linarith⟩
    exact ⟨fun hle ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by nlinarith⟩,
      fun ⟨_, hneg⟩ ↦ by nlinarith [hneg hgt]⟩

/-- Additive shift repair: for any $\eta \ge 0$, $\bar{y} - z_{1-\alpha} \sigma / \sqrt{n} + \eta$
avoids z-test rejection for all $\alpha \in \mathbb{R}$. -/
theorem appendix_normal_nestedness_repair_shift (ybar σ n η α : ℝ) (hη : 0 ≤ η) :
    ¬ normalZTest ybar σ n α
      (ybar - ProbabilityTheory.stdNormalQuantile (1 - α) * σ / Real.sqrt n + η) := by
  rw [normalZTest_iff, not_lt]; linarith

end AppendixNormalNestednessErratum

section ProbingUniquenessCounterexample

/-- Hybrid possibility contour anchored at $\theta_0$ for the normal mean model: coincides with
the one-sided test contour $\pval_y^{\le}(\theta)$ for $\theta \le \theta_0$, peaks at $1$ at
$\theta_0 + 1$ when $y \le \theta_0$, and uses the two-sided likelihood contour elsewhere on
$(\theta_0, \infty)$. -/
noncomputable def hybridNormalContour (θ₀ y θ : ℝ) : ℝ :=
  if θ ≤ θ₀ then normalTestContour y θ
  else if y ≤ θ₀ ∧ θ = θ₀ + 1 then 1
  else normalLikContour y θ

lemma hybridNormalContour_def (θ₀ y θ : ℝ) :
    hybridNormalContour θ₀ y θ =
      if θ ≤ θ₀ then normalTestContour y θ
      else if y ≤ θ₀ ∧ θ = θ₀ + 1 then 1
      else normalLikContour y θ := by rfl

/-- `hybridNormalContour θ₀ y` is bounded in $[0, 1]$. -/
theorem isBoundedContour_hybridNormalContour (θ₀ y : ℝ) :
    IsBoundedContour (hybridNormalContour θ₀ y) := by
  refine isBoundedContour_iff.mpr fun θ ↦ ?_
  rw [hybridNormalContour_def]
  split_ifs
  · exact (isBoundedContour_normalTestContour y).mem_Icc θ
  · exact ⟨zero_le_one, le_rfl⟩
  · exact (isBoundedContour_normalLikContour y).mem_Icc θ

/-- `hybridNormalContour θ₀ y` is a genuine `ProbabilityTheory.IsPossibilityContour` for every
observation $y \in \mathbb{R}$. -/
theorem isPossibilityContour_hybridNormalContour (θ₀ y : ℝ) :
    IsPossibilityContour (hybridNormalContour θ₀ y) := by
  by_cases hy : y ≤ θ₀
  · refine (isBoundedContour_hybridNormalContour θ₀ y).isPossibilityContour_of_eq_one
      (θ₀ := θ₀ + 1) ?_
    rw [hybridNormalContour_def, ite_eq_right (by linarith),
      ite_eq_left ⟨hy, rfl⟩]
  · refine (isBoundedContour_hybridNormalContour θ₀ y).isPossibilityContour_of_eq_one (θ₀ := y) ?_
    have hgt : θ₀ < y := lt_of_not_ge hy
    rw [hybridNormalContour_def, ite_eq_right (not_le_of_gt hgt),
      ite_eq_right (fun h ↦ hy h.1), normalLikContour_self]

/-- `hybridNormalContour θ₀` is strongly calibrated under `normalMeanModel`. -/
theorem isStronglyCalibratedContour_hybridNormalContour (θ₀ : ℝ) :
    IsStronglyCalibratedContour normalMeanModel (hybridNormalContour θ₀) := by
  refine isStronglyCalibratedContour_iff.mpr
    ⟨fun y ↦ isBoundedContour_hybridNormalContour θ₀ y, fun α hα θ ↦ ?_⟩
  by_cases hθ : θ ≤ θ₀
  · have hsub : {Y : ℝ | hybridNormalContour θ₀ Y θ ≤ α} =
        {Y : ℝ | normalTestContour Y θ ≤ α} := by
      ext Y; simp [hybridNormalContour_def, hθ]
    rw [hsub]
    exact isStronglyCalibratedContour_normalTestContour.measureReal_le hα θ
  · have hle : ∀ Y : ℝ, normalLikContour Y θ ≤ hybridNormalContour θ₀ Y θ := fun Y ↦ by
      rw [hybridNormalContour_def, ite_eq_right hθ]
      split_ifs
      · exact normalLikContour_le_one Y θ
      · exact le_rfl
    have hsub : {Y : ℝ | hybridNormalContour θ₀ Y θ ≤ α} ⊆
        {Y : ℝ | normalLikContour Y θ ≤ α} :=
      fun Y hY ↦ (hle Y).trans hY
    exact (measureReal_mono hsub).trans
      (isStronglyCalibratedContour_normalLikContour.measureReal_le hα θ)

/-- On $H_0 = (-\infty, \theta_0]$, the upper possibility of `hybridNormalContour θ₀ y` agrees
identically with $\pval_y^{\le}(\theta_0)$. -/
theorem imUpperPossibility_hybridNormalContour_Iic (θ₀ y : ℝ) :
    imUpperPossibility (hybridNormalContour θ₀ y) (Iic θ₀) =
      pvalLeft normalMeanModel normalMeanStat y θ₀ := by
  have hcongr : ∀ θ ∈ Iic θ₀, hybridNormalContour θ₀ y θ = normalTestContour y θ := by
    intro θ hθ; rw [hybridNormalContour_def, ite_eq_left (mem_Iic.mp hθ)]
  have hmem : θ₀ ∈ Iic θ₀ := mem_Iic.mpr le_rfl
  rw [imUpperPossibility_apply, pvalLeft_normalMeanModel]
  refine le_antisymm ?_ ?_
  · refine ((isBoundedContour_hybridNormalContour θ₀ y).possibilityMeasure_le_iff (Iic θ₀)
      (normalTestContour_pos y θ₀).le).mpr fun θ (hθ : θ ≤ θ₀) ↦ ?_
    rw [hcongr θ hθ]
    exact (strictMono_normalTestContour y).monotone hθ
  · calc normalTestContour y θ₀ = hybridNormalContour θ₀ y θ₀ := (hcongr θ₀ hmem).symm
      _ ≤ possibilityMeasure (hybridNormalContour θ₀ y) (Iic θ₀) :=
          (isBoundedContour_hybridNormalContour θ₀ y).le_possibilityMeasure hmem

/-- **Counterexample to Literal Probing Uniqueness Prose (Section 4.3, lines 580–586)**: in the
normal mean model with $H_0 = (-\infty, \theta_0]$, `hybridNormalContour θ₀` produces a genuine
strongly calibrated possibility-theoretic IM that:
1. rejects $H_0$ iff $\pval_y^{\le}(\theta_0) \le \alpha$ for every $y \in \mathbb{R}$ and
   $\alpha \in \mathbb{R}$,
2. controls the overall probing error rate at $\alpha$ for every $\alpha \in [0, 1]$ and every
   data-dependent probing rule `sel : ℝ → Set ℝ` (and simultaneously over all true/false
   hypotheses),
3. yet at $y = \theta_0$ (where $\pval_{\theta_0}^{\le}(\theta_0) = 1 / 2$ is not small)
   assigns strictly positive support $> 9 / 10$ to the superset
   $(-\infty, \theta_0 + 2] \supseteq H_0$. -/
theorem probing_uniqueness_counterexample (θ₀ : ℝ) :
    (∀ y : ℝ, IsPossibilityContour (hybridNormalContour θ₀ y)) ∧
    (∀ y α : ℝ, imUpperPossibility (hybridNormalContour θ₀ y) (Iic θ₀) ≤ α ↔
      pvalLeft normalMeanModel normalMeanStat y θ₀ ≤ α) ∧
    (∀ α ∈ Icc (0 : ℝ) 1, ∀ sel : ℝ → Set ℝ, ∀ ϑ : ℝ,
      (normalMeanModel ϑ).real {Y : ℝ |
        (ϑ ∈ sel Y ∧ imUpperPossibility (hybridNormalContour θ₀ Y) (sel Y) ≤ α) ∨
        (ϑ ∉ sel Y ∧ 1 - α ≤ imLowerPossibility (hybridNormalContour θ₀ Y) (sel Y))} ≤ α) ∧
    (pvalLeft normalMeanModel normalMeanStat θ₀ θ₀ = 1 / 2) ∧
    (Iic θ₀ ⊆ Iic (θ₀ + 2) ∧
      9 / 10 < imLowerPossibility (hybridNormalContour θ₀ θ₀) (Iic (θ₀ + 2))) := by
  have hcal := isStronglyCalibratedContour_hybridNormalContour θ₀
  refine ⟨fun y ↦ isPossibilityContour_hybridNormalContour θ₀ y,
    fun y α ↦ by rw [imUpperPossibility_hybridNormalContour_Iic],
    fun α hα sel ϑ ↦ (cor2_data_dependent_probing normalMeanModel hcal sel hα).1 ϑ,
    ?_, fun _ hx ↦ mem_Iic.mpr (by linarith [mem_Iic.mp hx]), ?_⟩
  · rw [pvalLeft_normalMeanModel, normalTestContour_apply, sub_self,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  · have hcdf2 : 1 - cdf (gaussianReal 0 1) 2 < 1 / 20 := by
      have hnt := normalTestContour_152_lt_005
      rw [normalTestContour_apply, show (152 : ℝ) - 150 = 2 by norm_num] at hnt
      exact hnt
    have hnonneg : 0 ≤ 2 * (1 - cdf (gaussianReal 0 1) 2) := by
      linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 2]
    have hup : imUpperPossibility (hybridNormalContour θ₀ θ₀) (Ioi (θ₀ + 2)) ≤
        2 * (1 - cdf (gaussianReal 0 1) 2) := by
      rw [imUpperPossibility_apply]
      refine ((isBoundedContour_hybridNormalContour θ₀ θ₀).possibilityMeasure_le_iff
        (Ioi (θ₀ + 2)) hnonneg).mpr fun θ (hθ : θ₀ + 2 < θ) ↦ ?_
      rw [hybridNormalContour_def, ite_eq_right (by linarith),
        ite_eq_right (fun h ↦ by linarith [h.2]),
        normalLikContour_eq_two_mul_one_sub_cdf,
        abs_of_nonpos (by linarith : θ₀ - θ ≤ 0)]
      have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (by linarith : (2 : ℝ) ≤ -(θ₀ - θ))
      linarith
    rw [imLowerPossibility_eq_one_sub, compl_Iic]
    linarith

end ProbingUniquenessCounterexample

end Papers.arxiv_2304_05740
