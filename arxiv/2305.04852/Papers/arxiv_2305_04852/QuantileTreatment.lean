module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.BoundedInference
public import TauCeti.Probability.Quantile

import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Conditional Quantiles, Heterogeneous Treatment Effects, and Regularity Exponents

This module formalizes Sections 4.2.3, 4.3, 4.3.1, and 5 (together with the Section 4.2.3 proof in
Appendix A.4) of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».CovariateResponseLaw.condQuantile`,
  `Papers.«arxiv-2305.04852».classQuantile`, `Papers.«arxiv-2305.04852».classQuantileUpp`,
  `Papers.«arxiv-2305.04852».condQuantileIndicatorSample`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pHat_quantile_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheck_quantile_le_le`,
  `Papers.«arxiv-2305.04852».issQuantileHatSelectionSet`,
  `Papers.«arxiv-2305.04852».issQuantileCheckSelectionSet`:
  conditional `θ`-quantiles `\zeta_\theta`, monotone/upper quantile classes, indicator-transformed
  sample validity, and subgroup Type I error control for conditional quantile superlevel sets.
* `Papers.«arxiv-2305.04852».not_mem_classQuantile_half_of_symmetric_heteroscedastic`,
  `Papers.«arxiv-2305.04852».mem_classQuantile_of_location_shift`,
  `Papers.«arxiv-2305.04852».condQuantile_half_eq_regFun_of_symmetric`,
  `Papers.«arxiv-2305.04852».mem_classQuantile_half_of_symmetric`:
  heteroscedastic bimodal counterexample to the unquantified symmetric-median remark and repaired
  sufficient conditions (homoscedastic shifts or zero-neighborhood positive mass).
* `Papers.«arxiv-2305.04852».HTELaw`, `Papers.«arxiv-2305.04852».IsValidHTELaw`,
  `Papers.«arxiv-2305.04852».ipwResponse`, `Papers.«arxiv-2305.04852».ipwLaw`,
  `Papers.«arxiv-2305.04852».regFun_ipwLaw`,
  `Papers.«arxiv-2305.04852».sampleMeasure_issSelectionSet_ipwLaw_ge`:
  randomized-trial heterogeneous treatment effect model, inverse propensity weighted response law,
  conditional unbiasedness `\mathbb{E}(Y \mid X = x) = \eta(x)`, and Type I error control.
* `Papers.«arxiv-2305.04852».ipwNonnegIndicatorLaw`,
  `Papers.«arxiv-2305.04852».regFun_ipwNonnegIndicatorLaw_eq`,
  `Papers.«arxiv-2305.04852».superLevelSet_zero_hteFun_subset`,
  `Papers.«arxiv-2305.04852».not_superLevelSet_ipwNonnegIndicatorLaw_eq_of_flat_cdf`,
  `Papers.«arxiv-2305.04852».superLevelSet_ipwNonnegIndicatorLaw_eq`,
  `Papers.«arxiv-2305.04852».ipwNonnegIndicatorLaw_mem_classBddUpp`,
  `Papers.«arxiv-2305.04852».superLevelSet_ipwNonnegIndicatorLaw_eq_of_gaussian`:
  conditional treatment ranking via `Y^* = \mathbf{1}_{\{Y \ge 0\}}`, flat-plateau CDF
  counterexample, and strict-CDF superlevel equivalence
  `\mathcal{X}_{1/2}(\eta^*) = \mathcal{X}_0(\eta)`.
* `Papers.«arxiv-2305.04852».classReg_subset_classReg`,
  `Papers.«arxiv-2305.04852».regExponent`:
  monotonicity of `\mathcal{P}_{\mathrm{Reg}, d}(\tau, \gamma, \lambda, \theta)` in
  `(\gamma, \lambda)` and the simulation regularity exponent `\gamma(P)`.

## Source correspondence

* Section 4.2.3 & Appendix A.4 (`ISS.tex` lines 817–830, 2069–2074): `\label{Def:CondQuant}`
  (`CovariateResponseLaw.condQuantile`, `classQuantile`),
  `\label{lemma:validLocalPValConditionalQuantile}` (`condSampleMeasure_pHat_quantile_le_le`,
  `condSampleMeasure_pCheck_quantile_le_le`), and symmetric-error median remark (`ISS.tex` line
  829).
* Section 4.3 (`ISS.tex` lines 832–840): `\label{eq:inverse_propensity_weighting}` (`ipwResponse`,
  `ipwLaw`, `regFun_ipwLaw`, `sampleMeasure_issSelectionSet_ipwLaw_ge`).
* Section 4.3.1 (`ISS.tex` lines 841–851): `ipwNonnegIndicatorLaw`,
  `regFun_ipwNonnegIndicatorLaw_eq`, `superLevelSet_ipwNonnegIndicatorLaw_eq`,
  `ipwNonnegIndicatorLaw_mem_classBddUpp`.
* Section 5 (`ISS.tex` lines 858–860): `classReg_subset_classReg`, `regExponent`.

## Formalization notes

* In Section 4.2.3 (`ISS.tex` line 829, `arXiv:2305.04852v1`), the prose remarks that if `\eta` is
  increasing and the conditional distribution of `Y - \eta(X)` given `X` is symmetric about zero,
  then `P \in \mathcal{P}_{\mathrm{Q}, d}(1/2)`. Because `\zeta_{1/2}(x) =
  \inf\{y : P_x((-\infty, y]) \ge 1/2\}` selects the lower median when `P_x` has a flat plateau at
  `1/2`, heteroscedastic symmetric bimodal errors (`Y - \eta(x) = 0` for `x < 0` and
  `\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1` for `x \ge 0`, with
  `\eta(x) = \frac{1}{2}\mathbf{1}_{[0, \infty)}(x)`) give
  `\zeta_{1/2}(-1) = 0 > -1/2 = \zeta_{1/2}(1)`
  (`not_mem_classQuantile_half_of_symmetric_heteroscedastic`). Adding either homoscedastic location
  shifts (`mem_classQuantile_of_location_shift`) or `P_x((-\infty, \eta(x) + t]) < 1/2` for all
  `t < 0` (`condQuantile_half_eq_regFun_of_symmetric`, `mem_classQuantile_half_of_symmetric`)
  restores `\zeta_{1/2} = \eta` and membership in `\mathcal{P}_{\mathrm{Q}, d}(1/2)`.
* In Section 4.3.1 (`ISS.tex` lines 843–851, `arXiv:2305.04852v1`), the prose states that for any
  continuous error CDF `F` satisfying `F(t) = 1 - F(-t)`,
  `\eta^*(x) = \frac{1}{2} F(\tilde{\eta}^1(x)) + \frac{1}{2} F(-\tilde{\eta}^0(x)) \ge 1/2` holds
  if and only if `\eta(x) = \tilde{\eta}^1(x) - \tilde{\eta}^0(x) \ge 0`. Since
  `F(-\tilde{\eta}^0(x)) = 1 - F(\tilde{\eta}^0(x))`,
  `\eta^*(x) \ge 1/2 \iff F(\tilde{\eta}^1(x)) \ge F(\tilde{\eta}^0(x))`: forward inclusion
  `\mathcal{X}_0(\eta) \subseteq \mathcal{X}_{1/2}(\eta^*)` always holds, whereas equality fails
  when `F` has a flat plateau at `1/2` around `0` (e.g. bimodal uniform on `[-2, -1] \cup [1, 2]`
  with `\tilde{\eta}^1 = -1/2`, `\tilde{\eta}^0 = 1/2`,
  `not_superLevelSet_ipwNonnegIndicatorLaw_eq_of_flat_cdf`). Adding `StrictMono F` (satisfied in
  particular by homoscedastic Gaussian errors) restores exact equality
  `\mathcal{X}_{1/2}(\eta^*) = \mathcal{X}_0(\eta)` (`superLevelSet_ipwNonnegIndicatorLaw_eq`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-! ### Section 1: Conditional Quantiles & Heavy-Tailed Inference (Section 4.2.3) -/

/-- Conditional `θ`-quantile function `\zeta_\theta(x) = (P_x).\mathrm{quantile}\;\theta` of a
covariate-response law `P`. -/
def CovariateResponseLaw.condQuantile {d : ℕ} (P : CovariateResponseLaw d) (θ : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (P.cond x).quantile θ

lemma CovariateResponseLaw.condQuantile_def {d : ℕ} (P : CovariateResponseLaw d) (θ : ℝ)
    (x : Fin d → ℝ) :
    P.condQuantile θ x = (P.cond x).quantile θ := by rfl

/-- Characterization `\zeta_\theta(x) = \inf \{y \in \mathbb{R} : P_x((-\infty, y]) \ge \theta\}`
whenever `P` is a joint probability law. -/
theorem CovariateResponseLaw.condQuantile_eq_sInf {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (θ : ℝ) (x : Fin d → ℝ) :
    P.condQuantile θ x = sInf {y : ℝ | θ ≤ (P.cond x).real (Set.Iic y)} := by
  let _ := hP.isProbabilityMeasure_cond x
  rw [CovariateResponseLaw.condQuantile_def, Measure.quantile_def]
  congr 1; ext y; simp only [Set.mem_ofPred_eq, cdf_eq_real]

lemma measurable_condQuantile {d : ℕ} {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable (P.condQuantile θ) := by
  let _ : IsMarkovKernel P.cond := ((isJointProbLaw_def P).mp hP).2
  have heq : P.condQuantile θ =
      (fun q : (Fin d → ℝ) × Set.Ioo (0 : ℝ) 1 ↦ (P.cond q.1).quantile q.2) ∘
        fun x ↦ (x, ⟨θ, hθ⟩) := rfl
  rw [heq]
  exact (Measure.measurable_quantile_cdf_family (fun x ↦ P.cond x) P.cond.measurable
    fun _ ↦ inferInstance).comp (measurable_id.prodMk measurable_const)

/-- Distributional class `\mathcal{P}_{\mathrm{Q}, d}(\theta)` of joint probability laws whose
conditional `θ`-quantile `\zeta_\theta` is monotone. -/
def classQuantile (d : ℕ) (θ : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧ Monotone (P.condQuantile θ)}

lemma classQuantile_def (d : ℕ) (θ : ℝ) :
    classQuantile d θ = {P | IsJointProbLaw P ∧ Monotone (P.condQuantile θ)} := by rfl

@[simp]
lemma mem_classQuantile_iff {d : ℕ} {θ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classQuantile d θ ↔ IsJointProbLaw P ∧ Monotone (P.condQuantile θ) := by rfl

/-- Misspecification-robust conditional quantile class whose `τ`-superlevel set of `\zeta_\theta` is
an upper set. -/
def classQuantileUpp (d : ℕ) (τ θ : ℝ) : Set (CovariateResponseLaw d) :=
  {P | IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ (P.condQuantile θ))}

lemma classQuantileUpp_def (d : ℕ) (τ θ : ℝ) :
    classQuantileUpp d τ θ =
      {P | IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ (P.condQuantile θ))} := by rfl

@[simp]
lemma mem_classQuantileUpp_iff {d : ℕ} {τ θ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classQuantileUpp d τ θ ↔
      IsJointProbLaw P ∧ IsUpperSet (superLevelSet τ (P.condQuantile θ)) := by rfl

lemma classQuantile_subset_classQuantileUpp (d : ℕ) (τ θ : ℝ) :
    classQuantile d θ ⊆ classQuantileUpp d τ θ := fun _ ⟨hP, hmon⟩ ↦
  ⟨hP, monotone_iff_forall_isUpperSet_superLevelSet.mp hmon τ⟩

/-- Thresholded indicator sample
`\mathcal{D}^\tau = ((X_i, \mathbf{1}_{\{Y_i > \tau\}}))_{i=1}^n`. -/
def condQuantileIndicatorSample {d n : ℕ} (τ : ℝ) (𝒟 : Sample d n) : Sample d n :=
  fun i ↦ ((𝒟 i).1, (Set.Ioi τ).indicator 1 (𝒟 i).2)

lemma condQuantileIndicatorSample_def {d n : ℕ} (τ : ℝ) (𝒟 : Sample d n) :
    condQuantileIndicatorSample τ 𝒟 =
      fun i ↦ ((𝒟 i).1, (Set.Ioi τ).indicator 1 (𝒟 i).2) := by rfl

@[simp]
lemma sampleCovariates_condQuantileIndicatorSample {d n : ℕ} (τ : ℝ) (𝒟 : Sample d n) :
    sampleCovariates (condQuantileIndicatorSample τ 𝒟) = sampleCovariates 𝒟 := by
  ext i; simp [sampleCovariates_apply, condQuantileIndicatorSample]

lemma measurable_condQuantileIndicatorSample {d n : ℕ} (τ : ℝ) :
    Measurable (condQuantileIndicatorSample τ : Sample d n → Sample d n) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      ((measurable_const.indicator measurableSet_Ioi).comp
        (measurable_snd.comp (measurable_pi_apply i)))

/-- Pushforward covariate-response law of `(X, \mathbf{1}_{\{Y > \tau\}})`. -/
def condQuantileIndicatorLaw {d : ℕ} (P : CovariateResponseLaw d) (τ : ℝ) :
    CovariateResponseLaw d :=
  ⟨P.marginal, P.cond.map ((Set.Ioi τ).indicator 1)⟩

lemma isJointProbLaw_condQuantileIndicatorLaw {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (τ : ℝ) :
    IsJointProbLaw (condQuantileIndicatorLaw P τ) := by
  obtain ⟨hmarg, hcond⟩ := (isJointProbLaw_def P).mp hP
  exact (isJointProbLaw_def _).mpr ⟨hmarg,
    Kernel.IsMarkovKernel.map P.cond (measurable_const.indicator measurableSet_Ioi)⟩

lemma regFun_condQuantileIndicatorLaw {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (τ : ℝ) (x : Fin d → ℝ) :
    (condQuantileIndicatorLaw P τ).regFun x = 1 - cdf (P.cond x) τ := by
  let _ := ((isJointProbLaw_def P).mp hP).2
  let _ := hP.isProbabilityMeasure_cond x
  have hf_m : Measurable ((Set.Ioi τ).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioi
  rw [CovariateResponseLaw.regFun_def]
  dsimp [condQuantileIndicatorLaw]
  rw [Kernel.map_apply _ hf_m x]
  change ∫ y, id y ∂((P.cond x).map ((Set.Ioi τ).indicator 1)) = 1 - cdf (P.cond x) τ
  rw [integral_map hf_m.aemeasurable measurable_id.aestronglyMeasurable]
  change ∫ y, (Set.Ioi τ).indicator 1 y ∂(P.cond x) = 1 - cdf (P.cond x) τ
  rw [integral_indicator_one measurableSet_Ioi, cdf_eq_real, ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic]

private lemma condSampleMeasure_map_condQuantileIndicatorSample {d n : ℕ}
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P) (τ : ℝ) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).map (condQuantileIndicatorSample τ) =
      (condQuantileIndicatorLaw P τ).condSampleMeasure X := by
  let _ := ((isJointProbLaw_def P).mp hP).2
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP.isProbabilityMeasure_cond (X i)
  let g : ℝ → ℝ := (Set.Ioi τ).indicator 1
  have hg_m : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hg_pi : Measurable (fun (y : Fin n → ℝ) (i : Fin n) ↦ g (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hg_m.comp (measurable_pi_apply i)
  have hmk_pi : Measurable (fun (y : Fin n → ℝ) (i : Fin n) ↦ (X i, y i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hpi_map : (Measure.pi fun i : Fin n ↦ P.cond (X i)).map (fun y i ↦ g (y i)) =
      Measure.pi fun i : Fin n ↦ (P.cond (X i)).map g := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hg_pi (MeasurableSet.univ_pi hs)]
    have hpre : (fun (y : Fin n → ℝ) (i : Fin n) ↦ g (y i)) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ fun i ↦ g ⁻¹' s i := by ext y; simp
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hg_m (hs i)).symm
  rw [CovariateResponseLaw.condSampleMeasure_def, CovariateResponseLaw.condSampleMeasure_def,
    Measure.map_map (measurable_condQuantileIndicatorSample τ) hmk_pi]
  have hcomp : (condQuantileIndicatorSample τ ∘ fun (y : Fin n → ℝ) (i : Fin n) ↦ (X i, y i)) =
      (fun (y : Fin n → ℝ) (i : Fin n) ↦ (X i, y i)) ∘ (fun y i ↦ g (y i)) := by
    ext y i <;> simp [condQuantileIndicatorSample, g]
  rw [hcomp, ← Measure.map_map hmk_pi hg_pi, hpi_map]
  congr 1; congr 1; funext i
  exact (Kernel.map_apply P.cond hg_m (X i)).symm

private lemma ae_mem_Icc_condQuantileIndicatorLaw {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (τ : ℝ) (z : Fin d → ℝ) :
    ∀ᵐ y ∂((condQuantileIndicatorLaw P τ).cond z), y ∈ Set.Icc (0 : ℝ) 1 := by
  let _ := ((isJointProbLaw_def P).mp hP).2
  have hg_m : Measurable ((Set.Ioi τ).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioi
  have hIcc_m : MeasurableSet {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc
  dsimp [condQuantileIndicatorLaw]
  rw [Kernel.map_apply _ hg_m z, ae_map_iff hg_m.aemeasurable hIcc_m]
  exact Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ Set.Ioi τ
    · rw [Set.indicator_of_mem hy, Pi.one_apply]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩

/-- Conditional super-uniformity of `pHat x (1 / 2) (1 - θ)` applied to the indicator-transformed
sample `condQuantileIndicatorSample τ 𝒟` whenever `P.condQuantile θ z ≤ τ` for all `z ≤ x`. -/
theorem condSampleMeasure_pHat_quantile_le_le {d n : ℕ} {x : Fin d → ℝ} {θ τ α : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.condQuantile θ z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real
      {𝒟 : Sample d n | pHat x (1 / 2) (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α := by
  let P_ind := condQuantileIndicatorLaw P τ
  have hP_ind : IsJointProbLaw P_ind := isJointProbLaw_condQuantileIndicatorLaw hP τ
  have hmap := condSampleMeasure_map_condQuantileIndicatorSample hP τ X
  have hm_ev : MeasurableSet {𝒟 : Sample d n | pHat x (1 / 2) (1 - θ) 𝒟 ≤ α} :=
    measurableSet_le (measurable_pHat x (1 / 2) (1 - θ)) measurable_const
  rw [show {𝒟 : Sample d n | pHat x (1 / 2) (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} =
        (condQuantileIndicatorSample τ) ⁻¹' {𝒟 | pHat x (1 / 2) (1 - θ) 𝒟 ≤ α} from rfl,
    ← map_measureReal_apply (measurable_condQuantileIndicatorSample τ) hm_ev, hmap]
  refine condSampleMeasure_pHat_le_le_of_null (by norm_num) hα hP_ind (fun z ↦ ?_)
    (fun z hzx ↦ ?_) X
  · let _ := hP_ind.isProbabilityMeasure_cond z
    simp_rw [CovariateResponseLaw.regFun_def]
    exact hasSubgaussianMGF_half_of_ae_mem_Icc (ae_mem_Icc_condQuantileIndicatorLaw hP τ z)
  · rw [regFun_condQuantileIndicatorLaw hP τ z]
    have hq := (Measure.quantile_le_iff (P.cond z) hθ.1 hθ.2).mp (hnull z hzx)
    linarith

/-- Conditional super-uniformity of `pCheck x (1 - θ)` applied to `condQuantileIndicatorSample τ 𝒟`
whenever `P.condQuantile θ z ≤ τ` for all `z ≤ x`. -/
theorem condSampleMeasure_pCheck_quantile_le_le {d n : ℕ} {x : Fin d → ℝ} {θ τ α : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.condQuantile θ z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real
      {𝒟 : Sample d n | pCheck x (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α := by
  let P_ind := condQuantileIndicatorLaw P τ
  have hP_ind : IsJointProbLaw P_ind := isJointProbLaw_condQuantileIndicatorLaw hP τ
  have hmap := condSampleMeasure_map_condQuantileIndicatorSample hP τ X
  have hm_ev : MeasurableSet {𝒟 : Sample d n | pCheck x (1 - θ) 𝒟 ≤ α} :=
    measurableSet_le (measurable_pCheck x (1 - θ)) measurable_const
  rw [show {𝒟 : Sample d n | pCheck x (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} =
        (condQuantileIndicatorSample τ) ⁻¹' {𝒟 | pCheck x (1 - θ) 𝒟 ≤ α} from rfl,
    ← map_measureReal_apply (measurable_condQuantileIndicatorSample τ) hm_ev, hmap]
  refine condSampleMeasure_pCheck_le_le ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ hα hP_ind
    (ae_mem_Icc_condQuantileIndicatorLaw hP τ) (fun z hzx ↦ ?_) X
  rw [regFun_condQuantileIndicatorLaw hP τ z]
  have hq := (Measure.quantile_le_iff (P.cond z) hθ.1 hθ.2).mp (hnull z hzx)
  linarith

/-- Conditional super-uniformity of the literal-`n` variant `pCheckLiteralN x (1 - θ)` on
`condQuantileIndicatorSample τ 𝒟`. -/
theorem condSampleMeasure_pCheckLiteralN_quantile_le_le {d n : ℕ} {x : Fin d → ℝ} {θ τ α : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.condQuantile θ z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real
      {𝒟 : Sample d n | pCheckLiteralN x (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α := by
  let P_ind := condQuantileIndicatorLaw P τ
  have hP_ind : IsJointProbLaw P_ind := isJointProbLaw_condQuantileIndicatorLaw hP τ
  have hmap := condSampleMeasure_map_condQuantileIndicatorSample hP τ X
  have hm_ev : MeasurableSet {𝒟 : Sample d n | pCheckLiteralN x (1 - θ) 𝒟 ≤ α} :=
    measurableSet_le (measurable_pCheckLiteralN x (1 - θ)) measurable_const
  rw [show {𝒟 : Sample d n | pCheckLiteralN x (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} =
        (condQuantileIndicatorSample τ) ⁻¹' {𝒟 | pCheckLiteralN x (1 - θ) 𝒟 ≤ α} from rfl,
    ← map_measureReal_apply (measurable_condQuantileIndicatorSample τ) hm_ev, hmap]
  refine condSampleMeasure_pCheckLiteralN_le_le ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ hα hP_ind
    (ae_mem_Icc_condQuantileIndicatorLaw hP τ) (fun z hzx ↦ ?_) X
  rw [regFun_condQuantileIndicatorLaw hP τ z]
  have hq := (Measure.quantile_le_iff (P.cond z) hθ.1 hθ.2).mp (hnull z hzx)
  linarith

/-- Conditional validity of `pHat` and `pCheck` on `condQuantileIndicatorSample τ` across
`classQuantileUpp d τ θ` at any `x ∉ superLevelSet τ (P.condQuantile θ)`. -/
theorem condSampleMeasure_quantile_le_le_of_mem_classQuantileUpp {d n : ℕ} {x : Fin d → ℝ}
    {θ τ α : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classQuantileUpp d τ θ)
    (hx : x ∉ superLevelSet τ (P.condQuantile θ)) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real
        {𝒟 : Sample d n | pHat x (1 / 2) (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α ∧
      (P.condSampleMeasure X).real
        {𝒟 : Sample d n | pCheck x (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α := by
  obtain ⟨hP_prob, hUpp⟩ := mem_classQuantileUpp_iff.mp hP
  have hnull : ∀ z : Fin d → ℝ, z ≤ x → P.condQuantile θ z ≤ τ := fun z hzx ↦ by
    by_contra hlt; push Not at hlt
    exact hx (hUpp hzx (mem_superLevelSet_iff.mpr hlt.le))
  exact ⟨condSampleMeasure_pHat_quantile_le_le hθ hα hP_prob hnull X,
    condSampleMeasure_pCheck_quantile_le_le hθ hα hP_prob hnull X⟩

/-- Conditional validity of `pHat` and `pCheck` on `condQuantileIndicatorSample τ` across
`classQuantile d θ` at any `x ∉ superLevelSet τ (P.condQuantile θ)`. -/
theorem condSampleMeasure_quantile_le_le_of_mem_classQuantile {d n : ℕ} {x : Fin d → ℝ}
    {θ τ α : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classQuantile d θ)
    (hx : x ∉ superLevelSet τ (P.condQuantile θ)) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real
        {𝒟 : Sample d n | pHat x (1 / 2) (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α ∧
      (P.condSampleMeasure X).real
        {𝒟 : Sample d n | pCheck x (1 - θ) (condQuantileIndicatorSample τ 𝒟) ≤ α} ≤ α :=
  condSampleMeasure_quantile_le_le_of_mem_classQuantileUpp hθ hα
    (classQuantile_subset_classQuantileUpp d τ θ hP) hx X

/-- Conditional-quantile ISS selection set constructed with `pHat` on `condQuantileIndicatorSample`.
-/
def issQuantileHatSelectionSet {d n m : ℕ} (θ τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    Set (Fin d → ℝ) :=
  pValSelectionSet (fun x 𝒟' ↦ pHat x (1 / 2) (1 - θ) (condQuantileIndicatorSample τ 𝒟')) α hm 𝒟

/-- Conditional-quantile ISS selection set constructed with `pCheck` on
`condQuantileIndicatorSample`. -/
def issQuantileCheckSelectionSet {d n m : ℕ} (θ τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    Set (Fin d → ℝ) :=
  pValSelectionSet (fun x 𝒟' ↦ pCheck x (1 - θ) (condQuantileIndicatorSample τ 𝒟')) α hm 𝒟

/-- Subgroup Type I error control of `issQuantileHatSelectionSet` with respect to
`superLevelSet τ (P.condQuantile θ)` across `classQuantileUpp d τ θ` (and `classQuantile d θ`). -/
theorem sampleMeasure_issQuantileHatSelectionSet_subset_ge {d n m : ℕ} {θ τ α : ℝ}
    (hm : m ≤ n) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classQuantileUpp d τ θ) :
    1 - α ≤ (P.sampleMeasure n).real
      {𝒟 : Sample d n | issQuantileHatSelectionSet θ τ α hm 𝒟 ⊆
        superLevelSet τ (P.condQuantile θ)} := by
  obtain ⟨hP_prob, hUpp⟩ := mem_classQuantileUpp_iff.mp hP
  have hU_meas : MeasurableSet (superLevelSet τ (P.condQuantile θ)) := by
    rw [superLevelSet_def]
    exact measurableSet_le measurable_const (measurable_condQuantile hP_prob hθ)
  exact sampleMeasure_pValSelectionSet_subset_ge hm hα hP_prob hUpp hU_meas
    (fun x ↦ (measurable_pHat x (1 / 2) (1 - θ)).comp (measurable_condQuantileIndicatorSample τ))
    (fun j ↦ measurable_pHat_comp (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm j)))
      (measurable_condQuantileIndicatorSample τ) (1 / 2) (1 - θ))
    (fun _ hx X _ ht ↦ (condSampleMeasure_quantile_le_le_of_mem_classQuantileUpp hθ ht hP hx X).1)

/-- Subgroup Type I error control of `issQuantileCheckSelectionSet` with respect to
`superLevelSet τ (P.condQuantile θ)` across `classQuantileUpp d τ θ` (and `classQuantile d θ`). -/
theorem sampleMeasure_issQuantileCheckSelectionSet_subset_ge {d n m : ℕ} {θ τ α : ℝ}
    (hm : m ≤ n) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classQuantileUpp d τ θ) :
    1 - α ≤ (P.sampleMeasure n).real
      {𝒟 : Sample d n | issQuantileCheckSelectionSet θ τ α hm 𝒟 ⊆
        superLevelSet τ (P.condQuantile θ)} := by
  obtain ⟨hP_prob, hUpp⟩ := mem_classQuantileUpp_iff.mp hP
  have hU_meas : MeasurableSet (superLevelSet τ (P.condQuantile θ)) := by
    rw [superLevelSet_def]
    exact measurableSet_le measurable_const (measurable_condQuantile hP_prob hθ)
  exact sampleMeasure_pValSelectionSet_subset_ge hm hα hP_prob hUpp hU_meas
    (fun x ↦ (measurable_pCheck x (1 - θ)).comp (measurable_condQuantileIndicatorSample τ))
    (fun j ↦ measurable_pCheck_comp (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm j)))
      (measurable_condQuantileIndicatorSample τ) (1 - θ))
    (fun _ hx X _ ht ↦ (condSampleMeasure_quantile_le_le_of_mem_classQuantileUpp hθ ht hP hx X).2)

/-- Heteroscedastic bimodal counterexample showing that `Monotone P.regFun` together with
conditional symmetry of `Y - P.regFun x` about zero for every `x` does not suffice for
`P ∈ classQuantile 1 (1 / 2)`. -/
theorem not_mem_classQuantile_half_of_symmetric_heteroscedastic :
    ∃ P : CovariateResponseLaw 1,
      IsJointProbLaw P ∧
      Monotone P.regFun ∧
      (∀ x : Fin 1 → ℝ,
        (P.cond x).map (fun y ↦ y - P.regFun x) = (P.cond x).map (fun y ↦ P.regFun x - y)) ∧
      P ∉ classQuantile 1 (1 / 2) := by
  let μ₀ : Measure ℝ := Measure.dirac (0 : ℝ)
  let μ₁ : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (3 / 2 : ℝ)
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let κ : Kernel (Fin 1 → ℝ) ℝ :=
    ⟨fun x ↦ if x 0 < 0 then μ₀ else μ₁,
      Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const⟩
  have hκ_markov : IsMarkovKernel κ := ⟨fun x ↦ by
    change IsProbabilityMeasure (if x 0 < 0 then μ₀ else μ₁)
    split_ifs
    · exact inferInstance
    · exact hμ₁_prob⟩
  let P : CovariateResponseLaw 1 := ⟨Measure.dirac 0, κ⟩
  have hP_prob : IsJointProbLaw P :=
    (isJointProbLaw_def P).mpr ⟨inferInstance, hκ_markov⟩
  have hreg : ∀ x : Fin 1 → ℝ, P.regFun x = if x 0 < 0 then 0 else 1 / 2 := fun x ↦ by
    rw [CovariateResponseLaw.regFun_def]
    change ∫ y, y ∂(if x 0 < 0 then μ₀ else μ₁) = _
    split_ifs with hx
    · simp [μ₀]
    · dsimp [μ₁]
      have hint1 : Integrable (id : ℝ → ℝ) (ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2 : ℝ)) :=
        (integrable_dirac' (a := (-1 / 2 : ℝ)) measurable_id.stronglyMeasurable
          ENNReal.coe_lt_top).smul_measure ENNReal.ofReal_ne_top
      have hint2 : Integrable (id : ℝ → ℝ) (ENNReal.ofReal (1 / 2) • Measure.dirac (3 / 2 : ℝ)) :=
        (integrable_dirac' (a := (3 / 2 : ℝ)) measurable_id.stronglyMeasurable
          ENNReal.coe_lt_top).smul_measure ENNReal.ofReal_ne_top
      change ∫ y, id y ∂(ENNReal.ofReal (1 / 2) • Measure.dirac (-1 / 2 : ℝ) +
          ENNReal.ofReal (1 / 2) • Measure.dirac (3 / 2 : ℝ)) = 1 / 2
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        smul_eq_mul]
      norm_num
  have hmon : Monotone P.regFun := fun a b hab ↦ by
    rw [hreg a, hreg b]
    have hab0 : a 0 ≤ b 0 := hab 0
    split_ifs with ha hb hb <;> linarith
  have hsym : ∀ x : Fin 1 → ℝ,
      (P.cond x).map (fun y ↦ y - P.regFun x) = (P.cond x).map (fun y ↦ P.regFun x - y) :=
    fun x ↦ by
      rw [hreg x]
      change (if x 0 < 0 then μ₀ else μ₁).map _ = (if x 0 < 0 then μ₀ else μ₁).map _
      split_ifs with hx
      · ext s hs
        have hm_sub : Measurable (fun y : ℝ ↦ y - 0) := measurable_id.sub_const 0
        have hm_rsub : Measurable (fun y : ℝ ↦ 0 - y) := measurable_const.sub measurable_id
        rw [Measure.map_apply hm_sub hs, Measure.map_apply hm_rsub hs]
        dsimp [μ₀]
        rw [Measure.dirac_apply' _ (hs.preimage hm_sub),
          Measure.dirac_apply' _ (hs.preimage hm_rsub)]
        by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
      · ext s hs
        have hm_sub : Measurable (fun y : ℝ ↦ y - 1 / 2) := measurable_id.sub_const (1 / 2)
        have hm_rsub : Measurable (fun y : ℝ ↦ 1 / 2 - y) := measurable_const.sub measurable_id
        rw [Measure.map_apply hm_sub hs, Measure.map_apply hm_rsub hs]
        dsimp [μ₁]
        rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (hs.preimage hm_sub),
          Measure.dirac_apply' _ (hs.preimage hm_sub),
          Measure.dirac_apply' _ (hs.preimage hm_rsub),
          Measure.dirac_apply' _ (hs.preimage hm_rsub)]
        have hi1 : Set.indicator ((fun y : ℝ ↦ y - 1 / 2) ⁻¹' s) (1 : ℝ → ℝ≥0∞) (-1 / 2 : ℝ) =
            Set.indicator ((fun y : ℝ ↦ 1 / 2 - y) ⁻¹' s) (1 : ℝ → ℝ≥0∞) (3 / 2 : ℝ) := by
          by_cases h : (-1 : ℝ) ∈ s
          · rw [Set.indicator_of_mem (show (-1 / 2 : ℝ) ∈ (fun y : ℝ ↦ y - 1 / 2) ⁻¹' s by
                change (-1 / 2 : ℝ) - 1 / 2 ∈ s; norm_num; exact h),
              Set.indicator_of_mem (show (3 / 2 : ℝ) ∈ (fun y : ℝ ↦ 1 / 2 - y) ⁻¹' s by
                change (1 / 2 : ℝ) - 3 / 2 ∈ s; norm_num; exact h)]
            rfl
          · rw [Set.indicator_of_notMem (show (-1 / 2 : ℝ) ∉ (fun y : ℝ ↦ y - 1 / 2) ⁻¹' s by
                change (-1 / 2 : ℝ) - 1 / 2 ∉ s; norm_num; exact h),
              Set.indicator_of_notMem (show (3 / 2 : ℝ) ∉ (fun y : ℝ ↦ 1 / 2 - y) ⁻¹' s by
                change (1 / 2 : ℝ) - 3 / 2 ∉ s; norm_num; exact h)]
        have hi2 : Set.indicator ((fun y : ℝ ↦ y - 1 / 2) ⁻¹' s) (1 : ℝ → ℝ≥0∞) (3 / 2 : ℝ) =
            Set.indicator ((fun y : ℝ ↦ 1 / 2 - y) ⁻¹' s) (1 : ℝ → ℝ≥0∞) (-1 / 2 : ℝ) := by
          by_cases h : (1 : ℝ) ∈ s
          · rw [Set.indicator_of_mem (show (3 / 2 : ℝ) ∈ (fun y : ℝ ↦ y - 1 / 2) ⁻¹' s by
                change (3 / 2 : ℝ) - 1 / 2 ∈ s; norm_num; exact h),
              Set.indicator_of_mem (show (-1 / 2 : ℝ) ∈ (fun y : ℝ ↦ 1 / 2 - y) ⁻¹' s by
                change (1 / 2 : ℝ) - (-1 / 2) ∈ s; norm_num; exact h)]
            rfl
          · rw [Set.indicator_of_notMem (show (3 / 2 : ℝ) ∉ (fun y : ℝ ↦ y - 1 / 2) ⁻¹' s by
                change (3 / 2 : ℝ) - 1 / 2 ∉ s; norm_num; exact h),
              Set.indicator_of_notMem (show (-1 / 2 : ℝ) ∉ (fun y : ℝ ↦ 1 / 2 - y) ⁻¹' s by
                change (1 / 2 : ℝ) - (-1 / 2) ∉ s; norm_num; exact h)]
        rw [hi1, hi2, add_comm]
  refine ⟨P, hP_prob, hmon, hsym, fun hmem ↦ ?_⟩
  have hq_mon := (mem_classQuantile_iff.mp hmem).2
  let x_neg : Fin 1 → ℝ := fun _ ↦ -1
  let x_pos : Fin 1 → ℝ := fun _ ↦ 1
  have hx_le : x_neg ≤ x_pos := fun _ ↦ by norm_num [x_neg, x_pos]
  have hq_neg_not : ¬(P.condQuantile (1 / 2) x_neg ≤ -1 / 4) := by
    rw [CovariateResponseLaw.condQuantile_def,
      Measure.quantile_le_iff _ (by norm_num) (by norm_num)]
    have hc_eq : P.cond x_neg = μ₀ := by change (if (-1 : ℝ) < 0 then μ₀ else μ₁) = μ₀; norm_num
    rw [hc_eq, cdf_eq_real]
    dsimp [μ₀]
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (by norm_num)]
    norm_num
  have hq_pos_le : P.condQuantile (1 / 2) x_pos ≤ -1 / 2 := by
    rw [CovariateResponseLaw.condQuantile_def,
      Measure.quantile_le_iff _ (by norm_num) (by norm_num)]
    have hc_eq : P.cond x_pos = μ₁ := by change (if (1 : ℝ) < 0 then μ₀ else μ₁) = μ₁; norm_num
    rw [hc_eq, cdf_eq_real]
    dsimp [μ₁]
    rw [Measure.real, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (by norm_num), Set.indicator_of_notMem (by norm_num)]
    simp
  exact hq_neg_not ((hq_mon hx_le).trans (hq_pos_le.trans (by norm_num)))

/-- Under a homoscedastic conditional location-shift model `P_x = Q_0.map (· + m x)` with `m`
monotone, `P` belongs to `classQuantile d θ` for every `θ ∈ (0, 1)`. -/
theorem mem_classQuantile_of_location_shift {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (Q₀ : Measure ℝ) [IsProbabilityMeasure Q₀]
    {m : (Fin d → ℝ) → ℝ} (hm : Monotone m)
    (hshift : ∀ x : Fin d → ℝ, P.cond x = Q₀.map (fun e ↦ e + m x))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    P ∈ classQuantile d θ := by
  refine mem_classQuantile_iff.mpr ⟨hP, ?_⟩
  have hq_eq : ∀ x : Fin d → ℝ, P.condQuantile θ x = m x + Q₀.quantile θ := fun x ↦ by
    let _ := hP.isProbabilityMeasure_cond x
    refine eq_of_forall_ge_iff fun y ↦ ?_
    have hf_m : Measurable (fun e : ℝ ↦ e + m x) := measurable_id.add_const (m x)
    rw [CovariateResponseLaw.condQuantile_def, Measure.quantile_le_iff _ hθ.1 hθ.2, hshift x,
      cdf_eq_real, map_measureReal_apply hf_m measurableSet_Iic]
    have hpre : (fun e : ℝ ↦ e + m x) ⁻¹' Set.Iic y = Set.Iic (y - m x) := by
      ext e; simp [le_sub_iff_add_le]
    rw [hpre, ← cdf_eq_real, ← Measure.quantile_le_iff Q₀ hθ.1 hθ.2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  intro a b hab
  rw [hq_eq a, hq_eq b]
  linarith [hm hab]

/-- Whenever `Y - P.regFun x` is conditionally symmetric about zero and puts less than `1/2` mass
on `(-\infty, P.regFun x + t]` for every `t < 0`, the conditional median equals the regression
function identically (`P.condQuantile (1 / 2) = P.regFun`). -/
theorem condQuantile_half_eq_regFun_of_symmetric {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P)
    (hsym : ∀ x : Fin d → ℝ,
      (P.cond x).map (fun y ↦ y - P.regFun x) = (P.cond x).map (fun y ↦ P.regFun x - y))
    (hpos : ∀ (x : Fin d → ℝ) {y : ℝ}, y < P.regFun x → cdf (P.cond x) y < 1 / 2) :
    P.condQuantile (1 / 2) = P.regFun := by
  ext x
  let _ := hP.isProbabilityMeasure_cond x
  refine le_antisymm ?_ ?_
  · rw [CovariateResponseLaw.condQuantile_def,
      Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real]
    have heq_tail : (P.cond x).real (Set.Iic (P.regFun x)) =
        (P.cond x).real (Set.Ici (P.regFun x)) := by
      have hm1 : (P.cond x).real (Set.Iic (P.regFun x)) =
          ((P.cond x).map (fun y ↦ y - P.regFun x)).real (Set.Iic 0) := by
        have hf1_m : Measurable (fun y : ℝ ↦ y - P.regFun x) :=
          measurable_id.sub_const (P.regFun x)
        rw [map_measureReal_apply hf1_m measurableSet_Iic]
        congr 1; ext y; simp
      have hm2 : (P.cond x).real (Set.Ici (P.regFun x)) =
          ((P.cond x).map (fun y ↦ P.regFun x - y)).real (Set.Iic 0) := by
        have hf2_m : Measurable (fun y : ℝ ↦ P.regFun x - y) :=
          measurable_const.sub measurable_id
        rw [map_measureReal_apply hf2_m measurableSet_Iic]
        congr 1; ext y; simp
      rw [hm1, hm2, hsym x]
    have huniv : Set.univ = Set.Iic (P.regFun x) ∪ Set.Ici (P.regFun x) := by
      ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
      exact le_total y (P.regFun x)
    have hu := probReal_univ (μ := P.cond x)
    rw [huniv] at hu
    have hle := hu.symm.trans_le
      (measureReal_union_le (μ := P.cond x) (Set.Iic (P.regFun x)) (Set.Ici (P.regFun x)))
    linarith
  · by_contra hlt; push Not at hlt
    have hge : (1 / 2 : ℝ) ≤ cdf (P.cond x) (P.condQuantile (1 / 2) x) :=
      (Measure.quantile_le_iff (P.cond x) (by norm_num) (by norm_num)).mp le_rfl
    linarith [hpos x hlt]

/-- Repaired symmetric-median inclusion: if `P.regFun` is monotone and `Y - P.regFun x` is
conditionally symmetric about zero with `cdf (P.cond x) y < 1 / 2` for all `y < P.regFun x`, then
`P ∈ classQuantile d (1 / 2)` and `superLevelSet τ (P.condQuantile (1 / 2)) =
superLevelSet τ P.regFun`. -/
theorem mem_classQuantile_half_of_symmetric {d : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (hmon : Monotone P.regFun)
    (hsym : ∀ x : Fin d → ℝ,
      (P.cond x).map (fun y ↦ y - P.regFun x) = (P.cond x).map (fun y ↦ P.regFun x - y))
    (hpos : ∀ (x : Fin d → ℝ) {y : ℝ}, y < P.regFun x → cdf (P.cond x) y < 1 / 2) (τ : ℝ) :
    P ∈ classQuantile d (1 / 2) ∧
      superLevelSet τ (P.condQuantile (1 / 2)) = superLevelSet τ P.regFun := by
  have heq := condQuantile_half_eq_regFun_of_symmetric hP hsym hpos
  exact ⟨mem_classQuantile_iff.mpr ⟨hP, heq ▸ hmon⟩, by rw [heq]⟩

/-! ### Section 2: Heterogeneous Treatment Effects via Inverse Propensity Weighting (Section 4.3) -/

/-- Randomized controlled trial joint law for covariates `X ∈ ℝ^d`, binary treatment arm
`T ∈ {0, 1}` with propensity score `π(X) = \mathbb{P}(T = 1 \mid X)`, and arm-specific conditional
response kernels `\tilde{Y} \mid (X, T = \ell)`. -/
structure HTELaw (d : ℕ) where
  /-- Marginal covariate distribution of `X` on `ℝ^d`. -/
  marginal : Measure (Fin d → ℝ)
  /-- Propensity score `\pi(x) = \mathbb{P}(T = 1 \mid X = x)`. -/
  propensity : (Fin d → ℝ) → ℝ
  /-- Conditional distribution of `\tilde{Y}` given `(X = x, T = \ell)` for `\ell \in \{0, 1\}`. -/
  armCond : Fin 2 → Kernel (Fin d → ℝ) ℝ

/-- Well-posedness predicate for a randomized-trial `HTELaw` with strictly overlapping propensity
scores `\pi(x) \in (0, 1)` and integrable arm-specific conditional responses. -/
def IsValidHTELaw {d : ℕ} (H : HTELaw d) : Prop :=
  IsProbabilityMeasure H.marginal ∧
    Measurable H.propensity ∧
    (∀ x : Fin d → ℝ, H.propensity x ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ ℓ : Fin 2, IsMarkovKernel (H.armCond ℓ)) ∧
    (∀ (ℓ : Fin 2) (x : Fin d → ℝ), Integrable id (H.armCond ℓ x))

/-- Arm-specific conditional regression function
`\tilde{\eta}^\ell(x) = \mathbb{E}(\tilde{Y} \mid X = x, T = \ell)`. -/
def HTELaw.armRegFun {d : ℕ} (H : HTELaw d) (ℓ : Fin 2) (x : Fin d → ℝ) : ℝ :=
  ∫ y, y ∂(H.armCond ℓ x)

/-- Heterogeneous treatment effect `\eta(x) = \tilde{\eta}^1(x) - \tilde{\eta}^0(x)`. -/
def HTELaw.hteFun {d : ℕ} (H : HTELaw d) (x : Fin d → ℝ) : ℝ :=
  H.armRegFun 1 x - H.armRegFun 0 x

lemma HTELaw.hteFun_def {d : ℕ} (H : HTELaw d) (x : Fin d → ℝ) :
    H.hteFun x = H.armRegFun 1 x - H.armRegFun 0 x := by rfl

/-- Inverse propensity weighted response
`Y = \frac{T - \pi(X)}{\pi(X)(1 - \pi(X))} \cdot \tilde{Y}`. -/
def ipwResponse (p : ℝ) (t : Fin 2) (y : ℝ) : ℝ :=
  (((t.val : ℝ) - p) / (p * (1 - p))) * y

lemma ipwResponse_def (p : ℝ) (t : Fin 2) (y : ℝ) :
    ipwResponse p t y = (((t.val : ℝ) - p) / (p * (1 - p))) * y := by rfl

lemma ipwResponse_one {p : ℝ} (hp1 : p < 1) (y : ℝ) :
    ipwResponse p 1 y = y / p := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [ipwResponse_def]; simp only [Fin.val_one, Nat.cast_one]
  by_cases hp0 : p = 0
  · simp [hp0]
  · field_simp [hp0, h1p]

lemma ipwResponse_zero {p : ℝ} (hp0 : 0 < p) (y : ℝ) :
    ipwResponse p 0 y = -(y / (1 - p)) := by
  rw [ipwResponse_def]; simp only [Fin.val_zero, Nat.cast_zero, zero_sub]
  by_cases h1p : 1 - p = 0
  · simp [h1p]
  · field_simp [hp0.ne', h1p]

private def ipwCondMeasure {d : ℕ} (H : HTELaw d) (x : Fin d → ℝ) : Measure ℝ :=
  ENNReal.ofReal (H.propensity x) • (H.armCond 1 x).map (ipwResponse (H.propensity x) 1) +
    ENNReal.ofReal (1 - H.propensity x) • (H.armCond 0 x).map (ipwResponse (H.propensity x) 0)

private lemma measurable_ipwCondMeasure {d : ℕ} (H : HTELaw d)
    (hπ : Measurable H.propensity) (hκ : ∀ ℓ : Fin 2, IsMarkovKernel (H.armCond ℓ)) :
    Measurable (ipwCondMeasure H) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have harm : ∀ ℓ : Fin 2,
      Measurable fun x : Fin d → ℝ ↦
        (H.armCond ℓ x).map (ipwResponse (H.propensity x) ℓ) s := fun ℓ ↦ by
    let _ := hκ ℓ
    have hmap_m : ∀ x : Fin d → ℝ, Measurable (ipwResponse (H.propensity x) ℓ) :=
      fun _ ↦ measurable_const.mul measurable_id
    have hjoint_m : Measurable fun q : (Fin d → ℝ) × ℝ ↦ ipwResponse (H.propensity q.1) ℓ q.2 :=
      (((measurable_const.sub (hπ.comp measurable_fst)).div
        ((hπ.comp measurable_fst).mul
          (measurable_const.sub (hπ.comp measurable_fst)))).mul measurable_snd)
    have heq : (fun x : Fin d → ℝ ↦ (H.armCond ℓ x).map (ipwResponse (H.propensity x) ℓ) s) =
        fun x ↦ H.armCond ℓ x
          (Prod.mk x ⁻¹' ((fun q : (Fin d → ℝ) × ℝ ↦
            ipwResponse (H.propensity q.1) ℓ q.2) ⁻¹' s)) := by
      ext x; rw [Measure.map_apply (hmap_m x) hs]; rfl
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left (hs.preimage hjoint_m)
  simp_rw [ipwCondMeasure, add_apply, smul_apply, smul_eq_mul]
  exact ((hπ.ennreal_ofReal.mul (harm 1)).add
    ((measurable_const.sub hπ).ennreal_ofReal.mul (harm 0)))

/-- Covariate-response law of `(X, Y)` where `Y = ipwResponse (π(X)) T \tilde{Y}` is the inverse
propensity weighted response constructed from `H`. -/
def ipwLaw {d : ℕ} (H : HTELaw d) : CovariateResponseLaw d := by
  classical
  exact ⟨H.marginal,
    if h : Measurable H.propensity ∧ ∀ ℓ : Fin 2, IsMarkovKernel (H.armCond ℓ) then
      ⟨ipwCondMeasure H, measurable_ipwCondMeasure H h.1 h.2⟩
    else Kernel.const (Fin d → ℝ) (Measure.dirac 0)⟩

lemma ipwLaw_marginal {d : ℕ} (H : HTELaw d) : (ipwLaw H).marginal = H.marginal := by rfl

lemma ipwLaw_cond_apply {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H) (x : Fin d → ℝ) :
    (ipwLaw H).cond x =
      ENNReal.ofReal (H.propensity x) • (H.armCond 1 x).map (ipwResponse (H.propensity x) 1) +
        ENNReal.ofReal (1 - H.propensity x) •
          (H.armCond 0 x).map (ipwResponse (H.propensity x) 0) := by
  have ⟨_, hπ, _, hκ, _⟩ := hH
  have hcond : Measurable H.propensity ∧ ∀ ℓ : Fin 2, IsMarkovKernel (H.armCond ℓ) := ⟨hπ, hκ⟩
  dsimp [ipwLaw]
  simp only [hcond]
  rfl

/-- Any valid `HTELaw` induces a valid joint probability law `ipwLaw H`. -/
theorem isJointProbLaw_ipwLaw {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H) :
    IsJointProbLaw (ipwLaw H) := by
  have ⟨hmarg, _, hπ_Ioo, hκ, _⟩ := hH
  refine (isJointProbLaw_def _).mpr ⟨hmarg, ⟨fun x ↦ ⟨?_⟩⟩⟩
  rw [ipwLaw_cond_apply hH x]
  let _ := (hκ 1).isProbabilityMeasure x
  let _ := (hκ 0).isProbabilityMeasure x
  have hp := hπ_Ioo x
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp.1.le (sub_pos.mpr hp.2).le,
    add_sub_cancel, ENNReal.ofReal_one]

/-- Conditional unbiasedness of inverse propensity weighting:
`\mathbb{E}(Y \mid X = x) = \tilde{\eta}^1(x) - \tilde{\eta}^0(x) = \eta(x)` for all `x ∈ ℝ^d`. -/
theorem regFun_ipwLaw {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H) :
    (ipwLaw H).regFun = H.hteFun := by
  ext x
  have ⟨_, _, hπ_Ioo, _, hint⟩ := hH
  have hp := hπ_Ioo x
  have h1p : 0 < 1 - H.propensity x := sub_pos.mpr hp.2
  rw [CovariateResponseLaw.regFun_def, ipwLaw_cond_apply hH x]
  have hi1 : Integrable (id : ℝ → ℝ)
      (ENNReal.ofReal (H.propensity x) • (H.armCond 1 x).map (ipwResponse (H.propensity x) 1)) :=
    ((integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_const.mul measurable_id).aemeasurable).mpr
      ((hint 1 x).const_mul _)).smul_measure ENNReal.ofReal_ne_top
  have hi0 : Integrable (id : ℝ → ℝ)
      (ENNReal.ofReal (1 - H.propensity x) •
        (H.armCond 0 x).map (ipwResponse (H.propensity x) 0)) :=
    ((integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_const.mul measurable_id).aemeasurable).mpr
      ((hint 0 x).const_mul _)).smul_measure ENNReal.ofReal_ne_top
  have hf1_m : Measurable (ipwResponse (H.propensity x) 1) := measurable_const.mul measurable_id
  have hf0_m : Measurable (ipwResponse (H.propensity x) 0) := measurable_const.mul measurable_id
  change ∫ y, id y ∂(ENNReal.ofReal (H.propensity x) •
        (H.armCond 1 x).map (ipwResponse (H.propensity x) 1) +
      ENNReal.ofReal (1 - H.propensity x) •
        (H.armCond 0 x).map (ipwResponse (H.propensity x) 0)) = H.hteFun x
  rw [integral_add_measure hi1 hi0, integral_smul_measure, integral_smul_measure,
    integral_map hf1_m.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hf0_m.aemeasurable measurable_id.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal h1p.le, smul_eq_mul, smul_eq_mul]
  have hf1 : (fun y : ℝ ↦ ipwResponse (H.propensity x) 1 y) =
      fun y ↦ (H.propensity x)⁻¹ * y := by
    ext y; rw [ipwResponse_one hp.2, div_eq_inv_mul]
  have hf0 : (fun y : ℝ ↦ ipwResponse (H.propensity x) 0 y) =
      fun y ↦ -(1 - H.propensity x)⁻¹ * y := by
    ext y; rw [ipwResponse_zero hp.1]; ring
  change H.propensity x * (∫ y, ipwResponse (H.propensity x) 1 y ∂(H.armCond 1 x)) +
      (1 - H.propensity x) * (∫ y, ipwResponse (H.propensity x) 0 y ∂(H.armCond 0 x)) =
    H.hteFun x
  rw [hf1, hf0, integral_const_mul, integral_const_mul, HTELaw.hteFun_def, HTELaw.armRegFun,
    HTELaw.armRegFun]
  field_simp [hp.1.ne', h1p.ne']
  ring

/-- Subgroup Type I error guarantee for heterogeneous treatment effects: whenever
`ipwLaw H ∈ classMon d σ`, `issSelectionSet` applied to an `n`-sample from `ipwLaw H` lies inside
`superLevelSet τ H.hteFun` with probability at least `1 - α`. -/
theorem sampleMeasure_issSelectionSet_ipwLaw_ge {d n m : ℕ} {σ τ α : ℝ}
    (hm : m ≤ n) (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {H : HTELaw d} (hH : IsValidHTELaw H) (hmem : ipwLaw H ∈ classMon d σ) :
    1 - α ≤ ((ipwLaw H).sampleMeasure n).real
      {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ H.hteFun} := by
  rw [← regFun_ipwLaw hH]
  exact sampleMeasure_issSelectionSet_subset_superLevelSet_ge hm hσ hα hmem

/-! ### Section 3: Conditional Treatment Ranking (Section 4.3.1) -/

/-- Non-inferiority indicator law `(X, Y^*)` with `Y^* = \mathbf{1}_{\{Y \ge 0\}}` constructed from
the inverse propensity weighted response `Y`. -/
def ipwNonnegIndicatorLaw {d : ℕ} (H : HTELaw d) : CovariateResponseLaw d :=
  ⟨H.marginal, (ipwLaw H).cond.map ((Set.Ici (0 : ℝ)).indicator 1)⟩

lemma isJointProbLaw_ipwNonnegIndicatorLaw {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H) :
    IsJointProbLaw (ipwNonnegIndicatorLaw H) := by
  have hP := isJointProbLaw_ipwLaw hH
  obtain ⟨hmarg, hcond⟩ := (isJointProbLaw_def (ipwLaw H)).mp hP
  exact (isJointProbLaw_def _).mpr ⟨hmarg,
    Kernel.IsMarkovKernel.map _ (measurable_const.indicator measurableSet_Ici)⟩

private lemma measureReal_singleton_zero_of_continuous_cdf {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hcont : Continuous (cdf Q)) (t : ℝ) :
    Q.real {t} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  have hlim : Tendsto (fun k : ℕ ↦ cdf Q t - cdf Q (t - 1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have harg : Tendsto (fun k : ℕ ↦ t - 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [sub_self] using
      (tendsto_const_nhds (x := cdf Q t)).sub (hcont.continuousAt.tendsto.comp harg)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
  let a : ℝ := t - 1 / ((k : ℝ) + 1)
  have ha_lt : a < t := by
    dsimp [a]; have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hsub : ({t} : Set ℝ) ⊆ Set.Ioc a t := fun u hu ↦ by
    rw [Set.mem_singleton_iff.mp hu]; exact ⟨ha_lt, le_rfl⟩
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  have hun : Set.Iic a ∪ Set.Ioc a t = Set.Iic t := Set.Iic_union_Ioc_eq_Iic ha_lt.le
  have hadd := measureReal_union hdisj measurableSet_Ioc (μ := Q)
  rw [hun, ← cdf_eq_real, ← cdf_eq_real] at hadd
  linarith [measureReal_mono hsub (measure_ne_top Q _)]

private lemma measureReal_Ici_of_continuous_cdf {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hcont : Continuous (cdf Q)) (t : ℝ) :
    Q.real (Set.Ici t) = 1 - cdf Q t := by
  have h0 := measureReal_singleton_zero_of_continuous_cdf hcont t
  have hdisj : Disjoint (Set.Iio t) ({t} : Set ℝ) :=
    Set.disjoint_singleton_right.mpr (lt_irrefl t)
  have hun : Set.Iio t ∪ {t} = Set.Iic t := Set.Iio_union_right
  have hadd := measureReal_union hdisj (measurableSet_singleton t) (μ := Q)
  rw [hun, h0, add_zero, ← cdf_eq_real] at hadd
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← hadd]

/-- Explicit regression formula `\eta^*(x) = \mathbb{P}(Y \ge 0 \mid X = x) =
\frac{1}{2} F(\tilde{\eta}^1(x)) + \frac{1}{2} F(-\tilde{\eta}^0(x))` under balanced randomization
`\pi(x) = 1/2` and a continuous symmetric conditional error law `Q_err`. -/
theorem regFun_ipwNonnegIndicatorLaw_eq {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H)
    (hπ : ∀ x : Fin d → ℝ, H.propensity x = 1 / 2)
    (Q_err : Measure ℝ) [IsProbabilityMeasure Q_err]
    (hcont : Continuous (cdf Q_err))
    (hsym : ∀ t : ℝ, cdf Q_err t = 1 - cdf Q_err (-t))
    (hshift : ∀ (ℓ : Fin 2) (x : Fin d → ℝ),
      H.armCond ℓ x = Q_err.map (fun e ↦ e + H.armRegFun ℓ x))
    (x : Fin d → ℝ) :
    (ipwNonnegIndicatorLaw H).regFun x =
        (1 / 2) * cdf Q_err (H.armRegFun 1 x) + (1 / 2) * cdf Q_err (-H.armRegFun 0 x) ∧
      (ipwNonnegIndicatorLaw H).regFun x =
        1 / 2 + (1 / 2) * (cdf Q_err (H.armRegFun 1 x) - cdf Q_err (H.armRegFun 0 x)) := by
  have hP := isJointProbLaw_ipwLaw hH
  let _ := ((isJointProbLaw_def (ipwLaw H)).mp hP).2
  let _ := hP.isProbabilityMeasure_cond x
  have hg_m : Measurable ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ici
  have hreg_prob : (ipwNonnegIndicatorLaw H).regFun x =
      ((ipwLaw H).cond x).real (Set.Ici 0) := by
    rw [CovariateResponseLaw.regFun_def]
    dsimp [ipwNonnegIndicatorLaw]
    rw [Kernel.map_apply _ hg_m x]
    change ∫ y, id y ∂(((ipwLaw H).cond x).map ((Set.Ici (0 : ℝ)).indicator 1)) =
      ((ipwLaw H).cond x).real (Set.Ici 0)
    rw [integral_map hg_m.aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_indicator_one measurableSet_Ici
  rw [hreg_prob, ipwLaw_cond_apply hH x, hπ x]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12]
  have hp1 : ((H.armCond 1 x).map (ipwResponse (1 / 2) 1)) (Set.Ici 0) =
      ENNReal.ofReal (cdf Q_err (H.armRegFun 1 x)) := by
    have hipw1_m : Measurable (ipwResponse (1 / 2) 1) := measurable_const.mul measurable_id
    have hsh1_m : Measurable (fun e : ℝ ↦ e + H.armRegFun 1 x) := measurable_id.add_const _
    rw [Measure.map_apply hipw1_m measurableSet_Ici, hshift 1 x,
      Measure.map_apply hsh1_m (measurableSet_Ici.preimage hipw1_m)]
    have hpre : (fun e : ℝ ↦ e + H.armRegFun 1 x) ⁻¹'
        (ipwResponse (1 / 2) 1 ⁻¹' Set.Ici (0 : ℝ)) = Set.Ici (-H.armRegFun 1 x) := by
      ext e
      simp only [Set.mem_preimage, Set.mem_Ici,
        ipwResponse_one (by norm_num : (1 / 2 : ℝ) < 1)]
      exact ⟨fun h ↦ by linarith [div_nonneg_iff.mp h],
        fun h ↦ div_nonneg (by linarith) (by norm_num)⟩
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top Q_err _), ← Measure.real,
      measureReal_Ici_of_continuous_cdf hcont (-H.armRegFun 1 x),
      hsym (H.armRegFun 1 x)]
  have hp0 : ((H.armCond 0 x).map (ipwResponse (1 / 2) 0)) (Set.Ici 0) =
      ENNReal.ofReal (cdf Q_err (-H.armRegFun 0 x)) := by
    have hipw0_m : Measurable (ipwResponse (1 / 2) 0) := measurable_const.mul measurable_id
    have hsh0_m : Measurable (fun e : ℝ ↦ e + H.armRegFun 0 x) := measurable_id.add_const _
    rw [Measure.map_apply hipw0_m measurableSet_Ici, hshift 0 x,
      Measure.map_apply hsh0_m (measurableSet_Ici.preimage hipw0_m)]
    have hpre : (fun e : ℝ ↦ e + H.armRegFun 0 x) ⁻¹'
        (ipwResponse (1 / 2) 0 ⁻¹' Set.Ici (0 : ℝ)) = Set.Iic (-H.armRegFun 0 x) := by
      ext e
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic,
        ipwResponse_zero (by norm_num : (0 : ℝ) < 1 / 2), h12]
      constructor
      · intro h
        have hle : (e + H.armRegFun 0 x) / (1 / 2) ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hdiv : ((e + H.armRegFun 0 x) / (1 / 2)) * (1 / 2) = e + H.armRegFun 0 x := by ring
        linarith
      · intro h
        have hle : e + H.armRegFun 0 x ≤ 0 := by linarith
        have hdiv : (e + H.armRegFun 0 x) / (1 / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle (by norm_num)
        linarith
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top Q_err _), ← Measure.real, cdf_eq_real]
  have hc1_nn : 0 ≤ cdf Q_err (H.armRegFun 1 x) := cdf_nonneg Q_err _
  have hc0_nn : 0 ≤ cdf Q_err (-H.armRegFun 0 x) := cdf_nonneg Q_err _
  have hval : ((ENNReal.ofReal (1 / 2) • (H.armCond 1 x).map (ipwResponse (1 / 2) 1) +
        ENNReal.ofReal (1 / 2) • (H.armCond 0 x).map (ipwResponse (1 / 2) 0)).real (Set.Ici 0)) =
      (1 / 2) * cdf Q_err (H.armRegFun 1 x) + (1 / 2) * cdf Q_err (-H.armRegFun 0 x) := by
    rw [Measure.real, add_apply, smul_apply, smul_apply, hp1, hp0,
      smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hc1_nn) (mul_nonneg (by norm_num) hc0_nn),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by norm_num) hc1_nn)
        (mul_nonneg (by norm_num) hc0_nn))]
  refine ⟨hval, ?_⟩
  rw [hval, hsym (-H.armRegFun 0 x), neg_neg]
  ring

/-- Forward inclusion `\mathcal{X}_0(\eta) \subseteq \mathcal{X}_{1/2}(\eta^*)` holds for every
continuous symmetric error CDF `F` without requiring strict monotonicity. -/
theorem superLevelSet_zero_hteFun_subset {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H)
    (hπ : ∀ x : Fin d → ℝ, H.propensity x = 1 / 2)
    (Q_err : Measure ℝ) [IsProbabilityMeasure Q_err]
    (hcont : Continuous (cdf Q_err))
    (hsym : ∀ t : ℝ, cdf Q_err t = 1 - cdf Q_err (-t))
    (hshift : ∀ (ℓ : Fin 2) (x : Fin d → ℝ),
      H.armCond ℓ x = Q_err.map (fun e ↦ e + H.armRegFun ℓ x)) :
    superLevelSet 0 H.hteFun ⊆ superLevelSet (1 / 2) (ipwNonnegIndicatorLaw H).regFun := by
  intro x hx
  rw [mem_superLevelSet_iff, HTELaw.hteFun_def] at hx
  rw [mem_superLevelSet_iff, (regFun_ipwNonnegIndicatorLaw_eq hH hπ Q_err hcont hsym hshift x).2]
  have hcdf_le : cdf Q_err (H.armRegFun 0 x) ≤ cdf Q_err (H.armRegFun 1 x) :=
    monotone_cdf Q_err (by linarith)
  linarith

private lemma cdf_bimodal_uniform_eq (t : ℝ) :
    let Q_err : Measure ℝ :=
      ENNReal.ofReal (1 / 2) • (volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) (-1)) +
        ENNReal.ofReal (1 / 2) • (volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)
    IsProbabilityMeasure Q_err ∧
      cdf Q_err t = (1 / 2) * max 0 (min 1 (t + 2)) + (1 / 2) * max 0 (min 1 (t - 1)) := by
  intro Q_err
  have hprob : IsProbabilityMeasure Q_err := ⟨by
    simp only [Q_err, add_apply, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, smul_eq_mul]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let _ := hprob
  refine ⟨hprob, ?_⟩
  have hI1 : Set.Iic t ∩ Set.Icc (-2) (-1) = Set.Icc (-2) (min t (-1)) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hI2 : Set.Iic t ∩ Set.Icc 1 2 = Set.Icc 1 (min t 2) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [cdf_eq_real, Measure.real, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    hI1, hI2, Real.volume_Icc, Real.volume_Icc, smul_eq_mul, smul_eq_mul]
  have hl : ENNReal.ofReal (min t (-1) - (-2)) = ENNReal.ofReal (max 0 (min 1 (t + 2))) := by
    rcases lt_or_ge (t + 2) 0 with h1 | h1
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith [min_le_left t (-1)]),
        max_eq_left ((min_le_right 1 (t + 2)).trans h1.le), ENNReal.ofReal_zero]
    · congr 1
      rcases le_total (t + 2) 1 with h2 | h2
      · rw [min_eq_left (by linarith), min_eq_right h2, max_eq_right h1]; ring
      · rw [min_eq_right (by linarith), min_eq_left h2, max_eq_right zero_le_one]; ring
  have hr : ENNReal.ofReal (min t 2 - 1) = ENNReal.ofReal (max 0 (min 1 (t - 1))) := by
    rcases lt_or_ge (t - 1) 0 with h1 | h1
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith [min_le_left t 2]),
        max_eq_left ((min_le_right 1 (t - 1)).trans h1.le), ENNReal.ofReal_zero]
    · congr 1
      rcases le_total (t - 1) 1 with h2 | h2
      · rw [min_eq_left (by linarith), min_eq_right h2, max_eq_right h1]
      · rw [min_eq_right (by linarith), min_eq_left h2, max_eq_right zero_le_one]; ring
  rw [hl, hr, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Counterexample to `\mathcal{X}_{1/2}(\eta^*) = \mathcal{X}_0(\eta)` when the continuous
symmetric error CDF `F` has a flat plateau at `1/2` around zero. -/
theorem not_superLevelSet_ipwNonnegIndicatorLaw_eq_of_flat_cdf :
    ∃ (H : HTELaw 1) (Q_err : Measure ℝ) (_ : IsProbabilityMeasure Q_err),
      IsValidHTELaw H ∧
      Monotone H.hteFun ∧
      (∀ x : Fin 1 → ℝ, H.propensity x = 1 / 2) ∧
      Continuous (cdf Q_err) ∧
      (∀ t : ℝ, cdf Q_err t = 1 - cdf Q_err (-t)) ∧
      (∀ (ℓ : Fin 2) (x : Fin 1 → ℝ),
        H.armCond ℓ x = Q_err.map (fun e ↦ e + H.armRegFun ℓ x)) ∧
      superLevelSet (1 / 2) (ipwNonnegIndicatorLaw H).regFun ≠ superLevelSet 0 H.hteFun := by
  let Q_err : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • (volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) (-1)) +
      ENNReal.ofReal (1 / 2) • (volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2)
  have hQ_prob : IsProbabilityMeasure Q_err := (cdf_bimodal_uniform_eq 0).1
  let _ := hQ_prob
  have hcdf_eq : cdf Q_err =
      fun t : ℝ ↦ (1 / 2) * max 0 (min 1 (t + 2)) + (1 / 2) * max 0 (min 1 (t - 1)) :=
    funext fun t ↦ (cdf_bimodal_uniform_eq t).2
  have hcont : Continuous (cdf Q_err) := by rw [hcdf_eq]; fun_prop
  have hsym : ∀ t : ℝ, cdf Q_err t = 1 - cdf Q_err (-t) := fun t ↦ by
    rw [hcdf_eq]
    dsimp only
    rcases le_total t (-2) with h1 | h1
    · rw [min_eq_right (by linarith : t + 2 ≤ 1), max_eq_left (by linarith),
        min_eq_right (by linarith : t - 1 ≤ 1), max_eq_left (by linarith),
        min_eq_left (by linarith : 1 ≤ -t + 2), max_eq_right zero_le_one,
        min_eq_left (by linarith : 1 ≤ -t - 1), max_eq_right zero_le_one]
      norm_num
    · rcases le_total t (-1) with h2 | h2
      · rw [min_eq_right (by linarith : t + 2 ≤ 1), max_eq_right (by linarith),
          min_eq_right (by linarith : t - 1 ≤ 1), max_eq_left (by linarith),
          min_eq_left (by linarith : 1 ≤ -t + 2), max_eq_right zero_le_one,
          min_eq_right (by linarith : -t - 1 ≤ 1), max_eq_right (by linarith)]
        ring
      · rcases le_total t 1 with h3 | h3
        · rw [min_eq_left (by linarith : 1 ≤ t + 2), max_eq_right zero_le_one,
            min_eq_right (by linarith : t - 1 ≤ 1), max_eq_left (by linarith),
            min_eq_left (by linarith : 1 ≤ -t + 2), max_eq_right zero_le_one,
            min_eq_right (by linarith : -t - 1 ≤ 1), max_eq_left (by linarith)]
          norm_num
        · rcases le_total t 2 with h4 | h4
          · rw [min_eq_left (by linarith : 1 ≤ t + 2), max_eq_right zero_le_one,
              min_eq_right (by linarith : t - 1 ≤ 1), max_eq_right (by linarith),
              min_eq_right (by linarith : -t + 2 ≤ 1), max_eq_right (by linarith),
              min_eq_right (by linarith : -t - 1 ≤ 1), max_eq_left (by linarith)]
            ring
          · rw [min_eq_left (by linarith : 1 ≤ t + 2), max_eq_right zero_le_one,
              min_eq_left (by linarith : 1 ≤ t - 1), max_eq_right zero_le_one,
              min_eq_right (by linarith : -t + 2 ≤ 1), max_eq_left (by linarith),
              min_eq_right (by linarith : -t - 1 ≤ 1), max_eq_left (by linarith)]
            norm_num
  have hQ_int : Integrable (id : ℝ → ℝ) Q_err := by
    have hsupp : ∀ᵐ e ∂Q_err, ‖e‖ ≤ 2 := by
      rw [ae_iff]
      dsimp [Q_err]
      rw [add_apply, smul_apply, smul_apply,
        Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
      have h1 : {a : ℝ | ¬|a| ≤ 2} ∩ Set.Icc (-2) (-1) = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hna, hlo, hhi⟩; exact hna (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h2 : {a : ℝ | ¬|a| ≤ 2} ∩ Set.Icc 1 2 = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hna, hlo, hhi⟩; exact hna (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [h1, h2]; simp
    exact Integrable.of_bound measurable_id.aestronglyMeasurable 2 hsupp
  have hQ_mean0 : ∫ e, e ∂Q_err = 0 := by
    have hmap_neg : Q_err.map Neg.neg = Q_err := by
      refine Measure.ext_of_Iic (Q_err.map Neg.neg) Q_err fun t ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← ENNReal.ofReal_toReal (measure_ne_top Q_err _),
        ← Measure.real, ← Measure.real,
        map_measureReal_apply measurable_neg measurableSet_Iic, ← cdf_eq_real]
      congr 1
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic t = Set.Ici (-t) := by ext e; simp
      rw [hpre, measureReal_Ici_of_continuous_cdf hcont (-t), hsym t]
    have hint_neg : ∫ e, e ∂Q_err = -(∫ e, e ∂Q_err) := by
      calc ∫ e, e ∂Q_err = ∫ e, e ∂(Q_err.map Neg.neg) := by rw [hmap_neg]
        _ = ∫ e, (-e) ∂Q_err :=
            integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
        _ = -(∫ e, e ∂Q_err) := integral_neg _
    linarith
  let mArm : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  let H : HTELaw 1 :=
    { marginal := Measure.dirac 0
      propensity := fun _ ↦ 1 / 2
      armCond := fun ℓ ↦ Kernel.const (Fin 1 → ℝ) (Q_err.map (fun e ↦ e + mArm ℓ)) }
  have hH_valid : IsValidHTELaw H := by
    refine ⟨inferInstance, measurable_const,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ inferInstance, fun ℓ _ ↦ ?_⟩
    dsimp [H]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_id.add_const _).aemeasurable).mpr
      (hQ_int.add (integrable_const (mArm ℓ)))
  have harm_eq : ∀ (ℓ : Fin 2) (x : Fin 1 → ℝ), H.armRegFun ℓ x = mArm ℓ := fun ℓ x ↦ by
    have hadd_m : Measurable (fun e : ℝ ↦ e + mArm ℓ) := measurable_id.add_const (mArm ℓ)
    rw [HTELaw.armRegFun]
    dsimp [H]
    change ∫ y, id y ∂(Q_err.map (fun e ↦ e + mArm ℓ)) = mArm ℓ
    rw [integral_map hadd_m.aemeasurable measurable_id.aestronglyMeasurable]
    change ∫ e, id e + mArm ℓ ∂Q_err = mArm ℓ
    rw [integral_add hQ_int (integrable_const _)]
    change (∫ e, e ∂Q_err) + ∫ _e, mArm ℓ ∂Q_err = mArm ℓ
    rw [hQ_mean0, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hhte_eq : ∀ x : Fin 1 → ℝ, H.hteFun x = -1 := fun x ↦ by
    rw [HTELaw.hteFun_def, harm_eq 1 x, harm_eq 0 x]
    norm_num [mArm]
  have hshift : ∀ (ℓ : Fin 2) (x : Fin 1 → ℝ),
      H.armCond ℓ x = Q_err.map (fun e ↦ e + H.armRegFun ℓ x) := fun ℓ x ↦ by
    rw [harm_eq ℓ x]; rfl
  refine ⟨H, Q_err, hQ_prob, hH_valid, fun a b _ ↦ by simp [hhte_eq], fun _ ↦ rfl,
    hcont, hsym, hshift, fun heq_set ↦ ?_⟩
  have hx0_in : (0 : Fin 1 → ℝ) ∈ superLevelSet (1 / 2) (ipwNonnegIndicatorLaw H).regFun := by
    rw [mem_superLevelSet_iff,
      (regFun_ipwNonnegIndicatorLaw_eq hH_valid (fun _ ↦ rfl) Q_err hcont hsym hshift 0).2,
      harm_eq 1 0, harm_eq 0 0, hcdf_eq]
    norm_num [mArm]
  rw [heq_set, mem_superLevelSet_iff, hhte_eq 0] at hx0_in
  norm_num at hx0_in

/-- Repaired conditional treatment ranking equivalence: when the continuous symmetric error CDF
`F = cdf Q_err` is strictly increasing (`StrictMono (cdf Q_err)`),
`\mathcal{X}_{1/2}(\eta^*) = \mathcal{X}_0(\eta)`. -/
theorem superLevelSet_ipwNonnegIndicatorLaw_eq {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H)
    (hπ : ∀ x : Fin d → ℝ, H.propensity x = 1 / 2)
    (Q_err : Measure ℝ) [IsProbabilityMeasure Q_err]
    (hcont : Continuous (cdf Q_err))
    (hsym : ∀ t : ℝ, cdf Q_err t = 1 - cdf Q_err (-t))
    (hstrict : StrictMono (cdf Q_err))
    (hshift : ∀ (ℓ : Fin 2) (x : Fin d → ℝ),
      H.armCond ℓ x = Q_err.map (fun e ↦ e + H.armRegFun ℓ x)) :
    superLevelSet (1 / 2) (ipwNonnegIndicatorLaw H).regFun = superLevelSet 0 H.hteFun := by
  ext x
  rw [mem_superLevelSet_iff, mem_superLevelSet_iff,
    (regFun_ipwNonnegIndicatorLaw_eq hH hπ Q_err hcont hsym hshift x).2, HTELaw.hteFun_def]
  constructor
  · intro h
    have hcdf : cdf Q_err (H.armRegFun 0 x) ≤ cdf Q_err (H.armRegFun 1 x) := by linarith
    have hle := hstrict.le_iff_le.mp hcdf
    linarith
  · intro h
    have hcdf : cdf Q_err (H.armRegFun 0 x) ≤ cdf Q_err (H.armRegFun 1 x) :=
      hstrict.monotone (by linarith)
    linarith

/-- Under `StrictMono (cdf Q_err)` and an upper target set `\mathcal{X}_0(\eta)` (in particular
whenever `\eta` is monotone), `ipwNonnegIndicatorLaw H` belongs to `classBddUpp d (1 / 2)`, so
both `issCheckSelectionSet (1 / 2)` and `issSelectionSet (1 / 2) (1 / 2)` control Type I error with
respect to `\mathcal{X}_0(\eta)`. -/
theorem ipwNonnegIndicatorLaw_mem_classBddUpp {d : ℕ} {H : HTELaw d} (hH : IsValidHTELaw H)
    (hπ : ∀ x : Fin d → ℝ, H.propensity x = 1 / 2)
    (Q_err : Measure ℝ) [IsProbabilityMeasure Q_err]
    (hcont : Continuous (cdf Q_err))
    (hsym : ∀ t : ℝ, cdf Q_err t = 1 - cdf Q_err (-t))
    (hstrict : StrictMono (cdf Q_err))
    (hshift : ∀ (ℓ : Fin 2) (x : Fin d → ℝ),
      H.armCond ℓ x = Q_err.map (fun e ↦ e + H.armRegFun ℓ x))
    (hupp : IsUpperSet (superLevelSet 0 H.hteFun)) :
    ipwNonnegIndicatorLaw H ∈ classBddUpp d (1 / 2) := by
  have hP := isJointProbLaw_ipwLaw hH
  let _ := ((isJointProbLaw_def (ipwLaw H)).mp hP).2
  have hg_m : Measurable ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ici
  refine mem_classBddUpp_iff.mpr ⟨isJointProbLaw_ipwNonnegIndicatorLaw hH, ?_, fun x ↦ ?_⟩
  · rw [superLevelSet_ipwNonnegIndicatorLaw_eq hH hπ Q_err hcont hsym hstrict hshift]
    exact hupp
  · dsimp [ipwNonnegIndicatorLaw]
    have hIcc_m : MeasurableSet {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc
    rw [Kernel.map_apply _ hg_m x, ae_map_iff hg_m.aemeasurable hIcc_m]
    exact Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hy, Pi.one_apply]; exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩

/-- Specialization of conditional treatment ranking to homoscedastic Gaussian errors with unknown
positive variance `σ^2 > 0`. -/
theorem superLevelSet_ipwNonnegIndicatorLaw_eq_of_gaussian {d : ℕ} {H : HTELaw d}
    (hH : IsValidHTELaw H) (hπ : ∀ x : Fin d → ℝ, H.propensity x = 1 / 2)
    {σ : ℝ} (hσ : 0 < σ)
    (hgauss : ∀ (ℓ : Fin 2) (x : Fin d → ℝ),
      H.armCond ℓ x = gaussianReal (H.armRegFun ℓ x) ⟨σ ^ 2, sq_nonneg σ⟩) :
    superLevelSet (1 / 2) (ipwNonnegIndicatorLaw H).regFun = superLevelSet 0 H.hteFun := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    exact (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h0)
  have hcont : Continuous (cdf (gaussianReal 0 v)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv_ne t).continuousAt
  have hsym : ∀ t : ℝ, cdf (gaussianReal 0 v) t = 1 - cdf (gaussianReal 0 v) (-t) := fun t ↦ by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne t,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne (-t),
      sub_zero, sub_zero, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have hstrict : StrictMono (cdf (gaussianReal 0 v)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv_ne
  have hshift : ∀ (ℓ : Fin 2) (x : Fin d → ℝ),
      H.armCond ℓ x = (gaussianReal 0 v).map (fun e ↦ e + H.armRegFun ℓ x) := fun ℓ x ↦ by
    rw [hgauss ℓ x, gaussianReal_map_add_const, zero_add]
  exact superLevelSet_ipwNonnegIndicatorLaw_eq hH hπ (gaussianReal 0 v) hcont hsym hstrict hshift

/-! ### Section 4: Regularity Class Monotonicity & Simulation Exponent (Section 5) -/

/-- Monotonicity of `\mathcal{P}_{\mathrm{Reg}, d}(\tau, \gamma, \lambda, \theta)` in the growth
exponent and constant: for `0 < γ ≤ γ'` and `0 < lam' ≤ lam`,
`classReg d τ γ lam θ ⊆ classReg d τ γ' lam' θ`. -/
theorem classReg_subset_classReg {d : ℕ} {τ γ γ' lam lam' θ : ℝ}
    (hγ : γ ≤ γ') (hlam'_pos : 0 < lam') (hlam : lam' ≤ lam) :
    classReg d τ γ lam θ ⊆ classReg d τ γ' lam' θ := by
  intro P hP
  obtain ⟨hprob, hvol, hinc⟩ := mem_classReg_iff.mp hP
  refine mem_classReg_iff.mpr ⟨hprob, hvol, fun x hx r hr ↦ ?_⟩
  obtain ⟨z, hzr, hz_sup⟩ := hinc x hx r hr
  refine ⟨z, hzr, ?_⟩
  rw [mem_superLevelSet_iff] at hz_sup ⊢
  have hrpow : r ^ γ' ≤ r ^ γ := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hγ
  have hmul : lam' * r ^ γ' ≤ lam * r ^ γ :=
    mul_le_mul hlam hrpow (Real.rpow_nonneg hr.1.le _) (hlam'_pos.le.trans hlam)
  linarith

/-- Infimal margin-growth exponent
`\gamma(P) := \inf \{\gamma > 0 : P \in \bigcup_{\lambda > 0} \mathcal{P}_{\mathrm{Reg}, d}(\tau,
\gamma, \lambda, \theta)\}` of a covariate-response distribution `P`. -/
def regExponent {d : ℕ} (τ θ : ℝ) (P : CovariateResponseLaw d) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ ∃ lam > 0, P ∈ classReg d τ γ lam θ}

lemma regExponent_def {d : ℕ} (τ θ : ℝ) (P : CovariateResponseLaw d) :
    regExponent τ θ P = sInf {γ : ℝ | 0 < γ ∧ ∃ lam > 0, P ∈ classReg d τ γ lam θ} := by rfl

end

end Papers.arxiv_2305_04852
