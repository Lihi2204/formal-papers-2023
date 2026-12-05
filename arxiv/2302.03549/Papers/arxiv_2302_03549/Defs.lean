module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v1), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# System Model and Information Bottleneck Formulation for Binary Gaussian Mixtures

This module formalizes the BPSK-modulated symmetric Bernoulli source over an additive white
Gaussian noise (AWGN) channel, the induced scalar symmetric Gaussian mixture observation model, the
log-loss remote source coding reduction, the measure-theoretic information bottleneck (IB)
optimization problem, and the symmetric binary classification error functional from Section II and
Section V of `arXiv:2302.03549v1`.

## Main declarations

* `Papers.arxiv_2302_03549.bipolarSign`, `Papers.arxiv_2302_03549.bipolarSourceMeasure`:
  bipolar embedding `Bool → {-1, +1} ⊂ ℝ` and the symmetric Bernoulli distribution on `{-1, +1}`.
* `Papers.arxiv_2302_03549.awgnBpskKernel`, `Papers.arxiv_2302_03549.bpskAwgnJoint`,
  `Papers.arxiv_2302_03549.gmmMeasure`, `Papers.arxiv_2302_03549.gmmDensity`,
  `Papers.arxiv_2302_03549.gmmCDF`: the conditional Gaussian channel $X \mid Y \sim
  \mathcal{N}(\beta Y, 1)$, joint $(Y, X)$ distribution, marginal Gaussian mixture law, Lebesgue
  density, and cumulative distribution function in terms of `ProbabilityTheory.gaussianQ`.
* `Papers.arxiv_2302_03549.mutualInfo_uniformBoolMeasure_compProd_le_log_two`,
  `Papers.arxiv_2302_03549.mutualInfoYX`: finiteness and $\ln 2$ upper bound for mutual
  information out of a symmetric binary source, and the source-observation mutual information
  $I(Y; X)$.
* `Papers.arxiv_2302_03549.ibComplexity`, `Papers.arxiv_2302_03549.ibRelevance`,
  `Papers.arxiv_2302_03549.condEntropyReal_bpsk_eq_log_two_sub_ibRelevance`,
  `Papers.arxiv_2302_03549.ibAchievableSet`, `Papers.arxiv_2302_03549.ibOptimalRate`:
  complexity $I(X; T)$, relevance $I(Y; T)$, the log-loss distortion identity
  $H(Y \mid T) = \ln 2 - I(Y; T)$, and the optimal information bottleneck curve $I^\star(Y; T)$
  under constraint $I(X; T) \le R$.
* `Papers.arxiv_2302_03549.misclassProb`,
  `Papers.arxiv_2302_03549.misclassProb_eq_half_add_half`: symmetric misclassification rate
  $\mathbb{P}(Y \ne \widehat{Y})$ and its balanced conditional-error decomposition.

## Source correspondence

* Section II-A, Eq. (1) (`paper_v7.tex:251-288`):
  `bipolarSign`, `awgnBpskKernel`, `bpskAwgnJoint`, `gmmMeasure`, `gmmDensity`, `gmmCDF`.
* Section II-A, Eqs. (5) and (7) (`paper_v7.tex:284-330`): `ibComplexity`, `ibRelevance`,
  `condEntropyReal_bpsk_eq_log_two_sub_ibRelevance`, `ibAchievableSet`, `ibOptimalRate`.
* Section V (`paper_v7.tex:725-736`): `misclassProb`,
  `misclassProb_eq_half_add_half`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_03549

/-! ### Bipolar source and BPSK-AWGN Gaussian mixture observation model -/

/-- Bipolar BPSK mapping sending `false` to `-1` and `true` to `+1`. -/
def bipolarSign (b : Bool) : ℝ :=
  if b then 1 else -1

lemma bipolarSign_def (b : Bool) : bipolarSign b = if b then 1 else -1 := by
  rfl

@[simp]
theorem bipolarSign_true : bipolarSign true = 1 := by
  rfl

@[simp]
theorem bipolarSign_false : bipolarSign false = -1 := by
  rfl

@[simp]
theorem abs_bipolarSign (b : Bool) : |bipolarSign b| = 1 := by
  cases b <;> simp [bipolarSign]

@[simp]
theorem sq_bipolarSign (b : Bool) : bipolarSign b ^ 2 = 1 := by
  cases b <;> simp [bipolarSign]

theorem bipolarSign_not (b : Bool) : bipolarSign (!b) = -bipolarSign b := by
  cases b <;> simp [bipolarSign]

theorem bipolarSign_injective : Function.Injective bipolarSign := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [bipolarSign] at h ⊢
  all_goals norm_num at h

@[fun_prop]
theorem measurable_bipolarSign : Measurable bipolarSign :=
  measurable_of_countable _

/-- The symmetric Bernoulli source law on `ℝ` supported equally on `{-1, +1}`. -/
noncomputable def bipolarSourceMeasure : Measure ℝ :=
  uniformBoolMeasure.map bipolarSign

lemma bipolarSourceMeasure_def : bipolarSourceMeasure = uniformBoolMeasure.map bipolarSign := by
  rfl

instance instIsProbabilityMeasureBipolarSourceMeasure :
    IsProbabilityMeasure bipolarSourceMeasure :=
  ⟨by rw [bipolarSourceMeasure_def, Measure.map_apply measurable_bipolarSign MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

theorem bipolarSourceMeasure_eq_smul_dirac :
    bipolarSourceMeasure =
      (2⁻¹ : ℝ≥0) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0) • Measure.dirac (1 : ℝ) := by
  ext s hs
  rw [bipolarSourceMeasure_def, Measure.map_apply measurable_bipolarSign hs,
    uniformBoolMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurable_bipolarSign hs),
    Measure.dirac_apply' _ (measurable_bipolarSign hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases h1 : (-1 : ℝ) ∈ s <;> by_cases h2 : (1 : ℝ) ∈ s <;> simp [Set.indicator, h1, h2]

/-- The BPSK-AWGN transition kernel $Y \mapsto \mathcal{N}(\beta \cdot \mathrm{bipolarSign}(Y), 1)$
corresponding to $X = \beta Y + \epsilon$ with $\epsilon \sim \mathcal{N}(0, 1)$. -/
noncomputable def awgnBpskKernel (β : ℝ) : Kernel Bool ℝ where
  toFun b := gaussianReal (β * bipolarSign b) 1
  measurable' := measurable_of_countable _

lemma awgnBpskKernel_def (β : ℝ) (b : Bool) :
    awgnBpskKernel β b = gaussianReal (β * bipolarSign b) 1 := by
  rfl

@[simp]
theorem awgnBpskKernel_apply (β : ℝ) (b : Bool) :
    awgnBpskKernel β b = gaussianReal (β * bipolarSign b) 1 := by
  rfl

theorem awgnBpskKernel_true (β : ℝ) : awgnBpskKernel β true = gaussianReal β 1 := by
  simp [awgnBpskKernel]

theorem awgnBpskKernel_false (β : ℝ) : awgnBpskKernel β false = gaussianReal (-β) 1 := by
  simp [awgnBpskKernel]

instance instIsMarkovKernelAwgnBpskKernel (β : ℝ) : IsMarkovKernel (awgnBpskKernel β) :=
  ⟨fun b ↦ by rw [awgnBpskKernel_apply]; infer_instance⟩

/-- Joint distribution of the symmetric binary source $Y \in \mathrm{Bool}$ and scalar Gaussian
mixture observation $X \in \mathbb{R}$. -/
noncomputable def bpskAwgnJoint (β : ℝ) : Measure (Bool × ℝ) :=
  uniformBoolMeasure ⊗ₘ awgnBpskKernel β

lemma bpskAwgnJoint_def (β : ℝ) : bpskAwgnJoint β = uniformBoolMeasure ⊗ₘ awgnBpskKernel β := by
  rfl

instance instIsProbabilityMeasureBpskAwgnJoint (β : ℝ) :
    IsProbabilityMeasure (bpskAwgnJoint β) := by
  rw [bpskAwgnJoint_def]
  infer_instance

@[simp]
theorem fst_bpskAwgnJoint (β : ℝ) : (bpskAwgnJoint β).fst = uniformBoolMeasure := by
  rw [bpskAwgnJoint_def, Measure.fst_compProd]

/-- Marginal distribution of the scalar symmetric Gaussian mixture observation
$X = \beta Y + \epsilon$, equal to $\frac{1}{2}\mathcal{N}(-\beta, 1) +
\frac{1}{2}\mathcal{N}(\beta, 1)$. -/
noncomputable def gmmMeasure (β : ℝ) : Measure ℝ :=
  awgnBpskKernel β ∘ₘ uniformBoolMeasure

lemma gmmMeasure_def (β : ℝ) : gmmMeasure β = awgnBpskKernel β ∘ₘ uniformBoolMeasure := by
  rfl

@[simp]
theorem snd_bpskAwgnJoint (β : ℝ) : (bpskAwgnJoint β).snd = gmmMeasure β := by
  rw [bpskAwgnJoint_def, gmmMeasure_def, Measure.snd_compProd]

instance instIsProbabilityMeasureGmmMeasure (β : ℝ) : IsProbabilityMeasure (gmmMeasure β) := by
  rw [gmmMeasure_def]
  infer_instance

theorem gmmMeasure_eq_smul_add (β : ℝ) :
    gmmMeasure β =
      (2⁻¹ : ℝ≥0) • gaussianReal (-β) 1 + (2⁻¹ : ℝ≥0) • gaussianReal β 1 := by
  ext s hs
  rw [gmmMeasure_def, Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    uniformBoolMeasure_def]
  simp [lintegral_dirac]

@[simp]
theorem gmmMeasure_zero : gmmMeasure 0 = gaussianReal 0 1 := by
  ext s _
  rw [gmmMeasure_eq_smul_add, add_apply, smul_apply, smul_apply, neg_zero, ← add_smul]
  norm_num

theorem gmmMeasure_neg (β : ℝ) : gmmMeasure (-β) = gmmMeasure β := by
  rw [gmmMeasure_eq_smul_add, gmmMeasure_eq_smul_add, neg_neg, add_comm]

theorem gmmMeasure_one : gmmMeasure 1 = symmetricGaussianMixture := by
  rw [gmmMeasure_eq_smul_add, symmetricGaussianMixture_def]

/-- Lebesgue probability density function of the symmetric Gaussian mixture $X \sim
\frac{1}{2}\mathcal{N}(-\beta, 1) + \frac{1}{2}\mathcal{N}(\beta, 1)$. -/
noncomputable def gmmDensity (β x : ℝ) : ℝ :=
  (gaussianPDFReal (-β) 1 x + gaussianPDFReal β 1 x) / 2

lemma gmmDensity_def (β x : ℝ) :
    gmmDensity β x = (gaussianPDFReal (-β) 1 x + gaussianPDFReal β 1 x) / 2 := by
  rfl

theorem gmmDensity_pos (β x : ℝ) : 0 < gmmDensity β x := by
  rw [gmmDensity_def]
  have h1 : 0 < gaussianPDFReal (-β) 1 x := gaussianPDFReal_pos (-β) 1 x (by norm_num)
  have h2 : 0 < gaussianPDFReal β 1 x := gaussianPDFReal_pos β 1 x (by norm_num)
  linarith

theorem gmmDensity_nonneg (β x : ℝ) : 0 ≤ gmmDensity β x :=
  (gmmDensity_pos β x).le

theorem gmmDensity_even (β x : ℝ) : gmmDensity β (-x) = gmmDensity β x := by
  rw [gmmDensity_def, gmmDensity_def, TauCeti.Probability.gaussianPDFReal_neg,
    TauCeti.Probability.gaussianPDFReal_neg, neg_neg, add_comm]

theorem gmmDensity_eq_exp_mul_cosh (β x : ℝ) :
    gmmDensity β x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 + β ^ 2) / 2) * Real.cosh (β * x) := by
  rw [gmmDensity_def, gaussianPDFReal, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_neg_eq_add, Real.cosh_eq]
  have he1 : -(x + β) ^ 2 / 2 = -(x ^ 2 + β ^ 2) / 2 + (-(β * x)) := by ring
  have he2 : -(x - β) ^ 2 / 2 = -(x ^ 2 + β ^ 2) / 2 + β * x := by ring
  rw [he1, he2, Real.exp_add, Real.exp_add]
  ring

@[fun_prop]
theorem continuous_gmmDensity (β : ℝ) : Continuous (gmmDensity β) := by
  unfold gmmDensity
  fun_prop

theorem gmmMeasure_eq_withDensity (β : ℝ) :
    gmmMeasure β = volume.withDensity (fun x ↦ ENNReal.ofReal (gmmDensity β x)) := by
  have hm1 : Measurable (gaussianPDF (-β) 1) := measurable_gaussianPDF (-β) 1
  have hm2 : Measurable (gaussianPDF β 1) := measurable_gaussianPDF β 1
  have hm3 : Measurable (fun x ↦ ENNReal.ofReal (gmmDensity β x)) :=
    (continuous_gmmDensity β).measurable.ennreal_ofReal
  rw [gmmMeasure_eq_smul_add, gaussianReal_of_var_ne_zero (-β) (by norm_num),
    gaussianReal_of_var_ne_zero β (by norm_num)]
  ext s hs
  rw [add_apply, smul_apply, smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs]
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2,
    ← lintegral_add_left (hm1.const_mul _)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : 0 ≤ gaussianPDFReal (-β) 1 x := gaussianPDFReal_nonneg (-β) 1 x
  have h2 : 0 ≤ gaussianPDFReal β 1 x := gaussianPDFReal_nonneg β 1 x
  simp only [gaussianPDF, gmmDensity_def, div_eq_mul_inv]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add h1 h2]
  have hhalf : ENNReal.ofReal (2 : ℝ)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_two, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  rw [hhalf]
  ring

theorem integral_gmmMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂gmmMeasure β = ∫ x, gmmDensity β x • f x := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (gmmDensity β x)) :=
    (continuous_gmmDensity β).measurable.ennreal_ofReal
  rw [gmmMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gmmDensity_nonneg β x)]

/-- Cumulative distribution function $F_\beta(x) = \mathbb{P}(X \le x)$ of the scalar Gaussian
mixture observation $X$. -/
noncomputable def gmmCDF (β x : ℝ) : ℝ :=
  (gmmMeasure β).real (Set.Iic x)

lemma gmmCDF_def (β x : ℝ) : gmmCDF β x = (gmmMeasure β).real (Set.Iic x) := by
  rfl

private lemma gaussianReal_real_Ioi (m x : ℝ) :
    (gaussianReal m 1).real (Set.Ioi x) = gaussianQ (x - m) := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun u ↦ u + m) := by
    simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) m).symm
  rw [hmap, map_measureReal_apply (by measurability) measurableSet_Ioi]
  have hpre : (fun u : ℝ ↦ u + m) ⁻¹' Set.Ioi x = Set.Ioi (x - m) := by
    ext u; simp [sub_lt_iff_lt_add]
  rw [hpre, gaussianQ_eq_measureReal_Ioi]

private lemma gaussianReal_real_Iic (m x : ℝ) :
    (gaussianReal m 1).real (Set.Iic x) = 1 - gaussianQ (x - m) := by
  rw [measureReal_def, ← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, gaussianReal_real_Ioi]

theorem gmmCDF_eq_one_sub_gaussianQ (β x : ℝ) :
    gmmCDF β x = 1 - (gaussianQ (x - β) + gaussianQ (x + β)) / 2 := by
  rw [gmmCDF_def, measureReal_def, gmmMeasure_eq_smul_add, add_apply, smul_apply, smul_apply]
  have hfin1 : (2⁻¹ : ℝ≥0) • gaussianReal (-β) 1 (Set.Iic x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hfin2 : (2⁻¹ : ℝ≥0) • gaussianReal β 1 (Set.Iic x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_smul, ENNReal.toReal_smul]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_two,
    ← measureReal_def, gaussianReal_real_Iic, sub_neg_eq_add]
  ring

theorem gmmMeasure_real_Ioc (β a b : ℝ) (hab : a ≤ b) :
    (gmmMeasure β).real (Set.Ioc a b) =
      (gaussianQ (a - β) - gaussianQ (b - β)) / 2 +
        (gaussianQ (a + β) - gaussianQ (b + β)) / 2 := by
  have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
  have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
    ext x
    simp [Set.mem_Ioc]
  rw [← hdiff, measureReal_sdiff hsub measurableSet_Iic, ← gmmCDF_def, ← gmmCDF_def,
    gmmCDF_eq_one_sub_gaussianQ, gmmCDF_eq_one_sub_gaussianQ]
  ring

theorem gmmMeasure_real_Icc_eq_Ioc (β a b : ℝ) :
    (gmmMeasure β).real (Set.Icc a b) = (gmmMeasure β).real (Set.Ioc a b) := by
  by_cases hab : a ≤ b
  · have hunion : Set.Icc a b = {a} ∪ Set.Ioc a b := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hax, hxb⟩
        rcases eq_or_lt_of_le hax with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hxb⟩
      · rintro (rfl | ⟨hlt, hxb⟩)
        · exact ⟨le_rfl, hab⟩
        · exact ⟨hlt.le, hxb⟩
    have hsing : gmmMeasure β {a} = 0 := by
      rw [gmmMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton a)]
      simp
    rw [hunion, measureReal_union (by simp) measurableSet_Ioc]
    simp [measureReal_def, hsing]
  · rw [Set.Icc_eq_empty hab, Set.Ioc_eq_empty (fun h : a < b ↦ hab h.le)]

/-! ### Mutual information bounds for symmetric binary sources -/

/-- Each conditional output of a Markov kernel from a symmetric binary source has KL divergence at
most $\ln 2$ relative to the induced marginal output measure. -/
theorem klDiv_apply_comp_uniformBoolMeasure_le_log_two {α : Type*} [MeasurableSpace α]
    (η : Kernel Bool α) [IsMarkovKernel η] (b : Bool) :
    klDiv (η b) (η ∘ₘ uniformBoolMeasure) ≤ ENNReal.ofReal (Real.log 2) := by
  have h1 : η b = η ∘ₘ Measure.dirac b := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.measurable η).aemeasurable, lintegral_dirac]
  rw [h1, ← klDiv_dirac_uniformBoolMeasure b]
  exact klDiv_comp_right_le (Measure.dirac b) uniformBoolMeasure η

/-- Mutual information $I(Y; T)$ out of a symmetric binary source $Y \sim \mathrm{Bern}(1/2)$ across
any Markov kernel is bounded above by $\ln 2$. -/
theorem mutualInfo_uniformBoolMeasure_compProd_le_log_two {α : Type*} [MeasurableSpace α]
    (η : Kernel Bool α) [IsMarkovKernel η] :
    mutualInfo (uniformBoolMeasure ⊗ₘ η) ≤ ENNReal.ofReal (Real.log 2) := by
  rw [← channelMutualInfo_def]
  exact channelMutualInfo_le_of_ae_klDiv_le
    (Filter.Eventually.of_forall (klDiv_apply_comp_uniformBoolMeasure_le_log_two η))

/-- Mutual information $I(Y; T)$ out of a symmetric binary source is always finite. -/
theorem mutualInfo_uniformBoolMeasure_compProd_ne_top {α : Type*} [MeasurableSpace α]
    (η : Kernel Bool α) [IsMarkovKernel η] :
    mutualInfo (uniformBoolMeasure ⊗ₘ η) ≠ ∞ :=
  ((mutualInfo_uniformBoolMeasure_compProd_le_log_two η).trans_lt ENNReal.ofReal_lt_top).ne

/-- Real-valued mutual information $I(Y; X)$ (in nats) between the symmetric Bernoulli source $Y$
and the BPSK-AWGN observation $X = \beta Y + \epsilon$. -/
noncomputable def mutualInfoYX (β : ℝ) : ℝ :=
  (mutualInfo (bpskAwgnJoint β)).toReal

lemma mutualInfoYX_def (β : ℝ) : mutualInfoYX β = (mutualInfo (bpskAwgnJoint β)).toReal := by
  rfl

theorem ofReal_mutualInfoYX (β : ℝ) :
    ENNReal.ofReal (mutualInfoYX β) = mutualInfo (bpskAwgnJoint β) :=
  ENNReal.ofReal_toReal (mutualInfo_uniformBoolMeasure_compProd_ne_top (awgnBpskKernel β))

theorem mutualInfoYX_nonneg (β : ℝ) : 0 ≤ mutualInfoYX β :=
  ENNReal.toReal_nonneg

theorem mutualInfoYX_le_log_two (β : ℝ) : mutualInfoYX β ≤ Real.log 2 := by
  rw [mutualInfoYX_def, bpskAwgnJoint_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num))
    (mutualInfo_uniformBoolMeasure_compProd_le_log_two (awgnBpskKernel β))

@[simp]
theorem mutualInfoYX_zero : mutualInfoYX 0 = 0 := by
  have hconst : awgnBpskKernel 0 = Kernel.const Bool (gaussianReal 0 1) := by
    ext b s hs
    simp [awgnBpskKernel]
  rw [mutualInfoYX_def, bpskAwgnJoint_def, hconst, ← channelMutualInfo_def,
    channelMutualInfo_const]
  simp

/-! ### Information bottleneck functionals, log-loss reduction, and optimal rate -/

/-- Compression complexity $I(X; T) \in [0, \infty]$ of a Markov representation channel
$\kappa : \mathbb{R} \leadsto \alpha$ applied to the Gaussian mixture observation $X$. -/
noncomputable def ibComplexity {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α) : ℝ≥0∞ :=
  mutualInfo (gmmMeasure β ⊗ₘ κ)

lemma ibComplexity_def {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α) :
    ibComplexity β κ = mutualInfo (gmmMeasure β ⊗ₘ κ) := by
  rfl

/-- Prediction relevance $I(Y; T) \in \mathbb{R}$ (in nats) of a Markov representation channel
$\kappa : \mathbb{R} \leadsto \alpha$ under the Markov chain $Y \to X \to T$. -/
noncomputable def ibRelevance {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α) : ℝ :=
  (mutualInfo (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β))).toReal

lemma ibRelevance_def {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α) :
    ibRelevance β κ = (mutualInfo (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β))).toReal := by
  rfl

theorem ofReal_ibRelevance {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α)
    [IsMarkovKernel κ] :
    ENNReal.ofReal (ibRelevance β κ) =
      mutualInfo (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)) :=
  ENNReal.ofReal_toReal (mutualInfo_uniformBoolMeasure_compProd_ne_top (κ ∘ₖ awgnBpskKernel β))

theorem ibRelevance_nonneg {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α) :
    0 ≤ ibRelevance β κ :=
  ENNReal.toReal_nonneg

@[simp]
theorem ibComplexity_const {α : Type*} [MeasurableSpace α] (β : ℝ) (ν : Measure α)
    [IsProbabilityMeasure ν] :
    ibComplexity β (Kernel.const ℝ ν) = 0 := by
  rw [ibComplexity_def, ← channelMutualInfo_def, channelMutualInfo_const]

@[simp]
theorem ibRelevance_const {α : Type*} [MeasurableSpace α] (β : ℝ) (ν : Measure α)
    [IsProbabilityMeasure ν] :
    ibRelevance β (Kernel.const ℝ ν) = 0 := by
  have hcomp : Kernel.const ℝ ν ∘ₖ awgnBpskKernel β = Kernel.const Bool ν := by
    ext b s hs
    rw [Kernel.comp_apply' _ _ _ hs]
    simp
  rw [ibRelevance_def, hcomp, ← channelMutualInfo_def, channelMutualInfo_const]
  simp

/-- Data processing inequality along the Markov chain $Y \to X \to T$: for any Markov channel
$\kappa$, the relevance $I(Y; T)$ never exceeds $I(Y; X)$. -/
theorem ibRelevance_le_mutualInfoYX {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α)
    [IsMarkovKernel κ] :
    ibRelevance β κ ≤ mutualInfoYX β := by
  rw [ibRelevance_def, mutualInfoYX_def, bpskAwgnJoint_def]
  refine ENNReal.toReal_mono (mutualInfo_uniformBoolMeasure_compProd_ne_top (awgnBpskKernel β)) ?_
  rw [← channelMutualInfo_def, ← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv,
    channelMutualInfo_eq_lintegral_klDiv]
  refine lintegral_mono fun b ↦ ?_
  rw [Kernel.comp_apply, ← Measure.comp_assoc]
  exact klDiv_comp_right_le (awgnBpskKernel β b) (awgnBpskKernel β ∘ₘ uniformBoolMeasure) κ

theorem ibRelevance_le_log_two {α : Type*} [MeasurableSpace α] (β : ℝ) (κ : Kernel ℝ α)
    [IsMarkovKernel κ] :
    ibRelevance β κ ≤ Real.log 2 :=
  (ibRelevance_le_mutualInfoYX β κ).trans (mutualInfoYX_le_log_two β)

/-- When $\kappa$ factors through a measurable preprocessing map $f : \mathbb{R} \to \alpha$ as
$\kappa = \eta.\mathrm{comap}\ f\ hf$, compression complexity satisfies
$I(X; T) \le I(f(X); T)$ (in fact equality). -/
theorem ibComplexity_comap_eq {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated ℝ γ]
    [MeasurableSpace.CountableOrCountablyGenerated α γ]
    (β : ℝ) {f : ℝ → α} (hf : Measurable f) (η : Kernel α γ) [IsMarkovKernel η] :
    ibComplexity β (η.comap f hf) = mutualInfo (((gmmMeasure β).map f) ⊗ₘ η) := by
  have : IsProbabilityMeasure ((gmmMeasure β).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcomp : η.comap f hf ∘ₘ gmmMeasure β = η ∘ₘ (gmmMeasure β).map f := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      lintegral_map (Kernel.measurable_coe η hs) hf]
    rfl
  rw [ibComplexity_def, ← channelMutualInfo_def, ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv]
  have hm : Measurable (fun a : α ↦ klDiv (η a) (η ∘ₘ (gmmMeasure β).map f)) :=
    Kernel.measurable_klDiv η (Kernel.const α (η ∘ₘ (gmmMeasure β).map f))
  rw [lintegral_map hm hf]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comap_apply, hcomp]

private lemma compProd_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {e : β → γ} (he : Measurable e) :
    μ ⊗ₘ κ.map e = (μ ⊗ₘ κ).map (Prod.map id e) := by
  have : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ he
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply (hs.prod ht),
    Measure.map_apply (measurable_id.prodMap he) (hs.prod ht)]
  have hpre : Prod.map id e ⁻¹' (s ×ˢ t) = s ×ˢ (e ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.compProd_apply (hs.prod (he ht))]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ s
  · have hp1 : Prod.mk a ⁻¹' (s ×ˢ t) = t := by ext c; simp [ha]
    have hp2 : Prod.mk a ⁻¹' (s ×ˢ (e ⁻¹' t)) = e ⁻¹' t := by ext c; simp [ha]
    rw [hp1, hp2, Kernel.map_apply' κ he a ht]
  · have hp1 : Prod.mk a ⁻¹' (s ×ˢ t) = ∅ := by ext c; simp [ha]
    have hp2 : Prod.mk a ⁻¹' (s ×ˢ (e ⁻¹' t)) = ∅ := by ext c; simp [ha]
    rw [hp1, hp2, measure_empty, measure_empty]

private lemma kernel_map_comp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (η : Kernel α β)
    (κ : Kernel β γ) {e : γ → δ} (he : Measurable e) :
    (κ.map e) ∘ₖ η = (κ ∘ₖ η).map e := by
  ext a s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.map_apply' _ he _ hs,
    Kernel.comp_apply' _ _ _ (he hs)]
  refine lintegral_congr fun b ↦ ?_
  rw [Kernel.map_apply' κ he b hs]

private lemma kernel_map_leftInverse {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) {e : β → γ} {r : γ → β}
    (he : Measurable e) (hr : Measurable r) (her : Function.LeftInverse r e) :
    (κ.map e).map r = κ := by
  ext a s hs
  rw [Kernel.map_apply' _ hr a hs, Kernel.map_apply' _ he a (hr hs)]
  have hpre : e ⁻¹' (r ⁻¹' s) = s := by
    ext b; simp [her b]
  rw [hpre]

/-- Exact invariance of complexity $I(X; T)$ under a measurable embedding $e : \alpha \to \gamma$
admitting a measurable left-inverse $r : \gamma \to \alpha$. -/
theorem ibComplexity_map_of_leftInverse {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (β : ℝ) (κ : Kernel ℝ α) [IsMarkovKernel κ] {e : α → γ} {r : γ → α}
    (he : Measurable e) (hr : Measurable r) (her : Function.LeftInverse r e) :
    ibComplexity β (κ.map e) = ibComplexity β κ := by
  have : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ he
  have hmap1 : gmmMeasure β ⊗ₘ κ.map e = (gmmMeasure β ⊗ₘ κ).map (Prod.map id e) :=
    compProd_map_right (gmmMeasure β) κ he
  have hmap2 : gmmMeasure β ⊗ₘ κ = (gmmMeasure β ⊗ₘ κ.map e).map (Prod.map id r) := by
    calc
      gmmMeasure β ⊗ₘ κ = gmmMeasure β ⊗ₘ (κ.map e).map r := by
        rw [kernel_map_leftInverse κ he hr her]
      _ = (gmmMeasure β ⊗ₘ κ.map e).map (Prod.map id r) :=
        compProd_map_right (gmmMeasure β) (κ.map e) hr
  apply le_antisymm
  · rw [ibComplexity_def, ibComplexity_def, hmap1]
    exact mutualInfo_map_prodMap_le _ measurable_id he
  · rw [ibComplexity_def, ibComplexity_def, hmap2]
    exact mutualInfo_map_prodMap_le _ measurable_id hr

/-- Exact invariance of relevance $I(Y; T)$ under a measurable embedding $e : \alpha \to \gamma$
admitting a measurable left-inverse $r : \gamma \to \alpha$. -/
theorem ibRelevance_map_of_leftInverse {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (β : ℝ) (κ : Kernel ℝ α) [IsMarkovKernel κ] {e : α → γ} {r : γ → α}
    (he : Measurable e) (hr : Measurable r) (her : Function.LeftInverse r e) :
    ibRelevance β (κ.map e) = ibRelevance β κ := by
  have : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ he
  have hcomp_e :
      uniformBoolMeasure ⊗ₘ ((κ.map e) ∘ₖ awgnBpskKernel β) =
        (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)).map (Prod.map id e) := by
    rw [kernel_map_comp (awgnBpskKernel β) κ he]
    exact compProd_map_right uniformBoolMeasure (κ ∘ₖ awgnBpskKernel β) he
  have hcomp_r :
      uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β) =
        (uniformBoolMeasure ⊗ₘ ((κ.map e) ∘ₖ awgnBpskKernel β)).map (Prod.map id r) := by
    calc
      uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β) =
          uniformBoolMeasure ⊗ₘ (((κ.map e) ∘ₖ awgnBpskKernel β).map r) := by
        rw [kernel_map_comp (awgnBpskKernel β) κ he,
          kernel_map_leftInverse (κ ∘ₖ awgnBpskKernel β) he hr her]
      _ = (uniformBoolMeasure ⊗ₘ ((κ.map e) ∘ₖ awgnBpskKernel β)).map (Prod.map id r) :=
        compProd_map_right uniformBoolMeasure ((κ.map e) ∘ₖ awgnBpskKernel β) hr
  rw [ibRelevance_def, ibRelevance_def]
  congr 1
  apply le_antisymm
  · rw [hcomp_e]
    exact mutualInfo_map_prodMap_le _ measurable_id he
  · rw [hcomp_r]
    exact mutualInfo_map_prodMap_le _ measurable_id hr

/-- Log-loss distortion identity for finite-alphabet representations: under symmetric binary source
$Y \sim \mathrm{Bern}(1/2)$, the conditional entropy $H(Y \mid T)$ satisfies
$H(Y \mid T) = \ln 2 - I(Y; T)$, reducing the remote source coding constraint $H(Y \mid T) \le D$
to $I(Y; T) \ge \ln 2 - D$. -/
theorem condEntropyReal_bpsk_eq_log_two_sub_ibRelevance
    {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (β : ℝ) (κ : Kernel ℝ γ) [IsMarkovKernel κ] :
    condEntropyReal (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)) =
      Real.log 2 - ibRelevance β κ := by
  set ρ := uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)
  have hent_bool : shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
    have hcard : Real.log (Fintype.card Bool) = Real.log 2 := by simp
    rw [← hcard, shannonEntropyReal_eq_log_card_iff]
    intro b
    simp [uniformBoolMeasure_singleton]
  have h1 := shannonEntropyReal_eq_snd_add_condEntropyReal ρ
  have h2 := toReal_mutualInfo_eq ρ
  have hfst : ρ.fst = uniformBoolMeasure := Measure.fst_compProd _ _
  rw [ibRelevance_def]
  linarith [hfst ▸ h2]

theorem condEntropyReal_bpsk_le_iff_le_ibRelevance
    {γ : Type*} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (β D : ℝ) (κ : Kernel ℝ γ) [IsMarkovKernel κ] :
    condEntropyReal (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)) ≤ D ↔
      Real.log 2 - D ≤ ibRelevance β κ := by
  rw [condEntropyReal_bpsk_eq_log_two_sub_ibRelevance]
  constructor <;> intro h <;> linarith

/-- Set of achievable relevance values $I(Y; T) \in \mathbb{R}$ for the scalar Gaussian mixture
information bottleneck problem under rate constraint $I(X; T) \le R$. -/
def ibAchievableSet (β R : ℝ) : Set ℝ :=
  { v : ℝ | ∃ κ : Kernel ℝ ℝ,
      IsMarkovKernel κ ∧ ibComplexity β κ ≤ ENNReal.ofReal R ∧ v = ibRelevance β κ }

lemma mem_ibAchievableSet_iff (β R v : ℝ) :
    v ∈ ibAchievableSet β R ↔
      ∃ κ : Kernel ℝ ℝ,
        IsMarkovKernel κ ∧ ibComplexity β κ ≤ ENNReal.ofReal R ∧ v = ibRelevance β κ := by
  rfl

/-- Optimal information bottleneck curve $I^\star(Y; T) = \sup_{P_{T \mid X} : I(X; T) \le R}
I(Y; T)$ for the scalar symmetric Gaussian mixture model. -/
noncomputable def ibOptimalRate (β R : ℝ) : ℝ :=
  sSup (ibAchievableSet β R)

lemma ibOptimalRate_def (β R : ℝ) : ibOptimalRate β R = sSup (ibAchievableSet β R) := by
  rfl

theorem zero_mem_ibAchievableSet (β R : ℝ) : (0 : ℝ) ∈ ibAchievableSet β R :=
  ⟨Kernel.const ℝ (Measure.dirac 0), inferInstance, by simp, by simp⟩

theorem ibAchievableSet_nonempty (β R : ℝ) : (ibAchievableSet β R).Nonempty :=
  ⟨0, zero_mem_ibAchievableSet β R⟩

theorem bddAbove_ibAchievableSet (β R : ℝ) : BddAbove (ibAchievableSet β R) := by
  refine ⟨mutualInfoYX β, ?_⟩
  rintro v ⟨κ, hκ, -, rfl⟩
  exact @ibRelevance_le_mutualInfoYX _ _ β κ hκ

/-- Any real-valued Markov representation channel $\kappa : \mathbb{R} \leadsto \mathbb{R}$
satisfying $I(X; T) \le R$ yields a lower bound on $I^\star(Y; T)$. -/
theorem ibRelevance_le_ibOptimalRate (β R : ℝ) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (hR : ibComplexity β κ ≤ ENNReal.ofReal R) :
    ibRelevance β κ ≤ ibOptimalRate β R :=
  le_csSup (bddAbove_ibAchievableSet β R) ⟨κ, inferInstance, hR, rfl⟩

/-- Any Markov representation channel $\kappa : \mathbb{R} \leadsto \alpha$ into a space admitting a
measurable embedding into $\mathbb{R}$ with measurable left-inverse and satisfying $I(X; T) \le R$
yields a lower bound on $I^\star(Y; T)$. -/
theorem ibRelevance_le_ibOptimalRate_of_leftInverse {α : Type*} [MeasurableSpace α]
    (β R : ℝ) (κ : Kernel ℝ α) [IsMarkovKernel κ] {e : α → ℝ} {r : ℝ → α}
    (he : Measurable e) (hr : Measurable r) (her : Function.LeftInverse r e)
    (hR : ibComplexity β κ ≤ ENNReal.ofReal R) :
    ibRelevance β κ ≤ ibOptimalRate β R := by
  have : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ he
  rw [← ibRelevance_map_of_leftInverse β κ he hr her]
  refine ibRelevance_le_ibOptimalRate β R (κ.map e) ?_
  rwa [ibComplexity_map_of_leftInverse β κ he hr her]

theorem ibOptimalRate_nonneg (β R : ℝ) : 0 ≤ ibOptimalRate β R :=
  le_csSup (bddAbove_ibAchievableSet β R) (zero_mem_ibAchievableSet β R)

theorem ibOptimalRate_le_mutualInfoYX (β R : ℝ) : ibOptimalRate β R ≤ mutualInfoYX β := by
  refine csSup_le (ibAchievableSet_nonempty β R) ?_
  rintro v ⟨κ, hκ, -, rfl⟩
  exact @ibRelevance_le_mutualInfoYX _ _ β κ hκ

@[simp]
theorem ibOptimalRate_zero (β : ℝ) : ibOptimalRate β 0 = 0 := by
  refine le_antisymm ?_ (ibOptimalRate_nonneg β 0)
  refine csSup_le (ibAchievableSet_nonempty β 0) ?_
  rintro v ⟨κ, hκ, hR, rfl⟩
  have := hκ
  simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hR
  rw [ibComplexity_def, ← channelMutualInfo_def, channelMutualInfo_eq_zero_iff_ae_eq] at hR
  have hac : ∀ b : Bool, awgnBpskKernel β b ≪ gmmMeasure β := by
    intro b
    refine Measure.absolutelyContinuous_of_le_smul (c := (2 : ℝ≥0)) ?_
    intro s
    rw [gmmMeasure_eq_smul_add, smul_apply, add_apply, smul_apply, smul_apply,
      smul_eq_mul, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    simp only [ENNReal.coe_ofNat]
    have htwo : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_two,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    cases b
    · rw [awgnBpskKernel_false]
      calc
        gaussianReal (-β) 1 s = 2 * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * gaussianReal (-β) 1 s) := by
          rw [← mul_assoc, htwo, one_mul]
        _ ≤ 2 * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * gaussianReal (-β) 1 s +
              ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * gaussianReal β 1 s) :=
          mul_le_mul_of_nonneg_left le_self_add (by positivity)
    · rw [awgnBpskKernel_true]
      calc
        gaussianReal β 1 s = 2 * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * gaussianReal β 1 s) := by
          rw [← mul_assoc, htwo, one_mul]
        _ ≤ 2 * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * gaussianReal (-β) 1 s +
              ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * gaussianReal β 1 s) :=
          mul_le_mul_of_nonneg_left le_add_self (by positivity)
  have hcomp_const : κ ∘ₖ awgnBpskKernel β = Kernel.const Bool (κ ∘ₘ gmmMeasure β) := by
    ext b s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.const_apply]
    have hb_ae : ∀ᵐ x ∂(awgnBpskKernel β b), κ x s = (κ ∘ₘ gmmMeasure β) s := by
      filter_upwards [hac b hR] with x hx using by rw [hx]
    calc
      ∫⁻ x, κ x s ∂awgnBpskKernel β b = ∫⁻ _, (κ ∘ₘ gmmMeasure β) s ∂awgnBpskKernel β b :=
        lintegral_congr_ae hb_ae
      _ = (κ ∘ₘ gmmMeasure β) s := by simp
  rw [ibRelevance_def, hcomp_const, ← channelMutualInfo_def, channelMutualInfo_const]
  simp

theorem ibOptimalRate_mono (β : ℝ) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    ibOptimalRate β R₁ ≤ ibOptimalRate β R₂ := by
  refine csSup_le_csSup (bddAbove_ibAchievableSet β R₂) (ibAchievableSet_nonempty β R₁) ?_
  rintro v ⟨κ, hκ, hR₁, rfl⟩
  exact ⟨κ, hκ, hR₁.trans (ENNReal.ofReal_le_ofReal h), rfl⟩

/-! ### Binary classification error functional -/

/-- Misclassification probability $\mathbb{P}(\widehat{Y}(T) \ne Y)$ of a measurable decision rule
$\mathrm{est} : \alpha \to \mathrm{Bool}$ applied to the intermediate representation $T$ under the
Markov chain $Y \to X \to T$. -/
noncomputable def misclassProb {α : Type*} [MeasurableSpace α]
    (β : ℝ) (κ : Kernel ℝ α) (est : α → Bool) : ℝ :=
  (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)).real {p : Bool × α | est p.2 ≠ p.1}

lemma misclassProb_def {α : Type*} [MeasurableSpace α]
    (β : ℝ) (κ : Kernel ℝ α) (est : α → Bool) :
    misclassProb β κ est =
      (uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)).real {p : Bool × α | est p.2 ≠ p.1} := by
  rfl

/-- Balanced conditional-error decomposition:
$\mathbb{P}(Y \ne \widehat{Y}) = \frac{1}{2}\mathbb{P}(\widehat{Y} = 1 \mid Y = -1) +
\frac{1}{2}\mathbb{P}(\widehat{Y} = -1 \mid Y = 1)$. -/
theorem misclassProb_eq_half_add_half {α : Type*} [MeasurableSpace α]
    (β : ℝ) (κ : Kernel ℝ α) [IsMarkovKernel κ] {est : α → Bool} (hest : Measurable est) :
    misclassProb β κ est =
      ((κ ∘ₖ awgnBpskKernel β) false).real {t : α | est t = true} / 2 +
        ((κ ∘ₖ awgnBpskKernel β) true).real {t : α | est t = false} / 2 := by
  have hmeas : MeasurableSet {p : Bool × α | est p.2 ≠ p.1} := by
    have hdiag : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2} := MeasurableSet.of_discrete
    exact (hest.comp measurable_snd |>.prodMk measurable_fst) hdiag
  rw [misclassProb_def, measureReal_def, Measure.compProd_apply hmeas, uniformBoolMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have hfin1 : (2⁻¹ : ℝ≥0) • (κ ∘ₖ awgnBpskKernel β) false
      (Prod.mk false ⁻¹' {p : Bool × α | est p.2 ≠ p.1}) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hfin2 : (2⁻¹ : ℝ≥0) • (κ ∘ₖ awgnBpskKernel β) true
      (Prod.mk true ⁻¹' {p : Bool × α | est p.2 ≠ p.1}) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_smul, ENNReal.toReal_smul]
  have hfalse : Prod.mk false ⁻¹' {p : Bool × α | est p.2 ≠ p.1} = {t : α | est t = true} := by
    ext t
    cases h : est t <;> simp [h]
  have htrue : Prod.mk true ⁻¹' {p : Bool × α | est p.2 ≠ p.1} = {t : α | est t = false} := by
    ext t
    cases h : est t <;> simp [h]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_two,
    hfalse, htrue, ← measureReal_def]
  ring

end Papers.arxiv_2302_03549
