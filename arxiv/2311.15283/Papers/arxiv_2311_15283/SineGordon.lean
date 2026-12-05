module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zhouhao Yang, Yezhen Wang,
   George E. Karniadakis, Kenji Kawaguchi, "Bias-Variance Trade-Off in Physics-Informed Neural
   Networks with Randomized Smoothing for High-Dimensional PDEs", arXiv:2311.15283,
   https://arxiv.org/abs/2311.15283, DOI: https://doi.org/10.1137/23m1621356. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15283.Debiasing

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Sine-Gordon Nonlinear PDE Debiasing, $O(1/\sqrt{K})$ Decay, and No Finite-Order `unbiased2`

Formalization of the Sine-Gordon analysis in Subsection 4.3, Subsection 5.4, Table 5, and
Appendix B.4 of Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George Em Karniadakis, and Kenji Kawaguchi,
*Bias-Variance Trade-Off in Physics-Informed Neural Networks with Randomized Smoothing for
High-Dimensional PDEs*, `arXiv:2311.15283` (`main.tex`, lines
275–281, 573, 600, and 810–839), verified under standard Lean axioms.

## Main declarations

- **MSE debiasing (`unbiased1`) & variance reduction**: `integral_biasedSineGordonLoss_eq`,
  `integral_mseDebiasedSineGordonLoss_eq`, `integral_mseDebiasedSineGordonLoss_lt_biased`,
  `integral_fderiv_mseDebiasedSineGordonLoss_eq`,
  `integral_gradient_mseDebiasedSineGordonLoss_eq`.
- **Residual bias witness, $O(1/\sqrt{K})$ bound, and $K \to \infty$ convergence**:
  `mseDebiasedSineGordonLoss_biased_witness`,
  `abs_integral_mseDebiasedSineGordonLoss_sub_le`, `tendsto_integral_mseDebiasedSineGordonLoss`.
- **Non-existence of finite polynomial / order-$n$ `unbiased2` factorization**:
  `sin_not_polynomial`, `not_exists_multilinear_orderN_sineGordon`.

## Source correspondence

- `main.tex`: Subsection 4.3 (lines 275–281), Subsection 5.4
  (line 573), Table 5 (lines 599–600), and Appendix B.4 (lines 810–839).

## Formalization Notes

None in Subsections 4.3 (Sine-Gordon), 5.4, Table 5, or Appendix B.4.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_15283

section SineGordon

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

private lemma memLp_sum_finset_sg {ι α V : Type*} [NormedAddCommGroup V] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → V}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun a ↦ ∑ i ∈ s, f i a) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have heq : (fun a ↦ ∑ i ∈ insert j t, f i a) = fun a ↦ f j a + ∑ i ∈ t, f i a :=
      funext fun _ ↦ Finset.sum_insert hj
    exact heq ▸ (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isIIDGaussianBatch_aemeasurable_vec_sg {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    AEMeasurable (fun ω (i : Fin K) ↦ δ i ω) μ :=
  AEMeasurable.of_eval fun i ↦ ((isIIDGaussianBatch_iff σ δ μ).mp hδ |>.2 i).1

private lemma isIIDGaussianBatch_map_eq_sg {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    Measure.map (fun ω (i : Fin K) ↦ δ i ω) μ = iidGaussianBatchSpace K σ := by
  rw [isIIDGaussianBatch_iff] at hδ
  rw [hδ.1.map_fun_eq_pi_map (fun i ↦ (hδ.2 i).1), iidGaussianBatchSpace_def]
  exact congrArg Measure.pi (funext fun i ↦ (hδ.2 i).2)

private lemma isMultiGroupIIDGaussian_batch_sg {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (g : Fin m) : IsIIDGaussianBatch σ (δ g) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have hp : iIndepFun (fun i ↦ Function.uncurry δ (g, i)) μ :=
    hδ'.1.precomp (fun _ _ hij ↦ (Prod.ext_iff.mp hij).2)
  exact (isIIDGaussianBatch_iff _ _ _).mpr ⟨hp, fun i ↦ hδ'.2 g i⟩

private lemma isMultiGroupIIDGaussian_iIndepFun_batch_sg {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} [BorelSpace E]
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    iIndepFun (fun (g : Fin m) ω (i : Fin K) ↦ δ g i ω) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have haem : ∀ g : Fin m, AEMeasurable (fun ω (i : Fin K) ↦ δ g i ω) μ :=
    fun g ↦ isIIDGaussianBatch_aemeasurable_vec_sg (isMultiGroupIIDGaussian_batch_sg hδ g)
  have hunc_aem : AEMeasurable (fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) μ :=
    AEMeasurable.of_eval fun p ↦ (hδ'.2 p.1 p.2).1
  have hunc_map : Measure.map (fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) μ =
      Measure.pi (fun _ : Fin m × Fin K ↦ centeredGaussian (E := E) σ) :=
    (hδ'.1.map_fun_eq_pi_map (fun (p : Fin m × Fin K) ↦ (hδ'.2 p.1 p.2).1)).trans
      (congrArg Measure.pi (funext fun (p : Fin m × Fin K) ↦ (hδ'.2 p.1 p.2).2))
  set π := Measure.pi (fun _ : Fin m ↦ iidGaussianBatchSpace (E := E) K σ)
  have hmc : Measurable (Function.curry : (Fin m × Fin K → E) → Fin m → Fin K → E) :=
    Measurable.of_eval fun g ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (g, i)
  have hmu : Measurable (Function.uncurry : (Fin m → Fin K → E) → Fin m × Fin K → E) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hπ_unc : Measure.map Function.uncurry π =
      Measure.pi (fun _ : Fin m × Fin K ↦ centeredGaussian (E := E) σ) := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    have hpre : Function.uncurry ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun g : Fin m ↦ Set.univ.pi (fun i : Fin K ↦ t (g, i))) := by
      ext b; simp [Set.mem_pi, Prod.forall]
    rw [Measure.map_apply hmu (MeasurableSet.univ_pi ht), hpre, Measure.pi_pi]
    simp_rw [iidGaussianBatchSpace_def, Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin m × Fin K ↦ centeredGaussian (E := E) σ (t p)).symm
  have hmap : Measure.map (fun ω (g : Fin m) (i : Fin K) ↦ δ g i ω) μ = π := by
    change Measure.map (Function.curry ∘ fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) μ = π
    rw [← hmc.aemeasurable.map_map_of_aemeasurable hunc_aem, hunc_map, ← hπ_unc,
      Measure.map_map hmc hmu]
    exact Measure.map_id
  rw [iIndepFun_iff_map_fun_eq_pi_map haem, hmap]
  exact congrArg Measure.pi (funext fun g ↦
    (isIIDGaussianBatch_map_eq_sg (isMultiGroupIIDGaussian_batch_sg hδ g)).symm)

private lemma aemeasurable_mcSmoothedValue_sg {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ)
    (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (hf : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    AEStronglyMeasurable (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω)) μ := by
  rw [isIIDGaussianBatch_iff] at hδ
  have hfi : ∀ i : Fin K, AEStronglyMeasurable (fun ω ↦ f (x + δ i ω) θ) μ := fun i ↦ by
    have hae : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (Measure.map (δ i) μ) := by
      rwa [(hδ.2 i).2]
    exact hae.comp_aemeasurable (hδ.2 i).1
  have hsum_fn : (fun ω ↦ ∑ i : Fin K, f (x + δ i ω) θ) = ∑ i : Fin K, fun ω ↦ f (x + δ i ω) θ :=
    funext fun _ ↦ by simp
  have hsum := hsum_fn ▸ Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hfi i
  simpa [mcSmoothedValue_apply] using hsum.const_mul (K : ℝ)⁻¹

private lemma memLp_sin_mcSmoothedValue {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (hf : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    MemLp (fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ i ω))) 2 μ :=
  MemLp.of_bound
    (Real.continuous_sin.comp_aestronglyMeasurable (aemeasurable_mcSmoothedValue_sg hδ f x θ hf))
    1 (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- Exact bias decomposition of the biased Sine-Gordon loss `biasedSineGordonLoss`:
$\mathbb{E}_\delta[(\sin(\widehat{u}(\delta)) - g(x))^2] =
(\mathbb{E}[\sin(\widehat{u})] - g(x))^2 + \mathrm{Var}(\sin(\widehat{u}))$. -/
theorem integral_biasedSineGordonLoss_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    ∫ ω, biasedSineGordonLoss f g x θ (fun i ↦ δ i ω) ∂μ =
      (∫ ω, Real.sin (mcSmoothedValue f x θ (fun i ↦ δ i ω)) ∂μ - g x) ^ 2 +
        ProbabilityTheory.variance
          (fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ i ω))) μ := by
  set S : Ω → ℝ := fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ i ω))
  have hS_lp : MemLp S 2 μ := memLp_sin_mcSmoothedValue hδ f x θ hf
  have hvar_sub := ProbabilityTheory.variance_eq_sub (hS_lp.sub (memLp_const (g x)))
  have hmean_sub : ∫ ω, (S ω - g x) ∂μ = (∫ ω, S ω ∂μ) - g x := by
    rw [integral_sub (hS_lp.integrable one_le_two) (integrable_const (g x)), integral_const]; simp
  have hsq_eq : μ[(fun ω ↦ S ω - g x) ^ 2] =
      ∫ ω, biasedSineGordonLoss f g x θ (fun i ↦ δ i ω) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [biasedSineGordonLoss_def, S])
  have hvar_sub' : ProbabilityTheory.variance (fun ω ↦ S ω - g x) μ =
      μ[(fun ω ↦ S ω - g x) ^ 2] - (∫ ω, (S ω - g x) ∂μ) ^ 2 := by
    simpa [Pi.sub_def] using hvar_sub
  have hsc : ProbabilityTheory.variance (fun ω ↦ S ω - g x) μ = ProbabilityTheory.variance S μ :=
    by simpa using ProbabilityTheory.variance_sub_const hS_lp.aestronglyMeasurable (g x)
  rw [hsc, hsq_eq, hmean_sub] at hvar_sub'; linarith

section BorelSG

variable [BorelSpace E]

/-- Two-group MSE-debiased Sine-Gordon loss `mseDebiasedSineGordonLoss` (`unbiased1`) eliminates
the outer MSE variance term:
$\mathbb{E}_{\delta,\delta'}[L_r^{(1)}(\theta)] =
(\mathbb{E}_\delta[\sin(\widehat{u}(x;\theta;\delta))] - g(x))^2$. -/
theorem integral_mseDebiasedSineGordonLoss_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin 2 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    ∫ ω, mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
      (∫ ω, Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω)) ∂μ - g x) ^ 2 := by
  have hb0 := isMultiGroupIIDGaussian_batch_sg hδ 0
  have hb1 := isMultiGroupIIDGaussian_batch_sg hδ 1
  have hind_batch : (fun ω i ↦ δ 0 i ω) ⟂ᵢ[μ] (fun ω i ↦ δ 1 i ω) :=
    (isMultiGroupIIDGaussian_iIndepFun_batch_sg hδ).indepFun (by decide)
  let h_mk := hf.mk (fun δ₀ ↦ f (x + δ₀) θ)
  let φ_mk : (Fin K → E) → ℝ :=
    fun b ↦ Real.sin ((K : ℝ)⁻¹ * ∑ i : Fin K, h_mk (b i)) - g x
  have hφ_meas : Measurable φ_mk :=
    (Real.continuous_sin.measurable.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        hf.stronglyMeasurable_mk.measurable.comp (measurable_pi_apply i)))).sub measurable_const
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have hae_grp : ∀ grp : Fin 2, (fun ω ↦ φ_mk (fun i ↦ δ grp i ω)) =ᵐ[μ]
      fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ grp i ω)) - g x := fun grp ↦ by
    have hall : ∀ i : Fin K, (fun ω ↦ h_mk (δ grp i ω)) =ᵐ[μ]
        fun ω ↦ f (x + δ grp i ω) θ := fun i ↦ by
      have hm : h_mk =ᵐ[Measure.map (δ grp i) μ] fun δ₀ ↦ f (x + δ₀) θ := by
        rw [(hδ'.2 grp i).2]; exact hf.ae_eq_mk.symm
      exact ae_of_ae_map (hδ'.2 grp i).1 hm
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    simp [φ_mk, mcSmoothedValue_apply, hω]
  have hind_avg := (hind_batch.comp hφ_meas hφ_meas).congr (hae_grp 0) (hae_grp 1)
  have hlp0 := (memLp_sin_mcSmoothedValue hb0 f x θ hf).sub (memLp_const (g x))
  have hlp1 := (memLp_sin_mcSmoothedValue hb1 f x θ hf).sub (memLp_const (g x))
  have hm0 : ∫ ω, (Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω)) - g x) ∂μ =
      (∫ ω, Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω)) ∂μ) - g x := by
    rw [integral_sub ((memLp_sin_mcSmoothedValue hb0 f x θ hf).integrable one_le_two)
      (integrable_const (g x)), integral_const]; simp
  have hmap_eq : ∀ grp : Fin 2,
      ∫ ω, Real.sin (mcSmoothedValue f x θ (fun i ↦ δ grp i ω)) ∂μ =
        ∫ b, Real.sin (mcSmoothedValue f x θ b) ∂(iidGaussianBatchSpace K σ) := fun grp ↦ by
    have hae_map : AEStronglyMeasurable (fun b : Fin K → E ↦ Real.sin (mcSmoothedValue f x θ b))
        (Measure.map (fun ω i ↦ δ grp i ω) μ) := by
      rw [isIIDGaussianBatch_map_eq_sg (isMultiGroupIIDGaussian_batch_sg hδ grp)]
      exact Real.continuous_sin.comp_aestronglyMeasurable
        (aemeasurable_mcSmoothedValue_sg (isIIDGaussianBatch_eval (E := E) K σ) f x θ hf)
    rw [← integral_map (isIIDGaussianBatch_aemeasurable_vec_sg
        (isMultiGroupIIDGaussian_batch_sg hδ grp)) hae_map,
      isIIDGaussianBatch_map_eq_sg (isMultiGroupIIDGaussian_batch_sg hδ grp)]
  have hm1 : ∫ ω, (Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 1 i ω)) - g x) ∂μ =
      (∫ ω, Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω)) ∂μ) - g x := by
    rw [integral_sub ((memLp_sin_mcSmoothedValue hb1 f x θ hf).integrable one_le_two)
      (integrable_const (g x)), integral_const, hmap_eq 1, ← hmap_eq 0]; simp
  have heq : (fun ω ↦ mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun ω ↦ (Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω)) - g x) *
        (Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 1 i ω)) - g x) :=
    funext fun ω ↦ mseDebiasedSineGordonLoss_def f g x θ _ _
  rw [heq, hind_avg.integral_fun_mul_eq_mul_integral hlp0.aestronglyMeasurable
    hlp1.aestronglyMeasurable, hm0, hm1, sq]

/-- Strictly lower expected squared residual of `mseDebiasedSineGordonLoss` compared to
`biasedSineGordonLoss` whenever $\mathrm{Var}(\sin(\widehat{u})) > 0$
(and $\le$ unconditionally). -/
theorem integral_mseDebiasedSineGordonLoss_lt_biased {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin 2 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    (∫ ω, mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ ≤
      ∫ ω, biasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) ∂μ) ∧
    (0 < ProbabilityTheory.variance
        (fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω))) μ →
      ∫ ω, mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ <
        ∫ ω, biasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) ∂μ) := by
  rw [integral_mseDebiasedSineGordonLoss_eq hδ f g x θ hf,
    integral_biasedSineGordonLoss_eq (isMultiGroupIIDGaussian_batch_sg hδ 0) f g x θ hf]
  have hv_nn := ProbabilityTheory.variance_nonneg
    (fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω))) μ
  exact ⟨by linarith, fun hv ↦ by linarith⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_mcSmoothedValue_sg {K : ℕ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f : E → Θ → ℝ) (x : E) {θ : Θ} {s : Set Θ} (hθ : θ ∈ s)
    (hf_diff : ∀ δ₀ : E, ∀ θ' ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ') (b : Fin K → E) :
    HasFDerivAt (fun θ' ↦ mcSmoothedValue f x θ' b)
      ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (f (x + b i)) θ) θ := by
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin K)))
    (fun i _ ↦ (hf_diff (b i) θ hθ).hasFDerivAt)
  have heq : (∑ i : Fin K, f (x + b i)) = fun θ' ↦ ∑ i : Fin K, f (x + b i) θ' := by ext θ'; simp
  rw [heq] at hsum
  have hfin : (fun θ' ↦ mcSmoothedValue f x θ' b) =
      fun θ' ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + b i) θ' := by
    ext θ'; exact mcSmoothedValue_apply f x θ' b
  rw [hfin]
  exact (hsum.const_mul (K : ℝ)⁻¹).congr_fderiv (by ext v; simp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_sin_mcSmoothedValue {K : ℕ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f : E → Θ → ℝ) (x : E) {θ : Θ} {s : Set Θ} (hθ : θ ∈ s)
    (hf_diff : ∀ δ₀ : E, ∀ θ' ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ') (b : Fin K → E) :
    HasFDerivAt (fun θ' ↦ Real.sin (mcSmoothedValue f x θ' b))
      (Real.cos (mcSmoothedValue f x θ b) •
        ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (f (x + b i)) θ)) θ := by
  have hsin := Real.hasDerivAt_sin (mcSmoothedValue f x θ b)
  refine (hsin.comp_hasFDerivAt θ (hasFDerivAt_mcSmoothedValue_sg f x hθ hf_diff b)).congr_fderiv ?_
  ext v; simp [smul_eq_mul]

private lemma hasFDerivAt_integral_sin_mcSmoothedValue {K : ℕ} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (σ : ℝ) (f : E → Θ → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    let ν := iidGaussianBatchSpace (E := E) K σ
    let F : (Fin K → E) → Θ → ℝ := fun b θ ↦ Real.sin (mcSmoothedValue f x θ b)
    let F' : (Fin K → E) → Θ → (Θ →L[ℝ] ℝ) := fun b θ ↦
      Real.cos (mcSmoothedValue f x θ b) • ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (f (x + b i)) θ)
    Integrable (fun b ↦ F' b θ₀) ν ∧
      HasFDerivAt (fun θ ↦ ∫ b, F b θ ∂ν) (∫ b, F' b θ₀ ∂ν) θ₀ := by
  intro ν F F'
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have h_ev := isIIDGaussianBatch_eval (E := E) K σ
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun b ↦ F b θ) ν := by
    filter_upwards [hs] with θ hθ
    exact Real.continuous_sin.comp_aestronglyMeasurable
      (aemeasurable_mcSmoothedValue_sg h_ev f x θ (hf_meas θ hθ))
  have hF_int : Integrable (fun b ↦ F b θ₀) ν :=
    Integrable.of_bound
      (Real.continuous_sin.comp_aestronglyMeasurable
        (aemeasurable_mcSmoothedValue_sg h_ev f x θ₀ (hf_meas θ₀ hθ₀)))
      1 (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hcos_meas : AEStronglyMeasurable (fun b ↦ Real.cos (mcSmoothedValue f x θ₀ b)) ν :=
    Real.continuous_cos.comp_aestronglyMeasurable
      (aemeasurable_mcSmoothedValue_sg h_ev f x θ₀ (hf_meas θ₀ hθ₀))
  have hpi : ν = Measure.pi fun _ : Fin K ↦ centeredGaussian (E := E) σ :=
    iidGaussianBatchSpace_def K σ
  have hsum'_meas : AEStronglyMeasurable
      (fun b : Fin K → E ↦ ∑ i : Fin K, fderiv ℝ (f (x + b i)) θ₀) ν := by
    have hcomp_i : ∀ i : Fin K,
        AEStronglyMeasurable (fun b : Fin K → E ↦ fderiv ℝ (f (x + b i)) θ₀) ν := fun i ↦ by
      rw [hpi]
      exact hf'_meas.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin K ↦ centeredGaussian (E := E) σ) i
          ).quasiMeasurePreserving
    have hsum_fn : (fun b : Fin K → E ↦ ∑ i : Fin K, fderiv ℝ (f (x + b i)) θ₀) =
        ∑ i : Fin K, fun b : Fin K → E ↦ fderiv ℝ (f (x + b i)) θ₀ := by ext b v; simp
    rw [hsum_fn]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hcomp_i i
  have hF'_meas : AEStronglyMeasurable (fun b ↦ F' b θ₀) ν :=
    hcos_meas.smul (hsum'_meas.const_smul (K : ℝ)⁻¹)
  let B : (Fin K → E) → ℝ := fun b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, bound (b i)
  have hB_int : Integrable B ν := by
    have hsum : Integrable (fun b : Fin K → E ↦ ∑ i : Fin K, bound (b i)) ν := by
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      rw [hpi]
      exact ((measurePreserving_eval (fun _ : Fin K ↦ centeredGaussian (E := E) σ) i
        ).integrable_comp hbound_int.aestronglyMeasurable).mpr hbound_int
    exact hsum.const_mul (K : ℝ)⁻¹
  have hKabs : |(K : ℝ)⁻¹| = (K : ℝ)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
  have hbound_pt : ∀ b : Fin K → E, ∀ θ ∈ s, ‖F' b θ‖ ≤ B b := fun b θ hθ ↦ by
    dsimp only [F', B]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hKabs]
    calc |Real.cos (mcSmoothedValue f x θ b)| *
          ((K : ℝ)⁻¹ * ‖∑ i : Fin K, fderiv ℝ (f (x + b i)) θ‖)
        ≤ 1 * ((K : ℝ)⁻¹ * ∑ i : Fin K, ‖fderiv ℝ (f (x + b i)) θ‖) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact norm_sum_le _ _
      _ ≤ (K : ℝ)⁻¹ * ∑ i : Fin K, bound (b i) := by
          rw [one_mul]; gcongr with i _; exact h_bound (b i) θ hθ
  refine ⟨hB_int.mono' hF'_meas (Eventually.of_forall fun b ↦ hbound_pt b θ₀ hθ₀), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    (Eventually.of_forall hbound_pt) hB_int
    (Eventually.of_forall fun b θ hθ ↦ hasFDerivAt_sin_mcSmoothedValue f x hθ hf_diff b)

/-- Parameter Fréchet-derivative unbiasedness of `mseDebiasedSineGordonLoss` (`unbiased1`) for
the $K$-smoothed squared Sine-Gordon residual
$(\mathbb{E}_\delta[\sin(\widehat{u}(x;\theta;\delta))] - g(x))^2$. -/
theorem integral_fderiv_mseDebiasedSineGordonLoss_eq {K : ℕ} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℝ} {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    let ν := iidGaussianBatchSpace (E := E) K σ
    let μK : Θ → ℝ := fun θ ↦ ∫ b, Real.sin (mcSmoothedValue f x θ b) ∂ν
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦
        mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦
        mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀ ∂μ =
        fderiv ℝ (exactSqLoss μK (g x)) θ₀ := by
  intro ν μK
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hker := hasFDerivAt_integral_sin_mcSmoothedValue (K := K) σ f x hs hf_meas hf'_meas
    h_bound hbound_int hf_diff
  let F : (Fin K → E) → Θ → ℝ := fun b θ ↦ Real.sin (mcSmoothedValue f x θ b)
  let F' : (Fin K → E) → Θ → (Θ →L[ℝ] ℝ) := fun b θ ↦
    Real.cos (mcSmoothedValue f x θ b) • ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (f (x + b i)) θ)
  have h_ev := isIIDGaussianBatch_eval (E := E) K σ
  have hF0_int : Integrable (fun b ↦ F b θ₀ - g x) ν :=
    (Integrable.of_bound
      (Real.continuous_sin.comp_aestronglyMeasurable
        (aemeasurable_mcSmoothedValue_sg h_ev f x θ₀ (hf_meas θ₀ hθ₀)))
      1 (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).sub
      (integrable_const (g x))
  have hF'_int : Integrable (fun b ↦ F' b θ₀) ν := hker.1
  let S₀ : Ω → Fin K → E := fun ω i ↦ δ 0 i ω
  let S₁ : Ω → Fin K → E := fun ω i ↦ δ 1 i ω
  have hb0 := isMultiGroupIIDGaussian_batch_sg hδ 0
  have hb1 := isMultiGroupIIDGaussian_batch_sg hδ 1
  have hS0 : AEMeasurable S₀ μ := isIIDGaussianBatch_aemeasurable_vec_sg hb0
  have hS1 : AEMeasurable S₁ μ := isIIDGaussianBatch_aemeasurable_vec_sg hb1
  have hm0 : μ.map S₀ = ν := isIIDGaussianBatch_map_eq_sg hb0
  have hm1 : μ.map S₁ = ν := isIIDGaussianBatch_map_eq_sg hb1
  have hind01 : S₀ ⟂ᵢ[μ] S₁ :=
    (isMultiGroupIIDGaussian_iIndepFun_batch_sg hδ).indepFun (by decide)
  have hsplit : ∀ (A B : Ω → Fin K → E), A ⟂ᵢ[μ] B → AEMeasurable A μ → AEMeasurable B μ →
      μ.map A = ν → μ.map B = ν →
      Integrable (fun ω ↦ (F (A ω) θ₀ - g x) • F' (B ω) θ₀) μ ∧
        ∫ ω, (F (A ω) θ₀ - g x) • F' (B ω) θ₀ ∂μ =
          (μK θ₀ - g x) • ∫ b, F' b θ₀ ∂ν := fun A B hAB hA hB hmA hmB ↦ by
    have hmapAB : Measure.map (fun ω ↦ (A ω, B ω)) μ = ν.prod ν := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hA hB).mp hAB, hmA, hmB]
    have hp_int : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ (F p.1 θ₀ - g x) • F' p.2 θ₀)
        (ν.prod ν) := hF0_int.smul_prod hF'_int
    have hm : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ (F p.1 θ₀ - g x) • F' p.2 θ₀)
        (Measure.map (fun ω ↦ (A ω, B ω)) μ) := by rwa [hmapAB]
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable (hA.prodMk hB)).mp hm, ?_⟩
    have heq := integral_map (hA.prodMk hB) hm.aestronglyMeasurable
    rw [hmapAB, integral_prod_smul (fun a ↦ F a θ₀ - g x) (fun b ↦ F' b θ₀)] at heq
    have hmean : ∫ a, (F a θ₀ - g x) ∂ν = μK θ₀ - g x := by
      rw [integral_sub ((hF0_int.add (integrable_const (g x))).congr
        (Eventually.of_forall fun b ↦ by simp)) (integrable_const (g x)), integral_const]
      simp [μK, F]
    rw [hmean] at heq; exact heq.symm
  have h01 := hsplit S₀ S₁ hind01 hS0 hS1 hm0 hm1
  have h10 := hsplit S₁ S₀ hind01.symm hS1 hS0 hm1 hm0
  have hemp : (fun ω ↦ fderiv ℝ (fun θ ↦ mseDebiasedSineGordonLoss f g x θ (S₀ ω) (S₁ ω)) θ₀) =
      fun ω ↦ (F (S₁ ω) θ₀ - g x) • F' (S₀ ω) θ₀ +
        (F (S₀ ω) θ₀ - g x) • F' (S₁ ω) θ₀ := funext fun ω ↦ by
    have hp := ((hasFDerivAt_sin_mcSmoothedValue f x hθ₀ hf_diff (S₀ ω)).sub_const (g x)).mul
      ((hasFDerivAt_sin_mcSmoothedValue f x hθ₀ hf_diff (S₁ ω)).sub_const (g x))
    have heq : (fun θ ↦ (F (S₀ ω) θ - g x) * (F (S₁ ω) θ - g x)) =
        fun θ ↦ mseDebiasedSineGordonLoss f g x θ (S₀ ω) (S₁ ω) := by
      ext θ; exact (mseDebiasedSineGordonLoss_def f g x θ (S₀ ω) (S₁ ω)).symm
    rw [← heq]
    refine (hp.congr_fderiv ?_).fderiv
    ext v; dsimp only [F', F]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact add_comm _ _
  have hsq : fderiv ℝ (exactSqLoss μK (g x)) θ₀ =
      (2 * (μK θ₀ - g x)) • ∫ b, F' b θ₀ ∂ν := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (μK θ₀ - g x)) (μK θ₀ - g x) := by
      simpa using hasDerivAt_pow 2 (μK θ₀ - g x)
    have hc := hd.comp_hasFDerivAt θ₀ (hker.2.sub_const (g x))
    have heq : (fun θ ↦ (μK θ - g x) ^ 2) = exactSqLoss μK (g x) := by
      ext θ; exact (exactSqLoss_apply μK (g x) θ).symm
    rw [← heq]
    refine (hc.congr_fderiv ?_).fderiv
    ext v; dsimp only [F']
  refine ⟨hemp ▸ h10.1.add h01.1, ?_⟩
  rw [hemp, integral_add h10.1 h01.1, h10.2, h01.2, hsq, ← add_smul, two_mul]

/-- Hilbert-space parameter gradient unbiasedness of `mseDebiasedSineGordonLoss` (`unbiased1`) for
the $K$-smoothed squared Sine-Gordon residual
$(\mathbb{E}_\delta[\sin(\widehat{u}(x;\theta;\delta))] - g(x))^2$. -/
theorem integral_gradient_mseDebiasedSineGordonLoss_eq {K : ℕ} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin 2 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ}
    {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    let ν := iidGaussianBatchSpace (E := E) K σ
    let μK : Θ → ℝ := fun θ ↦ ∫ b, Real.sin (mcSmoothedValue f x θ b) ∂ν
    ∫ ω, gradient (fun θ ↦
        mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀ ∂μ =
      gradient (exactSqLoss μK (g x)) θ₀ := by
  intro ν μK
  have hfd := integral_fderiv_mseDebiasedSineGordonLoss_eq hδ f g x hs hf_meas hf'_meas
    h_bound hbound_int hf_diff
  let L : (Θ →L[ℝ] ℝ) →L[ℝ] Θ := (toDual ℝ Θ).symm.toLinearIsometry.toContinuousLinearMap
  have hgr : ∀ h : Θ → ℝ, gradient h θ₀ = L (fderiv ℝ h θ₀) := fun h ↦ by
    have h1 := congrArg (toDual ℝ Θ).symm (toDual_gradient (𝕜 := ℝ) (F := Θ) (f := h) (x := θ₀))
    rw [LinearIsometryEquiv.symm_apply_apply] at h1
    exact h1
  simp_rw [hgr]
  rw [L.integral_comp_comm hfd.1, hfd.2]

private lemma map_eval_zero_centeredGaussian_fin1 (σ : ℝ) :
    (centeredGaussian (E := EuclideanSpace ℝ (Fin 1)) σ).map (fun z ↦ z 0) =
      gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) =
      fun z ↦ ⟪EuclideanSpace.single (0 : Fin 1) 1, z⟫_ℝ := by
    ext z; simp [EuclideanSpace.inner_single_left]
  rw [heq, centeredGaussian_eq_multivariateGaussian (ι := Fin 1) σ]
  have hpos : ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace.single (0 : Fin 1) 1) hpos
  have hlin : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
        (EuclideanSpace.single 0 1)⟫_ℝ = σ ^ 2 := by
    simp [Matrix.toEuclideanLin, map_smul, real_inner_smul_right]
  have hnn : (σ ^ 2).toNNReal = ⟨σ ^ 2, sq_nonneg σ⟩ :=
    NNReal.coe_inj.mp (Real.coe_toNNReal _ (sq_nonneg σ))
  rwa [inner_zero_right, hlin, hnn] at hmap

/-- Concrete Sine-Gordon residual-bias witness on $E = \mathbb{R}^1$: for $f(y) = y_0$,
$x = (\pi / 2)$, $g = 0$, $\sigma = 1$, and $K = 1$, the exact loss equals $1$, whereas
$\mathbb{E}[L_r^{(1)}] = e^{-1} \neq 1$ and $\mathbb{E}[L_r^{(0)}] = \frac{1 + e^{-2}}{2}$. -/
theorem mseDebiasedSineGordonLoss_biased_witness :
    let f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun y _ ↦ y 0
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 2)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let μ := multiGroupGaussianSpace (E := EuclideanSpace ℝ (Fin 1)) 2 1 1
    let ν := iidGaussianBatchSpace (E := EuclideanSpace ℝ (Fin 1)) 1 1
    exactSineGordonNonlinLoss 1 f g x () = 1 ∧
      ∫ w, mseDebiasedSineGordonLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ =
        Real.exp (-1) ∧
      ∫ b, biasedSineGordonLoss f g x () b ∂ν = (1 + Real.exp (-2)) / 2 ∧
      ∫ w, mseDebiasedSineGordonLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ ≠
        exactSineGordonNonlinLoss 1 f g x () ∧
      ∫ w, mseDebiasedSineGordonLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ <
        ∫ b, biasedSineGordonLoss f g x () b ∂ν := by
  intro f x g μ ν
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hf0 : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 = ⟪e0, y⟫_ℝ := fun y ↦ by
    simp [e0, EuclideanSpace.inner_single_left]
  have hx0 : ⟪e0, x⟫_ℝ = Real.pi / 2 := by
    dsimp only [e0, x]; rw [EuclideanSpace.inner_single_right]; simp
  have hsm : smoothedModel 1 f () x = Real.pi / 2 := by
    have heq : (fun y ↦ f y ()) = fun y ↦ 0 + ⟪e0, y⟫_ℝ := funext fun y ↦ by simp [f, hf0]
    rw [smoothedModel_apply, heq, gaussianSmooth_const_add_inner, zero_add, hx0]
  have hexact : exactSineGordonNonlinLoss 1 f g x () = 1 := by
    rw [exactSineGordonNonlinLoss_def, hsm]; simp [g]
  have hf_meas : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) ()) (centeredGaussian 1) := by
    have hlin : (fun δ₀ ↦ f (x + δ₀) ()) = fun δ₀ ↦ ⟪e0, x + δ₀⟫_ℝ :=
      funext fun δ₀ ↦ by simp [f, hf0]
    rw [hlin]; exact (continuous_const.inner (continuous_const_add x)).aestronglyMeasurable
  have hmc_eq : ∀ b : Fin 1 → EuclideanSpace ℝ (Fin 1),
      mcSmoothedValue f x () b = Real.pi / 2 + b 0 0 := fun b ↦ by
    simp [mcSmoothedValue_apply, f, hf0, inner_add_right, hx0]
  have hsin_pi2 : ∀ t : ℝ, Real.sin (Real.pi / 2 + t) = Real.cos t := fun t ↦ by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hproj : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hmp := measurePreserving_eval
    (fun _ : Fin 1 ↦ centeredGaussian (E := EuclideanSpace ℝ (Fin 1)) 1) 0
  have hpush : ∀ (ψ : ℝ → ℝ), Continuous ψ →
      ∫ b : Fin 1 → EuclideanSpace ℝ (Fin 1), ψ (b 0 0) ∂ν =
        ∫ t : ℝ, ψ t ∂(gaussianReal 0 1) := fun ψ hψ ↦ by
    have hν : ν = Measure.pi fun _ : Fin 1 ↦ centeredGaussian (E := EuclideanSpace ℝ (Fin 1)) 1 :=
      iidGaussianBatchSpace_def 1 1
    let eval0 : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := fun b ↦ b 0
    have hev0 : AEMeasurable eval0 ν := (measurable_pi_apply (0 : Fin 1)).aemeasurable
    have hae1 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ψ (z 0))
        (Measure.map eval0 ν) := by
      change AEStronglyMeasurable _ (Measure.map (Function.eval 0) ν)
      rw [hν, hmp.map_eq]; exact (hψ.comp hproj).aestronglyMeasurable
    have h1 := integral_map hev0 hae1
    change ∫ z : EuclideanSpace ℝ (Fin 1), ψ (z 0) ∂(Measure.map (Function.eval 0) ν) = _ at h1
    conv_lhs at h1 => rw [hν, hmp.map_eq]
    have hae2 : AEStronglyMeasurable ψ (Measure.map (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (centeredGaussian 1)) := by
      rw [map_eval_zero_centeredGaussian_fin1 1]; exact hψ.aestronglyMeasurable
    have h2 := integral_map hproj.aemeasurable hae2
    rw [map_eval_zero_centeredGaussian_fin1 1] at h2
    have hnn : (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [hnn] at h2
    exact h1.symm.trans h2.symm
  have hcos_mean : ∫ b, Real.sin (mcSmoothedValue f x () b) ∂ν = Real.exp (-1 / 2) := by
    have heq : (fun b : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ Real.sin (mcSmoothedValue f x () b)) =
        fun b : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ Real.cos (b 0 0) :=
      funext fun b ↦ by rw [hmc_eq b, hsin_pi2]
    rw [heq, hpush Real.cos Real.continuous_cos]
    simpa using TauCeti.Probability.integral_cos_gaussianReal 1
  have hm_eq : ∫ w, mseDebiasedSineGordonLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ =
      Real.exp (-1) := by
    have hδ := isMultiGroupIIDGaussian_eval (E := EuclideanSpace ℝ (Fin 1)) 2 1 1
    rw [show μ = multiGroupGaussianSpace 2 1 1 from rfl,
      integral_mseDebiasedSineGordonLoss_eq hδ f g x () hf_meas]
    have hb0 := isMultiGroupIIDGaussian_batch_sg hδ 0
    have hae_map : AEStronglyMeasurable (fun b : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        Real.sin (mcSmoothedValue f x () b))
        (Measure.map (fun (w : Fin 2 × Fin 1 → EuclideanSpace ℝ (Fin 1)) i ↦ w (0, i)) μ) := by
      rw [show μ = multiGroupGaussianSpace 2 1 1 from rfl, isIIDGaussianBatch_map_eq_sg hb0]
      exact Real.continuous_sin.comp_aestronglyMeasurable
        (aemeasurable_mcSmoothedValue_sg (isIIDGaussianBatch_eval 1 1) f x () hf_meas)
    have hmap : ∫ w, Real.sin (mcSmoothedValue f x () (fun i ↦ w (0, i))) ∂μ =
        Real.exp (-1 / 2) := by
      rw [← integral_map (isIIDGaussianBatch_aemeasurable_vec_sg hb0) hae_map,
        isIIDGaussianBatch_map_eq_sg hb0, hcos_mean]
    rw [hmap, show g x = 0 from rfl, sub_zero, ← Real.exp_nat_mul]; norm_num
  have hb_eq : ∫ b, biasedSineGordonLoss f g x () b ∂ν = (1 + Real.exp (-2)) / 2 := by
    have heq_b : (fun b : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ biasedSineGordonLoss f g x () b) =
        fun b : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ (1 + Real.cos (2 * b 0 0)) / 2 :=
      funext fun b ↦ by
        rw [biasedSineGordonLoss_def, hmc_eq b, hsin_pi2, show g x = 0 from rfl, sub_zero]
        linarith [Real.cos_two_mul (b 0 0)]
    rw [heq_b, hpush (fun t ↦ (1 + Real.cos (2 * t)) / 2) (by fun_prop)]
    have hi : Integrable (fun t : ℝ ↦ Real.cos (2 * t)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    simp_rw [add_div]
    rw [integral_add (integrable_const _) (hi.div_const 2), integral_const, integral_div,
      TauCeti.Probability.integral_cos_gaussianReal 2]
    norm_num
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt2 : Real.exp (-1) < (1 + Real.exp (-2)) / 2 := by
    have hsq : 0 < (1 - Real.exp (-1)) ^ 2 := sq_pos_of_pos (by linarith)
    have hexp2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  exact ⟨hexact, hm_eq, hb_eq, by rw [hm_eq, hexact]; exact hlt1.ne,
    by rw [hm_eq, hb_eq]; exact hlt2⟩

end BorelSG

/-- Quantitative $O(1/\sqrt{K})$ bound on the residual Sine-Gordon bias of
`mseDebiasedSineGordonLoss` (`unbiased1`) for any $K > 0$ and $L^2$ model $f$:
$|\mathbb{E}[L_r^{(1)}(\theta)] - L_r(\theta)| \le
2 (1 + |g(x)|) \sqrt{\mathrm{Var}_{\delta_0}[f(x+\delta_0;\theta)] / K}$. -/
theorem abs_integral_mseDebiasedSineGordonLoss_sub_le [BorelSpace E] {K : ℕ} (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    |∫ ω, mseDebiasedSineGordonLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ -
        exactSineGordonNonlinLoss σ f g x θ| ≤
      2 * (1 + |g x|) *
        √(ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) / K) := by
  have hb0 := isMultiGroupIIDGaussian_batch_sg hδ 0
  have hf_ae := hf.aestronglyMeasurable
  rw [integral_mseDebiasedSineGordonLoss_eq hδ f g x θ hf_ae, exactSineGordonNonlinLoss_def]
  set S : Ω → ℝ := fun ω ↦ Real.sin (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω))
  set U : Ω → ℝ := fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 0 i ω)
  set μ_K : ℝ := ∫ ω, S ω ∂μ
  set u₀ : ℝ := smoothedModel σ f θ x
  set s₀ : ℝ := Real.sin u₀
  have hS_lp : MemLp S 2 μ := memLp_sin_mcSmoothedValue hb0 f x θ hf_ae
  have hS_int : Integrable S μ := hS_lp.integrable one_le_two
  have hμK_abs : |μ_K| ≤ 1 := by
    calc |∫ ω, S ω ∂μ| ≤ ∫ ω, |S ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_mono hS_int.abs (integrable_const 1) fun ω ↦ Real.abs_sin_le_one _
      _ = 1 := by simp
  have hs₀_abs : |s₀| ≤ 1 := Real.abs_sin_le_one u₀
  have hsum_abs : |μ_K + s₀ - 2 * g x| ≤ 2 * (1 + |g x|) := by
    calc |μ_K + s₀ - 2 * g x|
        ≤ |μ_K + s₀| + |2 * g x| := abs_sub _ _
      _ ≤ (|μ_K| + |s₀|) + 2 * |g x| := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 1 + 1 + 2 * |g x| := by linarith
      _ = 2 * (1 + |g x|) := by ring
  have hU_int : Integrable U μ := by
    have hδ' := (isIIDGaussianBatch_iff σ (δ 0) μ).mp hb0
    have hsum : Integrable (fun ω ↦ ∑ i : Fin K, f (x + δ 0 i ω) θ) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ by
        have hm : Integrable (fun δ₀ ↦ f (x + δ₀) θ) (Measure.map (δ 0 i) μ) := by
          rw [(hδ'.2 i).2]; exact hf.integrable one_le_two
        exact (integrable_map_measure hm.aestronglyMeasurable (hδ'.2 i).1).mp hm
    simpa [U, mcSmoothedValue_apply] using hsum.const_mul (K : ℝ)⁻¹
  have hU_lp : MemLp U 2 μ := by
    have hδ' := (isIIDGaussianBatch_iff σ (δ 0) μ).mp hb0
    have hae_i : ∀ i : Fin K, MemLp (fun ω ↦ f (x + δ 0 i ω) θ) 2 μ := fun i ↦ by
      have hm : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (Measure.map (δ 0 i) μ) := by
        rw [(hδ'.2 i).2]; exact hf
      exact hm.comp_of_map (hδ'.2 i).1
    have hsum : MemLp (fun ω ↦ ∑ i : Fin K, f (x + δ 0 i ω) θ) 2 μ :=
      memLp_sum_finset_sg Finset.univ (f := fun i ω ↦ f (x + δ 0 i ω) θ) fun i _ ↦ hae_i i
    simpa [U, mcSmoothedValue_apply] using hsum.const_mul (K : ℝ)⁻¹
  have hU_mean : ∫ ω, U ω ∂μ = u₀ :=
    integral_mcSmoothedValue_of_integrable hK hb0 f x θ (hf.integrable one_le_two)
  have hU_var : ∫ ω, (U ω - u₀) ^ 2 ∂μ =
      ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) / K := by
    have hv := variance_mcSmoothedValue_of_memLp hK hb0 f x θ hf
    rw [ProbabilityTheory.variance_eq_integral hU_lp.aestronglyMeasurable.aemeasurable,
      hU_mean] at hv
    simpa [U, div_eq_inv_mul] using hv
  have hdiff_abs : |μ_K - s₀| ≤
      √(ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) / K) := by
    have h1 : |μ_K - s₀| = |∫ ω, (S ω - s₀) ∂μ| := by
      rw [integral_sub hS_int (integrable_const s₀), integral_const]; simp [μ_K]
    have h2 : |∫ ω, (S ω - s₀) ∂μ| ≤ ∫ ω, |U ω - u₀| ∂μ :=
      abs_integral_le_integral_abs.trans
        (integral_mono (hS_int.sub (integrable_const s₀)).abs (hU_int.sub (integrable_const u₀)).abs
          fun ω ↦ Real.abs_sin_sub_sin_le (U ω) u₀)
    have hcs : (∫ ω, |U ω - u₀| ∂μ) ^ 2 ≤ ∫ ω, (U ω - u₀) ^ 2 ∂μ := by
      have habs_lp : MemLp (fun ω ↦ |U ω - u₀|) 2 μ := (hU_lp.sub (memLp_const u₀)).norm
      have hv_nn : 0 ≤ ProbabilityTheory.variance (fun ω ↦ |U ω - u₀|) μ :=
        ProbabilityTheory.variance_nonneg _ μ
      have hv_eq := ProbabilityTheory.variance_eq_sub habs_lp
      have hsq_eq : (fun ω ↦ |U ω - u₀|) ^ 2 = fun ω ↦ (U ω - u₀) ^ 2 := by
        ext ω; simp [sq_abs]
      rw [hsq_eq] at hv_eq
      change ProbabilityTheory.variance (fun ω ↦ |U ω - u₀|) μ =
        ∫ ω, (U ω - u₀) ^ 2 ∂μ - (∫ ω, |U ω - u₀| ∂μ) ^ 2 at hv_eq
      linarith
    calc |μ_K - s₀| ≤ ∫ ω, |U ω - u₀| ∂μ := h1 ▸ h2
      _ ≤ √(∫ ω, (U ω - u₀) ^ 2 ∂μ) := Real.le_sqrt_of_sq_le hcs
      _ = √(ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) / K) := by
          rw [hU_var]
  have hfac : (μ_K - g x) ^ 2 - (s₀ - g x) ^ 2 = (μ_K - s₀) * (μ_K + s₀ - 2 * g x) := by ring
  rw [hfac, abs_mul]
  exact (mul_le_mul hdiff_abs hsum_abs (abs_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

/-- Asymptotic unbiasedness of `mseDebiasedSineGordonLoss` (`unbiased1`) as the Monte Carlo
sample size $K \to \infty$ (backing Section 4.3 / Appendix B.4). -/
theorem tendsto_integral_mseDebiasedSineGordonLoss [BorelSpace E] (σ : ℝ) (f : E → Θ → ℝ)
    (g : E → ℝ) (x : E) (θ : Θ) (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    Tendsto (fun K : ℕ ↦
        ∫ w : Fin 2 × Fin K → E, mseDebiasedSineGordonLoss f g x θ
          (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂(multiGroupGaussianSpace 2 K σ))
      atTop (𝓝 (exactSineGordonNonlinLoss σ f g x θ)) := by
  let v := ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)
  let C : ℝ := 2 * (1 + |g x|)
  have hlim_rad : Tendsto (fun K : ℕ ↦ v / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun K : ℕ ↦ C * √(v / (K : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero, Real.sqrt_zero] using (hlim_rad.sqrt).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun K ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with K hK
  exact abs_integral_mseDebiasedSineGordonLoss_sub_le hK (isMultiGroupIIDGaussian_eval 2 K σ)
    f g x θ hf

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- No polynomial on $\mathbb{R}$ agrees with `Real.sin` on `[a, ∞)`. -/
theorem sin_not_polynomial (P : Polynomial ℝ) (a : ℝ) : ∃ t ≥ a, Real.sin t ≠ P.eval t := by
  by_cases hdeg : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    obtain ⟨n, hn⟩ := exists_nat_ge (a / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hle : a ≤ (n : ℝ) * (2 * Real.pi) := by have := (div_le_iff₀' h2pi).mp hn; linarith
    have hsin0 : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    by_cases h0 : P.coeff 0 = 0
    · refine ⟨(n : ℝ) * (2 * Real.pi) + Real.pi / 2, by linarith [Real.pi_pos], ?_⟩
      have hsin1 : Real.sin ((n : ℝ) * (2 * Real.pi) + Real.pi / 2) = 1 := by
        rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
          Real.cos_nat_mul_two_pi]; ring
      rw [hsin1, Polynomial.eval_C, h0]; norm_num
    · refine ⟨(n : ℝ) * (2 * Real.pi), hle, ?_⟩
      rw [hsin0, Polynomial.eval_C]; exact fun h ↦ h0 h.symm
  · have hpos : 0 < P.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have hlim : Tendsto (fun t : ℝ ↦ |P.eval t|) atTop atTop :=
      Polynomial.tendsto_abv_atTop (abs : ℝ → ℝ) P hpos
        (tendsto_atTop_mono (fun t ↦ le_abs_self t) tendsto_id)
    obtain ⟨t, ht_gt, ht_ge⟩ := ((tendsto_atTop.mp hlim 2).and (eventually_ge_atTop a)).exists
    exact ⟨t, ht_ge, fun h ↦ by have := Real.abs_sin_le_one t; rw [h] at this; linarith⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- No finite-order `exactOrderNLoss` factorization over affine estimators can reproduce
`exactSineGordonNonlinLoss` across constant scalar amplitudes $c \in \mathbb{R}$, formalizing why
a finite-group `unbiased2` loss does not exist for Sine-Gordon (Section 4.3, Table 5,
Appendix B.4). -/
theorem not_exists_multilinear_orderN_sineGordon (n : ℕ) (a b : Fin n → ℝ) (target : ℝ) :
    ∃ c : ℝ,
      exactOrderNLoss (fun m (_ : Unit) ↦ a m * c + b m) target () ≠
        (Real.sin c - target) ^ 2 := by
  let P : Polynomial ℝ := ∏ m : Fin n, (Polynomial.C (b m) + Polynomial.C (a m) * Polynomial.X)
  have hP : ∀ c : ℝ, ∏ m : Fin n, (a m * c + b m) = P.eval c := fun c ↦ by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun m _ ↦ add_comm _ _
  by_cases hdeg : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hP
    by_cases h0 : (P.coeff 0 - target) ^ 2 = target ^ 2
    · by_cases h1 : (P.coeff 0 - target) ^ 2 = (1 - target) ^ 2
      · refine ⟨-(Real.pi / 2), ?_⟩
        rw [exactOrderNLoss_def, hP, Polynomial.eval_C, Real.sin_neg, Real.sin_pi_div_two]
        intro hbad
        have ht : target = 0 := by linarith [h1.symm.trans hbad]
        rw [ht] at h0 h1; linarith
      · refine ⟨Real.pi / 2, ?_⟩
        rw [exactOrderNLoss_def, hP, Polynomial.eval_C, Real.sin_pi_div_two]; exact h1
    · refine ⟨0, ?_⟩
      rw [exactOrderNLoss_def, hP, Polynomial.eval_C, Real.sin_zero, zero_sub, neg_sq]; exact h0
  · have hpos : 0 < P.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have hlim : Tendsto (fun c : ℝ ↦ |P.eval c|) atTop atTop :=
      Polynomial.tendsto_abv_atTop (abs : ℝ → ℝ) P hpos
        (tendsto_atTop_mono (fun c ↦ le_abs_self c) tendsto_id)
    obtain ⟨c, hc⟩ := (tendsto_atTop.mp hlim (2 + 2 * |target|)).exists
    refine ⟨c, ?_⟩; rw [exactOrderNLoss_def, hP]; intro heq
    have hdiff : |P.eval c - target| ≥ |P.eval c| - |target| := abs_sub_abs_le_abs_sub _ _
    have hs : |Real.sin c - target| ≤ 1 + |target| :=
      (abs_sub _ _).trans (add_le_add (Real.abs_sin_le_one c) le_rfl)
    have hsq1 : (1 + |target|) ^ 2 < (P.eval c - target) ^ 2 := by
      rw [← sq_abs (P.eval c - target)]
      exact sq_lt_sq' (by linarith [abs_nonneg target]) (by linarith)
    have hsq2 : (Real.sin c - target) ^ 2 ≤ (1 + |target|) ^ 2 := by
      rw [← sq_abs (Real.sin c - target)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin c - target), abs_nonneg target]) hs
    linarith

end SineGordon

end Papers.arxiv_2311_15283
