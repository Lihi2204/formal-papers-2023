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

public import Papers.arxiv_2311_15283.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Two-Group MSE Loss and Gradient Debiasing for Randomized-Smoothing PINNs

Formalization of Subsection 4.1 (*Bias from the Mean Square Error Loss Function*) and Appendix A.1
(*Proof of Theorem 4.1*) of Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George Em Karniadakis, and
Kenji Kawaguchi, *Bias-Variance Trade-Off in Physics-Informed Neural Networks with Randomized
Smoothing for High-Dimensional PDEs*, `arXiv:2311.15283`
(`main.tex`, lines 158–201 and 632–664), verified under standard
Lean axioms.

## Main declarations

- **Single-batch MSE bias & witness**: `integral_mcSmoothedValue_of_integrable`,
  `variance_mcSmoothedValue_of_memLp`, `integral_biasedBoundaryLoss_eq`,
  `exactBoundaryLoss_le_integral_biasedBoundaryLoss`,
  `exactBoundaryLoss_lt_integral_biasedBoundaryLoss`, `biasedBoundaryLoss_inner_strict_bias`.
- **Theorem 4.1 (two-group MSE loss & gradient debiasing)**: `hasFDerivAt_smoothedModel`,
  `integral_mseDebiasedSqLoss_eq`, `integral_fderiv_mseDebiasedSqLoss_eq`,
  `integral_debiasedBoundaryLoss_eq`, `integral_fderiv_debiasedBoundaryLoss_eq`,
  `integral_gradient_debiasedBoundaryLoss_eq`.
- **Linear PDE residual debiasing & Appendix A.1 proof-step discrepancy**:
  `integral_mseDebiasedSqLoss_linearPde_eq`, `appendix_a1_interchange_sq_erratum`.

## Source correspondence

- `main.tex`: Subsection 4.1 (`\label{thm:unbiased1}`,
  lines 158–201) and Appendix A.1 (`\label{appendix:A}`, lines 632–664).

## Formalization Notes

In Appendix A.1 (line 659 of `main.tex`, `arXiv:2311.15283`), the
intermediate proof step writes
$2\mathbb{E}_\delta[f(x+\delta;\theta)-g(x)]\,
\mathbb{E}_\delta[\partial_\theta(f(x+\delta;\theta)-g(x))]
= \mathbb{E}_\delta[\partial_\theta(f(x+\delta;\theta)-g(x))^2]$. Because squaring and taking
expectation do not commute, this intermediate equality fails even on $f(y;\theta) = \theta y_0$
at $x = 0$, $g = 0$, $\sigma = 1$, $\theta = 1$, where the product of expectations and
$\partial_\theta L_b(1)$ both equal $0$ while
$\mathbb{E}_\delta[\partial_\theta(f(\delta;\theta))^2] = 2$
(`appendix_a1_interchange_sq_erratum`). Theorem 4.1 itself holds unconditionally by applying the
chain rule directly to $L_b(\theta) = (\mathbb{E}_\delta[f(x+\delta;\theta)] - g(x))^2$.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Laplacian NeuralNetwork PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_15283

/-! ### 1. Centered-Gaussian Moments and Two-Group Product-Measure Bridges -/

section GaussianBatchHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem memLp_sum_finset {ι α V : Type*} [NormedAddCommGroup V] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → V}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have heq : (fun a ↦ ∑ i ∈ insert j t, f i a) =
        fun a ↦ f j a + ∑ i ∈ t, f i a := by ext a; exact Finset.sum_insert hj
    rw [heq]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_centeredGaussian_id (σ : ℝ) :
    ∫ δ₀ : E, δ₀ ∂(centeredGaussian σ) = 0 := by
  have h1 : HasPolynomialGrowth (fun _ : E ↦ (1 : ℝ)) :=
    ⟨2, 0, by positivity, fun _ ↦ by simp; norm_num⟩
  have hid : ∫ z : E, z ∂(stdGaussian E) = 0 := by
    have h := gradient_gaussianSmooth (E := E) zero_lt_one aestronglyMeasurable_const h1 0
    have hsm : Optimization.gaussianSmooth (1 : ℝ) (fun _ : E ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext y; exact Optimization.gaussianSmooth_const 1 1 y
    have hgrad0 : gradient (fun _ : E ↦ (1 : ℝ)) 0 = 0 := by
      rw [gradient, fderiv_const_apply, map_zero]
    rw [hsm, hgrad0] at h
    have hst : (fun z : E ↦ steinGradIntegrand 1 (fun _ : E ↦ (1 : ℝ)) 0 z) = fun z ↦ z := by
      ext z; simp [steinGradIntegrand_apply]
    rw [hst] at h
    exact h.symm
  rw [centeredGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_smul σ (fun z : E ↦ z), hid, smul_zero]

private theorem integrable_centeredGaussian_id (σ : ℝ) :
    Integrable (fun δ₀ : E ↦ δ₀) (centeredGaussian σ) := by
  have h1 : HasPolynomialGrowth (fun _ : E ↦ (1 : ℝ)) :=
    ⟨2, 0, by positivity, fun _ ↦ by simp; norm_num⟩
  rw [centeredGaussian_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  have hst : (fun z : E ↦ steinGradIntegrand 1 (fun _ : E ↦ (1 : ℝ)) 0 z) = fun z ↦ z := by
    ext z; simp [steinGradIntegrand_apply]
  have hid : Integrable (fun z : E ↦ z) (stdGaussian E) := by
    rw [← hst]
    exact h1.integrable_steinGradIntegrand aestronglyMeasurable_const 1 0
  exact hid.smul σ

private theorem integrable_and_integral_inner_smul_centeredGaussian (σ : ℝ) (u : E) :
    Integrable (fun δ₀ : E ↦ ⟪u, δ₀⟫_ℝ • δ₀) (centeredGaussian σ) ∧
      ∫ δ₀ : E, ⟪u, δ₀⟫_ℝ • δ₀ ∂(centeredGaussian σ) = (σ ^ 2) • u := by
  have hsc : Integrable (fun z : E ↦ steinScoreTwo z u) (stdGaussian E) :=
    (ContinuousLinearMap.apply ℝ E u).integrable_comp integrable_steinScoreTwo_stdGaussian
  have hsc0 : ∫ z : E, steinScoreTwo z u ∂(stdGaussian E) = 0 := by
    simpa [integral_steinScoreTwo_stdGaussian] using
      (ContinuousLinearMap.apply ℝ E u).integral_comp_comm
        (integrable_steinScoreTwo_stdGaussian (E := E))
  have hstd_eq : (fun z : E ↦ ⟪z, u⟫_ℝ • z) = fun z ↦ steinScoreTwo z u + u := by
    ext z; simp [steinScoreTwo_apply]
  have hstd_int : Integrable (fun z : E ↦ ⟪z, u⟫_ℝ • z) (stdGaussian E) := by
    rw [hstd_eq]; exact hsc.add (integrable_const u)
  have hstd_val : ∫ z : E, ⟪z, u⟫_ℝ • z ∂(stdGaussian E) = u := by
    rw [hstd_eq, integral_add hsc (integrable_const u), hsc0, integral_const]; simp
  have heq : (fun z : E ↦ ⟪u, σ • z⟫_ℝ • (σ • z)) =
      fun z : E ↦ (σ ^ 2) • (⟪z, u⟫_ℝ • z) := by
    ext z
    rw [real_inner_smul_right, real_inner_comm, smul_smul, smul_smul]; ring_nf
  refine ⟨?_, ?_⟩
  · rw [centeredGaussian_def, integrable_map_measure (by fun_prop) (by fun_prop)]
    change Integrable (fun z : E ↦ ⟪u, σ • z⟫_ℝ • (σ • z)) (stdGaussian E)
    rw [heq]; exact hstd_int.smul (σ ^ 2)
  · rw [centeredGaussian_def, integral_map (by fun_prop) (by fun_prop)]
    change ∫ z : E, ⟪u, σ • z⟫_ℝ • (σ • z) ∂(stdGaussian E) = (σ ^ 2) • u
    rw [heq, integral_smul, hstd_val]

private theorem integrable_and_integral_inner_sq_centeredGaussian (σ : ℝ) (u : E) :
    Integrable (fun δ₀ : E ↦ ⟪u, δ₀⟫_ℝ ^ 2) (centeredGaussian σ) ∧
      ∫ δ₀ : E, ⟪u, δ₀⟫_ℝ ^ 2 ∂(centeredGaussian σ) = σ ^ 2 * ‖u‖ ^ 2 := by
  have hm := integrable_and_integral_inner_smul_centeredGaussian σ u
  have heq : (fun δ₀ : E ↦ (innerSL ℝ u) (⟪u, δ₀⟫_ℝ • δ₀)) = fun δ₀ ↦ ⟪u, δ₀⟫_ℝ ^ 2 := by
    ext δ₀; simp [sq]
  refine ⟨by have h := (innerSL ℝ u).integrable_comp hm.1; rwa [heq] at h, ?_⟩
  have h := (innerSL ℝ u).integral_comp_comm hm.1
  rw [heq, hm.2] at h
  simpa [real_inner_smul_right, real_inner_self_eq_norm_sq] using h

private theorem integrable_and_integral_norm_sq_centeredGaussian (σ : ℝ) :
    Integrable (fun δ₀ : E ↦ ‖δ₀‖ ^ 2) (centeredGaussian σ) ∧
      ∫ δ₀ : E, ‖δ₀‖ ^ 2 ∂(centeredGaussian σ) = σ ^ 2 * (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : (fun δ₀ : E ↦ ‖δ₀‖ ^ 2) = fun δ₀ ↦ ∑ j, ⟪b j, δ₀⟫_ℝ ^ 2 := by
    ext δ₀; rw [← b.sum_sq_norm_inner_right δ₀]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  refine ⟨by rw [hsum]; exact integrable_finsetSum _ fun j _ ↦
    (integrable_and_integral_inner_sq_centeredGaussian σ (b j)).1, ?_⟩
  rw [centeredGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun z : E ↦ ‖σ • z‖ ^ 2) = fun z ↦ σ ^ 2 * ‖z‖ ^ 2 := by
    ext z; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq, integral_const_mul, Optimization.integral_norm_sq_stdGaussian]

private theorem smoothedModel_eq_integral_centeredGaussian_of_ae {Θ : Type*} (σ : ℝ)
    (f : E → Θ → ℝ) (θ : Θ) (x : E)
    (hf : AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    smoothedModel σ f θ x = ∫ δ₀, f (x + δ₀) θ ∂(centeredGaussian σ) := by
  rw [centeredGaussian_def] at hf ⊢
  rw [smoothedModel_apply, Optimization.gaussianSmooth_def, integral_map (by fun_prop) hf]

omit [BorelSpace E] in
private theorem isIIDGaussianBatch_map_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    Measure.map (fun ω (i : Fin K) ↦ δ i ω) μ = iidGaussianBatchSpace K σ := by
  rw [isIIDGaussianBatch_iff] at hδ
  rw [hδ.1.map_fun_eq_pi_map (fun i ↦ (hδ.2 i).1), iidGaussianBatchSpace_def]
  exact congrArg Measure.pi (funext fun i ↦ (hδ.2 i).2)

omit [BorelSpace E] in
private theorem isIIDGaussianBatch_aemeasurable_vec {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    AEMeasurable (fun ω (i : Fin K) ↦ δ i ω) μ :=
  AEMeasurable.of_eval fun i ↦ ((isIIDGaussianBatch_iff σ δ μ).mp hδ |>.2 i).1

omit [BorelSpace E] in
private theorem isMultiGroupIIDGaussian_batch {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (g : Fin m) :
    IsIIDGaussianBatch σ (δ g) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  rw [isIIDGaussianBatch_iff]
  have hinj : Function.Injective (fun i : Fin K ↦ (g, i)) :=
    fun _ _ hij ↦ (Prod.ext_iff.mp hij).2
  have hp : iIndepFun (fun i ↦ Function.uncurry δ (g, i)) μ := hδ'.1.precomp hinj
  exact ⟨hp, fun i ↦ hδ'.2 g i⟩

private theorem isMultiGroupIIDGaussian_map_curry_eq {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    Measure.map (fun ω (g : Fin m) (i : Fin K) ↦ δ g i ω) μ =
      Measure.pi (fun _ : Fin m ↦ iidGaussianBatchSpace K σ) := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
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
  have hcomp : Function.curry ∘ (fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) =
      fun ω (g : Fin m) (i : Fin K) ↦ δ g i ω := rfl
  rw [← hcomp, ← hmc.aemeasurable.map_map_of_aemeasurable hunc_aem, hunc_map, ← hπ_unc,
    Measure.map_map hmc hmu]
  have hid : Function.curry ∘ (Function.uncurry : (Fin m → Fin K → E) → Fin m × Fin K → E) =
      id := rfl
  rw [hid, Measure.map_id]

private theorem isMultiGroupIIDGaussian_iIndepFun_batch {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    iIndepFun (fun (g : Fin m) ω (i : Fin K) ↦ δ g i ω) μ := by
  have haem : ∀ g : Fin m, AEMeasurable (fun ω (i : Fin K) ↦ δ g i ω) μ :=
    fun g ↦ isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g)
  rw [iIndepFun_iff_map_fun_eq_pi_map haem, isMultiGroupIIDGaussian_map_curry_eq hδ]
  exact congrArg Measure.pi (funext fun g ↦
    (isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g)).symm)

private theorem isMultiGroupIIDGaussian_map_pair_eq {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    {g₁ g₂ : Fin m} (hg : g₁ ≠ g₂) :
    Measure.map (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ =
      (iidGaussianBatchSpace K σ).prod (iidGaussianBatchSpace K σ) := by
  have hind := (isMultiGroupIIDGaussian_iIndepFun_batch hδ).indepFun hg
  have haem1 := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g₁)
  have haem2 := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g₂)
  rw [(indepFun_iff_map_prod_eq_prod_map_map haem1 haem2).mp hind,
    isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g₁),
    isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g₂)]

omit [BorelSpace E] in
private theorem integrable_batch_avg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {ψ : E → V}
    (hψ : Integrable ψ (centeredGaussian σ)) :
    Integrable (fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (δ i ω)) μ := by
  rw [isIIDGaussianBatch_iff] at hδ
  refine (integrable_finsetSum _ fun i _ ↦ ?_).smul (K : ℝ)⁻¹
  have hmap : Integrable ψ (Measure.map (δ i) μ) := by rwa [(hδ.2 i).2]
  exact (integrable_map_measure hmap.aestronglyMeasurable (hδ.2 i).1).mp hmap

omit [BorelSpace E] in
private theorem integral_batch_avg_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {ψ : E → V}
    (hψ : Integrable ψ (centeredGaussian σ)) :
    ∫ ω, (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (δ i ω) ∂μ = ∫ δ₀, ψ δ₀ ∂(centeredGaussian σ) := by
  rw [isIIDGaussianBatch_iff] at hδ
  have hi : ∀ i : Fin K, Integrable (fun ω ↦ ψ (δ i ω)) μ := fun i ↦ by
    have hmap : Integrable ψ (Measure.map (δ i) μ) := by rwa [(hδ.2 i).2]
    exact (integrable_map_measure hmap.aestronglyMeasurable (hδ.2 i).1).mp hmap
  have hval : ∀ i : Fin K, ∫ ω, ψ (δ i ω) ∂μ = ∫ δ₀, ψ δ₀ ∂(centeredGaussian σ) := fun i ↦ by
    have hae : AEStronglyMeasurable ψ (Measure.map (δ i) μ) := by
      rw [(hδ.2 i).2]; exact hψ.aestronglyMeasurable
    rw [← integral_map (hδ.2 i).1 hae, (hδ.2 i).2]
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hi i]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ K, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]

private theorem integral_pair_batch_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℝ} {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    {g₁ g₂ : Fin m} (hg : g₁ ≠ g₂) {α : (Fin K → E) → ℝ} {β : (Fin K → E) → V}
    (hα : Integrable α (iidGaussianBatchSpace K σ))
    (hβ : Integrable β (iidGaussianBatchSpace K σ)) :
    Integrable (fun ω ↦ α (fun i ↦ δ g₁ i ω) • β (fun i ↦ δ g₂ i ω)) μ ∧
      ∫ ω, α (fun i ↦ δ g₁ i ω) • β (fun i ↦ δ g₂ i ω) ∂μ =
        (∫ ω, α (fun i ↦ δ g₁ i ω) ∂μ) • ∫ ω, β (fun i ↦ δ g₂ i ω) ∂μ := by
  have hpair_aem : AEMeasurable (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ :=
    (isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g₁)).prodMk
      (isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g₂))
  have hpair_map : Measure.map (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ =
      (iidGaussianBatchSpace K σ).prod (iidGaussianBatchSpace K σ) :=
    isMultiGroupIIDGaussian_map_pair_eq hδ hg
  have hprod_int : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ α p.1 • β p.2)
      ((iidGaussianBatchSpace K σ).prod (iidGaussianBatchSpace K σ)) := hα.smul_prod hβ
  have hm : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ α p.1 • β p.2)
      (Measure.map (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ) := by rwa [hpair_map]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hpair_aem).mp hm, ?_⟩
  have h1 := integral_map hpair_aem hm.aestronglyMeasurable
  rw [hpair_map, integral_prod_smul] at h1
  have hb1 := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g₁)
  have hae1 : AEStronglyMeasurable α (Measure.map (fun ω i ↦ δ g₁ i ω) μ) := by
    rw [hb1]; exact hα.aestronglyMeasurable
  have hpull1 : ∫ b, α b ∂(iidGaussianBatchSpace K σ) =
      ∫ ω, α (fun i ↦ δ g₁ i ω) ∂μ := by
    rw [← hb1, integral_map
      (isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g₁)) hae1]
  have hb2 := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g₂)
  have hae2 : AEStronglyMeasurable β (Measure.map (fun ω i ↦ δ g₂ i ω) μ) := by
    rw [hb2]; exact hβ.aestronglyMeasurable
  have hpull2 : ∫ b, β b ∂(iidGaussianBatchSpace K σ) =
      ∫ ω, β (fun i ↦ δ g₂ i ω) ∂μ := by
    rw [← hb2, integral_map
      (isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g₂)) hae2]
  exact h1.symm.trans (by rw [hpull1, hpull2])

private theorem integral_gradient_of_integral_fderiv {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Θ → ℝ} {G : Θ → ℝ} {θ₀ : Θ}
    (hint : Integrable (fun ω ↦ fderiv ℝ (F ω) θ₀) μ)
    (heq : ∫ ω, fderiv ℝ (F ω) θ₀ ∂μ = fderiv ℝ G θ₀) :
    ∫ ω, gradient (F ω) θ₀ ∂μ = gradient G θ₀ := by
  let L : (Θ →L[ℝ] ℝ) →L[ℝ] Θ := (toDual ℝ Θ).symm.toLinearIsometry.toContinuousLinearMap
  have hgr : ∀ h : Θ → ℝ, gradient h θ₀ = L (fderiv ℝ h θ₀) := fun h ↦ by
    have h1 : (toDual ℝ Θ) (gradient h θ₀) = fderiv ℝ h θ₀ := toDual_gradient
    have h2 := congrArg (toDual ℝ Θ).symm h1
    rw [LinearIsometryEquiv.symm_apply_apply] at h2
    exact h2
  simp_rw [hgr]
  rw [L.integral_comp_comm hint, heq]

end GaussianBatchHelpers

/-! ### 2. Exact Bias of Single-Batch MSE Boundary Loss and Strict-Bias Witness -/

section BoundaryLossBias

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unbiasedness of the $K$-sample Monte Carlo smoothed value estimator `mcSmoothedValue` for
`smoothedModel` under an i.i.d. centered Gaussian batch assuming shift integrability. -/
theorem integral_mcSmoothedValue_of_integrable {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (hf : Integrable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    ∫ ω, mcSmoothedValue f x θ (fun i ↦ δ i ω) ∂μ = smoothedModel σ f θ x := by
  have h := integral_batch_avg_eq (V := ℝ) hK hδ hf
  rw [smoothedModel_eq_integral_centeredGaussian_of_ae σ f θ x hf.aestronglyMeasurable]
  simpa [mcSmoothedValue_apply] using h

/-- Variance scaling $\mathrm{Var}[\widehat{u}(x;\theta;\delta)] = K^{-1}
\mathrm{Var}_{\delta_0}[f(x+\delta_0;\theta)]$ for an i.i.d. centered Gaussian batch under $L^2$
integrability. -/
theorem variance_mcSmoothedValue_of_memLp {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    ProbabilityTheory.variance (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω)) μ =
      (K : ℝ)⁻¹ *
        ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) := by
  have hmap := isIIDGaussianBatch_map_eq hδ
  have hsum_lp : MemLp (fun b : Fin K → E ↦ ∑ i : Fin K, f (x + b i) θ) 2
      (iidGaussianBatchSpace K σ) := by
    rw [iidGaussianBatchSpace_def]
    exact memLp_sum_finset Finset.univ fun i _ ↦
      hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin K ↦ centeredGaussian σ) i)
  have hdef : mcSmoothedValue f x θ =
      fun b : Fin K → E ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + b i) θ := by
    ext b; exact mcSmoothedValue_apply f x θ b
  have hmc_aem : AEMeasurable (mcSmoothedValue f x θ)
      (Measure.map (fun ω (i : Fin K) ↦ δ i ω) μ) := by
    rw [hmap, hdef]; exact (hsum_lp.const_mul (K : ℝ)⁻¹).aestronglyMeasurable.aemeasurable
  have h1 := ProbabilityTheory.variance_map hmc_aem (isIIDGaussianBatch_aemeasurable_vec hδ)
  have hcomp : (mcSmoothedValue f x θ ∘ fun ω (i : Fin K) ↦ δ i ω) =
      fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω) := rfl
  rw [← hcomp, ← h1, hmap, hdef, ProbabilityTheory.variance_const_mul, iidGaussianBatchSpace_def]
  have hpi := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Fin K ↦ centeredGaussian σ)
    (X := fun _ (δ₀ : E) ↦ f (x + δ₀) θ) (fun _ ↦ hf)
  have hsum_eq : (∑ i : Fin K, fun b : Fin K → E ↦ f (x + b i) θ) =
      fun b : Fin K → E ↦ ∑ i : Fin K, f (x + b i) θ := by ext b; simp
  rw [← hsum_eq, hpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp

/-- Exact bias decomposition of the single-batch plug-in boundary loss:
$\mathbb{E}_\delta[L_b^{(0)}(\theta)] = L_b(\theta) +
K^{-1}\mathrm{Var}_{\delta_0}[f(x+\delta_0;\theta)]$. -/
theorem integral_biasedBoundaryLoss_eq {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    ∫ ω, biasedBoundaryLoss f g x θ (fun i ↦ δ i ω) ∂μ =
      exactBoundaryLoss σ f g x θ +
        (K : ℝ)⁻¹ *
          ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) := by
  set U : Ω → ℝ := fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω)
  have hU_lp : MemLp U 2 μ := by
    have hδ' := (isIIDGaussianBatch_iff σ δ μ).mp hδ
    have hsum : MemLp (fun ω ↦ ∑ i : Fin K, f (x + δ i ω) θ) 2 μ :=
      memLp_sum_finset Finset.univ fun i _ ↦ by
        have hm : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (Measure.map (δ i) μ) := by rwa [(hδ'.2 i).2]
        exact hm.comp_of_map (hδ'.2 i).1
    have heqU : U = fun ω ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + δ i ω) θ := by
      ext ω; exact mcSmoothedValue_apply f x θ (fun i ↦ δ i ω)
    rw [heqU]; exact hsum.const_mul (K : ℝ)⁻¹
  have hvar_sub := ProbabilityTheory.variance_eq_sub (hU_lp.sub (memLp_const (g x)))
  have hmean_sub : ∫ ω, (U ω - g x) ∂μ = smoothedModel σ f θ x - g x := by
    rw [integral_sub (hU_lp.integrable one_le_two) (integrable_const (g x)),
      integral_mcSmoothedValue_of_integrable hK hδ f x θ (hf.integrable one_le_two),
      integral_const]
    simp
  have hsq_eq : μ[(fun ω ↦ U ω - g x) ^ 2] =
      ∫ ω, biasedBoundaryLoss f g x θ (fun i ↦ δ i ω) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [biasedBoundaryLoss_apply, U])
  have hvar_sub' : ProbabilityTheory.variance (fun ω ↦ U ω - g x) μ =
      μ[(fun ω ↦ U ω - g x) ^ 2] - (∫ ω, (U ω - g x) ∂μ) ^ 2 := by
    simpa [Pi.sub_def] using hvar_sub
  have hsc := ProbabilityTheory.variance_sub_const hU_lp.aestronglyMeasurable (g x)
  have hsc' : ProbabilityTheory.variance (fun ω ↦ U ω - g x) μ = ProbabilityTheory.variance U μ :=
    by simpa using hsc
  rw [hsc', hsq_eq, hmean_sub, variance_mcSmoothedValue_of_memLp hK hδ f x θ hf] at hvar_sub'
  rw [exactBoundaryLoss_apply]; linarith

/-- Nonnegative upward bias $L_b(\theta) \le \mathbb{E}_\delta[L_b^{(0)}(\theta)]$ of the
single-batch Monte Carlo MSE boundary loss. -/
theorem exactBoundaryLoss_le_integral_biasedBoundaryLoss {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ)
    (x : E) (θ : Θ) (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    exactBoundaryLoss σ f g x θ ≤
      ∫ ω, biasedBoundaryLoss f g x θ (fun i ↦ δ i ω) ∂μ := by
  rw [integral_biasedBoundaryLoss_eq hK hδ f g x θ hf]
  have hnn : 0 ≤ (K : ℝ)⁻¹ *
      ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (ProbabilityTheory.variance_nonneg _ _)
  linarith

/-- Strict upward bias $L_b(\theta) < \mathbb{E}_\delta[L_b^{(0)}(\theta)]$ whenever the
single-sample perturbation $f(x + \delta_0; \theta)$ has positive variance. -/
theorem exactBoundaryLoss_lt_integral_biasedBoundaryLoss {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ)
    (x : E) (θ : Θ) (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ))
    (hvar : 0 < ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    exactBoundaryLoss σ f g x θ <
      ∫ ω, biasedBoundaryLoss f g x θ (fun i ↦ δ i ω) ∂μ := by
  rw [integral_biasedBoundaryLoss_eq hK hδ f g x θ hf]
  have hpos : 0 < (K : ℝ)⁻¹ *
      ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hK)) hvar
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasGradientAt_inner_sub_sq (v : E) (c : ℝ) (θ : E) :
    HasGradientAt (fun θ' : E ↦ (⟪θ', v⟫_ℝ - c) ^ 2) ((2 * (⟪θ, v⟫_ℝ - c)) • v) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun θ' : E ↦ ⟪θ', v⟫_ℝ - c) (innerSL ℝ v) θ := by
    have h1 : HasFDerivAt (fun θ' : E ↦ ⟪v, θ'⟫_ℝ) (innerSL ℝ v) θ :=
      (innerSL ℝ v).hasFDerivAt
    have heq : (fun θ' : E ↦ ⟪v, θ'⟫_ℝ) = fun θ' : E ↦ ⟪θ', v⟫_ℝ := by
      ext θ'; exact real_inner_comm θ' v
    rw [heq] at h1
    simpa using h1.sub_const c
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (⟪θ, v⟫_ℝ - c)) (⟪θ, v⟫_ℝ - c) := by
    simpa using (hasDerivAt_pow 2 (⟪θ, v⟫_ℝ - c))
  refine (hsq.comp_hasFDerivAt θ hlin).congr_fderiv ?_
  ext w
  simp

/-- Concrete strict-bias witness on $f(y; \theta) = \langle \theta, y \rangle_{\mathbb{R}}$: for
every $\theta \neq 0$, $\sigma > 0$, and $K > 0$, the single-batch boundary loss has positive bias
$\sigma^2 \|\theta\|^2 / K > 0$ and its parameter gradient has nonzero bias
$(2\sigma^2 / K)\theta \neq 0$. -/
theorem biasedBoundaryLoss_inner_strict_bias {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) (g : E → ℝ) (x θ : E)
    (hθ : θ ≠ 0) :
    let f : E → E → ℝ := fun y θ' ↦ ⟪θ', y⟫_ℝ
    (∫ ω, biasedBoundaryLoss f g x θ (fun i ↦ δ i ω) ∂μ - exactBoundaryLoss σ f g x θ =
        (σ ^ 2 * ‖θ‖ ^ 2) / (K : ℝ) ∧
      0 < (σ ^ 2 * ‖θ‖ ^ 2) / (K : ℝ)) ∧
    (∫ ω, gradient (fun θ' ↦ biasedBoundaryLoss f g x θ' (fun i ↦ δ i ω)) θ ∂μ -
        gradient (exactBoundaryLoss σ f g x) θ = ((2 * σ ^ 2) / (K : ℝ)) • θ ∧
      ((2 * σ ^ 2) / (K : ℝ)) • θ ≠ 0) := by
  intro f
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hf_lp : MemLp (fun δ₀ : E ↦ f (x + δ₀) θ) 2 (centeredGaussian σ) := by
    have heq : (fun δ₀ : E ↦ f (x + δ₀) θ) = fun δ₀ ↦ ⟪θ, x⟫_ℝ + ⟪θ, δ₀⟫_ℝ := by
      ext δ₀; simp [f, inner_add_right]
    rw [heq]
    exact (memLp_const _).add ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (by simpa using (integrable_and_integral_inner_sq_centeredGaussian σ θ).1))
  have hvar_single : ProbabilityTheory.variance (fun δ₀ : E ↦ f (x + δ₀) θ)
      (centeredGaussian σ) = σ ^ 2 * ‖θ‖ ^ 2 := by
    have heq : (fun δ₀ : E ↦ f (x + δ₀) θ) = fun δ₀ ↦ ⟪θ, δ₀⟫_ℝ + ⟪θ, x⟫_ℝ := by
      ext δ₀; simp [f, inner_add_right, add_comm]
    rw [heq, ProbabilityTheory.variance_add_const (by fun_prop)]
    have hmean0 : ∫ δ₀ : E, ⟪θ, δ₀⟫_ℝ ∂(centeredGaussian σ) = 0 := by
      simpa [integral_centeredGaussian_id] using
        (innerSL ℝ θ).integral_comp_comm (integrable_centeredGaussian_id (E := E) σ)
    rw [ProbabilityTheory.variance_of_integral_eq_zero (by fun_prop) hmean0]
    exact (integrable_and_integral_inner_sq_centeredGaussian σ θ).2
  have hloss_bias : ∫ ω, biasedBoundaryLoss f g x θ (fun i ↦ δ i ω) ∂μ -
      exactBoundaryLoss σ f g x θ = (σ ^ 2 * ‖θ‖ ^ 2) / (K : ℝ) := by
    rw [integral_biasedBoundaryLoss_eq hK hδ f g x θ hf_lp, hvar_single]; ring
  have hexact_eq : exactBoundaryLoss σ f g x = fun θ' : E ↦ (⟪θ', x⟫_ℝ - g x) ^ 2 := by
    ext θ'
    have hsm := gaussianSmooth_const_add_inner σ 0 θ' x
    simp only [zero_add] at hsm
    simp [exactBoundaryLoss_apply, smoothedModel_apply, f, hsm]
  set bar : Ω → E := fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, δ i ω
  have hgrad_emp : ∀ ω : Ω,
      gradient (fun θ' ↦ biasedBoundaryLoss f g x θ' (fun i ↦ δ i ω)) θ =
        (2 * (⟪θ, x⟫_ℝ - g x)) • x + (2 * (⟪θ, x⟫_ℝ - g x)) • bar ω +
          (2 * ⟪θ, bar ω⟫_ℝ) • x + (2 : ℝ) • (⟪θ, bar ω⟫_ℝ • bar ω) := fun ω ↦ by
    have hfn : (fun θ' : E ↦ biasedBoundaryLoss f g x θ' (fun i ↦ δ i ω)) =
        fun θ' : E ↦ (⟪θ', x + bar ω⟫_ℝ - g x) ^ 2 := by
      ext θ'
      rw [biasedBoundaryLoss_apply, mcSmoothedValue_apply]
      congr 1
      simp only [f, bar, inner_add_right, inner_smul_right, inner_sum, Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hkx : (K : ℝ)⁻¹ * ((K : ℝ) * ⟪θ', x⟫_ℝ) = ⟪θ', x⟫_ℝ := by
        rw [← mul_assoc, inv_mul_cancel₀ hKne, one_mul]
      rw [mul_add, hkx, Finset.mul_sum]
    rw [hfn, (hasGradientAt_inner_sub_sq (x + bar ω) (g x) θ).gradient, inner_add_right, smul_add]
    module
  have hbar_int : Integrable bar μ :=
    integrable_batch_avg hδ (integrable_centeredGaussian_id σ)
  have hbar_mean : ∫ ω, bar ω ∂μ = 0 := by
    simpa [bar, integral_centeredGaussian_id] using
      integral_batch_avg_eq hK hδ (integrable_centeredGaussian_id (E := E) σ)
  have hinner_bar_int : Integrable (fun ω ↦ ⟪θ, bar ω⟫_ℝ) μ :=
    (innerSL ℝ θ).integrable_comp hbar_int
  have hinner_bar_mean : ∫ ω, ⟪θ, bar ω⟫_ℝ ∂μ = 0 := by
    simpa [hbar_mean] using (innerSL ℝ θ).integral_comp_comm hbar_int
  rw [isIIDGaussianBatch_iff] at hδ
  have hpair_term : ∀ i j : Fin K, Integrable (fun ω ↦ ⟪θ, δ i ω⟫_ℝ • δ j ω) μ ∧
      ∫ ω, ⟪θ, δ i ω⟫_ℝ • δ j ω ∂μ = if i = j then (σ ^ 2) • θ else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hmap_int : Integrable (fun δ₀ : E ↦ ⟪θ, δ₀⟫_ℝ • δ₀) (Measure.map (δ i) μ) := by
        rw [(hδ.2 i).2]; exact (integrable_and_integral_inner_smul_centeredGaussian σ θ).1
      refine ⟨(integrable_map_measure hmap_int.aestronglyMeasurable (hδ.2 i).1).mp hmap_int, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ← integral_map (hδ.2 i).1 hmap_int.aestronglyMeasurable, (hδ.2 i).2,
        (integrable_and_integral_inner_smul_centeredGaussian σ θ).2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hprod_map : Measure.map (fun ω ↦ (δ i ω, δ j ω)) μ =
          (centeredGaussian σ).prod (centeredGaussian σ) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hδ.2 i).1 (hδ.2 j).1).mp
          (hδ.1.indepFun hij), (hδ.2 i).2, (hδ.2 j).2]
      have hp_int : Integrable (fun p : E × E ↦ ⟪θ, p.1⟫_ℝ • p.2)
          ((centeredGaussian σ).prod (centeredGaussian σ)) :=
        ((innerSL ℝ θ).integrable_comp (integrable_centeredGaussian_id σ)).smul_prod
          (integrable_centeredGaussian_id σ)
      have hm : Integrable (fun p : E × E ↦ ⟪θ, p.1⟫_ℝ • p.2)
          (Measure.map (fun ω ↦ (δ i ω, δ j ω)) μ) := by rwa [hprod_map]
      have haem_p : AEMeasurable (fun ω ↦ (δ i ω, δ j ω)) μ := (hδ.2 i).1.prodMk (hδ.2 j).1
      refine ⟨(integrable_map_measure hm.aestronglyMeasurable haem_p).mp hm, ?_⟩
      have h_eq := integral_map haem_p hm.aestronglyMeasurable
      rw [hprod_map, integral_prod_smul (fun a : E ↦ ⟪θ, a⟫_ℝ) (fun b : E ↦ b),
        integral_centeredGaussian_id, smul_zero] at h_eq
      exact h_eq.symm
  have hquad_expand : (fun ω ↦ ⟪θ, bar ω⟫_ℝ • bar ω) =
      fun ω ↦ ((K : ℝ)⁻¹ ^ 2) • ∑ i : Fin K, ∑ j : Fin K, ⟪θ, δ i ω⟫_ℝ • δ j ω := by
    ext ω
    calc ⟪θ, bar ω⟫_ℝ • bar ω
        = ((K : ℝ)⁻¹ * ∑ i : Fin K, ⟪θ, δ i ω⟫_ℝ) • ((K : ℝ)⁻¹ • ∑ j : Fin K, δ j ω) := by
          simp [bar, inner_smul_right, inner_sum]
      _ = ((K : ℝ)⁻¹ ^ 2) • ((∑ i : Fin K, ⟪θ, δ i ω⟫_ℝ) • ∑ j : Fin K, δ j ω) := by
          rw [smul_smul, smul_smul]; congr 1; ring
      _ = ((K : ℝ)⁻¹ ^ 2) • ∑ i : Fin K, ∑ j : Fin K, ⟪θ, δ i ω⟫_ℝ • δ j ω := by
          congr 1; rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.smul_sum
  have hquad_int : Integrable (fun ω ↦ ⟪θ, bar ω⟫_ℝ • bar ω) μ := by
    rw [hquad_expand]
    exact (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hpair_term i j).1).smul _
  have hquad_mean : ∫ ω, ⟪θ, bar ω⟫_ℝ • bar ω ∂μ = ((σ ^ 2) / (K : ℝ)) • θ := by
    rw [hquad_expand, integral_smul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hpair_term i j).1]
    have h1 : ∀ i : Fin K, ∫ ω, ∑ j : Fin K, ⟪θ, δ i ω⟫_ℝ • δ j ω ∂μ = (σ ^ 2) • θ := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hpair_term i j).1]
      have hj : ∀ j : Fin K, ∫ ω, ⟪θ, δ i ω⟫_ℝ • δ j ω ∂μ =
          if i = j then (σ ^ 2) • θ else 0 := fun j ↦ (hpair_term i j).2
      simp_rw [hj]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ K, smul_smul, smul_smul]
    congr 1; field_simp
  have hgrad_mean : ∫ ω, gradient (fun θ' ↦ biasedBoundaryLoss f g x θ' (fun i ↦ δ i ω)) θ ∂μ =
      (2 * (⟪θ, x⟫_ℝ - g x)) • x + ((2 * σ ^ 2) / (K : ℝ)) • θ := by
    simp_rw [hgrad_emp]
    have h1 : Integrable (fun _ : Ω ↦ (2 * (⟪θ, x⟫_ℝ - g x)) • x) μ := integrable_const _
    have h2 : Integrable (fun ω : Ω ↦ (2 * (⟪θ, x⟫_ℝ - g x)) • bar ω) μ := hbar_int.smul _
    have h3 : Integrable (fun ω : Ω ↦ (2 * ⟪θ, bar ω⟫_ℝ) • x) μ :=
      (hinner_bar_int.const_mul 2).smul_const x
    have h4 : Integrable (fun ω : Ω ↦ (2 : ℝ) • (⟪θ, bar ω⟫_ℝ • bar ω)) μ := hquad_int.smul 2
    have h12 : Integrable (fun ω : Ω ↦ (2 * (⟪θ, x⟫_ℝ - g x)) • x +
        (2 * (⟪θ, x⟫_ℝ - g x)) • bar ω) μ := h1.add h2
    have h123 : Integrable (fun ω : Ω ↦ (2 * (⟪θ, x⟫_ℝ - g x)) • x +
        (2 * (⟪θ, x⟫_ℝ - g x)) • bar ω + (2 * ⟪θ, bar ω⟫_ℝ) • x) μ := h12.add h3
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, integral_const,
      integral_smul, hbar_mean, integral_smul_const, integral_const_mul, hinner_bar_mean,
      integral_smul, hquad_mean]
    simp [smul_smul]; congr 1; ring
  have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  refine ⟨⟨hloss_bias, by positivity⟩, ?_, fun hzero ↦
    hθ ((smul_eq_zero.mp hzero).resolve_left (by positivity))⟩
  rw [hgrad_mean, hexact_eq, (hasGradientAt_inner_sub_sq x (g x) θ).gradient, add_sub_cancel_left]

end BoundaryLossBias

/-! ### 3. Two-Group MSE Loss & Gradient Debiasing, Linear PDEs, and Proof-Step Discrepancy -/

section TwoGroupDebiasing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Loss unbiasedness of `debiasedBoundaryLoss`: for two independent $K$-sample centered Gaussian
batches $\delta, \delta'$, $\mathbb{E}_{\delta,\delta'}[L_b^{(1)}(\theta)] = L_b(\theta)$. -/
theorem integral_debiasedBoundaryLoss_eq {Θ : Type*} {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : Integrable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)) :
    ∫ ω, debiasedBoundaryLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
      exactBoundaryLoss σ f g x θ := by
  have hb0 := isMultiGroupIIDGaussian_batch hδ 0
  have hb1 := isMultiGroupIIDGaussian_batch hδ 1
  have hind_batch : (fun ω i ↦ δ 1 i ω) ⟂ᵢ[μ] (fun ω i ↦ δ 0 i ω) :=
    (isMultiGroupIIDGaussian_iIndepFun_batch hδ).indepFun (by decide)
  let h_mk := hf.aestronglyMeasurable.mk (fun δ₀ ↦ f (x + δ₀) θ)
  have hmk_meas : Measurable h_mk := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let φ_mk : (Fin K → E) → ℝ := fun b ↦ (K : ℝ)⁻¹ * (∑ i : Fin K, h_mk (b i)) - g x
  have hφ_meas : Measurable φ_mk :=
    ((measurable_const.mul (Finset.measurable_sum Finset.univ
      fun i _ ↦ hmk_meas.comp (measurable_pi_apply i))).sub measurable_const)
  have hind_mk : (fun ω ↦ φ_mk (fun i ↦ δ 1 i ω)) ⟂ᵢ[μ] (fun ω ↦ φ_mk (fun i ↦ δ 0 i ω)) :=
    hind_batch.comp hφ_meas hφ_meas
  have hae_grp : ∀ grp : Fin 2, (fun ω ↦ φ_mk (fun i ↦ δ grp i ω)) =ᵐ[μ]
      fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ grp i ω) - g x := fun grp ↦ by
    have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
    have hall : ∀ i : Fin K, (fun ω ↦ h_mk (δ grp i ω)) =ᵐ[μ]
        fun ω ↦ f (x + δ grp i ω) θ := fun i ↦ by
      have hm : h_mk =ᵐ[Measure.map (δ grp i) μ] fun δ₀ ↦ f (x + δ₀) θ := by
        rw [(hδ'.2 grp i).2]; exact hf.aestronglyMeasurable.ae_eq_mk.symm
      exact ae_of_ae_map (hδ'.2 grp i).1 hm
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    simp [φ_mk, mcSmoothedValue_apply, hω]
  have hind_avg := hind_mk.congr (hae_grp 1) (hae_grp 0)
  have hint0_raw : Integrable (fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, f (x + δ 0 i ω) θ - g x) μ :=
    (integrable_batch_avg (V := ℝ) hb0 hf).sub (integrable_const (g x))
  have hint1_raw : Integrable (fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, f (x + δ 1 i ω) θ - g x) μ :=
    (integrable_batch_avg (V := ℝ) hb1 hf).sub (integrable_const (g x))
  have hm0 : (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) =
      fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, f (x + δ 0 i ω) θ - g x := by
    ext ω; rw [mcSmoothedValue_apply, smul_eq_mul]
  have hm1 : (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) =
      fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, f (x + δ 1 i ω) θ - g x := by
    ext ω; rw [mcSmoothedValue_apply, smul_eq_mul]
  have hint0 : Integrable (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) μ := by
    rwa [hm0]
  have hint1 : Integrable (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) μ := by
    rwa [hm1]
  have heq : (fun ω ↦ debiasedBoundaryLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun ω ↦ (mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) *
        (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) := by
    ext ω; exact debiasedBoundaryLoss_apply f g x θ _ _
  have hmean0 : ∫ ω, (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) ∂μ =
      smoothedModel σ f θ x - g x := by
    rw [hm0, integral_sub (integrable_batch_avg (V := ℝ) hb0 hf) (integrable_const (g x)),
      integral_const]
    simpa [mcSmoothedValue_apply] using congrArg (· - g x)
      (integral_mcSmoothedValue_of_integrable hK hb0 f x θ hf)
  have hmean1 : ∫ ω, (mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) ∂μ =
      smoothedModel σ f θ x - g x := by
    rw [hm1, integral_sub (integrable_batch_avg (V := ℝ) hb1 hf) (integrable_const (g x)),
      integral_const]
    simpa [mcSmoothedValue_apply] using congrArg (· - g x)
      (integral_mcSmoothedValue_of_integrable hK hb1 f x θ hf)
  rw [heq, hind_avg.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
    hint0.aestronglyMeasurable, hmean1, hmean0, exactBoundaryLoss_apply, sq]

omit [BorelSpace E] in
private theorem hasFDerivAt_integral_centeredGaussian_kernel
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {σ : ℝ} {ψ : E → Θ → ℝ} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hψ_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ))
    (hψ_int : Integrable (fun δ₀ ↦ ψ δ₀ θ₀) (centeredGaussian σ))
    (hψ'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (ψ δ₀) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ δ₀) θ) :
    Integrable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ) ∧
      HasFDerivAt (fun θ ↦ ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ))
        (∫ δ₀, fderiv ℝ (ψ δ₀) θ₀ ∂(centeredGaussian σ)) θ₀ :=
  ⟨hbound_int.mono' hψ'_meas (Eventually.of_forall fun δ₀ ↦ h_bound δ₀ θ₀ (mem_of_mem_nhds hs)),
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hψ_meas hψ_int hψ'_meas
      (Eventually.of_forall h_bound) hbound_int
      (Eventually.of_forall fun δ₀ θ hθ ↦ (h_diff δ₀ θ hθ).hasFDerivAt)⟩

/-- Parameter Fréchet derivative of `smoothedModel` via differentiation under the centered
Gaussian expectation. -/
theorem hasFDerivAt_smoothedModel {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {σ : ℝ} {f : E → Θ → ℝ} {x : E} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf_int : Integrable (fun δ₀ ↦ f (x + δ₀) θ₀) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    HasFDerivAt (fun θ ↦ smoothedModel σ f θ x)
      (∫ δ₀, fderiv ℝ (f (x + δ₀)) θ₀ ∂(centeredGaussian σ)) θ₀ := by
  have hker := hasFDerivAt_integral_centeredGaussian_kernel hs
    (eventually_of_mem hs hf_meas) hf_int hf'_meas h_bound hbound_int hf_diff
  refine hker.2.congr_of_eventuallyEq ?_
  filter_upwards [hs] with θ hθ
  exact smoothedModel_eq_integral_centeredGaussian_of_ae σ f θ x (hf_meas θ hθ)

/-- General two-group MSE loss unbiasedness (`mseDebiasedSqLoss`) for any single-sample
randomized-smoothing estimator
$\widehat{\mu}(\theta, b) = K^{-1}\sum_{i=1}^K \psi(b_i; \theta)$ with exact expectation
$\mu_{\mathrm{exact}}(\theta) = \mathbb{E}_{\delta_0}[\psi(\delta_0;\theta)]$. -/
theorem integral_mseDebiasedSqLoss_eq {Θ : Type*} {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (ψ : E → Θ → ℝ) (target : ℝ) (θ : Θ)
    (hψ : Integrable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ)) :
    let μHat : Θ → (Fin K → E) → ℝ := fun θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ (b i) θ'
    let μExact : Θ → ℝ := fun θ' ↦ ∫ δ₀, ψ δ₀ θ' ∂(centeredGaussian σ)
    ∫ ω, mseDebiasedSqLoss μHat target θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
      exactSqLoss μExact target θ := by
  intro μHat μExact
  have hb_int : Integrable (fun b : Fin K → E ↦ μHat θ b - target)
      (iidGaussianBatchSpace K σ) :=
    (integrable_batch_avg (V := ℝ) (isIIDGaussianBatch_eval (E := E) K σ) hψ).sub
      (integrable_const target)
  have hsmul := integral_pair_batch_smul (V := ℝ) hδ (by decide : (1 : Fin 2) ≠ 0) hb_int hb_int
  have heq : (fun ω ↦ mseDebiasedSqLoss μHat target θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun ω ↦ (μHat θ (fun i ↦ δ 1 i ω) - target) • (μHat θ (fun i ↦ δ 0 i ω) - target) := by
    ext ω; simp [mseDebiasedSqLoss_apply]
  have hm : ∀ grp : Fin 2, ∫ ω, (μHat θ (fun i ↦ δ grp i ω) - target) ∂μ =
      μExact θ - target := fun grp ↦ by
    have hb := isMultiGroupIIDGaussian_batch hδ grp
    have hμ_eq : (fun ω ↦ μHat θ (fun i ↦ δ grp i ω) - target) =
        fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (δ grp i ω) θ - target := rfl
    rw [hμ_eq, integral_sub (integrable_batch_avg (V := ℝ) hb hψ) (integrable_const target),
      integral_const]
    simpa [μHat, μExact] using congrArg (· - target) (integral_batch_avg_eq (V := ℝ) hK hb hψ)
  rw [heq, hsmul.2, hm 1, hm 0, exactSqLoss_apply]; simp [sq]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_mcBatch_scalar {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {K : ℕ} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀) (ψ : E → Θ → ℝ)
    (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ δ₀) θ)
    (b : Fin K → E) :
    HasFDerivAt (fun θ ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ (b i) θ)
      ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (ψ (b i)) θ₀) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin K)))
    (fun i _ ↦ (h_diff (b i) θ₀ hθ₀).hasFDerivAt)
  have heq_s : (∑ i : Fin K, ψ (b i)) = fun θ ↦ ∑ i : Fin K, ψ (b i) θ := by ext θ; simp
  rw [heq_s] at hsum
  exact (hsum.const_mul (K : ℝ)⁻¹).congr_fderiv (by ext v; simp)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem exactSqLoss_fderiv_of_hasFDerivAt {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {μExact : Θ → ℝ} {D : Θ →L[ℝ] ℝ} {target : ℝ} {θ₀ : Θ}
    (hμ : HasFDerivAt μExact D θ₀) :
    fderiv ℝ (exactSqLoss μExact target) θ₀ = (2 * (μExact θ₀ - target)) • D := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (μExact θ₀ - target)) (μExact θ₀ - target) := by
    simpa using hasDerivAt_pow 2 (μExact θ₀ - target)
  have hcomp := hsq.comp_hasFDerivAt θ₀ (hμ.sub_const target)
  have heq_fn : (fun θ ↦ (μExact θ - target) ^ 2) = exactSqLoss μExact target := by
    ext θ; exact (exactSqLoss_apply μExact target θ).symm
  rw [← heq_fn]
  exact (hcomp.congr_fderiv (by ext v; simp)).fderiv

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem integral_fderiv_mseDebiasedSqLoss_abstract {Θ S : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace S]
    {S₀ S₁ : Ω → S} (h01_ind : S₀ ⟂ᵢ[μ] S₁) (hS₀ : AEMeasurable S₀ μ)
    (hS₁ : AEMeasurable S₁ μ) (μHat : Θ → S → ℝ) (μExact : Θ → ℝ) (target : ℝ)
    (θ₀ : Θ) (μExact' : Θ →L[ℝ] ℝ) (μHat' : S → (Θ →L[ℝ] ℝ))
    (hMeas₀ : AEStronglyMeasurable (μHat θ₀) (μ.map S₀))
    (hMeas₁ : AEStronglyMeasurable (μHat θ₀) (μ.map S₁))
    (hInt₀ : Integrable (fun ω ↦ μHat θ₀ (S₀ ω)) μ)
    (hInt₁ : Integrable (fun ω ↦ μHat θ₀ (S₁ ω)) μ)
    (hMean₀ : ∫ ω, μHat θ₀ (S₀ ω) ∂μ = μExact θ₀)
    (hMean₁ : ∫ ω, μHat θ₀ (S₁ ω) ∂μ = μExact θ₀)
    (hDiff_exact : HasFDerivAt μExact μExact' θ₀)
    (hDiff_hat : ∀ b : S, HasFDerivAt (fun θ ↦ μHat θ b) (μHat' b) θ₀)
    (hMeas₀' : AEStronglyMeasurable μHat' (μ.map S₀))
    (hMeas₁' : AEStronglyMeasurable μHat' (μ.map S₁))
    (hInt₀' : Integrable (fun ω ↦ μHat' (S₀ ω)) μ)
    (hInt₁' : Integrable (fun ω ↦ μHat' (S₁ ω)) μ)
    (hMean₀' : ∫ ω, μHat' (S₀ ω) ∂μ = μExact')
    (hMean₁' : ∫ ω, μHat' (S₁ ω) ∂μ = μExact') :
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ (S₀ ω) (S₁ ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ (S₀ ω) (S₁ ω)) θ₀ ∂μ =
        fderiv ℝ (exactSqLoss μExact target) θ₀ := by
  have hα₀ : Integrable (fun b ↦ μHat θ₀ b - target) (μ.map S₀) :=
    (integrable_map_measure (hMeas₀.fun_sub aestronglyMeasurable_const) hS₀).mpr
      (hInt₀.sub (integrable_const target))
  have hα₁ : Integrable (fun b ↦ μHat θ₀ b - target) (μ.map S₁) :=
    (integrable_map_measure (hMeas₁.fun_sub aestronglyMeasurable_const) hS₁).mpr
      (hInt₁.sub (integrable_const target))
  have hD₀ : Integrable μHat' (μ.map S₀) := (integrable_map_measure hMeas₀' hS₀).mpr hInt₀'
  have hD₁ : Integrable μHat' (μ.map S₁) := (integrable_map_measure hMeas₁' hS₁).mpr hInt₁'
  have h01_aem := hS₀.prodMk hS₁
  have h10_aem := hS₁.prodMk hS₀
  have h01_map : Measure.map (fun ω ↦ (S₀ ω, S₁ ω)) μ = (μ.map S₀).prod (μ.map S₁) :=
    (indepFun_iff_map_prod_eq_prod_map_map hS₀ hS₁).mp h01_ind
  have h10_map : Measure.map (fun ω ↦ (S₁ ω, S₀ ω)) μ = (μ.map S₁).prod (μ.map S₀) :=
    (indepFun_iff_map_prod_eq_prod_map_map hS₁ hS₀).mp h01_ind.symm
  have hp01_int : Integrable (fun p : S × S ↦ (μHat θ₀ p.1 - target) • μHat' p.2)
      ((μ.map S₀).prod (μ.map S₁)) := hα₀.smul_prod hD₁
  have hp10_int : Integrable (fun p : S × S ↦ (μHat θ₀ p.1 - target) • μHat' p.2)
      ((μ.map S₁).prod (μ.map S₀)) := hα₁.smul_prod hD₀
  have h01 : Integrable (fun ω ↦ (μHat θ₀ (S₀ ω) - target) • μHat' (S₁ ω)) μ ∧
      ∫ ω, (μHat θ₀ (S₀ ω) - target) • μHat' (S₁ ω) ∂μ =
        (∫ ω, (μHat θ₀ (S₀ ω) - target) ∂μ) • ∫ ω, μHat' (S₁ ω) ∂μ := by
    have hm : Integrable (fun p : S × S ↦ (μHat θ₀ p.1 - target) • μHat' p.2)
        (Measure.map (fun ω ↦ (S₀ ω, S₁ ω)) μ) := by rwa [h01_map]
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable h01_aem).mp hm, ?_⟩
    have h_eq := integral_map h01_aem hm.aestronglyMeasurable
    change ∫ p : S × S, (μHat θ₀ p.1 - target) • μHat' p.2
        ∂(Measure.map (fun ω ↦ (S₀ ω, S₁ ω)) μ) =
      ∫ ω, (μHat θ₀ (S₀ ω) - target) • μHat' (S₁ ω) ∂μ at h_eq
    have ha0_eq : ∫ a, (μHat θ₀ a - target) ∂(μ.map S₀) =
        ∫ ω, (μHat θ₀ (S₀ ω) - target) ∂μ :=
      integral_map hS₀ (hMeas₀.fun_sub aestronglyMeasurable_const)
    have hD1_eq : ∫ b, μHat' b ∂(μ.map S₁) = ∫ ω, μHat' (S₁ ω) ∂μ :=
      integral_map hS₁ hMeas₁'
    rw [h01_map, integral_prod_smul (fun a : S ↦ μHat θ₀ a - target) (fun b : S ↦ μHat' b),
      ha0_eq, hD1_eq] at h_eq
    exact h_eq.symm
  have h10 : Integrable (fun ω ↦ (μHat θ₀ (S₁ ω) - target) • μHat' (S₀ ω)) μ ∧
      ∫ ω, (μHat θ₀ (S₁ ω) - target) • μHat' (S₀ ω) ∂μ =
        (∫ ω, (μHat θ₀ (S₁ ω) - target) ∂μ) • ∫ ω, μHat' (S₀ ω) ∂μ := by
    have hm : Integrable (fun p : S × S ↦ (μHat θ₀ p.1 - target) • μHat' p.2)
        (Measure.map (fun ω ↦ (S₁ ω, S₀ ω)) μ) := by rwa [h10_map]
    refine ⟨(integrable_map_measure hm.aestronglyMeasurable h10_aem).mp hm, ?_⟩
    have h_eq := integral_map h10_aem hm.aestronglyMeasurable
    change ∫ p : S × S, (μHat θ₀ p.1 - target) • μHat' p.2
        ∂(Measure.map (fun ω ↦ (S₁ ω, S₀ ω)) μ) =
      ∫ ω, (μHat θ₀ (S₁ ω) - target) • μHat' (S₀ ω) ∂μ at h_eq
    have ha1_eq : ∫ a, (μHat θ₀ a - target) ∂(μ.map S₁) =
        ∫ ω, (μHat θ₀ (S₁ ω) - target) ∂μ :=
      integral_map hS₁ (hMeas₁.fun_sub aestronglyMeasurable_const)
    have hD0_eq : ∫ b, μHat' b ∂(μ.map S₀) = ∫ ω, μHat' (S₀ ω) ∂μ :=
      integral_map hS₀ hMeas₀'
    rw [h10_map, integral_prod_smul (fun a : S ↦ μHat θ₀ a - target) (fun b : S ↦ μHat' b),
      ha1_eq, hD0_eq] at h_eq
    exact h_eq.symm
  have hemp : (fun ω ↦ fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ (S₀ ω) (S₁ ω)) θ₀) =
      fun ω ↦ (μHat θ₀ (S₁ ω) - target) • μHat' (S₀ ω) +
        (μHat θ₀ (S₀ ω) - target) • μHat' (S₁ ω) := funext fun ω ↦ by
    have hp := (hDiff_hat (S₁ ω) |>.sub_const target).mul (hDiff_hat (S₀ ω) |>.sub_const target)
    have heq : (fun θ ↦ (μHat θ (S₁ ω) - target) * (μHat θ (S₀ ω) - target)) =
        fun θ ↦ mseDebiasedSqLoss μHat target θ (S₀ ω) (S₁ ω) := by
      ext θ; exact (mseDebiasedSqLoss_apply μHat target θ (S₀ ω) (S₁ ω)).symm
    rw [← heq]
    exact (hp.congr_fderiv (by ext v; simp)).fderiv
  have hm₀ : ∫ ω, (μHat θ₀ (S₀ ω) - target) ∂μ = μExact θ₀ - target := by
    rw [integral_sub hInt₀ (integrable_const target), integral_const]; simp [hMean₀]
  have hm₁ : ∫ ω, (μHat θ₀ (S₁ ω) - target) ∂μ = μExact θ₀ - target := by
    rw [integral_sub hInt₁ (integrable_const target), integral_const]; simp [hMean₁]
  refine ⟨hemp ▸ h10.1.add h01.1, ?_⟩
  rw [hemp, integral_add h10.1 h01.1, h10.2, h01.2, hm₁, hm₀, hMean₀', hMean₁',
    exactSqLoss_fderiv_of_hasFDerivAt hDiff_exact, ← add_smul, two_mul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] in
private theorem integral_fderiv_mseDebiasedSqLoss_aux {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S₀ S₁ : Ω → Fin K → E} (h01_ind : S₀ ⟂ᵢ[μ] S₁)
    (hS₀ : AEMeasurable S₀ μ) (hS₁ : AEMeasurable S₁ μ)
    {ν : Measure (Fin K → E)} (hmap0 : μ.map S₀ = ν) (hmap1 : μ.map S₁ = ν)
    (μHat : Θ → (Fin K → E) → ℝ) (μExact : Θ → ℝ) (target : ℝ) (θ₀ : Θ)
    (μExact' : Θ →L[ℝ] ℝ) (μHat' : (Fin K → E) → (Θ →L[ℝ] ℝ))
    (hInt₀ : Integrable (fun ω ↦ μHat θ₀ (S₀ ω)) μ)
    (hInt₁ : Integrable (fun ω ↦ μHat θ₀ (S₁ ω)) μ)
    (hMean₀ : ∫ ω, μHat θ₀ (S₀ ω) ∂μ = μExact θ₀)
    (hMean₁ : ∫ ω, μHat θ₀ (S₁ ω) ∂μ = μExact θ₀)
    (hDiff_exact : HasFDerivAt μExact μExact' θ₀)
    (hDiff_hat : ∀ b : Fin K → E, HasFDerivAt (fun θ ↦ μHat θ b) (μHat' b) θ₀)
    (hMeas_ν : AEStronglyMeasurable (μHat θ₀) ν)
    (hMeas_ν' : AEStronglyMeasurable μHat' ν)
    (hInt₀' : Integrable (fun ω ↦ μHat' (S₀ ω)) μ)
    (hInt₁' : Integrable (fun ω ↦ μHat' (S₁ ω)) μ)
    (hMean₀' : ∫ ω, μHat' (S₀ ω) ∂μ = μExact')
    (hMean₁' : ∫ ω, μHat' (S₁ ω) ∂μ = μExact') :
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ (S₀ ω) (S₁ ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ (S₀ ω) (S₁ ω)) θ₀ ∂μ =
        fderiv ℝ (exactSqLoss μExact target) θ₀ :=
  integral_fderiv_mseDebiasedSqLoss_abstract h01_ind hS₀ hS₁ μHat μExact target θ₀
    μExact' μHat' (hmap0 ▸ hMeas_ν) (hmap1 ▸ hMeas_ν) hInt₀ hInt₁ hMean₀ hMean₁
    hDiff_exact hDiff_hat (hmap0 ▸ hMeas_ν') (hmap1 ▸ hMeas_ν') hInt₀' hInt₁' hMean₀' hMean₁'

/-- General two-group parameter Fréchet-derivative unbiasedness (`mseDebiasedSqLoss`) for any
single-sample randomized-smoothing estimator
$\widehat{\mu}(\theta, b) = K^{-1}\sum_i \psi(b_i;\theta)$. -/
theorem integral_fderiv_mseDebiasedSqLoss_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (ψ : E → Θ → ℝ) (target : ℝ) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hψ_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ))
    (hψ_int : Integrable (fun δ₀ ↦ ψ δ₀ θ₀) (centeredGaussian σ))
    (hψ'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (ψ δ₀) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ δ₀) θ) :
    let μHat : Θ → (Fin K → E) → ℝ := fun θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ (b i) θ'
    let μExact : Θ → ℝ := fun θ' ↦ ∫ δ₀, ψ δ₀ θ' ∂(centeredGaussian σ)
    Integrable (fun ω ↦
        fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ mseDebiasedSqLoss μHat target θ
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀ ∂μ =
        fderiv ℝ (exactSqLoss μExact target) θ₀ := by
  intro μHat μExact
  have hker := hasFDerivAt_integral_centeredGaussian_kernel hs
    (eventually_of_mem hs hψ_meas) hψ_int hψ'_meas h_bound hbound_int h_diff
  have hb0 := isMultiGroupIIDGaussian_batch hδ 0
  have hb1 := isMultiGroupIIDGaussian_batch hδ 1
  let Dμ : (Fin K → E) → (Θ →L[ℝ] ℝ) :=
    fun b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (ψ (b i)) θ₀
  let ψ' : E → Θ →L[ℝ] ℝ := fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀
  let S₀ : Ω → Fin K → E := fun ω i ↦ δ 0 i ω
  let S₁ : Ω → Fin K → E := fun ω i ↦ δ 1 i ω
  let μExact' : Θ →L[ℝ] ℝ := ∫ δ₀, ψ' δ₀ ∂(centeredGaussian σ)
  have h_ev := isIIDGaussianBatch_eval (E := E) K σ
  have h_ν_raw : Integrable (fun b : Fin K → E ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ₀)
      (iidGaussianBatchSpace K σ) := integrable_batch_avg (V := ℝ) h_ev hψ_int
  have hMeas_ν : AEStronglyMeasurable (μHat θ₀) (iidGaussianBatchSpace K σ) := by
    simpa [μHat, smul_eq_mul] using h_ν_raw.aestronglyMeasurable
  have h_ν'_raw : Integrable (fun b : Fin K → E ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ' (b i))
      (iidGaussianBatchSpace K σ) := integrable_batch_avg (V := Θ →L[ℝ] ℝ) h_ev hker.1
  have hMeas_ν' : AEStronglyMeasurable Dμ (iidGaussianBatchSpace K σ) := by
    simpa [Dμ, ψ'] using h_ν'_raw.aestronglyMeasurable
  have h01 : S₀ ⟂ᵢ[μ] S₁ := (isMultiGroupIIDGaussian_iIndepFun_batch hδ).indepFun (by decide)
  have hS₀ : AEMeasurable S₀ μ := isIIDGaussianBatch_aemeasurable_vec hb0
  have hS₁ : AEMeasurable S₁ μ := isIIDGaussianBatch_aemeasurable_vec hb1
  have hmap0 : μ.map S₀ = iidGaussianBatchSpace K σ := isIIDGaussianBatch_map_eq hb0
  have hmap1 : μ.map S₁ = iidGaussianBatchSpace K σ := isIIDGaussianBatch_map_eq hb1
  have hInt₀ : Integrable (fun ω ↦ μHat θ₀ (S₀ ω)) μ := by
    simpa [μHat, S₀, smul_eq_mul] using integrable_batch_avg (V := ℝ) hb0 hψ_int
  have hInt₁ : Integrable (fun ω ↦ μHat θ₀ (S₁ ω)) μ := by
    simpa [μHat, S₁, smul_eq_mul] using integrable_batch_avg (V := ℝ) hb1 hψ_int
  have hMean₀ : ∫ ω, μHat θ₀ (S₀ ω) ∂μ = μExact θ₀ := by
    simpa [μHat, μExact, S₀, smul_eq_mul] using integral_batch_avg_eq (V := ℝ) hK hb0 hψ_int
  have hMean₁ : ∫ ω, μHat θ₀ (S₁ ω) ∂μ = μExact θ₀ := by
    simpa [μHat, μExact, S₁, smul_eq_mul] using integral_batch_avg_eq (V := ℝ) hK hb1 hψ_int
  have hDiff_hat : ∀ b : Fin K → E, HasFDerivAt (fun θ ↦ μHat θ b) (Dμ b) θ₀ := fun b ↦
    hasFDerivAt_mcBatch_scalar hs ψ h_diff b
  have hInt₀' : Integrable (fun ω ↦ Dμ (S₀ ω)) μ := by
    simpa [Dμ, ψ', S₀] using integrable_batch_avg (V := Θ →L[ℝ] ℝ) hb0 hker.1
  have hInt₁' : Integrable (fun ω ↦ Dμ (S₁ ω)) μ := by
    simpa [Dμ, ψ', S₁] using integrable_batch_avg (V := Θ →L[ℝ] ℝ) hb1 hker.1
  have hMean₀' : ∫ ω, Dμ (S₀ ω) ∂μ = μExact' := by
    simpa [Dμ, ψ', S₀, μExact'] using integral_batch_avg_eq (V := Θ →L[ℝ] ℝ) hK hb0 hker.1
  have hMean₁' : ∫ ω, Dμ (S₁ ω) ∂μ = μExact' := by
    simpa [Dμ, ψ', S₁, μExact'] using integral_batch_avg_eq (V := Θ →L[ℝ] ℝ) hK hb1 hker.1
  exact integral_fderiv_mseDebiasedSqLoss_aux h01 hS₀ hS₁ hmap0 hmap1
    μHat μExact target θ₀ μExact' Dμ hInt₀ hInt₁ hMean₀ hMean₁ hker.2 hDiff_hat
    hMeas_ν hMeas_ν' hInt₀' hInt₁' hMean₀' hMean₁'

/-- Parameter Fréchet-derivative unbiasedness of `debiasedBoundaryLoss`:
$\mathbb{E}_{\delta,\delta'}[\mathrm{D}_\theta L_b^{(1)}(\theta_0)] =
\mathrm{D}_\theta L_b(\theta_0)$. -/
theorem integral_fderiv_debiasedBoundaryLoss_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf_int : Integrable (fun δ₀ ↦ f (x + δ₀) θ₀) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    ∫ ω, fderiv ℝ (fun θ ↦ debiasedBoundaryLoss f g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀ ∂μ =
      fderiv ℝ (exactBoundaryLoss σ f g x) θ₀ := by
  have hgen := integral_fderiv_mseDebiasedSqLoss_eq hK hδ (fun δ₀ θ ↦ f (x + δ₀) θ) (g x)
    hs hf_meas hf_int hf'_meas h_bound hbound_int hf_diff
  have hexact_ev : (fun θ ↦ exactSqLoss (fun θ' ↦ ∫ δ₀, f (x + δ₀) θ' ∂(centeredGaussian σ))
      (g x) θ) =ᶠ[𝓝 θ₀] exactBoundaryLoss σ f g x := by
    filter_upwards [hs] with θ hθ
    rw [exactSqLoss_apply, exactBoundaryLoss_apply,
      smoothedModel_eq_integral_centeredGaussian_of_ae σ f θ x (hf_meas θ hθ)]
  have hlhs : ∀ ω : Ω,
      (fun θ ↦ mseDebiasedSqLoss
        (fun θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + b i) θ') (g x) θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun θ ↦ debiasedBoundaryLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) := fun ω ↦ by
    ext θ
    rw [mseDebiasedSqLoss_apply, debiasedBoundaryLoss_apply, mcSmoothedValue_apply,
      mcSmoothedValue_apply]
  simp_rw [hlhs] at hgen
  exact hgen.2.trans hexact_ev.fderiv_eq

/-- Parameter Hilbert-space gradient unbiasedness of `debiasedBoundaryLoss`:
$\mathbb{E}_{\delta,\delta'}[\nabla_\theta L_b^{(1)}(\theta_0)] =
\nabla_\theta L_b(\theta_0)$. -/
theorem integral_gradient_debiasedBoundaryLoss_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf_int : Integrable (fun δ₀ ↦ f (x + δ₀) θ₀) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    ∫ ω, gradient (fun θ ↦ debiasedBoundaryLoss f g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀ ∂μ =
      gradient (exactBoundaryLoss σ f g x) θ₀ := by
  have hgen := integral_fderiv_mseDebiasedSqLoss_eq hK hδ (fun δ₀ θ ↦ f (x + δ₀) θ) (g x)
    hs hf_meas hf_int hf'_meas h_bound hbound_int hf_diff
  have hlhs : ∀ ω : Ω,
      (fun θ ↦ mseDebiasedSqLoss
        (fun θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + b i) θ') (g x) θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun θ ↦ debiasedBoundaryLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) := fun ω ↦ by
    ext θ
    rw [mseDebiasedSqLoss_apply, debiasedBoundaryLoss_apply, mcSmoothedValue_apply,
      mcSmoothedValue_apply]
  have hint : Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ debiasedBoundaryLoss f g x θ
      (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) θ₀) μ := by
    simpa only [← hlhs] using hgen.1
  exact integral_gradient_of_integral_fderiv hint
    (integral_fderiv_debiasedBoundaryLoss_eq hK hδ f g x hs hf_meas hf_int
      hf'_meas h_bound hbound_int hf_diff)

private theorem pull_stdGaussian_to_centeredGaussian {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {σ : ℝ} (hσ : σ ≠ 0) {G : E → V} {H : E → V}
    (hG : Integrable G (stdGaussian E)) (heq : ∀ δ₀ : E, G (σ⁻¹ • δ₀) = H δ₀) :
    Integrable H (centeredGaussian σ) ∧
      ∫ δ₀, H δ₀ ∂(centeredGaussian σ) = ∫ z, G z ∂(stdGaussian E) := by
  have hmap : Measure.map (fun δ₀ : E ↦ σ⁻¹ • δ₀) (centeredGaussian σ) = stdGaussian E := by
    rw [centeredGaussian_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun δ₀ : E ↦ σ⁻¹ • δ₀) ∘ fun z : E ↦ σ • z) = id := by
      ext z; simp [smul_smul, inv_mul_cancel₀ hσ]
    rw [hid, Measure.map_id]
  have haem : AEMeasurable (fun δ₀ : E ↦ σ⁻¹ • δ₀) (centeredGaussian σ) := by fun_prop
  have hG_map : Integrable G (Measure.map (fun δ₀ : E ↦ σ⁻¹ • δ₀) (centeredGaussian σ)) := by
    rwa [hmap]
  have hfn : (fun δ₀ : E ↦ G (σ⁻¹ • δ₀)) = H := funext heq
  refine ⟨by rw [← hfn]; exact (integrable_map_measure hG_map.aestronglyMeasurable haem).mp hG_map,
    by rw [← hfn, ← integral_map haem hG_map.aestronglyMeasurable, hmap]⟩

private theorem integrable_and_integral_comp_centeredGaussian {σ : ℝ} (hσ : 0 < σ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (x : E) :
    Integrable (fun δ₀ ↦ g (x + δ₀)) (centeredGaussian σ) ∧
      ∫ δ₀, g (x + δ₀) ∂(centeredGaussian σ) = Optimization.gaussianSmooth σ g x := by
  have h := pull_stdGaussian_to_centeredGaussian (E := E) (V := ℝ) hσ.ne'
    (hg_poly.integrable_comp_add_smul_stdGaussian hg_meas σ x)
    (H := fun δ₀ ↦ g (x + δ₀))
    (fun δ₀ ↦ by simp [smul_smul, mul_inv_cancel₀ hσ.ne'])
  exact ⟨h.1, h.2.trans (Optimization.gaussianSmooth_def σ g x).symm⟩

private theorem integrable_and_integral_gradDeltaVanilla {σ : ℝ} (hσ : 0 < σ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (x : E) :
    Integrable (gradDeltaVanilla σ g x) (centeredGaussian σ) ∧
      ∫ δ₀, gradDeltaVanilla σ g x δ₀ ∂(centeredGaussian σ) =
        gradient (Optimization.gaussianSmooth σ g) x := by
  have h := pull_stdGaussian_to_centeredGaussian (E := E) (V := E) hσ.ne'
    (hg_poly.integrable_steinGradIntegrand hg_meas σ x)
    (H := gradDeltaVanilla σ g x)
    (fun δ₀ ↦ by
      simp only [steinGradIntegrand_apply, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      rw [gradDeltaVanilla_apply]; congr 1; field_simp [hσ.ne'])
  exact ⟨h.1, h.2.trans (gradient_gaussianSmooth hσ hg_meas hg_poly x).symm⟩

private theorem integrable_and_integral_laplacianDeltaVanilla {σ : ℝ} (hσ : 0 < σ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (x : E) :
    Integrable (laplacianDeltaVanilla σ g x) (centeredGaussian σ) ∧
      ∫ δ₀, laplacianDeltaVanilla σ g x δ₀ ∂(centeredGaussian σ) =
        Laplacian.laplacian (Optimization.gaussianSmooth σ g) x := by
  have h := pull_stdGaussian_to_centeredGaussian (E := E) (V := ℝ) hσ.ne'
    (hg_poly.integrable_steinLaplacianIntegrand hg_meas σ x)
    (H := laplacianDeltaVanilla σ g x)
    (fun δ₀ ↦ by
      simp only [steinLaplacianIntegrand_apply, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
        norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
      rw [laplacianDeltaVanilla_apply]; field_simp [hσ.ne'])
  exact ⟨h.1, h.2.trans (laplacian_gaussianSmooth hσ hg_meas hg_poly x).symm⟩

/-- Extension of two-group MSE debiasing to general second-order linear PDE residuals
$c_0 u(x;\theta) + \langle b_{\mathrm{drift}}, \nabla_x u(x;\theta)\rangle +
a_{\mathrm{diff}} \Delta_x u(x;\theta)$ estimated by linear combinations of `mcSmoothedValue`,
`mcGradVanilla`, and `mcLaplacianVanilla`. -/
theorem integral_mseDebiasedSqLoss_linearPde_eq {Θ : Type*} {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (c₀ a_diff : ℝ) (drift : E) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    let LHat : Θ → (Fin K → E) → ℝ := fun θ' b ↦
      c₀ * mcSmoothedValue f x θ' b + ⟪drift, mcGradVanilla σ f x θ' b⟫_ℝ +
        a_diff * mcLaplacianVanilla σ f x θ' b
    let LExact : Θ → ℝ := fun θ' ↦
      c₀ * smoothedModel σ f θ' x + ⟪drift, gradient (smoothedModel σ f θ') x⟫_ℝ +
        a_diff * Laplacian.laplacian (smoothedModel σ f θ') x
    ∫ ω, mseDebiasedSqLoss LHat (g x) θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
      exactSqLoss LExact (g x) θ := by
  intro LHat LExact
  let ψ : E → Θ → ℝ := fun δ₀ θ' ↦
    c₀ * f (x + δ₀) θ' + ⟪drift, gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀⟫_ℝ +
      a_diff * laplacianDeltaVanilla σ (fun y ↦ f y θ') x δ₀
  have hval := integrable_and_integral_comp_centeredGaussian hσ hf_meas hf_poly x
  have hgr := integrable_and_integral_gradDeltaVanilla hσ hf_meas hf_poly x
  have hlp := integrable_and_integral_laplacianDeltaVanilla hσ hf_meas hf_poly x
  have h1 : Integrable (fun δ₀ ↦ c₀ * f (x + δ₀) θ) (centeredGaussian σ) := hval.1.const_mul c₀
  have h2 : Integrable (fun δ₀ ↦ ⟪drift, gradDeltaVanilla σ (fun y ↦ f y θ) x δ₀⟫_ℝ)
      (centeredGaussian σ) := (innerSL ℝ drift).integrable_comp hgr.1
  have h3 : Integrable (fun δ₀ ↦ a_diff * laplacianDeltaVanilla σ (fun y ↦ f y θ) x δ₀)
      (centeredGaussian σ) := hlp.1.const_mul a_diff
  have h12 : Integrable (fun δ₀ ↦ c₀ * f (x + δ₀) θ +
      ⟪drift, gradDeltaVanilla σ (fun y ↦ f y θ) x δ₀⟫_ℝ) (centeredGaussian σ) := h1.add h2
  have hgen := integral_mseDebiasedSqLoss_eq hK hδ ψ (g x) θ (h12.add h3)
  have hLHat_eq : ∀ b : Fin K → E, (K : ℝ)⁻¹ * ∑ i : Fin K, ψ (b i) θ = LHat θ b := fun b ↦ by
    simp only [LHat, ψ, mcSmoothedValue_apply, mcGradVanilla_def, mcLaplacianVanilla_def,
      inner_smul_right, inner_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hLExact_eq : ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ) = LExact θ := by
    dsimp only [ψ, LExact]
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, hval.2,
      integral_const_mul, hlp.2]
    have hinner := (innerSL ℝ drift).integral_comp_comm hgr.1
    change (c₀ * Optimization.gaussianSmooth σ (fun y ↦ f y θ) x +
      ∫ x_1, (innerSL ℝ drift) (gradDeltaVanilla σ (fun y ↦ f y θ) x x_1) ∂centeredGaussian σ) +
      a_diff * Laplacian.laplacian (Optimization.gaussianSmooth σ (fun y ↦ f y θ)) x = _
    rw [hinner, hgr.2]
    simp only [smoothedModel_def, smoothedModel_apply, innerSL_apply_apply]
  simpa only [mseDebiasedSqLoss_apply, exactSqLoss_apply, hLHat_eq, hLExact_eq] using hgen

/-- Counterexample to the invalid expectation-squaring interchange
$2\mathbb{E}_\delta[f(x+\delta;\theta)-g(x)]\,
\mathbb{E}_\delta[\partial_\theta(f(x+\delta;\theta)-g(x))]
= \mathbb{E}_\delta[\partial_\theta(f(x+\delta;\theta)-g(x))^2]$: on
$E = \mathbb{R}^1$, $\Theta = \mathbb{R}$, $f(y;\theta) = \theta y_0$, $x = 0$, $g = 0$,
$\sigma = 1$, $\theta = 1$, both the product of expectations and $\partial_\theta L_b(1)$ vanish,
whereas $\mathbb{E}_\delta[\partial_\theta(f(\delta;\theta))^2\big|_{\theta=1}] = 2 \neq 0$. -/
theorem appendix_a1_interchange_sq_erratum :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y θ ↦ θ * y 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 1) := 0
    (2 * (∫ δ₀, (f (x + δ₀) 1 - g x) ∂(centeredGaussian 1)) *
        (∫ δ₀, deriv (fun θ ↦ f (x + δ₀) θ - g x) 1 ∂(centeredGaussian 1)) = 0) ∧
      (deriv (exactBoundaryLoss 1 f g x) 1 = 0) ∧
      (∫ δ₀, deriv (fun θ ↦ (f (x + δ₀) θ - g x) ^ 2) 1 ∂(centeredGaussian 1) = 2) ∧
      (2 * (∫ δ₀, (f (x + δ₀) 1 - g x) ∂(centeredGaussian 1)) *
          (∫ δ₀, deriv (fun θ ↦ f (x + δ₀) θ - g x) 1 ∂(centeredGaussian 1)) ≠
        ∫ δ₀, deriv (fun θ ↦ (f (x + δ₀) θ - g x) ^ 2) 1 ∂(centeredGaussian 1)) := by
  intro f g x
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hy0 : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 = ⟪e₀, y⟫_ℝ := fun y ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hmean0 : ∫ δ₀ : EuclideanSpace ℝ (Fin 1), (f (x + δ₀) 1 - g x)
      ∂(centeredGaussian 1) = 0 := by
    have heq : (fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ f (x + δ₀) 1 - g x) =
        fun δ₀ ↦ (innerSL ℝ e₀) δ₀ := by ext δ₀; simp [f, g, x, hy0]
    rw [heq, (innerSL ℝ e₀).integral_comp_comm (integrable_centeredGaussian_id 1),
      integral_centeredGaussian_id]; simp
  have hexact0 : exactBoundaryLoss 1 f g x = fun _ : ℝ ↦ 0 := by
    ext θ
    have hsm : smoothedModel 1 f θ x = 0 := by
      have heq_f : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y θ) =
          fun y ↦ (0 : ℝ) + ⟪θ • e₀, y⟫_ℝ := by ext y; simp [f, hy0, real_inner_smul_left]
      rw [smoothedModel_apply, heq_f, gaussianSmooth_const_add_inner]; simp [x]
    rw [exactBoundaryLoss_apply, hsm]; simp [g]
  have hderiv_sq : ∀ δ₀ : EuclideanSpace ℝ (Fin 1),
      deriv (fun θ : ℝ ↦ (f (x + δ₀) θ - g x) ^ 2) 1 = 2 * ‖δ₀‖ ^ 2 := fun δ₀ ↦ by
    have hfn : (fun θ : ℝ ↦ (f (x + δ₀) θ - g x) ^ 2) = fun θ : ℝ ↦ (δ₀ 0 ^ 2) * θ ^ 2 := by
      ext θ; simp [f, g, x]; ring
    have hd : HasDerivAt (fun θ : ℝ ↦ (δ₀ 0 ^ 2) * θ ^ 2) ((δ₀ 0 ^ 2) * (2 * 1)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_mul (δ₀ 0 ^ 2)
    have hnorm : δ₀ 0 ^ 2 = ‖δ₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hfn, hd.deriv, hnorm]; ring
  have hint_rhs : ∫ δ₀ : EuclideanSpace ℝ (Fin 1),
      deriv (fun θ : ℝ ↦ (f (x + δ₀) θ - g x) ^ 2) 1 ∂(centeredGaussian 1) = 2 := by
    simp_rw [hderiv_sq]
    rw [integral_const_mul, (integrable_and_integral_norm_sq_centeredGaussian 1).2]; simp
  refine ⟨by rw [hmean0]; ring, by rw [hexact0, deriv_const], hint_rhs, ?_⟩
  rw [hmean0, hint_rhs]; norm_num

end TwoGroupDebiasing

end Papers.arxiv_2311_15283
