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
# Four-Group HJB PDE Nonlinearity Debiasing and Joint Non-Vacuity

Formalization of Subsection 4.2 (*Bias from the PDE Nonlinearity*), Appendix A.2
(*Proof of Theorem 4.2*), and Appendix B.1 (*Hamilton-Jacobi-Bellman PDE*) of Zheyuan Hu,
Zhouhao Yang, Yezhen Wang, George Em Karniadakis, and Kenji Kawaguchi, *Bias-Variance Trade-Off
in Physics-Informed Neural Networks with Randomized Smoothing for High-Dimensional PDEs*,
`arXiv:2311.15283` (`main.tex`, lines 202–253, 666–688, and
690–728), verified under standard Lean axioms.

## Main declarations

- **Two-group HJB bias decomposition & witnesses**: `integral_mseDebiasedHjbLoss_eq`,
  `mseDebiasedHjbLoss_vanilla_strict_bias`, `biasedHjbLoss_vanilla_strict_bias`.
- **Theorem 4.2 (four-group HJB loss & gradient debiasing)**:
  `integral_fullDebiasedHjbLoss_vanilla_eq`, `integral_fullDebiasedHjbLoss_antithetic_eq`,
  `integral_fderiv_fullDebiasedHjbLoss_vanilla_eq`,
  `integral_gradient_fullDebiasedHjbLoss_vanilla_eq`,
  `integral_fderiv_fullDebiasedHjbLoss_antithetic_eq`,
  `integral_gradient_fullDebiasedHjbLoss_antithetic_eq`.
- **Joint intended-domain non-vacuity**: `hjbDebiasing_joint_nonvacuity`.

## Source correspondence

- `main.tex`: Subsection 4.2 (`\label{thm:unbiased2}`,
  lines 202–253), Appendix A.2 (lines 666–688), and Appendix B.1 (lines 690–728).
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Laplacian NeuralNetwork PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_15283

/-! ### 1. Gaussian Batch, Four-Group Product-Measure, and Stein Integrator Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem memLp_sum_finset_hjb {ι α V : Type*} [NormedAddCommGroup V] [MeasurableSpace α]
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

private theorem integral_centeredGaussian_id_hjb (σ : ℝ) :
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

private theorem integrable_centeredGaussian_id_hjb (σ : ℝ) :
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

private theorem integrable_and_integral_norm_sq_centeredGaussian_hjb (σ : ℝ) :
    Integrable (fun δ₀ : E ↦ ‖δ₀‖ ^ 2) (centeredGaussian σ) ∧
      ∫ δ₀ : E, ‖δ₀‖ ^ 2 ∂(centeredGaussian σ) = σ ^ 2 * (Module.finrank ℝ E : ℝ) := by
  have hstd_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) := by
    have hpoly : HasPolynomialGrowth (fun z : E ↦ ‖z‖ ^ 2) := by
      rw [hasPolynomialGrowth_real_iff]
      refine ⟨1, 2, zero_le_one, fun z ↦ ?_⟩
      simp [abs_of_nonneg (sq_nonneg ‖z‖)]
    simpa using hpoly.integrable_comp_add_smul_stdGaussian (by fun_prop) 1 0
  have heq : ((fun δ₀ : E ↦ ‖δ₀‖ ^ 2) ∘ fun z : E ↦ σ • z) = fun z ↦ σ ^ 2 * ‖z‖ ^ 2 := by
    ext z; simp only [Function.comp_apply]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨?_, ?_⟩
  · rw [centeredGaussian_def, integrable_map_measure (by fun_prop) (by fun_prop), heq]
    exact hstd_int.const_mul (σ ^ 2)
  · rw [centeredGaussian_def, integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul, Optimization.integral_norm_sq_stdGaussian]

omit [BorelSpace E] in
private theorem isIIDGaussianBatch_map_eq_hjb {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    Measure.map (fun ω (i : Fin K) ↦ δ i ω) μ = iidGaussianBatchSpace K σ := by
  rw [isIIDGaussianBatch_iff] at hδ
  rw [hδ.1.map_fun_eq_pi_map (fun i ↦ (hδ.2 i).1), iidGaussianBatchSpace_def]
  exact congrArg Measure.pi (funext fun i ↦ (hδ.2 i).2)

omit [BorelSpace E] in
private theorem isIIDGaussianBatch_aemeasurable_vec_hjb {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    AEMeasurable (fun ω (i : Fin K) ↦ δ i ω) μ :=
  AEMeasurable.of_eval fun i ↦ ((isIIDGaussianBatch_iff σ δ μ).mp hδ |>.2 i).1

omit [BorelSpace E] in
private theorem isMultiGroupIIDGaussian_batch_hjb {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (g : Fin m) :
    IsIIDGaussianBatch σ (δ g) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  rw [isIIDGaussianBatch_iff]
  have hinj : Function.Injective (fun i : Fin K ↦ (g, i)) :=
    fun _ _ hij ↦ (Prod.ext_iff.mp hij).2
  have hp : iIndepFun (fun i ↦ Function.uncurry δ (g, i)) μ := hδ'.1.precomp hinj
  exact ⟨hp, fun i ↦ hδ'.2 g i⟩

private theorem isMultiGroupIIDGaussian_map_curry_eq_hjb {m K : ℕ} {Ω : Type*}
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

private theorem isMultiGroupIIDGaussian_iIndepFun_batch_hjb {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    iIndepFun (fun (g : Fin m) ω (i : Fin K) ↦ δ g i ω) μ := by
  have haem : ∀ g : Fin m, AEMeasurable (fun ω (i : Fin K) ↦ δ g i ω) μ :=
    fun g ↦ isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g)
  rw [iIndepFun_iff_map_fun_eq_pi_map haem, isMultiGroupIIDGaussian_map_curry_eq_hjb hδ]
  exact congrArg Measure.pi (funext fun g ↦
    (isIIDGaussianBatch_map_eq_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g)).symm)

private theorem isMultiGroupIIDGaussian_map_pair_eq_hjb {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    {g₁ g₂ : Fin m} (hg : g₁ ≠ g₂) :
    Measure.map (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ =
      (iidGaussianBatchSpace K σ).prod (iidGaussianBatchSpace K σ) := by
  have hind := (isMultiGroupIIDGaussian_iIndepFun_batch_hjb hδ).indepFun hg
  have haem1 := isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₁)
  have haem2 := isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₂)
  rw [(indepFun_iff_map_prod_eq_prod_map_map haem1 haem2).mp hind,
    isIIDGaussianBatch_map_eq_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₁),
    isIIDGaussianBatch_map_eq_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₂)]

omit [BorelSpace E] in
private theorem integrable_batch_avg_hjb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {ψ : E → V}
    (hψ : Integrable ψ (centeredGaussian σ)) :
    Integrable (fun ω ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (δ i ω)) μ := by
  rw [isIIDGaussianBatch_iff] at hδ
  refine (integrable_finsetSum _ fun i _ ↦ ?_).smul (K : ℝ)⁻¹
  have hmap : Integrable ψ (Measure.map (δ i) μ) := by rwa [(hδ.2 i).2]
  exact (integrable_map_measure hmap.aestronglyMeasurable (hδ.2 i).1).mp hmap

omit [BorelSpace E] in
private theorem integral_batch_avg_eq_hjb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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

private theorem integral_pair_batch_smul_hjb {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) {g₁ g₂ : Fin m} (hg : g₁ ≠ g₂)
    {α : (Fin K → E) → ℝ} {β : (Fin K → E) → V}
    (hα : Integrable α (iidGaussianBatchSpace K σ))
    (hβ : Integrable β (iidGaussianBatchSpace K σ)) :
    Integrable (fun ω ↦ α (fun i ↦ δ g₁ i ω) • β (fun i ↦ δ g₂ i ω)) μ ∧
      ∫ ω, α (fun i ↦ δ g₁ i ω) • β (fun i ↦ δ g₂ i ω) ∂μ =
        (∫ ω, α (fun i ↦ δ g₁ i ω) ∂μ) • ∫ ω, β (fun i ↦ δ g₂ i ω) ∂μ := by
  have hpair_aem : AEMeasurable (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ :=
    (isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₁)).prodMk
      (isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₂))
  have hpair_map : Measure.map (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ =
      (iidGaussianBatchSpace K σ).prod (iidGaussianBatchSpace K σ) :=
    isMultiGroupIIDGaussian_map_pair_eq_hjb hδ hg
  have hprod_int : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ α p.1 • β p.2)
      ((iidGaussianBatchSpace K σ).prod (iidGaussianBatchSpace K σ)) := hα.smul_prod hβ
  have hm : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦ α p.1 • β p.2)
      (Measure.map (fun ω ↦ (fun i ↦ δ g₁ i ω, fun i ↦ δ g₂ i ω)) μ) := by rwa [hpair_map]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hpair_aem).mp hm, ?_⟩
  have h1 := integral_map hpair_aem hm.aestronglyMeasurable
  rw [hpair_map, integral_prod_smul] at h1
  have hb1 := isIIDGaussianBatch_map_eq_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₁)
  have hae1 : AEStronglyMeasurable α (Measure.map (fun ω i ↦ δ g₁ i ω) μ) := by
    rw [hb1]; exact hα.aestronglyMeasurable
  have hpull1 : ∫ b, α b ∂(iidGaussianBatchSpace K σ) =
      ∫ ω, α (fun i ↦ δ g₁ i ω) ∂μ := by
    rw [← hb1, integral_map
      (isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₁)) hae1]
  have hb2 := isIIDGaussianBatch_map_eq_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₂)
  have hae2 : AEStronglyMeasurable β (Measure.map (fun ω i ↦ δ g₂ i ω) μ) := by
    rw [hb2]; exact hβ.aestronglyMeasurable
  have hpull2 : ∫ b, β b ∂(iidGaussianBatchSpace K σ) =
      ∫ ω, β (fun i ↦ δ g₂ i ω) ∂μ := by
    rw [← hb2, integral_map
      (isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g₂)) hae2]
  exact h1.symm.trans (by rw [hpull1, hpull2])

end Helpers

section InnerProdHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integral_prod_inner_hjb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {u : α → E} {v : β → E} (hu : Integrable u μ) (hv : Integrable v ν) :
    Integrable (fun p : α × β ↦ ⟪u p.1, v p.2⟫_ℝ) (μ.prod ν) ∧
      ∫ p : α × β, ⟪u p.1, v p.2⟫_ℝ ∂(μ.prod ν) = ⟪∫ a, u a ∂μ, ∫ b, v b ∂ν⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  have hcomp : (fun p : α × β ↦ ⟪u p.1, v p.2⟫_ℝ) =
      fun p ↦ ∑ j, ⟪b j, u p.1⟫_ℝ * ⟪b j, v p.2⟫_ℝ := by
    ext p; rw [← b.sum_inner_mul_inner (u p.1) (v p.2)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (u p.1) (b j)]
  have hterm : ∀ j, Integrable (fun p : α × β ↦ ⟪b j, u p.1⟫_ℝ * ⟪b j, v p.2⟫_ℝ)
      (μ.prod ν) := fun j ↦
    ((innerSL ℝ (b j)).integrable_comp hu).mul_prod ((innerSL ℝ (b j)).integrable_comp hv)
  refine ⟨by rw [hcomp]; exact integrable_finsetSum _ fun j _ ↦ hterm j, ?_⟩
  rw [hcomp, integral_finsetSum _ fun j _ ↦ hterm j]
  have hj : ∀ j, ∫ p : α × β, ⟪b j, u p.1⟫_ℝ * ⟪b j, v p.2⟫_ℝ ∂(μ.prod ν) =
      ⟪∫ a, u a ∂μ, b j⟫_ℝ * ⟪b j, ∫ c, v c ∂ν⟫_ℝ := fun j ↦ by
    rw [integral_prod_mul (fun a ↦ ⟪b j, u a⟫_ℝ) (fun c ↦ ⟪b j, v c⟫_ℝ)]
    have h1 := (innerSL ℝ (b j)).integral_comp_comm hu
    have h2 := (innerSL ℝ (b j)).integral_comp_comm hv
    change (∫ a, (innerSL ℝ (b j)) (u a) ∂μ) * (∫ c, (innerSL ℝ (b j)) (v c) ∂ν) = _
    rw [h1, h2]
    change ⟪b j, ∫ a, u a ∂μ⟫_ℝ * ⟪b j, ∫ c, v c ∂ν⟫_ℝ = _
    rw [real_inner_comm (b j) (∫ a, u a ∂μ)]
  simp_rw [hj, b.sum_inner_mul_inner]

private theorem integral_prod_inner_comp_clm_hjb {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {u : α → E} {D : β → (Θ →L[ℝ] E)} (hu : Integrable u μ) (hD : Integrable D ν) :
    Integrable (fun p : α × β ↦ (innerSL ℝ (u p.1)).comp (D p.2)) (μ.prod ν) ∧
      ∫ p : α × β, (innerSL ℝ (u p.1)).comp (D p.2) ∂(μ.prod ν) =
        (innerSL ℝ (∫ a, u a ∂μ)).comp (∫ b, D b ∂ν) := by
  let b := stdOrthonormalBasis ℝ E
  have hcomp : (fun p : α × β ↦ (innerSL ℝ (u p.1)).comp (D p.2)) =
      fun p ↦ ∑ j, ⟪b j, u p.1⟫_ℝ • ((innerSL ℝ (b j)).comp (D p.2)) := by
    ext p w
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [← b.sum_inner_mul_inner (u p.1) (D p.2 w)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (u p.1) (b j)]
  have hterm : ∀ j, Integrable
      (fun p : α × β ↦ ⟪b j, u p.1⟫_ℝ • ((innerSL ℝ (b j)).comp (D p.2))) (μ.prod ν) :=
    fun j ↦ ((innerSL ℝ (b j)).integrable_comp hu).smul_prod
      (((ContinuousLinearMap.compL ℝ Θ E ℝ) (innerSL ℝ (b j))).integrable_comp hD)
  refine ⟨by rw [hcomp]; exact integrable_finsetSum _ fun j _ ↦ hterm j, ?_⟩
  rw [hcomp, integral_finsetSum _ fun j _ ↦ hterm j]
  have hj : ∀ j, ∫ p : α × β, ⟪b j, u p.1⟫_ℝ • ((innerSL ℝ (b j)).comp (D p.2)) ∂(μ.prod ν) =
      ⟪b j, ∫ a, u a ∂μ⟫_ℝ • ((innerSL ℝ (b j)).comp (∫ c, D c ∂ν)) := fun j ↦ by
    rw [integral_prod_smul (fun a ↦ ⟪b j, u a⟫_ℝ) (fun c ↦ (innerSL ℝ (b j)).comp (D c))]
    have h1 := (innerSL ℝ (b j)).integral_comp_comm hu
    have h2 := ((ContinuousLinearMap.compL ℝ Θ E ℝ) (innerSL ℝ (b j))).integral_comp_comm hD
    change (∫ a, (innerSL ℝ (b j)) (u a) ∂μ) •
      (∫ c, ((ContinuousLinearMap.compL ℝ Θ E ℝ) (innerSL ℝ (b j))) (D c) ∂ν) = _
    rw [h1, h2]; rfl
  simp_rw [hj]
  ext w
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← b.sum_inner_mul_inner (∫ a, u a ∂μ) ((∫ c, D c ∂ν) w)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (∫ a, u a ∂μ) (b j)]

end InnerProdHelpers

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem map_four_groups_eq_prod_prod_hjb {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin 4 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    let ν := iidGaussianBatchSpace (E := E) K σ
    AEMeasurable (fun ω ↦ ((fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω),
        (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω))) μ ∧
      Measure.map (fun ω ↦ ((fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω),
          (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω))) μ = (ν.prod ν).prod (ν.prod ν) := by
  intro ν
  set B : Ω → Fin 4 → Fin K → E := fun ω g i ↦ δ g i ω
  have hB_aem : AEMeasurable B μ := AEMeasurable.of_eval fun g ↦
    isIIDGaussianBatch_aemeasurable_vec_hjb (isMultiGroupIIDGaussian_batch_hjb hδ g)
  let Φ : (Fin 4 → Fin K → E) → ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) :=
    fun b ↦ ((b 0, b 1), (b 2, b 3))
  let Ψ : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) → (Fin 4 → Fin K → E) :=
    fun p g ↦ match g with
      | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2.1 | ⟨3, _⟩ => p.2.2
  have hΦ : Measurable Φ := by fun_prop
  have hΨ : Measurable Ψ := Measurable.of_eval fun g ↦ by fin_cases g <;> fun_prop
  refine ⟨hΦ.comp_aemeasurable hB_aem, ?_⟩
  have hcomp : Φ ∘ B = fun ω ↦ ((fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω),
      (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω)) := rfl
  rw [← hcomp, ← hΦ.aemeasurable.map_map_of_aemeasurable hB_aem,
    isMultiGroupIIDGaussian_map_curry_eq_hjb hδ]
  have hΨ_map : Measure.map Ψ ((ν.prod ν).prod (ν.prod ν)) = Measure.pi (fun _ : Fin 4 ↦ ν) := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    have hpre : Ψ ⁻¹' Set.univ.pi t = (t 0 ×ˢ t 1) ×ˢ (t 2 ×ˢ t 3) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩,
        fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ g ↦ by fin_cases g <;> assumption⟩
    rw [Measure.map_apply hΨ (MeasurableSet.univ_pi ht), hpre, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    ring
  rw [← hΨ_map, Measure.map_map hΦ hΨ]
  have hid : Φ ∘ Ψ = id := by ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
  rw [hid, Measure.map_id]

private theorem pull_stdGaussian_to_centeredGaussian_hjb {V : Type*} [NormedAddCommGroup V]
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

private theorem integrable_and_integral_gradDeltaVanilla_hjb {σ : ℝ} (hσ : 0 < σ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (x : E) :
    Integrable (gradDeltaVanilla σ g x) (centeredGaussian σ) ∧
      ∫ δ₀, gradDeltaVanilla σ g x δ₀ ∂(centeredGaussian σ) =
        gradient (Optimization.gaussianSmooth σ g) x := by
  have h := pull_stdGaussian_to_centeredGaussian_hjb (E := E) hσ.ne'
    (hg_poly.integrable_steinGradIntegrand hg_meas σ x)
    (H := gradDeltaVanilla σ g x)
    (fun δ₀ ↦ by
      simp only [steinGradIntegrand_apply, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      rw [gradDeltaVanilla_apply]; congr 1; field_simp [hσ.ne'])
  exact ⟨h.1, h.2.trans (gradient_gaussianSmooth hσ hg_meas hg_poly x).symm⟩

private theorem integrable_and_integral_gradDeltaAntithetic_hjb {σ : ℝ} (hσ : 0 < σ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (x : E) :
    Integrable (gradDeltaAntithetic σ g x) (centeredGaussian σ) ∧
      ∫ δ₀, gradDeltaAntithetic σ g x δ₀ ∂(centeredGaussian σ) =
        gradient (Optimization.gaussianSmooth σ g) x := by
  have h := pull_stdGaussian_to_centeredGaussian_hjb (E := E) hσ.ne'
    (hg_poly.integrable_steinGradAntithetic hg_meas σ x)
    (H := gradDeltaAntithetic σ g x)
    (fun δ₀ ↦ by
      simp only [steinGradAntithetic_apply, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      rw [gradDeltaAntithetic_apply]; congr 1; field_simp [hσ.ne'])
  exact ⟨h.1, h.2.trans (gradient_gaussianSmooth_eq_antithetic hσ hg_meas hg_poly x).symm⟩

private theorem integrable_and_integral_comp_centeredGaussian_hjb {σ : ℝ} (hσ : 0 < σ)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (x : E) :
    Integrable (fun δ₀ ↦ g (x + δ₀)) (centeredGaussian σ) ∧
      ∫ δ₀, g (x + δ₀) ∂(centeredGaussian σ) = Optimization.gaussianSmooth σ g x := by
  have h := pull_stdGaussian_to_centeredGaussian_hjb (E := E) hσ.ne'
    (hg_poly.integrable_comp_add_smul_stdGaussian hg_meas σ x)
    (H := fun δ₀ ↦ g (x + δ₀))
    (fun δ₀ ↦ by simp [smul_smul, mul_inv_cancel₀ hσ.ne'])
  exact ⟨h.1, h.2.trans (Optimization.gaussianSmooth_def σ g x).symm⟩

omit [BorelSpace E] in
private theorem hasFDerivAt_integral_centeredGaussian_vec_hjb
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {σ : ℝ} {ψ : E → Θ → E} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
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

private theorem integral_gradient_of_integral_fderiv_hjb {Θ Ω : Type*} [NormedAddCommGroup Θ]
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

end Helpers

/-! ### 2. Two-Group HJB Residual Bias and Strict-Bias Witnesses -/

section HJBBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Residual PDE-nonlinearity bias of the two-group MSE-debiased HJB loss `mseDebiasedHjbLoss`:
even after MSE debiasing, the expectation equals
$(\|\nabla_x u(x;\theta)\|^2 + \mathbb{E}[\|\widehat{G} - \nabla_x u\|^2] - g(x))^2$ rather than
the exact loss $(\|\nabla_x u(x;\theta)\|^2 - g(x))^2$. -/
theorem integral_mseDebiasedHjbLoss_eq {Θ : Type*} {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin 2 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (ψ : E → Θ → E) (g : E → ℝ) (x : E) (θ : Θ)
    (hψ_lp : MemLp (fun δ₀ ↦ ψ δ₀ θ) 2 (centeredGaussian σ)) :
    let G : Θ → (Fin K → E) → E := fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ'
    let gExact : E := ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ)
    ∫ ω, mseDebiasedHjbLoss G g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
        (∫ ω, ‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2 ∂μ - g x) ^ 2 ∧
      ∫ ω, ‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2 ∂μ =
        ‖gExact‖ ^ 2 + ∫ ω, ‖G θ (fun i ↦ δ 0 i ω) - gExact‖ ^ 2 ∂μ := by
  intro G gExact
  have hG_lp_nu : MemLp (G θ) 2 (iidGaussianBatchSpace K σ) := by
    rw [iidGaussianBatchSpace_def]
    exact (memLp_sum_finset_hjb Finset.univ fun i _ ↦
      hψ_lp.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin K ↦ centeredGaussian σ) i)).const_smul _
  have hG_sq_nu : Integrable (fun b : Fin K → E ↦ ‖G θ b‖ ^ 2) (iidGaussianBatchSpace K σ) :=
    hG_lp_nu.integrable_norm_pow (by norm_num)
  have hnormsq_nu : Integrable (fun b : Fin K → E ↦ ‖G θ b‖ ^ 2 - g x)
      (iidGaussianBatchSpace K σ) := hG_sq_nu.sub (integrable_const (g x))
  have hsmul := integral_pair_batch_smul_hjb (V := ℝ) hδ (by decide : (0 : Fin 2) ≠ 1)
    hnormsq_nu hnormsq_nu
  have hb0 := isMultiGroupIIDGaussian_batch_hjb hδ 0
  have hb1 := isMultiGroupIIDGaussian_batch_hjb hδ 1
  have hmap01 : ∫ ω, (‖G θ (fun i ↦ δ 1 i ω)‖ ^ 2 - g x) ∂μ =
      ∫ ω, (‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2 - g x) ∂μ := by
    have hae0 : AEStronglyMeasurable (fun b : Fin K → E ↦ ‖G θ b‖ ^ 2 - g x)
        (Measure.map (fun ω i ↦ δ 0 i ω) μ) := by
      rw [isIIDGaussianBatch_map_eq_hjb hb0]; exact hnormsq_nu.aestronglyMeasurable
    have hae1 : AEStronglyMeasurable (fun b : Fin K → E ↦ ‖G θ b‖ ^ 2 - g x)
        (Measure.map (fun ω i ↦ δ 1 i ω) μ) := by
      rw [isIIDGaussianBatch_map_eq_hjb hb1]; exact hnormsq_nu.aestronglyMeasurable
    rw [← integral_map (isIIDGaussianBatch_aemeasurable_vec_hjb hb1) hae1,
      ← integral_map (isIIDGaussianBatch_aemeasurable_vec_hjb hb0) hae0,
      isIIDGaussianBatch_map_eq_hjb hb1, isIIDGaussianBatch_map_eq_hjb hb0]
  have hG0_lp : MemLp (fun ω ↦ G θ (fun i ↦ δ 0 i ω)) 2 μ := by
    have hm : MemLp (G θ) 2 (Measure.map (fun ω i ↦ δ 0 i ω) μ) := by
      rwa [isIIDGaussianBatch_map_eq_hjb hb0]
    exact hm.comp_of_map (isIIDGaussianBatch_aemeasurable_vec_hjb hb0)
  have hG0_sq : Integrable (fun ω ↦ ‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2) μ :=
    hG0_lp.integrable_norm_pow (by norm_num)
  have hpart1 : ∫ ω, mseDebiasedHjbLoss G g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
      (∫ ω, ‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2 ∂μ - g x) ^ 2 := by
    have heq : (fun ω ↦ mseDebiasedHjbLoss G g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
        fun ω ↦ (‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2 - g x) • (‖G θ (fun i ↦ δ 1 i ω)‖ ^ 2 - g x) := by
      ext ω; simp [mseDebiasedHjbLoss_apply]
    rw [heq, hsmul.2, hmap01, integral_sub hG0_sq (integrable_const (g x)), integral_const]
    simp [sq]
  refine ⟨hpart1, ?_⟩
  have hG0_int : Integrable (fun ω ↦ G θ (fun i ↦ δ 0 i ω)) μ := hG0_lp.integrable one_le_two
  have hG0_mean : ∫ ω, G θ (fun i ↦ δ 0 i ω) ∂μ = gExact :=
    integral_batch_avg_eq_hjb hK hb0 (hψ_lp.integrable one_le_two)
  have hint_inner : Integrable (fun ω ↦ 2 * ⟪G θ (fun i ↦ δ 0 i ω), gExact⟫_ℝ) μ := by
    have h1 := (innerSL ℝ gExact).integrable_comp hG0_int
    have h1' : Integrable (fun ω ↦ ⟪G θ (fun i ↦ δ 0 i ω), gExact⟫_ℝ) μ :=
      h1.congr (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    exact h1'.const_mul 2
  have hmean_inner : ∫ ω, 2 * ⟪G θ (fun i ↦ δ 0 i ω), gExact⟫_ℝ ∂μ = 2 * ‖gExact‖ ^ 2 := by
    rw [integral_const_mul]
    have heq : (fun ω ↦ ⟪G θ (fun i ↦ δ 0 i ω), gExact⟫_ℝ) =
        fun ω ↦ (innerSL ℝ gExact) (G θ (fun i ↦ δ 0 i ω)) := by ext ω; exact real_inner_comm _ _
    rw [heq, (innerSL ℝ gExact).integral_comp_comm hG0_int, hG0_mean]; simp
  have h1 : Integrable (fun ω ↦ ‖G θ (fun i ↦ δ 0 i ω)‖ ^ 2 -
      2 * ⟪G θ (fun i ↦ δ 0 i ω), gExact⟫_ℝ) μ := hG0_sq.sub hint_inner
  simp_rw [norm_sub_sq_real]
  rw [integral_add h1 (integrable_const _), integral_sub hG0_sq hint_inner, hmean_inner,
    integral_const]
  simp; ring

/-- Concrete witness of nonzero PDE-nonlinearity bias in `mseDebiasedHjbLoss` for `mcGradVanilla`:
for constant $f(y; \theta) = 1$, $g = 0$, $x \in E$, $\sigma > 0$, $K > 0$, and nontrivial $E$,
the exact HJB loss vanishes whereas the two-group MSE-debiased HJB loss has strictly positive
expectation $(d / (K \sigma^2))^2 > 0$. -/
theorem mseDebiasedHjbLoss_vanilla_strict_bias [Nontrivial E] {K : ℕ} (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) {δ : Fin 2 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (x : E) :
    let f : E → ℝ → ℝ := fun _ _ ↦ 1
    let g : E → ℝ := fun _ ↦ 0
    exactHjbNonlinLoss σ f g x 1 = 0 ∧
      ∫ ω, mseDebiasedHjbLoss (mcGradVanilla σ f x) g x 1
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
        ((Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2)) ^ 2 ∧
      0 < ∫ ω, mseDebiasedHjbLoss (mcGradVanilla σ f x) g x 1
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ := by
  intro f g
  have hsm : smoothedModel σ f 1 = fun _ ↦ (1 : ℝ) := by
    ext y; rw [smoothedModel_apply]; exact Optimization.gaussianSmooth_const σ 1 y
  have hexact : exactHjbNonlinLoss σ f g x 1 = 0 := by
    simp [exactHjbNonlinLoss_apply, hsm, g]
  have hψ_lp : MemLp (fun δ₀ : E ↦ gradDeltaVanilla σ (fun y ↦ f y 1) x δ₀) 2
      (centeredGaussian σ) := by
    have heq : (fun δ₀ : E ↦ gradDeltaVanilla σ (fun y ↦ f y 1) x δ₀) =
        fun δ₀ ↦ (σ ^ 2)⁻¹ • δ₀ := by ext δ₀; simp [gradDeltaVanilla_apply, f]
    rw [heq]
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    have hns : (fun δ₀ : E ↦ ‖(σ ^ 2)⁻¹ • δ₀‖ ^ 2) = fun δ₀ ↦ ((σ ^ 2)⁻¹ ^ 2) * ‖δ₀‖ ^ 2 := by
      ext δ₀; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hns]; exact (integrable_and_integral_norm_sq_centeredGaussian_hjb σ).1.const_mul _
  have hmse := integral_mseDebiasedHjbLoss_eq hK hδ
    (fun δ₀ θ' ↦ gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀) g x 1 hψ_lp
  have hb0 := isMultiGroupIIDGaussian_batch_hjb hδ 0
  have hnorm_mean : ∫ ω, ‖mcGradVanilla σ f x 1 (fun i ↦ δ 0 i ω)‖ ^ 2 ∂μ =
      (Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2) := by
    have hG_eq : ∀ ω, mcGradVanilla σ f x 1 (fun i ↦ δ 0 i ω) =
        ((K : ℝ) * σ ^ 2)⁻¹ • ∑ i : Fin K, δ 0 i ω := fun ω ↦ by
      simp only [mcGradVanilla_def, gradDeltaVanilla_apply, f, mul_one, ← Finset.smul_sum,
        smul_smul, mul_inv_rev, mul_comm]
    have hns_eq : (fun ω ↦ ‖mcGradVanilla σ f x 1 (fun i ↦ δ 0 i ω)‖ ^ 2) =
        fun ω ↦ (((K : ℝ) * σ ^ 2)⁻¹ ^ 2) *
          ∑ i : Fin K, ∑ j : Fin K, ⟪δ 0 i ω, δ 0 j ω⟫_ℝ := by
      ext ω
      rw [hG_eq ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq]
      simp_rw [sum_inner, inner_sum]
    have hb0' := (isIIDGaussianBatch_iff σ (δ 0) μ).mp hb0
    have hterm_ij : ∀ i j : Fin K, Integrable (fun ω ↦ ⟪δ 0 i ω, δ 0 j ω⟫_ℝ) μ ∧
        ∫ ω, ⟪δ 0 i ω, δ 0 j ω⟫_ℝ ∂μ =
          if i = j then σ ^ 2 * (Module.finrank ℝ E : ℝ) else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have heq : (fun ω ↦ ⟪δ 0 i ω, δ 0 i ω⟫_ℝ) = fun ω ↦ ‖δ 0 i ω‖ ^ 2 := by
          ext ω; exact real_inner_self_eq_norm_sq _
        rw [heq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hmap_int : Integrable (fun δ₀ : E ↦ ‖δ₀‖ ^ 2) (Measure.map (δ 0 i) μ) := by
          rw [(hb0'.2 i).2]; exact (integrable_and_integral_norm_sq_centeredGaussian_hjb σ).1
        refine ⟨(integrable_map_measure hmap_int.aestronglyMeasurable (hb0'.2 i).1).mp hmap_int,
          ?_⟩
        rw [← integral_map (hb0'.2 i).1 hmap_int.aestronglyMeasurable, (hb0'.2 i).2,
          (integrable_and_integral_norm_sq_centeredGaussian_hjb σ).2]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        have hpair_map : Measure.map (fun ω ↦ (δ 0 i ω, δ 0 j ω)) μ =
            (centeredGaussian σ).prod (centeredGaussian σ) := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map (hb0'.2 i).1 (hb0'.2 j).1).mp
            (hb0'.1.indepFun hij), (hb0'.2 i).2, (hb0'.2 j).2]
        have hpi := integral_prod_inner_hjb (integrable_centeredGaussian_id_hjb (E := E) σ)
          (integrable_centeredGaussian_id_hjb (E := E) σ)
        have haem_p : AEMeasurable (fun ω ↦ (δ 0 i ω, δ 0 j ω)) μ :=
          (hb0'.2 i).1.prodMk (hb0'.2 j).1
        have hm_int : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ)
            (Measure.map (fun ω ↦ (δ 0 i ω, δ 0 j ω)) μ) := by
          rw [hpair_map]; exact hpi.1
        refine ⟨(integrable_map_measure hm_int.aestronglyMeasurable haem_p).mp hm_int, ?_⟩
        have heq := integral_map haem_p hm_int.aestronglyMeasurable
        rw [hpair_map, hpi.2, integral_centeredGaussian_id_hjb, inner_zero_left] at heq
        exact heq.symm
    rw [hns_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hterm_ij i j).1]
    have h1 : ∀ i : Fin K, ∫ ω, ∑ j : Fin K, ⟪δ 0 i ω, δ 0 j ω⟫_ℝ ∂μ =
        σ ^ 2 * (Module.finrank ℝ E : ℝ) := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hterm_ij i j).1]
      have hj : ∀ j : Fin K, ∫ ω, ⟪δ 0 i ω, δ 0 j ω⟫_ℝ ∂μ =
          if i = j then σ ^ 2 * (Module.finrank ℝ E : ℝ) else 0 := fun j ↦ (hterm_ij i j).2
      simp_rw [hj]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hσne : σ ≠ 0 := hσ.ne'
    field_simp
  have hval_eq : ∫ ω, mseDebiasedHjbLoss (mcGradVanilla σ f x) g x 1
      (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) ∂μ =
      ((Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2)) ^ 2 := by
    have h1 := hmse.1
    have hmc : (fun θ' (b : Fin K → E) ↦
        (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y θ') x (b i)) =
        mcGradVanilla σ f x := by ext θ' b; exact (mcGradVanilla_def σ f x θ' b).symm
    rw [show (fun ω ↦ mseDebiasedHjbLoss (fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K,
        gradDeltaVanilla σ (fun y ↦ f y θ') x (b i)) g x 1
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun ω ↦ mseDebiasedHjbLoss (mcGradVanilla σ f x) g x 1
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) from by rw [hmc]] at h1
    rw [show (fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ i : Fin K,
        gradDeltaVanilla σ (fun y ↦ f y 1) x (δ 0 i ω)‖ ^ 2) =
      fun ω ↦ ‖mcGradVanilla σ f x 1 (fun i ↦ δ 0 i ω)‖ ^ 2 from by
        ext ω; rw [← hmc]] at h1
    rw [h1, hnorm_mean]; simp [g]
  refine ⟨hexact, hval_eq, ?_⟩
  rw [hval_eq]
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  positivity

/-- Single-group plug-in HJB loss `biasedHjbLoss` is strictly biased on constant $f \equiv 1$,
$g = 0$, $x \in E$, $\sigma > 0$, $K > 0$, and nontrivial $E$: its expectation is at least
$(d / (K \sigma^2))^2 > 0$, whereas `exactHjbNonlinLoss` vanishes. -/
theorem biasedHjbLoss_vanilla_strict_bias [Nontrivial E] {K : ℕ} (hK : 0 < K)
    {σ : ℝ} (hσ : 0 < σ) (x : E) :
    let f : E → ℝ → ℝ := fun _ _ ↦ 1
    let g : E → ℝ := fun _ ↦ 0
    let ν := iidGaussianBatchSpace (E := E) K σ
    exactHjbNonlinLoss σ f g x 1 = 0 ∧
      ((Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2)) ^ 2 ≤
        ∫ b, biasedHjbLoss (mcGradVanilla σ f x) g x 1 b ∂ν ∧
      0 < ∫ b, biasedHjbLoss (mcGradVanilla σ f x) g x 1 b ∂ν := by
  intro f g ν
  have hδ := isMultiGroupIIDGaussian_eval (E := E) 2 K σ
  have hw := mseDebiasedHjbLoss_vanilla_strict_bias hK hσ hδ x
  have hb0 := isMultiGroupIIDGaussian_batch_hjb hδ 0
  have hG_lp : MemLp (fun b : Fin K → E ↦ ‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) 2 ν := by
    have hG_eq : (fun b : Fin K → E ↦ mcGradVanilla σ f x 1 b) =
        fun b ↦ ((K : ℝ) * σ ^ 2)⁻¹ • ∑ i : Fin K, b i := by
      ext b
      simp only [mcGradVanilla_def, gradDeltaVanilla_apply, f, mul_one, ← Finset.smul_sum,
        smul_smul, mul_inv_rev, mul_comm]
    have hfn_eq : (fun b : Fin K → E ↦ ‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) =
        fun b ↦ ‖((K : ℝ) * σ ^ 2)⁻¹ • ∑ i : Fin K, b i‖ ^ 2 - g x := by
      ext b; rw [congrFun hG_eq b]
    have hsum_cont : Continuous (fun b : Fin K → E ↦ ∑ i : Fin K, b i) := by fun_prop
    have hcont : Continuous (fun b : Fin K → E ↦ ‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) := by
      rw [hfn_eq]
      exact (((continuous_const.smul hsum_cont).norm).pow 2).sub continuous_const
    have hns_eq : (fun b : Fin K → E ↦ (‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) ^ 2) =
        fun b ↦ ((((K : ℝ) * σ ^ 2)⁻¹ ^ 2) ^ 2) *
          (∑ i : Fin K, ∑ j : Fin K, ⟪b i, b j⟫_ℝ) ^ 2 := by
      ext b
      have hG_b : mcGradVanilla σ f x 1 b = ((K : ℝ) * σ ^ 2)⁻¹ • ∑ i : Fin K, b i := by
        simp only [mcGradVanilla_def, gradDeltaVanilla_apply, f, mul_one, ← Finset.smul_sum,
          smul_smul, mul_inv_rev, mul_comm]
      rw [hG_b, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq]
      simp_rw [g, sub_zero, sum_inner, inner_sum]
      ring
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
    rw [hns_eq]
    have hsum_lp : MemLp (fun b : Fin K → E ↦ ∑ i : Fin K, b i) 4 ν := by
      rw [show ν = Measure.pi (fun _ : Fin K ↦ centeredGaussian (E := E) σ) from
        iidGaussianBatchSpace_def K σ]
      refine memLp_sum_finset_hjb Finset.univ fun i _ ↦ ?_
      have hid4 : MemLp (fun δ₀ : E ↦ δ₀) 4 (centeredGaussian σ) := by
        refine (MeasureTheory.integrable_norm_rpow_iff (by fun_prop) (by norm_num)
          (by norm_num)).mp ?_
        have hpoly : HasPolynomialGrowth (fun z : E ↦ ‖σ • z‖ ^ 4) := by
          rw [hasPolynomialGrowth_real_iff]
          refine ⟨‖σ‖ ^ 4, 4, by positivity, fun z ↦ ?_⟩
          have hnorm : ‖σ • z‖ = |σ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity), hnorm, mul_pow]
          have h1 : 1 ≤ 1 + ‖z‖ ^ 4 := by linarith [pow_nonneg (norm_nonneg z) 4]
          calc |σ| ^ 4 * ‖z‖ ^ 4 ≤ |σ| ^ 4 * (1 + ‖z‖ ^ 4) := by gcongr; linarith
            _ = ‖σ‖ ^ 4 * (1 + ‖z‖ ^ 4) := by simp [Real.norm_eq_abs]
        have hstd : Integrable (fun z : E ↦ ‖σ • z‖ ^ 4) (stdGaussian E) := by
          simpa using hpoly.integrable_comp_add_smul_stdGaussian (by fun_prop) 1 0
        rw [centeredGaussian_def, integrable_map_measure (by fun_prop) (by fun_prop)]
        exact hstd.congr (Eventually.of_forall fun z ↦ by
          simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_ofNat])
      exact hid4.comp_measurePreserving (measurePreserving_eval _ i)
    have hnorm4 : Integrable (fun b : Fin K → E ↦ ‖∑ i : Fin K, b i‖ ^ 4) ν :=
      hsum_lp.integrable_norm_pow (by norm_num)
    have hsq_le : ∀ b : Fin K → E,
        ‖(∑ i : Fin K, ∑ j : Fin K, ⟪b i, b j⟫_ℝ) ^ 2‖ ≤ ‖‖∑ i : Fin K, b i‖ ^ 4‖ := fun b ↦ by
      have hid_sum : ∑ i : Fin K, ∑ j : Fin K, ⟪b i, b j⟫_ℝ = ‖∑ i : Fin K, b i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; simp_rw [sum_inner, inner_sum]
      rw [hid_sum, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ‖∑ i : Fin K, b i‖]
    exact (hnorm4.mono (by fun_prop) (Eventually.of_forall hsq_le)).const_mul _
  have hvar := ProbabilityTheory.variance_nonneg
    (fun b : Fin K → E ↦ ‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) ν
  rw [ProbabilityTheory.variance_eq_sub hG_lp] at hvar
  have hbiased_eq : (fun b : Fin K → E ↦ biasedHjbLoss (mcGradVanilla σ f x) g x 1 b) =
      (fun b : Fin K → E ↦ ‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) ^ 2 := by
    ext b; simp [biasedHjbLoss_apply]
  have hmean_eq : ∫ b, (‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x) ∂ν =
      (Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2) := by
    have hae : AEStronglyMeasurable (fun b : Fin K → E ↦ ‖mcGradVanilla σ f x 1 b‖ ^ 2 - g x)
        (Measure.map (fun (ω : Fin 2 × Fin K → E) (i : Fin K) ↦ ω (0, i))
          (multiGroupGaussianSpace 2 K σ)) := by
      rw [isIIDGaussianBatch_map_eq_hjb hb0]; exact hG_lp.aestronglyMeasurable
    have h1 := integral_map (isIIDGaussianBatch_aemeasurable_vec_hjb hb0) hae
    rw [isIIDGaussianBatch_map_eq_hjb hb0] at h1
    have hmean_group :
        ∫ (ω : Fin 2 × Fin K → E), ‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2 - g x
          ∂(multiGroupGaussianSpace 2 K σ) =
        (Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2) := by
      have hψ_lp : MemLp (fun δ₀ : E ↦ gradDeltaVanilla σ (fun y ↦ f y 1) x δ₀) 2
          (centeredGaussian σ) := by
        have heq : (fun δ₀ : E ↦ gradDeltaVanilla σ (fun y ↦ f y 1) x δ₀) =
            fun δ₀ ↦ (σ ^ 2)⁻¹ • δ₀ := by ext δ₀; simp [gradDeltaVanilla_apply, f]
        rw [heq]
        refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
        have hns : (fun δ₀ : E ↦ ‖(σ ^ 2)⁻¹ • δ₀‖ ^ 2) = fun δ₀ ↦ ((σ ^ 2)⁻¹ ^ 2) * ‖δ₀‖ ^ 2 := by
          ext δ₀; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hns]; exact (integrable_and_integral_norm_sq_centeredGaussian_hjb σ).1.const_mul _
      have hmse := (integral_mseDebiasedHjbLoss_eq hK hδ
        (fun δ₀ θ' ↦ gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀) g x 1 hψ_lp).1
      have hmc : (fun θ' (b : Fin K → E) ↦
          (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y θ') x (b i)) =
          mcGradVanilla σ f x := by ext θ' b; exact (mcGradVanilla_def σ f x θ' b).symm
      rw [show (fun ω : Fin 2 × Fin K → E ↦ mseDebiasedHjbLoss (fun θ' b ↦
          (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y θ') x (b i)) g x 1
          (fun i ↦ ω (0, i)) (fun i ↦ ω (1, i))) =
        fun ω ↦ mseDebiasedHjbLoss (mcGradVanilla σ f x) g x 1
          (fun i ↦ ω (0, i)) (fun i ↦ ω (1, i)) from by rw [hmc]] at hmse
      rw [show (fun ω : Fin 2 × Fin K → E ↦
          ‖(K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y 1) x (ω (0, i))‖ ^ 2) =
        fun ω ↦ ‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2 from by
          ext ω; rw [← hmc]] at hmse
      have hb0_mem : MemLp (fun (ω : Fin 2 × Fin K → E) ↦
          mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))) 2 (multiGroupGaussianSpace 2 K σ) := by
        have hG_mc : MemLp (mcGradVanilla σ f x 1) 2 (Measure.map
            (fun (ω : Fin 2 × Fin K → E) (i : Fin K) ↦ ω (0, i))
            (multiGroupGaussianSpace 2 K σ)) := by
          rw [isIIDGaussianBatch_map_eq_hjb hb0]
          have hfn : mcGradVanilla σ f x 1 = fun b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K,
              gradDeltaVanilla σ (fun y ↦ f y 1) x (b i) := by
            ext b; exact mcGradVanilla_def σ f x 1 b
          rw [hfn, iidGaussianBatchSpace_def]
          exact (memLp_sum_finset_hjb Finset.univ fun i _ ↦
            hψ_lp.comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin K ↦ centeredGaussian σ) i)).const_smul _
        exact hG_mc.comp_of_map (isIIDGaussianBatch_aemeasurable_vec_hjb hb0)
      have hb0_int : Integrable (fun (ω : Fin 2 × Fin K → E) ↦
          ‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2) (multiGroupGaussianSpace 2 K σ) :=
        hb0_mem.integrable_norm_pow (by norm_num)
      have h2 : ∫ ω, mseDebiasedHjbLoss (mcGradVanilla σ f x) g x 1
          (fun i ↦ ω (0, i)) (fun i ↦ ω (1, i)) ∂(multiGroupGaussianSpace 2 K σ) =
          (∫ ω, (‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2 - g x)
            ∂(multiGroupGaussianSpace 2 K σ)) ^ 2 := by
        rw [hmse, integral_sub hb0_int (integrable_const _), integral_const]; simp
      have hpos_m : 0 ≤ ∫ ω, ‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2 - g x
          ∂(multiGroupGaussianSpace 2 K σ) := by
        simp only [g, sub_zero]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have hsq_val : (∫ ω, ‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2 - g x
          ∂(multiGroupGaussianSpace 2 K σ)) ^ 2 =
          ((Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2)) ^ 2 := by
        rw [← h2]; exact hw.2.1
      have hnn_rhs : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2) := by positivity
      nlinarith [sq_nonneg (∫ ω, ‖mcGradVanilla σ f x 1 (fun i ↦ ω (0, i))‖ ^ 2 - g x
        ∂(multiGroupGaussianSpace 2 K σ) - (Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2))]
    exact h1.trans hmean_group
  have hle : ((Module.finrank ℝ E : ℝ) / ((K : ℝ) * σ ^ 2)) ^ 2 ≤
      ∫ b, biasedHjbLoss (mcGradVanilla σ f x) g x 1 b ∂ν := by
    rw [hbiased_eq]; rw [hmean_eq] at hvar; linarith
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact ⟨hw.1, hle, lt_of_lt_of_le (by positivity) hle⟩

end HJBBias

/-! ### 3. Theorem 4.2: Four-Group Full HJB Debiasing (Loss & Gradient) -/

section HJBFourGroupDebiasing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_fullDebiasedHjbLoss_kernel_eq {Θ : Type*} {K : ℕ} (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (ψ : E → Θ → E) (g : E → ℝ) (x : E) (θ : Θ)
    (hψ : Integrable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ)) :
    let G : Θ → (Fin K → E) → E := fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ'
    let gExact : E := ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ)
    ∫ ω, fullDebiasedHjbLoss G g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)
        (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω) ∂μ = (‖gExact‖ ^ 2 - g x) ^ 2 := by
  intro G gExact
  set ν := iidGaussianBatchSpace (E := E) K σ
  have hG_int : Integrable (G θ) ν :=
    integrable_batch_avg_hjb (isIIDGaussianBatch_eval (E := E) K σ) hψ
  have hG_mean : ∫ b, G θ b ∂ν = gExact :=
    integral_batch_avg_eq_hjb hK (isIIDGaussianBatch_eval (E := E) K σ) hψ
  have hinner_pair := integral_prod_inner_hjb hG_int hG_int
  let F : (Fin K → E) × (Fin K → E) → ℝ := fun p ↦ ⟪G θ p.1, G θ p.2⟫_ℝ - g x
  have hF_int : Integrable F (ν.prod ν) := hinner_pair.1.sub (integrable_const (g x))
  have hF_mean : ∫ p, F p ∂(ν.prod ν) = ‖gExact‖ ^ 2 - g x := by
    rw [integral_sub hinner_pair.1 (integrable_const (g x)), hinner_pair.2, hG_mean,
      real_inner_self_eq_norm_sq, integral_const]; simp
  have h4 := map_four_groups_eq_prod_prod_hjb hδ
  have hprod_int : Integrable
      (fun q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) ↦ F q.1 * F q.2)
      ((ν.prod ν).prod (ν.prod ν)) := hF_int.mul_prod hF_int
  have hae : AEStronglyMeasurable
      (fun q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) ↦ F q.1 * F q.2)
      (Measure.map (fun ω ↦ ((fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω),
          (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω))) μ) := by
    rw [h4.2]; exact hprod_int.aestronglyMeasurable
  have hmap_int := integral_map h4.1 hae
  rw [h4.2, integral_prod_mul F F, hF_mean] at hmap_int
  simpa [F, fullDebiasedHjbLoss_apply, sq] using hmap_int.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_smulRight_le_mul_hjb {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (L : Θ →L[ℝ] ℝ) (v : E) : ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  calc ‖L.smulRight v w‖ = ‖L w‖ * ‖v‖ := by simp [norm_smul]
    _ ≤ (‖L‖ * ‖w‖) * ‖v‖ := by gcongr; exact L.le_opNorm w
    _ = ‖L‖ * ‖v‖ * ‖w‖ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_smulRight_hjb {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] :
    Continuous (fun p : (Θ →L[ℝ] ℝ) × E ↦ p.1.smulRight p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖p.1‖ + ‖p.2‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity, fun q hq ↦ ?_⟩
  have hq1 : dist q p < 1 := lt_of_lt_of_le hq (min_le_left _ _)
  have hqε : dist q p < ε / (2 * M) := lt_of_lt_of_le hq (min_le_right _ _)
  have h1 : ‖q.1 - p.1‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have h2 : ‖q.2 - p.2‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hq2_le : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    have := norm_sub_norm_le q.2 p.2
    linarith
  have hdiff : q.1.smulRight q.2 - p.1.smulRight p.2 =
      (q.1 - p.1).smulRight q.2 + p.1.smulRight (q.2 - p.2) := by
    ext v; simp [ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
  rw [dist_eq_norm, hdiff]
  calc ‖(q.1 - p.1).smulRight q.2 + p.1.smulRight (q.2 - p.2)‖
      ≤ ‖(q.1 - p.1).smulRight q.2‖ + ‖p.1.smulRight (q.2 - p.2)‖ := norm_add_le _ _
    _ ≤ ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖ :=
        add_le_add (norm_smulRight_le_mul_hjb _ _) (norm_smulRight_le_mul_hjb _ _)
    _ ≤ dist q p * (‖p.2‖ + 1) + ‖p.1‖ * dist q p := by gcongr
    _ = dist q p * M := by dsimp [M]; ring
    _ < (ε / (2 * M)) * M := by gcongr
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hjbExact_fderiv_formula {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {gExact : Θ → E} {Dg : Θ →L[ℝ] E} {c : ℝ} {θ₀ : Θ} (h : HasFDerivAt gExact Dg θ₀) :
    fderiv ℝ (fun θ ↦ (‖gExact θ‖ ^ 2 - c) ^ 2) θ₀ =
      (4 * (‖gExact θ₀‖ ^ 2 - c)) • ((innerSL ℝ (gExact θ₀)).comp Dg) := by
  have hns : HasFDerivAt (fun θ ↦ ‖gExact θ‖ ^ 2 - c)
      ((2 : ℝ) • ((innerSL ℝ (gExact θ₀)).comp Dg)) θ₀ := by
    have h1 := h.norm_sq.sub_const c
    convert h1 using 1
    ext v; simp [two_smul]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (‖gExact θ₀‖ ^ 2 - c))
      (‖gExact θ₀‖ ^ 2 - c) := by simpa using hasDerivAt_pow 2 (‖gExact θ₀‖ ^ 2 - c)
  have hcomp := hsq.comp_hasFDerivAt θ₀ hns
  have hclm : (2 * (‖gExact θ₀‖ ^ 2 - c)) • ((2 : ℝ) • ((innerSL ℝ (gExact θ₀)).comp Dg)) =
      (4 * (‖gExact θ₀‖ ^ 2 - c)) • ((innerSL ℝ (gExact θ₀)).comp Dg) := by
    rw [smul_smul]; congr 1; ring
  rw [hclm] at hcomp
  exact hcomp.fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fullDebiasedHjb_fderiv_pair {Θ S : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (G : Θ → S → E) (DG : S → (Θ →L[ℝ] E)) (c : ℝ) (θ₀ : Θ)
    (hG : ∀ b : S, HasFDerivAt (fun θ ↦ G θ b) (DG b) θ₀) (b₁ b₂ : S) :
    HasFDerivAt (fun θ ↦ ⟪G θ b₁, G θ b₂⟫_ℝ - c)
      ((innerSL ℝ (G θ₀ b₁)).comp (DG b₂) + (innerSL ℝ (G θ₀ b₂)).comp (DG b₁)) θ₀ := by
  have hi := ((hG b₁).inner ℝ (hG b₂)).sub_const c
  have hclm : (fderivInnerCLM ℝ (G θ₀ b₁, G θ₀ b₂)).comp ((DG b₁).prod (DG b₂)) =
      (innerSL ℝ (G θ₀ b₁)).comp (DG b₂) + (innerSL ℝ (G θ₀ b₂)).comp (DG b₁) := by
    ext v; simp [real_inner_comm]
  rwa [hclm] at hi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fullDebiasedHjb_fderiv_omega {Θ S : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (G : Θ → S → E) (DG : S → (Θ →L[ℝ] E)) (g : E → ℝ) (x : E) (θ₀ : Θ)
    (hG : ∀ b : S, HasFDerivAt (fun θ ↦ G θ b) (DG b) θ₀) (b₀ b₁ b₂ b₃ : S) :
    let Φv : S × S → ℝ := fun p ↦ ⟪G θ₀ p.1, G θ₀ p.2⟫_ℝ - g x
    let Φd : S × S → (Θ →L[ℝ] ℝ) :=
      fun p ↦ (innerSL ℝ (G θ₀ p.1)).comp (DG p.2) + (innerSL ℝ (G θ₀ p.2)).comp (DG p.1)
    fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss G g x θ b₀ b₁ b₂ b₃) θ₀ =
      Φv (b₀, b₁) • Φd (b₂, b₃) + Φv (b₂, b₃) • Φd (b₀, b₁) := by
  intro Φv Φd
  have hp1 := fullDebiasedHjb_fderiv_pair G DG (g x) θ₀ hG b₀ b₁
  have hp2 := fullDebiasedHjb_fderiv_pair G DG (g x) θ₀ hG b₂ b₃
  have hprod := hp1.mul hp2
  have heq_fn : ((fun θ ↦ ⟪G θ b₀, G θ b₁⟫_ℝ - g x) *
      (fun θ ↦ ⟪G θ b₂, G θ b₃⟫_ℝ - g x)) =
      fun θ ↦ fullDebiasedHjbLoss G g x θ b₀ b₁ b₂ b₃ := by
    ext θ; exact (fullDebiasedHjbLoss_apply G g x θ b₀ b₁ b₂ b₃).symm
  rw [heq_fn] at hprod
  exact hprod.fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_mcVecBatch {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {K : ℕ} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀) (ψ : E → Θ → E)
    (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ δ₀) θ) (b : Fin K → E) :
    HasFDerivAt (fun θ ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ)
      ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (ψ (b i)) θ₀) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin K)))
    (fun i _ ↦ (h_diff (b i) θ₀ hθ₀).hasFDerivAt)
  have heq_s : (∑ i : Fin K, ψ (b i)) = fun θ ↦ ∑ i : Fin K, ψ (b i) θ := by ext θ; simp
  rw [heq_s] at hsum
  exact hsum.const_smul (K : ℝ)⁻¹

private theorem integral_fderiv_fullDebiasedHjbLoss_abstract {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ}
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (G : Θ → (Fin K → E) → E) (gExact : Θ → E) (g : E → ℝ) (x : E) (θ₀ : Θ)
    (Dg : Θ →L[ℝ] E) (DG : (Fin K → E) → (Θ →L[ℝ] E))
    (hG_int : Integrable (G θ₀) (iidGaussianBatchSpace (E := E) K σ))
    (hG_mean : ∫ b, G θ₀ b ∂(iidGaussianBatchSpace (E := E) K σ) = gExact θ₀)
    (hDG_int : Integrable DG (iidGaussianBatchSpace (E := E) K σ))
    (hDG_mean : ∫ b, DG b ∂(iidGaussianBatchSpace (E := E) K σ) = Dg)
    (hDiff_exact : HasFDerivAt gExact Dg θ₀)
    (hDiff_G : ∀ b : Fin K → E, HasFDerivAt (fun θ ↦ G θ b) (DG b) θ₀) :
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss G g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss G g x θ
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀ ∂μ =
        fderiv ℝ (fun θ ↦ (‖gExact θ‖ ^ 2 - g x) ^ 2) θ₀ := by
  let ν := iidGaussianBatchSpace (E := E) K σ
  have hexact_fd := hjbExact_fderiv_formula (c := g x) hDiff_exact
  let Φ_val : (Fin K → E) × (Fin K → E) → ℝ := fun p ↦ ⟪G θ₀ p.1, G θ₀ p.2⟫_ℝ - g x
  let Φ_der : (Fin K → E) × (Fin K → E) → (Θ →L[ℝ] ℝ) :=
    fun p ↦ (innerSL ℝ (G θ₀ p.1)).comp (DG p.2) + (innerSL ℝ (G θ₀ p.2)).comp (DG p.1)
  have hemp_fd : (fun ω : Ω ↦ fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss G g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀) =
      fun ω ↦ Φ_val (fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω) •
          Φ_der (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω) +
        Φ_val (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω) •
          Φ_der (fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω) :=
    funext fun ω ↦ fullDebiasedHjb_fderiv_omega G DG g x θ₀ hDiff_G
      (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)
  have hval_pair := integral_prod_inner_hjb hG_int hG_int
  have hΦval_int : Integrable Φ_val (ν.prod ν) := hval_pair.1.sub (integrable_const (g x))
  have hΦval_mean : ∫ p, Φ_val p ∂(ν.prod ν) = ‖gExact θ₀‖ ^ 2 - g x := by
    rw [integral_sub hval_pair.1 (integrable_const (g x)), hval_pair.2, hG_mean,
      real_inner_self_eq_norm_sq, integral_const]; simp
  have hder1 := integral_prod_inner_comp_clm_hjb hG_int hDG_int
  have hsw1 := Measure.measurePreserving_swap (μ := ν) (ν := ν)
  have hm_d2 : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦
      (innerSL ℝ (G θ₀ p.1)).comp (DG p.2)) (Measure.map Prod.swap (ν.prod ν)) := by
    rw [hsw1.map_eq]; exact hder1.1
  have hder2_int : Integrable (fun p : (Fin K → E) × (Fin K → E) ↦
      (innerSL ℝ (G θ₀ p.2)).comp (DG p.1)) (ν.prod ν) :=
    (integrable_map_measure hm_d2.aestronglyMeasurable hsw1.measurable.aemeasurable).mp hm_d2
  have hder2_mean : ∫ p : (Fin K → E) × (Fin K → E), (innerSL ℝ (G θ₀ p.2)).comp (DG p.1)
      ∂(ν.prod ν) = (innerSL ℝ (gExact θ₀)).comp Dg := by
    have heq := integral_map hsw1.measurable.aemeasurable hm_d2.aestronglyMeasurable
    rw [hsw1.map_eq, hder1.2, hG_mean, hDG_mean] at heq; exact heq.symm
  have hΦder_int : Integrable Φ_der (ν.prod ν) := hder1.1.add hder2_int
  have hΦder_mean : ∫ p, Φ_der p ∂(ν.prod ν) = (2 : ℝ) • ((innerSL ℝ (gExact θ₀)).comp Dg) := by
    rw [integral_add hder1.1 hder2_int, hder1.2, hder2_mean, hG_mean, hDG_mean, two_smul]
  have h4 := map_four_groups_eq_prod_prod_hjb hδ
  have hprod1 : Integrable
      (fun q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) ↦
        Φ_val q.1 • Φ_der q.2) ((ν.prod ν).prod (ν.prod ν)) := hΦval_int.smul_prod hΦder_int
  have hsw2 := Measure.measurePreserving_swap (μ := ν.prod ν) (ν := ν.prod ν)
  have hm_p2 : Integrable
      (fun q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) ↦
        Φ_val q.1 • Φ_der q.2) (Measure.map Prod.swap ((ν.prod ν).prod (ν.prod ν))) := by
    rw [hsw2.map_eq]; exact hprod1
  have hprod2 : Integrable
      (fun q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) ↦
        Φ_val q.2 • Φ_der q.1) ((ν.prod ν).prod (ν.prod ν)) :=
    (integrable_map_measure hm_p2.aestronglyMeasurable hsw2.measurable.aemeasurable).mp hm_p2
  have hprod2_mean : ∫ q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)),
      Φ_val q.2 • Φ_der q.1 ∂((ν.prod ν).prod (ν.prod ν)) =
      (∫ p, Φ_val p ∂(ν.prod ν)) • ∫ p, Φ_der p ∂(ν.prod ν) := by
    have heq := integral_map hsw2.measurable.aemeasurable hm_p2.aestronglyMeasurable
    rw [hsw2.map_eq, integral_prod_smul Φ_val Φ_der] at heq; exact heq.symm
  have hm_sum : Integrable
      (fun q : ((Fin K → E) × (Fin K → E)) × ((Fin K → E) × (Fin K → E)) ↦
        Φ_val q.1 • Φ_der q.2 + Φ_val q.2 • Φ_der q.1)
      (Measure.map (fun ω ↦ ((fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω),
          (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω))) μ) := by rw [h4.2]; exact hprod1.add hprod2
  have hmap_int : Integrable (fun ω ↦ Φ_val (fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω) •
        Φ_der (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω) +
      Φ_val (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω) •
        Φ_der (fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω)) μ :=
    (integrable_map_measure hm_sum.aestronglyMeasurable h4.1).mp hm_sum
  have hmap_val : ∫ ω, (Φ_val (fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω) •
        Φ_der (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω) +
      Φ_val (fun i ↦ δ 2 i ω, fun i ↦ δ 3 i ω) •
        Φ_der (fun i ↦ δ 0 i ω, fun i ↦ δ 1 i ω)) ∂μ =
      fderiv ℝ (fun θ ↦ (‖gExact θ‖ ^ 2 - g x) ^ 2) θ₀ := by
    have heq_map := integral_map h4.1 hm_sum.aestronglyMeasurable
    rw [h4.2, integral_add hprod1 hprod2, integral_prod_smul Φ_val Φ_der, hprod2_mean,
      hΦval_mean, hΦder_mean] at heq_map
    rw [← heq_map, hexact_fd, smul_smul, ← add_smul]
    congr 1; ring
  exact ⟨hemp_fd ▸ hmap_int, by rw [hemp_fd]; exact hmap_val⟩

private theorem integral_fderiv_fullDebiasedHjbLoss_kernel_eq {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (ψ : E → Θ → E) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hψ_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ))
    (hψ_int : Integrable (fun δ₀ ↦ ψ δ₀ θ₀) (centeredGaussian σ))
    (hψ'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (ψ δ₀) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ δ₀) θ) :
    let G : Θ → (Fin K → E) → E := fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ'
    let gExact : Θ → E := fun θ' ↦ ∫ δ₀, ψ δ₀ θ' ∂(centeredGaussian σ)
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss G g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss G g x θ
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀ ∂μ =
        fderiv ℝ (fun θ ↦ (‖gExact θ‖ ^ 2 - g x) ^ 2) θ₀ := by
  intro G gExact
  have hker := hasFDerivAt_integral_centeredGaussian_vec_hjb hs
    (eventually_of_mem hs hψ_meas) hψ_int hψ'_meas h_bound hbound_int h_diff
  let ψ' : E → Θ →L[ℝ] E := fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀
  let Dg : Θ →L[ℝ] E := ∫ δ₀, ψ' δ₀ ∂(centeredGaussian σ)
  let DG : (Fin K → E) → (Θ →L[ℝ] E) := fun b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ' (b i)
  have h_ev := isIIDGaussianBatch_eval (E := E) K σ
  have hG_int_raw := integrable_batch_avg_hjb (V := E) h_ev hψ_int
  have hG_mean_raw := integral_batch_avg_eq_hjb (V := E) hK h_ev hψ_int
  have hDG_int_raw := integrable_batch_avg_hjb (V := Θ →L[ℝ] E) h_ev (ψ := ψ') hker.1
  have hDG_mean_raw := integral_batch_avg_eq_hjb (V := Θ →L[ℝ] E) hK h_ev (ψ := ψ') hker.1
  have hG_int : Integrable (G θ₀) (iidGaussianBatchSpace (E := E) K σ) := hG_int_raw
  have hG_mean : ∫ b, G θ₀ b ∂(iidGaussianBatchSpace (E := E) K σ) = gExact θ₀ := hG_mean_raw
  have hDG_int : Integrable DG (iidGaussianBatchSpace (E := E) K σ) := hDG_int_raw
  have hDG_mean : ∫ b, DG b ∂(iidGaussianBatchSpace (E := E) K σ) = Dg := hDG_mean_raw
  have hDiff_G : ∀ b : Fin K → E, HasFDerivAt (fun θ ↦ G θ b) (DG b) θ₀ := fun b ↦
    hasFDerivAt_mcVecBatch hs ψ h_diff b
  exact integral_fderiv_fullDebiasedHjbLoss_abstract hδ G gExact g x θ₀ Dg DG
    hG_int hG_mean hDG_int hDG_mean hker.2 hDiff_G

/-- Four-group HJB loss unbiasedness (`fullDebiasedHjbLoss`) with the vanilla Stein gradient
estimator `mcGradVanilla`. -/
theorem integral_fullDebiasedHjbLoss_vanilla_eq {Θ : Type*} {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    ∫ ω, fullDebiasedHjbLoss (mcGradVanilla σ f x) g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω) ∂μ =
      exactHjbNonlinLoss σ f g x θ := by
  have hgr := integrable_and_integral_gradDeltaVanilla_hjb hσ hf_meas hf_poly x
  have hker := integral_fullDebiasedHjbLoss_kernel_eq hK hδ
    (fun δ₀ θ' ↦ gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀) g x θ hgr.1
  have hG : (fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y θ') x (b i)) =
      mcGradVanilla σ f x := by ext θ' b; exact (mcGradVanilla_def σ f x θ' b).symm
  rw [hG, hgr.2] at hker
  exact hker.trans (by rw [exactHjbNonlinLoss_apply, smoothedModel_def])

/-- Four-group HJB loss unbiasedness (`fullDebiasedHjbLoss`) with the antithetic Stein gradient
estimator `mcGradAntithetic`. -/
theorem integral_fullDebiasedHjbLoss_antithetic_eq {Θ : Type*} {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    ∫ ω, fullDebiasedHjbLoss (mcGradAntithetic σ f x) g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω) ∂μ =
      exactHjbNonlinLoss σ f g x θ := by
  have hgr := integrable_and_integral_gradDeltaAntithetic_hjb hσ hf_meas hf_poly x
  have hker := integral_fullDebiasedHjbLoss_kernel_eq hK hδ
    (fun δ₀ θ' ↦ gradDeltaAntithetic σ (fun y ↦ f y θ') x δ₀) g x θ hgr.1
  have hG : (fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K,
      gradDeltaAntithetic σ (fun y ↦ f y θ') x (b i)) = mcGradAntithetic σ f x := by
    ext θ' b; exact (mcGradAntithetic_def σ f x θ' b).symm
  rw [hG, hgr.2] at hker
  exact hker.trans (by rw [exactHjbNonlinLoss_apply, smoothedModel_def])

/-- Four-group HJB parameter Fréchet-derivative unbiasedness (`fullDebiasedHjbLoss`) with the
vanilla Stein gradient estimator `mcGradVanilla`. -/
theorem integral_fderiv_fullDebiasedHjbLoss_vanilla_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : ∀ θ ∈ s, HasPolynomialGrowth (fun y ↦ f y θ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable (fun δ₀ ↦ bound δ₀ * ‖δ₀‖) (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss (mcGradVanilla σ f x) g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss (mcGradVanilla σ f x) g x θ
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀ ∂μ =
        fderiv ℝ (exactHjbNonlinLoss σ f g x) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  let ψ : E → Θ → E := fun δ₀ θ' ↦ gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀
  have hψ_int_all : ∀ θ ∈ s, Integrable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ) ∧
      ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ) = gradient (smoothedModel σ f θ) x := fun θ hθ ↦ by
    have h := integrable_and_integral_gradDeltaVanilla_hjb hσ (hf_meas θ hθ) (hf_poly θ hθ) x
    exact ⟨h.1, h.2.trans (by rw [smoothedModel_def])⟩
  have hψ_hfd : ∀ δ₀ : E, ∀ θ ∈ s, HasFDerivAt (ψ δ₀)
      (((σ ^ 2)⁻¹ • fderiv ℝ (f (x + δ₀)) θ).smulRight δ₀) θ := fun δ₀ θ hθ ↦ by
    have h1 := ((hf_diff δ₀ θ hθ).hasFDerivAt.const_mul (σ ^ 2)⁻¹).smul_const δ₀
    have heq : (fun θ' ↦ ((σ ^ 2)⁻¹ * f (x + δ₀) θ') • δ₀) = ψ δ₀ := by
      ext θ'; exact (gradDeltaVanilla_apply σ (fun y ↦ f y θ') x δ₀).symm
    rw [← heq]
    exact h1.congr_fderiv (by ext w; simp)
  have hψ'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ) := by
    have heq : (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) = fun δ₀ ↦
        ((σ ^ 2)⁻¹ • fderiv ℝ (f (x + δ₀)) θ₀).smulRight δ₀ := by
      ext δ₀; rw [(hψ_hfd δ₀ θ₀ hθ₀).fderiv]
    rw [heq]
    have harg : AEStronglyMeasurable
        (fun δ₀ : E ↦ ((σ ^ 2)⁻¹ • fderiv ℝ (f (x + δ₀)) θ₀, δ₀)) (centeredGaussian σ) :=
      (hf'_meas.const_smul (σ ^ 2)⁻¹).prodMk aestronglyMeasurable_id
    exact continuous_smulRight_hjb.comp_aestronglyMeasurable harg
  have hψ_bound : ∀ δ₀ : E, ∀ θ ∈ s,
      ‖fderiv ℝ (ψ δ₀) θ‖ ≤ (σ ^ 2)⁻¹ * (bound δ₀ * ‖δ₀‖) := fun δ₀ θ hθ ↦ by
    rw [(hψ_hfd δ₀ θ hθ).fderiv]
    have h2 : ‖(σ ^ 2)⁻¹ • fderiv ℝ (f (x + δ₀)) θ‖ ≤ (σ ^ 2)⁻¹ * bound δ₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (h_bound δ₀ θ hθ) (by positivity)
    calc ‖((σ ^ 2)⁻¹ • fderiv ℝ (f (x + δ₀)) θ).smulRight δ₀‖
        ≤ ‖(σ ^ 2)⁻¹ • fderiv ℝ (f (x + δ₀)) θ‖ * ‖δ₀‖ := norm_smulRight_le_mul_hjb _ _
      _ ≤ ((σ ^ 2)⁻¹ * bound δ₀) * ‖δ₀‖ := by gcongr
      _ = (σ ^ 2)⁻¹ * (bound δ₀ * ‖δ₀‖) := by ring
  have hker := integral_fderiv_fullDebiasedHjbLoss_kernel_eq hK hδ ψ g x hs
    (fun θ hθ ↦ (hψ_int_all θ hθ).1.aestronglyMeasurable) (hψ_int_all θ₀ hθ₀).1
    hψ'_meas hψ_bound (hbound_int.const_mul _) (fun δ₀ θ hθ ↦ (hψ_hfd δ₀ θ hθ).differentiableAt)
  have hG : (fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ') = mcGradVanilla σ f x := by
    ext θ' b; exact (mcGradVanilla_def σ f x θ' b).symm
  rw [hG] at hker
  have hexact_ev : (fun θ ↦ (‖∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ)‖ ^ 2 - g x) ^ 2) =ᶠ[𝓝 θ₀]
      exactHjbNonlinLoss σ f g x := by
    filter_upwards [hs] with θ hθ
    rw [(hψ_int_all θ hθ).2, exactHjbNonlinLoss_apply]
  exact ⟨hker.1, hker.2.trans hexact_ev.fderiv_eq⟩

/-- Four-group HJB parameter Hilbert-space gradient unbiasedness (`fullDebiasedHjbLoss`) with the
vanilla Stein gradient estimator `mcGradVanilla`. -/
theorem integral_gradient_fullDebiasedHjbLoss_vanilla_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : ∀ θ ∈ s, HasPolynomialGrowth (fun y ↦ f y θ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable (fun δ₀ ↦ bound δ₀ * ‖δ₀‖) (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    ∫ ω, gradient (fun θ ↦ fullDebiasedHjbLoss (mcGradVanilla σ f x) g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀ ∂μ =
      gradient (exactHjbNonlinLoss σ f g x) θ₀ :=
  let hfd := integral_fderiv_fullDebiasedHjbLoss_vanilla_eq hK hσ hδ f g x hs hf_meas hf_poly
    hf'_meas h_bound hbound_int hf_diff
  integral_gradient_of_integral_fderiv_hjb hfd.1 hfd.2

/-- Four-group HJB parameter Fréchet-derivative unbiasedness (`fullDebiasedHjbLoss`) with the
antithetic Stein gradient estimator `mcGradAntithetic`. -/
theorem integral_fderiv_fullDebiasedHjbLoss_antithetic_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : ∀ θ ∈ s, HasPolynomialGrowth (fun y ↦ f y θ))
    (hf'_meas_pos : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    (hf'_meas_neg : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x - δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound_pos : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (h_bound_neg : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x - δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable (fun δ₀ ↦ bound δ₀ * ‖δ₀‖) (centeredGaussian σ))
    (hf_diff_pos : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ)
    (hf_diff_neg : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x - δ₀)) θ) :
    Integrable (fun ω ↦ fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss (mcGradAntithetic σ f x) g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀) μ ∧
      ∫ ω, fderiv ℝ (fun θ ↦ fullDebiasedHjbLoss (mcGradAntithetic σ f x) g x θ
          (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀ ∂μ =
        fderiv ℝ (exactHjbNonlinLoss σ f g x) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  let ψ : E → Θ → E := fun δ₀ θ' ↦ gradDeltaAntithetic σ (fun y ↦ f y θ') x δ₀
  have hψ_int_all : ∀ θ ∈ s, Integrable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ) ∧
      ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ) = gradient (smoothedModel σ f θ) x := fun θ hθ ↦ by
    have h := integrable_and_integral_gradDeltaAntithetic_hjb hσ (hf_meas θ hθ) (hf_poly θ hθ) x
    exact ⟨h.1, h.2.trans (by rw [smoothedModel_def])⟩
  have hψ_hfd : ∀ δ₀ : E, ∀ θ ∈ s, HasFDerivAt (ψ δ₀)
      (((2 * σ ^ 2)⁻¹ • (fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ)).smulRight δ₀) θ :=
    fun δ₀ θ hθ ↦ by
      have hsub := (hf_diff_pos δ₀ θ hθ).hasFDerivAt.sub (hf_diff_neg δ₀ θ hθ).hasFDerivAt
      have h1 := (hsub.const_mul (2 * σ ^ 2)⁻¹).smul_const δ₀
      have heq : (fun θ' ↦ ((2 * σ ^ 2)⁻¹ * (f (x + δ₀) θ' - f (x - δ₀) θ')) • δ₀) = ψ δ₀ := by
        ext θ'; exact (gradDeltaAntithetic_apply σ (fun y ↦ f y θ') x δ₀).symm
      rw [← heq]
      exact h1.congr_fderiv (by ext w; simp)
  have hψ'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ) := by
    have heq : (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) = fun δ₀ ↦
        ((2 * σ ^ 2)⁻¹ • (fderiv ℝ (f (x + δ₀)) θ₀ - fderiv ℝ (f (x - δ₀)) θ₀)).smulRight δ₀ := by
      ext δ₀; rw [(hψ_hfd δ₀ θ₀ hθ₀).fderiv]
    rw [heq]
    have harg : AEStronglyMeasurable
        (fun δ₀ : E ↦ ((2 * σ ^ 2)⁻¹ • (fderiv ℝ (f (x + δ₀)) θ₀ - fderiv ℝ (f (x - δ₀)) θ₀), δ₀))
        (centeredGaussian σ) :=
      ((hf'_meas_pos.sub hf'_meas_neg).const_smul (2 * σ ^ 2)⁻¹).prodMk aestronglyMeasurable_id
    exact continuous_smulRight_hjb.comp_aestronglyMeasurable harg
  have hψ_bound : ∀ δ₀ : E, ∀ θ ∈ s,
      ‖fderiv ℝ (ψ δ₀) θ‖ ≤ (σ ^ 2)⁻¹ * (bound δ₀ * ‖δ₀‖) := fun δ₀ θ hθ ↦ by
    rw [(hψ_hfd δ₀ θ hθ).fderiv]
    have hsub : ‖fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ‖ ≤ 2 * bound δ₀ := by
      calc ‖fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ‖
          ≤ ‖fderiv ℝ (f (x + δ₀)) θ‖ + ‖fderiv ℝ (f (x - δ₀)) θ‖ := norm_sub_le _ _
        _ ≤ bound δ₀ + bound δ₀ := add_le_add (h_bound_pos δ₀ θ hθ) (h_bound_neg δ₀ θ hθ)
        _ = 2 * bound δ₀ := by ring
    have h2 : ‖(2 * σ ^ 2)⁻¹ • (fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ)‖ ≤
        (σ ^ 2)⁻¹ * bound δ₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (2 * σ ^ 2)⁻¹ * ‖fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ‖
          ≤ (2 * σ ^ 2)⁻¹ * (2 * bound δ₀) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (σ ^ 2)⁻¹ * bound δ₀ := by ring
    calc ‖((2 * σ ^ 2)⁻¹ • (fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ)).smulRight δ₀‖
        ≤ ‖(2 * σ ^ 2)⁻¹ • (fderiv ℝ (f (x + δ₀)) θ - fderiv ℝ (f (x - δ₀)) θ)‖ * ‖δ₀‖ :=
          norm_smulRight_le_mul_hjb _ _
      _ ≤ ((σ ^ 2)⁻¹ * bound δ₀) * ‖δ₀‖ := by gcongr
      _ = (σ ^ 2)⁻¹ * (bound δ₀ * ‖δ₀‖) := by ring
  have hker := integral_fderiv_fullDebiasedHjbLoss_kernel_eq hK hδ ψ g x hs
    (fun θ hθ ↦ (hψ_int_all θ hθ).1.aestronglyMeasurable) (hψ_int_all θ₀ hθ₀).1
    hψ'_meas hψ_bound (hbound_int.const_mul _) (fun δ₀ θ hθ ↦ (hψ_hfd δ₀ θ hθ).differentiableAt)
  have hG : (fun θ' b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (b i) θ') = mcGradAntithetic σ f x := by
    ext θ' b; exact (mcGradAntithetic_def σ f x θ' b).symm
  rw [hG] at hker
  have hexact_ev : (fun θ ↦ (‖∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ)‖ ^ 2 - g x) ^ 2) =ᶠ[𝓝 θ₀]
      exactHjbNonlinLoss σ f g x := by
    filter_upwards [hs] with θ hθ
    rw [(hψ_int_all θ hθ).2, exactHjbNonlinLoss_apply]
  exact ⟨hker.1, hker.2.trans hexact_ev.fderiv_eq⟩

/-- Four-group HJB parameter Hilbert-space gradient unbiasedness (`fullDebiasedHjbLoss`) with the
antithetic Stein gradient estimator `mcGradAntithetic`. -/
theorem integral_gradient_fullDebiasedHjbLoss_antithetic_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : ∀ θ ∈ s, HasPolynomialGrowth (fun y ↦ f y θ))
    (hf'_meas_pos : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    (hf'_meas_neg : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x - δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ}
    (h_bound_pos : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (h_bound_neg : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x - δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable (fun δ₀ ↦ bound δ₀ * ‖δ₀‖) (centeredGaussian σ))
    (hf_diff_pos : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ)
    (hf_diff_neg : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x - δ₀)) θ) :
    ∫ ω, gradient (fun θ ↦ fullDebiasedHjbLoss (mcGradAntithetic σ f x) g x θ
        (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω) (fun i ↦ δ 2 i ω) (fun i ↦ δ 3 i ω)) θ₀ ∂μ =
      gradient (exactHjbNonlinLoss σ f g x) θ₀ :=
  let hfd := integral_fderiv_fullDebiasedHjbLoss_antithetic_eq hK hσ hδ f g x hs hf_meas hf_poly
    hf'_meas_pos hf'_meas_neg h_bound_pos h_bound_neg hbound_int hf_diff_pos hf_diff_neg
  integral_gradient_of_integral_fderiv_hjb hfd.1 hfd.2

end HJBFourGroupDebiasing

/-! ### 4. Intended-Domain Joint Non-Vacuity on High-Dimensional Product Spaces -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin (d + 2))` for the canonical
product space `multiGroupGaussianSpace 4 K σ`: on the nontrivial parameterized linear family
$f(y;\theta) = \langle \theta, y \rangle_{\mathbb{R}}$, four-group HJB debiasing (loss and
gradient for both vanilla and antithetic estimators) holds simultaneously at every $\theta_0, x$,
$\sigma > 0$, and $K > 0$. -/
theorem hjbDebiasing_joint_nonvacuity (d K : ℕ) (hK : 0 < K) (σ : ℝ) (hσ : 0 < σ)
    (g : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (x θ₀ : EuclideanSpace ℝ (Fin (d + 2))) :
    let E := EuclideanSpace ℝ (Fin (d + 2))
    let f : E → E → ℝ := fun y θ ↦ ⟪θ, y⟫_ℝ
    let δ4 : Fin 4 → Fin K → (Fin 4 × Fin K → E) → E := fun grp i ω ↦ ω (grp, i)
    (∫ ω, fullDebiasedHjbLoss (mcGradVanilla σ f x) g x θ₀
        (fun i ↦ δ4 0 i ω) (fun i ↦ δ4 1 i ω) (fun i ↦ δ4 2 i ω) (fun i ↦ δ4 3 i ω)
      ∂(multiGroupGaussianSpace 4 K σ) = exactHjbNonlinLoss σ f g x θ₀) ∧
    (∫ ω, gradient (fun θ ↦ fullDebiasedHjbLoss (mcGradVanilla σ f x) g x θ
        (fun i ↦ δ4 0 i ω) (fun i ↦ δ4 1 i ω) (fun i ↦ δ4 2 i ω) (fun i ↦ δ4 3 i ω)) θ₀
      ∂(multiGroupGaussianSpace 4 K σ) = gradient (exactHjbNonlinLoss σ f g x) θ₀) ∧
    (∫ ω, fullDebiasedHjbLoss (mcGradAntithetic σ f x) g x θ₀
        (fun i ↦ δ4 0 i ω) (fun i ↦ δ4 1 i ω) (fun i ↦ δ4 2 i ω) (fun i ↦ δ4 3 i ω)
      ∂(multiGroupGaussianSpace 4 K σ) = exactHjbNonlinLoss σ f g x θ₀) ∧
    (∫ ω, gradient (fun θ ↦ fullDebiasedHjbLoss (mcGradAntithetic σ f x) g x θ
        (fun i ↦ δ4 0 i ω) (fun i ↦ δ4 1 i ω) (fun i ↦ δ4 2 i ω) (fun i ↦ δ4 3 i ω)) θ₀
      ∂(multiGroupGaussianSpace 4 K σ) = gradient (exactHjbNonlinLoss σ f g x) θ₀) := by
  intro E f δ4
  have hδ4 := isMultiGroupIIDGaussian_eval (E := E) 4 K σ
  have hf_poly : ∀ θ : E, HasPolynomialGrowth (fun y : E ↦ f y θ) := fun θ ↦ by
    refine ⟨‖θ‖ + 1, 1, by positivity, fun y ↦ ?_⟩
    simp only [f, pow_one]
    have h1 : |⟪θ, y⟫_ℝ| ≤ ‖θ‖ * ‖y‖ := abs_real_inner_le_norm θ y
    have h2 : 0 ≤ ‖y‖ := norm_nonneg y
    have h3 : 0 ≤ ‖θ‖ := norm_nonneg θ
    calc ‖⟪θ, y⟫_ℝ‖ = |⟪θ, y⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖θ‖ * ‖y‖ := h1
      _ ≤ (‖θ‖ + 1) * (1 + ‖y‖) := by nlinarith
  have hf_meas : ∀ θ : E, AEStronglyMeasurable (fun y : E ↦ f y θ) volume := fun θ ↦
    (innerSL ℝ θ).continuous.aestronglyMeasurable
  have hfd_y : ∀ y θ : E, fderiv ℝ (f y) θ = innerSL ℝ y := fun y θ ↦ by
    have h1 : HasFDerivAt (fun θ' : E ↦ ⟪y, θ'⟫_ℝ) (innerSL ℝ y) θ := (innerSL ℝ y).hasFDerivAt
    have heq : (fun θ' : E ↦ ⟪y, θ'⟫_ℝ) = f y := by ext θ'; exact real_inner_comm θ' y
    rw [heq] at h1; exact h1.fderiv
  have hf_diff : ∀ y θ : E, DifferentiableAt ℝ (f y) θ := fun y θ ↦ by
    have h1 : HasFDerivAt (fun θ' : E ↦ ⟪y, θ'⟫_ℝ) (innerSL ℝ y) θ := (innerSL ℝ y).hasFDerivAt
    have heq : (fun θ' : E ↦ ⟪y, θ'⟫_ℝ) = f y := by ext θ'; exact real_inner_comm θ' y
    rw [heq] at h1; exact h1.differentiableAt
  have hf'_meas_pos : AEStronglyMeasurable (fun δ₀ : E ↦ fderiv ℝ (f (x + δ₀)) θ₀)
      (centeredGaussian σ) := by
    simp_rw [hfd_y]
    exact ((innerSL ℝ (E := E)).continuous.comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
  have hf'_meas_neg : AEStronglyMeasurable (fun δ₀ : E ↦ fderiv ℝ (f (x - δ₀)) θ₀)
      (centeredGaussian σ) := by
    simp_rw [hfd_y]
    exact ((innerSL ℝ (E := E)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  let bound : E → ℝ := fun δ₀ ↦ ‖x‖ + ‖δ₀‖
  have hbound_pos : ∀ δ₀ θ : E, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀ := fun δ₀ θ ↦ by
    rw [hfd_y, innerSL_apply_norm]; exact norm_add_le x δ₀
  have hbound_neg : ∀ δ₀ θ : E, ‖fderiv ℝ (f (x - δ₀)) θ‖ ≤ bound δ₀ := fun δ₀ θ ↦ by
    rw [hfd_y, innerSL_apply_norm]; exact norm_sub_le x δ₀
  have hbound_mul_int : Integrable (fun δ₀ : E ↦ bound δ₀ * ‖δ₀‖) (centeredGaussian σ) := by
    have heq : (fun δ₀ : E ↦ bound δ₀ * ‖δ₀‖) = fun δ₀ ↦ ‖x‖ * ‖δ₀‖ + ‖δ₀‖ ^ 2 := by
      ext δ₀; simp [bound, add_mul, sq]
    rw [heq]
    exact ((integrable_centeredGaussian_id_hjb (E := E) σ).norm.const_mul ‖x‖).add
      (integrable_and_integral_norm_sq_centeredGaussian_hjb σ).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integral_fullDebiasedHjbLoss_vanilla_eq hK hσ hδ4 f g x θ₀ (hf_meas θ₀) (hf_poly θ₀)
  · exact integral_gradient_fullDebiasedHjbLoss_vanilla_eq hK hσ hδ4 f g x Filter.univ_mem
      (fun θ _ ↦ hf_meas θ) (fun θ _ ↦ hf_poly θ) hf'_meas_pos
      (fun δ₀ θ _ ↦ hbound_pos δ₀ θ) hbound_mul_int (fun δ₀ θ _ ↦ hf_diff (x + δ₀) θ)
  · exact integral_fullDebiasedHjbLoss_antithetic_eq hK hσ hδ4 f g x θ₀ (hf_meas θ₀) (hf_poly θ₀)
  · exact integral_gradient_fullDebiasedHjbLoss_antithetic_eq hK hσ hδ4 f g x Filter.univ_mem
      (fun θ _ ↦ hf_meas θ) (fun θ _ ↦ hf_poly θ) hf'_meas_pos hf'_meas_neg
      (fun δ₀ θ _ ↦ hbound_pos δ₀ θ) (fun δ₀ θ _ ↦ hbound_neg δ₀ θ) hbound_mul_int
      (fun δ₀ θ _ ↦ hf_diff (x + δ₀) θ) (fun δ₀ θ _ ↦ hf_diff (x - δ₀) θ)

end NonVacuity

end Papers.arxiv_2311_15283
