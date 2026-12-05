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
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# General Order-$n$ Nonlinearity Debiasing, Allen-Cahn, and Viscous Burgers

Formalization of Subsection 4.3 (*General Nonlinear PDEs: Order of Nonlinearity*) and
Appendices B.2–B.3 (*Allen-Cahn PDE* and *Viscous Burgers' PDE*) of Zheyuan Hu, Zhouhao Yang,
Yezhen Wang, George Em Karniadakis, and Kenji Kawaguchi, *Bias-Variance Trade-Off in
Physics-Informed Neural Networks with Randomized Smoothing for High-Dimensional PDEs*,
`arXiv:2311.15283` (`main.tex`, lines 254–282 and 729–808),
verified under standard Lean axioms.

## Main declarations

- **Section 4.3 ($n$-th order debiasing)**: `integral_fullDebiasedOrderNLoss_eq`,
  `integral_fderiv_fullDebiasedOrderNLoss_eq`,
  `integral_fullDebiasedOrderNLoss_mcSmoothedValue_eq`,
  `integral_fderiv_fullDebiasedOrderNLoss_mcSmoothedValue_eq`.
- **Appendix B.2 (Allen-Cahn cubic PDE)**: `integral_fullDebiasedAllenCahnLoss_eq`,
  `integral_fderiv_fullDebiasedAllenCahnLoss_eq`, `mseDebiasedAllenCahnLoss_biased_witness`,
  `biasedAllenCahnLoss_biased_witness`.
- **Appendix B.3 (Viscous Burgers PDE & degree discrepancy)**:
  `integral_fullDebiasedBurgersLoss_eq`, `integral_fderiv_fullDebiasedBurgersLoss_eq`,
  `burgersNonlin_homog_two`, `burgersNonlin_not_homog_three_erratum`,
  `mseDebiasedBurgersLoss_biased_witness`, `biasedBurgersLoss_biased_witness`.

## Source correspondence

- `main.tex`: Subsection 4.3 (lines 254–282), Appendix B.2
  (lines 729–769), and Appendix B.3 (lines 771–808).

## Formalization Notes

In Appendix B.3 of `main.tex` (`arXiv:2311.15283`, line 778), the
text calls the nonlinearity order of the viscous Burgers' term $u \sum_{i=1}^d u_{x_i}$ "three",
contradicting Subsection 4.3 (line 273) and the four-group `unbiased2` formula (lines 803–808),
which both treat the order as two. Under $u \mapsto c u$, the Burgers nonlinearity scales as
$c^2$ (`burgersNonlin_homog_two`), refuting $c^3$ scaling at $c = 2$ whenever the nonlinear term
is nonzero (`burgersNonlin_not_homog_three_erratum`).
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Laplacian NeuralNetwork PaperLib
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_15283

/-! ### 1. Gaussian Batch Bridges and General $n$-th Order Nonlinearity Debiasing -/

section BatchHelpersNoBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

private lemma centeredGaussian_zero : centeredGaussian (E := E) 0 = Measure.dirac 0 := by
  rw [centeredGaussian_def]
  have h0 : (fun z : E ↦ (0 : ℝ) • z) = fun _ : E ↦ (0 : E) := by ext z; simp
  rw [h0, Measure.map_const, measure_univ, one_smul]

private lemma isIIDGaussianBatch_map_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    Measure.map (fun w (i : Fin K) ↦ δ i w) μ = iidGaussianBatchSpace K σ := by
  rw [isIIDGaussianBatch_iff] at hδ
  rw [hδ.1.map_fun_eq_pi_map (fun i ↦ (hδ.2 i).1), iidGaussianBatchSpace_def]
  exact congrArg Measure.pi (funext fun i ↦ (hδ.2 i).2)

private lemma isIIDGaussianBatch_aemeasurable_vec {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    AEMeasurable (fun w (i : Fin K) ↦ δ i w) μ := by
  rw [isIIDGaussianBatch_iff] at hδ; exact AEMeasurable.of_eval fun i ↦ (hδ.2 i).1

private lemma isMultiGroupIIDGaussian_batch {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (g : Fin m) :
    IsIIDGaussianBatch σ (δ g) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  rw [isIIDGaussianBatch_iff]
  have hinj : Function.Injective (fun i : Fin K ↦ (g, i)) :=
    fun _ _ hij ↦ (Prod.ext_iff.mp hij).2
  have hp : iIndepFun (fun i ↦ Function.uncurry δ (g, i)) μ := hδ'.1.precomp hinj
  exact ⟨hp, fun i ↦ hδ'.2 g i⟩

private lemma integrable_batch_avg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) {ψ : E → V}
    (hψ : Integrable ψ (centeredGaussian σ)) :
    Integrable (fun w ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (δ i w)) μ := by
  rw [isIIDGaussianBatch_iff] at hδ
  refine (integrable_finsetSum _ fun i _ ↦ ?_).smul (K : ℝ)⁻¹
  have hm : Integrable ψ (Measure.map (δ i) μ) := by rwa [(hδ.2 i).2]
  exact (integrable_map_measure hm.aestronglyMeasurable (hδ.2 i).1).mp hm

private lemma integral_batch_avg_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {ψ : E → V}
    (hψ : Integrable ψ (centeredGaussian σ)) :
    ∫ w, (K : ℝ)⁻¹ • ∑ i : Fin K, ψ (δ i w) ∂μ = ∫ δ₀, ψ δ₀ ∂(centeredGaussian σ) := by
  rw [isIIDGaussianBatch_iff] at hδ
  have hi : ∀ i : Fin K, Integrable (fun w ↦ ψ (δ i w)) μ := fun i ↦ by
    have hm : Integrable ψ (Measure.map (δ i) μ) := by rwa [(hδ.2 i).2]
    exact (integrable_map_measure hm.aestronglyMeasurable (hδ.2 i).1).mp hm
  have hval : ∀ i : Fin K, ∫ w, ψ (δ i w) ∂μ = ∫ δ₀, ψ δ₀ ∂(centeredGaussian σ) := fun i ↦ by
    have hae : AEStronglyMeasurable ψ (Measure.map (δ i) μ) := by
      rw [(hδ.2 i).2]; exact hψ.aestronglyMeasurable
    rw [← integral_map (hδ.2 i).1 hae, (hδ.2 i).2]
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hi i]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ K, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'),
    one_smul]

end BatchHelpersNoBorel

section BatchHelpersBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_centeredGaussian_iff {G : Type*} [NormedAddCommGroup G]
    {σ : ℝ} (hσ : σ ≠ 0) (F : E → G) :
    Integrable F (centeredGaussian (E := E) σ) ↔
      Integrable (fun z : E ↦ F (σ • z)) (stdGaussian E) := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero σ hσ).toMeasurableEquiv
  have he : centeredGaussian (E := E) σ = (stdGaussian E).map e := by
    rw [centeredGaussian_def]; rfl
  rw [he]; exact integrable_map_equiv e F

private lemma integral_centeredGaussian_eq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {σ : ℝ} (hσ : σ ≠ 0) (F : E → G) :
    ∫ δ, F δ ∂(centeredGaussian (E := E) σ) = ∫ z, F (σ • z) ∂(stdGaussian E) := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero σ hσ).toMeasurableEquiv
  have he : centeredGaussian (E := E) σ = (stdGaussian E).map e := by
    rw [centeredGaussian_def]; rfl
  rw [he]; exact integral_map_equiv e F

private lemma smoothedModel_eq_integral_centeredGaussian {Θ : Type*} (σ : ℝ)
    (f : E → Θ → ℝ) (θ : Θ) (x : E) :
    smoothedModel σ f θ x = ∫ δ₀, f (x + δ₀) θ ∂(centeredGaussian σ) := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [smoothedModel_apply, Optimization.gaussianSmooth_zero, centeredGaussian_zero,
      integral_dirac, add_zero]
  · rw [smoothedModel_apply, Optimization.gaussianSmooth_def, integral_centeredGaussian_eq hσ]

private lemma integrable_add_centeredGaussian {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (σ : ℝ) (x : E) :
    Integrable (fun δ₀ : E ↦ f (x + δ₀)) (centeredGaussian σ) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [centeredGaussian_zero]; exact integrable_dirac (by simp)
  · exact (integrable_centeredGaussian_iff hσ _).mpr
      (hf_poly.integrable_comp_add_smul_stdGaussian hf_meas σ x)

private lemma isMultiGroupIIDGaussian_iIndepFun_batch {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    iIndepFun (fun (g : Fin m) w (i : Fin K) ↦ δ g i w) μ := by
  have haem : ∀ g : Fin m, AEMeasurable (fun w (i : Fin K) ↦ δ g i w) μ :=
    fun g ↦ isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g)
  rw [iIndepFun_iff_map_fun_eq_pi_map haem]
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have hunc_aem : AEMeasurable (fun w (p : Fin m × Fin K) ↦ δ p.1 p.2 w) μ :=
    AEMeasurable.of_eval fun p ↦ (hδ'.2 p.1 p.2).1
  have hunc_map : Measure.map (fun w (p : Fin m × Fin K) ↦ δ p.1 p.2 w) μ =
      Measure.pi (fun _ : Fin m × Fin K ↦ centeredGaussian (E := E) σ) :=
    (hδ'.1.map_fun_eq_pi_map (fun (p : Fin m × Fin K) ↦ (hδ'.2 p.1 p.2).1)).trans
      (congrArg Measure.pi (funext fun (p : Fin m × Fin K) ↦ (hδ'.2 p.1 p.2).2))
  set π := Measure.pi (fun _ : Fin m ↦ iidGaussianBatchSpace (E := E) K σ)
  have hm_c : Measurable (Function.curry : (Fin m × Fin K → E) → Fin m → Fin K → E) :=
    Measurable.of_eval fun g ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (g, i)
  have hm_u : Measurable (Function.uncurry : (Fin m → Fin K → E) → Fin m × Fin K → E) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hπ_unc : Measure.map Function.uncurry π =
      Measure.pi (fun _ : Fin m × Fin K ↦ centeredGaussian (E := E) σ) := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    have hpre : Function.uncurry ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun g : Fin m ↦ Set.univ.pi (fun i : Fin K ↦ t (g, i))) := by
      ext b; simp [Set.mem_pi, Prod.forall]
    rw [Measure.map_apply hm_u (MeasurableSet.univ_pi ht), hpre, Measure.pi_pi]
    simp_rw [iidGaussianBatchSpace_def, Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin m × Fin K ↦ centeredGaussian (E := E) σ (t p)).symm
  have hcomp : Function.curry ∘ (fun w (p : Fin m × Fin K) ↦ δ p.1 p.2 w) =
      fun w (g : Fin m) (i : Fin K) ↦ δ g i w := rfl
  rw [← hcomp, ← hm_c.aemeasurable.map_map_of_aemeasurable hunc_aem, hunc_map, ← hπ_unc,
    Measure.map_map hm_c hm_u]
  have hid : Function.curry ∘ (Function.uncurry : (Fin m → Fin K → E) → Fin m × Fin K → E) =
      id := rfl
  rw [hid, Measure.map_id]
  exact congrArg Measure.pi (funext fun g ↦
    (isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g)).symm)

end BatchHelpersBorel

section GeneralOrderN

private lemma integrable_fintype_prod_of_iIndepFun {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hInt : ∀ i, Integrable (X i) μ) :
    Integrable (fun w ↦ ∏ i : ι, X i w) μ := by
  have := hX.isProbabilityMeasure
  have haem : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hInt i).aemeasurable
  have hpi : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, x i) (Measure.pi fun i ↦ μ.map (X i)) :=
    Integrable.fintype_prod (E := ℝ) (μ := fun i ↦ μ.map (X i)) (f := fun _ x ↦ x) fun i ↦
      (integrable_map_measure aestronglyMeasurable_id (haem i)).mpr (hInt i)
  rw [← hX.map_fun_eq_pi_map haem] at hpi
  exact (integrable_map_measure hpi.aestronglyMeasurable (AEMeasurable.of_eval haem)).mp hpi

private lemma indepFun_integral_comp_smul {Ω 𝓧 𝓨 V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hXY : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {α : 𝓧 → ℝ} {β : 𝓨 → V} (hα : Integrable α (μ.map X)) (hβ : Integrable β (μ.map Y)) :
    Integrable (fun w ↦ α (X w) • β (Y w)) μ ∧
      ∫ w, α (X w) • β (Y w) ∂μ = (∫ w, α (X w) ∂μ) • ∫ w, β (Y w) ∂μ := by
  have hpair_aem : AEMeasurable (fun w ↦ (X w, Y w)) μ := hX.prodMk hY
  have hpair_map : Measure.map (fun w ↦ (X w, Y w)) μ = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY
  have hprod_int : Integrable (fun p : 𝓧 × 𝓨 ↦ α p.1 • β p.2) ((μ.map X).prod (μ.map Y)) :=
    hα.smul_prod hβ
  have hint : Integrable (fun w ↦ α (X w) • β (Y w)) μ := by
    have hm : Integrable (fun p : 𝓧 × 𝓨 ↦ α p.1 • β p.2)
        (Measure.map (fun w ↦ (X w, Y w)) μ) := by rwa [hpair_map]
    exact (integrable_map_measure hm.aestronglyMeasurable hpair_aem).mp hm
  refine ⟨hint, ?_⟩
  have hae : AEStronglyMeasurable (fun p : 𝓧 × 𝓨 ↦ α p.1 • β p.2)
      (Measure.map (fun w ↦ (X w, Y w)) μ) := by
    rw [hpair_map]; exact hprod_int.aestronglyMeasurable
  have h1 := integral_map hpair_aem hae
  rw [hpair_map, integral_prod_smul, integral_map hX hα.aestronglyMeasurable,
    integral_map hY hβ.aestronglyMeasurable] at h1
  exact h1.symm

private lemma indepFun_blocks_of_sumElim {Ω S : Type*} {n : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {S₁ S₂ : Fin n → Ω → S}
    (hIndep : iIndepFun (Sum.elim S₁ S₂) μ)
    (hS₁ : ∀ m, AEMeasurable (S₁ m) μ) (hS₂ : ∀ m, AEMeasurable (S₂ m) μ) :
    (fun w (m : Fin n) ↦ S₁ m w) ⟂ᵢ[μ] (fun w (m : Fin n) ↦ S₂ m w) := by
  have haem : ∀ i : Fin n ⊕ Fin n, AEMeasurable (Sum.elim S₁ S₂ i) μ :=
    fun i ↦ Sum.casesOn i hS₁ hS₂
  let A₁ : Finset (Fin n ⊕ Fin n) := Finset.image Sum.inl Finset.univ
  let A₂ : Finset (Fin n ⊕ Fin n) := Finset.image Sum.inr Finset.univ
  have hset := hIndep.indepFun_finset₀ A₁ A₂ (by simp [A₁, A₂, Finset.disjoint_left]) haem
  let idx₁ : Fin n → ↥A₁ := fun m ↦ ⟨Sum.inl m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  let idx₂ : Fin n → ↥A₂ := fun m ↦ ⟨Sum.inr m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  have hm1 : Measurable (fun f : (↥A₁ → S) ↦ fun m : Fin n ↦ f (idx₁ m)) :=
    Measurable.of_eval fun m ↦ measurable_pi_apply (idx₁ m)
  have hm2 : Measurable (fun f : (↥A₂ → S) ↦ fun m : Fin n ↦ f (idx₂ m)) :=
    Measurable.of_eval fun m ↦ measurable_pi_apply (idx₂ m)
  simpa [Function.comp_def, idx₁, idx₂] using hset.comp hm1 hm2

private lemma integrable_block_prod_sub {Θ Ω S : Type*} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Fin n → Ω → S} (hB_indep : iIndepFun B μ) (hB : ∀ m, AEMeasurable (B m) μ)
    (μHat : Fin n → Θ → S → ℝ) (target : ℝ) (θ : Θ)
    (hMeas : ∀ m, AEStronglyMeasurable (μHat m θ) (μ.map (B m)))
    (hInt : ∀ m, Integrable (fun w ↦ μHat m θ (B m w)) μ) :
    Integrable (fun b : Fin n → S ↦ (∏ m : Fin n, μHat m θ (b m)) - target)
      (μ.map (fun w m ↦ B m w)) := by
  rw [hB_indep.map_fun_eq_pi_map hB]
  have hprod : Integrable (fun b : Fin n → S ↦ ∏ m : Fin n, μHat m θ (b m))
      (Measure.pi fun m ↦ μ.map (B m)) :=
    Integrable.fintype_prod (E := S) (μ := fun m ↦ μ.map (B m)) (f := fun m x ↦ μHat m θ x)
      fun m ↦ (integrable_map_measure (hMeas m) (hB m)).mpr (hInt m)
  exact hprod.sub (integrable_const target)

/-- General $2n$-group loss unbiasedness for an $n$-th order nonlinear PDE residual: when two
disjoint $n$-tuples `S₁, S₂` of sample groups are mutually independent and each `μHat m θ` has
expectation `μExact m θ`, `fullDebiasedOrderNLoss` is an unbiased estimator of
`exactOrderNLoss`. -/
theorem integral_fullDebiasedOrderNLoss_eq {Θ Ω S : Type*} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S₁ S₂ : Fin n → Ω → S} (hIndep : iIndepFun (Sum.elim S₁ S₂) μ)
    (hS₁ : ∀ m, AEMeasurable (S₁ m) μ) (hS₂ : ∀ m, AEMeasurable (S₂ m) μ)
    (μHat : Fin n → Θ → S → ℝ) (μExact : Fin n → Θ → ℝ) (target : ℝ) (θ : Θ)
    (hMeas₁ : ∀ m, AEStronglyMeasurable (μHat m θ) (μ.map (S₁ m)))
    (hMeas₂ : ∀ m, AEStronglyMeasurable (μHat m θ) (μ.map (S₂ m)))
    (hInt₁ : ∀ m, Integrable (fun w ↦ μHat m θ (S₁ m w)) μ)
    (hInt₂ : ∀ m, Integrable (fun w ↦ μHat m θ (S₂ m w)) μ)
    (hMean₁ : ∀ m, ∫ w, μHat m θ (S₁ m w) ∂μ = μExact m θ)
    (hMean₂ : ∀ m, ∫ w, μHat m θ (S₂ m w) ∂μ = μExact m θ) :
    ∫ w, fullDebiasedOrderNLoss μHat target θ (fun m ↦ S₁ m w) (fun m ↦ S₂ m w) ∂μ =
      exactOrderNLoss μExact target θ := by
  have hblk := indepFun_blocks_of_sumElim hIndep hS₁ hS₂
  have hB₁ : iIndepFun S₁ μ := by
    simpa using (hIndep.precomp (Sum.inl_injective : Function.Injective (Sum.inl : Fin n → _)))
  have hB₂ : iIndepFun S₂ μ := by
    simpa using (hIndep.precomp (Sum.inr_injective : Function.Injective (Sum.inr : Fin n → _)))
  have hF_indep₁ : iIndepFun (fun m w ↦ μHat m θ (S₁ m w)) μ :=
    hB₁.comp₀ (fun m ↦ μHat m θ) hS₁ (fun m ↦ (hMeas₁ m).aemeasurable)
  have hF_indep₂ : iIndepFun (fun m w ↦ μHat m θ (S₂ m w)) μ :=
    hB₂.comp₀ (fun m ↦ μHat m θ) hS₂ (fun m ↦ (hMeas₂ m).aemeasurable)
  have hp₁ : Integrable (fun w ↦ ∏ m : Fin n, μHat m θ (S₁ m w)) μ :=
    integrable_fintype_prod_of_iIndepFun hF_indep₁ hInt₁
  have hp₂ : Integrable (fun w ↦ ∏ m : Fin n, μHat m θ (S₂ m w)) μ :=
    integrable_fintype_prod_of_iIndepFun hF_indep₂ hInt₂
  have hprod₁ : ∫ w, ∏ m : Fin n, μHat m θ (S₁ m w) ∂μ = ∏ m : Fin n, μExact m θ := by
    rw [hF_indep₁.integral_fun_prod_eq_prod_integral (fun m ↦ (hInt₁ m).aestronglyMeasurable)]
    exact Finset.prod_congr rfl fun m _ ↦ hMean₁ m
  have hprod₂ : ∫ w, ∏ m : Fin n, μHat m θ (S₂ m w) ∂μ = ∏ m : Fin n, μExact m θ := by
    rw [hF_indep₂.integral_fun_prod_eq_prod_integral (fun m ↦ (hInt₂ m).aestronglyMeasurable)]
    exact Finset.prod_congr rfl fun m _ ↦ hMean₂ m
  let φ₁ : (Fin n → S) → ℝ := fun b ↦ (∏ m : Fin n, μHat m θ (b m)) - target
  have hae₁ : Integrable φ₁ (μ.map (fun w m ↦ S₁ m w)) :=
    integrable_block_prod_sub hB₁ hS₁ μHat target θ hMeas₁ hInt₁
  have hae₂ : Integrable φ₁ (μ.map (fun w m ↦ S₂ m w)) :=
    integrable_block_prod_sub hB₂ hS₂ μHat target θ hMeas₂ hInt₂
  have hmul := (indepFun_integral_comp_smul hblk (AEMeasurable.of_eval hS₁)
    (AEMeasurable.of_eval hS₂) hae₁ hae₂).2
  have heq : (fun w ↦ fullDebiasedOrderNLoss μHat target θ (fun m ↦ S₁ m w) (fun m ↦ S₂ m w)) =
      fun w ↦ φ₁ (fun m ↦ S₁ m w) • φ₁ (fun m ↦ S₂ m w) := by
    ext w; simp [fullDebiasedOrderNLoss_def, φ₁]
  rw [heq, hmul, smul_eq_mul, integral_sub hp₁ (integrable_const target),
    integral_sub hp₂ (integrable_const target), integral_const, hprod₁, hprod₂,
    exactOrderNLoss_def]
  simp [sq]

private lemma pi_map_erase_eq {S : Type*} [MeasurableSpace S] {n : ℕ}
    (ν : Fin n → Measure S) [∀ r, IsProbabilityMeasure (ν r)] (m : Fin n) :
    Measure.map (fun (b : Fin n → S) (k : Finset.univ.erase m) ↦ b k.1) (Measure.pi ν) =
      Measure.pi (fun k : Finset.univ.erase m ↦ ν k.1) := by
  have hind := iIndepFun_pi (μ := ν) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hp := hind.precomp (Subtype.val_injective :
    Function.Injective (Subtype.val : Finset.univ.erase m → Fin n))
  have hm_eq := hp.map_fun_eq_pi_map (fun k ↦ (measurable_pi_apply k.1).aemeasurable)
  refine hm_eq.trans (congrArg Measure.pi (funext fun k ↦ ?_))
  exact (measurePreserving_eval ν k.1).map_eq

private lemma integrable_erase_prod {Θ S : Type*} [MeasurableSpace S] {n : ℕ}
    (ν : Fin n → Measure S) [∀ r, IsProbabilityMeasure (ν r)] (m : Fin n)
    (μHat : Fin n → Θ → S → ℝ) (θ₀ : Θ)
    (hInt : ∀ k : Fin n, Integrable (μHat k θ₀) (ν k)) :
    Integrable (fun c : Finset.univ.erase m → S ↦
        ∏ k : Finset.univ.erase m, μHat k.1 θ₀ (c k))
      (Measure.pi fun k : Finset.univ.erase m ↦ ν k.1) :=
  Integrable.fintype_prod (E := S) (μ := fun k : Finset.univ.erase m ↦ ν k.1)
    (f := fun k x ↦ μHat k.1 θ₀ x) fun k ↦ hInt k.1

private lemma single_block_fderiv_term_map {Θ S : Type*} {n : ℕ}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace S]
    (ν : Fin n → Measure S) [∀ r, IsProbabilityMeasure (ν r)]
    (μHat : Fin n → Θ → S → ℝ) (θ₀ : Θ) (μHat' : Fin n → S → (Θ →L[ℝ] ℝ))
    (hInt : ∀ k, Integrable (μHat k θ₀) (ν k))
    (hInt' : ∀ k, Integrable (μHat' k) (ν k)) (m : Fin n) :
    Integrable (fun b : Fin n → S ↦
        (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (b k)) • μHat' m (b m))
      (Measure.pi ν) := by
  have hind_pi := iIndepFun_pi (μ := ν) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hsub := hind_pi.indepFun_finset₀ (Finset.univ.erase m) {m}
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase m _))
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
  have hind_m : (fun (b : Fin n → S) (k : Finset.univ.erase m) ↦ b k.1) ⟂ᵢ[Measure.pi ν]
      (fun b : Fin n → S ↦ b m) := by
    simpa [Function.comp_def] using
      hsub.comp measurable_id (measurable_pi_apply ⟨m, Finset.mem_singleton_self m⟩)
  let α : (Finset.univ.erase m → S) → ℝ := fun c ↦ ∏ k : Finset.univ.erase m, μHat k.1 θ₀ (c k)
  have hα_int : Integrable α (Measure.map
      (fun (b : Fin n → S) (k : Finset.univ.erase m) ↦ b k.1) (Measure.pi ν)) := by
    rw [pi_map_erase_eq ν m]
    exact integrable_erase_prod ν m μHat θ₀ hInt
  have hβ_int : Integrable (μHat' m) (Measure.map (fun b : Fin n → S ↦ b m) (Measure.pi ν)) := by
    rw [(measurePreserving_eval ν m).map_eq]; exact hInt' m
  have hsm := indepFun_integral_comp_smul hind_m
    (Measurable.of_eval fun (k : Finset.univ.erase m) ↦ measurable_pi_apply k.1).aemeasurable
    (measurable_pi_apply m).aemeasurable hα_int hβ_int
  have hα_eq : (fun b : Fin n → S ↦ (α (fun k ↦ b k.1)) • μHat' m (b m)) =
      fun b ↦ (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (b k)) • μHat' m (b m) := by
    ext b v
    have hp : α (fun k ↦ b k.1) = ∏ k ∈ Finset.univ.erase m, μHat k θ₀ (b k) :=
      Finset.prod_coe_sort (Finset.univ.erase m) (fun k ↦ μHat k θ₀ (b k))
    rw [hp]
  exact hα_eq ▸ hsm.1

private lemma single_block_fderiv_mean {Θ Ω S : Type*} {n : ℕ}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Fin n → Ω → S}
    (hB_indep : iIndepFun B μ) (hB : ∀ m, AEMeasurable (B m) μ)
    (μHat : Fin n → Θ → S → ℝ) (μExact : Fin n → Θ → ℝ) (θ₀ : Θ)
    (μExact' : Fin n → (Θ →L[ℝ] ℝ)) (μHat' : Fin n → S → (Θ →L[ℝ] ℝ))
    (hMeas : ∀ m, AEStronglyMeasurable (μHat m θ₀) (μ.map (B m)))
    (hInt : ∀ m, Integrable (fun w ↦ μHat m θ₀ (B m w)) μ)
    (hMean : ∀ m, ∫ w, μHat m θ₀ (B m w) ∂μ = μExact m θ₀)
    (hMeas' : ∀ m, AEStronglyMeasurable (μHat' m) (μ.map (B m)))
    (hInt' : ∀ m, Integrable (fun w ↦ μHat' m (B m w)) μ)
    (hMean' : ∀ m, ∫ w, μHat' m (B m w) ∂μ = μExact' m) :
    let D_hat : (Fin n → S) → (Θ →L[ℝ] ℝ) :=
      fun b ↦ ∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (b k)) • μHat' m (b m)
    Integrable D_hat (μ.map (fun w m ↦ B m w)) ∧
      Integrable (fun w ↦ D_hat (fun m ↦ B m w)) μ ∧
      ∫ w, D_hat (fun m ↦ B m w) ∂μ =
        ∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μExact k θ₀) • μExact' m := by
  classical
  intro D_hat
  let ν : Fin n → Measure S := fun r ↦ μ.map (B r)
  have : ∀ r, IsProbabilityMeasure (ν r) := fun r ↦ inferInstance
  have hInt_map : ∀ k, Integrable (μHat k θ₀) (ν k) := fun k ↦
    (integrable_map_measure (hMeas k) (hB k)).mpr (hInt k)
  have hInt'_map : ∀ k, Integrable (μHat' k) (ν k) := fun k ↦
    (integrable_map_measure (hMeas' k) (hB k)).mpr (hInt' k)
  have hD_map : Integrable D_hat (μ.map (fun w m ↦ B m w)) := by
    rw [hB_indep.map_fun_eq_pi_map hB]
    exact integrable_finsetSum Finset.univ fun m _ ↦
      single_block_fderiv_term_map ν μHat θ₀ μHat' hInt_map hInt'_map m
  have hterm : ∀ m : Fin n,
      Integrable (fun w ↦
        (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (B k w)) • μHat' m (B m w)) μ ∧
      ∫ w, (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (B k w)) • μHat' m (B m w) ∂μ =
        (∏ k ∈ Finset.univ.erase m, μExact k θ₀) • μExact' m := fun m ↦ by
    have hind_sub := hB_indep.indepFun_finset₀ (Finset.univ.erase m) {m}
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase m _)) hB
    have hind_k : (fun w (k : Finset.univ.erase m) ↦ B k.1 w) ⟂ᵢ[μ] (B m) := by
      simpa [Function.comp_def] using
        hind_sub.comp measurable_id (measurable_pi_apply ⟨m, Finset.mem_singleton_self m⟩)
    let α : (Finset.univ.erase m → S) → ℝ := fun b ↦
      ∏ k : Finset.univ.erase m, μHat k.1 θ₀ (b k)
    have hB_sub : iIndepFun (fun (k : Finset.univ.erase m) w ↦ B k.1 w) μ :=
      hB_indep.precomp (Subtype.val_injective :
        Function.Injective (Subtype.val : Finset.univ.erase m → Fin n))
    have hF_sub : iIndepFun (fun (k : Finset.univ.erase m) w ↦ μHat k.1 θ₀ (B k.1 w)) μ :=
      hB_sub.comp₀ (fun k ↦ μHat k.1 θ₀) (fun k ↦ hB k.1) (fun k ↦ (hMeas k.1).aemeasurable)
    have hα_int : Integrable α (μ.map (fun w (k : Finset.univ.erase m) ↦ B k.1 w)) := by
      rw [hB_sub.map_fun_eq_pi_map (fun (k : Finset.univ.erase m) ↦ hB k.1)]
      exact integrable_erase_prod ν m μHat θ₀ hInt_map
    have hβ_int : Integrable (μHat' m) (μ.map (B m)) := hInt'_map m
    have hsm := indepFun_integral_comp_smul hind_k
      (AEMeasurable.of_eval fun (k : Finset.univ.erase m) ↦ hB k.1) (hB m) hα_int hβ_int
    have hα_fn : (fun w ↦ (α (fun k ↦ B k.1 w)) • μHat' m (B m w)) =
        fun w ↦ (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (B k w)) • μHat' m (B m w) := by
      ext w v
      have hp : α (fun k ↦ B k.1 w) = ∏ k ∈ Finset.univ.erase m, μHat k θ₀ (B k w) :=
        Finset.prod_coe_sort (Finset.univ.erase m) (fun k ↦ μHat k θ₀ (B k w))
      rw [hp]
    have hα_mean : ∫ w, α (fun k ↦ B k.1 w) ∂μ =
        ∏ k ∈ Finset.univ.erase m, μExact k θ₀ := by
      rw [hF_sub.integral_fun_prod_eq_prod_integral (fun k ↦ (hInt k.1).aestronglyMeasurable),
        ← Finset.prod_coe_sort (Finset.univ.erase m) (fun k ↦ μExact k θ₀)]
      exact Finset.prod_congr rfl fun k _ ↦ hMean k.1
    refine ⟨hα_fn ▸ hsm.1, ?_⟩
    rw [← hα_fn, hsm.2, hα_mean, hMean' m]
  have hD_int : Integrable (fun w ↦ D_hat (fun m ↦ B m w)) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦ (hterm m).1
  refine ⟨hD_map, hD_int, ?_⟩
  dsimp only [D_hat]
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hterm m).1]
  exact Finset.sum_congr rfl fun m _ ↦ (hterm m).2

private lemma exactOrderNLoss_fderiv_formula {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {n : ℕ} (μExact : Fin n → Θ → ℝ) (μExact' : Fin n → (Θ →L[ℝ] ℝ)) (target : ℝ) (θ₀ : Θ)
    (hDiff : ∀ m, HasFDerivAt (μExact m) (μExact' m) θ₀) :
    fderiv ℝ (exactOrderNLoss μExact target) θ₀ =
      (2 * ((∏ m : Fin n, μExact m θ₀) - target)) •
        ∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μExact k θ₀) • μExact' m := by
  have hprod : HasFDerivAt (fun θ ↦ ∏ m : Fin n, μExact m θ)
      (∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μExact k θ₀) • μExact' m) θ₀ :=
    HasFDerivAt.finsetProd fun m _ ↦ hDiff m
  have hsub := hprod.sub_const target
  have hsq := (hasDerivAt_pow 2 ((∏ m : Fin n, μExact m θ₀) - target)).comp_hasFDerivAt θ₀ hsub
  have heq_fn : ((fun x : ℝ ↦ x ^ 2) ∘ fun θ ↦ (∏ m : Fin n, μExact m θ) - target) =
      exactOrderNLoss μExact target := by ext θ; simp [exactOrderNLoss_def]
  rw [heq_fn] at hsq
  have hclm : HasFDerivAt (exactOrderNLoss μExact target)
      ((2 * ((∏ m : Fin n, μExact m θ₀) - target)) •
        ∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μExact k θ₀) • μExact' m) θ₀ :=
    hsq.congr_fderiv (by ext v; simp)
  exact hclm.fderiv

private lemma fullDebiasedOrderNLoss_fderiv_formula {Θ S : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (μHat' : Fin n → S → (Θ →L[ℝ] ℝ))
    (target : ℝ) (θ₀ : Θ) (hDiff_hat : ∀ m x, HasFDerivAt (fun θ ↦ μHat m θ x) (μHat' m x) θ₀)
    (b₁ b₂ : Fin n → S) :
    let D_hat : (Fin n → S) → (Θ →L[ℝ] ℝ) :=
      fun b ↦ ∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (b k)) • μHat' m (b m)
    let φ : (Fin n → S) → ℝ := fun b ↦ (∏ m : Fin n, μHat m θ₀ (b m)) - target
    fderiv ℝ (fun θ ↦ fullDebiasedOrderNLoss μHat target θ b₁ b₂) θ₀ =
      φ b₁ • D_hat b₂ + φ b₂ • D_hat b₁ := by
  intro D_hat φ
  have hd₁ : HasFDerivAt (fun θ ↦ (∏ m : Fin n, μHat m θ (b₁ m)) - target) (D_hat b₁) θ₀ :=
    (HasFDerivAt.finsetProd fun m _ ↦ hDiff_hat m (b₁ m)).sub_const target
  have hd₂ : HasFDerivAt (fun θ ↦ (∏ m : Fin n, μHat m θ (b₂ m)) - target) (D_hat b₂) θ₀ :=
    (HasFDerivAt.finsetProd fun m _ ↦ hDiff_hat m (b₂ m)).sub_const target
  have hprod := hd₁.mul hd₂
  have heq_fn : ((fun θ ↦ (∏ m : Fin n, μHat m θ (b₁ m)) - target) *
      fun θ ↦ (∏ m : Fin n, μHat m θ (b₂ m)) - target) =
      fun θ ↦ fullDebiasedOrderNLoss μHat target θ b₁ b₂ := by
    ext θ; simp [fullDebiasedOrderNLoss_def]
  rw [heq_fn] at hprod
  exact hprod.fderiv

/-- General $2n$-group parameter Fréchet-derivative unbiasedness for an $n$-th order nonlinear
loss: $\mathbb{E}[\mathrm{D}_\theta L_{\mathrm{full}}^{(2)}(\theta_0)] =
\mathrm{D}_\theta L_{\mathrm{exact}}(\theta_0)$. -/
theorem integral_fderiv_fullDebiasedOrderNLoss_eq {Θ Ω S : Type*} {n : ℕ}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S₁ S₂ : Fin n → Ω → S}
    (hIndep : iIndepFun (Sum.elim S₁ S₂) μ)
    (hS₁ : ∀ m, AEMeasurable (S₁ m) μ) (hS₂ : ∀ m, AEMeasurable (S₂ m) μ)
    (μHat : Fin n → Θ → S → ℝ) (μExact : Fin n → Θ → ℝ) (target : ℝ) (θ₀ : Θ)
    (μExact' : Fin n → (Θ →L[ℝ] ℝ)) (μHat' : Fin n → S → (Θ →L[ℝ] ℝ))
    (hMeas₁ : ∀ m, AEStronglyMeasurable (μHat m θ₀) (μ.map (S₁ m)))
    (hMeas₂ : ∀ m, AEStronglyMeasurable (μHat m θ₀) (μ.map (S₂ m)))
    (hInt₁ : ∀ m, Integrable (fun w ↦ μHat m θ₀ (S₁ m w)) μ)
    (hInt₂ : ∀ m, Integrable (fun w ↦ μHat m θ₀ (S₂ m w)) μ)
    (hMean₁ : ∀ m, ∫ w, μHat m θ₀ (S₁ m w) ∂μ = μExact m θ₀)
    (hMean₂ : ∀ m, ∫ w, μHat m θ₀ (S₂ m w) ∂μ = μExact m θ₀)
    (hDiff_exact : ∀ m, HasFDerivAt (μExact m) (μExact' m) θ₀)
    (hDiff_hat : ∀ m x, HasFDerivAt (fun θ ↦ μHat m θ x) (μHat' m x) θ₀)
    (hMeas₁' : ∀ m, AEStronglyMeasurable (μHat' m) (μ.map (S₁ m)))
    (hMeas₂' : ∀ m, AEStronglyMeasurable (μHat' m) (μ.map (S₂ m)))
    (hInt₁' : ∀ m, Integrable (fun w ↦ μHat' m (S₁ m w)) μ)
    (hInt₂' : ∀ m, Integrable (fun w ↦ μHat' m (S₂ m w)) μ)
    (hMean₁' : ∀ m, ∫ w, μHat' m (S₁ m w) ∂μ = μExact' m)
    (hMean₂' : ∀ m, ∫ w, μHat' m (S₂ m w) ∂μ = μExact' m) :
    Integrable (fun w ↦ fderiv ℝ (fun θ ↦
        fullDebiasedOrderNLoss μHat target θ (fun m ↦ S₁ m w) (fun m ↦ S₂ m w)) θ₀) μ ∧
      ∫ w, fderiv ℝ (fun θ ↦ fullDebiasedOrderNLoss μHat target θ
          (fun m ↦ S₁ m w) (fun m ↦ S₂ m w)) θ₀ ∂μ =
        fderiv ℝ (exactOrderNLoss μExact target) θ₀ := by
  classical
  have hblk := indepFun_blocks_of_sumElim hIndep hS₁ hS₂
  have hB₁_ind : iIndepFun S₁ μ := by
    simpa using (hIndep.precomp (Sum.inl_injective : Function.Injective (Sum.inl : Fin n → _)))
  have hB₂_ind : iIndepFun S₂ μ := by
    simpa using (hIndep.precomp (Sum.inr_injective : Function.Injective (Sum.inr : Fin n → _)))
  have hF_indep₁ : iIndepFun (fun m w ↦ μHat m θ₀ (S₁ m w)) μ :=
    hB₁_ind.comp₀ (fun m ↦ μHat m θ₀) hS₁ (fun m ↦ (hMeas₁ m).aemeasurable)
  have hF_indep₂ : iIndepFun (fun m w ↦ μHat m θ₀ (S₂ m w)) μ :=
    hB₂_ind.comp₀ (fun m ↦ μHat m θ₀) hS₂ (fun m ↦ (hMeas₂ m).aemeasurable)
  have hp₁ : Integrable (fun w ↦ ∏ m : Fin n, μHat m θ₀ (S₁ m w)) μ :=
    integrable_fintype_prod_of_iIndepFun hF_indep₁ hInt₁
  have hp₂ : Integrable (fun w ↦ ∏ m : Fin n, μHat m θ₀ (S₂ m w)) μ :=
    integrable_fintype_prod_of_iIndepFun hF_indep₂ hInt₂
  have hmean_p₁ : ∫ w, ∏ m : Fin n, μHat m θ₀ (S₁ m w) ∂μ = ∏ m : Fin n, μExact m θ₀ := by
    rw [hF_indep₁.integral_fun_prod_eq_prod_integral (fun m ↦ (hInt₁ m).aestronglyMeasurable)]
    exact Finset.prod_congr rfl fun m _ ↦ hMean₁ m
  have hmean_p₂ : ∫ w, ∏ m : Fin n, μHat m θ₀ (S₂ m w) ∂μ = ∏ m : Fin n, μExact m θ₀ := by
    rw [hF_indep₂.integral_fun_prod_eq_prod_integral (fun m ↦ (hInt₂ m).aestronglyMeasurable)]
    exact Finset.prod_congr rfl fun m _ ↦ hMean₂ m
  have hexact_fderiv := exactOrderNLoss_fderiv_formula μExact μExact' target θ₀ hDiff_exact
  let D_hat : (Fin n → S) → (Θ →L[ℝ] ℝ) :=
    fun b ↦ ∑ m : Fin n, (∏ k ∈ Finset.univ.erase m, μHat k θ₀ (b k)) • μHat' m (b m)
  have hB₁ := single_block_fderiv_mean hB₁_ind hS₁ μHat μExact θ₀
    μExact' μHat' hMeas₁ hInt₁ hMean₁ hMeas₁' hInt₁' hMean₁'
  have hB₂ := single_block_fderiv_mean hB₂_ind hS₂ μHat μExact θ₀
    μExact' μHat' hMeas₂ hInt₂ hMean₂ hMeas₂' hInt₂' hMean₂'
  let φ : (Fin n → S) → ℝ := fun b ↦ (∏ m : Fin n, μHat m θ₀ (b m)) - target
  have hφ₁_int : Integrable φ (μ.map (fun w m ↦ S₁ m w)) :=
    integrable_block_prod_sub hB₁_ind hS₁ μHat target θ₀ hMeas₁ hInt₁
  have hφ₂_int : Integrable φ (μ.map (fun w m ↦ S₂ m w)) :=
    integrable_block_prod_sub hB₂_ind hS₂ μHat target θ₀ hMeas₂ hInt₂
  have h12 := indepFun_integral_comp_smul hblk (AEMeasurable.of_eval hS₁)
    (AEMeasurable.of_eval hS₂) hφ₁_int hB₂.1
  have h21 := indepFun_integral_comp_smul hblk.symm (AEMeasurable.of_eval hS₂)
    (AEMeasurable.of_eval hS₁) hφ₂_int hB₁.1
  have hemp_fd : (fun w : Ω ↦ fderiv ℝ (fun θ ↦ fullDebiasedOrderNLoss μHat target θ
        (fun m ↦ S₁ m w) (fun m ↦ S₂ m w)) θ₀) =
      fun w ↦ φ (fun m ↦ S₁ m w) • D_hat (fun m ↦ S₂ m w) +
        φ (fun m ↦ S₂ m w) • D_hat (fun m ↦ S₁ m w) :=
    funext fun w ↦ fullDebiasedOrderNLoss_fderiv_formula μHat μHat' target θ₀ hDiff_hat
      (fun m ↦ S₁ m w) (fun m ↦ S₂ m w)
  have hφ₁_mean : ∫ w, φ (fun m ↦ S₁ m w) ∂μ = (∏ m : Fin n, μExact m θ₀) - target := by
    rw [integral_sub hp₁ (integrable_const target), integral_const, hmean_p₁]; simp
  have hφ₂_mean : ∫ w, φ (fun m ↦ S₂ m w) ∂μ = (∏ m : Fin n, μExact m θ₀) - target := by
    rw [integral_sub hp₂ (integrable_const target), integral_const, hmean_p₂]; simp
  have hsum_int : Integrable (fun w ↦ φ (fun m ↦ S₁ m w) • D_hat (fun m ↦ S₂ m w) +
      φ (fun m ↦ S₂ m w) • D_hat (fun m ↦ S₁ m w)) μ := h12.1.add h21.1
  have hsum_eq : ∫ w, (φ (fun m ↦ S₁ m w) • D_hat (fun m ↦ S₂ m w) +
      φ (fun m ↦ S₂ m w) • D_hat (fun m ↦ S₁ m w)) ∂μ =
      fderiv ℝ (exactOrderNLoss μExact target) θ₀ := by
    rw [integral_add h12.1 h21.1, h12.2, h21.2, hφ₁_mean, hφ₂_mean, hB₁.2.2, hB₂.2.2,
      hexact_fderiv, ← add_smul, two_mul]
  exact ⟨hemp_fd ▸ hsum_int, by rw [hemp_fd]; exact hsum_eq⟩

private lemma multiGroup_sumElim_indep {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n K : ℕ} {σ : ℝ}
    {δ : Fin (2 * n) → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    let idx₁ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1, by omega⟩
    let idx₂ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1 + n, by omega⟩
    iIndepFun (Sum.elim (fun m w (i : Fin K) ↦ δ (idx₁ m) i w)
      (fun m w (i : Fin K) ↦ δ (idx₂ m) i w)) μ := by
  intro idx₁ idx₂
  have hgrp := isMultiGroupIIDGaussian_iIndepFun_batch hδ
  let emb : Fin n ⊕ Fin n → Fin (2 * n) := Sum.elim idx₁ idx₂
  have hemb : Function.Injective emb := by
    rintro (a | a) (b | b) hab <;> simp only [emb, Sum.elim_inl, Sum.elim_inr, idx₁, idx₂,
      Fin.mk.injEq] at hab
    · exact congrArg Sum.inl (Fin.ext hab)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hpre := hgrp.precomp hemb
  convert hpre using 1
  ext (m | m) w i <;> rfl

private lemma hasFDerivAt_integral_centeredGaussian_kernel {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {σ : ℝ} {ψ : E → Θ → ℝ} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hψ_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ ψ δ₀ θ) (centeredGaussian σ))
    (hψ_int : Integrable (fun δ₀ ↦ ψ δ₀ θ₀) (centeredGaussian σ))
    (hψ'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (ψ δ₀) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ δ₀) θ) :
    Integrable (fun δ₀ ↦ fderiv ℝ (ψ δ₀) θ₀) (centeredGaussian σ) ∧
      HasFDerivAt (fun θ ↦ ∫ δ₀, ψ δ₀ θ ∂(centeredGaussian σ))
        (∫ δ₀, fderiv ℝ (ψ δ₀) θ₀ ∂(centeredGaussian σ)) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  refine ⟨hbound_int.mono' hψ'_meas (Eventually.of_forall fun δ₀ ↦ h_bound δ₀ θ₀ hθ₀),
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs (eventually_of_mem hs hψ_meas) hψ_int
      hψ'_meas (Eventually.of_forall h_bound) hbound_int
      (Eventually.of_forall fun δ₀ θ hθ ↦ (h_diff δ₀ θ hθ).hasFDerivAt)⟩

private lemma multiGroup_mcKernel_unbiased {E Θ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin (2 * n) → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (ψ : Fin n → E → Θ → ℝ) (target : ℝ) (θ : Θ)
    (hψ : ∀ m, Integrable (fun δ₀ ↦ ψ m δ₀ θ) (centeredGaussian σ)) :
    let idx₁ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1, by omega⟩
    let idx₂ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1 + n, by omega⟩
    let μHat : Fin n → Θ → (Fin K → E) → ℝ :=
      fun m θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ m (b i) θ'
    let μExact : Fin n → Θ → ℝ := fun m θ' ↦ ∫ δ₀, ψ m δ₀ θ' ∂(centeredGaussian σ)
    ∫ w, fullDebiasedOrderNLoss μHat target θ
        (fun m i ↦ δ (idx₁ m) i w) (fun m i ↦ δ (idx₂ m) i w) ∂μ =
      exactOrderNLoss μExact target θ := by
  intro idx₁ idx₂ μHat μExact
  have hS_aem : ∀ g : Fin (2 * n), AEMeasurable (fun w (i : Fin K) ↦ δ g i w) μ :=
    fun g ↦ isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ g)
  have hmeas_b : ∀ (m : Fin n) (g : Fin (2 * n)),
      AEStronglyMeasurable (μHat m θ) (μ.map (fun w (i : Fin K) ↦ δ g i w)) := fun m g ↦ by
    rw [isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ g)]
    exact (integrable_batch_avg (V := ℝ) (isIIDGaussianBatch_eval (E := E) K σ)
      (hψ m)).aestronglyMeasurable
  have hint_b : ∀ (m : Fin n) (g : Fin (2 * n)),
      Integrable (fun w ↦ μHat m θ (fun i ↦ δ g i w)) μ := fun m g ↦
    integrable_batch_avg (V := ℝ) (isMultiGroupIIDGaussian_batch hδ g) (hψ m)
  have hmean_b : ∀ (m : Fin n) (g : Fin (2 * n)),
      ∫ w, μHat m θ (fun i ↦ δ g i w) ∂μ = μExact m θ := fun m g ↦
    integral_batch_avg_eq (V := ℝ) hK (isMultiGroupIIDGaussian_batch hδ g) (hψ m)
  exact integral_fullDebiasedOrderNLoss_eq (multiGroup_sumElim_indep hδ)
    (fun m ↦ hS_aem (idx₁ m)) (fun m ↦ hS_aem (idx₂ m)) μHat μExact target θ
    (fun m ↦ hmeas_b m (idx₁ m)) (fun m ↦ hmeas_b m (idx₂ m))
    (fun m ↦ hint_b m (idx₁ m)) (fun m ↦ hint_b m (idx₂ m))
    (fun m ↦ hmean_b m (idx₁ m)) (fun m ↦ hmean_b m (idx₂ m))

private lemma hasFDerivAt_mcKernel_batch {E Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {K : ℕ} {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (ψ₀ : E → Θ → ℝ) (h_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (ψ₀ δ₀) θ)
    (b : Fin K → E) :
    HasFDerivAt (fun θ ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ₀ (b i) θ)
      ((K : ℝ)⁻¹ • ∑ i : Fin K, fderiv ℝ (ψ₀ (b i)) θ₀) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (h_diff (b i) θ₀ hθ₀).hasFDerivAt
  have heq_s : (∑ i : Fin K, ψ₀ (b i)) = fun θ ↦ ∑ i : Fin K, ψ₀ (b i) θ := by ext θ; simp
  rw [heq_s] at hsum
  exact (hsum.const_mul (K : ℝ)⁻¹).congr_fderiv (by ext v; simp)

private lemma multiGroup_mcKernel_fderiv_unbiased {E Θ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {n K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin (2 * n) → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (ψ : Fin n → E → Θ → ℝ) (target : ℝ) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hψ_meas : ∀ m, ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ ψ m δ₀ θ) (centeredGaussian σ))
    (hψ_int : ∀ m, Integrable (fun δ₀ ↦ ψ m δ₀ θ₀) (centeredGaussian σ))
    (hψ'_meas : ∀ m, AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ m δ₀) θ₀) (centeredGaussian σ))
    {bound : Fin n → E → ℝ}
    (h_bound : ∀ m δ₀, ∀ θ ∈ s, ‖fderiv ℝ (ψ m δ₀) θ‖ ≤ bound m δ₀)
    (hbound_int : ∀ m, Integrable (bound m) (centeredGaussian σ))
    (h_diff : ∀ m δ₀, ∀ θ ∈ s, DifferentiableAt ℝ (ψ m δ₀) θ) :
    let idx₁ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1, by omega⟩
    let idx₂ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1 + n, by omega⟩
    let μHat : Fin n → Θ → (Fin K → E) → ℝ :=
      fun m θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ m (b i) θ'
    let μExact : Fin n → Θ → ℝ := fun m θ' ↦ ∫ δ₀, ψ m δ₀ θ' ∂(centeredGaussian σ)
    Integrable (fun w ↦ fderiv ℝ (fun θ ↦ fullDebiasedOrderNLoss μHat target θ
        (fun m i ↦ δ (idx₁ m) i w) (fun m i ↦ δ (idx₂ m) i w)) θ₀) μ ∧
      ∫ w, fderiv ℝ (fun θ ↦ fullDebiasedOrderNLoss μHat target θ
          (fun m i ↦ δ (idx₁ m) i w) (fun m i ↦ δ (idx₂ m) i w)) θ₀ ∂μ =
        fderiv ℝ (exactOrderNLoss μExact target) θ₀ := by
  intro idx₁ idx₂ μHat μExact
  have hker : ∀ m, Integrable (fun δ₀ ↦ fderiv ℝ (ψ m δ₀) θ₀) (centeredGaussian σ) ∧
      HasFDerivAt (μExact m) (∫ δ₀, fderiv ℝ (ψ m δ₀) θ₀ ∂(centeredGaussian σ)) θ₀ := fun m ↦
    hasFDerivAt_integral_centeredGaussian_kernel hs (hψ_meas m) (hψ_int m) (hψ'_meas m)
      (h_bound m) (hbound_int m) (h_diff m)
  let ψ' : Fin n → E → Θ →L[ℝ] ℝ := fun m δ₀ ↦ fderiv ℝ (ψ m δ₀) θ₀
  let μExact' : Fin n → (Θ →L[ℝ] ℝ) := fun m ↦ ∫ δ₀, ψ' m δ₀ ∂(centeredGaussian σ)
  let μHat' : Fin n → (Fin K → E) → (Θ →L[ℝ] ℝ) :=
    fun m b ↦ (K : ℝ)⁻¹ • ∑ i : Fin K, ψ' m (b i)
  let S₁ : Fin n → Ω → (Fin K → E) := fun m w i ↦ δ (idx₁ m) i w
  let S₂ : Fin n → Ω → (Fin K → E) := fun m w i ↦ δ (idx₂ m) i w
  have hIndep_se : iIndepFun (Sum.elim S₁ S₂) μ := multiGroup_sumElim_indep hδ
  have hS₁ : ∀ m, AEMeasurable (S₁ m) μ := fun m ↦
    isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ (idx₁ m))
  have hS₂ : ∀ m, AEMeasurable (S₂ m) μ := fun m ↦
    isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ (idx₂ m))
  have hDiff_exact : ∀ m, HasFDerivAt (μExact m) (μExact' m) θ₀ := fun m ↦ (hker m).2
  have hDiff_hat : ∀ m b, HasFDerivAt (fun θ ↦ μHat m θ b) (μHat' m b) θ₀ := fun m b ↦
    hasFDerivAt_mcKernel_batch hs (ψ m) (h_diff m) b
  have hMeas₁ : ∀ m, AEStronglyMeasurable (μHat m θ₀) (μ.map (S₁ m)) := fun m ↦ by
    rw [isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ (idx₁ m))]
    have hr := (integrable_batch_avg (V := ℝ) (isIIDGaussianBatch_eval (E := E) K σ)
      (hψ_int m)).aestronglyMeasurable
    simpa [μHat, smul_eq_mul] using hr
  have hMeas₂ : ∀ m, AEStronglyMeasurable (μHat m θ₀) (μ.map (S₂ m)) := fun m ↦ by
    rw [isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ (idx₂ m))]
    have hr := (integrable_batch_avg (V := ℝ) (isIIDGaussianBatch_eval (E := E) K σ)
      (hψ_int m)).aestronglyMeasurable
    simpa [μHat, smul_eq_mul] using hr
  have hInt₁ : ∀ m, Integrable (fun w ↦ μHat m θ₀ (S₁ m w)) μ := fun m ↦ by
    simpa [μHat, S₁, smul_eq_mul] using
      integrable_batch_avg (V := ℝ) (isMultiGroupIIDGaussian_batch hδ (idx₁ m)) (hψ_int m)
  have hInt₂ : ∀ m, Integrable (fun w ↦ μHat m θ₀ (S₂ m w)) μ := fun m ↦ by
    simpa [μHat, S₂, smul_eq_mul] using
      integrable_batch_avg (V := ℝ) (isMultiGroupIIDGaussian_batch hδ (idx₂ m)) (hψ_int m)
  have hMean₁ : ∀ m, ∫ w, μHat m θ₀ (S₁ m w) ∂μ = μExact m θ₀ := fun m ↦ by
    simpa [μHat, μExact, S₁, smul_eq_mul] using
      integral_batch_avg_eq (V := ℝ) hK (isMultiGroupIIDGaussian_batch hδ (idx₁ m)) (hψ_int m)
  have hMean₂ : ∀ m, ∫ w, μHat m θ₀ (S₂ m w) ∂μ = μExact m θ₀ := fun m ↦ by
    simpa [μHat, μExact, S₂, smul_eq_mul] using
      integral_batch_avg_eq (V := ℝ) hK (isMultiGroupIIDGaussian_batch hδ (idx₂ m)) (hψ_int m)
  have hMeas₁' : ∀ m, AEStronglyMeasurable (μHat' m) (μ.map (S₁ m)) := fun m ↦ by
    rw [isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ (idx₁ m))]
    exact (integrable_batch_avg (V := Θ →L[ℝ] ℝ) (isIIDGaussianBatch_eval (E := E) K σ)
      (hker m).1).aestronglyMeasurable
  have hMeas₂' : ∀ m, AEStronglyMeasurable (μHat' m) (μ.map (S₂ m)) := fun m ↦ by
    rw [isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ (idx₂ m))]
    exact (integrable_batch_avg (V := Θ →L[ℝ] ℝ) (isIIDGaussianBatch_eval (E := E) K σ)
      (hker m).1).aestronglyMeasurable
  have hInt₁' : ∀ m, Integrable (fun w ↦ μHat' m (S₁ m w)) μ := fun m ↦
    integrable_batch_avg (V := Θ →L[ℝ] ℝ) (isMultiGroupIIDGaussian_batch hδ (idx₁ m)) (hker m).1
  have hInt₂' : ∀ m, Integrable (fun w ↦ μHat' m (S₂ m w)) μ := fun m ↦
    integrable_batch_avg (V := Θ →L[ℝ] ℝ) (isMultiGroupIIDGaussian_batch hδ (idx₂ m)) (hker m).1
  have hMean₁' : ∀ m, ∫ w, μHat' m (S₁ m w) ∂μ = μExact' m := fun m ↦
    integral_batch_avg_eq (V := Θ →L[ℝ] ℝ) hK
      (isMultiGroupIIDGaussian_batch hδ (idx₁ m)) (hker m).1
  have hMean₂' : ∀ m, ∫ w, μHat' m (S₂ m w) ∂μ = μExact' m := fun m ↦
    integral_batch_avg_eq (V := Θ →L[ℝ] ℝ) hK
      (isMultiGroupIIDGaussian_batch hδ (idx₂ m)) (hker m).1
  exact integral_fderiv_fullDebiasedOrderNLoss_eq hIndep_se hS₁ hS₂
    μHat μExact target θ₀ μExact' μHat' hMeas₁ hMeas₂ hInt₁ hInt₂ hMean₁ hMean₂
    hDiff_exact hDiff_hat hMeas₁' hMeas₂' hInt₁' hInt₂' hMean₁' hMean₂'

/-- Specialization of $2n$-group debiasing to the $n$-th power nonlinearity $u(x;\theta)^n$
estimated via `mcSmoothedValue` on $2n$ independent centered-Gaussian sample groups. -/
theorem integral_fullDebiasedOrderNLoss_mcSmoothedValue_eq {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin (2 * n) → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    let idx₁ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1, by omega⟩
    let idx₂ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1 + n, by omega⟩
    ∫ w, fullDebiasedOrderNLoss (fun _ : Fin n ↦ mcSmoothedValue f x) (g x) θ
        (fun m i ↦ δ (idx₁ m) i w) (fun m i ↦ δ (idx₂ m) i w) ∂μ =
      (smoothedModel σ f θ x ^ n - g x) ^ 2 := by
  intro idx₁ idx₂
  have hint := integrable_add_centeredGaussian hf_meas hf_poly σ x
  have h := multiGroup_mcKernel_unbiased hK hδ (fun (_ : Fin n) δ₀ θ' ↦ f (x + δ₀) θ')
    (g x) θ (fun _ ↦ hint)
  have hhat : (fun (_ : Fin n) θ' (b : Fin K → E) ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + b i) θ') =
      fun _ ↦ mcSmoothedValue f x := by
    ext _ θ' b; exact (mcSmoothedValue_def f x θ' b).symm
  have hex : exactOrderNLoss (fun (_ : Fin n) θ' ↦ ∫ δ₀, f (x + δ₀) θ' ∂(centeredGaussian σ))
      (g x) θ = (smoothedModel σ f θ x ^ n - g x) ^ 2 := by
    rw [exactOrderNLoss_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← smoothedModel_eq_integral_centeredGaussian]
  dsimp only at h
  rwa [hhat, hex] at h

/-- Parameter Fréchet-derivative unbiasedness of the $2n$-group $u(x;\theta)^n$ loss estimator. -/
theorem integral_fderiv_fullDebiasedOrderNLoss_mcSmoothedValue_eq {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {n K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin (2 * n) → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E)
    {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf_int : Integrable (fun δ₀ ↦ f (x + δ₀) θ₀) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    let idx₁ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1, by omega⟩
    let idx₂ : Fin n → Fin (2 * n) := fun m ↦ ⟨m.1 + n, by omega⟩
    ∫ w, fderiv ℝ (fun θ ↦ fullDebiasedOrderNLoss (fun _ : Fin n ↦ mcSmoothedValue f x) (g x) θ
        (fun m i ↦ δ (idx₁ m) i w) (fun m i ↦ δ (idx₂ m) i w)) θ₀ ∂μ =
      fderiv ℝ (fun θ ↦ (smoothedModel σ f θ x ^ n - g x) ^ 2) θ₀ := by
  intro idx₁ idx₂
  have h := (multiGroup_mcKernel_fderiv_unbiased hK hδ (fun (_ : Fin n) δ₀ θ' ↦ f (x + δ₀) θ')
    (g x) hs (fun _ ↦ hf_meas) (fun _ ↦ hf_int) (fun _ ↦ hf'_meas) (fun _ ↦ h_bound)
    (fun _ ↦ hbound_int) (fun _ ↦ hf_diff)).2
  have hhat : (fun (_ : Fin n) θ' (b : Fin K → E) ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + b i) θ') =
      fun _ ↦ mcSmoothedValue f x := by
    ext _ θ' b; exact (mcSmoothedValue_def f x θ' b).symm
  have hex : exactOrderNLoss (fun (_ : Fin n) θ ↦ ∫ δ₀, f (x + δ₀) θ ∂(centeredGaussian σ))
      (g x) = fun θ ↦ (smoothedModel σ f θ x ^ n - g x) ^ 2 := by
    ext θ
    rw [exactOrderNLoss_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← smoothedModel_eq_integral_centeredGaussian]
  dsimp only at h
  rwa [hhat, hex] at h

end GeneralOrderN

/-! ### 2. Allen-Cahn Cubic Nonlinearity (6-Group Debiasing and Bias Witnesses) -/

section AllenCahn

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fullDebiasedAllenCahnLoss_eq_orderN {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E)
    (θ : Θ) (δ : Fin 6 → Fin K → E) :
    fullDebiasedAllenCahnLoss f g x θ δ =
      fullDebiasedOrderNLoss (n := 3) (fun _ ↦ mcSmoothedValue f x) (g x) θ
        (fun m ↦ δ ⟨m.1, by omega⟩) (fun m ↦ δ ⟨m.1 + 3, by omega⟩) := by
  rw [fullDebiasedAllenCahnLoss_def, fullDebiasedOrderNLoss_def, Fin.prod_univ_three,
    Fin.prod_univ_three]
  rfl

/-- Unbiasedness of the six-group Allen-Cahn loss `fullDebiasedAllenCahnLoss` for
`exactAllenCahnNonlinLoss`. -/
theorem integral_fullDebiasedAllenCahnLoss_eq {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin 6 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    ∫ w, fullDebiasedAllenCahnLoss f g x θ (fun r i ↦ δ r i w) ∂μ =
      exactAllenCahnNonlinLoss σ f g x θ := by
  have h := integral_fullDebiasedOrderNLoss_mcSmoothedValue_eq (n := 3) hK hδ f g x θ hf_meas
    hf_poly
  dsimp only at h
  have hlhs : ∀ w : Ω,
      fullDebiasedOrderNLoss (n := 3) (fun _ ↦ mcSmoothedValue f x) (g x) θ
        (fun m i ↦ δ ⟨m.1, by omega⟩ i w) (fun m i ↦ δ ⟨m.1 + 3, by omega⟩ i w) =
      fullDebiasedAllenCahnLoss f g x θ (fun r i ↦ δ r i w) := fun w ↦
    (fullDebiasedAllenCahnLoss_eq_orderN f g x θ (fun r i ↦ δ r i w)).symm
  simp_rw [hlhs] at h
  exact h.trans (exactAllenCahnNonlinLoss_def σ f g x θ).symm

/-- Parameter Fréchet-derivative unbiasedness of the six-group Allen-Cahn loss. -/
theorem integral_fderiv_fullDebiasedAllenCahnLoss_eq [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℝ} {δ : Fin 6 → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : E → Θ → ℝ) (g : E → ℝ) (x : E) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas : ∀ θ ∈ s, AEStronglyMeasurable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ))
    (hf_int : Integrable (fun δ₀ ↦ f (x + δ₀) θ₀) (centeredGaussian σ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : E → ℝ} (h_bound : ∀ δ₀ : E, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hf_diff : ∀ δ₀ : E, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    ∫ w, fderiv ℝ (fun θ ↦ fullDebiasedAllenCahnLoss f g x θ (fun r i ↦ δ r i w)) θ₀ ∂μ =
      fderiv ℝ (exactAllenCahnNonlinLoss σ f g x) θ₀ := by
  have h := integral_fderiv_fullDebiasedOrderNLoss_mcSmoothedValue_eq (n := 3) hK hδ f g x hs
    hf_meas hf_int hf'_meas h_bound hbound_int hf_diff
  dsimp only at h
  have hlhs : ∀ w : Ω,
      (fun θ ↦ fullDebiasedOrderNLoss (n := 3) (fun _ ↦ mcSmoothedValue f x) (g x) θ
        (fun m i ↦ δ ⟨m.1, by omega⟩ i w) (fun m i ↦ δ ⟨m.1 + 3, by omega⟩ i w)) =
      fun θ ↦ fullDebiasedAllenCahnLoss f g x θ (fun r i ↦ δ r i w) := fun w ↦
    funext fun θ ↦ (fullDebiasedAllenCahnLoss_eq_orderN f g x θ (fun r i ↦ δ r i w)).symm
  simp_rw [hlhs] at h
  have heq_e : exactAllenCahnNonlinLoss σ f g x = fun θ ↦ (smoothedModel σ f θ x ^ 3 - g x) ^ 2 :=
    funext fun θ ↦ exactAllenCahnNonlinLoss_def σ f g x θ
  rwa [← heq_e] at h

private lemma map_eval_zero_stdGaussian_fin1 :
    Measure.map (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) = gaussianReal 0 1 := by
  have hstd := stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin 1) ℝ)
  have h0 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘
      (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, x i • EuclideanSpace.basisFun (Fin 1) ℝ i) =
      fun x : Fin 1 → ℝ ↦ x 0 := by
    ext x; simp [EuclideanSpace.basisFun_apply]
  rw [hstd, Measure.map_map (by fun_prop) (by fun_prop), h0]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq

private lemma integral_pow_eval_zero_stdGaussian_fin1 (k : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), (z 0) ^ k ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) =
      ∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) := by
  have h := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin 1)))
    (φ := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (f := fun t : ℝ ↦ t ^ k)
    (by fun_prop) (by fun_prop)
  rw [map_eval_zero_stdGaussian_fin1] at h
  exact h.symm

private lemma integrable_pow_eval_zero_stdGaussian_fin1 (k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  have hpoly : HasPolynomialGrowth (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ k) := by
    rw [hasPolynomialGrowth_real_iff]
    refine ⟨1, k, zero_le_one, fun z ↦ ?_⟩
    have hz : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hpow : |(z 0) ^ k| ≤ ‖z‖ ^ k := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz k
    linarith
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).pow k
  have hcg1 : centeredGaussian (E := EuclideanSpace ℝ (Fin 1)) 1 =
      stdGaussian (EuclideanSpace ℝ (Fin 1)) := by rw [centeredGaussian_def]; simp
  have hint := integrable_add_centeredGaussian hcont.aestronglyMeasurable hpoly 1 0
  rwa [hcg1, show (fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ ((0 + δ₀) 0) ^ k) =
    fun z ↦ (z 0) ^ k from by ext z; simp] at hint

private lemma integral_batch1_stdGaussian_fin1 (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hψ : Integrable ψ (stdGaussian (EuclideanSpace ℝ (Fin 1)))) :
    ∫ b : Fin 1 → EuclideanSpace ℝ (Fin 1), ψ (b 0)
        ∂(iidGaussianBatchSpace (E := EuclideanSpace ℝ (Fin 1)) 1 1) =
      ∫ z, ψ z ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  have hcg1 : centeredGaussian (E := EuclideanSpace ℝ (Fin 1)) 1 =
      stdGaussian (EuclideanSpace ℝ (Fin 1)) := by rw [centeredGaussian_def]; simp
  have hψ' : Integrable ψ (centeredGaussian (E := EuclideanSpace ℝ (Fin 1)) 1) := by rwa [hcg1]
  have h := integral_batch_avg_eq (V := ℝ) one_pos
    (isIIDGaussianBatch_eval (E := EuclideanSpace ℝ (Fin 1)) 1 1) hψ'
  rw [hcg1] at h
  simpa using h

private lemma integral_one_add_cube_stdGaussian_fin1 :
    ∫ z : EuclideanSpace ℝ (Fin 1), (1 + z 0) ^ 3
      ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) = 4 := by
  have hexp : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 + z 0) ^ 3) =
      fun z ↦ ((1 + 3 * (z 0) ^ 1) + 3 * (z 0) ^ 2) + (z 0) ^ 3 := by ext z; ring
  have h1 := integrable_pow_eval_zero_stdGaussian_fin1 1
  have h2 := integrable_pow_eval_zero_stdGaussian_fin1 2
  have h3 := integrable_pow_eval_zero_stdGaussian_fin1 3
  have ha1 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + 3 * (z 0) ^ 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := (integrable_const 1).fun_add (h1.const_mul 3)
  have ha2 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 + 3 * (z 0) ^ 1) + 3 * (z 0) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := ha1.fun_add (h2.const_mul 3)
  rw [hexp, integral_add ha2 h3, integral_add ha1 (h2.const_mul 3),
    integral_add (integrable_const 1) (h1.const_mul 3), integral_const, integral_const_mul,
    integral_const_mul, integral_pow_eval_zero_stdGaussian_fin1 1,
    integral_pow_eval_zero_stdGaussian_fin1 2, integral_pow_eval_zero_stdGaussian_fin1 3]
  have hm1 : ∫ t : ℝ, t ^ 1 ∂(gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
  have hm2 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm3 : ∫ t : ℝ, t ^ 3 ∂(gaussianReal 0 1) = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  rw [hm1, hm2, hm3]; norm_num

/-- Two-group MSE debiasing (`mseDebiasedAllenCahnLoss`) remains strictly biased for the cubic
Allen-Cahn nonlinearity $u^3$: on `f y _ = y 0` at `x = (1)`, `g = 0`, `σ = 1`, `K = 1`, the
two-group expectation equals $16$ whereas the exact loss equals $1$. -/
theorem mseDebiasedAllenCahnLoss_biased_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → Unit → ℝ := fun y _ ↦ y 0
    let x : E1 := EuclideanSpace.single 0 1
    let g : E1 → ℝ := fun _ ↦ 0
    let μ := multiGroupGaussianSpace (E := E1) 2 1 1
    ∫ w, mseDebiasedAllenCahnLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ = 16 ∧
      exactAllenCahnNonlinLoss 1 f g x () = 1 ∧
      ∫ w, mseDebiasedAllenCahnLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ ≠
        exactAllenCahnNonlinLoss 1 f g x () := by
  intro E1 f x g μ
  have hδ := isMultiGroupIIDGaussian_eval (E := E1) 2 1 1
  have hgrp := isMultiGroupIIDGaussian_iIndepFun_batch hδ
  have hind : (fun w (i : Fin 1) ↦ w (0, i)) ⟂ᵢ[μ] (fun w (i : Fin 1) ↦ w (1, i)) :=
    hgrp.indepFun (by decide)
  have haem0 := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ 0)
  have haem1 := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ 1)
  have hmap0 := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ 0)
  have hmap1 := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ 1)
  let φ : (Fin 1 → E1) → ℝ := fun b ↦ (1 + b 0 0) ^ 3
  have hcg1 : centeredGaussian (E := E1) 1 = stdGaussian E1 := by
    rw [centeredGaussian_def]; simp
  have hint_z : Integrable (fun z : E1 ↦ (1 + z 0) ^ 3) (stdGaussian E1) := by
    have hexp : (fun z : E1 ↦ (1 + z 0) ^ 3) =
        fun z ↦ ((1 + 3 * (z 0) ^ 1) + 3 * (z 0) ^ 2) + (z 0) ^ 3 := by ext z; ring
    rw [hexp]
    exact (((integrable_const 1).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 1).const_mul 3)).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 2).const_mul 3)).fun_add
      (integrable_pow_eval_zero_stdGaussian_fin1 3)
  have hφ_int : Integrable φ (iidGaussianBatchSpace 1 1) := by
    rw [iidGaussianBatchSpace_def]
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ centeredGaussian (E := E1) 1) 0
    have h1 : Integrable (fun z : E1 ↦ (1 + z 0) ^ 3) (centeredGaussian (E := E1) 1) := by
      rwa [hcg1]
    exact (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1
  have hφ_mean : ∀ r : Fin 2, ∫ w, φ (fun i ↦ w (r, i)) ∂μ = 4 := fun r ↦ by
    have hmr := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ r)
    have haer := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ r)
    have hae_φ : AEStronglyMeasurable φ (μ.map (fun w i ↦ w (r, i))) := by
      rw [hmr]; exact hφ_int.aestronglyMeasurable
    rw [← integral_map haer hae_φ, hmr]
    exact (integral_batch1_stdGaussian_fin1 (fun z : E1 ↦ (1 + z 0) ^ 3)
      hint_z).trans integral_one_add_cube_stdGaussian_fin1
  have hsm := (indepFun_integral_comp_smul hind haem0 haem1
    (hmap0.symm ▸ hφ_int) (hmap1.symm ▸ hφ_int)).2
  have hlhs_eq : (fun w : Fin 2 × Fin 1 → E1 ↦
        mseDebiasedAllenCahnLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i))) =
      fun w ↦ φ (fun i ↦ w (0, i)) • φ (fun i ↦ w (1, i)) := by
    ext w
    simp [mseDebiasedAllenCahnLoss_def, mcSmoothedValue_apply, f, g, x, φ, E1]
  have hlhs : ∫ w, mseDebiasedAllenCahnLoss f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ =
      16 := by
    rw [hlhs_eq, hsm, hφ_mean 0, hφ_mean 1]; norm_num
  have hrhs : exactAllenCahnNonlinLoss 1 f g x () = 1 := by
    rw [exactAllenCahnNonlinLoss_def, smoothedModel_apply]
    have hlin : (fun y : E1 ↦ f y ()) =
        fun y ↦ 0 + ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), y⟫_ℝ := by
      ext y; simp [f, E1, EuclideanSpace.inner_single_left]
    rw [hlin, gaussianSmooth_const_add_inner]
    simp [x, g, E1]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Single-group plug-in Allen-Cahn loss `biasedAllenCahnLoss` is strictly biased: on
`f y _ = y 0` at `x = (1)`, `g = 0`, `σ = 1`, `K = 1`, its expectation is at least $16 > 1$,
strictly exceeding `exactAllenCahnNonlinLoss = 1`. -/
theorem biasedAllenCahnLoss_biased_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → Unit → ℝ := fun y _ ↦ y 0
    let x : E1 := EuclideanSpace.single 0 1
    let g : E1 → ℝ := fun _ ↦ 0
    let ν := iidGaussianBatchSpace (E := E1) 1 1
    16 ≤ ∫ b, biasedAllenCahnLoss f g x () b ∂ν ∧
      exactAllenCahnNonlinLoss 1 f g x () = 1 ∧
      ∫ b, biasedAllenCahnLoss f g x () b ∂ν ≠ exactAllenCahnNonlinLoss 1 f g x () := by
  intro E1 f x g ν
  have hcg1 : centeredGaussian (E := E1) 1 = stdGaussian E1 := by rw [centeredGaussian_def]; simp
  let φ : (Fin 1 → E1) → ℝ := fun b ↦ (1 + b 0 0) ^ 3
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ centeredGaussian (E := E1) 1) 0
  have hint_z : Integrable (fun z : E1 ↦ (1 + z 0) ^ 3) (stdGaussian E1) := by
    have hexp : (fun z : E1 ↦ (1 + z 0) ^ 3) =
        fun z ↦ ((1 + 3 * (z 0) ^ 1) + 3 * (z 0) ^ 2) + (z 0) ^ 3 := by ext z; ring
    rw [hexp]
    exact (((integrable_const 1).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 1).const_mul 3)).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 2).const_mul 3)).fun_add
      (integrable_pow_eval_zero_stdGaussian_fin1 3)
  have hint_sq : Integrable (fun z : E1 ↦ ((1 + z 0) ^ 3) ^ 2) (stdGaussian E1) := by
    have hexp : (fun z : E1 ↦ ((1 + z 0) ^ 3) ^ 2) =
        fun z ↦ (((((1 + 6 * (z 0) ^ 1) + 15 * (z 0) ^ 2) + 20 * (z 0) ^ 3) +
          15 * (z 0) ^ 4) + 6 * (z 0) ^ 5) + (z 0) ^ 6 := by ext z; ring
    rw [hexp]
    exact ((((((integrable_const 1).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 1).const_mul 6)).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 2).const_mul 15)).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 3).const_mul 20)).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 4).const_mul 15)).fun_add
      ((integrable_pow_eval_zero_stdGaussian_fin1 5).const_mul 6)).fun_add
      (integrable_pow_eval_zero_stdGaussian_fin1 6)
  have hφ_lp : MemLp φ 2 ν := by
    have hmeas_φ : Measurable φ :=
      (continuous_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_apply 0)))).pow 3 |>.measurable
    refine (memLp_two_iff_integrable_sq hmeas_φ.aestronglyMeasurable).mpr ?_
    change Integrable (fun b : Fin 1 → E1 ↦ ((1 + b 0 0) ^ 3) ^ 2) _
    rw [show ν = Measure.pi (fun _ : Fin 1 ↦ centeredGaussian (E := E1) 1) from
      iidGaussianBatchSpace_def 1 1]
    have h1 : Integrable (fun z : E1 ↦ ((1 + z 0) ^ 3) ^ 2) (centeredGaussian (E := E1) 1) := by
      rwa [hcg1]
    exact (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1
  have hφ_mean : ∫ b, φ b ∂ν = 4 :=
    (integral_batch1_stdGaussian_fin1 (fun z : E1 ↦ (1 + z 0) ^ 3)
      hint_z).trans integral_one_add_cube_stdGaussian_fin1
  have hvar := ProbabilityTheory.variance_nonneg φ ν
  rw [ProbabilityTheory.variance_eq_sub hφ_lp, hφ_mean] at hvar
  have hbiased_eq : (fun b : Fin 1 → E1 ↦ biasedAllenCahnLoss f g x () b) = φ ^ 2 := by
    ext b
    simp [biasedAllenCahnLoss_def, mcSmoothedValue_apply, f, g, x, φ, E1]
  have hle : 16 ≤ ∫ b, biasedAllenCahnLoss f g x () b ∂ν := by
    rw [hbiased_eq]; linarith
  have hrhs := mseDebiasedAllenCahnLoss_biased_witness.2.1
  exact ⟨hle, hrhs, by linarith⟩

end AllenCahn

/-! ### 3. Viscous Burgers Nonlinearity, Order-2 Discrepancy, and Bias Witnesses -/

section ViscousBurgers

private lemma vecSum_eq_inner_ones {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecSum v = ⟪WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), v⟫_ℝ := by
  rw [vecSum_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

private lemma vecSum_clm_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    innerSL ℝ (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) v = vecSum v :=
  (vecSum_eq_inner_ones v).symm

private lemma gradDeltaVanilla_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    gradDeltaVanilla σ g x (σ • z) = steinGradIntegrand σ g x z := by
  rw [gradDeltaVanilla_apply, steinGradIntegrand_apply, smul_smul]
  congr 1; field_simp [hσ]

private lemma integrable_vecSum_gradDeltaVanilla {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_poly : HasPolynomialGrowth g) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun δ₀ ↦ vecSum (gradDeltaVanilla σ g x δ₀)) (centeredGaussian σ) := by
  have hint_g : Integrable (gradDeltaVanilla σ g x) (centeredGaussian σ) := by
    rw [integrable_centeredGaussian_iff hσ.ne']
    simp_rw [gradDeltaVanilla_smul hσ.ne']
    exact hg_poly.integrable_steinGradIntegrand hg_meas σ x
  have hcomp := (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))).integrable_comp hint_g
  exact hcomp.congr (Eventually.of_forall fun _ ↦ vecSum_clm_apply _)

private lemma integral_vecSum_gradDeltaVanilla_eq {Θ : Type*} {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    ∫ δ₀, vecSum (gradDeltaVanilla σ (fun y ↦ f y θ) x δ₀) ∂(centeredGaussian σ) =
      vecSum (gradient (smoothedModel σ f θ) x) := by
  have hint_g : Integrable (gradDeltaVanilla σ (fun y ↦ f y θ) x) (centeredGaussian σ) := by
    rw [integrable_centeredGaussian_iff hσ.ne']
    simp_rw [gradDeltaVanilla_smul hσ.ne']
    exact hf_poly.integrable_steinGradIntegrand hf_meas σ x
  have hcomm := (innerSL ℝ (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))).integral_comp_comm hint_g
  simp_rw [vecSum_clm_apply] at hcomm
  rw [hcomm, integral_centeredGaussian_eq hσ.ne']
  simp_rw [gradDeltaVanilla_smul hσ.ne']
  rw [smoothedModel_def, gradient_gaussianSmooth hσ hf_meas hf_poly x]

private lemma fullDebiasedBurgersLoss_eq_orderN {Θ : Type*} {d K : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (δ : Fin 4 → Fin K → EuclideanSpace ℝ (Fin d)) :
    fullDebiasedBurgersLoss σ f g x θ (δ 0) (δ 1) (δ 2) (δ 3) =
      fullDebiasedOrderNLoss (n := 2)
        (fun m θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K,
          if m.1 = 0 then f (x + b i) θ'
          else vecSum (gradDeltaVanilla σ (fun y ↦ f y θ') x (b i)))
        (g x) θ (fun m ↦ δ ⟨m.1, by omega⟩) (fun m ↦ δ ⟨m.1 + 2, by omega⟩) := by
  rw [fullDebiasedBurgersLoss_def, fullDebiasedOrderNLoss_def, Fin.prod_univ_two,
    Fin.prod_univ_two]
  have hvs : ∀ b : Fin K → EuclideanSpace ℝ (Fin d),
      vecSum (mcGradVanilla σ f x θ b) =
        (K : ℝ)⁻¹ * ∑ i : Fin K, vecSum (gradDeltaVanilla σ (fun y ↦ f y θ) x (b i)) := fun b ↦ by
    rw [mcGradVanilla_def, ← vecSum_clm_apply, map_smul, map_sum, smul_eq_mul]
    simp_rw [vecSum_clm_apply]
  dsimp only [Fin.val_zero, Fin.val_one, zero_add, one_ne_zero, ↓reduceIte]
  rw [mcSmoothedValue_apply, mcSmoothedValue_apply, hvs (δ 1), hvs (δ 3)]
  rfl

/-- Unbiasedness of the four-group viscous Burgers loss `fullDebiasedBurgersLoss` for
`exactBurgersNonlinLoss`. -/
theorem integral_fullDebiasedBurgersLoss_eq {Θ : Type*} {d K : ℕ} (hK : 0 < K) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) :
    ∫ w, fullDebiasedBurgersLoss σ f g x θ (fun i ↦ δ 0 i w) (fun i ↦ δ 1 i w)
        (fun i ↦ δ 2 i w) (fun i ↦ δ 3 i w) ∂μ =
      exactBurgersNonlinLoss σ f g x θ := by
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin d) → Θ → ℝ := fun m δ₀ θ' ↦
    if m.1 = 0 then f (x + δ₀) θ' else vecSum (gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀)
  have hψ : ∀ m, Integrable (fun δ₀ ↦ ψ m δ₀ θ) (centeredGaussian σ) := fun m ↦ by
    fin_cases m
    · simpa [ψ] using integrable_add_centeredGaussian hf_meas hf_poly σ x
    · simpa [ψ] using integrable_vecSum_gradDeltaVanilla hσ hf_meas hf_poly x
  have h := multiGroup_mcKernel_unbiased (n := 2) hK hδ ψ (g x) θ hψ
  dsimp only at h
  have hex : exactOrderNLoss (fun m θ' ↦ ∫ δ₀, ψ m δ₀ θ' ∂(centeredGaussian σ)) (g x) θ =
      exactBurgersNonlinLoss σ f g x θ := by
    rw [exactOrderNLoss_def, Fin.prod_univ_two, exactBurgersNonlinLoss_def]
    simp only [ψ, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    rw [← smoothedModel_eq_integral_centeredGaussian,
      integral_vecSum_gradDeltaVanilla_eq hσ f x θ hf_meas hf_poly]
  have hlhs : ∀ w : Ω,
      fullDebiasedOrderNLoss (fun m θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ m (b i) θ') (g x) θ
        (fun m i ↦ δ ⟨m.1, by omega⟩ i w) (fun m i ↦ δ ⟨m.1 + 2, by omega⟩ i w) =
      fullDebiasedBurgersLoss σ f g x θ (fun i ↦ δ 0 i w) (fun i ↦ δ 1 i w)
        (fun i ↦ δ 2 i w) (fun i ↦ δ 3 i w) := fun w ↦
    (fullDebiasedBurgersLoss_eq_orderN σ f g x θ (fun r i ↦ δ r i w)).symm
  simp_rw [hlhs] at h
  exact h.trans hex

/-- Parameter Fréchet-derivative unbiasedness of the four-group viscous Burgers loss
`fullDebiasedBurgersLoss`. -/
theorem integral_fderiv_fullDebiasedBurgersLoss_eq {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {d K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin 4 → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hδ : IsMultiGroupIIDGaussian σ δ μ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hf_meas_vol : ∀ θ ∈ s, AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : ∀ θ ∈ s, HasPolynomialGrowth (fun y ↦ f y θ))
    (hf'_meas : AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (f (x + δ₀)) θ₀) (centeredGaussian σ))
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_bound : ∀ δ₀, ∀ θ ∈ s, ‖fderiv ℝ (f (x + δ₀)) θ‖ ≤ bound δ₀)
    (hbound_int : Integrable bound (centeredGaussian σ))
    (hbound_grad_int : Integrable (fun δ₀ ↦ (σ ^ 2)⁻¹ * |vecSum δ₀| * bound δ₀)
      (centeredGaussian σ))
    (hf_diff : ∀ δ₀, ∀ θ ∈ s, DifferentiableAt ℝ (f (x + δ₀)) θ) :
    ∫ w, fderiv ℝ (fun θ ↦ fullDebiasedBurgersLoss σ f g x θ (fun i ↦ δ 0 i w)
        (fun i ↦ δ 1 i w) (fun i ↦ δ 2 i w) (fun i ↦ δ 3 i w)) θ₀ ∂μ =
      fderiv ℝ (exactBurgersNonlinLoss σ f g x) θ₀ := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin d) → Θ → ℝ := fun m δ₀ θ' ↦
    if m.1 = 0 then f (x + δ₀) θ' else vecSum (gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀)
  have hψ1_eq : ∀ δ₀ θ', vecSum (gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀) =
      ((σ ^ 2)⁻¹ * vecSum δ₀) * f (x + δ₀) θ' := fun δ₀ θ' ↦ by
    rw [gradDeltaVanilla_apply, ← vecSum_clm_apply, map_smul, vecSum_clm_apply, smul_eq_mul]; ring
  have hψ1_fd : ∀ δ₀, ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ vecSum (gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀))
        (((σ ^ 2)⁻¹ * vecSum δ₀) • fderiv ℝ (f (x + δ₀)) θ) θ := fun δ₀ θ hθ ↦ by
    have heq : (fun θ' ↦ vecSum (gradDeltaVanilla σ (fun y ↦ f y θ') x δ₀)) =
        fun θ' ↦ ((σ ^ 2)⁻¹ * vecSum δ₀) * f (x + δ₀) θ' := funext fun θ' ↦ hψ1_eq δ₀ θ'
    rw [heq]; exact (hf_diff δ₀ θ hθ).hasFDerivAt.const_mul _
  let bnd : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun m δ₀ ↦
    if m.1 = 0 then bound δ₀ else (σ ^ 2)⁻¹ * |vecSum δ₀| * bound δ₀
  have hψ_meas : ∀ m, ∀ θ ∈ s,
      AEStronglyMeasurable (fun δ₀ ↦ ψ m δ₀ θ) (centeredGaussian σ) := fun m θ hθ ↦ by
    fin_cases m
    · simpa [ψ] using (integrable_add_centeredGaussian (hf_meas_vol θ hθ) (hf_poly θ hθ) σ
        x).aestronglyMeasurable
    · simpa [ψ] using (integrable_vecSum_gradDeltaVanilla hσ (hf_meas_vol θ hθ) (hf_poly θ hθ)
        x).aestronglyMeasurable
  have hψ_int : ∀ m, Integrable (fun δ₀ ↦ ψ m δ₀ θ₀) (centeredGaussian σ) := fun m ↦ by
    fin_cases m
    · simpa [ψ] using integrable_add_centeredGaussian (hf_meas_vol θ₀ hθ₀) (hf_poly θ₀ hθ₀) σ x
    · simpa [ψ] using integrable_vecSum_gradDeltaVanilla hσ (hf_meas_vol θ₀ hθ₀) (hf_poly θ₀ hθ₀) x
  have hψ'_meas : ∀ m, AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ m δ₀) θ₀)
      (centeredGaussian σ) := fun m ↦ by
    fin_cases m
    · simpa [ψ] using hf'_meas
    · change AEStronglyMeasurable (fun δ₀ ↦ fderiv ℝ (ψ 1 δ₀) θ₀) (centeredGaussian σ)
      have hfeq : (fun δ₀ ↦ fderiv ℝ (ψ 1 δ₀) θ₀) =
          fun δ₀ ↦ ((σ ^ 2)⁻¹ * vecSum δ₀) • fderiv ℝ (f (x + δ₀)) θ₀ :=
        funext fun δ₀ ↦ (hψ1_fd δ₀ θ₀ hθ₀).fderiv
      rw [hfeq]
      have hsc : Continuous (fun δ₀ : EuclideanSpace ℝ (Fin d) ↦ (σ ^ 2)⁻¹ * vecSum δ₀) := by
        simp_rw [← vecSum_clm_apply]
        fun_prop
      exact hsc.aestronglyMeasurable.smul hf'_meas
  have h_bnd : ∀ m δ₀, ∀ θ ∈ s, ‖fderiv ℝ (ψ m δ₀) θ‖ ≤ bnd m δ₀ := fun m δ₀ θ hθ ↦ by
    fin_cases m
    · simpa [ψ, bnd] using h_bound δ₀ θ hθ
    · change ‖fderiv ℝ (ψ 1 δ₀) θ‖ ≤ bnd 1 δ₀
      simp only [ψ, bnd, Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [(hψ1_fd δ₀ θ hθ).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
      exact mul_le_mul_of_nonneg_left (h_bound δ₀ θ hθ) (by positivity)
  have h_bnd_int : ∀ m, Integrable (bnd m) (centeredGaussian σ) := fun m ↦ by
    fin_cases m
    · simpa [bnd] using hbound_int
    · simpa [bnd] using hbound_grad_int
  have h_diff : ∀ m δ₀, ∀ θ ∈ s, DifferentiableAt ℝ (ψ m δ₀) θ := fun m δ₀ θ hθ ↦ by
    fin_cases m
    · simpa [ψ] using hf_diff δ₀ θ hθ
    · exact (hψ1_fd δ₀ θ hθ).differentiableAt
  have h := (multiGroup_mcKernel_fderiv_unbiased (n := 2) hK hδ ψ (g x) hs hψ_meas hψ_int
    hψ'_meas h_bnd h_bnd_int h_diff).2
  dsimp only at h
  have hev : exactOrderNLoss (fun m θ' ↦ ∫ δ₀, ψ m δ₀ θ' ∂(centeredGaussian σ)) (g x) =ᶠ[𝓝 θ₀]
      exactBurgersNonlinLoss σ f g x := by
    filter_upwards [hs] with θ hθ
    rw [exactOrderNLoss_def, Fin.prod_univ_two, exactBurgersNonlinLoss_def]
    simp only [ψ, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    rw [← smoothedModel_eq_integral_centeredGaussian,
      integral_vecSum_gradDeltaVanilla_eq hσ f x θ (hf_meas_vol θ hθ) (hf_poly θ hθ)]
  have hlhs : ∀ w : Ω,
      (fun θ ↦ fullDebiasedOrderNLoss (fun m θ' b ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, ψ m (b i) θ')
        (g x) θ (fun m i ↦ δ ⟨m.1, by omega⟩ i w) (fun m i ↦ δ ⟨m.1 + 2, by omega⟩ i w)) =
      fun θ ↦ fullDebiasedBurgersLoss σ f g x θ (fun i ↦ δ 0 i w) (fun i ↦ δ 1 i w)
        (fun i ↦ δ 2 i w) (fun i ↦ δ 3 i w) := fun w ↦
    funext fun θ ↦ (fullDebiasedBurgersLoss_eq_orderN σ f g x θ (fun r i ↦ δ r i w)).symm
  simp_rw [hlhs] at h
  exact h.trans hev.fderiv_eq

/-- The viscous Burgers nonlinear functional $B(u)(x) = u(x)\sum_{i=1}^d \partial_{x_i} u(x)$ is
homogeneous of degree $2$ under scalar rescaling $u \mapsto c \cdot u$. -/
theorem burgersNonlin_homog_two {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    (c • u) x * vecSum (gradient (c • u) x) = c ^ 2 * (u x * vecSum (gradient u x)) := by
  have hgrad : gradient (c • u) x = c • gradient u x := by
    have hfd : HasFDerivAt (c • u) (c • fderiv ℝ u x) x := hu.hasFDerivAt.const_smul c
    have hg : HasGradientAt (c • u) (c • gradient u x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext v
      simp [← inner_gradient_left]
    exact hg.gradient
  rw [Pi.smul_apply, smul_eq_mul, hgrad, ← vecSum_clm_apply, map_smul, vecSum_clm_apply,
    smul_eq_mul]
  ring

/-- Counterexample refuting degree-$3$ scaling for the viscous Burgers nonlinearity whenever
$u(x)\sum_{i=1}^d \partial_{x_i} u(x) \neq 0$ (addressing the "order three" discrepancy in the
viscous Burgers appendix), together with an explicit smooth witness on $\mathbb{R}^1$. -/
theorem burgersNonlin_not_homog_three_erratum :
    (∀ {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ u x → u x * vecSum (gradient u x) ≠ 0 →
      ((2 : ℝ) • u) x * vecSum (gradient ((2 : ℝ) • u) x) ≠
        (2 : ℝ) ^ 3 * (u x * vecSum (gradient u x))) ∧
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    u x * vecSum (gradient u x) = 1 ∧
      ((2 : ℝ) • u) x * vecSum (gradient ((2 : ℝ) • u) x) = 4 ∧
      ((2 : ℝ) • u) x * vecSum (gradient ((2 : ℝ) • u) x) ≠
        (2 : ℝ) ^ 3 * (u x * vecSum (gradient u x)) := by
  have href : ∀ {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ u x → u x * vecSum (gradient u x) ≠ 0 →
      ((2 : ℝ) • u) x * vecSum (gradient ((2 : ℝ) • u) x) ≠
        (2 : ℝ) ^ 3 * (u x * vecSum (gradient u x)) := by
    intro d u x hu hne heq
    rw [burgersNonlin_homog_two u x hu 2] at heq
    exact hne (by linarith)
  refine ⟨href, ?_⟩
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu_eq : u = fun y ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), y⟫_ℝ := by
    ext y; simp [u, EuclideanSpace.inner_single_left]
  have hu_grad : HasGradientAt u (EuclideanSpace.single (0 : Fin 1) 1) x := by
    rw [hu_eq, hasGradientAt_iff_hasFDerivAt]
    refine (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hval : u x * vecSum (gradient u x) = 1 := by
    rw [hu_grad.gradient]; simp [u, x, vecSum_apply]
  have h2 : ((2 : ℝ) • u) x * vecSum (gradient ((2 : ℝ) • u) x) = 4 := by
    rw [burgersNonlin_homog_two u x hu_grad.differentiableAt 2, hval]; norm_num
  exact ⟨hval, h2, by rw [hval, h2]; norm_num⟩

/-- Single-group plug-in Burgers nonlinear product
$\widehat{u}(\delta)\mathrm{sum}(\widehat{\nabla u}(\delta))$ and two-group MSE-debiased Burgers
loss `mseDebiasedBurgersLoss` are strictly biased: on $f(y) = y_0$ at $x = (1)$, $g = 0$,
$\sigma = 1$, $K = 1$, $\mathbb{E}[\widehat{u}(\delta)\mathrm{sum}(\widehat{\nabla u}(\delta))] =
2 \neq 1$, giving $\mathbb{E}[L_r^{(1)}] = 4 \neq 1 = L_r$. -/
theorem mseDebiasedBurgersLoss_biased_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → Unit → ℝ := fun y _ ↦ y 0
    let x : E1 := EuclideanSpace.single 0 1
    let g : E1 → ℝ := fun _ ↦ 0
    let μ := multiGroupGaussianSpace (E := E1) 2 1 1
    (∫ z : E1, (1 + z 0) * (z 0 * (1 + z 0)) ∂(stdGaussian E1) = 2) ∧
      ∫ w, mseDebiasedBurgersLoss 1 f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ = 4 ∧
      exactBurgersNonlinLoss 1 f g x () = 1 ∧
      ∫ w, mseDebiasedBurgersLoss 1 f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ ≠
        exactBurgersNonlinLoss 1 f g x () := by
  intro E1 f x g μ
  have hexp_1 : (fun z : E1 ↦ (1 + z 0) * (z 0 * (1 + z 0))) =
      fun z ↦ ((z 0) ^ 1 + 2 * (z 0) ^ 2) + (z 0) ^ 3 := by ext z; ring
  have h1 := integrable_pow_eval_zero_stdGaussian_fin1 1
  have h2 := integrable_pow_eval_zero_stdGaussian_fin1 2
  have h3 := integrable_pow_eval_zero_stdGaussian_fin1 3
  have ha12 : Integrable (fun z : E1 ↦ (z 0) ^ 1 + 2 * (z 0) ^ 2) (stdGaussian E1) :=
    h1.fun_add (h2.const_mul 2)
  have hint_z : Integrable (fun z : E1 ↦ (1 + z 0) * (z 0 * (1 + z 0))) (stdGaussian E1) := by
    rw [hexp_1]; exact ha12.fun_add h3
  have hmean_z : ∫ z : E1, (1 + z 0) * (z 0 * (1 + z 0)) ∂(stdGaussian E1) = 2 := by
    rw [hexp_1, integral_add ha12 h3, integral_add h1 (h2.const_mul 2),
      integral_const_mul, integral_pow_eval_zero_stdGaussian_fin1 1,
      integral_pow_eval_zero_stdGaussian_fin1 2, integral_pow_eval_zero_stdGaussian_fin1 3]
    have hm1 : ∫ t : ℝ, t ^ 1 ∂(gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
    have hm2 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have hm3 : ∫ t : ℝ, t ^ 3 ∂(gaussianReal 0 1) = 0 := by
      simpa [centralMoment] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    rw [hm1, hm2, hm3]; norm_num
  have hδ := isMultiGroupIIDGaussian_eval (E := E1) 2 1 1
  have hgrp := isMultiGroupIIDGaussian_iIndepFun_batch hδ
  have hind : (fun w (i : Fin 1) ↦ w (0, i)) ⟂ᵢ[μ] (fun w (i : Fin 1) ↦ w (1, i)) :=
    hgrp.indepFun (by decide)
  have haem0 := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ 0)
  have haem1 := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ 1)
  have hmap0 := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ 0)
  have hmap1 := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ 1)
  let φ : (Fin 1 → E1) → ℝ := fun b ↦ (1 + b 0 0) * (b 0 0 * (1 + b 0 0))
  have hcg1 : centeredGaussian (E := E1) 1 = stdGaussian E1 := by rw [centeredGaussian_def]; simp
  have hφ_int : Integrable φ (iidGaussianBatchSpace 1 1) := by
    rw [iidGaussianBatchSpace_def]
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ centeredGaussian (E := E1) 1) 0
    have hz : Integrable (fun z : E1 ↦ (1 + z 0) * (z 0 * (1 + z 0)))
        (centeredGaussian (E := E1) 1) := by rwa [hcg1]
    exact (hmp.integrable_comp hz.aestronglyMeasurable).mpr hz
  have hφ_mean : ∀ r : Fin 2, ∫ w, φ (fun i ↦ w (r, i)) ∂μ = 2 := fun r ↦ by
    have hmr := isIIDGaussianBatch_map_eq (isMultiGroupIIDGaussian_batch hδ r)
    have haer := isIIDGaussianBatch_aemeasurable_vec (isMultiGroupIIDGaussian_batch hδ r)
    have hae_φ : AEStronglyMeasurable φ (μ.map (fun w i ↦ w (r, i))) := by
      rw [hmr]; exact hφ_int.aestronglyMeasurable
    rw [← integral_map haer hae_φ, hmr]
    exact (integral_batch1_stdGaussian_fin1 (fun z : E1 ↦ (1 + z 0) * (z 0 * (1 + z 0)))
      hint_z).trans hmean_z
  have hsm := (indepFun_integral_comp_smul hind haem0 haem1
    (hmap0.symm ▸ hφ_int) (hmap1.symm ▸ hφ_int)).2
  have hlhs_eq : (fun w : Fin 2 × Fin 1 → E1 ↦
        mseDebiasedBurgersLoss 1 f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i))) =
      fun w ↦ φ (fun i ↦ w (0, i)) • φ (fun i ↦ w (1, i)) := by
    ext w
    simp [mseDebiasedBurgersLoss_def, mcSmoothedValue_apply, mcGradVanilla_def,
      gradDeltaVanilla_apply, vecSum_apply, f, g, x, φ, mul_comm]
  have hlhs : ∫ w, mseDebiasedBurgersLoss 1 f g x () (fun i ↦ w (0, i)) (fun i ↦ w (1, i)) ∂μ =
      4 := by
    rw [hlhs_eq, hsm, hφ_mean 0, hφ_mean 1]; norm_num
  have hrhs : exactBurgersNonlinLoss 1 f g x () = 1 := by
    have hsm_fn : smoothedModel 1 f () = fun y : E1 ↦ y 0 := by
      ext y
      have hlin : (fun z : E1 ↦ f z ()) =
          fun z ↦ 0 + ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), z⟫_ℝ := by
        ext z; simp [f, E1, EuclideanSpace.inner_single_left]
      rw [smoothedModel_apply, hlin, gaussianSmooth_const_add_inner]
      simp [E1, EuclideanSpace.inner_single_left]
    have hgrad : gradient (smoothedModel 1 f ()) x = EuclideanSpace.single (0 : Fin 1) 1 := by
      rw [hsm_fn]
      have hg : HasGradientAt (fun y : E1 ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), y⟫_ℝ)
          (EuclideanSpace.single (0 : Fin 1) 1) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.congr_fderiv ?_
        ext v; simp [E1, InnerProductSpace.toDual_apply_apply]
      have heq : (fun y : E1 ↦ y 0) =
          fun y ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), y⟫_ℝ := by
        ext y; simp [E1, EuclideanSpace.inner_single_left]
      rw [heq]; exact hg.gradient
    rw [exactBurgersNonlinLoss_def, hgrad, hsm_fn]
    simp [x, g, vecSum_apply]
  exact ⟨hmean_z, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Single-group plug-in viscous Burgers loss `biasedBurgersLoss` is strictly biased even on the
constant model $f \equiv 1$ at $x = 0$, $g = 0$, $\sigma = 1$, $K = 1$: its expectation equals
$1$, whereas `exactBurgersNonlinLoss` vanishes. -/
theorem biasedBurgersLoss_biased_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let f : E1 → Unit → ℝ := fun _ _ ↦ 1
    let x : E1 := 0
    let g : E1 → ℝ := fun _ ↦ 0
    let ν := iidGaussianBatchSpace (E := E1) 1 1
    ∫ b, biasedBurgersLoss 1 f g x () b ∂ν = 1 ∧
      exactBurgersNonlinLoss 1 f g x () = 0 ∧
      ∫ b, biasedBurgersLoss 1 f g x () b ∂ν ≠ exactBurgersNonlinLoss 1 f g x () := by
  intro E1 f x g ν
  have hlhs_eq : (fun b : Fin 1 → E1 ↦ biasedBurgersLoss 1 f g x () b) =
      fun b ↦ (b 0 0) ^ 2 := by
    ext b
    simp [biasedBurgersLoss_def, mcSmoothedValue_apply, mcGradVanilla_def, gradDeltaVanilla_apply,
      vecSum_apply, f, g, x]
  have hlhs : ∫ b, biasedBurgersLoss 1 f g x () b ∂ν = 1 := by
    rw [hlhs_eq, integral_batch1_stdGaussian_fin1 (fun z : E1 ↦ (z 0) ^ 2)
      (integrable_pow_eval_zero_stdGaussian_fin1 2),
      integral_pow_eval_zero_stdGaussian_fin1 2]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hrhs : exactBurgersNonlinLoss 1 f g x () = 0 := by
    have hsm : smoothedModel 1 f () = fun _ : E1 ↦ 1 := by
      ext y; rw [smoothedModel_apply]; exact Optimization.gaussianSmooth_const 1 1 y
    have hgrad : gradient (fun _ : E1 ↦ (1 : ℝ)) x = 0 := by
      rw [gradient, fderiv_const_apply, map_zero]
    rw [exactBurgersNonlinLoss_def, hsm, hgrad]
    simp [g, vecSum_apply]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end ViscousBurgers

end Papers.arxiv_2311_15283
