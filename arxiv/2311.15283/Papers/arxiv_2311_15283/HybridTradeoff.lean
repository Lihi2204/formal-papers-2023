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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import Papers.arxiv_2311_15283.Debiasing
public import Papers.arxiv_2311_15283.RandomizedSmoothing

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Process.Filtration
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Bias-Variance Trade-Off, Dimensional Variance Scaling, and Hybrid Two-Stage SGD

Formalization of Subsection 4.4 (*Bias-Variance Trade-off and the Hybrid Method*) of Zheyuan Hu,
Zhouhao Yang, Yezhen Wang, George Em Karniadakis, and Kenji Kawaguchi, *Bias-Variance Trade-Off
in Physics-Informed Neural Networks with Randomized Smoothing for High-Dimensional PDEs*,
`arXiv:2311.15283` (`main.tex`, lines 284–299), verified under
standard Lean axioms.

## Main declarations

- **Sample-group complexity & independent-product variance**:
  `nonlinDebiasGroups`, `variance_prod_indep`, `variance_debiasedBoundaryLoss_eq`.
- **Equal-budget bias-variance trade-off & dimensional variance scaling**:
  `variance_biasedBoundaryLoss_affine`,
  `variance_debiasedBoundaryLoss_sub_biasedBoundaryLoss_equalBudget`,
  `variance_deriv_debiasedBoundaryLoss_sub_biased_equalBudget`,
  `variance_dim_sq_equalBudget`, `integral_norm_sq_mcGradVanilla_const`.
- **Hybrid two-stage SGD (`hybridSgdIter`) & convergence guarantees**:
  `shiftedFiltration`, `isMartingaleDifference_shift`, `hybridSgdIter`,
  `hybridSgdIter_add_eq_robbinsMonroIter`, `hybridSgdIter_ae_tendsto_of_stronglyMonotone`,
  `hybridSgdIter_l2_rate_harmonic`, `sum_mul_integral_norm_grad_sq_le_of_hybridSgd`,
  `biased_plateau_vs_hybrid_debiased_witness`.

## Source correspondence

- `main.tex`: Subsection 4.4 (lines 284–299).

## Formalization Notes

None in Subsection 4.4.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_15283

/-! ### 1. Sample-Group Complexity and Bias-Variance Trade-Off -/

section BiasVariance

/-- Number of independent Gaussian sample groups required for full debiasing (`unbiased2`) of a
PDE with polynomial nonlinearity order `n`: `2` groups for MSE debiasing times `n` groups to
decouple the `n`-fold nonlinear product (linear: `2`, HJB / Burgers: `4`, Allen-Cahn: `6`). -/
def nonlinDebiasGroups (n : ℕ) : ℕ := 2 * n

@[simp] theorem nonlinDebiasGroups_def (n : ℕ) : nonlinDebiasGroups n = 2 * n := by rfl

theorem nonlinDebiasGroups_one : nonlinDebiasGroups 1 = 2 := by rfl

theorem nonlinDebiasGroups_two : nonlinDebiasGroups 2 = 4 := by rfl

theorem nonlinDebiasGroups_three : nonlinDebiasGroups 3 = 6 := by rfl

/-- Exact variance of a product of two independent $L^2$ real random variables:
$\mathrm{Var}(X Y) = \mathrm{Var}(X)\,\mathrm{Var}(Y) + \mathbb{E}[X]^2 \mathrm{Var}(Y) +
\mathbb{E}[Y]^2 \mathrm{Var}(X)$. -/
theorem variance_prod_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hind : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ProbabilityTheory.variance (fun ω ↦ X ω * Y ω) μ =
      ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ +
        (∫ ω, X ω ∂μ) ^ 2 * ProbabilityTheory.variance Y μ +
        (∫ ω, Y ω ∂μ) ^ 2 * ProbabilityTheory.variance X μ := by
  have hX_meas : AEMeasurable X μ := hX.aestronglyMeasurable.aemeasurable
  have hY_meas : AEMeasurable Y μ := hY.aestronglyMeasurable.aemeasurable
  have hXY_mean : ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) :=
    hind.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable
  have hsq_ind : (fun ω ↦ (X ω) ^ 2) ⟂ᵢ[μ] (fun ω ↦ (Y ω) ^ 2) :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hXsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := hX.integrable_sq
  have hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ := hY.integrable_sq
  have hXYsq_eq : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ (X ω) ^ 2 * (Y ω) ^ 2 := by
    ext ω; ring
  have hXY_lp : MemLp (fun ω ↦ X ω * Y ω) 2 μ := by
    refine (memLp_two_iff_integrable_sq (f := fun ω ↦ X ω * Y ω)
      (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)).mpr ?_
    rw [hXYsq_eq]
    exact hsq_ind.integrable_mul hXsq_int hYsq_int
  have hXYsq_int : ∫ ω, (X ω * Y ω) ^ 2 ∂μ =
      (∫ ω, (X ω) ^ 2 ∂μ) * (∫ ω, (Y ω) ^ 2 ∂μ) := by
    rw [hXYsq_eq]
    exact hsq_ind.integral_fun_mul_eq_mul_integral hXsq_int.aestronglyMeasurable
      hYsq_int.aestronglyMeasurable
  have hvarX := ProbabilityTheory.variance_eq_sub hX
  have hvarY := ProbabilityTheory.variance_eq_sub hY
  have hvarXY := ProbabilityTheory.variance_eq_sub hXY_lp
  have hX2 : ∫ ω, (X ω) ^ 2 ∂μ = ProbabilityTheory.variance X μ + (∫ ω, X ω ∂μ) ^ 2 := by
    change μ[X ^ 2] = _; linarith
  have hY2 : ∫ ω, (Y ω) ^ 2 ∂μ = ProbabilityTheory.variance Y μ + (∫ ω, Y ω ∂μ) ^ 2 := by
    change μ[Y ^ 2] = _; linarith
  have hXY2 : ProbabilityTheory.variance (fun ω ↦ X ω * Y ω) μ =
      (∫ ω, (X ω * Y ω) ^ 2 ∂μ) - (∫ ω, X ω * Y ω ∂μ) ^ 2 := hvarXY
  rw [hXY2, hXYsq_int, hXY_mean, hX2, hY2]
  ring

section GaussianVariance

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private lemma isIIDGaussianBatch_aemeasurable_vec_ht {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    AEMeasurable (fun ω (i : Fin K) ↦ δ i ω) μ :=
  AEMeasurable.of_eval fun i ↦ ((isIIDGaussianBatch_iff σ δ μ).mp hδ |>.2 i).1

omit [BorelSpace E] in
private lemma isIIDGaussianBatch_map_eq_ht {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) :
    Measure.map (fun ω (i : Fin K) ↦ δ i ω) μ = iidGaussianBatchSpace K σ := by
  rw [isIIDGaussianBatch_iff] at hδ
  rw [hδ.1.map_fun_eq_pi_map (fun i ↦ (hδ.2 i).1), iidGaussianBatchSpace_def]
  exact congrArg Measure.pi (funext fun i ↦ (hδ.2 i).2)

omit [BorelSpace E] in
private lemma isMultiGroupIIDGaussian_batch_ht {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin m → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (g : Fin m) : IsIIDGaussianBatch σ (δ g) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have hp : iIndepFun (fun i ↦ Function.uncurry δ (g, i)) μ :=
    hδ'.1.precomp (fun _ _ hij ↦ (Prod.ext_iff.mp hij).2)
  exact (isIIDGaussianBatch_iff _ _ _).mpr ⟨hp, fun i ↦ hδ'.2 g i⟩

private lemma isMultiGroupIIDGaussian_iIndepFun_batch_ht {m K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ}
    {δ : Fin m → Fin K → Ω → E} (hδ : IsMultiGroupIIDGaussian σ δ μ) :
    iIndepFun (fun (g : Fin m) ω (i : Fin K) ↦ δ g i ω) μ := by
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have haem : ∀ g : Fin m, AEMeasurable (fun ω (i : Fin K) ↦ δ g i ω) μ :=
    fun g ↦ isIIDGaussianBatch_aemeasurable_vec_ht (isMultiGroupIIDGaussian_batch_ht hδ g)
  have hunc_aem : AEMeasurable (fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) μ :=
    AEMeasurable.of_eval fun p ↦ (hδ'.2 p.1 p.2).1
  have hunc_map : Measure.map (fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) μ =
      Measure.pi (fun _ : Fin m × Fin K ↦ centeredGaussian (E := E) σ) :=
    (hδ'.1.map_fun_eq_pi_map (fun p : Fin m × Fin K ↦ (hδ'.2 p.1 p.2).1)).trans
      (congrArg Measure.pi (funext fun p : Fin m × Fin K ↦ (hδ'.2 p.1 p.2).2))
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
    have hcomp : Function.curry ∘ (fun ω (p : Fin m × Fin K) ↦ δ p.1 p.2 ω) =
        fun ω (g : Fin m) (i : Fin K) ↦ δ g i ω := rfl
    rw [← hcomp, ← hmc.aemeasurable.map_map_of_aemeasurable hunc_aem, hunc_map, ← hπ_unc,
      Measure.map_map hmc hmu]
    have hid : Function.curry ∘ (Function.uncurry : (Fin m → Fin K → E) → Fin m × Fin K → E) =
        id := rfl
    rw [hid, Measure.map_id]
  rw [iIndepFun_iff_map_fun_eq_pi_map haem, hmap]
  exact congrArg Measure.pi (funext fun g ↦
    (isIIDGaussianBatch_map_eq_ht (isMultiGroupIIDGaussian_batch_ht hδ g)).symm)

omit [BorelSpace E] in
private lemma memLp_mcSmoothedValue_ht {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ)
    (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    MemLp (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω)) 2 μ := by
  rw [isIIDGaussianBatch_iff] at hδ
  have hfi : ∀ i : Fin K, MemLp (fun ω ↦ f (x + δ i ω) θ) 2 μ := fun i ↦ by
    have h1 : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (Measure.map (δ i) μ) := by
      rwa [(hδ.2 i).2]
    exact MemLp.comp_of_map h1 (hδ.2 i).1
  have hsum : MemLp (fun ω ↦ ∑ i : Fin K, f (x + δ i ω) θ) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hfi i
  simpa [mcSmoothedValue_apply] using hsum.const_mul (K : ℝ)⁻¹

/-- Exact variance of the two-group MSE-debiased boundary loss `debiasedBoundaryLoss`:
if $m = u_\theta(x) - g(x)$ and $v = \mathrm{Var}_{\delta_0}(f(x + \delta_0; \theta))$, then
$\mathrm{Var}(L_b^{(1)}(\theta; \delta^{(0)}, \delta^{(1)})) = (v / K)^2 + 2 m^2 (v / K)$. -/
theorem variance_debiasedBoundaryLoss_eq {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin 2 → Fin K → Ω → E}
    (hδ : IsMultiGroupIIDGaussian σ δ μ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (hf : MemLp (fun δ₀ ↦ f (x + δ₀) θ) 2 (centeredGaussian σ)) :
    let v := ProbabilityTheory.variance (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ)
    ProbabilityTheory.variance
        (fun ω ↦ debiasedBoundaryLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) μ =
      (v / K) ^ 2 + 2 * (smoothedModel σ f θ x - g x) ^ 2 * (v / K) := by
  intro v
  have hb0 := isMultiGroupIIDGaussian_batch_ht hδ 0
  have hb1 := isMultiGroupIIDGaussian_batch_ht hδ 1
  have hind_batch : (fun ω i ↦ δ 0 i ω) ⟂ᵢ[μ] (fun ω i ↦ δ 1 i ω) :=
    (isMultiGroupIIDGaussian_iIndepFun_batch_ht hδ).indepFun (by decide)
  let h_mk := hf.aestronglyMeasurable.mk (fun δ₀ ↦ f (x + δ₀) θ)
  have hmk_meas : Measurable h_mk := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let φ_mk : (Fin K → E) → ℝ := fun b ↦ (K : ℝ)⁻¹ * (∑ i : Fin K, h_mk (b i)) - g x
  have hφ_meas : Measurable φ_mk :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ
      fun i _ ↦ hmk_meas.comp (measurable_pi_apply i))).sub measurable_const
  have hind_mk : (fun ω ↦ φ_mk (fun i ↦ δ 0 i ω)) ⟂ᵢ[μ] (fun ω ↦ φ_mk (fun i ↦ δ 1 i ω)) :=
    hind_batch.comp hφ_meas hφ_meas
  have hδ' := (isMultiGroupIIDGaussian_iff σ δ μ).mp hδ
  have hae_grp : ∀ grp : Fin 2, (fun ω ↦ φ_mk (fun i ↦ δ grp i ω)) =ᵐ[μ]
      fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ grp i ω) - g x := fun grp ↦ by
    have hall : ∀ i : Fin K, (fun ω ↦ h_mk (δ grp i ω)) =ᵐ[μ]
        fun ω ↦ f (x + δ grp i ω) θ := fun i ↦ by
      have hm : h_mk =ᵐ[Measure.map (δ grp i) μ] fun δ₀ ↦ f (x + δ₀) θ := by
        rw [(hδ'.2 grp i).2]; exact hf.aestronglyMeasurable.ae_eq_mk.symm
      exact ae_of_ae_map (hδ'.2 grp i).1 hm
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    simp [φ_mk, mcSmoothedValue_apply, hω]
  have hind := hind_mk.congr (hae_grp 0) (hae_grp 1)
  have hlp0 := (memLp_mcSmoothedValue_ht hb0 f x θ hf).sub (memLp_const (g x))
  have hlp1 := (memLp_mcSmoothedValue_ht hb1 f x θ hf).sub (memLp_const (g x))
  have hf_int : Integrable (fun δ₀ ↦ f (x + δ₀) θ) (centeredGaussian σ) :=
    hf.integrable one_le_two
  have hm0 : ∫ ω, (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) ∂μ =
      smoothedModel σ f θ x - g x := by
    rw [integral_sub ((memLp_mcSmoothedValue_ht hb0 f x θ hf).integrable one_le_two)
      (integrable_const (g x)), integral_const,
      integral_mcSmoothedValue_of_integrable hK hb0 f x θ hf_int]
    simp
  have hm1 : ∫ ω, (mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) ∂μ =
      smoothedModel σ f θ x - g x := by
    rw [integral_sub ((memLp_mcSmoothedValue_ht hb1 f x θ hf).integrable one_le_two)
      (integrable_const (g x)), integral_const,
      integral_mcSmoothedValue_of_integrable hK hb1 f x θ hf_int]
    simp
  have hv0 : ProbabilityTheory.variance
      (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) μ = v / K := by
    rw [ProbabilityTheory.variance_sub_const
      (memLp_mcSmoothedValue_ht hb0 f x θ hf).aestronglyMeasurable,
      variance_mcSmoothedValue_of_memLp hK hb0 f x θ hf, inv_mul_eq_div]
  have hv1 : ProbabilityTheory.variance
      (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) μ = v / K := by
    rw [ProbabilityTheory.variance_sub_const
      (memLp_mcSmoothedValue_ht hb1 f x θ hf).aestronglyMeasurable,
      variance_mcSmoothedValue_of_memLp hK hb1 f x θ hf, inv_mul_eq_div]
  have hdef : (fun ω ↦ debiasedBoundaryLoss f g x θ (fun i ↦ δ 0 i ω) (fun i ↦ δ 1 i ω)) =
      fun ω ↦ (mcSmoothedValue f x θ (fun i ↦ δ 0 i ω) - g x) *
        (mcSmoothedValue f x θ (fun i ↦ δ 1 i ω) - g x) := by
    ext ω; rw [debiasedBoundaryLoss_apply, mul_comm]
  rw [hdef, variance_prod_indep hind hlp0 hlp1, hm0, hm1, hv0, hv1]
  ring

private lemma variance_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.variance (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) =
      2 * (v : ℝ) ^ 2 + 4 * m ^ 2 * (v : ℝ) := by
  have hmem4 : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal m v) :=
    (memLp_id_gaussianReal (4 : ℝ≥0))
  have hmem2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal m v) := by
    refine (memLp_two_iff_integrable_sq (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable).mpr ?_
    have h4 : Integrable (fun x : ℝ ↦ ‖x‖ ^ (4 : ℕ)) (gaussianReal m v) := by
      simpa using hmem4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h4.mono' ((measurable_id.pow_const 2).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have : (x ^ 2) ^ 2 = |x| ^ 4 := by
      calc (x ^ 2) ^ 2 = (|x| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |x| ^ 4 := by ring
    exact le_of_eq this
  have hint_sub : ∀ k : ℕ, k ≤ 4 → Integrable (fun x : ℝ ↦ (x - m) ^ k) (gaussianReal m v) := by
    intro k hk
    have hmk : MemLp (fun x : ℝ ↦ x - m) k (gaussianReal m v) :=
      (memLp_id_gaussianReal (k : ℝ≥0)).sub (memLp_const m)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have := hmk.integrable_norm_rpow (by positivity) (by simp)
      refine this.mono' ((measurable_id.sub measurable_const).pow_const k).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp [Real.norm_eq_abs]
  have he4 : ∫ x, (x - m) ^ 4 ∂gaussianReal m v = 3 * (v : ℝ) ^ 2 :=
    TauCeti.Probability.integral_sub_pow_four_gaussianReal m v
  have he3 : ∫ x, (x - m) ^ 3 ∂gaussianReal m v = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1
    simpa [ProbabilityTheory.centralMoment, integral_id_gaussianReal] using h
  have he2 : ∫ x, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1
    simpa using h
  have he1 : ∫ x, (x - m) ∂gaussianReal m v = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 0
    simpa [ProbabilityTheory.centralMoment, integral_id_gaussianReal] using h
  have hexp : ∀ x : ℝ, (x ^ 2) ^ 2 =
      (x - m) ^ 4 + 4 * m * (x - m) ^ 3 + 6 * m ^ 2 * (x - m) ^ 2 +
        4 * m ^ 3 * (x - m) + m ^ 4 := fun x ↦ by ring
  have hI4 : ∫ x, (x ^ 2) ^ 2 ∂gaussianReal m v =
      3 * (v : ℝ) ^ 2 + 6 * m ^ 2 * (v : ℝ) + m ^ 4 := by
    simp_rw [hexp]
    have i4 := hint_sub 4 (by omega)
    have i3 := (hint_sub 3 (by omega)).const_mul (4 * m)
    have i2 := (hint_sub 2 (by omega)).const_mul (6 * m ^ 2)
    have i1 : Integrable (fun x : ℝ ↦ 4 * m ^ 3 * (x - m)) (gaussianReal m v) := by
      simpa [pow_one] using (hint_sub 1 (by omega)).const_mul (4 * m ^ 3)
    have ic : Integrable (fun _ : ℝ ↦ m ^ 4) (gaussianReal m v) := integrable_const _
    rw [integral_add
          (f := fun x : ℝ ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3 +
            6 * m ^ 2 * (x - m) ^ 2 + 4 * m ^ 3 * (x - m))
          (g := fun _ : ℝ ↦ m ^ 4) (((i4.add i3).add i2).add i1) ic,
        integral_add
          (f := fun x : ℝ ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3 + 6 * m ^ 2 * (x - m) ^ 2)
          (g := fun x : ℝ ↦ 4 * m ^ 3 * (x - m)) ((i4.add i3).add i2) i1,
        integral_add
          (f := fun x : ℝ ↦ (x - m) ^ 4 + 4 * m * (x - m) ^ 3)
          (g := fun x : ℝ ↦ 6 * m ^ 2 * (x - m) ^ 2) (i4.add i3) i2,
        integral_add (f := fun x : ℝ ↦ (x - m) ^ 4) (g := fun x : ℝ ↦ 4 * m * (x - m) ^ 3) i4 i3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
    have huniv : (gaussianReal m v).real Set.univ = 1 := by simp [Measure.real]
    simp only [smul_eq_mul, huniv, he4, he3, he2, he1]
    ring
  rw [ProbabilityTheory.variance_eq_sub hmem2]
  have hI2 : ∫ x, x ^ 2 ∂gaussianReal m v = (v : ℝ) + m ^ 2 :=
    TauCeti.Probability.integral_sq_gaussianReal m v
  change (∫ x, (x ^ 2) ^ 2 ∂gaussianReal m v) - (∫ x, x ^ 2 ∂gaussianReal m v) ^ 2 = _
  rw [hI4, hI2]
  ring

private lemma map_inner_stdGaussian_eq_gaussianReal (a : E) :
    (stdGaussian E).map (fun z : E ↦ ⟪a, z⟫_ℝ) =
      gaussianReal 0 (⟨‖a‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
  let b := stdOrthonormalBasis ℝ E
  have hmap_e : (stdGaussian E).map b.repr =
      stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    stdGaussian_map b.repr
  have hmult : stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
      multivariateGaussian 0 (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ) :=
    multivariateGaussian_zero_one.symm
  have heq : (fun z : E ↦ ⟪a, z⟫_ℝ) = (fun w ↦ ⟪b.repr a, w⟫_ℝ) ∘ b.repr := by
    ext z; simp [LinearIsometryEquiv.inner_map_map]
  have hpos : (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ).PosSemidef := Matrix.PosSemidef.one
  have hm := TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (b.repr a) hpos
  have hlin : ⟪b.repr a, (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ).toEuclideanLin (b.repr a)⟫_ℝ =
      ‖a‖ ^ 2 := by
    simp [Matrix.toEuclideanLin]
  have hcoe : (⟪b.repr a,
      (1 : Matrix (Fin (Module.finrank ℝ E)) _ ℝ).toEuclideanLin (b.repr a)⟫_ℝ).toNNReal =
      (⟨‖a‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
    rw [hlin]
    exact NNReal.coe_inj.mp (Real.coe_toNNReal _ (sq_nonneg _))
  have hmap_comp : (stdGaussian E).map (fun z : E ↦ ⟪a, z⟫_ℝ) =
      ((stdGaussian E).map b.repr).map (fun w ↦ ⟪b.repr a, w⟫_ℝ) := by
    rw [Measure.map_map (f := b.repr) (g := fun w ↦ ⟪b.repr a, w⟫_ℝ)
      (continuous_const.inner continuous_id).measurable b.repr.continuous.measurable]
    exact congrArg (fun φ ↦ (stdGaussian E).map φ) heq
  rw [hmap_comp, hmap_e, hmult, hm, inner_zero_right, hcoe]

private lemma map_inner_centeredGaussian_eq_gaussianReal (σ : ℝ) (a : E) :
    (centeredGaussian (E := E) σ).map (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) =
      gaussianReal 0 (⟨σ ^ 2 * ‖a‖ ^ 2, by positivity⟩ : ℝ≥0) := by
  rw [centeredGaussian_def, Measure.map_map (g := fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ)
    (continuous_const.inner continuous_id).measurable (continuous_const_smul σ).measurable]
  have heq : (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) ∘ (fun z : E ↦ σ • z) = fun z ↦ ⟪σ • a, z⟫_ℝ := by
    ext z; simp [real_inner_smul_right, real_inner_smul_left]
  rw [heq, map_inner_stdGaussian_eq_gaussianReal]
  congr 1
  ext
  simp [norm_smul, mul_pow]

private lemma hasLaw_finset_sum_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    {v : ℝ≥0} (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal 0 v) μ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal 0 (s.card • v)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [Measure.map_const, gaussianReal_zero_var]
  | @insert j t hj ih =>
    have hX_j := hX j (Finset.mem_insert_self j t)
    have hX_t := ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have hind_jt : X j ⟂ᵢ[μ] (fun ω ↦ ∑ i ∈ t, X i ω) := by
      let Y : ↥(insert j t) → Ω → ℝ := fun p ω ↦ X p.1 ω
      have hY_ind : iIndepFun Y μ := hind.precomp Subtype.val_injective
      have hY_meas : ∀ p : ↥(insert j t), AEMeasurable (Y p) μ :=
        fun p ↦ (hX p.1 p.2).aemeasurable
      let pj : ↥(insert j t) := ⟨j, Finset.mem_insert_self j t⟩
      let S : Finset ↥(insert j t) := {pj}
      let T : Finset ↥(insert j t) := t.attach.map
        ⟨fun (i : ↥t) ↦ (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : ↥(insert j t)),
          fun _ _ h ↦ Subtype.ext (congrArg (fun p : ↥(insert j t) ↦ p.1) h)⟩
      have hST : Disjoint S T := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨⟨x, hx⟩, _, hxeq⟩
        have hxj : x = j := congrArg (fun p : ↥(insert j t) ↦ p.1) hxeq
        exact hj (hxj ▸ hx)
      have h1 := hY_ind.indepFun_finset₀ S T hST hY_meas
      have hm1 : Measurable (fun f : S → ℝ ↦ f ⟨pj, Finset.mem_singleton_self pj⟩) :=
        measurable_pi_apply _
      have hm2 : Measurable (fun f : T → ℝ ↦ ∑ p : T, f p) :=
        Finset.measurable_sum Finset.univ fun p _ ↦ measurable_pi_apply p
      have h2 := h1.comp hm1 hm2
      have hsum_eq : (fun ω ↦ ∑ p : T, Y p.1 ω) = fun ω ↦ ∑ i ∈ t, X i ω := by
        ext ω
        dsimp only [Y, T]
        rw [Finset.sum_coe_sort T (fun p : ↥(insert j t) ↦ X p.1 ω), Finset.sum_map]
        exact Finset.sum_attach t (fun i ↦ X i ω)
      exact hsum_eq ▸ h2
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind_jt hX_j hX_t
    have heq : (fun ω ↦ ∑ i ∈ insert j t, X i ω) = fun ω ↦ X j ω + ∑ i ∈ t, X i ω := by
      ext ω; exact Finset.sum_insert hj
    rw [heq, Finset.card_insert_of_notMem hj, add_smul, one_smul, add_comm (t.card • v)]
    refine ⟨hX_j.aemeasurable.add hX_t.aemeasurable, ?_⟩
    have hadd' : Measure.map (fun ω ↦ X j ω + ∑ i ∈ t, X i ω) μ =
        gaussianReal (0 + 0) (v + t.card • v) := hadd
    simpa only [zero_add] using hadd'

private lemma hasLaw_mcSmoothedValue_affine {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (a x : E) (c d : ℝ) (θ : Θ) :
    HasLaw (fun ω ↦ mcSmoothedValue (fun y (_ : Θ) ↦ ⟪a, y⟫_ℝ + c) x θ (fun i ↦ δ i ω) - d)
      (gaussianReal (⟪a, x⟫_ℝ + c - d) (⟨σ ^ 2 * ‖a‖ ^ 2 / K, by positivity⟩ : ℝ≥0)) μ := by
  have hδ' := (isIIDGaussianBatch_iff σ δ μ).mp hδ
  let v₀ : ℝ≥0 := ⟨σ ^ 2 * ‖a‖ ^ 2, by positivity⟩
  have hX_law : ∀ i : Fin K, HasLaw (fun ω ↦ ⟪a, δ i ω⟫_ℝ) (gaussianReal 0 v₀) μ := fun i ↦ by
    have hm_in : Measurable (fun z : E ↦ ⟪a, z⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable
    refine ⟨hm_in.comp_aemeasurable (hδ'.2 i).1, ?_⟩
    have hcomp_in : (fun ω ↦ ⟪a, δ i ω⟫_ℝ) = (fun z : E ↦ ⟪a, z⟫_ℝ) ∘ δ i := rfl
    rw [hcomp_in, ← AEMeasurable.map_map_of_aemeasurable hm_in.aemeasurable (hδ'.2 i).1,
      (hδ'.2 i).2]
    exact map_inner_centeredGaussian_eq_gaussianReal σ a
  have hind : iIndepFun (fun i ω ↦ ⟪a, δ i ω⟫_ℝ) μ :=
    hδ'.1.comp (fun _ ↦ fun z ↦ ⟪a, z⟫_ℝ)
      (fun _ ↦ (continuous_const.inner continuous_id).measurable)
  have hsum := hasLaw_finset_sum_gaussianReal Finset.univ hind fun i _ ↦ hX_law i
  have haff : (fun ω ↦ mcSmoothedValue (fun y (_ : Θ) ↦ ⟪a, y⟫_ℝ + c) x θ (fun i ↦ δ i ω) - d) =
      fun ω ↦ (⟪a, x⟫_ℝ + c - d) + (K : ℝ)⁻¹ * (∑ i : Fin K, ⟪a, δ i ω⟫_ℝ) := by
    ext ω
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [mcSmoothedValue_apply, inner_add_right, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK']
    ring
  rw [haff]
  have hm_aff : Measurable (fun s : ℝ ↦ (⟪a, x⟫_ℝ + c - d) + (K : ℝ)⁻¹ * s) :=
    measurable_const.add (measurable_const.mul measurable_id)
  refine ⟨hm_aff.comp_aemeasurable hsum.aemeasurable, ?_⟩
  have hmap_aff : Measure.map
        (fun ω ↦ (⟪a, x⟫_ℝ + c - d) + (K : ℝ)⁻¹ * ∑ i : Fin K, ⟪a, δ i ω⟫_ℝ) μ =
      Measure.map (fun s : ℝ ↦ (⟪a, x⟫_ℝ + c - d) + (K : ℝ)⁻¹ * s)
        (Measure.map (fun ω ↦ ∑ i : Fin K, ⟪a, δ i ω⟫_ℝ) μ) :=
    (AEMeasurable.map_map_of_aemeasurable hm_aff.aemeasurable hsum.aemeasurable).symm
  rw [hmap_aff, hsum.map_eq, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_inj.mp
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [inv_pow, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_mk, NNReal.coe_natCast]
    change ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * (σ ^ 2 * ‖a‖ ^ 2)) = σ ^ 2 * ‖a‖ ^ 2 / K
    field_simp [hK']

private lemma variance_inner_centeredGaussian (σ : ℝ) (a : E) :
    ProbabilityTheory.variance (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) (centeredGaussian σ) =
      σ ^ 2 * ‖a‖ ^ 2 := by
  have hm : Measurable (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hv : ProbabilityTheory.variance id
      ((centeredGaussian (E := E) σ).map (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ)) =
      ProbabilityTheory.variance (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) (centeredGaussian σ) :=
    ProbabilityTheory.variance_map aemeasurable_id hm.aemeasurable
  rw [← hv, map_inner_centeredGaussian_eq_gaussianReal]
  have h2 : ProbabilityTheory.variance id
      (gaussianReal 0 (⟨σ ^ 2 * ‖a‖ ^ 2, by positivity⟩ : ℝ≥0)) =
      ((⟨σ ^ 2 * ‖a‖ ^ 2, by positivity⟩ : ℝ≥0) : ℝ) :=
    ProbabilityTheory.variance_id_gaussianReal
  simpa using h2

/-- Exact variance of the single-group biased boundary loss `biasedBoundaryLoss` on an affine
model $f(y; \theta) = \langle a, y \rangle + c$:
$\mathrm{Var}(L_b^{\mathrm{biased}}(\theta)) = 2 v_K^2 + 4 m^2 v_K$ where
$v_K = \sigma^2 \|a\|^2 / K$ and $m = \langle a, x \rangle + c - g(x)$. -/
theorem variance_biasedBoundaryLoss_affine {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (a : E) (c : ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    let f : E → Θ → ℝ := fun y _ ↦ ⟪a, y⟫_ℝ + c
    let vK := σ ^ 2 * ‖a‖ ^ 2 / K
    ProbabilityTheory.variance
        (fun ω ↦ biasedBoundaryLoss f g x θ (fun i ↦ δ i ω)) μ =
      2 * vK ^ 2 + 4 * (⟪a, x⟫_ℝ + c - g x) ^ 2 * vK := by
  intro f vK
  have hlaw := hasLaw_mcSmoothedValue_affine (Θ := Θ) hK hδ a x c (g x) θ
  have hcomp : (fun ω ↦ biasedBoundaryLoss f g x θ (fun i ↦ δ i ω)) =
      (fun t : ℝ ↦ t ^ 2) ∘ (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω) - g x) := by
    ext ω; exact biasedBoundaryLoss_apply f g x θ _
  rw [hcomp, ← ProbabilityTheory.variance_map (X := fun t : ℝ ↦ t ^ 2)
    (measurable_id.pow_const 2).aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  exact (variance_sq_gaussianReal (⟪a, x⟫_ℝ + c - g x)
    (⟨σ ^ 2 * ‖a‖ ^ 2 / K, by positivity⟩ : ℝ≥0)).trans (by dsimp only [vK]; rfl)

/-- **Equal-budget bias-variance trade-off (loss variance)**: comparing the two-group MSE-debiased
loss (`2` groups of size `K`, total `2K` samples) against the single-group biased loss (`1` group
of size `2K`, same total sample budget) on an affine model
$f(y; \theta) = \langle a, y \rangle + c$,
the debiased estimator eliminates bias at the cost of strictly higher variance:
$\mathrm{Var}(L_b^{(1), K}) - \mathrm{Var}(L_b^{\mathrm{biased}, 2K}) =
\frac{\sigma^4 \|a\|^4}{2 K^2}$. -/
theorem variance_debiasedBoundaryLoss_sub_biasedBoundaryLoss_equalBudget {K : ℕ} (hK : 0 < K)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {σ : ℝ} {δ₂ : Fin 2 → Fin K → Ω₁ → E} {δ₁ : Fin (2 * K) → Ω₂ → E}
    (hδ₂ : IsMultiGroupIIDGaussian σ δ₂ μ₁) (hδ₁ : IsIIDGaussianBatch σ δ₁ μ₂)
    (a : E) (c : ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    let f : E → Θ → ℝ := fun y _ ↦ ⟪a, y⟫_ℝ + c
    ProbabilityTheory.variance
        (fun ω ↦ debiasedBoundaryLoss f g x θ (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) μ₁ -
      ProbabilityTheory.variance
        (fun ω ↦ biasedBoundaryLoss f g x θ (fun i ↦ δ₁ i ω)) μ₂ =
      σ ^ 4 * ‖a‖ ^ 4 / (2 * (K : ℝ) ^ 2) := by
  intro f
  have h2K : 0 < 2 * K := by omega
  have hlaw0 : HasLaw (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ)
      (gaussianReal 0 (⟨σ ^ 2 * ‖a‖ ^ 2, by positivity⟩ : ℝ≥0)) (centeredGaussian σ) :=
    ⟨(continuous_const.inner continuous_id).measurable.aemeasurable,
      map_inner_centeredGaussian_eq_gaussianReal σ a⟩
  have hf_lp : MemLp (fun δ₀ : E ↦ f (x + δ₀) θ) 2 (centeredGaussian σ) := by
    have heq : (fun δ₀ : E ↦ f (x + δ₀) θ) = fun δ₀ ↦ (⟪a, x⟫_ℝ + c) + ⟪a, δ₀⟫_ℝ := by
      ext δ₀; simp [f, inner_add_right]; ring
    rw [heq]
    have h0 : MemLp (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) 2 (centeredGaussian σ) := by
      have hid : MemLp (id : ℝ → ℝ) 2
          (Measure.map (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) (centeredGaussian σ)) := by
        rw [hlaw0.map_eq]; exact memLp_id_gaussianReal 2
      exact MemLp.comp_of_map (g := id) hid hlaw0.aemeasurable
    exact (memLp_const _).add h0
  have hv_single : ProbabilityTheory.variance (fun δ₀ : E ↦ f (x + δ₀) θ) (centeredGaussian σ) =
      σ ^ 2 * ‖a‖ ^ 2 := by
    have heq : (fun δ₀ : E ↦ f (x + δ₀) θ) = fun δ₀ ↦ ⟪a, δ₀⟫_ℝ + (⟪a, x⟫_ℝ + c) := by
      ext δ₀; simp [f, inner_add_right]; ring
    rw [heq, ProbabilityTheory.variance_add_const
      (X := fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) (continuous_const.inner continuous_id).aestronglyMeasurable]
    exact variance_inner_centeredGaussian σ a
  have hsm : smoothedModel σ f θ x = ⟪a, x⟫_ℝ + c := by
    rw [smoothedModel_apply]
    simpa [f, add_comm] using gaussianSmooth_const_add_inner σ c a x
  rw [variance_debiasedBoundaryLoss_eq hK hδ₂ f g x θ hf_lp, hv_single, hsm,
    variance_biasedBoundaryLoss_affine h2K hδ₁ a c g x θ]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp [hK']
  ring

/-- **Equal-budget bias-variance trade-off (parameter-gradient variance)**: for the
linear-in-$\theta$ model $f(y; \theta) = \theta \langle a, y \rangle$ at $x = 0$, $g(0) = 0$,
under the same total sample budget $2K$, the debiased gradient
$\partial_\theta L_b^{(1), K}(\theta)$ is unbiased ($\mathbb{E} = 0$) with twice the variance of
the biased gradient $\partial_\theta L_b^{\mathrm{biased}, 2K}(\theta)$:
$\mathrm{Var}(\partial_\theta L_b^{(1), K}) -
\mathrm{Var}(\partial_\theta L_b^{\mathrm{biased}, 2K})
= \frac{2 \theta^2 \sigma^4 \|a\|^4}{K^2}$. -/
theorem variance_deriv_debiasedBoundaryLoss_sub_biased_equalBudget {K : ℕ} (hK : 0 < K)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {σ : ℝ} {δ₂ : Fin 2 → Fin K → Ω₁ → E} {δ₁ : Fin (2 * K) → Ω₂ → E}
    (hδ₂ : IsMultiGroupIIDGaussian σ δ₂ μ₁) (hδ₁ : IsIIDGaussianBatch σ δ₁ μ₂)
    (a : E) (θ : ℝ) :
    let f : E → ℝ → ℝ := fun y t ↦ t * ⟪a, y⟫_ℝ
    let g : E → ℝ := fun _ ↦ 0
    (∫ ω, deriv (fun t ↦ debiasedBoundaryLoss f g 0 t (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) θ
        ∂μ₁ = 0) ∧
      (∫ ω, deriv (fun t ↦ biasedBoundaryLoss f g 0 t (fun i ↦ δ₁ i ω)) θ ∂μ₂ =
        θ * σ ^ 2 * ‖a‖ ^ 2 / K) ∧
      (ProbabilityTheory.variance
          (fun ω ↦ deriv (fun t ↦ debiasedBoundaryLoss f g 0 t
            (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) θ) μ₁ -
        ProbabilityTheory.variance
          (fun ω ↦ deriv (fun t ↦ biasedBoundaryLoss f g 0 t (fun i ↦ δ₁ i ω)) θ) μ₂ =
        2 * θ ^ 2 * σ ^ 4 * ‖a‖ ^ 4 / (K : ℝ) ^ 2) := by
  intro f g
  have h2K : 0 < 2 * K := by omega
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let f₀ : E → Unit → ℝ := fun y _ ↦ ⟪a, y⟫_ℝ + 0
  have hderiv_deb : ∀ ω,
      deriv (fun t ↦ debiasedBoundaryLoss f g 0 t (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) θ =
        (2 * θ) * debiasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω) := by
    intro ω
    have hfun : (fun t ↦ debiasedBoundaryLoss f g 0 t (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) =
        fun t ↦ t ^ 2 * debiasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω) := by
      ext t
      simp only [debiasedBoundaryLoss_apply, mcSmoothedValue_apply, f, f₀, g, zero_add, sub_zero,
        add_zero, ← Finset.mul_sum]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 *
        debiasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω))
        ((2 * θ) * debiasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) θ := by
      simpa [pow_one] using ((hasDerivAt_pow 2 θ).mul_const _)
    exact hd.deriv
  have hderiv_bias : ∀ ω,
      deriv (fun t ↦ biasedBoundaryLoss f g 0 t (fun i ↦ δ₁ i ω)) θ =
        (2 * θ) * biasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₁ i ω) := by
    intro ω
    have hfun : (fun t ↦ biasedBoundaryLoss f g 0 t (fun i ↦ δ₁ i ω)) =
        fun t ↦ t ^ 2 * biasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₁ i ω) := by
      ext t
      simp only [biasedBoundaryLoss_apply, mcSmoothedValue_apply, f, f₀, g, zero_add, sub_zero,
        add_zero, ← Finset.mul_sum]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 * biasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₁ i ω))
        ((2 * θ) * biasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₁ i ω)) θ := by
      simpa [pow_one] using ((hasDerivAt_pow 2 θ).mul_const _)
    exact hd.deriv
  have hlaw0 : HasLaw (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ)
      (gaussianReal 0 (⟨σ ^ 2 * ‖a‖ ^ 2, by positivity⟩ : ℝ≥0)) (centeredGaussian σ) :=
    ⟨(continuous_const.inner continuous_id).measurable.aemeasurable,
      map_inner_centeredGaussian_eq_gaussianReal σ a⟩
  have hf₀_lp : MemLp (fun δ₀ : E ↦ f₀ (0 + δ₀) ()) 2 (centeredGaussian σ) := by
    have heq : (fun δ₀ : E ↦ f₀ (0 + δ₀) ()) = fun δ₀ ↦ ⟪a, δ₀⟫_ℝ := by
      ext δ₀; simp [f₀]
    rw [heq]
    have hid : MemLp (id : ℝ → ℝ) 2
        (Measure.map (fun δ₀ : E ↦ ⟪a, δ₀⟫_ℝ) (centeredGaussian σ)) := by
      rw [hlaw0.map_eq]; exact memLp_id_gaussianReal 2
    exact MemLp.comp_of_map (g := id) hid hlaw0.aemeasurable
  have hsm0 : smoothedModel σ f₀ () 0 = 0 := by
    rw [smoothedModel_apply]
    simpa [f₀, add_comm] using gaussianSmooth_const_add_inner σ 0 a 0
  have hv0 : ProbabilityTheory.variance (fun δ₀ : E ↦ f₀ (0 + δ₀) ()) (centeredGaussian σ) =
      σ ^ 2 * ‖a‖ ^ 2 := by
    have heq : (fun δ₀ : E ↦ f₀ (0 + δ₀) ()) = fun δ₀ ↦ ⟪a, δ₀⟫_ℝ := by
      ext δ₀; simp [f₀]
    rw [heq]
    exact variance_inner_centeredGaussian σ a
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hderiv_deb, integral_const_mul]
    rw [integral_debiasedBoundaryLoss_eq hK hδ₂ f₀ g 0 () (hf₀_lp.integrable one_le_two),
      exactBoundaryLoss_apply, hsm0]
    simp [g]
  · simp_rw [hderiv_bias, integral_const_mul]
    rw [integral_biasedBoundaryLoss_eq h2K hδ₁ f₀ g 0 () hf₀_lp, exactBoundaryLoss_apply, hsm0,
      hv0]
    simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    push_cast
    field_simp [hK']
  · simp_rw [hderiv_deb, hderiv_bias, ProbabilityTheory.variance_const_mul]
    have hsub := variance_debiasedBoundaryLoss_sub_biasedBoundaryLoss_equalBudget
      (Θ := Unit) hK hδ₂ hδ₁ a 0 g 0 ()
    dsimp only at hsub
    have hdiff : (2 * θ) ^ 2 * ProbabilityTheory.variance
        (fun ω ↦ debiasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) μ₁ -
        (2 * θ) ^ 2 * ProbabilityTheory.variance
          (fun ω ↦ biasedBoundaryLoss f₀ g 0 () (fun i ↦ δ₁ i ω)) μ₂ =
        (2 * θ) ^ 2 * (σ ^ 4 * ‖a‖ ^ 4 / (2 * (K : ℝ) ^ 2)) := by
      rw [← mul_sub, hsub]
    rw [hdiff]
    field_simp [hK']

/-- **Dimensional $\Theta(d^2)$ scaling of the equal-budget variance gap**: on
$E = \mathbb{R}^d$ with diagonal weight $a = (1, \dots, 1)$ ($\|a\|^2 = d$), the equal-budget
variance excess of the debiased boundary loss scales as $\frac{d^2 \sigma^4}{2 K^2}$ and that of
its parameter gradient scales as $\frac{2 \theta^2 d^2 \sigma^4}{K^2}$. -/
theorem variance_dim_sq_equalBudget {d K : ℕ} (hK : 0 < K)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {σ : ℝ} {δ₂ : Fin 2 → Fin K → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {δ₁ : Fin (2 * K) → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hδ₂ : IsMultiGroupIIDGaussian σ δ₂ μ₁) (hδ₁ : IsIIDGaussianBatch σ δ₁ μ₂)
    (θ : ℝ) :
    let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t ↦ t * ⟪a, y⟫_ℝ
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    (ProbabilityTheory.variance
        (fun ω ↦ debiasedBoundaryLoss (fun y (_ : Unit) ↦ ⟪a, y⟫_ℝ + 0) g 0 ()
          (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) μ₁ -
      ProbabilityTheory.variance
        (fun ω ↦ biasedBoundaryLoss (fun y (_ : Unit) ↦ ⟪a, y⟫_ℝ + 0) g 0 ()
          (fun i ↦ δ₁ i ω)) μ₂ =
      (d : ℝ) ^ 2 * σ ^ 4 / (2 * (K : ℝ) ^ 2)) ∧
      (ProbabilityTheory.variance
          (fun ω ↦ deriv (fun t ↦ debiasedBoundaryLoss f g 0 t
            (fun i ↦ δ₂ 0 i ω) (fun i ↦ δ₂ 1 i ω)) θ) μ₁ -
        ProbabilityTheory.variance
          (fun ω ↦ deriv (fun t ↦ biasedBoundaryLoss f g 0 t (fun i ↦ δ₁ i ω)) θ) μ₂ =
        2 * θ ^ 2 * (d : ℝ) ^ 2 * σ ^ 4 / (K : ℝ) ^ 2) := by
  intro a f g
  have hnorm : ‖a‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [a]
  have hnorm4 : ‖a‖ ^ 4 = (d : ℝ) ^ 2 := by
    calc ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 := by ring
      _ = (d : ℝ) ^ 2 := by rw [hnorm]
  refine ⟨?_, ?_⟩
  · have h := variance_debiasedBoundaryLoss_sub_biasedBoundaryLoss_equalBudget
      (Θ := Unit) hK hδ₂ hδ₁ a 0 g 0 ()
    dsimp only at h
    rw [h, hnorm4]; ring
  · have h := (variance_deriv_debiasedBoundaryLoss_sub_biased_equalBudget hK hδ₂ hδ₁ a θ).2.2
    rw [h, hnorm4]; ring

/-- **Dimensional $\Theta(d)$ variance scaling of the vanilla RS gradient estimator**: for a
constant function $f(y; \theta) = c$, the $K$-sample vanilla gradient estimator has zero mean and
expected squared norm
$\mathbb{E}[\|\widehat{\nabla} u\|^2] = \frac{c^2}{K \sigma^2} \dim_{\mathbb{R}}(E)$,
growing linearly with the ambient dimension $d = \dim_{\mathbb{R}} E$. -/
theorem integral_norm_sq_mcGradVanilla_const {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ℝ} (hσ : σ ≠ 0) {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) (c : ℝ) (x : E) (θ : Θ) :
    ∫ ω, ‖mcGradVanilla σ (fun _ _ ↦ c) x θ (fun i ↦ δ i ω)‖ ^ 2 ∂μ =
      (c ^ 2 / ((K : ℝ) * σ ^ 2)) * (Module.finrank ℝ E : ℝ) := by
  have hδ' := (isIIDGaussianBatch_iff σ δ μ).mp hδ
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hstep : ∀ ω, ‖mcGradVanilla σ (fun _ _ ↦ c) x θ (fun i ↦ δ i ω)‖ ^ 2 =
      ((K : ℝ)⁻¹ * (c / σ ^ 2)) ^ 2 * ‖∑ i : Fin K, δ i ω‖ ^ 2 := by
    intro ω
    rw [mcGradVanilla_def]
    have hsm : (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun _ ↦ c) x (δ i ω) =
        ((K : ℝ)⁻¹ * (c / σ ^ 2)) • ∑ i : Fin K, δ i ω := by
      simp_rw [gradDeltaVanilla_apply, div_eq_mul_inv, mul_comm c (σ ^ 2)⁻¹]
      rw [← Finset.smul_sum, smul_smul]
    rw [hsm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hstep, integral_const_mul]
  have hsum_norm : ∀ ω, ‖∑ i : Fin K, δ i ω‖ ^ 2 =
      ∑ i : Fin K, ∑ j : Fin K, ⟪δ i ω, δ j ω⟫_ℝ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hsum_norm]
  have hmem2 : ∀ i : Fin K, MemLp (δ i) 2 μ := fun i ↦ by
    have hstd : MemLp (fun z : E ↦ σ • z) 2 (stdGaussian E) := by
      have hid : MemLp (fun z : E ↦ z) 2 (stdGaussian E) := by
        rw [memLp_two_iff_integrable_sq_norm (f := fun z : E ↦ z)
          measurable_id.aestronglyMeasurable]
        have hpoly : HasPolynomialGrowth (fun z : E ↦ ‖z‖ ^ 2) :=
          ⟨1, 2, by positivity, fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            linarith [sq_nonneg ‖z‖]⟩
        simpa using hpoly.integrable_comp_add_smul_stdGaussian
          (continuous_norm.pow 2).aestronglyMeasurable 1 0
      exact hid.const_smul σ
    have hcg : MemLp (id : E → E) 2 (centeredGaussian (E := E) σ) := by
      rw [centeredGaussian_def]
      exact (memLp_map_measure_iff aemeasurable_id.aestronglyMeasurable
        (continuous_const_smul σ).measurable.aemeasurable).mpr hstd
    have hmap : MemLp (id : E → E) 2 (Measure.map (δ i) μ) := by rwa [(hδ'.2 i).2]
    exact MemLp.comp_of_map (g := id) hmap (hδ'.2 i).1
  have hint_ij : ∀ i j : Fin K, Integrable (fun ω ↦ ⟪δ i ω, δ j ω⟫_ℝ) μ := fun i j ↦
    (hmem2 i).integrable_inner (hmem2 j)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hinner_eval : ∀ i j : Fin K,
      ∫ ω, ⟪δ i ω, δ j ω⟫_ℝ ∂μ =
        if i = j then σ ^ 2 * (Module.finrank ℝ E : ℝ) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      simp_rw [real_inner_self_eq_norm_sq]
      rw [← integral_map (f := fun z : E ↦ ‖z‖ ^ 2) (hδ'.2 i).1 (by fun_prop),
        (hδ'.2 i).2, centeredGaussian_def,
        integral_map (f := fun z : E ↦ ‖z‖ ^ 2)
          (continuous_const_smul σ).measurable.aemeasurable (by fun_prop)]
      simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [integral_const_mul, Optimization.integral_norm_sq_stdGaussian]
    · have hind : δ i ⟂ᵢ[μ] δ j := hδ'.1.indepFun hij
      let b := stdOrthonormalBasis ℝ E
      have hexp : ∀ ω, ⟪δ i ω, δ j ω⟫_ℝ =
          ∑ k : Fin (Module.finrank ℝ E), ⟪b k, δ i ω⟫_ℝ * ⟪b k, δ j ω⟫_ℝ := fun ω ↦ by
        rw [← b.sum_inner_mul_inner (δ i ω) (δ j ω)]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (δ i ω)]
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ fun k _ ↦ by
        have hki : MemLp (fun ω ↦ ⟪b k, δ i ω⟫_ℝ) 2 μ :=
          (innerSL ℝ (b k)).comp_memLp' (hmem2 i)
        have hkj : MemLp (fun ω ↦ ⟪b k, δ j ω⟫_ℝ) 2 μ :=
          (innerSL ℝ (b k)).comp_memLp' (hmem2 j)
        exact hki.integrable_mul hkj]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hind_k : (fun ω ↦ ⟪b k, δ i ω⟫_ℝ) ⟂ᵢ[μ] (fun ω ↦ ⟪b k, δ j ω⟫_ℝ) :=
        hind.comp (continuous_const.inner continuous_id).measurable
          (continuous_const.inner continuous_id).measurable
      rw [hind_k.integral_fun_mul_eq_mul_integral
        ((innerSL ℝ (b k)).comp_memLp' (hmem2 i)).aestronglyMeasurable
        ((innerSL ℝ (b k)).comp_memLp' (hmem2 j)).aestronglyMeasurable]
      have hmean : ∫ ω, ⟪b k, δ i ω⟫_ℝ ∂μ = 0 := by
        have hm_bk : Measurable (fun δ₀ : E ↦ ⟪b k, δ₀⟫_ℝ) :=
          (continuous_const.inner continuous_id).measurable
        rw [← integral_map (hδ'.2 i).1 hm_bk.aestronglyMeasurable, (hδ'.2 i).2]
        have hlaw := map_inner_centeredGaussian_eq_gaussianReal σ (b k)
        have h1 : ∫ t : ℝ, (id : ℝ → ℝ) t
            ∂(gaussianReal 0 (⟨σ ^ 2 * ‖b k‖ ^ 2, by positivity⟩ : ℝ≥0)) = 0 :=
          integral_id_gaussianReal
        rw [← hlaw, integral_map hm_bk.aemeasurable aestronglyMeasurable_id] at h1
        exact h1
      rw [hmean, zero_mul]
  have hsum_val : (∑ i : Fin K, ∫ ω, ∑ j : Fin K, ⟪δ i ω, δ j ω⟫_ℝ ∂μ) =
      (K : ℝ) * (σ ^ 2 * (Module.finrank ℝ E : ℝ)) := by
    calc ∑ i : Fin K, ∫ ω, ∑ j : Fin K, ⟪δ i ω, δ j ω⟫_ℝ ∂μ
        = ∑ i : Fin K, ∑ j : Fin K, ∫ ω, ⟪δ i ω, δ j ω⟫_ℝ ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
      _ = ∑ i : Fin K, ∑ j : Fin K, if i = j then σ ^ 2 * (Module.finrank ℝ E : ℝ) else 0 := by
            simp_rw [hinner_eval]
      _ = ∑ _i : Fin K, (σ ^ 2 * (Module.finrank ℝ E : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ by simp
      _ = (K : ℝ) * (σ ^ 2 * (Module.finrank ℝ E : ℝ)) := by simp
  rw [hsum_val]
  field_simp [hK', hσ]

end GaussianVariance

end BiasVariance

/-! ### 2. Hybrid Two-Stage SGD (`hybridSgdIter`) and Convergence Guarantees -/

section HybridSGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Shifted discrete filtration `(shiftedFiltration ℱ T) n = ℱ (T + n)` starting at switch time
`T : ℕ` for Stage 2 of the hybrid method. -/
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (T + n)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_left h T)
  le' n := ℱ.le (T + n)

@[simp] theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T n : ℕ) : (shiftedFiltration ℱ T) n = ℱ (T + n) := by rfl

/-- Shifting a martingale-difference sequence by `T : ℕ` yields a martingale-difference sequence
with respect to `shiftedFiltration ℱ T`. -/
theorem isMartingaleDifference_shift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ξ : ℕ → Ω → E}
    (hξ : IsMartingaleDifference ξ ℱ μ) (T : ℕ) :
    IsMartingaleDifference (fun k ω ↦ ξ (T + k) ω) (shiftedFiltration ℱ T) μ :=
  isMartingaleDifference_iff.mpr
    ⟨fun k ↦ by
      rw [shiftedFiltration_apply, ← Nat.add_assoc]
      exact hξ.stronglyMeasurable_succ (T + k),
     fun k ↦ hξ.integrable (T + k),
     fun k ↦ by
      rw [shiftedFiltration_apply]
      exact hξ.condExp_ae_eq_zero (T + k)⟩

/-- **Hybrid two-stage stochastic gradient iteration** (Subsection 4.4):
uses Stage-1 biased stochastic gradient `g₁ x + ξ₁ k` for `k < T` (fast low-variance initial
descent) and switches to Stage-2 unbiased stochastic gradient `g₂ x + ξ₂ k` for `k ≥ T`
(unbiased fine-tuning). -/
def hybridSgdIter (T : ℕ) (g₁ g₂ : E → E) (a : ℕ → ℝ) (ξ₁ ξ₂ : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    let x := hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ k
    if k < T then x - a k • (g₁ x + ξ₁ k) else x - a k • (g₂ x + ξ₂ k)

@[simp] theorem hybridSgdIter_zero (T : ℕ) (g₁ g₂ : E → E) (a : ℕ → ℝ) (ξ₁ ξ₂ : ℕ → E)
    (x₀ : E) :
    hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ 0 = x₀ := by rfl

theorem hybridSgdIter_succ_lt {T k : ℕ} (hk : k < T) (g₁ g₂ : E → E) (a : ℕ → ℝ)
    (ξ₁ ξ₂ : ℕ → E) (x₀ : E) :
    hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ (k + 1) =
      hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ k -
        a k • (g₁ (hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ k) + ξ₁ k) := by
  simp [hybridSgdIter, hk]

theorem hybridSgdIter_succ_ge {T k : ℕ} (hk : T ≤ k) (g₁ g₂ : E → E) (a : ℕ → ℝ)
    (ξ₁ ξ₂ : ℕ → E) (x₀ : E) :
    hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ (k + 1) =
      hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ k -
        a k • (g₂ (hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ k) + ξ₂ k) := by
  simp [hybridSgdIter, Nat.not_lt.mpr hk]

/-- **Exact Stage-2 identification**: from switch time `T` onward, `hybridSgdIter` coincides
identically with `ProbabilityTheory.robbinsMonroIter` driven by the Stage-2 unbiased field `g₂`,
shifted step sizes `a (T + ·)`, and shifted noise `ξ₂ (T + ·)` starting from the Stage-1 terminal
iterate `hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ T`. -/
theorem hybridSgdIter_add_eq_robbinsMonroIter (T : ℕ) (g₁ g₂ : E → E) (a : ℕ → ℝ)
    (ξ₁ ξ₂ : ℕ → E) (x₀ : E) (n : ℕ) :
    hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ (T + n) =
      robbinsMonroIter g₂ (fun k ↦ a (T + k)) (fun k ↦ ξ₂ (T + k))
        (hybridSgdIter T g₁ g₂ a ξ₁ ξ₂ x₀ T) n := by
  induction n with
  | zero => simp [robbinsMonroIter_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, hybridSgdIter_succ_ge (Nat.le_add_right T n), ih, robbinsMonroIter_succ]

/-- **Almost-sure convergence of the hybrid two-stage method**: regardless of Stage-1 bias, once
`hybridSgdIter` transitions at time `T` to an $L$-Lipschitz, $m$-strongly monotone unbiased
gradient field `g₂` with root `xStar` and Robbins-Monro step sizes `a`, the iterates converge
almost surely to `xStar`. -/
theorem hybridSgdIter_ae_tendsto_of_stronglyMonotone [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (T : ℕ) {g₁ g₂ : E → E} {a : ℕ → ℝ} {ξ₁ ξ₂ : ℕ → Ω → E} {X₀ : Ω → E}
    {xStar : E} {L m C₂ : ℝ}
    (ha : IsRobbinsMonroStepSize a)
    (hXT_meas : StronglyMeasurable[ℱ T]
      (fun ω ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T))
    (hXT_L2 : MemLp
      (fun ω ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T) 2 μ)
    (hξ₂ : IsMartingaleDifference ξ₂ ℱ μ) (hξ₂_L2 : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hg₂_root : g₂ xStar = 0)
    (hL : 0 ≤ L) (hg₂_lip : ∀ x y : E, ‖g₂ x - g₂ y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hg₂_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪g₂ x - g₂ y, x - y⟫_ℝ)
    (hC₂ : 0 ≤ C₂)
    (hξ₂_growth : ∀ n, μ[fun ω ↦ ‖ξ₂ (T + n) ω‖ ^ 2 | ℱ (T + n)] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 +
        ‖hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) (T + n) - xStar‖ ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) n)
      atTop (𝓝 xStar) := by
  have ha_shift : IsRobbinsMonroStepSize (fun k ↦ a (T + k)) := by
    have h := ha.shift T
    simpa only [Nat.add_comm] using h
  have hξ_shift := isMartingaleDifference_shift hξ₂ T
  have hgrowth' : ∀ n,
      μ[fun ω ↦ ‖ξ₂ (T + n) ω‖ ^ 2 | (shiftedFiltration ℱ T) n] ≤ᵐ[μ]
        fun ω ↦ C₂ * (1 + ‖robbinsMonroIter g₂ (fun k ↦ a (T + k)) (fun k ↦ ξ₂ (T + k) ω)
          (hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T) n - xStar‖ ^ 2) := by
    intro n
    simpa only [shiftedFiltration_apply, hybridSgdIter_add_eq_robbinsMonroIter] using hξ₂_growth n
  have hrm := robbinsMonro_ae_tendsto_of_stronglyMonotone (ℱ := shiftedFiltration ℱ T)
    ha_shift (by rw [shiftedFiltration_apply, Nat.add_zero]; exact hXT_meas)
    hXT_L2 hξ_shift (fun n ↦ hξ₂_L2 (T + n)) hg₂_root hL hg₂_lip hm hg₂_mono hC₂ hgrowth'
  filter_upwards [hrm.2.2] with ω hω
  have hshift : Tendsto
      (fun n ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) (n + T))
      atTop (𝓝 xStar) := by
    simpa only [Nat.add_comm, hybridSgdIter_add_eq_robbinsMonroIter] using hω
  exact (tendsto_add_atTop_iff_nat T).mp hshift

/-- **Optimal $O(1/(n + \gamma))$ mean-square convergence rate in Stage 2** of the hybrid method
under harmonic Stage-2 step sizes $a_{T+k} = c / (k + \gamma)$ with $2 c m > 1$. -/
theorem hybridSgdIter_l2_rate_harmonic [CompleteSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (T : ℕ) {g₁ g₂ : E → E} {a : ℕ → ℝ} {ξ₁ ξ₂ : ℕ → Ω → E} {X₀ : Ω → E}
    {xStar : E} {L m σ c γ : ℝ}
    (ha_stage2 : ∀ k, a (T + k) = polyStepSize c γ 1 k)
    (hL : 0 ≤ L) (hg₂_lip : ∀ x y : E, ‖g₂ x - g₂ y‖ ≤ L * ‖x - y‖)
    (hm : 0 < m) (hg₂_mono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪g₂ x - g₂ y, x - y⟫_ℝ)
    (hg₂_root : g₂ xStar = 0)
    (hXT_meas : StronglyMeasurable[ℱ T]
      (fun ω ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T))
    (hXT_L2 : MemLp
      (fun ω ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T) 2 μ)
    (hξ₂ : IsMartingaleDifference ξ₂ ℱ μ) (hξ₂_L2 : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₂_var : ∀ n, ∫ ω, ‖ξ₂ (T + n) ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hγ : 0 < γ) (hcm : 1 < 2 * c * m) :
    ∃ M ≥ 0, ∀ n : ℕ,
      ((n : ℝ) + γ) * ∫ ω,
        ‖hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) (T + n) - xStar‖ ^ 2 ∂μ
          ≤ M := by
  have hrm := robbinsMonroIter_l2_rate_harmonic (ℱ := shiftedFiltration ℱ T)
    hL hg₂_lip hm hg₂_mono hg₂_root
    (by rw [shiftedFiltration_apply, Nat.add_zero]; exact hXT_meas)
    hXT_L2 (isMartingaleDifference_shift hξ₂ T) (fun n ↦ hξ₂_L2 (T + n)) hξ₂_var hγ hcm
  rcases hrm with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun n ↦ ?_⟩
  have heq : (fun k ↦ a (T + k)) = polyStepSize c γ 1 := funext ha_stage2
  simpa only [hybridSgdIter_add_eq_robbinsMonroIter, heq] using hM n

/-- **Nonconvex $L$-smooth descent guarantee for Stage 2 of `hybridSgdIter`**: for any $L$-smooth
loss $F$ with gradient `g₂` (`HasLipschitzGrad L F g₂`) bounded below by `Fmin`, Stage-2 unbiased
martingale-difference noise with variance bound $\sigma^2$, and step sizes $0 \le a_{T+k} \le 1/L$:
$\sum_{k=0}^{N-1} a_{T+k}\,\mathbb{E}[\|g_2(X_{T+k})\|^2] \le
2(\mathbb{E}[F(X_T)] - F_{\min}) + L \sigma^2 \sum_{k=0}^{N-1} a_{T+k}^2$.
A warm-start Stage 1 that reduces $\mathbb{E}[F(X_T)]$ directly improves this upper bound. -/
theorem sum_mul_integral_norm_grad_sq_le_of_hybridSgd [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (T : ℕ) {F : E → ℝ} {g₁ g₂ : E → E} {a : ℕ → ℝ} {ξ₁ ξ₂ : ℕ → Ω → E} {X₀ : Ω → E}
    {L Fmin σ : ℝ}
    (hsmooth : HasLipschitzGrad L F g₂)
    (hF_low : ∀ x : E, Fmin ≤ F x)
    (ha_nn : ∀ k, 0 ≤ a (T + k))
    (ha_le : ∀ k, L * a (T + k) ≤ 1)
    (hXT_meas : StronglyMeasurable[ℱ T]
      (fun ω ↦ hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T))
    (hξ₂ : IsMartingaleDifference ξ₂ ℱ μ) (hξ₂_L2 : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₂_var : ∀ k, ∫ ω, ‖ξ₂ (T + k) ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hF_int : ∀ k, Integrable
      (fun ω ↦ F (hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) (T + k))) μ)
    (hg_L2 : ∀ k, MemLp
      (fun ω ↦ g₂ (hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) (T + k)))
      2 μ) (N : ℕ) :
    ∑ k ∈ Finset.range N, a (T + k) * ∫ ω,
        ‖g₂ (hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) (T + k))‖ ^ 2 ∂μ ≤
      2 * ((∫ ω, F (hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T) ∂μ) -
        Fmin) + L * σ ^ 2 * ∑ k ∈ Finset.range N, a (T + k) ^ 2 := by
  let X : ℕ → Ω → E := fun k ω ↦
    hybridSgdIter T g₁ g₂ a (fun j ↦ ξ₁ j ω) (fun j ↦ ξ₂ j ω) (X₀ ω) (T + k)
  have hX_meas : ∀ k, StronglyMeasurable[ℱ (T + k)] (X k) := by
    intro k
    induction k with
    | zero => simpa [X] using hXT_meas
    | succ k ih =>
      have hstep : X (k + 1) = fun ω ↦ X k ω - a (T + k) • (g₂ (X k ω) + ξ₂ (T + k) ω) := by
        ext ω
        dsimp only [X]
        rw [← Nat.add_assoc, hybridSgdIter_succ_ge (Nat.le_add_right T k)]
      rw [hstep]
      have hmono := ℱ.mono (show T + k ≤ T + (k + 1) by omega)
      have hXk' : StronglyMeasurable[ℱ (T + (k + 1))] (X k) := ih.mono hmono
      have hgXk' : StronglyMeasurable[ℱ (T + (k + 1))] (fun ω ↦ g₂ (X k ω)) :=
        hsmooth.continuous_grad.comp_stronglyMeasurable hXk'
      have hξk' : StronglyMeasurable[ℱ (T + (k + 1))] (ξ₂ (T + k)) := by
        simpa [Nat.add_assoc] using hξ₂.stronglyMeasurable_succ (T + k)
      exact hXk'.sub ((hgXk'.add hξk').const_smul (a (T + k)))
  have hstep_ineq : ∀ k : ℕ,
      (∫ ω, F (X (k + 1) ω) ∂μ) ≤ (∫ ω, F (X k ω) ∂μ) -
        (a (T + k) / 2) * (∫ ω, ‖g₂ (X k ω)‖ ^ 2 ∂μ) +
        (L / 2) * a (T + k) ^ 2 * σ ^ 2 := by
    intro k
    have hpt : ∀ ω, F (X (k + 1) ω) ≤ F (X k ω) -
        (a (T + k) - L / 2 * a (T + k) ^ 2) * ‖g₂ (X k ω)‖ ^ 2 -
        (a (T + k) - L * a (T + k) ^ 2) * ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ +
        (L / 2 * a (T + k) ^ 2) * ‖ξ₂ (T + k) ω‖ ^ 2 := by
      intro ω
      have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (X k ω) (X (k + 1) ω)
      have hdiff : X (k + 1) ω - X k ω = -(a (T + k) • (g₂ (X k ω) + ξ₂ (T + k) ω)) := by
        dsimp only [X]
        rw [← Nat.add_assoc, hybridSgdIter_succ_ge (Nat.le_add_right T k)]
        abel
      rw [hdiff, inner_neg_right, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real] at hdesc
      linarith
    have hcoeff : a (T + k) / 2 ≤ a (T + k) - L / 2 * a (T + k) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (ha_le k) (ha_nn k)
      nlinarith
    have hpt2 : ∀ ω, F (X (k + 1) ω) ≤ F (X k ω) -
        (a (T + k) / 2) * ‖g₂ (X k ω)‖ ^ 2 -
        (a (T + k) - L * a (T + k) ^ 2) * ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ +
        (L / 2 * a (T + k) ^ 2) * ‖ξ₂ (T + k) ω‖ ^ 2 := fun ω ↦ by
      have h0 := hpt ω
      have hsq : 0 ≤ ‖g₂ (X k ω)‖ ^ 2 := sq_nonneg _
      nlinarith
    have hg_meas : StronglyMeasurable[ℱ (T + k)] (fun ω ↦ g₂ (X k ω)) :=
      hsmooth.continuous_grad.comp_stronglyMeasurable (hX_meas k)
    have hcross_zero : ∫ ω, ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ ∂μ = 0 :=
      (isMartingaleDifference_shift hξ₂ T).integral_inner_left_eq_zero (n := k)
        (by rw [shiftedFiltration_apply]; exact hg_meas) (hg_L2 k) (hξ₂_L2 (T + k))
    have hint_g2 : Integrable (fun ω ↦ ‖g₂ (X k ω)‖ ^ 2) μ :=
      (hg_L2 k).integrable_norm_pow (by norm_num)
    have hint_cross : Integrable (fun ω ↦ ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ) μ :=
      (hg_L2 k).integrable_inner (hξ₂_L2 (T + k))
    have hint_ξ2 : Integrable (fun ω ↦ ‖ξ₂ (T + k) ω‖ ^ 2) μ :=
      (hξ₂_L2 (T + k)).integrable_norm_pow (by norm_num)
    have hF_int_X : ∀ j, Integrable (fun ω ↦ F (X j ω)) μ := hF_int
    have hrhs_int : Integrable (fun ω ↦ F (X k ω) - (a (T + k) / 2) * ‖g₂ (X k ω)‖ ^ 2 -
        (a (T + k) - L * a (T + k) ^ 2) * ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ +
        (L / 2 * a (T + k) ^ 2) * ‖ξ₂ (T + k) ω‖ ^ 2) μ :=
      (((hF_int_X k).sub (hint_g2.const_mul _)).sub (hint_cross.const_mul _)).add
        (hint_ξ2.const_mul _)
    have hint_le := integral_mono (hF_int_X (k + 1)) hrhs_int hpt2
    have hrhs_eq : ∫ ω, (F (X k ω) - (a (T + k) / 2) * ‖g₂ (X k ω)‖ ^ 2 -
          (a (T + k) - L * a (T + k) ^ 2) * ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ +
          (L / 2 * a (T + k) ^ 2) * ‖ξ₂ (T + k) ω‖ ^ 2) ∂μ =
        (∫ ω, F (X k ω) ∂μ) - (a (T + k) / 2) * (∫ ω, ‖g₂ (X k ω)‖ ^ 2 ∂μ) +
          (L / 2 * a (T + k) ^ 2) * (∫ ω, ‖ξ₂ (T + k) ω‖ ^ 2 ∂μ) := by
      rw [integral_add
            (f := fun ω ↦ F (X k ω) - (a (T + k) / 2) * ‖g₂ (X k ω)‖ ^ 2 -
              (a (T + k) - L * a (T + k) ^ 2) * ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ)
            (g := fun ω ↦ (L / 2 * a (T + k) ^ 2) * ‖ξ₂ (T + k) ω‖ ^ 2)
            (((hF_int_X k).sub (hint_g2.const_mul _)).sub (hint_cross.const_mul _))
            (hint_ξ2.const_mul _),
          integral_sub
            (f := fun ω ↦ F (X k ω) - (a (T + k) / 2) * ‖g₂ (X k ω)‖ ^ 2)
            (g := fun ω ↦ (a (T + k) - L * a (T + k) ^ 2) * ⟪g₂ (X k ω), ξ₂ (T + k) ω⟫_ℝ)
            ((hF_int_X k).sub (hint_g2.const_mul _)) (hint_cross.const_mul _),
          integral_sub (f := fun ω ↦ F (X k ω))
            (g := fun ω ↦ (a (T + k) / 2) * ‖g₂ (X k ω)‖ ^ 2)
            (hF_int_X k) (hint_g2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hcross_zero, mul_zero,
          sub_zero]
    rw [hrhs_eq] at hint_le
    have hvar_mul : (L / 2 * a (T + k) ^ 2) * (∫ ω, ‖ξ₂ (T + k) ω‖ ^ 2 ∂μ) ≤
        (L / 2) * a (T + k) ^ 2 * σ ^ 2 := by
      have hnn : 0 ≤ L / 2 * a (T + k) ^ 2 := by
        have hL0 := hsmooth.nonneg; positivity
      nlinarith [hξ₂_var k]
    linarith
  have htele : ∀ n : ℕ,
      (1 / 2) * ∑ k ∈ Finset.range n, a (T + k) * ∫ ω, ‖g₂ (X k ω)‖ ^ 2 ∂μ ≤
        (∫ ω, F (X 0 ω) ∂μ) - (∫ ω, F (X n ω) ∂μ) +
          (L / 2 * σ ^ 2) * ∑ k ∈ Finset.range n, a (T + k) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := hstep_ineq n
      linarith
  have hlow : Fmin ≤ ∫ ω, F (X N ω) ∂μ := by
    have h1 := integral_mono (integrable_const Fmin) (hF_int N) (fun ω ↦ hF_low (X N ω))
    simpa [integral_const] using h1
  have ht := htele N
  have hX0 : ∫ ω, F (X 0 ω) ∂μ =
      ∫ ω, F (hybridSgdIter T g₁ g₂ a (fun k ↦ ξ₁ k ω) (fun k ↦ ξ₂ k ω) (X₀ ω) T) ∂μ := by
    simp [X]
  linarith

/-- **Separation witness between pure biased training and the hybrid two-stage method**:
for $f(y; \theta) = \theta (\langle e_0, y \rangle + 1)$ on $\mathbb{R}^1$ at $x = 0$, $g(0) = 1$,
$\sigma > 0$, $K > 0$:
1. The exact loss $L_b(\theta) = (\theta - 1)^2$ has unique minimizer $\theta^* = 1$ with
   $L_b(1) = 0$.
2. The expected biased loss
   $\mathbb{E}[L_b^{\mathrm{biased}}(\theta)] = (\theta - 1)^2 + \frac{\sigma^2}{K}\theta^2$
   has unique minimizer $\theta_{\mathrm{biased}}^* = \frac{1}{1 + \sigma^2 / K} \neq 1$, creating a
   strictly positive biased plateau $L_b(\theta_{\mathrm{biased}}^*) > 0$.
3. Under deterministic expectation gradient descent with step size
   $a_k = \frac{1}{2(1 + \sigma^2/K)}$,
   pure biased training converges to the biased plateau $\theta_{\mathrm{biased}}^*$ (never reaching
   $\theta^* = 1$), whereas `hybridSgdIter` switching at any $T$ to the unbiased Stage-2 gradient
   converges to the exact minimizer $\theta^* = 1$ with $L_b(\theta^*) = 0$. -/
theorem biased_plateau_vs_hybrid_debiased_witness {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    (T : ℕ) (θ₀ : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y θ ↦ θ * (⟪e₀, y⟫_ℝ + 1)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let ν := iidGaussianBatchSpace (E := EuclideanSpace ℝ (Fin 1)) K σ
    let θStar : ℝ := 1
    let θBiased : ℝ := 1 / (1 + σ ^ 2 / K)
    let gBiased : ℝ → ℝ := fun θ ↦ deriv (fun t ↦ ∫ b, biasedBoundaryLoss f g 0 t b ∂ν) θ
    let gUnbiased : ℝ → ℝ := fun θ ↦ deriv (exactBoundaryLoss σ f g 0) θ
    let step : ℝ := 1 / (2 * (1 + σ ^ 2 / K))
    (exactBoundaryLoss σ f g 0 θStar = 0) ∧
      (0 < exactBoundaryLoss σ f g 0 θBiased) ∧
      (Tendsto (robbinsMonroIter gBiased (fun _ ↦ step) 0 θ₀) atTop (𝓝 θBiased)) ∧
      (Tendsto (hybridSgdIter T gBiased gUnbiased (fun _ ↦ step) 0 0 θ₀) atTop (𝓝 θStar)) := by
  intro e₀ f g ν θStar θBiased gBiased gUnbiased step
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hc_pos : 0 < σ ^ 2 / K := by positivity
  have hden_pos : 0 < 1 + σ ^ 2 / K := by linarith
  have hnorm_e0 : ‖e₀‖ = 1 := by simp [e₀]
  have hsm : ∀ t : ℝ, smoothedModel σ f t 0 = t := fun t ↦ by
    rw [smoothedModel_apply]
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y t) =
        fun y ↦ t + ⟪t • e₀, y⟫_ℝ := by
      ext y; simp [f, real_inner_smul_left]; ring
    rw [hfun, gaussianSmooth_const_add_inner]
    simp
  have hexact : ∀ t : ℝ, exactBoundaryLoss σ f g 0 t = (t - 1) ^ 2 := fun t ↦ by
    rw [exactBoundaryLoss_apply, hsm]
  have hbiased_int : ∀ t : ℝ, ∫ b, biasedBoundaryLoss f g 0 t b ∂ν =
      (t - 1) ^ 2 + (σ ^ 2 / K) * t ^ 2 := fun t ↦ by
    have hlaw0 : HasLaw (fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, δ₀⟫_ℝ)
        (gaussianReal 0 (⟨σ ^ 2 * ‖e₀‖ ^ 2, by positivity⟩ : ℝ≥0)) (centeredGaussian σ) :=
      ⟨(continuous_const.inner continuous_id).measurable.aemeasurable,
        map_inner_centeredGaussian_eq_gaussianReal σ e₀⟩
    have hf_lp : MemLp (fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ f (0 + δ₀) t) 2
        (centeredGaussian σ) := by
      have heq : (fun δ₀ ↦ f (0 + δ₀) t) = fun δ₀ ↦ t * ⟪e₀, δ₀⟫_ℝ + t := by
        ext δ₀; simp [f]; ring
      rw [heq]
      have hid : MemLp (id : ℝ → ℝ) 2
          (Measure.map (fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, δ₀⟫_ℝ) (centeredGaussian σ)) := by
        rw [hlaw0.map_eq]; exact memLp_id_gaussianReal 2
      exact ((MemLp.comp_of_map (g := id) hid hlaw0.aemeasurable).const_mul t).add (memLp_const t)
    have hv : ProbabilityTheory.variance (fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ f (0 + δ₀) t)
        (centeredGaussian σ) = t ^ 2 * σ ^ 2 := by
      have heq : (fun δ₀ ↦ f (0 + δ₀) t) = fun δ₀ ↦ t * ⟪e₀, δ₀⟫_ℝ + t := by
        ext δ₀; simp [f]; ring
      rw [heq, ProbabilityTheory.variance_add_const
        (X := fun δ₀ : EuclideanSpace ℝ (Fin 1) ↦ t * ⟪e₀, δ₀⟫_ℝ) (by fun_prop),
        ProbabilityTheory.variance_const_mul, variance_inner_centeredGaussian, hnorm_e0]
      ring
    rw [integral_biasedBoundaryLoss_eq hK
      (isIIDGaussianBatch_eval (E := EuclideanSpace ℝ (Fin 1)) K σ) f g 0 t hf_lp, hexact t, hv]
    ring
  have hgBiased_eq : ∀ t : ℝ, gBiased t = 2 * (1 + σ ^ 2 / K) * (t - θBiased) := fun t ↦ by
    have hfun : (fun s ↦ ∫ b, biasedBoundaryLoss f g 0 s b ∂ν) =
        fun s ↦ (s - 1) ^ 2 + (σ ^ 2 / K) * s ^ 2 := funext hbiased_int
    change deriv (fun s ↦ ∫ b, biasedBoundaryLoss f g 0 s b ∂ν) t = _
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 + (σ ^ 2 / K) * s ^ 2)
        (2 * (t - 1) + (σ ^ 2 / K) * (2 * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
        have hsub : (fun s : ℝ ↦ (s - 1) ^ 2) = fun s ↦ s ^ 2 - 2 * s + 1 := by ext s; ring
        rw [hsub]
        exact (((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 2)).add_const
          1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ (σ ^ 2 / K) * s ^ 2) ((σ ^ 2 / K) * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (σ ^ 2 / K)
      exact h1.add h2
    rw [hd.deriv]
    dsimp only [θBiased]
    field_simp [hden_pos.ne']
    ring
  have hgUnbiased_eq : ∀ t : ℝ, gUnbiased t = 2 * (t - θStar) := fun t ↦ by
    have hfun : exactBoundaryLoss σ f g 0 = fun s ↦ (s - 1) ^ 2 := funext hexact
    change deriv (exactBoundaryLoss σ f g 0) t = _
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
      have hsub : (fun s : ℝ ↦ (s - 1) ^ 2) = fun s ↦ s ^ 2 - 2 * s + 1 := by ext s; ring
      rw [hsub]
      exact (((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 2)).add_const
        1).congr_deriv (by ring)
    exact hd.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hexact]; simp [θStar]
  · rw [hexact]
    have hne : θBiased - 1 ≠ 0 := by
      dsimp only [θBiased]
      rw [div_sub_one hden_pos.ne']
      exact div_ne_zero (by linarith) hden_pos.ne'
    exact sq_pos_of_ne_zero hne
  · have hclosed : ∀ n : ℕ,
        robbinsMonroIter gBiased (fun _ ↦ step) 0 θ₀ n =
          θBiased + (0 : ℝ) ^ n * (θ₀ - θBiased) := by
      intro n
      induction n with
      | zero => simp [robbinsMonroIter_zero]
      | succ n ih =>
        rw [robbinsMonroIter_succ, ih, hgBiased_eq]
        dsimp only [step]
        simp only [Pi.zero_apply, add_zero, smul_eq_mul]
        field_simp [hden_pos.ne']
        ring
    rw [show robbinsMonroIter gBiased (fun _ ↦ step) 0 θ₀ =
        fun n ↦ θBiased + (0 : ℝ) ^ n * (θ₀ - θBiased) from funext hclosed]
    have hzero : Tendsto (fun n : ℕ ↦ (0 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one le_rfl zero_lt_one
    simpa using (tendsto_const_nhds.add (hzero.mul tendsto_const_nhds))
  · let yT := hybridSgdIter T gBiased gUnbiased (fun _ ↦ step) 0 0 θ₀ T
    let r : ℝ := 1 - 2 * step
    have hr_nn : 0 ≤ r := by
      dsimp only [r, step]
      have : 2 * (1 / (2 * (1 + σ ^ 2 / K))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      linarith
    have hr_lt : r < 1 := by
      dsimp only [r, step]
      have : 0 < 2 * (1 / (2 * (1 + σ ^ 2 / K))) := by positivity
      linarith
    have hclosed2 : ∀ n : ℕ,
        hybridSgdIter T gBiased gUnbiased (fun _ ↦ step) 0 0 θ₀ (T + n) =
          θStar + r ^ n * (yT - θStar) := by
      intro n
      induction n with
      | zero => simp [yT]
      | succ n ih =>
        rw [← Nat.add_assoc, hybridSgdIter_succ_ge (Nat.le_add_right T n), ih, hgUnbiased_eq]
        simp only [Pi.zero_apply, add_zero, smul_eq_mul, r]
        ring
    have hshift : Tendsto
        (fun n : ℕ ↦ hybridSgdIter T gBiased gUnbiased (fun _ ↦ step) 0 0 θ₀ (n + T))
        atTop (𝓝 θStar) := by
      have hconv : Tendsto (fun n : ℕ ↦ θStar + r ^ n * (yT - θStar)) atTop (𝓝 θStar) := by
        have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
        simpa using (tendsto_const_nhds.add (hp.mul tendsto_const_nhds))
      simpa only [Nat.add_comm, hclosed2] using hconv
    exact (tendsto_add_atTop_iff_nat T).mp hshift

end HybridSGD

end Papers.arxiv_2311_15283
