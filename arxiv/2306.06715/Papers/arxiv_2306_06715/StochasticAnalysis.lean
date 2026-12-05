module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2306_06715.IterateIndependence

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2306_06715.ConsensusContraction

/-!
# Stochastic Gradient Noise, Mixing Gram, and Server Sampling Expectations for FedDec

Establishes the stochastic expectation identities and variance bounds for FedDec
(`arXiv:2306.06715v1`) conditional on the iterate histories from
`Papers.arxiv_2306_06715.IterateIndependence`:
1. Weighted and uniform agent-averaged stochastic gradient noise variance bounds
   (`expected_weighted_grad_noise_sq_le`, `expected_avg_grad_noise_sq_le`) and cross-term
   orthogonality (`integral_inner_grad_noise_eq_zero`).
2. Expected peer-to-peer mixing quadratic-form identity via `expectedMixGram`
   (`integral_mixing_quad_eq_expectedMixGram`).
3. Uniform server-sampling unbiasedness (`integral_fedDecBroadcast_eq_fedDecAvg`,
   `integral_fedDecAvg_fedDecZ_eq`), cross-term orthogonality
   (`integral_inner_fedDecAvg_sub_eq_zero`), and variance (`integral_norm_fedDecAvg_sub_sq_eq`).

## Main declarations

- **Gradient noise & mixing Gram expectations**:
  - `Papers.arxiv_2306_06715.expected_weighted_grad_noise_sq_le`
  - `Papers.arxiv_2306_06715.expected_avg_grad_noise_sq_le`
  - `Papers.arxiv_2306_06715.integral_inner_grad_noise_eq_zero`
  - `Papers.arxiv_2306_06715.integral_mixing_quad_eq_expectedMixGram`
- **Server sampling expectations**:
  - `Papers.arxiv_2306_06715.integral_fedDecBroadcast_eq_fedDecAvg`
  - `Papers.arxiv_2306_06715.integral_fedDecAvg_fedDecZ_eq`
  - `Papers.arxiv_2306_06715.integral_inner_fedDecAvg_sub_eq_zero`
  - `Papers.arxiv_2306_06715.integral_norm_fedDecAvg_sub_sq_eq`

## Source correspondence

- `versions/arxiv/3_model_and_algorithm.tex` (lines 22–25 footnote, `\label{eq:bound_avg_sigma_2}`
  lines 98–102, `\label{eq:exp_oz_is_ox}` lines 118–123).
- `versions/arxiv/4_analysis.tex` (line 105).
- `versions/arxiv/8_A2_proofs.tex` (lines 9–23, 105–106, 157–160).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

/-! ### Internal Summation & Orthogonality Helpers -/

section Helpers

private lemma integrable_finset_sum_sa {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_sa {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μP = ∑ i ∈ s, ∫ ω, f i ω ∂μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μP := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq, integral_add (hf a (mem_insert_self a s)) (integrable_finset_sum_sa s hs),
      ih hs, sum_insert ha]

private lemma memLp_finset_sum_sa {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μP) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma norm_finset_sum_sq_real {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 =
      ∑ i ∈ s, ‖v i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc ∑ i ∈ s, ⟪v i, ∑ j ∈ s, v j⟫
      = ∑ i ∈ s, ∑ j ∈ s, ⟪v i, v j⟫ := sum_congr rfl fun i _ ↦ inner_sum _ _ _
    _ = ∑ i ∈ s, (‖v i‖ ^ 2 + ∑ j ∈ s.erase i, ⟪v i, v j⟫) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [← add_sum_erase s (fun j ↦ ⟪v i, v j⟫) hi, real_inner_self_eq_norm_sq]
    _ = ∑ i ∈ s, ‖v i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫ := sum_add_distrib

private lemma integral_sum_sq_of_orthog {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {D : ι → Ω → E}
    (hdiag : ∀ i ∈ s, Integrable (fun ω ↦ ‖D i ω‖ ^ 2) μP)
    (hcross_int : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Integrable (fun ω ↦ ⟪D i ω, D j ω⟫) μP)
    (hcross_zero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪D i ω, D j ω⟫ ∂μP = 0) :
    ∫ ω, ‖∑ i ∈ s, D i ω‖ ^ 2 ∂μP = ∑ i ∈ s, ∫ ω, ‖D i ω‖ ^ 2 ∂μP := by
  classical
  have hint_diag : Integrable (fun ω ↦ ∑ i ∈ s, ‖D i ω‖ ^ 2) μP :=
    integrable_finset_sum_sa s hdiag
  have hint_cross : Integrable (fun ω ↦ ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪D i ω, D j ω⟫) μP :=
    integrable_finset_sum_sa s fun i hi ↦ integrable_finset_sum_sa (s.erase i) fun j hj ↦
      hcross_int i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  have hzero : ∫ ω, (∑ i ∈ s, ∑ j ∈ s.erase i, ⟪D i ω, D j ω⟫) ∂μP = 0 := by
    rw [integral_finset_sum_sa s fun i hi ↦ integrable_finset_sum_sa (s.erase i) fun j hj ↦
      hcross_int i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [integral_finset_sum_sa (s.erase i) fun j hj ↦
      hcross_int i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm]
    exact sum_eq_zero fun j hj ↦
      hcross_zero i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  calc ∫ ω, ‖∑ i ∈ s, D i ω‖ ^ 2 ∂μP
      = ∫ ω, (∑ i ∈ s, ‖D i ω‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪D i ω, D j ω⟫) ∂μP :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ norm_finset_sum_sq_real s (D · ω))
    _ = ∫ ω, ∑ i ∈ s, ‖D i ω‖ ^ 2 ∂μP + 0 := by rw [integral_add hint_diag hint_cross, hzero]
    _ = ∑ i ∈ s, ∫ ω, ‖D i ω‖ ^ 2 ∂μP := by rw [add_zero, integral_finset_sum_sa s hdiag]

private lemma measurable_fedDecAvg_fn {d n : ℕ} :
    Measurable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ fedDecAvg n v) := by
  have heq : (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ fedDecAvg n v) =
      fun v ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, v i := funext fun v ↦ fedDecAvg_def n v
  rw [heq]
  exact (continuous_const_smul (n : ℝ)⁻¹).measurable.comp
    (Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i)

private lemma memLp_fedDecAvg_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {d n : ℕ} {X : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i : Fin n, MemLp (fun ω ↦ X ω i) 2 μP) :
    MemLp (fun ω ↦ fedDecAvg n (X ω)) 2 μP := by
  have heq : (fun ω ↦ fedDecAvg n (X ω)) = fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X ω i :=
    funext fun ω ↦ fedDecAvg_def n (X ω)
  rw [heq]
  exact (memLp_finset_sum_sa univ fun i _ ↦ hX i).const_smul (n : ℝ)⁻¹

private lemma measurable_eval_fin {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] {n : ℕ} :
    Measurable (fun p : (Fin n → α) × Fin n ↦ p.1 p.2) := by
  have heq : (fun p : (Fin n → α) × Fin n ↦ p.1 p.2) =
      fun p ↦ ∑ i : Fin n, ((Prod.snd ⁻¹' {i}) : Set ((Fin n → α) × Fin n)).indicator
        (fun q : (Fin n → α) × Fin n ↦ q.1 i) p := by
    ext ⟨x, j⟩
    rw [sum_eq_single j]
    · simp
    · intro i _ hi; simp [Set.indicator_of_notMem, hi.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum univ fun i _ ↦ ?_
  exact ((measurable_pi_apply i).comp measurable_fst).indicator
    (measurable_snd (measurableSet_singleton i))

end Helpers

/-! ### Section 1: Stochastic Gradient Noise and Mixing Quadratic Form Expectations -/

section GradientNoiseAndMixing

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μP : Measure Ω} {d n K : ℕ}

/-- Non-uniformly weighted stochastic gradient noise variance bound
(`3_model_and_algorithm.tex:22-25` footnote): for any agent weights `p : Fin n → ℝ`,
`𝔼[‖∑ᵢ pᵢ • (∇Fᵢ(zᵢᵗ) - ∇Fᵢ(zᵢᵗ, ξᵢᵗ))‖²] ≤ ∑ᵢ pᵢ² σᵢ²`. -/
theorem expected_weighted_grad_noise_sq_le [IsProbabilityMeasure μP]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ} (p : Fin n → ℝ)
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖∑ i : Fin n, p i •
      (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))‖ ^ 2) μP ∧
    ∫ ω, ‖∑ i : Fin n, p i •
      (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))‖ ^ 2 ∂μP ≤
      ∑ i : Fin n, (p i) ^ 2 * (σ i) ^ 2 := by
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var t
  have hZ_meas := measurable_fedDecZ H z₁ hgrad_meas hW_meas hξ_meas hS_meas η t
  let D : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    p i • (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
      gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))
  have hD_L2 : ∀ i : Fin n, MemLp (D i) 2 μP := fun i ↦
    ((memLp_gradient_comp (hF_smooth i) (hmem.1 i)).sub (hmem.2.2 ht i)).const_smul (p i)
  have hsum_L2 : MemLp (fun ω ↦ ∑ i : Fin n, D i ω) 2 μP :=
    memLp_finset_sum_sa univ fun i _ ↦ hD_L2 i
  have hdiag_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖D i ω‖ ^ 2) μP := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hD_L2 i).aestronglyMeasurable).mp (hD_L2 i)
  have hdiag_le : ∀ i : Fin n, ∫ ω, ‖D i ω‖ ^ 2 ∂μP ≤ (p i) ^ 2 * (σ i) ^ 2 := fun i ↦ by
    have hind := (indepFun_fedDecZ_batch H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep t
      i).comp (measurable_pi_apply i) measurable_id
    have hbound := (memLp_two_of_indepFun_sub_sq_le hind ((measurable_pi_apply i).comp hZ_meas)
      (hξ_meas t i) (hgrad_meas i) (hF_smooth i).continuous_grad.measurable
      (memLp_gradient_comp (hF_smooth i) (hmem.1 i)) (hgrad_pt_L2 t ht i)
      (sq_nonneg (σ i)) (hgrad_var t ht i)).2
    have heq : (fun ω ↦ ‖D i ω‖ ^ 2) = fun ω ↦
        (p i) ^ 2 * ‖gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω) -
          gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i)‖ ^ 2 := by
      ext ω
      dsimp only [D]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg (p i))
  have hcross : ∀ i j : Fin n, i ≠ j →
      Integrable (fun ω ↦ ⟪D i ω, D j ω⟫) μP ∧ ∫ ω, ⟪D i ω, D j ω⟫ ∂μP = 0 := fun i j hij ↦ by
    have hind_pair := indepFun_fedDecZ_batch_pair H z₁ hgrad_meas hW_meas hξ_meas hS_meas η
      h_indep t hij
    let P1 := (Fin n → EuclideanSpace ℝ (Fin d)) × Ξ
    let u : P1 → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ p i • (gradient (F i) (q.1 i) - gradEst i (q.1 i) q.2)
    let v : P1 → Ξ → EuclideanSpace ℝ (Fin d) :=
      fun q ξj ↦ p j • (gradient (F j) (q.1 j) - gradEst j (q.1 j) ξj)
    have hu_meas : Measurable u := by
      have hf1 : Measurable (fun q : P1 ↦ q.1 i) :=
        (measurable_pi_apply i).comp (@measurable_fst _ Ξ _ _)
      have h1 : Measurable (fun q : P1 ↦ gradient (F i) (q.1 i)) :=
        (hF_smooth i).continuous_grad.measurable.comp hf1
      have h2 : Measurable (fun q : P1 ↦ gradEst i (q.1 i) q.2) :=
        (hgrad_meas i).comp (hf1.prodMk (@measurable_snd (Fin n → EuclideanSpace ℝ (Fin d)) Ξ _ _))
      exact (continuous_const_smul (p i)).measurable.comp (h1.sub h2)
    have hv_meas : Measurable (Function.uncurry v) := by
      have hf1 : Measurable (fun q : P1 × Ξ ↦ q.1.1 j) :=
        (measurable_pi_apply j).comp
          ((@measurable_fst _ Ξ _ _).comp (@measurable_fst P1 Ξ _ _))
      have h1 : Measurable (fun q : P1 × Ξ ↦ gradient (F j) (q.1.1 j)) :=
        (hF_smooth j).continuous_grad.measurable.comp hf1
      have h2 : Measurable (fun q : P1 × Ξ ↦ gradEst j (q.1.1 j) q.2) :=
        (hgrad_meas j).comp (hf1.prodMk (@measurable_snd P1 Ξ _ _))
      exact (continuous_const_smul (p j)).measurable.comp (h1.sub h2)
    have hv_pt_int : ∀ q, Integrable (fun ω ↦ v q (ξ t j ω)) μP := fun q ↦
      ((integrable_const _).sub
        ((hgrad_pt_L2 t ht j (q.1 j)).integrable one_le_two)).smul (p j)
    have hv_zero : ∀ q, ∫ ω, v q (ξ t j ω) ∂μP = 0 := fun q ↦ by
      change ∫ ω, p j • (gradient (F j) (q.1 j) - gradEst j (q.1 j) (ξ t j ω)) ∂μP = 0
      rw [integral_smul,
        integral_sub (integrable_const _) ((hgrad_pt_L2 t ht j (q.1 j)).integrable one_le_two),
        integral_const, probReal_univ, one_smul, hgrad_unbiased t ht j (q.1 j), sub_self,
        smul_zero]
    exact integral_inner_eq_zero_of_indepFun hind_pair (hZ_meas.prodMk (hξ_meas t i))
      (hξ_meas t j) hu_meas (hD_L2 i) hv_meas (hD_L2 j) hv_pt_int hv_zero
  refine ⟨(memLp_two_iff_integrable_sq_norm hsum_L2.aestronglyMeasurable).mp hsum_L2, ?_⟩
  rw [integral_sum_sq_of_orthog univ (fun i _ ↦ hdiag_int i)
    (fun i _ j _ hij ↦ (hcross i j hij).1) (fun i _ j _ hij ↦ (hcross i j hij).2)]
  exact sum_le_sum fun i _ ↦ hdiag_le i

/-- Averaged stochastic gradient noise variance bound (`\eqref{eq:bound_avg_sigma_2}`,
`3_model_and_algorithm.tex:98-100`):
`𝔼[‖n⁻¹ ∑ᵢ (∇Fᵢ(zᵢᵗ) - ∇Fᵢ(zᵢᵗ, ξᵢᵗ))‖²] ≤ σ̄² / n`. -/
theorem expected_avg_grad_noise_sq_le [IsProbabilityMeasure μP]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
      (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))‖ ^ 2) μP ∧
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
      (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))‖ ^ 2 ∂μP ≤
      fedDecAvgSigmaSq σ / (n : ℝ) := by
  have hw := expected_weighted_grad_noise_sq_le H z₁ hF_smooth hgrad_meas hW_meas hW_ds hξ_meas
    hS_meas η h_indep (fun _ : Fin n ↦ (n : ℝ)⁻¹) hgrad_pt_L2 hgrad_unbiased hgrad_var ht
  have hfun : (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
          gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))‖ ^ 2) =
      fun ω ↦ ‖∑ i : Fin n, (n : ℝ)⁻¹ •
        (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
          gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))‖ ^ 2 := by
    ext ω; rw [smul_sum]
  rw [hfun]
  refine ⟨hw.1, hw.2.trans_eq ?_⟩
  rw [← mul_sum, fedDecAvgSigmaSq_def, div_eq_mul_inv]
  ring

/-- Orthogonality of any $L^2$ function of `fedDecZ t` against the averaged stochastic gradient
noise at round `t` (`8_A2_proofs.tex:10-22`). -/
theorem integral_inner_grad_noise_eq_zero [IsProbabilityMeasure μP]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 1 ≤ t)
    {u : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hu_meas : Measurable u)
    (hu_L2 : MemLp (fun ω ↦ u (fedDecZ H z₁ gradEst W ξ S η t ω)) 2 μP) :
    Integrable (fun ω ↦ ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω),
      (n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))⟫) μP ∧
    ∫ ω, ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω),
      (n : ℝ)⁻¹ • ∑ i : Fin n, (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))⟫ ∂μP = 0 := by
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var t
  have hZ_meas := measurable_fedDecZ H z₁ hgrad_meas hW_meas hξ_meas hS_meas η t
  let D : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
      gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)
  have hterm : ∀ i : Fin n,
      Integrable (fun ω ↦ ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω), D i ω⟫) μP ∧
      ∫ ω, ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω), D i ω⟫ ∂μP = 0 := fun i ↦ by
    let P1 := (Fin n → EuclideanSpace ℝ (Fin d)) × Ξ
    let v : (Fin n → EuclideanSpace ℝ (Fin d)) → Ξ → EuclideanSpace ℝ (Fin d) :=
      fun z ξi ↦ gradient (F i) (z i) - gradEst i (z i) ξi
    have hv_meas : Measurable (Function.uncurry v) := by
      have hf1 : Measurable (fun p : P1 ↦ p.1 i) :=
        (measurable_pi_apply i).comp (@measurable_fst _ Ξ _ _)
      have h1 : Measurable (fun p : P1 ↦ gradient (F i) (p.1 i)) :=
        (hF_smooth i).continuous_grad.measurable.comp hf1
      have h2 : Measurable (fun p : P1 ↦ gradEst i (p.1 i) p.2) :=
        (hgrad_meas i).comp (hf1.prodMk (@measurable_snd (Fin n → EuclideanSpace ℝ (Fin d)) Ξ _ _))
      exact h1.sub h2
    have hv_zero : ∀ z, ∫ ω, v z (ξ t i ω) ∂μP = 0 := fun z ↦ by
      change ∫ ω, (gradient (F i) (z i) - gradEst i (z i) (ξ t i ω)) ∂μP = 0
      rw [integral_sub (integrable_const _) ((hgrad_pt_L2 t ht i (z i)).integrable one_le_two),
        integral_const, probReal_univ, one_smul, hgrad_unbiased t ht i (z i), sub_self]
    exact integral_inner_eq_zero_of_indepFun
      (indepFun_fedDecZ_batch H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep t i)
      hZ_meas (hξ_meas t i) hu_meas hu_L2 hv_meas
      ((memLp_gradient_comp (hF_smooth i) (hmem.1 i)).sub (hmem.2.2 ht i))
      (fun z ↦ (integrable_const _).sub ((hgrad_pt_L2 t ht i (z i)).integrable one_le_two))
      hv_zero
  have heq : (fun ω ↦ ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω),
        (n : ℝ)⁻¹ • ∑ i : Fin n, D i ω⟫) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω), D i ω⟫ := by
    ext ω; rw [real_inner_smul_right, inner_sum]
  rw [heq]
  refine ⟨(integrable_finset_sum_sa univ fun i _ ↦ (hterm i).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finset_sum_sa univ fun i _ ↦ (hterm i).1,
    sum_eq_zero fun i _ ↦ (hterm i).2, mul_zero]

/-- Expected consensus-error quadratic form across a peer-to-peer mixing step
(`8_A2_proofs.tex:105-106`):
`𝔼[∑ᵢ ‖xᵢ^{s+1} - x̄^{s+1}‖²] = 𝔼[∑_c y_cᵀ 𝔼[W₁ W₁ᵀ] y_c]`,
where `y_c(j) = (x_j^{s+1/2} - x̄^{s+1/2})_c`. -/
theorem integral_mixing_quad_eq_expectedMixGram [IsProbabilityMeasure μP]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {s : ℕ} (hs : 1 ≤ s) :
    ∫ ω, ∑ i : Fin n,
      ‖fedDecX H z₁ gradEst W ξ S η (s + 1) ω i -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (s + 1) ω)‖ ^ 2 ∂μP =
    ∫ ω, ∑ c : Fin d,
      (let y : Fin n → ℝ := fun j ↦
        (fedDecXHalfAt H z₁ gradEst W ξ S η s ω j).ofLp c -
          (fedDecAvg n (fedDecXHalfAt H z₁ gradEst W ξ S η s ω)).ofLp c
      y ⬝ᵥ (expectedMixGram μP (W 1) *ᵥ y)) ∂μP := by
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var s
  let XHalf : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fedDecXHalfAt H z₁ gradEst W ξ S η s
  let Y : Ω → Fin d → Fin n → ℝ := fun ω c j ↦
    (XHalf ω j).ofLp c - (fedDecAvg n (XHalf ω)).ofLp c
  let Mhat : Matrix (Fin n) (Fin n) ℝ := expectedMixGram μP (W 1)
  have hXHalf_L2 : ∀ j : Fin n, MemLp (fun ω ↦ XHalf ω j) 2 μP := fun j ↦ by
    have heq : (fun ω ↦ XHalf ω j) = fun ω ↦ fedDecZ H z₁ gradEst W ξ S η s ω j -
        η s • gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω) :=
      funext fun ω ↦ fedDecXHalfAt_def H z₁ gradEst W ξ S η s ω j
    rw [heq]; exact (hmem.1 j).sub ((hmem.2.2 hs j).const_smul (η s))
  have hAvg_L2 : MemLp (fun ω ↦ fedDecAvg n (XHalf ω)) 2 μP := memLp_fedDecAvg_of_memLp hXHalf_L2
  have hXHalf_meas : Measurable XHalf := by
    have hZ_meas := measurable_fedDecZ H z₁ hgrad_meas hW_meas hξ_meas hS_meas η s
    rw [measurable_pi_iff]; intro j; simp only [XHalf, fedDecXHalfAt_def]
    have hz_j := (measurable_pi_apply j).comp hZ_meas
    exact hz_j.sub ((continuous_const_smul (η s)).measurable.comp
      ((hgrad_meas j).comp (hz_j.prodMk (hξ_meas s j))))
  have hY_meas : ∀ c : Fin d, ∀ j : Fin n, Measurable (fun ω ↦ Y ω c j) := fun c j ↦ by
    have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c) :=
      (measurable_pi_apply c).comp (WithLp.measurable_ofLp 2 _)
    exact (hcoord.comp ((measurable_pi_apply j).comp hXHalf_meas)).sub
      (hcoord.comp (measurable_fedDecAvg_fn.comp hXHalf_meas))
  have hY_L2 : ∀ c : Fin d, ∀ j : Fin n, MemLp (fun ω ↦ Y ω c j) 2 μP := fun c j ↦
    ((hXHalf_L2 j).sub hAvg_L2).norm.mono' (hY_meas c j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (XHalf ω j - fedDecAvg n (XHalf ω)) c)
  have hpt_eq : ∀ ω : Ω,
      ∑ i : Fin n, ‖fedDecX H z₁ gradEst W ξ S η (s + 1) ω i -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (s + 1) ω)‖ ^ 2 =
      ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
        (Y ω c j * Y ω c k) * (W s ω * (W s ω)ᵀ) j k := fun ω ↦ by
    rw [fedDecX_succ (H := H) z₁ gradEst W ξ S η hs ω,
      sum_norm_fedDecMix_sub_avg_sq_eq (hW_symm s hs ω) (hW_ds s hs ω) (XHalf ω)]
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, mul_sum, Y, XHalf]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  have hYprod_int : ∀ c : Fin d, ∀ j k : Fin n,
      Integrable (fun ω ↦ Y ω c j * Y ω c k) μP := fun c j k ↦ by
    have hdom_int : Integrable (fun ω ↦ (‖Y ω c j‖ ^ 2 + ‖Y ω c k‖ ^ 2) / 2) μP :=
      (((memLp_two_iff_integrable_sq_norm (hY_L2 c j).aestronglyMeasurable).mp (hY_L2 c j)).add
        ((memLp_two_iff_integrable_sq_norm (hY_L2 c k).aestronglyMeasurable).mp
          (hY_L2 c k))).div_const 2
    refine hdom_int.mono' ((hY_meas c j).mul (hY_meas c k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]; have hsq : 0 ≤ (‖Y ω c j‖ - ‖Y ω c k‖) ^ 2 := sq_nonneg _; linarith
  have hGram_meas : ∀ t : ℕ, ∀ j k : Fin n,
      Measurable (fun ω ↦ (W t ω * (W t ω)ᵀ) j k) := fun t j k ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum univ fun l _ ↦ (hW_meas t j l).mul (hW_meas t k l)
  have hGram_int : ∀ j k : Fin n, Integrable (fun ω ↦ (W s ω * (W s ω)ᵀ) j k) μP := fun j k ↦ by
    have hprod_ds : ∀ ω, W s ω * (W s ω)ᵀ ∈ doublyStochastic ℝ (Fin n) := fun ω ↦
      Submonoid.mul_mem _ (hW_ds s hs ω) (transpose_mem_doublyStochastic_iff.mpr (hW_ds s hs ω))
    refine Integrable.of_bound (hGram_meas s j k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic (hprod_ds ω))]
    exact le_one_of_mem_doublyStochastic (hprod_ds ω)
  have hφ2_meas : ∀ j k : Fin n,
      Measurable (fun M : Fin n → Fin n → ℝ ↦ ∑ l : Fin n, M j l * M k l) := fun j k ↦
    Finset.measurable_sum univ fun l _ ↦
      (show Measurable fun M : Fin n → Fin n → ℝ ↦ M j l from
        (measurable_pi_apply l).comp (measurable_pi_apply j)).mul
      (show Measurable fun M : Fin n → Fin n → ℝ ↦ M k l from
        (measurable_pi_apply l).comp (measurable_pi_apply k))
  have hGram_eq : ∀ j k : Fin n,
      ∫ ω, (W s ω * (W s ω)ᵀ) j k ∂μP = Mhat j k := fun j k ↦ by
    dsimp only [Mhat]
    rw [expectedMixGram_apply]
    exact ((hW_iid s hs).comp (hφ2_meas j k)).integral_eq
  have hind_W := indepFun_fedDecXHalfAt_mix H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep s
  have hterm_indep : ∀ c : Fin d, ∀ j k : Fin n,
      IndepFun (fun ω ↦ Y ω c j * Y ω c k) (fun ω ↦ (W s ω * (W s ω)ᵀ) j k) μP := fun c j k ↦ by
    have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c) :=
      (measurable_pi_apply c).comp (WithLp.measurable_ofLp 2 _)
    have hφ1 : Measurable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((v j).ofLp c - (fedDecAvg n v).ofLp c) * ((v k).ofLp c - (fedDecAvg n v).ofLp c)) :=
      ((hcoord.comp (measurable_pi_apply j)).sub (hcoord.comp measurable_fedDecAvg_fn)).mul
        ((hcoord.comp (measurable_pi_apply k)).sub (hcoord.comp measurable_fedDecAvg_fn))
    exact hind_W.comp hφ1 (hφ2_meas j k)
  have hterm_int : ∀ c : Fin d, ∀ j k : Fin n,
      Integrable (fun ω ↦ (Y ω c j * Y ω c k) * (W s ω * (W s ω)ᵀ) j k) μP := fun c j k ↦
    (hterm_indep c j k).integrable_mul (hYprod_int c j k) (hGram_int j k)
  have hrhs_pt : ∀ ω : Ω,
      ∑ c : Fin d, (Y ω c ⬝ᵥ (Mhat *ᵥ Y ω c)) =
      ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
        (Y ω c j * Y ω c k) * (Mhat j k) := fun ω ↦ by
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  have hrhs_sum : ∫ ω, ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
        (Y ω c j * Y ω c k) * (Mhat j k) ∂μP =
      ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
        ∫ ω, (Y ω c j * Y ω c k) * (Mhat j k) ∂μP := by
    let fTerm : Fin d → Fin n → Fin n → Ω → ℝ := fun c j k ω ↦ (Y ω c j * Y ω c k) * (Mhat j k)
    have hfTerm : ∀ c j k, Integrable (fTerm c j k) μP := fun c j k ↦
      (hYprod_int c j k).mul_const (Mhat j k)
    change ∫ ω, ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n, fTerm c j k ω ∂μP =
      ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n, ∫ ω, fTerm c j k ω ∂μP
    rw [integral_finset_sum_sa univ fun c _ ↦ integrable_finset_sum_sa univ fun j _ ↦
      integrable_finset_sum_sa univ fun k _ ↦ hfTerm c j k]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [integral_finset_sum_sa univ fun j _ ↦
      integrable_finset_sum_sa univ fun k _ ↦ hfTerm c j k]
    exact sum_congr rfl fun j _ ↦ integral_finset_sum_sa univ fun k _ ↦ hfTerm c j k
  calc ∫ ω, ∑ i : Fin n,
          ‖fedDecX H z₁ gradEst W ξ S η (s + 1) ω i -
            fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (s + 1) ω)‖ ^ 2 ∂μP
      = ∫ ω, ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
          (Y ω c j * Y ω c k) * (W s ω * (W s ω)ᵀ) j k ∂μP :=
        integral_congr_ae (Filter.Eventually.of_forall hpt_eq)
    _ = ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
          ∫ ω, (Y ω c j * Y ω c k) * (W s ω * (W s ω)ᵀ) j k ∂μP := by
        rw [integral_finset_sum_sa univ fun c _ ↦ integrable_finset_sum_sa univ fun j _ ↦
          integrable_finset_sum_sa univ fun k _ ↦ hterm_int c j k]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [integral_finset_sum_sa univ fun j _ ↦
          integrable_finset_sum_sa univ fun k _ ↦ hterm_int c j k]
        exact sum_congr rfl fun j _ ↦ integral_finset_sum_sa univ fun k _ ↦ hterm_int c j k
    _ = ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
          ∫ ω, (Y ω c j * Y ω c k) * (Mhat j k) ∂μP := by
        refine sum_congr rfl fun c _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
        rw [(hterm_indep c j k).integral_fun_mul_eq_mul_integral
          ((hY_meas c j).mul (hY_meas c k)).aestronglyMeasurable
          (hGram_meas s j k).aestronglyMeasurable, hGram_eq j k, integral_mul_const]
    _ = ∫ ω, ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n,
          (Y ω c j * Y ω c k) * (Mhat j k) ∂μP := hrhs_sum.symm
    _ = ∫ ω, ∑ c : Fin d, (Y ω c ⬝ᵥ (Mhat *ᵥ Y ω c)) ∂μP :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hrhs_pt ω).symm)

end GradientNoiseAndMixing

/-! ### Section 2: Server Sampling Unbiasedness, Orthogonality, and Variance -/

section ServerSampling

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μP : Measure Ω} {d n K : ℕ}

private lemma integral_eval_indep_unif {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure μP] {X : Ω → α} {Sl : Ω → Fin n}
    (hXSl : IndepFun X Sl μP) (hSl : Measurable Sl)
    (hSl_unif : ∀ i : Fin n, (μP (Sl ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    {g : α → Fin n → E} (hg : ∀ i : Fin n, Integrable (fun ω ↦ g (X ω) i) μP)
    (hg_meas : ∀ i : Fin n, Measurable (fun x ↦ g x i)) :
    Integrable (fun ω ↦ g (X ω) (Sl ω)) μP ∧
      ∫ ω, g (X ω) (Sl ω) ∂μP = (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, g (X ω) i ∂μP := by
  have hdecomp : (fun ω ↦ g (X ω) (Sl ω)) =
      fun ω ↦ ∑ i : Fin n, ((Sl ⁻¹' {i}).indicator (1 : Ω → ℝ) ω) • g (X ω) i := by
    ext ω; rw [sum_eq_single (Sl ω)]
    · simp
    · intro i _ hi; simp [Set.indicator_of_notMem, hi.symm]
    · intro h; exact absurd (mem_univ _) h
  have hind_i : ∀ i : Fin n,
      IndepFun (fun ω ↦ (Sl ⁻¹' {i}).indicator (1 : Ω → ℝ) ω) (fun ω ↦ g (X ω) i) μP :=
    fun i ↦ hXSl.symm.comp
      ((@measurable_const ℝ (Fin n) _ _ 1).indicator (measurableSet_singleton i)) (hg_meas i)
  have hind_meas : ∀ i : Fin n,
      Measurable (fun ω ↦ (Sl ⁻¹' {i}).indicator (1 : Ω → ℝ) ω) := fun i ↦
    (@measurable_const ℝ Ω _ _ 1).indicator (hSl (measurableSet_singleton i))
  have hterm_int : ∀ i : Fin n,
      Integrable (fun ω ↦ ((Sl ⁻¹' {i}).indicator (1 : Ω → ℝ) ω) • g (X ω) i) μP := fun i ↦
    (hind_i i).integrable_smul
      ((integrable_const (1 : ℝ)).indicator (hSl (measurableSet_singleton i))) (hg i)
  rw [hdecomp]
  refine ⟨integrable_finset_sum_sa univ fun i _ ↦ hterm_int i, ?_⟩
  rw [integral_finset_sum_sa univ fun i _ ↦ hterm_int i, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hone : ∫ ω, (Sl ⁻¹' {i}).indicator (1 : Ω → ℝ) ω ∂μP = (n : ℝ)⁻¹ := by
    rw [show (fun ω ↦ (Sl ⁻¹' {i}).indicator (1 : Ω → ℝ) ω) = (Sl ⁻¹' {i}).indicator 1 from rfl,
      integral_indicator_one (hSl (measurableSet_singleton i)), Measure.real_def, hSl_unif i]
  rw [(hind_i i).integral_fun_smul_eq_smul_integral (hind_meas i).aestronglyMeasurable
    (hg i).aestronglyMeasurable, hone]

private lemma sum_sub_fedDecAvg_eq_zero [NeZero n] (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (x i - fedDecAvg n x) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sum_sub_distrib, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, fedDecAvg_def,
    smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]

/-- Conditional server-sampling unbiasedness for any fixed agent vector `x`
(`\eqref{eq:exp_oz_is_ox}`, `3_model_and_algorithm.tex:118-123`):
`𝔼_{S_t}[fedDecAvg n (fedDecBroadcast K H (S t ·) t x)] = fedDecAvg n x`. -/
theorem integral_fedDecBroadcast_eq_fedDecAvg [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H t : ℕ) {S_t : Fin K → Ω → Fin n}
    (hS_meas : ∀ l, Measurable (S_t l))
    (hS_unif : H ∣ t → ∀ l (i : Fin n), (μP (S_t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, fedDecAvg n (fedDecBroadcast K H (fun l ↦ S_t l ω) t x) ∂μP = fedDecAvg n x := by
  by_cases hdvd : H ∣ t
  · have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    have hpt : ∀ ω : Ω, fedDecAvg n (fedDecBroadcast K H (fun l ↦ S_t l ω) t x) =
        (K : ℝ)⁻¹ • ∑ l : Fin K, x (S_t l ω) := fun ω ↦ by
      have hfun : fedDecBroadcast K H (fun l ↦ S_t l ω) t x =
          fun _ ↦ (K : ℝ)⁻¹ • ∑ l : Fin K, x (S_t l ω) :=
        funext (fedDecBroadcast_of_dvd _ hdvd x)
      rw [hfun, fedDecAvg_const]
    have hl : ∀ l : Fin K, Integrable (fun ω ↦ x (S_t l ω)) μP ∧
        ∫ ω, x (S_t l ω) ∂μP = fedDecAvg n x := fun l ↦ by
      have hres := integral_eval_indep_unif (indepFun_const_left () (S_t l)) (hS_meas l)
        (hS_unif hdvd l) (g := fun (_ : Unit) i ↦ x i) (fun i ↦ integrable_const (x i))
        (fun _ ↦ measurable_const)
      refine ⟨hres.1, ?_⟩
      rw [hres.2]
      simp only [integral_const, probReal_univ, one_smul, fedDecAvg_def]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_smul,
      integral_finset_sum_sa univ fun l _ ↦ (hl l).1]
    simp only [fun l ↦ (hl l).2, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hK0, one_smul]
  · have hpt : ∀ ω : Ω, fedDecAvg n (fedDecBroadcast K H (fun l ↦ S_t l ω) t x) =
        fedDecAvg n x := fun ω ↦ by
      have hfun : fedDecBroadcast K H (fun l ↦ S_t l ω) t x = x :=
        funext (fedDecBroadcast_of_not_dvd _ hdvd x)
      rw [hfun]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const, probReal_univ,
      one_smul]

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private lemma fedDecAvg_fedDecZ_of_dvd [NeZero n]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ → Fin n → Ω → Ξ)
    (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    (hdvd : H ∣ m + 1) (ω : Ω) :
    fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) =
      (K : ℝ)⁻¹ • ∑ l : Fin K,
        fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) := by
  have hfun : fedDecZ H z₁ gradEst W ξ S η (m + 1) ω =
      fun _ ↦ (K : ℝ)⁻¹ • ∑ l : Fin K,
        fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) := by
    ext i; rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η hm1 ω, fedDecBroadcast_of_dvd _ hdvd]
  rw [hfun, fedDecAvg_const]

/-- Server sampling unbiasedness (`\eqref{eq:exp_oz_is_ox}`, `3_model_and_algorithm.tex:118-123`):
for `2 ≤ t`, `𝔼[z̄ᵗ] = 𝔼[x̄ᵗ]`. -/
theorem integral_fedDecAvg_fedDecZ_eq [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 2 ≤ t) :
    ∫ ω, fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) ∂μP =
    ∫ ω, fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω) ∂μP := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  by_cases hdvd : H ∣ m + 1
  · have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
      hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var (m + 1)
    have hX_int : ∀ i : Fin n,
        Integrable (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 1) ω i) μP := fun i ↦
      (hmem.2.1 i).integrable one_le_two
    have hZ_eq : ∀ ω : Ω, fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) =
        (K : ℝ)⁻¹ • ∑ l : Fin K,
          fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) := fun ω ↦
      fedDecAvg_fedDecZ_of_dvd H z₁ gradEst W ξ S η hm1 hdvd ω
    have hl_eval : ∀ l : Fin K,
        Integrable (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω)) μP ∧
        ∫ ω, fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) ∂μP =
          ∫ ω, fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) ∂μP := fun l ↦ by
      have hind := indepFun_fedDecX_server H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep
        (m + 1) l
      have hres := integral_eval_indep_unif hind (hS_meas (m + 1) l)
        (hS_unif (m + 1) ht hdvd l) (g := fun (x : Fin n → EuclideanSpace ℝ (Fin d)) i ↦ x i)
        hX_int (fun i ↦ measurable_pi_apply i)
      refine ⟨hres.1, ?_⟩
      rw [hres.2, ← integral_finset_sum_sa univ fun i _ ↦ hX_int i, ← integral_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (fedDecAvg_def n _).symm)
    calc ∫ ω, fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) ∂μP
        = (K : ℝ)⁻¹ • ∑ l : Fin K,
            ∫ ω, fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) ∂μP := by
          rw [integral_congr_ae (Filter.Eventually.of_forall hZ_eq), integral_smul,
            integral_finset_sum_sa univ fun l _ ↦ (hl_eval l).1]
      _ = (K : ℝ)⁻¹ • ∑ _l : Fin K,
            ∫ ω, fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) ∂μP := by
          congr 1; exact sum_congr rfl fun l _ ↦ (hl_eval l).2
      _ = ∫ ω, fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) ∂μP := by
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
          rw [sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ hK0, one_smul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hZX : fedDecZ H z₁ gradEst W ξ S η (m + 1) ω =
        fedDecX H z₁ gradEst W ξ S η (m + 1) ω := by
      ext i; rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η hm1 ω, fedDecBroadcast_of_not_dvd _ hdvd]
    rw [hZX]

/-- Server sampling orthogonality (`4_analysis.tex:105`): for `2 ≤ t`,
`𝔼[⟪z̄ᵗ - x̄ᵗ, x̄ᵗ - z*⟫] = 0`. -/
theorem integral_inner_fedDecAvg_sub_eq_zero [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (z₁ zStar : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 2 ≤ t) :
    Integrable (fun ω ↦ ⟪fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) -
      fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω),
      fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω) - zStar⟫) μP ∧
    ∫ ω, ⟪fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) -
      fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω),
      fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω) - zStar⟫ ∂μP = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  by_cases hdvd : H ∣ m + 1
  · have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
      hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var (m + 1)
    have hX_meas := measurable_fedDecX H z₁ hgrad_meas hW_meas hξ_meas hS_meas η (m + 1)
    have hAvgX_L2 := memLp_fedDecAvg_of_memLp hmem.2.1
    let u : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ fedDecAvg n x - zStar
    let v : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → EuclideanSpace ℝ (Fin d) :=
      fun x j ↦ x j - fedDecAvg n x
    have hu_meas : Measurable u := measurable_fedDecAvg_fn.sub measurable_const
    have hv_meas : Measurable (Function.uncurry v) :=
      measurable_eval_fin.sub
        (measurable_fedDecAvg_fn.comp (@measurable_fst (Fin n → EuclideanSpace ℝ (Fin d))
          (Fin n) _ _))
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    have hterm : ∀ l : Fin K,
        Integrable (fun ω ↦ ⟪u (fedDecX H z₁ gradEst W ξ S η (m + 1) ω),
          v (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) (S (m + 1) l ω)⟫) μP ∧
        ∫ ω, ⟪u (fedDecX H z₁ gradEst W ξ S η (m + 1) ω),
          v (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) (S (m + 1) l ω)⟫ ∂μP = 0 := fun l ↦ by
      have hv_L2 : MemLp (fun ω ↦
          v (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) (S (m + 1) l ω)) 2 μP :=
        (memLp_finset_sum_sa univ fun i _ ↦ ((hmem.2.1 i).sub hAvgX_L2).norm).mono'
          (hv_meas.comp (hX_meas.prodMk (hS_meas (m + 1) l))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦
            single_le_sum (f := fun i ↦ ‖fedDecX H z₁ gradEst W ξ S η (m + 1) ω i -
              fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω)‖)
              (fun _ _ ↦ norm_nonneg _) (mem_univ (S (m + 1) l ω)))
      have hv_pt_int : ∀ x, Integrable (fun ω ↦ v x (S (m + 1) l ω)) μP := fun x ↦
        (integrable_const (∑ i : Fin n, ‖v x i‖)).mono'
          (hv_meas.comp (measurable_const.prodMk (hS_meas (m + 1) l))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦
            single_le_sum (f := fun i ↦ ‖v x i‖) (fun _ _ ↦ norm_nonneg _)
              (mem_univ (S (m + 1) l ω)))
      have hv_zero : ∀ x, ∫ ω, v x (S (m + 1) l ω) ∂μP = 0 := fun x ↦ by
        have hres := integral_eval_indep_unif (indepFun_const_left () (S (m + 1) l))
          (hS_meas (m + 1) l) (hS_unif (m + 1) ht hdvd l)
          (g := fun (_ : Unit) i ↦ v x i) (fun i ↦ integrable_const (v x i))
          (fun _ ↦ measurable_const)
        rw [hres.2]
        simp only [integral_const, probReal_univ, one_smul, v, sum_sub_fedDecAvg_eq_zero, smul_zero]
      exact integral_inner_eq_zero_of_indepFun
        (indepFun_fedDecX_server H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep (m + 1) l)
        hX_meas (hS_meas (m + 1) l) hu_meas (hAvgX_L2.sub (memLp_const zStar))
        hv_meas hv_L2 hv_pt_int hv_zero
    have hpt : (fun ω ↦ ⟪fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω),
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) - zStar⟫) =
        fun ω ↦ (K : ℝ)⁻¹ * ∑ l : Fin K,
          ⟪u (fedDecX H z₁ gradEst W ξ S η (m + 1) ω),
            v (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) (S (m + 1) l ω)⟫ := by
      ext ω
      have hZ_eq : fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) =
          (K : ℝ)⁻¹ • ∑ l : Fin K,
            fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) :=
        fedDecAvg_fedDecZ_of_dvd H z₁ gradEst W ξ S η hm1 hdvd ω
      have hdiff : fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) =
          (K : ℝ)⁻¹ • ∑ l : Fin K,
            v (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) (S (m + 1) l ω) := by
        rw [hZ_eq]
        simp only [v, sum_sub_distrib, smul_sub, sum_const, card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK0, one_smul]
      rw [hdiff, real_inner_comm, real_inner_smul_right, inner_sum]
    rw [hpt]
    refine ⟨(integrable_finset_sum_sa univ fun l _ ↦ (hterm l).1).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finset_sum_sa univ fun l _ ↦ (hterm l).1,
      sum_eq_zero fun l _ ↦ (hterm l).2, mul_zero]
  · have hzero : (fun ω ↦ ⟪fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω),
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) - zStar⟫) = fun _ ↦ 0 := by
      ext ω
      have hZX : fedDecZ H z₁ gradEst W ξ S η (m + 1) ω =
          fedDecX H z₁ gradEst W ξ S η (m + 1) ω := by
        ext i
        rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η hm1 ω, fedDecBroadcast_of_not_dvd _ hdvd]
      rw [hZX, sub_self, inner_zero_left]
    rw [hzero]
    exact ⟨integrable_const 0, by simp⟩

/-- Server sampling variance identity (`8_A2_proofs.tex:157-160`): for `2 ≤ t` and `H ∣ t`,
`𝔼[‖x̄ᵗ - z̄ᵗ‖²] = (K n)⁻¹ ∑ᵢ 𝔼[‖xᵢᵗ - x̄ᵗ‖²]`. -/
theorem integral_norm_fedDecAvg_sub_sq_eq [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 2 ≤ t) (hdvd : H ∣ t) :
    ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω) -
      fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP =
    ((K : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n,
      ∫ ω, ‖fedDecX H z₁ gradEst W ξ S η t ω i -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var (m + 1)
  have hX_meas := measurable_fedDecX H z₁ hgrad_meas hW_meas hξ_meas hS_meas η (m + 1)
  have hAvgX_L2 := memLp_fedDecAvg_of_memLp hmem.2.1
  let P1 := (Fin n → EuclideanSpace ℝ (Fin d)) × Fin n
  let v : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → EuclideanSpace ℝ (Fin d) :=
    fun x j ↦ x j - fedDecAvg n x
  have hv_meas : Measurable (Function.uncurry v) :=
    measurable_eval_fin.sub
      (measurable_fedDecAvg_fn.comp
        (@measurable_fst (Fin n → EuclideanSpace ℝ (Fin d)) (Fin n) _ _))
  let D : Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun l ω ↦
    v (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) (S (m + 1) l ω)
  have hD_L2 : ∀ l : Fin K, MemLp (D l) 2 μP := fun l ↦
    (memLp_finset_sum_sa univ fun i _ ↦ ((hmem.2.1 i).sub hAvgX_L2).norm).mono'
      (hv_meas.comp (hX_meas.prodMk (hS_meas (m + 1) l))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦
        single_le_sum (f := fun i ↦ ‖fedDecX H z₁ gradEst W ξ S η (m + 1) ω i -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω)‖)
          (fun _ _ ↦ norm_nonneg _) (mem_univ (S (m + 1) l ω)))
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hpt : ∀ ω : Ω,
      ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) -
        fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω)‖ ^ 2 =
      ((K : ℝ)⁻¹) ^ 2 * ‖∑ l : Fin K, D l ω‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_rev]
    have hZ_eq : fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) =
        (K : ℝ)⁻¹ • ∑ l : Fin K,
          fedDecX H z₁ gradEst W ξ S η (m + 1) ω (S (m + 1) l ω) :=
      fedDecAvg_fedDecZ_of_dvd H z₁ gradEst W ξ S η hm1 hdvd ω
    have hdiff : fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω) -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) =
        (K : ℝ)⁻¹ • ∑ l : Fin K, D l ω := by
      rw [hZ_eq]
      simp only [D, v, sum_sub_distrib, smul_sub, sum_const, card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK0, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)), mul_pow]
  have hdiag_int : ∀ l : Fin K, Integrable (fun ω ↦ ‖D l ω‖ ^ 2) μP := fun l ↦
    (memLp_two_iff_integrable_sq_norm (hD_L2 l).aestronglyMeasurable).mp (hD_L2 l)
  have hdiag_eq : ∀ l : Fin K,
      ∫ ω, ‖D l ω‖ ^ 2 ∂μP =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖fedDecX H z₁ gradEst W ξ S η (m + 1) ω i -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω)‖ ^ 2 ∂μP := fun l ↦ by
    have hsq_int : ∀ i : Fin n, Integrable (fun ω ↦
        ‖fedDecX H z₁ gradEst W ξ S η (m + 1) ω i -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω)‖ ^ 2) μP := fun i ↦
      (memLp_two_iff_integrable_sq_norm ((hmem.2.1 i).sub hAvgX_L2).aestronglyMeasurable).mp
        ((hmem.2.1 i).sub hAvgX_L2)
    have hsq_meas : ∀ i : Fin n, Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖v x i‖ ^ 2) := fun i ↦
      (hv_meas.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2
    have hres := integral_eval_indep_unif
      (indepFun_fedDecX_server H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep (m + 1) l)
      (hS_meas (m + 1) l) (hS_unif (m + 1) ht hdvd l) (g := fun x i ↦ ‖v x i‖ ^ 2)
      hsq_int hsq_meas
    simpa only [smul_eq_mul] using hres.2
  have hcross : ∀ l₁ l₂ : Fin K, l₁ ≠ l₂ →
      Integrable (fun ω ↦ ⟪D l₁ ω, D l₂ ω⟫) μP ∧ ∫ ω, ⟪D l₁ ω, D l₂ ω⟫ ∂μP = 0 := fun l₁ l₂ hl ↦ by
    let v' : P1 → Fin n → EuclideanSpace ℝ (Fin d) := fun p j ↦ v p.1 j
    have hv'_meas : Measurable (Function.uncurry v') :=
      hv_meas.comp
        (((@measurable_fst (Fin n → EuclideanSpace ℝ (Fin d)) (Fin n) _ _).comp
          (@measurable_fst P1 (Fin n) _ _)).prodMk (@measurable_snd P1 (Fin n) _ _))
    have hv'_pt_int : ∀ p, Integrable (fun ω ↦ v' p (S (m + 1) l₂ ω)) μP := fun p ↦
      (integrable_const (∑ i : Fin n, ‖v p.1 i‖)).mono'
        (hv'_meas.comp (measurable_const.prodMk (hS_meas (m + 1) l₂))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦
          single_le_sum (f := fun i ↦ ‖v p.1 i‖) (fun _ _ ↦ norm_nonneg _)
            (mem_univ (S (m + 1) l₂ ω)))
    have hv'_zero : ∀ p, ∫ ω, v' p (S (m + 1) l₂ ω) ∂μP = 0 := fun p ↦ by
      have hres := integral_eval_indep_unif (indepFun_const_left () (S (m + 1) l₂))
        (hS_meas (m + 1) l₂) (hS_unif (m + 1) ht hdvd l₂)
        (g := fun (_ : Unit) i ↦ v p.1 i) (fun i ↦ integrable_const (v p.1 i))
        (fun _ ↦ measurable_const)
      rw [hres.2]
      simp only [integral_const, probReal_univ, one_smul, v, sum_sub_fedDecAvg_eq_zero, smul_zero]
    exact integral_inner_eq_zero_of_indepFun
      (indepFun_fedDecX_server_pair H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep (m + 1) hl)
      (hX_meas.prodMk (hS_meas (m + 1) l₁)) (hS_meas (m + 1) l₂)
      hv_meas (hD_L2 l₁) hv'_meas (hD_L2 l₂) hv'_pt_int hv'_zero
  calc ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω) -
          fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η (m + 1) ω)‖ ^ 2 ∂μP
      = ((K : ℝ)⁻¹) ^ 2 * ∫ ω, ‖∑ l : Fin K, D l ω‖ ^ 2 ∂μP := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    _ = ((K : ℝ)⁻¹) ^ 2 * ∑ l : Fin K, ∫ ω, ‖D l ω‖ ^ 2 ∂μP := by
        rw [integral_sum_sq_of_orthog univ (fun l _ ↦ hdiag_int l)
          (fun l₁ _ l₂ _ hl ↦ (hcross l₁ l₂ hl).1) (fun l₁ _ l₂ _ hl ↦ (hcross l₁ l₂ hl).2)]
    _ = ((K : ℝ)⁻¹) ^ 2 * ∑ _l : Fin K,
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖fedDecX H z₁ gradEst W ξ S η (m + 1) ω i -
            fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω)‖ ^ 2 ∂μP) := by
        congr 1; exact sum_congr rfl fun l _ ↦ hdiag_eq l
    _ = ((K : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n,
          ∫ ω, ‖fedDecX H z₁ gradEst W ξ S η (m + 1) ω i -
            fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (m + 1) ω)‖ ^ 2 ∂μP := by
        rw [sum_const, card_fin, nsmul_eq_mul, mul_inv]; field_simp [hK0]

end ServerSampling

end Papers.arxiv_2306_06715
