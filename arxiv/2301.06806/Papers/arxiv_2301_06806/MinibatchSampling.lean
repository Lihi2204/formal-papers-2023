module

public import Papers.arxiv_2301_06806.Algorithms
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Minibatch Sampling and Adapted Process Independence (`arXiv:2301.06806v1`)

Measure-theoretic random-vector bias-variance identities, uniform with-replacement minibatch
expectation and conditional Fubini identities, and canonical infinite-horizon minibatch sample
spaces for Mishchenko, Hanzely, and Richtárik, *Convergence of First-Order Algorithms for
Meta-Learning with Moreau Envelopes* (`arXiv:2301.06806v1`):

1. **General Hilbert-space random-vector bias-variance identity**:
   `∫ ω, ‖X ω‖ ^ 2 ∂μ = ‖∫ ω, X ω ∂μ‖ ^ 2 + ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ` for any
   square-integrable random vector `X : Ω → H` on a probability space `(Ω, μ)`.
2. **Uniform with-replacement minibatch expectation, variance, and conditional Fubini identities**:
   exact measure-theoretic unbiasedness, bias-variance decomposition, and conditional expectation /
   Fubini identities on arbitrary probability spaces `(Ω, μ)` for random minibatches independent of
   the current iterate `X : Ω → X₀` (with zero separability or finite-dimensionality assumptions on
   `H`).
3. **Canonical infinite-horizon minibatch probability space and adapted iterate independence**:
   infinite-horizon product measure `Measure.infinitePi` of uniform minibatch distributions over
   `ℕ → Fin τ → ι`, mutual independence and uniform marginals of `minibatchCoord`, and automatic
   measurability, finite-range integrability, and independence of step-`k` iterates from `T_k`.

## Main declarations

* `Papers.arxiv_2301_06806.integral_norm_sq_eq_norm_integral_sq_add_integral_norm_sub_sq`.
* `Papers.arxiv_2301_06806.integral_minibatchMean_of_map_eq`,
  `Papers.arxiv_2301_06806.integral_norm_minibatchMean_sub_taskMean_sq_of_map_eq`,
  `Papers.arxiv_2301_06806.integral_norm_minibatchMean_sq_eq_of_map_eq`,
  `Papers.arxiv_2301_06806.integral_inner_minibatchMean_eq_of_indepFun`,
  `Papers.arxiv_2301_06806.integral_norm_minibatchMean_sub_taskMean_sq_eq_of_indepFun`,
  `Papers.arxiv_2301_06806.integral_norm_minibatchMean_sq_eq_of_indepFun`,
  `Papers.arxiv_2301_06806.integral_task_sum_of_indepFun`.
* `Papers.arxiv_2301_06806.MinibatchSampleSpace`,
  `Papers.arxiv_2301_06806.minibatchMeasure`,
  `Papers.arxiv_2301_06806.minibatchCoord`,
  `Papers.arxiv_2301_06806.iIndepFun_minibatchCoord`,
  `Papers.arxiv_2301_06806.map_minibatchCoord`,
  `Papers.arxiv_2301_06806.indepFun_minibatchCoord_inexactProxIter`,
  `Papers.arxiv_2301_06806.indepFun_minibatchCoord_foMumlIter`,
  `Papers.arxiv_2301_06806.indepFun_minibatchCoord_foMamlIter`,
  `Papers.arxiv_2301_06806.witness_foMamlIter_minibatchMeasure_fin2`.

## Source correspondence

* `\label{eq:rand_vec_sq_norm}` (`arxiv.tex:886`) and uniform minibatch sampling over $T_k$
  (`|T_k| = τ`) in `arxiv.tex`:
  `Papers.arxiv_2301_06806.integral_norm_sq_eq_norm_integral_sq_add_integral_norm_sub_sq`,
  `Papers.arxiv_2301_06806.integral_minibatchMean_of_map_eq`,
  `Papers.arxiv_2301_06806.integral_norm_minibatchMean_sub_taskMean_sq_of_map_eq`,
  `Papers.arxiv_2301_06806.integral_inner_minibatchMean_eq_of_indepFun`,
  `Papers.arxiv_2301_06806.integral_norm_minibatchMean_sub_taskMean_sq_eq_of_indepFun`,
  `Papers.arxiv_2301_06806.MinibatchSampleSpace`,
  `Papers.arxiv_2301_06806.minibatchMeasure`,
  `Papers.arxiv_2301_06806.minibatchCoord`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2301_06806

section HilbertRandomVector

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Random-vector bias-variance decomposition** (`\label{eq:rand_vec_sq_norm}`, `arxiv.tex:886`):
for any square-integrable random vector `X : Ω → H` on a probability space `(Ω, μ)` with values
in a real Hilbert space `H`,
`∫ ω, ‖X ω‖ ^ 2 ∂μ = ‖∫ ω, X ω ∂μ‖ ^ 2 + ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ`. -/
theorem integral_norm_sq_eq_norm_integral_sq_add_integral_norm_sub_sq
    [IsProbabilityMeasure μ] {X : Ω → H} (hX : Integrable X μ)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ =
      ‖∫ ω, X ω ∂μ‖ ^ 2 + ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ := by
  let m : H := ∫ ω', X ω' ∂μ
  have h_inner : Integrable (fun ω ↦ ⟪X ω, m⟫_ℝ) μ := by
    simpa only [Function.comp_apply, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ m).integrable_comp hX
  have h_const : Integrable (fun _ : Ω ↦ ‖m‖ ^ 2) μ := integrable_const (‖m‖ ^ 2)
  have hint_inner : ∫ ω, ⟪X ω, m⟫_ℝ ∂μ = ‖m‖ ^ 2 := by
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ m) hX
    simp only [innerSL_apply_apply, real_inner_comm] at hcomm
    rw [hcomm, real_inner_self_eq_norm_sq]
  have hint_const : ∫ _ : Ω, ‖m‖ ^ 2 ∂μ = ‖m‖ ^ 2 := by
    simp [integral_const]
  have h_sub : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪X ω, m⟫_ℝ) μ :=
    hX2.sub (h_inner.const_mul 2)
  have hint_sub : ∫ ω, ‖X ω - m‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) - 2 * ‖m‖ ^ 2 + ‖m‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    rw [integral_add h_sub h_const, integral_sub hX2 (h_inner.const_mul 2), integral_const_mul,
      hint_inner, hint_const]
  change ∫ ω, ‖X ω‖ ^ 2 ∂μ = ‖m‖ ^ 2 + ∫ ω, ‖X ω - m‖ ^ 2 ∂μ
  linarith

end HilbertRandomVector

section MinibatchMeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma uniformOn_univ_real_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    (uniformOn (Set.univ : Set α)).real {a} = (Fintype.card α : ℝ)⁻¹ := by
  classical
  rw [Measure.real, ← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Nat.cast_one, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Bochner integral against `uniformOn Set.univ` on any finite measurable-singleton type
`α` with values in a complete real normed space `E` equals `(Fintype.card α : ℝ)⁻¹ • ∑ a : α, f a`.
-/
theorem integral_uniformOn_univ_eq {α E : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) :
    ∫ a : α, f a ∂(uniformOn (Set.univ : Set α)) = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, f a := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [uniformOn_univ_real_singleton, ← smul_sum]

/-- Expectation of `Papers.arxiv_2301_06806.minibatchMean` directly on the finite uniform
probability space `uniformOn Set.univ` over `Fin τ → ι` (`0 < τ`). -/
theorem integral_minibatchMean_uniformOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : ℕ} (hτ : 0 < τ) (v : ι → E) :
    ∫ b : Fin τ → ι, minibatchMean v b ∂(uniformOn (Set.univ : Set (Fin τ → ι))) =
      taskMean v := by
  rw [integral_uniformOn_univ_eq, sum_minibatchMean_eq hτ v]

/-- Variance identity for `Papers.arxiv_2301_06806.minibatchMean` directly on `uniformOn Set.univ`
over `Fin τ → ι` (`0 < τ`). -/
theorem integral_norm_minibatchMean_sub_taskMean_sq_uniformOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℕ} (hτ : 0 < τ) (v : ι → H) :
    ∫ b : Fin τ → ι, ‖minibatchMean v b - taskMean v‖ ^ 2
        ∂(uniformOn (Set.univ : Set (Fin τ → ι))) =
      (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2) := by
  rw [integral_uniformOn_univ_eq, smul_eq_mul, sum_norm_minibatchMean_sub_taskMean_sq_eq hτ v]

/-- **Unbiasedness of uniform minibatch averaging on an arbitrary probability space**: if
`T : Ω → Fin τ → ι` (`0 < τ`) has pushforward law `uniformOn Set.univ`, then in any complete real
normed space `E`, `∫ ω, minibatchMean v (T ω) ∂μ = taskMean v`. -/
theorem integral_minibatchMean_of_map_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : ℕ} (hτ : 0 < τ) {T : Ω → Fin τ → ι} (hT : AEMeasurable T μ)
    (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι))) (v : ι → E) :
    ∫ ω, minibatchMean v (T ω) ∂μ = taskMean v := by
  have hf : AEStronglyMeasurable (minibatchMean v) (μ.map T) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rw [← integral_map hT hf, hmap, integral_minibatchMean_uniformOn hτ v]

/-- **Exact variance of uniform minibatch averaging on an arbitrary probability space**: if
`T : Ω → Fin τ → ι` (`0 < τ`) has pushforward law `uniformOn Set.univ`, then in any real inner
product space `H` (without completeness or separability assumptions on `H`),
`∫ ω, ‖minibatchMean v (T ω) - taskMean v‖ ^ 2 ∂μ =`
`(τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖v i - taskMean v‖ ^ 2)`. -/
theorem integral_norm_minibatchMean_sub_taskMean_sq_of_map_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℕ} (hτ : 0 < τ) {T : Ω → Fin τ → ι}
    (hT : AEMeasurable T μ) (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    (v : ι → H) :
    ∫ ω, ‖minibatchMean v (T ω) - taskMean v‖ ^ 2 ∂μ =
      (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2) := by
  let g : (Fin τ → ι) → ℝ := fun b ↦ ‖minibatchMean v b - taskMean v‖ ^ 2
  have hg : AEStronglyMeasurable g (μ.map T) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rw [show (fun ω ↦ ‖minibatchMean v (T ω) - taskMean v‖ ^ 2) = fun ω ↦ g (T ω) from rfl,
    ← integral_map hT hg, hmap, integral_norm_minibatchMean_sub_taskMean_sq_uniformOn hτ v]

/-- Second-moment upper bound for centered minibatch deviations:
`∫ ω, ‖minibatchMean v (T ω) - taskMean v‖ ^ 2 ∂μ ≤`
`(τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2)`. -/
theorem integral_norm_minibatchMean_sub_taskMean_sq_le_of_map_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℕ} (hτ : 0 < τ) {T : Ω → Fin τ → ι}
    (hT : AEMeasurable T μ) (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    (v : ι → H) :
    ∫ ω, ‖minibatchMean v (T ω) - taskMean v‖ ^ 2 ∂μ ≤
      (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2) := by
  rw [integral_norm_minibatchMean_sub_taskMean_sq_of_map_eq hτ hT hmap v]
  exact mul_le_mul_of_nonneg_left (inv_card_mul_sum_norm_sub_taskMean_sq_le v) (by positivity)

/-- **Bias-variance decomposition for uniform minibatches**:
for `T : Ω → Fin τ → ι` (`0 < τ`) with pushforward law `uniformOn Set.univ` and `v : ι → H` in any
real inner product space `H`, `∫ ω, ‖minibatchMean v (T ω)‖ ^ 2 ∂μ =`
`‖taskMean v‖ ^ 2 + (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖v i - taskMean v‖ ^ 2)`. -/
theorem integral_norm_minibatchMean_sq_eq_of_map_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℕ} (hτ : 0 < τ) {T : Ω → Fin τ → ι}
    (hT : AEMeasurable T μ) (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    (v : ι → H) :
    ∫ ω, ‖minibatchMean v (T ω)‖ ^ 2 ∂μ =
      ‖taskMean v‖ ^ 2 +
        (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2) := by
  let g : (Fin τ → ι) → ℝ := fun b ↦ ‖minibatchMean v b‖ ^ 2
  have hg : AEStronglyMeasurable g (μ.map T) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rw [show (fun ω ↦ ‖minibatchMean v (T ω)‖ ^ 2) = fun ω ↦ g (T ω) from rfl,
    ← integral_map hT hg, hmap, integral_uniformOn_univ_eq, smul_eq_mul]
  have hpt : ∀ b : Fin τ → ι, ‖minibatchMean v b‖ ^ 2 =
      ‖taskMean v‖ ^ 2 + 2 * ⟪taskMean v, minibatchMean v b - taskMean v⟫_ℝ +
        ‖minibatchMean v b - taskMean v‖ ^ 2 := fun b ↦ by
    have hsplit : minibatchMean v b = taskMean v + (minibatchMean v b - taskMean v) := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_sq_real _ _
  rw [Finset.sum_congr rfl fun b _ ↦ hpt b]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
  have hcard_ne : (Fintype.card (Fin τ → ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hzero_cross : ∑ b : Fin τ → ι, (minibatchMean v b - taskMean v) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum := congr_arg ((Fintype.card (Fin τ → ι) : ℝ) • ·) (sum_minibatchMean_eq hτ v)
    rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul] at hsum
    rw [hsum, sub_self]
  rw [hzero_cross, inner_zero_right, mul_zero, add_zero, mul_add, inv_mul_cancel_left₀ hcard_ne,
    sum_norm_minibatchMean_sub_taskMean_sq_eq hτ v]

/-! #### Conditional / Fubini expectation identities for iterate-dependent minibatch terms -/

/-- General finite-fiber conditional expectation / Fubini identity: if `T : Ω → α` is measurable
into a finite discrete space `α` with pushforward law `uniformOn Set.univ`, `T` is
independent of `X : Ω → β` on a probability space `(Ω, μ)`, `f : α × β → E` satisfies
`Measurable (fun b ↦ f (a, b))` for every `a : α`, and `f (a, X ·)` is `μ`-integrable, then
`∫ ω, f (T ω, X ω) ∂μ = ∫ ω, ((Fintype.card α : ℝ)⁻¹ • ∑ a : α, f (a, X ω)) ∂μ`. -/
theorem integral_comp_indepFun_uniformOn_eq [IsProbabilityMeasure μ]
    {α β E : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {T : Ω → α} {X : Ω → β} (hT : Measurable T) (hind : IndepFun T X μ)
    (hmap : μ.map T = uniformOn (Set.univ : Set α))
    {f : α × β → E} (hf_meas : ∀ a : α, Measurable (fun b ↦ f (a, b)))
    (hf : ∀ a : α, Integrable (fun ω ↦ f (a, X ω)) μ) :
    ∫ ω, f (T ω, X ω) ∂μ =
      ∫ ω, ((Fintype.card α : ℝ)⁻¹ • ∑ a : α, f (a, X ω)) ∂μ := by
  have hdecomp : ∀ ω : Ω, f (T ω, X ω) =
      ∑ a : α, (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (T ω)) • f (a, X ω) := fun ω ↦ by
    rw [Finset.sum_eq_single (T ω)]
    · simp
    · intro a _ hne
      have hnot : T ω ∉ ({a} : Set α) := by simpa using hne.symm
      rw [Set.indicator_of_notMem hnot, zero_smul]
    · intro hmem; exact (hmem (Finset.mem_univ (T ω))).elim
  have hterm_eq : ∀ a : α,
      ∫ ω, (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (T ω)) • f (a, X ω) ∂μ =
        (Fintype.card α : ℝ)⁻¹ • ∫ ω, f (a, X ω) ∂μ := fun a ↦ by
    let indA : α → ℝ := ({a} : Set α).indicator (fun _ ↦ (1 : ℝ))
    have hmeas_ind : Measurable indA := measurable_const.indicator (measurableSet_singleton a)
    have hsmul := IndepFun.integral_smul_eq_smul_integral (hind.comp hmeas_ind (hf_meas a))
      (hmeas_ind.comp hT).aestronglyMeasurable (hf a).aestronglyMeasurable
    have hint_ind : ∫ ω, indA (T ω) ∂μ = (Fintype.card α : ℝ)⁻¹ := by
      classical
      have hind_sm : AEStronglyMeasurable indA (μ.map T) :=
        StronglyMeasurable.of_discrete.aestronglyMeasurable
      rw [← integral_map hT.aemeasurable hind_sm, hmap, integral_uniformOn_univ_eq]
      have hsum_one : ∑ x : α, indA x = 1 := by
        rw [Finset.sum_eq_single a]
        · simp [indA]
        · intro b _ hba; simp [indA, hba]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hsum_one, smul_eq_mul, mul_one]
    change ∫ ω, ((indA ∘ T) • ((fun b ↦ f (a, b)) ∘ X)) ω ∂μ = _
    rw [hsmul]
    simpa only [Function.comp_apply] using congr_arg (· • ∫ ω, f (a, X ω) ∂μ) hint_ind
  have hterm_int : ∀ a : α,
      Integrable (fun ω ↦ (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (T ω)) • f (a, X ω)) μ :=
    fun a ↦ by
      have hmeas_ind : AEStronglyMeasurable
          (fun ω ↦ ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (T ω)) μ :=
        ((measurable_const.indicator (measurableSet_singleton a)).comp hT).aestronglyMeasurable
      refine Integrable.smul_of_top_right (hf a)
        (MemLp.of_bound hmeas_ind 1 (Filter.Eventually.of_forall fun ω ↦ ?_))
      by_cases h : T ω = a <;> simp [h]
  simp_rw [hdecomp]
  rw [integral_finsetSum Finset.univ fun a _ ↦ hterm_int a]
  simp_rw [hterm_eq, ← smul_sum]
  rw [← integral_finsetSum Finset.univ fun a _ ↦ hf a, ← integral_smul]

end MinibatchMeasureTheory

section MinibatchLinearCombHelpers

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]

private lemma norm_linear_comb_sq_eq_sum_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ι → ℝ) (w : ι → H) :
    ‖∑ i : ι, c i • w i‖ ^ 2 = ∑ i : ι, ∑ l : ι, (c i * c l) * ⟪w i, w l⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

private lemma measurable_norm_linear_comb_sq {X₀ H : Type*} [MeasurableSpace X₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : ι → X₀ → H}
    (hmeas_inner : ∀ i l : ι, Measurable (fun x ↦ ⟪v i x, v l x⟫_ℝ)) (c : ι → ℝ) :
    Measurable (fun x ↦ ‖∑ i : ι, c i • v i x‖ ^ 2) := by
  simp_rw [norm_linear_comb_sq_eq_sum_inner]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun l _ ↦ (hmeas_inner i l).const_mul _

private lemma integrable_norm_linear_comb_sq {X₀ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : Ω → X₀} {v : ι → X₀ → H}
    (hint_inner : ∀ i l : ι, Integrable (fun ω ↦ ⟪v i (X ω), v l (X ω)⟫_ℝ) μ) (c : ι → ℝ) :
    Integrable (fun ω ↦ ‖∑ i : ι, c i • v i (X ω)‖ ^ 2) μ := by
  simp_rw [norm_linear_comb_sq_eq_sum_inner]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (hint_inner i l).const_mul _

private lemma minibatchMean_eq_sum_card_filter [DecidableEq ι] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {τ : ℕ} (w : ι → E) (b : Fin τ → ι) :
    minibatchMean w b =
      ∑ i : ι, ((τ : ℝ)⁻¹ *
        ((Finset.univ.filter (fun j : Fin τ ↦ b j = i)).card : ℝ)) • w i := by
  rw [minibatchMean_def]
  have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin τ)))
    (t := (Finset.univ : Finset ι)) (g := b) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun j ↦ w (b j))).symm
  rw [hpart, smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin τ ↦ b j = i), w (b j) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin τ ↦ b j = i), w i :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

end MinibatchLinearCombHelpers

section MinibatchConditionalIdentities

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Conditional expectation of iterate-dependent minibatch inner products**: for `0 < τ`, if
`T : Ω → Fin τ → ι` is measurable with law `uniformOn Set.univ`, `T` is independent of the iterate
`X : Ω → X₀` on a probability space `(Ω, μ)`, `x ↦ ⟪u x, v i x⟫_ℝ` is measurable, and
`ω ↦ ⟪u (X ω), v i (X ω)⟫_ℝ` is `μ`-integrable for every task `i : ι`, then
`∫ ω, ⟪u (X ω), minibatchMean (fun i ↦ v i (X ω)) (T ω)⟫_ℝ ∂μ =`
`∫ ω, ⟪u (X ω), taskMean (fun i ↦ v i (X ω))⟫_ℝ ∂μ`. -/
theorem integral_inner_minibatchMean_eq_of_indepFun [IsProbabilityMeasure μ]
    {X₀ H : Type*} [MeasurableSpace X₀] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} {X : Ω → X₀} (hT : Measurable T) (hind : IndepFun T X μ)
    (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    {u : X₀ → H} {v : ι → X₀ → H}
    (hmeas : ∀ i : ι, Measurable (fun x ↦ ⟪u x, v i x⟫_ℝ))
    (hint : ∀ i : ι, Integrable (fun ω ↦ ⟪u (X ω), v i (X ω)⟫_ℝ) μ) :
    ∫ ω, ⟪u (X ω), minibatchMean (fun i ↦ v i (X ω)) (T ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪u (X ω), taskMean (fun i ↦ v i (X ω))⟫_ℝ ∂μ := by
  have hmb_meas : ∀ b : Fin τ → ι,
      Measurable (fun x ↦ ⟪u x, minibatchMean (fun i ↦ v i x) b⟫_ℝ) := fun b ↦ by
    have heq : ∀ x, ⟪u x, minibatchMean (fun i ↦ v i x) b⟫_ℝ =
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪u x, v (b j) x⟫_ℝ := fun x ↦ by
      rw [minibatchMean_def, real_inner_smul_right, inner_sum]
    simp_rw [heq]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas (b j)).const_mul _
  have hmb_int : ∀ b : Fin τ → ι,
      Integrable (fun ω ↦ ⟪u (X ω), minibatchMean (fun i ↦ v i (X ω)) b⟫_ℝ) μ := fun b ↦ by
    have heq : ∀ ω, ⟪u (X ω), minibatchMean (fun i ↦ v i (X ω)) b⟫_ℝ =
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ⟪u (X ω), v (b j) (X ω)⟫_ℝ := fun ω ↦ by
      rw [minibatchMean_def, real_inner_smul_right, inner_sum]
    simp_rw [heq]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hint (b j)).const_mul _
  rw [integral_comp_indepFun_uniformOn_eq hT hind hmap
    (f := fun p : (Fin τ → ι) × X₀ ↦ ⟪u p.2, minibatchMean (fun i ↦ v i p.2) p.1⟫_ℝ)
    hmb_meas hmb_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← inner_sum, ← real_inner_smul_right, sum_minibatchMean_eq hτ]

/-- **Conditional expectation of iterate-dependent minibatch squared deviations**: for `0 < τ`, if
`T : Ω → Fin τ → ι` is measurable with law `uniformOn Set.univ`, `T` is independent of `X : Ω → X₀`
on a probability space `(Ω, μ)`, and `x ↦ ⟪v i x, v l x⟫_ℝ` is measurable with
`ω ↦ ⟪v i (X ω), v l (X ω)⟫_ℝ` `μ`-integrable for all `i, l : ι`, then the expected squared
deviation `∫ ω, ‖minibatchMean (fun i ↦ v i (X ω)) (T ω) - taskMean (fun i ↦ v i (X ω))‖ ^ 2 ∂μ`
equals `(τ : ℝ)⁻¹ * ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖v i (X ω) - taskMean (v · (X ω))‖ ^ 2) ∂μ`.
-/
theorem integral_norm_minibatchMean_sub_taskMean_sq_eq_of_indepFun [IsProbabilityMeasure μ]
    {X₀ H : Type*} [MeasurableSpace X₀] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} {X : Ω → X₀} (hT : Measurable T) (hind : IndepFun T X μ)
    (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    {v : ι → X₀ → H}
    (hmeas_inner : ∀ i l : ι, Measurable (fun x ↦ ⟪v i x, v l x⟫_ℝ))
    (hint_inner : ∀ i l : ι, Integrable (fun ω ↦ ⟪v i (X ω), v l (X ω)⟫_ℝ) μ) :
    ∫ ω, ‖minibatchMean (fun i ↦ v i (X ω)) (T ω) - taskMean (fun i ↦ v i (X ω))‖ ^ 2 ∂μ =
      (τ : ℝ)⁻¹ * ∫ ω, ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, ‖v i (X ω) - taskMean (fun l ↦ v l (X ω))‖ ^ 2) ∂μ := by
  classical
  have hmb_vec : ∀ (b : Fin τ → ι) (x : X₀),
      minibatchMean (fun i ↦ v i x) b - taskMean (fun i ↦ v i x) =
        ∑ i : ι, ((τ : ℝ)⁻¹ * ((Finset.univ.filter (fun j : Fin τ ↦ b j = i)).card : ℝ) -
          (Fintype.card ι : ℝ)⁻¹) • v i x := fun b x ↦ by
    rw [minibatchMean_eq_sum_card_filter, taskMean_def, smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hmb_meas : ∀ b : Fin τ → ι,
      Measurable (fun x ↦ ‖minibatchMean (fun i ↦ v i x) b - taskMean (fun i ↦ v i x)‖ ^ 2) :=
    fun b ↦ by simp_rw [hmb_vec b]; exact measurable_norm_linear_comb_sq hmeas_inner _
  have hmb_int : ∀ b : Fin τ → ι, Integrable
      (fun ω ↦ ‖minibatchMean (fun i ↦ v i (X ω)) b - taskMean (fun i ↦ v i (X ω))‖ ^ 2) μ :=
    fun b ↦ by simp_rw [hmb_vec b]; exact integrable_norm_linear_comb_sq hint_inner _
  rw [integral_comp_indepFun_uniformOn_eq hT hind hmap
    (f := fun p : (Fin τ → ι) × X₀ ↦
      ‖minibatchMean (fun i ↦ v i p.2) p.1 - taskMean (fun i ↦ v i p.2)‖ ^ 2)
    hmb_meas hmb_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, sum_norm_minibatchMean_sub_taskMean_sq_eq hτ]

/-- **Conditional bias-variance decomposition for iterate-dependent minibatch averages**:
for `0 < τ`, measurable `T : Ω → Fin τ → ι` with law `uniformOn Set.univ` independent of
`X : Ω → X₀` on a probability space `(Ω, μ)`, and pairwise measurable and integrable inner products
`⟪v i ·, v l ·⟫_ℝ`, `∫ ω, ‖minibatchMean (fun i ↦ v i (X ω)) (T ω)‖ ^ 2 ∂μ` decomposes into
`∫ ω, ‖taskMean (fun i ↦ v i (X ω))‖ ^ 2 ∂μ` plus
`(τ : ℝ)⁻¹ * ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖v i (X ω) - taskMean (v · (X ω))‖ ^ 2) ∂μ`. -/
theorem integral_norm_minibatchMean_sq_eq_of_indepFun [IsProbabilityMeasure μ]
    {X₀ H : Type*} [MeasurableSpace X₀] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} {X : Ω → X₀} (hT : Measurable T) (hind : IndepFun T X μ)
    (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    {v : ι → X₀ → H}
    (hmeas_inner : ∀ i l : ι, Measurable (fun x ↦ ⟪v i x, v l x⟫_ℝ))
    (hint_inner : ∀ i l : ι, Integrable (fun ω ↦ ⟪v i (X ω), v l (X ω)⟫_ℝ) μ) :
    ∫ ω, ‖minibatchMean (fun i ↦ v i (X ω)) (T ω)‖ ^ 2 ∂μ =
      (∫ ω, ‖taskMean (fun i ↦ v i (X ω))‖ ^ 2 ∂μ) +
        (τ : ℝ)⁻¹ * ∫ ω, ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ‖v i (X ω) - taskMean (fun l ↦ v l (X ω))‖ ^ 2) ∂μ := by
  classical
  have htm_int : Integrable (fun ω ↦ ‖taskMean (fun i ↦ v i (X ω))‖ ^ 2) μ := by
    have heq : ∀ ω, ‖taskMean (fun i ↦ v i (X ω))‖ ^ 2 =
        ‖∑ i : ι, (Fintype.card ι : ℝ)⁻¹ • v i (X ω)‖ ^ 2 := fun ω ↦ by rw [taskMean_def, smul_sum]
    simp_rw [heq]; exact integrable_norm_linear_comb_sq hint_inner _
  have hvar_int : Integrable (fun ω ↦ (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ‖v i (X ω) - taskMean (fun l ↦ v l (X ω))‖ ^ 2)) μ := by
    refine ((integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _).const_mul _
    let c : ι → ℝ := fun l ↦ (if l = i then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹
    have heq : ∀ ω, ‖v i (X ω) - taskMean (fun l ↦ v l (X ω))‖ ^ 2 =
        ‖∑ l : ι, c l • v l (X ω)‖ ^ 2 := fun ω ↦ by
      congr 1
      simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, taskMean_def, smul_sum]
    simp_rw [heq]; exact integrable_norm_linear_comb_sq hint_inner c
  have hmb_meas : ∀ b : Fin τ → ι,
      Measurable (fun x ↦ ‖minibatchMean (fun i ↦ v i x) b‖ ^ 2) := fun b ↦ by
    simp_rw [minibatchMean_eq_sum_card_filter]; exact measurable_norm_linear_comb_sq hmeas_inner _
  have hmb_sq_int : ∀ b : Fin τ → ι,
      Integrable (fun ω ↦ ‖minibatchMean (fun i ↦ v i (X ω)) b‖ ^ 2) μ := fun b ↦ by
    simp_rw [minibatchMean_eq_sum_card_filter]; exact integrable_norm_linear_comb_sq hint_inner _
  rw [integral_comp_indepFun_uniformOn_eq hT hind hmap
    (f := fun p : (Fin τ → ι) × X₀ ↦ ‖minibatchMean (fun i ↦ v i p.2) p.1‖ ^ 2)
    hmb_meas hmb_sq_int, ← integral_const_mul, ← integral_add htm_int hvar_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hω := integral_norm_minibatchMean_sq_eq_of_map_eq hτ aemeasurable_id
    (Measure.map_id) (fun i ↦ v i (X ω))
  rw [integral_uniformOn_univ_eq, smul_eq_mul] at hω
  exact hω

/-- **Conditional expectation of scalar task averages**: for `0 < τ`, measurable `T : Ω → Fin τ → ι`
with law `uniformOn Set.univ` independent of `X : Ω → X₀` on a probability space `(Ω, μ)`, and
scalar task functionals `φ : ι → X₀ → ℝ` with `φ i` measurable and `φ i ∘ X` integrable for each
`i : ι`, `∫ ω, ((τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (T ω j) (X ω)) ∂μ =`
`∫ ω, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ i (X ω)) ∂μ`. -/
theorem integral_task_sum_of_indepFun [IsProbabilityMeasure μ]
    {X₀ : Type*} [MeasurableSpace X₀] {τ : ℕ} (hτ : 0 < τ)
    {T : Ω → Fin τ → ι} {X : Ω → X₀} (hT : Measurable T) (hind : IndepFun T X μ)
    (hmap : μ.map T = uniformOn (Set.univ : Set (Fin τ → ι)))
    {φ : ι → X₀ → ℝ} (hmeas : ∀ i : ι, Measurable (φ i))
    (hint : ∀ i : ι, Integrable (fun ω ↦ φ i (X ω)) μ) :
    ∫ ω, ((τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (T ω j) (X ω)) ∂μ =
      ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ i (X ω)) ∂μ := by
  have hmb_meas : ∀ b : Fin τ → ι,
      Measurable (fun x ↦ (τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (b j) x) := fun b ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas (b j)).const_mul _
  have hmb : ∀ b : Fin τ → ι,
      Integrable (fun ω ↦ (τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (b j) (X ω)) μ := fun b ↦
    (integrable_finsetSum Finset.univ fun j _ ↦ hint (b j)).const_mul _
  rw [integral_comp_indepFun_uniformOn_eq hT hind hmap
    (f := fun p : (Fin τ → ι) × X₀ ↦ (τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (p.1 j) p.2) hmb_meas hmb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [minibatchMean_def, taskMean_def, smul_eq_mul] using
    sum_minibatchMean_eq (E := ℝ) hτ (fun i ↦ φ i (X ω))

end MinibatchConditionalIdentities

/-! ### Canonical Infinite-Horizon Minibatch Sample Space and Iterate Independence -/

section CanonicalSampleSpace

/-- Canonical infinite-horizon sample space `ℕ → Fin τ → ι` of step-indexed minibatches of size `τ`
drawn from a task index type `ι`. -/
abbrev MinibatchSampleSpace (ι : Type*) (τ : ℕ) : Type _ :=
  ℕ → Fin τ → ι

/-- Canonical infinite-horizon product probability measure on
`Papers.arxiv_2301_06806.MinibatchSampleSpace ι τ`, given by `Measure.infinitePi` of independent
`uniformOn Set.univ` minibatch distributions at each outer iteration `k : ℕ`. -/
noncomputable def minibatchMeasure (ι : Type*) [MeasurableSpace ι] (τ : ℕ) :
    Measure (MinibatchSampleSpace ι τ) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin τ → ι)))

/-- Definitional unfolding of `Papers.arxiv_2301_06806.minibatchMeasure`. -/
theorem minibatchMeasure_def (ι : Type*) [MeasurableSpace ι] (τ : ℕ) :
    minibatchMeasure ι τ =
      Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin τ → ι))) := rfl

/-- `Papers.arxiv_2301_06806.minibatchMeasure ι τ` is a genuine probability measure for every
nonempty finite task set `ι` and batch size `τ : ℕ`. -/
instance instIsProbabilityMeasureMinibatchMeasure (ι : Type*) [Finite ι] [Nonempty ι]
    [MeasurableSpace ι] (τ : ℕ) :
    IsProbabilityMeasure (minibatchMeasure ι τ) := by
  rw [minibatchMeasure_def]
  infer_instance

/-- Coordinate random minibatch `T_k(ω) = ω k` at outer step `k : ℕ` on
`Papers.arxiv_2301_06806.MinibatchSampleSpace ι τ`. -/
def minibatchCoord {ι : Type*} {τ : ℕ} (k : ℕ) (ω : MinibatchSampleSpace ι τ) : Fin τ → ι :=
  ω k

/-- Definitional unfolding of `Papers.arxiv_2301_06806.minibatchCoord`. -/
theorem minibatchCoord_def {ι : Type*} {τ : ℕ} (k : ℕ) (ω : MinibatchSampleSpace ι τ) :
    minibatchCoord k ω = ω k := rfl

@[simp, grind =] theorem minibatchCoord_apply {ι : Type*} {τ : ℕ} (k : ℕ)
    (ω : MinibatchSampleSpace ι τ) : minibatchCoord k ω = ω k := rfl

/-- Each coordinate `Papers.arxiv_2301_06806.minibatchCoord k` is measurable on
`Papers.arxiv_2301_06806.MinibatchSampleSpace ι τ`. -/
@[fun_prop] theorem measurable_minibatchCoord {ι : Type*} [MeasurableSpace ι] {τ : ℕ} (k : ℕ) :
    Measurable (minibatchCoord (ι := ι) (τ := τ) k) := measurable_pi_apply k

/-- Mutual independence of the sequence `Papers.arxiv_2301_06806.minibatchCoord` across all outer
steps `k : ℕ` under `Papers.arxiv_2301_06806.minibatchMeasure ι τ`. -/
theorem iIndepFun_minibatchCoord (ι : Type*) [Finite ι] [Nonempty ι]
    [MeasurableSpace ι] (τ : ℕ) :
    iIndepFun (minibatchCoord (ι := ι) (τ := τ)) (minibatchMeasure ι τ) := by
  rw [minibatchMeasure_def]; exact iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)

/-- Each coordinate `Papers.arxiv_2301_06806.minibatchCoord k` has uniform pushforward
distribution `uniformOn Set.univ` under `Papers.arxiv_2301_06806.minibatchMeasure ι τ`. -/
@[simp] theorem map_minibatchCoord (ι : Type*) [Finite ι] [Nonempty ι]
    [MeasurableSpace ι] (τ : ℕ) (k : ℕ) :
    (minibatchMeasure ι τ).map (minibatchCoord k) = uniformOn (Set.univ : Set (Fin τ → ι)) := by
  rw [minibatchMeasure_def]; exact Measure.infinitePi_map_eval _ k

/-! #### Adapted dependence on `T_0, ..., T_{k-1}`, measurability, finite range, and independence -/

section PrefixDefs

variable {Ω ι E : Type*}

/-- Prefix projection `(T_0(ω), ..., T_{k-1}(ω)) : Fin k → Fin τ → ι` collecting the first `k`
random minibatches. -/
def minibatchPrefix {τ : ℕ} (T : ℕ → Ω → Fin τ → ι) (k : ℕ) (ω : Ω) : Fin k → Fin τ → ι :=
  fun t ↦ T t.1 ω

/-- Definitional unfolding of `Papers.arxiv_2301_06806.minibatchPrefix`. -/
theorem minibatchPrefix_def {τ : ℕ} (T : ℕ → Ω → Fin τ → ι) (k : ℕ) (ω : Ω) :
    minibatchPrefix T k ω = fun t ↦ T t.1 ω := rfl

/-- Deterministic factorization of `Papers.arxiv_2301_06806.inexactProxIter` at step `k` through
the finite prefix `Fin k → Fin τ → ι`. -/
noncomputable def inexactProxPrefixMap [AddCommGroup E] [Module ℝ E] {τ : ℕ}
    (gf : ι → E → E) (proxEst : ℕ → ι → E → E) (β : ℝ) (x₀ : E) :
    (k : ℕ) → (Fin k → Fin τ → ι) → E
  | 0, _ => x₀
  | m + 1, p =>
      inexactProxStep gf (proxEst m) β (p (Fin.last m))
        (inexactProxPrefixMap gf proxEst β x₀ m (Fin.init p))

/-- At outer step `k`, `Papers.arxiv_2301_06806.inexactProxIter` depends only on
`minibatchPrefix T k`. -/
theorem inexactProxIter_eq_prefixMap [AddCommGroup E] [Module ℝ E] {τ : ℕ}
    (gf : ι → E → E) (proxEst : ℕ → ι → E → E) (β : ℝ) (T : ℕ → Ω → Fin τ → ι) (x₀ : E)
    (k : ℕ) (ω : Ω) :
    inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k =
      inexactProxPrefixMap gf proxEst β x₀ k (minibatchPrefix T k ω) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [inexactProxIter_succ, ih]; rfl

end PrefixDefs

section ProcessIndependence

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace ι]

/-- Measurability of `Papers.arxiv_2301_06806.minibatchPrefix` whenever each `T m` is
measurable. -/
theorem measurable_minibatchPrefix {τ : ℕ} {T : ℕ → Ω → Fin τ → ι}
    (hT : ∀ m, Measurable (T m)) (k : ℕ) :
    Measurable (minibatchPrefix T k) :=
  Measurable.of_eval fun t ↦ hT t.1

/-- For any mutually independent sequence of measurable minibatches `T : ℕ → Ω → Fin τ → ι`, the
current minibatch `T k` is independent of the prefix `minibatchPrefix T k`. -/
theorem indepFun_minibatchPrefix {τ : ℕ} {T : ℕ → Ω → Fin τ → ι}
    (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ) (k : ℕ) :
    IndepFun (T k) (minibatchPrefix T k) μ := by
  have hdisj : Disjoint ({k} : Finset ℕ) (Finset.range k) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_range]; exact lt_irrefl k
  have hfin := hT_indep.indepFun_finset ({k} : Finset ℕ) (Finset.range k) hdisj hT_meas
  have hφ₁ : Measurable (fun f : ({k} : Finset ℕ) → Fin τ → ι ↦
      f ⟨k, Finset.mem_singleton_self k⟩) := measurable_pi_apply _
  have hφ₂ : Measurable (fun (f : Finset.range k → Fin τ → ι) (t : Fin k) ↦
      f ⟨t.1, Finset.mem_range.mpr t.isLt⟩) :=
    Measurable.of_eval fun t ↦
      measurable_pi_apply (a := (⟨t.1, Finset.mem_range.mpr t.isLt⟩ : Finset.range k))
  exact hfin.comp hφ₁ hφ₂

variable [Finite ι] [MeasurableSingletonClass ι]

/-- **General independence of `T k` from the step-`k` iterate `inexactProxIter`**: for any mutually
independent sequence of measurable minibatches `T : ℕ → Ω → Fin τ → ι` on `(Ω, μ)` and any
measurable space structure on `E` (requiring zero continuity or separability hypotheses on `gf`,
`proxEst`, or `E` because `Fin k → Fin τ → ι` is finite and discrete), `T k` is independent of
`ω ↦ inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k`. -/
theorem indepFun_inexactProxIter [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {τ : ℕ} (gf : ι → E → E) (proxEst : ℕ → ι → E → E) (β : ℝ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ)
    (x₀ : E) (k : ℕ) :
    IndepFun (T k) (fun ω ↦ inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k) μ := by
  have hmap_meas : Measurable (inexactProxPrefixMap (τ := τ) gf proxEst β x₀ k) :=
    fun s _ ↦ (Set.toFinite (inexactProxPrefixMap (τ := τ) gf proxEst β x₀ k ⁻¹' s)).measurableSet
  have heq : (fun ω ↦ inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k) =
      inexactProxPrefixMap (τ := τ) gf proxEst β x₀ k ∘ minibatchPrefix T k :=
    funext (inexactProxIter_eq_prefixMap gf proxEst β T x₀ k)
  rw [heq]
  exact (indepFun_minibatchPrefix hT_meas hT_indep k).comp measurable_id hmap_meas

/-- General independence of `T k` from the step-`k` `FO-MuML` iterate `foMumlIter` on any
probability space `(Ω, μ)`. -/
theorem indepFun_foMumlIter [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ)
    (x₀ : E) (k : ℕ) :
    IndepFun (T k) (fun ω ↦ foMumlIter gf α β s (fun m ↦ T m ω) x₀ k) μ := by
  simp_rw [foMumlIter_eq_inexactProxIter]
  exact indepFun_inexactProxIter gf _ β hT_meas hT_indep x₀ k

/-- General independence of `T k` from the step-`k` `FO-MAML` iterate `foMamlIter` on any
probability space `(Ω, μ)`. -/
theorem indepFun_foMamlIter [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {τ : ℕ} (gf : ι → E → E) (α β : ℝ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ)
    (x₀ : E) (k : ℕ) :
    IndepFun (T k) (fun ω ↦ foMamlIter gf α β (fun m ↦ T m ω) x₀ k) μ := by
  simp_rw [foMamlIter_eq_inexactProxIter]
  exact indepFun_inexactProxIter gf _ β hT_meas hT_indep x₀ k

/-- Every functional `h ∘ X_k` of `inexactProxIter` at finite horizon `k` is strongly measurable
and bounded (hence `μ`-integrable on any finite measure space) with zero continuity or
separability assumptions on `h` or `E`, because `X_k` factors measurably through the finite type
`Fin k → Fin τ → ι`. -/
theorem integrable_comp_inexactProxIter [AddCommGroup E] [Module ℝ E]
    {F : Type*} [NormedAddCommGroup F] [IsFiniteMeasure μ]
    {τ : ℕ} (gf : ι → E → E) (proxEst : ℕ → ι → E → E) (β : ℝ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m))
    (x₀ : E) (k : ℕ) (h : E → F) :
    Integrable (fun ω ↦ h (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k)) μ := by
  classical
  let _ : Fintype (Fin k → Fin τ → ι) := Fintype.ofFinite (Fin k → Fin τ → ι)
  let ψ : (Fin k → Fin τ → ι) → F := fun p ↦ h (inexactProxPrefixMap gf proxEst β x₀ k p)
  have hψ_sm : StronglyMeasurable ψ := StronglyMeasurable.of_discrete
  have hsm : StronglyMeasurable
      (fun ω ↦ h (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k)) := by
    have heq : (fun ω ↦ h (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ k)) =
        ψ ∘ minibatchPrefix T k :=
      funext fun ω ↦ congr_arg h (inexactProxIter_eq_prefixMap gf proxEst β T x₀ k ω)
    rw [heq]
    exact hψ_sm.comp_measurable (measurable_minibatchPrefix hT_meas k)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p : Fin k → Fin τ → ι, ‖ψ p‖ ≤ C := by
    by_cases hne : (Finset.univ : Finset (Fin k → Fin τ → ι)).Nonempty
    · refine ⟨(Finset.univ.image (fun p : Fin k → Fin τ → ι ↦ ‖ψ p‖)).max' (hne.image _),
        fun p ↦ ?_⟩
      exact Finset.le_max' (Finset.univ.image (fun p : Fin k → Fin τ → ι ↦ ‖ψ p‖)) ‖ψ p‖
        (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · exact ⟨0, fun p ↦ (hne ⟨p, Finset.mem_univ p⟩).elim⟩
  refine (MemLp.of_bound hsm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_top
  simpa only [ψ, inexactProxIter_eq_prefixMap] using hC (minibatchPrefix T k ω)

/-- Specialization of `Papers.arxiv_2301_06806.integrable_comp_inexactProxIter` to `FO-MuML`
iterates. -/
theorem integrable_comp_foMumlIter [AddCommGroup E] [Module ℝ E]
    {F : Type*} [NormedAddCommGroup F] [IsFiniteMeasure μ]
    {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m))
    (x₀ : E) (k : ℕ) (h : E → F) :
    Integrable (fun ω ↦ h (foMumlIter gf α β s (fun m ↦ T m ω) x₀ k)) μ := by
  simp_rw [foMumlIter_eq_inexactProxIter]
  exact integrable_comp_inexactProxIter gf _ β hT_meas x₀ k h

/-- Specialization of `Papers.arxiv_2301_06806.integrable_comp_inexactProxIter` to `FO-MAML`
iterates. -/
theorem integrable_comp_foMamlIter [AddCommGroup E] [Module ℝ E]
    {F : Type*} [NormedAddCommGroup F] [IsFiniteMeasure μ]
    {τ : ℕ} (gf : ι → E → E) (α β : ℝ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m))
    (x₀ : E) (k : ℕ) (h : E → F) :
    Integrable (fun ω ↦ h (foMamlIter gf α β (fun m ↦ T m ω) x₀ k)) μ := by
  simp_rw [foMamlIter_eq_inexactProxIter]
  exact integrable_comp_inexactProxIter gf _ β hT_meas x₀ k h

end ProcessIndependence

section ConcreteProcessIndependence

variable {ι E : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- Concrete instantiation on `Papers.arxiv_2301_06806.MinibatchSampleSpace ι τ`: at step `k`,
`minibatchCoord k` is independent of `inexactProxIter` under `minibatchMeasure ι τ`. -/
theorem indepFun_minibatchCoord_inexactProxIter {τ : ℕ} (gf : ι → E → E)
    (proxEst : ℕ → ι → E → E) (β : ℝ) (x₀ : E) (k : ℕ) :
    IndepFun (minibatchCoord k) (fun ω ↦ inexactProxIter gf proxEst β ω x₀ k)
      (minibatchMeasure ι τ) :=
  indepFun_inexactProxIter gf proxEst β measurable_minibatchCoord
    (iIndepFun_minibatchCoord ι τ) x₀ k

/-- Concrete instantiation on `Papers.arxiv_2301_06806.MinibatchSampleSpace ι τ`: at step `k`,
`minibatchCoord k` is independent of `foMumlIter` under `minibatchMeasure ι τ`. -/
theorem indepFun_minibatchCoord_foMumlIter {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ) (x₀ : E)
    (k : ℕ) :
    IndepFun (minibatchCoord k) (fun ω ↦ foMumlIter gf α β s ω x₀ k) (minibatchMeasure ι τ) :=
  indepFun_foMumlIter gf α β s measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ) x₀ k

/-- Concrete instantiation on `Papers.arxiv_2301_06806.MinibatchSampleSpace ι τ`: at step `k`,
`minibatchCoord k` is independent of `foMamlIter` under `minibatchMeasure ι τ`. -/
theorem indepFun_minibatchCoord_foMamlIter {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (x₀ : E) (k : ℕ) :
    IndepFun (minibatchCoord k) (fun ω ↦ foMamlIter gf α β ω x₀ k) (minibatchMeasure ι τ) :=
  indepFun_foMamlIter gf α β measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ) x₀ k

end ConcreteProcessIndependence

end CanonicalSampleSpace

/-! ### Non-Vacuity Witness on `MinibatchSampleSpace (Fin 2) 2` -/

section Witnesses

/-- Concrete non-vacuity witness on `MinibatchSampleSpace (Fin 2) 2` (`n = 2` tasks, batch size
`τ = 2`): `minibatchMeasure (Fin 2) 2` is a probability measure under which `minibatchCoord` is a
mutually independent uniform minibatch process, and for task gradients `gf 0 x = x - 1`,
`gf 1 x = x + 1` starting from `x₀ = 0` with `α = 1 / 2`, `β = 1 / 2`, the expected squared norm
after one `FO-MAML` step is strictly positive (`1 / 32`). -/
theorem witness_foMamlIter_minibatchMeasure_fin2 :
    let gf : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x - 1 else x + 1
    ∫ ω, ‖foMamlIter gf (1 / 2) (1 / 2) ω (0 : ℝ) 1‖ ^ 2 ∂(minibatchMeasure (Fin 2) 2) =
      1 / 32 := by
  intro gf
  have hstep : ∀ ω : MinibatchSampleSpace (Fin 2) 2,
      ‖foMamlIter gf (1 / 2) (1 / 2) ω (0 : ℝ) 1‖ ^ 2 =
        (1 / 4 : ℝ) * ‖minibatchMean (fun i : Fin 2 ↦ gf i (0 - (1 / 2 : ℝ) • gf i 0))
          (minibatchCoord 0 ω)‖ ^ 2 := fun ω ↦ by
    rw [foMamlIter_succ, foMamlIter_zero, foMamlStep_def, zero_sub, norm_neg, minibatchMean_def,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num; ring
  simp_rw [hstep]
  rw [integral_const_mul,
    integral_norm_minibatchMean_sq_eq_of_map_eq (by decide : 0 < 2)
      (measurable_minibatchCoord 0).aemeasurable (map_minibatchCoord (Fin 2) 2 0)]
  simp only [gf, taskMean_def, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub,
    zero_add, smul_eq_mul, Real.norm_eq_abs, Fintype.card_fin]
  norm_num

end Witnesses

end Papers.arxiv_2301_06806

end
