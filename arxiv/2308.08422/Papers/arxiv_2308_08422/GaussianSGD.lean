module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08422.Smoothing
public import Papers.arxiv_2308_08422.StochasticRates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Batch Gaussian-Smoothed Stochastic Gradient Descent Rates

Formalization of Section 4 (Theorem 3) of Vladimir Norkin, Alois Pichler, and Anton Kozyriev,
"Constrained Global Optimization by Smoothing" (`arXiv:2308.08422`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Product Gaussian batch measure `gaussBatchMeasure` on `Fin K → E`, batch two-point
   finite-difference estimator `batchGaussGradEstimator`, unbiasedness
   `𝔼[η_t | x_t] = ∇F_{h_t}(x_t)`, and batch second-moment bound
   `𝔼[‖η_t‖^2 | x_t] ≤ 2 L^2 (1 + (9 n + 17) / K)` via coordinate independence.
2. Projected Gaussian-smoothed SGD sequence `gaussSGDSequence` and telescoping convergence bound.
3. All three convergence rate regimes of Theorem 3 (`paper.tex:336-360`):
   - `theorem3_constStep_le`: constant step size and constant smoothing radius;
   - `theorem3_diminishingStep_constSmooth_le`: `O(1/√(t+1))` diminishing step sizes and constant
     smoothing radius;
   - `theorem3_diminishingStep_diminishingSmooth_le`: diminishing step sizes and diminishing
     smoothing radii `h_t = L ρ_t / K`.
4. Non-vacuity witness instantiating all three bounds on `EuclideanSpace ℝ (Fin 1)`.
-/

public section

namespace Papers.arxiv_2308_08422

open Filter MeasureTheory Metric Module ProbabilityTheory Set Finset
open scoped NNReal Topology InnerProductSpace

/-! ### Batch Gaussian two-point estimator and second-moment bound -/

/-- Product standard Gaussian measure on `K`-sample batches `Fin K → E`. -/
noncomputable def gaussBatchMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (K : ℕ) : Measure (Fin K → E) :=
  Measure.pi (fun _ : Fin K ↦ ProbabilityTheory.stdGaussian E)

/-- Definitional unfolding of `gaussBatchMeasure`. -/
theorem gaussBatchMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (K : ℕ) :
    gaussBatchMeasure E K = Measure.pi (fun _ : Fin K ↦ ProbabilityTheory.stdGaussian E) := by
  rfl

/-- `gaussBatchMeasure E K` is a probability measure. -/
instance isProbabilityMeasure_gaussBatchMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (K : ℕ) :
    IsProbabilityMeasure (gaussBatchMeasure E K) := by
  rw [gaussBatchMeasure_def]; infer_instance

section BatchGaussianEstimator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mini-batch average of `K` two-point Gaussian finite-difference gradient estimators. -/
noncomputable def batchGaussGradEstimator (F : E → ℝ) (h : ℝ) (K : ℕ) (x : E)
    (v : Fin K → E) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, gaussTwoPointEstimator F h x (v k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `batchGaussGradEstimator`. -/
theorem batchGaussGradEstimator_def (F : E → ℝ) (h : ℝ) (K : ℕ) (x : E) :
    batchGaussGradEstimator F h K x =
      fun v ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gaussTwoPointEstimator F h x (v k) := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise unfolding of `batchGaussGradEstimator`. -/
@[simp] theorem batchGaussGradEstimator_apply (F : E → ℝ) (h : ℝ) (K : ℕ) (x : E)
    (v : Fin K → E) :
    batchGaussGradEstimator F h K x v =
      (K : ℝ)⁻¹ • ∑ k : Fin K, gaussTwoPointEstimator F h x (v k) := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_gaussTwoPointEstimator {F : E → ℝ} (hF : Continuous F) (h : ℝ) :
    Continuous (Function.uncurry (gaussTwoPointEstimator F h)) := by
  simp only [Function.uncurry_def, gaussTwoPointEstimator_def]
  exact (continuous_const.mul ((hF.comp (continuous_fst.add
    (continuous_const.smul continuous_snd))).sub (hF.comp (continuous_fst.sub
    (continuous_const.smul continuous_snd))))).smul continuous_snd

private lemma continuous_finsetSum {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [AddCommMonoid G] [ContinuousAdd G] {ι : Type*} (s : Finset ι) {f : ι → X → G}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_batchGaussGradEstimator {F : E → ℝ} (hF : Continuous F) (h : ℝ)
    (K : ℕ) : Continuous (Function.uncurry (batchGaussGradEstimator F h K)) := by
  simp only [Function.uncurry_def, batchGaussGradEstimator_def]
  exact continuous_const.smul (continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_gaussTwoPointEstimator hF h).comp
      (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_gaussTwoPointEstimator_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {h : ℝ} (hh : 0 < h) (x η : E) :
    ‖gaussTwoPointEstimator F h x η‖ ≤ (L : ℝ) * ‖η‖ ^ 2 := by
  have hlip := hF.dist_le_mul (x + h • η) (x - h • η)
  rw [Real.dist_eq, dist_eq_norm, show (x + h • η) - (x - h • η) = (2 * h) • η by module,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hlip
  rw [gaussTwoPointEstimator_apply, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.2 (by positivity : 0 < 2 * h))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip (by positivity))
    (norm_nonneg _)).trans_eq (by field_simp)

private lemma integrable_norm_sq_stdGaussian :
    Integrable (fun η : E ↦ ‖η‖ ^ 2) (stdGaussian E) := by
  have hmem : MemLp (fun η : E ↦ ‖id η‖ ^ (2 : ℝ)) (2 / 2) (stdGaussian E) :=
    (memLp_norm_rpow_iff (q := 2) (by fun_prop) (by simp) (by simp)).mpr
      (IsGaussian.memLp_id (stdGaussian E) 2 (by simp))
  rw [ENNReal.div_self (by simp) (by simp)] at hmem
  simpa using memLp_one_iff_integrable.mp hmem

private lemma integrable_norm_pow4_stdGaussian :
    Integrable (fun η : E ↦ ‖η‖ ^ 4) (stdGaussian E) := by
  have hmem : MemLp (fun η : E ↦ ‖id η‖ ^ (4 : ℝ)) (4 / 4) (stdGaussian E) :=
    (memLp_norm_rpow_iff (q := 4) (by fun_prop) (by simp) (by simp)).mpr
      (IsGaussian.memLp_id (stdGaussian E) 4 (by simp))
  rw [ENNReal.div_self (by simp) (by simp)] at hmem
  simpa using memLp_one_iff_integrable.mp hmem

private lemma integrable_gaussTwoPointEstimator {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {h : ℝ} (hh : 0 < h) (x : E) :
    Integrable (gaussTwoPointEstimator F h x) (stdGaussian E) := by
  have hcont : Continuous (gaussTwoPointEstimator F h x) :=
    (continuous_gaussTwoPointEstimator hF.continuous h).comp (continuous_const.prodMk continuous_id)
  exact ((integrable_norm_sq_stdGaussian).const_mul (L : ℝ)).mono'
    hcont.aestronglyMeasurable
    (Eventually.of_forall fun η ↦ norm_gaussTwoPointEstimator_le hF hh x η)

private lemma integrable_norm_gaussTwoPointEstimator_sq {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (x : E) :
    Integrable (fun η ↦ ‖gaussTwoPointEstimator F h x η‖ ^ 2) (stdGaussian E) := by
  have hcont : Continuous (fun η ↦ ‖gaussTwoPointEstimator F h x η‖ ^ 2) :=
    (((continuous_gaussTwoPointEstimator hF.continuous h).comp
      (continuous_const.prodMk continuous_id)).norm).pow 2
  refine ((integrable_norm_pow4_stdGaussian).const_mul ((L : ℝ) ^ 2)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_gaussTwoPointEstimator_le hF hh x η) 2).trans_eq
    (by ring)

private lemma integrable_finsetSum {Ω G : Type*} [MeasurableSpace Ω] {μ0 : Measure Ω}
    [NormedAddCommGroup G] {ι : Type*} (s : Finset ι) {f : ι → Ω → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ0) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {Ω G : Type*} [MeasurableSpace Ω] {μ0 : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} (s : Finset ι) {f : ι → Ω → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ0) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ0 = ∑ i ∈ s, ∫ ω, f i ω ∂μ0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [BorelSpace E] in
private lemma measurePreserving_eval_gaussBatchMeasure (K : ℕ) (k : Fin K) :
    MeasurePreserving (fun v : Fin K → E ↦ v k) (gaussBatchMeasure E K) (stdGaussian E) := by
  rw [gaussBatchMeasure_def]
  exact measurePreserving_eval (fun _ : Fin K ↦ stdGaussian E) k

omit [BorelSpace E] in
private lemma measurePreserving_pair_gaussBatchMeasure (K : ℕ) {k j : Fin K} (hkj : k ≠ j) :
    MeasurePreserving (fun v : Fin K → E ↦ (v k, v j)) (gaussBatchMeasure E K)
      ((stdGaussian E).prod (stdGaussian E)) := by
  refine ⟨(measurable_pi_apply k).prodMk (measurable_pi_apply j), ?_⟩
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  let S : Fin K → Set E := fun i ↦ if i = k then A else if i = j then B else Set.univ
  have hpre : (fun v : Fin K → E ↦ (v k, v j)) ⁻¹' (A ×ˢ B) = Set.univ.pi S := by
    ext v
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, S]
    refine ⟨fun ⟨hvA, hvB⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h k, ?_⟩⟩
    · split_ifs with hik hij
      · simpa [hik] using hvA
      · simpa [hij] using hvB
      · exact Set.mem_univ _
    · have hj : v j ∈ if j = k then A else if j = j then B else Set.univ := h j
      split_ifs at hj with hjk hjj
      · exact (hkj hjk.symm).elim
      · exact hj
      · exact (hjj rfl).elim
  have hmeas_pair : Measurable (fun v : Fin K → E ↦ (v k, v j)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply j)
  rw [Measure.map_apply hmeas_pair (hA.prod hB), hpre, gaussBatchMeasure_def, Measure.pi_pi]
  have hrest : ∀ i ∈ (Finset.univ.erase j).erase k,
      (stdGaussian E) (S i) = 1 := fun i hi ↦ by
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [S, hik, hij]
  have hk_mem : k ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem,
    Finset.prod_eq_one hrest]
  simp [S, hkj.symm, mul_comm]

/-- **Unbiasedness of `batchGaussGradEstimator`**: for `1 ≤ K`, `L`-Lipschitz `F`, and `0 < h`,
the batch average two-point Gaussian estimator has expectation
`gradient (gaussSmoothedFun h F) x`. -/
theorem integral_batchGaussGradEstimator {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 1 ≤ K) (x : E) :
    ∫ v, batchGaussGradEstimator F h K x v ∂(gaussBatchMeasure E K) =
      gradient (gaussSmoothedFun h F) x := by
  have hint_k (k : Fin K) :
      Integrable (fun v : Fin K → E ↦ gaussTwoPointEstimator F h x (v k))
        (gaussBatchMeasure E K) :=
    (measurePreserving_eval_gaussBatchMeasure K k).integrable_comp_of_integrable
      (integrable_gaussTwoPointEstimator hF hh x)
  have hint_eq (k : Fin K) :
      ∫ v : Fin K → E, gaussTwoPointEstimator F h x (v k) ∂(gaussBatchMeasure E K) =
        gradient (gaussSmoothedFun h F) x := by
    have hmp : MeasurePreserving (fun v : Fin K → E ↦ v k) (gaussBatchMeasure E K)
        (stdGaussian E) := measurePreserving_eval_gaussBatchMeasure K k
    have hmeas : AEStronglyMeasurable (gaussTwoPointEstimator F h x) (stdGaussian E) :=
      ((continuous_gaussTwoPointEstimator hF.continuous h).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hmap : ∫ η, gaussTwoPointEstimator F h x η ∂stdGaussian E =
        ∫ v : Fin K → E, gaussTwoPointEstimator F h x (v k) ∂(gaussBatchMeasure E K) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hmeas)]
    rw [← hmap, ← (gradient_gaussSmoothedFun_eq_twoPoint_of_lipschitz hF hh x).2]
  simp_rw [batchGaussGradEstimator_apply]
  rw [integral_smul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  simp_rw [hint_eq]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ K, smul_smul, inv_mul_cancel₀ hKne, one_smul]

/-- Integrability of `batchGaussGradEstimator F h K x` under `gaussBatchMeasure E K`. -/
theorem integrable_batchGaussGradEstimator {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    {h : ℝ} (hh : 0 < h) (K : ℕ) (x : E) :
    Integrable (batchGaussGradEstimator F h K x) (gaussBatchMeasure E K) := by
  simp_rw [batchGaussGradEstimator_def]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    (measurePreserving_eval_gaussBatchMeasure K k).integrable_comp_of_integrable
      (integrable_gaussTwoPointEstimator hF hh x)).smul (K : ℝ)⁻¹

private lemma norm_gradient_gaussSmoothedFun_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (h : ℝ) (x : E) :
    ‖gradient (gaussSmoothedFun h F) x‖ ≤ (L : ℝ) := by
  have hlip := lipschitzWith_gaussSmoothedFun hF h
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hlip

private lemma norm_add_sq_le_two_mul_norm_sq_add {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (u w : G) :
    ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 := norm_add_sq_real u w
  have h2 := norm_sub_sq_real u w
  have h3 : 0 ≤ ‖u - w‖ ^ 2 := sq_nonneg _
  linarith

omit [BorelSpace E] in
private lemma integral_norm_sub_mean_sq (μ0 : Measure E) [IsProbabilityMeasure μ0]
    {g : E → E} (hg : Integrable g μ0) (hsq : Integrable (fun η ↦ ‖g η‖ ^ 2) μ0) :
    ∫ η, ‖g η - ∫ ζ, g ζ ∂μ0‖ ^ 2 ∂μ0 =
      (∫ η, ‖g η‖ ^ 2 ∂μ0) - ‖∫ ζ, g ζ ∂μ0‖ ^ 2 := by
  set m : E := ∫ ζ, g ζ ∂μ0
  have hint_in : Integrable (fun η ↦ ⟪g η, m⟫_ℝ) μ0 := hg.inner_const m
  have hsub_int : Integrable (fun η ↦ ‖g η‖ ^ 2 - 2 * ⟪g η, m⟫_ℝ) μ0 :=
    hsq.sub (hint_in.const_mul 2)
  have hrew : (fun η ↦ ‖g η - m‖ ^ 2) = fun η ↦ ‖g η‖ ^ 2 - 2 * ⟪g η, m⟫_ℝ + ‖m‖ ^ 2 := by
    ext η; rw [norm_sub_sq_real]
  rw [hrew, integral_add hsub_int (integrable_const _),
    integral_sub hsq (hint_in.const_mul 2), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  have hinner : ∫ η, ⟪g η, m⟫_ℝ ∂μ0 = ‖m‖ ^ 2 := by
    rw [show (fun η ↦ ⟪g η, m⟫_ℝ) = (fun η ↦ ⟪m, g η⟫_ℝ) from funext fun η ↦ real_inner_comm _ _,
      integral_inner hg m, real_inner_self_eq_norm_sq]
  rw [hinner]; ring

private lemma integrable_norm_batchGaussGradEstimator_sq {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) (K : ℕ) (x : E) :
    Integrable (fun v ↦ ‖batchGaussGradEstimator F h K x v‖ ^ 2) (gaussBatchMeasure E K) := by
  have hcont : Continuous (fun v ↦ ‖batchGaussGradEstimator F h K x v‖ ^ 2) :=
    (((continuous_batchGaussGradEstimator hF.continuous h K).comp
      (continuous_const.prodMk continuous_id)).norm).pow 2
  have hdom : Integrable (fun v : Fin K → E ↦
      ((K : ℝ)⁻¹ ^ 2 * (K : ℝ)) * ∑ k : Fin K, ‖gaussTwoPointEstimator F h x (v k)‖ ^ 2)
      (gaussBatchMeasure E K) :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (measurePreserving_eval_gaussBatchMeasure K k).integrable_comp_of_integrable
        (integrable_norm_gaussTwoPointEstimator_sq hF hh x)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), batchGaussGradEstimator_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)), mul_pow]
  have hcs_gen (s : Finset (Fin K)) :
      (∑ k ∈ s, ‖gaussTwoPointEstimator F h x (v k)‖) ^ 2 ≤
        (s.card : ℝ) * ∑ k ∈ s, ‖gaussTwoPointEstimator F h x (v k)‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
          Nat.cast_add, Nat.cast_one]
        have hcross : 2 * ‖gaussTwoPointEstimator F h x (v a)‖ *
            ∑ k ∈ s, ‖gaussTwoPointEstimator F h x (v k)‖ ≤
            (s.card : ℝ) * ‖gaussTwoPointEstimator F h x (v a)‖ ^ 2 +
              ∑ k ∈ s, ‖gaussTwoPointEstimator F h x (v k)‖ ^ 2 := by
          rw [Finset.mul_sum]
          have hsum_le : ∑ k ∈ s, 2 * ‖gaussTwoPointEstimator F h x (v a)‖ *
              ‖gaussTwoPointEstimator F h x (v k)‖ ≤
              ∑ k ∈ s, (‖gaussTwoPointEstimator F h x (v a)‖ ^ 2 +
                ‖gaussTwoPointEstimator F h x (v k)‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ two_mul_le_add_sq _ _
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
          exact hsum_le
        nlinarith [sq_nonneg (‖gaussTwoPointEstimator F h x (v a)‖)]
  have hcs := hcs_gen Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have htri : ‖∑ k : Fin K, gaussTwoPointEstimator F h x (v k)‖ ^ 2 ≤
      (∑ k : Fin K, ‖gaussTwoPointEstimator F h x (v k)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  exact (mul_le_mul_of_nonneg_left (htri.trans hcs) (sq_nonneg _)).trans_eq (by ring)

/-- **Batch Gaussian second-moment bound**: for `1 ≤ K`, `L`-Lipschitz `F`, and `0 < h`,
`𝔼[‖batchGaussGradEstimator F h K x‖^2] ≤ 2 L^2 (1 + (9 n + 17) / K)`. -/
theorem integral_norm_batchGaussGradEstimator_sq_le {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 1 ≤ K) (x : E) :
    ∫ v, ‖batchGaussGradEstimator F h K x v‖ ^ 2 ∂(gaussBatchMeasure E K) ≤
      2 * (L : ℝ) ^ 2 * (1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)) := by
  set P := gaussBatchMeasure E K
  set g : E → E := gaussTwoPointEstimator F h x
  set μ : E := gradient (gaussSmoothedFun h F) x
  have hμ_eq : ∫ η, g η ∂stdGaussian E = μ :=
    (gradient_gaussSmoothedFun_eq_twoPoint_of_lipschitz hF hh x).2.symm
  have hg_int := integrable_gaussTwoPointEstimator hF hh x
  have hg_sq_int := integrable_norm_gaussTwoPointEstimator_sq hF hh x
  set δ : Fin K → (Fin K → E) → E := fun k v ↦ g (v k) - μ
  have hδ_int (k : Fin K) : Integrable (δ k) P :=
    ((measurePreserving_eval_gaussBatchMeasure K k).integrable_comp_of_integrable hg_int).sub
      (integrable_const μ)
  have hδ_sq_int (k : Fin K) : Integrable (fun v ↦ ‖δ k v‖ ^ 2) P := by
    have h1 : Integrable (fun v ↦ 2 * ‖g (v k)‖ ^ 2 + 2 * ‖μ‖ ^ 2) P :=
      (((measurePreserving_eval_gaussBatchMeasure K k).integrable_comp_of_integrable
        hg_sq_int).const_mul 2).add (integrable_const _)
    refine h1.mono' ((hδ_int k).1.norm.pow 2) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [δ, sub_eq_add_neg] using norm_add_sq_le_two_mul_norm_sq_add (g (v k)) (-μ)
  have hinner_int (k j : Fin K) : Integrable (fun v ↦ ⟪δ k v, δ j v⟫_ℝ) P := by
    have hcont : Continuous (fun v ↦ ⟪δ k v, δ j v⟫_ℝ) :=
      (((continuous_gaussTwoPointEstimator hF.continuous h).comp
        (continuous_const.prodMk (continuous_apply k))).sub continuous_const).inner
        (((continuous_gaussTwoPointEstimator hF.continuous h).comp
          (continuous_const.prodMk (continuous_apply j))).sub continuous_const)
    refine (((hδ_sq_int k).add (hδ_sq_int j)).const_mul (1 / 2 : ℝ)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have habs := abs_real_inner_le_norm (δ k v) (δ j v)
    have hsq : 0 ≤ (‖δ k v‖ - ‖δ j v‖) ^ 2 := sq_nonneg _
    linarith
  have hoff_diag {k j : Fin K} (hkj : k ≠ j) : ∫ v, ⟪δ k v, δ j v⟫_ℝ ∂P = 0 := by
    let φ : E × E → ℝ := fun p ↦ ⟪g p.1 - μ, g p.2 - μ⟫_ℝ
    have hφ_cont : Continuous φ :=
      (((continuous_gaussTwoPointEstimator hF.continuous h).comp
        (continuous_const.prodMk continuous_fst)).sub continuous_const).inner
        (((continuous_gaussTwoPointEstimator hF.continuous h).comp
          (continuous_const.prodMk continuous_snd)).sub continuous_const)
    have hmp : MeasurePreserving (fun v : Fin K → E ↦ (v k, v j)) (gaussBatchMeasure E K)
        ((stdGaussian E).prod (stdGaussian E)) := measurePreserving_pair_gaussBatchMeasure K hkj
    have hφ_int : Integrable φ ((stdGaussian E).prod (stdGaussian E)) :=
      (hmp.integrable_comp hφ_cont.aestronglyMeasurable).mp (hinner_int k j)
    have hmap : ∫ p, φ p ∂((stdGaussian E).prod (stdGaussian E)) =
        ∫ v : Fin K → E, φ (v k, v j) ∂(gaussBatchMeasure E K) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ hφ_cont.aestronglyMeasurable)]
    rw [show (∫ v, ⟪δ k v, δ j v⟫_ℝ ∂P) = ∫ v, φ (v k, v j) ∂(gaussBatchMeasure E K) from rfl,
      ← hmap, integral_prod φ hφ_int]
    have hinner0 (a : E) : ∫ b, ⟪g a - μ, g b - μ⟫_ℝ ∂stdGaussian E = 0 := by
      have hint_sub : Integrable (fun b ↦ g b - μ) (stdGaussian E) :=
        hg_int.sub (integrable_const μ)
      rw [integral_inner hint_sub (g a - μ),
        integral_sub hg_int (integrable_const μ), hμ_eq, integral_const]
      simp
    simp_rw [φ, hinner0, integral_zero]
  have hdiag (k : Fin K) :
      ∫ v, ⟪δ k v, δ k v⟫_ℝ ∂P = (∫ η, ‖g η‖ ^ 2 ∂stdGaussian E) - ‖μ‖ ^ 2 := by
    have hψ_cont : Continuous (fun η ↦ ‖g η - μ‖ ^ 2) :=
      ((((continuous_gaussTwoPointEstimator hF.continuous h).comp
        (continuous_const.prodMk continuous_id)).sub continuous_const).norm).pow 2
    have hmp : MeasurePreserving (fun v : Fin K → E ↦ v k) (gaussBatchMeasure E K)
        (stdGaussian E) := measurePreserving_eval_gaussBatchMeasure K k
    have hmap : ∫ η, ‖g η - μ‖ ^ 2 ∂stdGaussian E =
        ∫ v : Fin K → E, ‖g (v k) - μ‖ ^ 2 ∂(gaussBatchMeasure E K) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ hψ_cont.aestronglyMeasurable)]
    simp_rw [real_inner_self_eq_norm_sq, δ]
    rw [show (∫ v, ‖g (v k) - μ‖ ^ 2 ∂P) =
      ∫ v : Fin K → E, ‖g (v k) - μ‖ ^ 2 ∂(gaussBatchMeasure E K) from rfl, ← hmap, ← hμ_eq]
    exact integral_norm_sub_mean_sq (stdGaussian E) hg_int hg_sq_int
  have hsum_orth :
      ∫ v, ‖(K : ℝ)⁻¹ • ∑ k : Fin K, δ k v‖ ^ 2 ∂P =
        (K : ℝ)⁻¹ * ((∫ η, ‖g η‖ ^ 2 ∂stdGaussian E) - ‖μ‖ ^ 2) := by
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnorm_eq (v : Fin K → E) :
        ‖(K : ℝ)⁻¹ • ∑ k : Fin K, δ k v‖ ^ 2 =
          (K : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ, ⟪δ k v, δ j v⟫_ℝ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)),
        mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]
    simp_rw [hnorm_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hinner_int k j]
    have hrow (k : Fin K) :
        ∑ j ∈ Finset.univ, ∫ v, ⟪δ k v, δ j v⟫_ℝ ∂P =
          (∫ η, ‖g η‖ ^ 2 ∂stdGaussian E) - ‖μ‖ ^ 2 := by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ hoff_diag hjk.symm)
        (fun hk ↦ (hk (Finset.mem_univ k)).elim), hdiag k]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hinner_int _ j, hrow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKne]
  have hdecomp (v : Fin K → E) :
      batchGaussGradEstimator F h K x v = ((K : ℝ)⁻¹ • ∑ k : Fin K, δ k v) + μ := by
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_δ : (∑ k : Fin K, δ k v) = (∑ k : Fin K, g (v k)) - (K : ℝ) • μ := by
      simp [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    rw [batchGaussGradEstimator_apply, hsum_δ, smul_sub, smul_smul, inv_mul_cancel₀ hKne,
      one_smul, sub_add_cancel]
  have hpoint (v : Fin K → E) :
      ‖batchGaussGradEstimator F h K x v‖ ^ 2 ≤
        2 * ‖(K : ℝ)⁻¹ • ∑ k : Fin K, δ k v‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
    rw [hdecomp v]; exact norm_add_sq_le_two_mul_norm_sq_add _ _
  have hint_orth : Integrable (fun v ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K, δ k v‖ ^ 2) P := by
    have hcont : Continuous (fun v ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K, δ k v‖ ^ 2) :=
      ((continuous_const.smul (continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_gaussTwoPointEstimator hF.continuous h).comp
          (continuous_const.prodMk (continuous_apply k))).sub continuous_const)).norm).pow 2
    have h1 : Integrable (fun v ↦ 2 * ‖batchGaussGradEstimator F h K x v‖ ^ 2 + 2 * ‖μ‖ ^ 2) P :=
      ((integrable_norm_batchGaussGradEstimator_sq hF hh K x).const_mul 2).add
        (integrable_const _)
    refine h1.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), show (K : ℝ)⁻¹ • ∑ k : Fin K, δ k v =
      batchGaussGradEstimator F h K x v + (-μ) by rw [hdecomp v]; abel]
    simpa only [norm_neg] using
      norm_add_sq_le_two_mul_norm_sq_add (batchGaussGradEstimator F h K x v) (-μ)
  have hint_le :
      ∫ v, ‖batchGaussGradEstimator F h K x v‖ ^ 2 ∂P ≤
        ∫ v, (2 * ‖(K : ℝ)⁻¹ • ∑ k : Fin K, δ k v‖ ^ 2 + 2 * ‖μ‖ ^ 2) ∂P :=
    integral_mono (integrable_norm_batchGaussGradEstimator_sq hF hh K x)
      ((hint_orth.const_mul 2).add (integrable_const _)) hpoint
  rw [integral_add (hint_orth.const_mul 2) (integrable_const _), integral_const_mul,
    hsum_orth, integral_const] at hint_le
  simp only [probReal_univ, one_smul] at hint_le
  have hns := integral_norm_gaussTwoPointEstimator_sq_le hF hh x
  have hgrad := norm_gradient_gaussSmoothedFun_le hF h x
  have hgrad_sq : ‖μ‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mK : 0 ≤ 1 - (K : ℝ)⁻¹ := by
    rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  have h1 : 2 * ((K : ℝ)⁻¹ * ((∫ η, ‖g η‖ ^ 2 ∂stdGaussian E) - ‖μ‖ ^ 2)) + 2 * ‖μ‖ ^ 2 =
      2 * ((K : ℝ)⁻¹ * (∫ η, ‖g η‖ ^ 2 ∂stdGaussian E) + (1 - (K : ℝ)⁻¹) * ‖μ‖ ^ 2) := by
    ring
  have h2 : 2 * ((K : ℝ)⁻¹ * (∫ η, ‖g η‖ ^ 2 ∂stdGaussian E) + (1 - (K : ℝ)⁻¹) * ‖μ‖ ^ 2) ≤
      2 * ((K : ℝ)⁻¹ * (9 * ((finrank ℝ E : ℝ) + 2) * (L : ℝ) ^ 2) +
        (1 - (K : ℝ)⁻¹) * (L : ℝ) ^ 2) := by
    gcongr
  have h3 : 2 * ((K : ℝ)⁻¹ * (9 * ((finrank ℝ E : ℝ) + 2) * (L : ℝ) ^ 2) +
      (1 - (K : ℝ)⁻¹) * (L : ℝ) ^ 2) =
      2 * (L : ℝ) ^ 2 * (1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)) := by
    field_simp [hKpos.ne']; ring
  linarith

end BatchGaussianEstimator

/-! ### Batch Gaussian-smoothed projected SGD trajectory and telescoping bound -/

section BatchGaussianTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Projected stochastic gradient sequence driven by batch Gaussian two-point estimators. -/
noncomputable def gaussSGDSequence (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ) :
    ℕ → (ℕ → Fin K → E) → E :=
  projSGDIterate X x₁ ρ (fun t x v ↦ batchGaussGradEstimator F (h t) K x v)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `gaussSGDSequence`. -/
theorem gaussSGDSequence_def (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ) :
    gaussSGDSequence F X x₁ ρ h K =
      projSGDIterate X x₁ ρ (fun t x v ↦ batchGaussGradEstimator F (h t) K x v) := by
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Base-case evaluation `gaussSGDSequence ... 0 ω = x₁`. -/
@[simp] theorem gaussSGDSequence_zero (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ)
    (ω : ℕ → Fin K → E) : gaussSGDSequence F X x₁ ρ h K 0 ω = x₁ :=
  projSGDIterate_zero X x₁ ρ _ ω

omit [MeasurableSpace E] [BorelSpace E] in
/-- Recursive step evaluation for `gaussSGDSequence ... (t + 1) ω`. -/
@[simp] theorem gaussSGDSequence_succ (F : E → ℝ) (X : Set E) (x₁ : E) (ρ h : ℕ → ℝ) (K : ℕ)
    (t : ℕ) (ω : ℕ → Fin K → E) :
    gaussSGDSequence F X x₁ ρ h K (t + 1) ω =
      Optimization.metricProj X (gaussSGDSequence F X x₁ ρ h K t ω -
        ρ t • batchGaussGradEstimator F (h t) K (gaussSGDSequence F X x₁ ρ h K t ω) (ω t)) :=
  projSGDIterate_succ X x₁ ρ _ t ω

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every iterate of `gaussSGDSequence` lies in `X` when `x₁ ∈ X` and `X` is closed and convex. -/
theorem gaussSGDSequence_mem (F : E → ℝ) {X : Set E} {x₁ : E} (hx₁ : x₁ ∈ X)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (ρ h : ℕ → ℝ) (K t : ℕ) (ω : ℕ → Fin K → E) :
    gaussSGDSequence F X x₁ ρ h K t ω ∈ X :=
  projSGDIterate_mem hx₁ hclosed hconv ρ _ t ω

omit [MeasurableSpace E] [BorelSpace E] in
private lemma convexOn_inner_gradient_le_sub {Φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ Φ)
    {z : E} (hdiff : DifferentiableAt ℝ Φ z) (xStar : E) :
    ⟪gradient Φ z, xStar - z⟫_ℝ ≤ Φ xStar - Φ z := by
  have hline : HasDerivAt (fun s : ℝ ↦ Φ (z + s • (xStar - z))) (fderiv ℝ Φ z (xStar - z)) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, id_eq] using
      ((by simpa using hdiff.hasFDerivAt : HasFDerivAt Φ (fderiv ℝ Φ z)
        (z + (0 : ℝ) • (xStar - z))).comp 0
          (((hasFDerivAt_id (0 : ℝ)).smul_const (xStar - z)).const_add z)).hasDerivAt
  have htend : Tendsto (fun s : ℝ ↦ (Φ (z + s • (xStar - z)) - Φ z) / s)
      (𝓝[>] 0) (𝓝 (fderiv ℝ Φ z (xStar - z))) := by
    simp_rw [div_eq_inv_mul]; simpa using hline.tendsto_slope_zero_right
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (Φ (z + s • (xStar - z)) - Φ z) / s ≤ Φ xStar - Φ z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs0, hs1⟩
    have hcomb : z + s • (xStar - z) = (1 - s) • z + s • xStar := by module
    have hcv := hconv.2 (Set.mem_univ z) (Set.mem_univ xStar) (sub_nonneg.mpr hs1.le) hs0.le
      (sub_add_cancel 1 s)
    rw [hcomb, div_le_iff₀ hs0]
    simp only [smul_eq_mul] at hcv
    linarith
  have hle := le_of_tendsto htend hev
  rwa [gradient, InnerProductSpace.toDual_symm_apply]

private lemma measurable_gaussSGDSequence {F : E → ℝ} (hF : Continuous F) (X : Set E) (x₁ : E)
    (ρ h : ℕ → ℝ) (K t : ℕ) :
    Measurable (gaussSGDSequence F X x₁ ρ h K t) :=
  measurable_projSGDIterate X x₁ ρ _ t fun τ _ ↦
    (continuous_batchGaussGradEstimator hF (h τ) K).measurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_lipschitz_of_mem {G : E → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G)
    {X : Set E} (hbound : Bornology.IsBounded X) {D : ℝ} (hdiam : Metric.diam X ≤ D)
    {xStar : E} (hxStar : xStar ∈ X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → E} (hY_meas : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ X) :
    Integrable (fun ω ↦ G (Y ω)) P := by
  refine (integrable_const (|G xStar| + (L : ℝ) * D)).mono'
    (hG.continuous.measurable.comp hY_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hdist : ‖Y ω - xStar‖ ≤ D := by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hbound (hY_mem ω) hxStar).trans hdiam
  have hlip := hG.dist_le_mul (Y ω) xStar
  rw [Real.dist_eq, dist_eq_norm] at hlip
  rw [Real.norm_eq_abs]
  have habs := abs_sub_abs_le_abs_sub (G (Y ω)) (G xStar)
  have hmul : (L : ℝ) * ‖Y ω - xStar‖ ≤ (L : ℝ) * D := mul_le_mul_of_nonneg_left hdist L.2
  linarith

private lemma integrable_dist_sq_gaussSGDSequence {F : E → ℝ} (hF : Continuous F)
    {X : Set E} {x₁ xStar : E} (hx₁ : x₁ ∈ X) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hbound : Bornology.IsBounded X) {D : ℝ} (hdiam : Metric.diam X ≤ D) (hxStar : xStar ∈ X)
    (ρ h : ℕ → ℝ) (K t : ℕ) :
    Integrable (fun ω ↦ ‖xStar - gaussSGDSequence F X x₁ ρ h K t ω‖ ^ 2)
      (iidSeqMeasure (gaussBatchMeasure E K)) := by
  refine (integrable_const (D ^ 2)).mono'
    (((continuous_const.sub continuous_id).norm.pow 2).measurable.comp
      (measurable_gaussSGDSequence hF X x₁ ρ h K t)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hxmem := gaussSGDSequence_mem F hx₁ hclosed hconv ρ h K t ω
  have hdist : ‖xStar - gaussSGDSequence F X x₁ ρ h K t ω‖ ≤ D := by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hbound hxStar hxmem).trans hdiam
  exact pow_le_pow_left₀ (norm_nonneg _) hdist 2

/-- **Telescoping convergence bound for `gaussSGDSequence`**: combines unbiasedness and the
repaired batch second-moment bound `2 L^2 (1 + (9 n + 17) / K)`. -/
theorem gaussSGDSequence_telescope_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconvF : ConvexOn ℝ Set.univ F) {X : Set E} {x₁ xStar : E} (hx₁ : x₁ ∈ X)
    (hclosed : IsClosed X) (hconvX : Convex ℝ X) (hbound : Bornology.IsBounded X)
    {D : ℝ} (hdiam : Metric.diam X ≤ D) (hxStar : xStar ∈ X) {K : ℕ} (hK : 1 ≤ K)
    (ρ h : ℕ → ℝ) {T : ℕ} (hρ : ∀ τ < T, 0 ≤ ρ τ) (hh : ∀ τ < T, 0 < h τ) :
    2 * ∑ τ ∈ Finset.range T,
        ρ τ * (∫ ω, gaussSmoothedFun (h τ) F (gaussSGDSequence F X x₁ ρ h K τ ω)
            ∂(iidSeqMeasure (gaussBatchMeasure E K)) -
          gaussSmoothedFun (h τ) F xStar) ≤
      D ^ 2 + 2 * (L : ℝ) ^ 2 * (1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)) *
        ∑ τ ∈ Finset.range T, (ρ τ) ^ 2 := by
  have htel := projSGDIterate_telescope_le_of_unbiased (gaussBatchMeasure E K) hx₁ hclosed hconvX
    hxStar ρ (fun τ x v ↦ batchGaussGradEstimator F (h τ) K x v)
    (fun τ z ↦ gaussSmoothedFun (h τ) F z)
    (fun τ z ↦ gradient (gaussSmoothedFun (h τ) F) z)
    (fun _ ↦ 2 * (L : ℝ) ^ 2 * (1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)))
    zero_lt_one hρ
    (fun τ _ ↦ (continuous_batchGaussGradEstimator hF.continuous (h τ) K).measurable)
    (fun τ _ ↦ integrable_lipschitz_of_mem (lipschitzWith_gaussSmoothedFun hF (h τ)) hbound
      hdiam hxStar (measurable_gaussSGDSequence hF.continuous X x₁ ρ h K τ)
      (gaussSGDSequence_mem F hx₁ hclosed hconvX ρ h K τ))
    (fun τ _ ↦ integrable_dist_sq_gaussSGDSequence hF.continuous hx₁ hclosed hconvX hbound hdiam
      hxStar ρ h K τ)
    (fun τ hτ z _ ↦ integrable_batchGaussGradEstimator hF (hh τ hτ) K z)
    (fun τ hτ z _ ↦ integrable_norm_batchGaussGradEstimator_sq hF (hh τ hτ) K z)
    (fun τ hτ z _ ↦ by
      rw [inv_one, one_smul]
      exact integral_batchGaussGradEstimator hF (hh τ hτ) hK z)
    (fun τ hτ z _ ↦ convexOn_inner_gradient_le_sub
      (convexOn_gaussSmoothedFun_of_lipschitz hF hconvF (h τ))
      ((gradient_gaussSmoothedFun_eq_twoPoint_of_lipschitz hF (hh τ hτ) z).1.differentiable
        one_ne_zero z) xStar)
    (fun τ hτ z _ ↦ integral_norm_batchGaussGradEstimator_sq_le hF (hh τ hτ) hK z)
  have hx1_dist : ‖xStar - x₁‖ ^ 2 ≤ D ^ 2 := by
    have hd : ‖xStar - x₁‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hbound hxStar hx₁).trans hdiam
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [one_mul, one_mul, ← Finset.sum_mul,
    mul_comm (∑ τ ∈ Finset.range T, (ρ τ) ^ 2)] at htel
  exact htel.trans (by linarith)

end BatchGaussianTrajectory

/-! ### Theorem 3 (`paper.tex:336-360`): all three convergence rate bounds -/

section Theorem3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma diminishing_ratio_le {D L α c : ℝ} {t : ℕ} (hD : 0 < D)
    (hc : 0 < c) (ht : 2 ≤ t) {ρ : ℕ → ℝ} {S : ℝ}
    (hρ_pos : ∀ τ : ℕ, 0 < ρ τ)
    (hρ_fac : ∀ τ : ℕ, ρ τ = c * (Real.sqrt ((τ : ℝ) + 1))⁻¹)
    (hρ_sq : ∀ τ : ℕ, L ^ 2 * α * (ρ τ) ^ 2 ≤ D ^ 2 * ((τ : ℝ) + 1)⁻¹)
    (hsum_le : 2 * S ≤ D ^ 2 + 2 * L ^ 2 * α * ∑ τ ∈ Finset.range t, (ρ τ) ^ 2) :
    (∑ τ ∈ Finset.range t, ρ τ)⁻¹ * S ≤
      (2 * D ^ 2 * (2 + Real.log (t : ℝ))) / (2 * (c * (2 * (Real.sqrt (t : ℝ) - 1)))) := by
  have hW_pos : 0 < ∑ τ ∈ Finset.range t, ρ τ :=
    Finset.sum_pos (fun τ _ ↦ hρ_pos τ) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hnum_le :
      D ^ 2 + 2 * L ^ 2 * α * ∑ τ ∈ Finset.range t, (ρ τ) ^ 2 ≤
        2 * D ^ 2 * (2 + Real.log (t : ℝ)) := by
    have h1 : 2 * L ^ 2 * α * ∑ τ ∈ Finset.range t, (ρ τ) ^ 2 =
        2 * ∑ τ ∈ Finset.range t, L ^ 2 * α * (ρ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by ring
    have h2 : ∑ τ ∈ Finset.range t, L ^ 2 * α * (ρ τ) ^ 2 ≤
        D ^ 2 * ∑ τ ∈ Finset.range t, ((τ : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ ↦ hρ_sq τ
    have hharm := sum_inv_succ_le_one_add_log t (by omega)
    nlinarith [sq_pos_of_pos hD]
  have hden_ge : c * (2 * (Real.sqrt (t : ℝ) - 1)) ≤ ∑ τ ∈ Finset.range t, ρ τ := by
    simp_rw [hρ_fac]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ t (by omega)) hc.le
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hsqrt_sub : 0 < Real.sqrt (t : ℝ) - 1 := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht1
  have hlog_nn : 0 ≤ 2 + Real.log (t : ℝ) := by linarith [Real.log_nonneg ht1.le]
  rw [← div_eq_inv_mul, div_le_div_iff₀ hW_pos (by positivity)]
  have h1 : S * (2 * (c * (2 * (Real.sqrt (t : ℝ) - 1)))) ≤
      (2 * D ^ 2 * (2 + Real.log (t : ℝ))) * (c * (2 * (Real.sqrt (t : ℝ) - 1))) := by
    have hl := hsum_le.trans hnum_le
    nlinarith [mul_pos hc hsqrt_sub]
  have h2 : (2 * D ^ 2 * (2 + Real.log (t : ℝ))) * (c * (2 * (Real.sqrt (t : ℝ) - 1))) ≤
      (2 * D ^ 2 * (2 + Real.log (t : ℝ))) * ∑ τ ∈ Finset.range t, ρ τ :=
    mul_le_mul_of_nonneg_left hden_ge (by positivity)
  exact h1.trans h2

/-- **Theorem 3, Part 1 (`paper.tex:337-342`)**: constant step size
`ρ = D / (L √(2 T (1 + (9 n + 17) / K)))` and constant smoothing parameter `h > 0` yield
`𝔼[F_h(x̄_T)] - F_h(x*) ≤ (L D / √T) √(2 (1 + (9 n + 17) / K))`. -/
theorem theorem3_constStep_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : 0 < L)
    (hconvF : ConvexOn ℝ Set.univ F) {X : Set E} {x₁ xStar : E} (hx₁ : x₁ ∈ X)
    (hclosed : IsClosed X) (hconvX : Convex ℝ X) (hbound : Bornology.IsBounded X)
    {D : ℝ} (hdiam : Metric.diam X ≤ D) (hD : 0 < D) (hxStar : xStar ∈ X)
    {K : ℕ} (hK : 1 ≤ K) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh : 0 < h) :
    let α₁ : ℝ := 1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)
    let ρ : ℝ := D / ((L : ℝ) * Real.sqrt (2 * (T : ℝ) * α₁))
    let x := gaussSGDSequence F X x₁ (fun _ ↦ ρ) (fun _ ↦ h) K
    ∫ ω, gaussSmoothedFun h F (unifAvgIterate (fun τ ↦ x τ ω) T)
        ∂(iidSeqMeasure (gaussBatchMeasure E K)) -
      gaussSmoothedFun h F xStar ≤
      ((L : ℝ) * D / Real.sqrt (T : ℝ)) *
        Real.sqrt (2 * (1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ))) := by
  intro α₁ ρ x
  set P := iidSeqMeasure (gaussBatchMeasure E K)
  have hn : (0 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := hL
  have hα₁ : 0 < α₁ := by dsimp [α₁]; positivity
  set S₁ : ℝ := Real.sqrt (2 * (T : ℝ) * α₁)
  have hS₁ : 0 < S₁ := Real.sqrt_pos.mpr (by positivity)
  have hρ : 0 < ρ := div_pos hD (mul_pos hLpos hS₁)
  have havg_meas : Measurable (fun ω ↦ unifAvgIterate (fun τ ↦ x τ ω) T) := by
    simp only [unifAvgIterate_def]
    exact (Finset.measurable_sum (Finset.range T) fun τ _ ↦
      measurable_gaussSGDSequence hF.continuous X x₁ (fun _ ↦ ρ) (fun _ ↦ h) K τ).const_smul _
  have havg_int := integrable_lipschitz_of_mem (P := P) (lipschitzWith_gaussSmoothedFun hF h)
    hbound hdiam hxStar havg_meas fun ω ↦ unifAvgIterate_mem hconvX hT fun τ _ ↦
      gaussSGDSequence_mem F hx₁ hclosed hconvX (fun _ ↦ ρ) (fun _ ↦ h) K τ ω
  have hx_int (τ : ℕ) (_ : τ < T) :
      Integrable (fun ω ↦ gaussSmoothedFun h F (x τ ω)) P :=
    integrable_lipschitz_of_mem (lipschitzWith_gaussSmoothedFun hF h) hbound hdiam hxStar
      (measurable_gaussSGDSequence hF.continuous X x₁ (fun _ ↦ ρ) (fun _ ↦ h) K τ)
      (gaussSGDSequence_mem F hx₁ hclosed hconvX (fun _ ↦ ρ) (fun _ ↦ h) K τ)
  have hjen := integral_unifAvgIterate_le_of_convexOn (P := P)
    ((convexOn_gaussSmoothedFun_of_lipschitz hF hconvF h).subset (Set.subset_univ X) hconvX)
    hT (fun ω τ _ ↦ gaussSGDSequence_mem F hx₁ hclosed hconvX (fun _ ↦ ρ) (fun _ ↦ h) K τ ω)
    havg_int hx_int
  have htel := gaussSGDSequence_telescope_le hF hconvF hx₁ hclosed hconvX hbound hdiam hxStar
    hK (fun _ ↦ ρ) (fun _ ↦ h) (T := T) (fun _ _ ↦ hρ.le) (fun _ _ ↦ hh)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at htel
  have hsum_bd :
      (T : ℝ)⁻¹ * ∑ τ ∈ Finset.range T,
        (∫ ω, gaussSmoothedFun h F (x τ ω) ∂P - gaussSmoothedFun h F xStar) ≤
        D ^ 2 / (2 * (T : ℝ) * ρ) + (L : ℝ) ^ 2 * α₁ * ρ := by
    have hpos : 0 < 2 * (T : ℝ) * ρ := by positivity
    rw [div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
    have hmul : ((T : ℝ)⁻¹ * ∑ τ ∈ Finset.range T,
        (∫ ω, gaussSmoothedFun h F (x τ ω) ∂P - gaussSmoothedFun h F xStar)) *
          (2 * (T : ℝ) * ρ) =
        2 * (ρ * ∑ τ ∈ Finset.range T,
          (∫ ω, gaussSmoothedFun h F (x τ ω) ∂P - gaussSmoothedFun h F xStar)) := by
      field_simp [hTpos.ne']
    linarith
  have hS₁_sq : S₁ ^ 2 = 2 * (T : ℝ) * α₁ := Real.sq_sqrt (by positivity)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hS₁_fac : S₁ = Real.sqrt (T : ℝ) * Real.sqrt (2 * α₁) := by
    dsimp [S₁]; rw [show 2 * (T : ℝ) * α₁ = (T : ℝ) * (2 * α₁) by ring, Real.sqrt_mul hTpos.le]
  have halg : D ^ 2 / (2 * (T : ℝ) * ρ) + (L : ℝ) ^ 2 * α₁ * ρ =
      ((L : ℝ) * D / Real.sqrt (T : ℝ)) * Real.sqrt (2 * α₁) := by
    have hρeq : ρ = D / ((L : ℝ) * S₁) := rfl
    have h1 : D ^ 2 / (2 * (T : ℝ) * ρ) = D * (L : ℝ) * S₁ / (2 * (T : ℝ)) := by
      rw [hρeq]; field_simp [hTpos.ne', hD.ne', hLpos.ne', hS₁.ne']
    have h2 : (L : ℝ) ^ 2 * α₁ * ρ = D * (L : ℝ) * S₁ / (2 * (T : ℝ)) := by
      have h2a : (L : ℝ) ^ 2 * α₁ * ρ = D * (L : ℝ) * α₁ * S₁ / S₁ ^ 2 := by
        rw [hρeq]; field_simp [hLpos.ne', hS₁.ne']
      rw [h2a, hS₁_sq]; field_simp [hTpos.ne', hα₁.ne']
    rw [h1, h2, hS₁_fac]
    field_simp [hTpos.ne', hsqrtT_pos.ne']
    rw [Real.sq_sqrt hTpos.le]; ring
  have hsum_sub :
      (T : ℝ)⁻¹ * ∑ τ ∈ Finset.range T,
        (∫ ω, gaussSmoothedFun h F (x τ ω) ∂P - gaussSmoothedFun h F xStar) =
        (T : ℝ)⁻¹ * ∑ τ ∈ Finset.range T, ∫ ω, gaussSmoothedFun h F (x τ ω) ∂P -
          gaussSmoothedFun h F xStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    congr 1; field_simp [hTpos.ne']
  linarith

/-- **Theorem 3, Part 2 (`paper.tex:343-349`)**: diminishing step sizes
`ρ_τ = D / (L √(2 (τ + 1) (1 + (9 n + 17) / K)))` and constant smoothing parameter `h > 0` yield
`𝔼[F_h(x̄_t)] - F_h(x*) ≤ L D √2 √(1 + (9 n + 17) / K) ((2 + log t) / (√t - 1))`. -/
theorem theorem3_diminishingStep_constSmooth_le {F : E → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hL : 0 < L) (hconvF : ConvexOn ℝ Set.univ F) {X : Set E} {x₁ xStar : E} (hx₁ : x₁ ∈ X)
    (hclosed : IsClosed X) (hconvX : Convex ℝ X) (hbound : Bornology.IsBounded X)
    {D : ℝ} (hdiam : Metric.diam X ≤ D) (hD : 0 < D) (hxStar : xStar ∈ X)
    {K : ℕ} (hK : 1 ≤ K) {t : ℕ} (ht : 2 ≤ t) {h : ℝ} (hh : 0 < h) :
    let α₁ : ℝ := 1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)
    let ρ : ℕ → ℝ := fun τ ↦ D / ((L : ℝ) * Real.sqrt (2 * ((τ : ℝ) + 1) * α₁))
    let x := gaussSGDSequence F X x₁ ρ (fun _ ↦ h) K
    ∫ ω, gaussSmoothedFun h F (weightedAvgIterate ρ (fun τ ↦ x τ ω) t)
        ∂(iidSeqMeasure (gaussBatchMeasure E K)) -
      gaussSmoothedFun h F xStar ≤
      (L : ℝ) * D * Real.sqrt 2 *
        Real.sqrt (1 + (9 * (finrank ℝ E : ℝ) + 17) / (K : ℝ)) *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by
  intro α₁ ρ x
  set P := iidSeqMeasure (gaussBatchMeasure E K)
  have hn : (0 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := hL
  have hα₁ : 0 < α₁ := by dsimp [α₁]; positivity
  have hρ_pos (τ : ℕ) : 0 < ρ τ := by
    dsimp [ρ]; exact div_pos hD (mul_pos hLpos (Real.sqrt_pos.mpr (by positivity)))
  have hW_pos : 0 < ∑ τ ∈ Finset.range t, ρ τ :=
    Finset.sum_pos (fun τ _ ↦ hρ_pos τ) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have havg_meas : Measurable (fun ω ↦ weightedAvgIterate ρ (fun τ ↦ x τ ω) t) := by
    simp only [weightedAvgIterate_def]
    exact (Finset.measurable_sum (Finset.range t) fun τ _ ↦
      (measurable_gaussSGDSequence hF.continuous X x₁ ρ (fun _ ↦ h) K τ).const_smul _).const_smul _
  have havg_int := integrable_lipschitz_of_mem (P := P) (lipschitzWith_gaussSmoothedFun hF h)
    hbound hdiam hxStar havg_meas fun ω ↦
      weightedAvgIterate_mem hconvX (fun τ _ ↦ (hρ_pos τ).le) hW_pos fun τ _ ↦
        gaussSGDSequence_mem F hx₁ hclosed hconvX ρ (fun _ ↦ h) K τ ω
  have hx_int (τ : ℕ) (_ : τ < t) :
      Integrable (fun ω ↦ gaussSmoothedFun h F (x τ ω)) P :=
    integrable_lipschitz_of_mem (lipschitzWith_gaussSmoothedFun hF h) hbound hdiam hxStar
      (measurable_gaussSGDSequence hF.continuous X x₁ ρ (fun _ ↦ h) K τ)
      (gaussSGDSequence_mem F hx₁ hclosed hconvX ρ (fun _ ↦ h) K τ)
  have hjen := integral_weightedAvgIterate_le_of_convexOn (P := P)
    ((convexOn_gaussSmoothedFun_of_lipschitz hF hconvF h).subset (Set.subset_univ X) hconvX)
    (fun τ _ ↦ (hρ_pos τ).le) hW_pos
    (fun ω τ _ ↦ gaussSGDSequence_mem F hx₁ hclosed hconvX ρ (fun _ ↦ h) K τ ω)
    havg_int hx_int
  have htel := gaussSGDSequence_telescope_le hF hconvF hx₁ hclosed hconvX hbound hdiam hxStar
    hK ρ (fun _ ↦ h) (T := t) (fun τ _ ↦ (hρ_pos τ).le) (fun _ _ ↦ hh)
  set c₂ : ℝ := D / ((L : ℝ) * Real.sqrt (2 * α₁))
  have hc₂ : 0 < c₂ := div_pos hD (mul_pos hLpos (Real.sqrt_pos.mpr (by positivity)))
  have hρ_fac (τ : ℕ) : ρ τ = c₂ * (Real.sqrt ((τ : ℝ) + 1))⁻¹ := by
    have hsq1 : 0 < Real.sqrt ((τ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : 0 < Real.sqrt (2 * α₁) := Real.sqrt_pos.mpr (by positivity)
    have hsplit : Real.sqrt (2 * ((τ : ℝ) + 1) * α₁) =
        Real.sqrt (2 * α₁) * Real.sqrt ((τ : ℝ) + 1) := by
      rw [show 2 * ((τ : ℝ) + 1) * α₁ = (2 * α₁) * ((τ : ℝ) + 1) by ring,
        Real.sqrt_mul (by positivity)]
    dsimp [ρ, c₂]; rw [hsplit]; field_simp [hLpos.ne', hsq1.ne', hsq2.ne']
  have hratio1 := diminishing_ratio_le hD hc₂ ht hρ_pos hρ_fac
    (fun τ ↦ by
      have h1 : 0 < 2 * ((τ : ℝ) + 1) * α₁ := by positivity
      have heq : (L : ℝ) ^ 2 * α₁ * (ρ τ) ^ 2 = (D ^ 2 / 2) * ((τ : ℝ) + 1)⁻¹ := by
        dsimp [ρ]; rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
        field_simp [hLpos.ne', hα₁.ne', (show (τ : ℝ) + 1 ≠ 0 by positivity)]
      rw [heq]; have hnn : 0 ≤ D ^ 2 * ((τ : ℝ) + 1)⁻¹ := by positivity
      linarith)
    htel
  have hsum_sub :
      (∑ τ ∈ Finset.range t, ρ τ)⁻¹ *
        ∑ τ ∈ Finset.range t, ρ τ * ∫ ω, gaussSmoothedFun h F (x τ ω) ∂P -
        gaussSmoothedFun h F xStar =
      (∑ τ ∈ Finset.range t, ρ τ)⁻¹ *
        ∑ τ ∈ Finset.range t, ρ τ *
          (∫ ω, gaussSmoothedFun h F (x τ ω) ∂P - gaussSmoothedFun h F xStar) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
    congr 1; field_simp [hW_pos.ne']
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hsqrt_sub : 0 < Real.sqrt (t : ℝ) - 1 := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht1
  have hlog_nn : 0 ≤ 2 + Real.log (t : ℝ) := by linarith [Real.log_nonneg ht1.le]
  have hsq2α : Real.sqrt (2 * α₁) = Real.sqrt 2 * Real.sqrt α₁ := Real.sqrt_mul zero_le_two α₁
  have halg :
      (2 * D ^ 2 * (2 + Real.log (t : ℝ))) / (2 * (c₂ * (2 * (Real.sqrt (t : ℝ) - 1)))) =
        (1 / 2 : ℝ) * ((L : ℝ) * D * Real.sqrt 2 * Real.sqrt α₁ *
          ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1))) := by
    dsimp [c₂]; rw [hsq2α]
    field_simp [hD.ne', hLpos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
      (Real.sqrt_pos.mpr hα₁).ne', hsqrt_sub.ne']
  have hhalf :
      (1 / 2 : ℝ) * ((L : ℝ) * D * Real.sqrt 2 * Real.sqrt α₁ *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1))) ≤
      (L : ℝ) * D * Real.sqrt 2 * Real.sqrt α₁ *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by
    have hnn : 0 ≤ (L : ℝ) * D * Real.sqrt 2 * Real.sqrt α₁ *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by positivity
    linarith
  linarith

/-- **Theorem 3, Part 3 (`paper.tex:350-356`)**: diminishing step sizes
`ρ_τ = D / (L √((τ + 1) (1 + (9 n + 4 √n + 17) / K)))` and diminishing smoothing parameters
`h_τ = L ρ_τ / K` yield
`𝔼[F(x̄_t)] - F(x*) ≤ (D L / 2) √(1 + (9 n + 4 √n + 17) / K) ((2 + log t) / (√t - 1))`. -/
theorem theorem3_diminishingStep_diminishingSmooth_le {F : E → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hL : 0 < L) (hconvF : ConvexOn ℝ Set.univ F) {X : Set E}
    {x₁ xStar : E} (hx₁ : x₁ ∈ X) (hclosed : IsClosed X) (hconvX : Convex ℝ X)
    (hbound : Bornology.IsBounded X) {D : ℝ} (hdiam : Metric.diam X ≤ D) (hD : 0 < D)
    (hxStar : xStar ∈ X) {K : ℕ} (hK : 1 ≤ K) {t : ℕ} (ht : 2 ≤ t) :
    let α₃ : ℝ := 1 + (9 * (finrank ℝ E : ℝ) + 4 * Real.sqrt (finrank ℝ E : ℝ) + 17) / (K : ℝ)
    let ρ : ℕ → ℝ := fun τ ↦ D / ((L : ℝ) * Real.sqrt (((τ : ℝ) + 1) * α₃))
    let h : ℕ → ℝ := fun τ ↦ (L : ℝ) * ρ τ / (K : ℝ)
    let x := gaussSGDSequence F X x₁ ρ h K
    ∫ ω, F (weightedAvgIterate ρ (fun τ ↦ x τ ω) t)
        ∂(iidSeqMeasure (gaussBatchMeasure E K)) -
      F xStar ≤
      (D * (L : ℝ) / 2) *
        Real.sqrt (1 + (9 * (finrank ℝ E : ℝ) + 4 * Real.sqrt (finrank ℝ E : ℝ) + 17) / (K : ℝ)) *
        ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by
  intro α₃ ρ h x
  set P := iidSeqMeasure (gaussBatchMeasure E K)
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := hL
  have hα₃ : 0 < α₃ := by dsimp [α₃]; positivity
  have hρ_pos (τ : ℕ) : 0 < ρ τ := by
    dsimp [ρ]; exact div_pos hD (mul_pos hLpos (Real.sqrt_pos.mpr (by positivity)))
  have hh_pos (τ : ℕ) : 0 < h τ := div_pos (mul_pos hLpos (hρ_pos τ)) hKpos
  have hW_pos : 0 < ∑ τ ∈ Finset.range t, ρ τ :=
    Finset.sum_pos (fun τ _ ↦ hρ_pos τ) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have havg_meas : Measurable (fun ω ↦ weightedAvgIterate ρ (fun τ ↦ x τ ω) t) := by
    simp only [weightedAvgIterate_def]
    exact (Finset.measurable_sum (Finset.range t) fun τ _ ↦
      (measurable_gaussSGDSequence hF.continuous X x₁ ρ h K τ).const_smul _).const_smul _
  have havg_int := integrable_lipschitz_of_mem (P := P) hF hbound hdiam hxStar havg_meas fun ω ↦
    weightedAvgIterate_mem hconvX (fun τ _ ↦ (hρ_pos τ).le) hW_pos fun τ _ ↦
      gaussSGDSequence_mem F hx₁ hclosed hconvX ρ h K τ ω
  have hx_int (τ : ℕ) (_ : τ < t) : Integrable (fun ω ↦ F (x τ ω)) P :=
    integrable_lipschitz_of_mem hF hbound hdiam hxStar
      (measurable_gaussSGDSequence hF.continuous X x₁ ρ h K τ)
      (gaussSGDSequence_mem F hx₁ hclosed hconvX ρ h K τ)
  have hxs_int (τ : ℕ) (_ : τ < t) :
      Integrable (fun ω ↦ gaussSmoothedFun (h τ) F (x τ ω)) P :=
    integrable_lipschitz_of_mem (lipschitzWith_gaussSmoothedFun hF (h τ)) hbound hdiam hxStar
      (measurable_gaussSGDSequence hF.continuous X x₁ ρ h K τ)
      (gaussSGDSequence_mem F hx₁ hclosed hconvX ρ h K τ)
  have hjen := integral_weightedAvgIterate_le_of_convexOn (P := P)
    (hconvF.subset (Set.subset_univ X) hconvX) (fun τ _ ↦ (hρ_pos τ).le) hW_pos
    (fun ω τ _ ↦ gaussSGDSequence_mem F hx₁ hclosed hconvX ρ h K τ ω) havg_int hx_int
  have hbridge (τ : ℕ) (hτ : τ < t) :
      ∫ ω, F (x τ ω) ∂P - F xStar ≤
        (∫ ω, gaussSmoothedFun (h τ) F (x τ ω) ∂P - gaussSmoothedFun (h τ) F xStar) +
          2 * (L : ℝ) * h τ * Real.sqrt n := by
    have h1 : Integrable (fun ω ↦ F (x τ ω) - F xStar) P :=
      (hx_int τ hτ).sub (integrable_const _)
    have h2a :
        Integrable (fun ω ↦ gaussSmoothedFun (h τ) F (x τ ω) - gaussSmoothedFun (h τ) F xStar) P :=
      (hxs_int τ hτ).sub (integrable_const _)
    have h2 : Integrable (fun ω ↦
        (gaussSmoothedFun (h τ) F (x τ ω) - gaussSmoothedFun (h τ) F xStar) +
          2 * (L : ℝ) * h τ * Real.sqrt n) P :=
      h2a.add (integrable_const _)
    have hint := integral_mono h1 h2 fun ω ↦ by
      have ha := (abs_le.mp (abs_gaussSmoothedFun_sub_le hF (hh_pos τ).le (x τ ω))).1
      have hb := (abs_le.mp (abs_gaussSmoothedFun_sub_le hF (hh_pos τ).le xStar)).2
      linarith
    rw [integral_sub (hx_int τ hτ) (integrable_const _),
      integral_add h2a (integrable_const _),
      integral_sub (hxs_int τ hτ) (integrable_const _), integral_const, integral_const,
      integral_const] at hint
    simpa only [probReal_univ, one_smul] using hint
  have htel := gaussSGDSequence_telescope_le hF hconvF hx₁ hclosed hconvX hbound hdiam hxStar
    hK ρ h (T := t) (fun τ _ ↦ (hρ_pos τ).le) (fun τ _ ↦ hh_pos τ)
  have hsum_F :
      2 * ∑ τ ∈ Finset.range t, ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar) ≤
        D ^ 2 + 2 * (L : ℝ) ^ 2 * α₃ * ∑ τ ∈ Finset.range t, (ρ τ) ^ 2 := by
    have hs1 :
        2 * ∑ τ ∈ Finset.range t, ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar) ≤
          2 * ∑ τ ∈ Finset.range t, ρ τ *
            (∫ ω, gaussSmoothedFun (h τ) F (x τ ω) ∂P - gaussSmoothedFun (h τ) F xStar) +
          ∑ τ ∈ Finset.range t, 2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * (ρ τ) ^ 2 := by
      have hterm :
          ∑ τ ∈ Finset.range t, 2 * (ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar)) ≤
            ∑ τ ∈ Finset.range t,
              (2 * (ρ τ *
                (∫ ω, gaussSmoothedFun (h τ) F (x τ ω) ∂P - gaussSmoothedFun (h τ) F xStar)) +
                2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * (ρ τ) ^ 2) := by
        refine Finset.sum_le_sum fun τ hτ ↦ ?_
        have hb := mul_le_mul_of_nonneg_left (hbridge τ (Finset.mem_range.mp hτ)) (hρ_pos τ).le
        have heq : 2 * (ρ τ * (2 * (L : ℝ) * h τ * Real.sqrt n)) =
            2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * (ρ τ) ^ 2 := by
          dsimp [h]; ring
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hterm
      exact hterm
    have hα_le : (1 + (9 * n + 17) / (K : ℝ)) + 2 * Real.sqrt n / (K : ℝ) ≤ α₃ := by
      have hrew : (1 + (9 * n + 17) / (K : ℝ)) + 2 * Real.sqrt n / (K : ℝ) =
          1 + (9 * n + 2 * Real.sqrt n + 17) / (K : ℝ) := by ring
      rw [hrew]; dsimp [α₃]; gcongr; linarith [Real.sqrt_nonneg n]
    set Sρ : ℝ := ∑ τ ∈ Finset.range t, (ρ τ) ^ 2
    have hcomb :
        2 * (L : ℝ) ^ 2 * (1 + (9 * n + 17) / (K : ℝ)) * Sρ +
          ∑ τ ∈ Finset.range t, 2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * (ρ τ) ^ 2 ≤
        2 * (L : ℝ) ^ 2 * α₃ * Sρ := by
      have hsum_eq :
          (∑ τ ∈ Finset.range t, 2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * (ρ τ) ^ 2) =
            2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * Sρ := by
        dsimp [Sρ]; rw [Finset.mul_sum]
      rw [hsum_eq]
      have hnonneg : 0 ≤ Sρ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hfac1 :
          2 * (L : ℝ) ^ 2 * (1 + (9 * n + 17) / (K : ℝ)) * Sρ +
            2 * (L : ℝ) ^ 2 * (2 * Real.sqrt n / (K : ℝ)) * Sρ =
          (2 * (L : ℝ) ^ 2 * Sρ) *
            ((1 + (9 * n + 17) / (K : ℝ)) + 2 * Real.sqrt n / (K : ℝ)) := by ring
      rw [hfac1, show 2 * (L : ℝ) ^ 2 * α₃ * Sρ = (2 * (L : ℝ) ^ 2 * Sρ) * α₃ by ring]
      exact mul_le_mul_of_nonneg_left hα_le (by positivity)
    linarith
  set c₃ : ℝ := D / ((L : ℝ) * Real.sqrt α₃)
  have hc₃ : 0 < c₃ := div_pos hD (mul_pos hLpos (Real.sqrt_pos.mpr hα₃))
  have hratio1 := diminishing_ratio_le hD hc₃ ht hρ_pos
    (fun τ ↦ by
      have hsq1 : 0 < Real.sqrt ((τ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : 0 < Real.sqrt α₃ := Real.sqrt_pos.mpr hα₃
      have hsplit : Real.sqrt (((τ : ℝ) + 1) * α₃) = Real.sqrt α₃ * Real.sqrt ((τ : ℝ) + 1) := by
        rw [mul_comm, Real.sqrt_mul hα₃.le]
      dsimp [ρ, c₃]; rw [hsplit]; field_simp [hLpos.ne', hsq1.ne', hsq2.ne'])
    (fun τ ↦ by
      have h1 : 0 < ((τ : ℝ) + 1) * α₃ := by positivity
      dsimp [ρ]; rw [div_pow, mul_pow, Real.sq_sqrt h1.le]
      field_simp [hLpos.ne', hα₃.ne', (show (τ : ℝ) + 1 ≠ 0 by positivity)]; exact le_rfl)
    hsum_F
  have hsum_sub :
      (∑ τ ∈ Finset.range t, ρ τ)⁻¹ * ∑ τ ∈ Finset.range t, ρ τ * ∫ ω, F (x τ ω) ∂P - F xStar =
      (∑ τ ∈ Finset.range t, ρ τ)⁻¹ *
        ∑ τ ∈ Finset.range t, ρ τ * (∫ ω, F (x τ ω) ∂P - F xStar) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
    congr 1; field_simp [hW_pos.ne']
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hsqrt_sub : 0 < Real.sqrt (t : ℝ) - 1 := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht1
  have halg :
      (2 * D ^ 2 * (2 + Real.log (t : ℝ))) / (2 * (c₃ * (2 * (Real.sqrt (t : ℝ) - 1)))) =
        (D * (L : ℝ) / 2) * Real.sqrt α₃ * ((2 + Real.log (t : ℝ)) / (Real.sqrt (t : ℝ) - 1)) := by
    have hsq_ne : Real.sqrt α₃ ≠ 0 := (Real.sqrt_pos.mpr hα₃).ne'
    dsimp [c₃]; field_simp [hD.ne', hLpos.ne', hsq_ne, hsqrt_sub.ne']
  linarith

end Theorem3

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity instantiation of all three convergence bounds of Theorem 3 on
`E = EuclideanSpace ℝ (Fin 1)`, `X = closedBall 0 1`, `F x = |x 0|`, `x₁ = x* = 0`,
`D = 2`, `L = 1`, `K = 1`, `T = 2`, `t = 2`, `h = 1`. -/
theorem theorem3_nonvacuous_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let X : Set E := Metric.closedBall 0 1
    let F : E → ℝ := fun x ↦ |x 0|
    let α₁ : ℝ := 1 + (9 * (finrank ℝ E : ℝ) + 17) / (1 : ℝ)
    let α₃ : ℝ := 1 + (9 * (finrank ℝ E : ℝ) + 4 * Real.sqrt (finrank ℝ E : ℝ) + 17) / (1 : ℝ)
    let ρ₁ : ℝ := 2 / ((1 : ℝ) * Real.sqrt (2 * (2 : ℝ) * α₁))
    let ρ₂ : ℕ → ℝ := fun τ ↦ 2 / ((1 : ℝ) * Real.sqrt (2 * ((τ : ℝ) + 1) * α₁))
    let ρ₃ : ℕ → ℝ := fun τ ↦ 2 / ((1 : ℝ) * Real.sqrt (((τ : ℝ) + 1) * α₃))
    let h₃ : ℕ → ℝ := fun τ ↦ (1 : ℝ) * ρ₃ τ / (1 : ℝ)
    (∫ ω, gaussSmoothedFun 1 F
          (unifAvgIterate (fun τ ↦ gaussSGDSequence F X 0 (fun _ ↦ ρ₁) (fun _ ↦ 1) 1 τ ω) 2)
        ∂(iidSeqMeasure (gaussBatchMeasure E 1)) -
      gaussSmoothedFun 1 F 0 ≤
      ((1 : ℝ) * 2 / Real.sqrt 2) * Real.sqrt (2 * α₁)) ∧
    (∫ ω, gaussSmoothedFun 1 F
          (weightedAvgIterate ρ₂ (fun τ ↦ gaussSGDSequence F X 0 ρ₂ (fun _ ↦ 1) 1 τ ω) 2)
        ∂(iidSeqMeasure (gaussBatchMeasure E 1)) -
      gaussSmoothedFun 1 F 0 ≤
      (1 : ℝ) * 2 * Real.sqrt 2 * Real.sqrt α₁ * ((2 + Real.log 2) / (Real.sqrt 2 - 1))) ∧
    (∫ ω, F (weightedAvgIterate ρ₃ (fun τ ↦ gaussSGDSequence F X 0 ρ₃ h₃ 1 τ ω) 2)
        ∂(iidSeqMeasure (gaussBatchMeasure E 1)) -
      F 0 ≤
      (2 * (1 : ℝ) / 2) * Real.sqrt α₃ * ((2 + Real.log 2) / (Real.sqrt 2 - 1))) := by
  intro E X F α₁ α₃ ρ₁ ρ₂ ρ₃ h₃
  have hF : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    dsimp [F]
    have h1 : |(|x.ofLp 0|) - (|y.ofLp 0|)| ≤ |x.ofLp 0 - y.ofLp 0| :=
      abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [abs_sub_abs_le_abs_sub (y.ofLp 0) (x.ofLp 0)],
        abs_sub_abs_le_abs_sub (x.ofLp 0) (y.ofLp 0)⟩
    have h2 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      change |(x - y).ofLp 0| ≤ ‖x - y‖
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x - y) 0
    exact h1.trans h2
  have hconvF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    dsimp [F]
    calc |a * x.ofLp 0 + b * y.ofLp 0|
        ≤ |a * x.ofLp 0| + |b * y.ofLp 0| := abs_add_le _ _
      _ = a * |x.ofLp 0| + b * |y.ofLp 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hx0 : (0 : E) ∈ X := Metric.mem_closedBall_self zero_le_one
  have hdiam : Metric.diam X ≤ 2 := by
    simpa [X] using Metric.diam_closedBall (x := (0 : E)) zero_le_one
  dsimp only [α₁, α₃, ρ₁, ρ₂, ρ₃, h₃]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := theorem3_constStep_le hF zero_lt_one hconvF hx0 Metric.isClosed_closedBall
      (convex_closedBall (0 : E) 1) Metric.isBounded_closedBall hdiam zero_lt_two hx0
      (K := 1) le_rfl (T := 2) (by decide) zero_lt_one
    convert h1 using 3 <;> norm_num
  · have h2 := theorem3_diminishingStep_constSmooth_le hF zero_lt_one hconvF hx0
      Metric.isClosed_closedBall (convex_closedBall (0 : E) 1) Metric.isBounded_closedBall hdiam
      zero_lt_two hx0 (K := 1) le_rfl (t := 2) (by decide) zero_lt_one
    convert h2 using 3 <;> norm_num
  · have h3 := theorem3_diminishingStep_diminishingSmooth_le hF zero_lt_one hconvF hx0
      Metric.isClosed_closedBall (convex_closedBall (0 : E) 1) Metric.isBounded_closedBall hdiam
      zero_lt_two hx0 (K := 1) le_rfl (t := 2) (by decide)
    convert h3 using 3 <;> norm_num

end NonVacuity

end Papers.arxiv_2308_08422
