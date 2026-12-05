module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14690.StochasticOracles

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Inner-Level and Hessian-Inverse-Vector Tracking Error Recursions

This module establishes the one-step mean-square tracking error recursions for the two inner-loop
auxiliaries of Algorithm 1 (`LoPA-LG` and `LoPA-GT`, `arXiv:2312.14690`):

* `le_vstar_error` (`Lemma 4` / `LE-Vstar`, `EQ-v*-v`, with step-size condition
  `0 < lam ≤ 2 / (μg + Lgθ)`): one-step recursion for the Hessian-inverse-vector tracking error
  `E[∑ i, ‖v_i^{k+1} - v_i^*(x̄^{k+1})‖^2]`.
* `le_theta_star_error` (`Lemma 5` / `LE-ThetaStar`, `LE-theta-k-k-1`): one-step recursion for the
  inner-level optimality tracking error `E[∑ i, ‖θ_i^{k+1} - θ_i^*(x̄^{k+1})‖^2]`.
-/

@[expose] public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u

section ElementaryHelpers

private lemma norm_add_sq_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {t : ℝ} (ht : 0 < t) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + t⁻¹) * ‖b‖ ^ 2 := by
  have hinner : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hyoung : 2 * (‖a‖ * ‖b‖) ≤ t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2 := by
    have hmul : t * (2 * (‖a‖ * ‖b‖)) ≤ t * (t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2) := by
      have hsq : 0 ≤ (t * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
      have ht1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      nlinarith only [hsq, ht1]
    exact le_of_mul_le_mul_left hmul ht
  rw [norm_add_sq_real]
  linarith only [hinner, hyoung]

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_sq_young a b zero_lt_one
  norm_num at h
  exact h

private lemma continuous_of_lipschitz_unary {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {φ : E₁ → E₂} {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ x x', ‖φ x - φ x'‖ ≤ C * ‖x - x'‖) :
    Continuous φ := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x x' ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC]
  exact hlip x x'

private lemma continuous_of_joint_lipschitz {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {φ : E₁ → E₂ → E₃} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖φ x θ - φ x' θ'‖ ≤ C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) :
    Continuous (fun q : E₁ × E₂ ↦ φ q.1 q.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * C)) fun q q' ↦ ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal (2 * C) (by positivity)]
  have h1 : ‖q.1 - q'.1‖ ≤ dist q q' :=
    (norm_fst_le (q - q')).trans_eq (dist_eq_norm q q').symm
  have h2 : ‖q.2 - q'.2‖ ≤ dist q q' :=
    (norm_snd_le (q - q')).trans_eq (dist_eq_norm q q').symm
  have hsqrt : Real.sqrt (‖q.1 - q'.1‖ ^ 2 + ‖q.2 - q'.2‖ ^ 2) ≤ 2 * dist q q' := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hs1 : ‖q.1 - q'.1‖ ^ 2 ≤ (dist q q') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hs2 : ‖q.2 - q'.2‖ ^ 2 ≤ (dist q q') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith only [hs1, hs2, sq_nonneg (dist q q')]
  calc ‖φ q.1 q.2 - φ q'.1 q'.2‖
      ≤ C * Real.sqrt (‖q.1 - q'.1‖ ^ 2 + ‖q.2 - q'.2‖ ^ 2) := hlip q.1 q.2 q'.1 q'.2
    _ ≤ C * (2 * dist q q') := mul_le_mul_of_nonneg_left hsqrt hC
    _ = 2 * C * dist q q' := by ring

private lemma memLp_lipschitz_unary {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {X : Ω → E₁} (hX : MemLp X 2 μ) {φ : E₁ → E₂} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x x', ‖φ x - φ x'‖ ≤ C * ‖x - x'‖) :
    MemLp (fun ω ↦ φ (X ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ φ (X ω)) μ :=
    (continuous_of_lipschitz_unary hC hlip).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ ‖φ 0‖ + C * ‖X ω‖) 2 μ :=
    (memLp_const _).add (hX.norm.const_mul C)
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  have hsub : ‖φ (X ω) - φ 0‖ ≤ C * ‖X ω‖ := by simpa only [sub_zero] using hlip (X ω) 0
  have htri : ‖φ (X ω)‖ ≤ ‖φ 0‖ + ‖φ (X ω) - φ 0‖ := by
    have := norm_add_le (φ 0) (φ (X ω) - φ 0)
    simpa only [add_sub_cancel] using this
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [hsub, htri]

private lemma memLp_lipschitz_binary {Ω E₁ E₂ E₃ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {X : Ω → E₁} {Θ : Ω → E₂} (hX : MemLp X 2 μ) (hΘ : MemLp Θ 2 μ)
    {φ : E₁ → E₂ → E₃} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖φ x θ - φ x' θ'‖ ≤ C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) :
    MemLp (fun ω ↦ φ (X ω) (Θ ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ φ (X ω) (Θ ω)) μ :=
    (continuous_of_joint_lipschitz hC hlip).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hΘ.aestronglyMeasurable)
  have hdom : MemLp (fun ω ↦ ‖φ 0 0‖ + C * (‖X ω‖ + ‖Θ ω‖)) 2 μ :=
    (memLp_const _).add ((hX.norm.add hΘ.norm).const_mul C)
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  have hsqrt : Real.sqrt (‖X ω - 0‖ ^ 2 + ‖Θ ω - 0‖ ^ 2) ≤ ‖X ω‖ + ‖Θ ω‖ := by
    rw [sub_zero, sub_zero]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (X ω), norm_nonneg (Θ ω)]⟩
  have hsub := (hlip (X ω) (Θ ω) 0 0).trans (mul_le_mul_of_nonneg_left hsqrt hC)
  have htri : ‖φ (X ω) (Θ ω)‖ ≤ ‖φ 0 0‖ + ‖φ (X ω) (Θ ω) - φ 0 0‖ := by
    have := norm_add_le (φ 0 0) (φ (X ω) (Θ ω) - φ 0 0)
    simpa only [add_sub_cancel] using this
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [hsub, htri]

private lemma memLp_nodeAvg {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {X : Fin m → Ω → E}
    (hX : ∀ i, MemLp (X i) 2 μ) :
    MemLp (fun ω ↦ nodeAvg (fun i ↦ X i ω)) 2 μ := by
  simp only [nodeAvg_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hX i).const_smul (m : ℝ)⁻¹

private lemma stronglyMeasurable_nodeAvg {Ω E : Type*} {mℱ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {X : Fin m → Ω → E}
    (hX : ∀ i, StronglyMeasurable[mℱ] (X i)) :
    StronglyMeasurable[mℱ] (fun ω ↦ nodeAvg (fun i ↦ X i ω)) := by
  simp only [nodeAvg_def]
  convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hX i).const_smul (m : ℝ)⁻¹ using 1
  ext ω
  simp

private lemma condExp_const_smul_zero {Ω E : Type*} {mℱ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : ℝ) {Y : Ω → E} (hY : μ[Y | mℱ] =ᵐ[μ] 0) :
    μ[fun ω ↦ c • Y ω | mℱ] =ᵐ[μ] 0 := by
  have hsm := condExp_smul (μ := μ) c Y mℱ
  filter_upwards [hsm, hY] with ω hs hz
  change μ[c • Y | mℱ] ω = 0
  rw [hs, Pi.smul_apply, show μ[Y | mℱ] ω = 0 from hz, smul_zero]

private lemma integral_sum_norm_sub_young_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {A B C : Fin m → Ω → E}
    (hA : ∀ i, MemLp (A i) 2 μ) (hB : ∀ i, MemLp (B i) 2 μ) (hC : ∀ i, MemLp (C i) 2 μ)
    {c : ℝ} (hc : 0 < c) :
    ∫ ω, ∑ i : Fin m, ‖A i ω - C i ω‖ ^ 2 ∂μ ≤
      (1 + c) * ∫ ω, ∑ i : Fin m, ‖A i ω - B i ω‖ ^ 2 ∂μ +
        (1 + c⁻¹) * ∫ ω, ∑ i : Fin m, ‖B i ω - C i ω‖ ^ 2 ∂μ := by
  have hAC : Integrable (fun ω ↦ ∑ i : Fin m, ‖A i ω - C i ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hA i).sub (hC i)).integrable_norm_pow (by norm_num)
  have hAB : Integrable (fun ω ↦ ∑ i : Fin m, ‖A i ω - B i ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hA i).sub (hB i)).integrable_norm_pow (by norm_num)
  have hBC : Integrable (fun ω ↦ ∑ i : Fin m, ‖B i ω - C i ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hB i).sub (hC i)).integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ∑ i : Fin m, ‖A i ω - C i ω‖ ^ 2 ≤
      (1 + c) * ∑ i : Fin m, ‖A i ω - B i ω‖ ^ 2 +
        (1 + c⁻¹) * ∑ i : Fin m, ‖B i ω - C i ω‖ ^ 2 := fun ω ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq : A i ω - C i ω = (A i ω - B i ω) + (B i ω - C i ω) := by abel
    rw [heq]
    exact norm_add_sq_young _ _ hc
  calc ∫ ω, ∑ i : Fin m, ‖A i ω - C i ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((1 + c) * ∑ i : Fin m, ‖A i ω - B i ω‖ ^ 2 +
          (1 + c⁻¹) * ∑ i : Fin m, ‖B i ω - C i ω‖ ^ 2) ∂μ :=
        integral_mono hAC ((hAB.const_mul _).add (hBC.const_mul _)) hpt
    _ = (1 + c) * ∫ ω, ∑ i : Fin m, ‖A i ω - B i ω‖ ^ 2 ∂μ +
          (1 + c⁻¹) * ∫ ω, ∑ i : Fin m, ‖B i ω - C i ω‖ ^ 2 ∂μ := by
        rw [integral_add (hAB.const_mul _) (hBC.const_mul _),
          integral_const_mul, integral_const_mul]

private lemma integral_sum_norm_add_smul_sq_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {k m : ℕ} {Z X Δ : Fin m → Ω → E} {step : ℝ}
    (hstep : 0 ≤ step) (hZ : ∀ i, MemLp (Z i) 2 μ) (hX_sm : ∀ i, StronglyMeasurable[ℱ k] (X i))
    (hX_L2 : ∀ i, MemLp (X i) 2 μ) (hΔ_L2 : ∀ i, MemLp (Δ i) 2 μ)
    (hΔ_ce : ∀ i, μ[Δ i | ℱ k] =ᵐ[μ] 0)
    (heq : ∀ i ω, Z i ω = X i ω + (-step) • Δ i ω) :
    ∫ ω, ∑ i : Fin m, ‖Z i ω‖ ^ 2 ∂μ =
      ∫ ω, ∑ i : Fin m, ‖X i ω‖ ^ 2 ∂μ + step ^ 2 * ∫ ω, ∑ i : Fin m, ‖Δ i ω‖ ^ 2 ∂μ := by
  have hnode : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ =
      ∫ ω, ‖X i ω‖ ^ 2 ∂μ + step ^ 2 * ∫ ω, ‖Δ i ω‖ ^ 2 ∂μ := fun i ↦ by
    have hfun : (fun ω ↦ ‖Z i ω‖ ^ 2) = fun ω ↦ ‖X i ω + ((-step) • Δ i) ω‖ ^ 2 :=
      funext fun ω ↦ by rw [heq i ω]; rfl
    rw [hfun, integral_norm_add_sq_of_condExp_zero (ℱ := ℱ) (hX_sm i) (hX_L2 i)
      ((hΔ_L2 i).const_smul (-step)) (condExp_const_smul_zero (-step) (hΔ_ce i))]
    congr 1
    have hsc : (fun ω ↦ ‖((-step) • Δ i) ω‖ ^ 2) = fun ω ↦ step ^ 2 * ‖Δ i ω‖ ^ 2 :=
      funext fun ω ↦ by simp only [Pi.smul_apply, norm_smul, norm_neg,
        Real.norm_of_nonneg hstep, mul_pow]
    rw [hsc, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hZ i).integrable_norm_pow (by norm_num),
    integral_finsetSum Finset.univ fun i _ ↦ (hX_L2 i).integrable_norm_pow (by norm_num),
    integral_finsetSum Finset.univ fun i _ ↦ (hΔ_L2 i).integrable_norm_pow (by norm_num),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hnode i

private lemma integral_sum_drift_le {m n p : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin m))
    {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
    {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ)
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i x x', ‖φ i x - φ i x'‖ ≤ L * ‖x - x'‖)
    (hxbar_L2 : MemLp (fun ω ↦
      nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x) 2 μ)
    (hxbarNext_L2 : MemLp (fun ω ↦
      nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1) ω).x) 2 μ)
    (hybar_L2 : MemLp (fun ω ↦
      nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).y) 2 μ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ∑ i : Fin m, ‖φ i (nodeAvg (st ω).x) - φ i (nodeAvg (stNext ω).x)‖ ^ 2 ∂μ ≤
      (m : ℝ) * L ^ 2 * τ ^ 2 * α ^ 2 * ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ := by
  intro st stNext
  have hw_L2 : ∀ i, MemLp (fun ω ↦ φ i (nodeAvg (st ω).x) - φ i (nodeAvg (stNext ω).x)) 2 μ :=
    fun i ↦ (memLp_lipschitz_unary hxbar_L2 hL (hlip i)).sub
      (memLp_lipschitz_unary hxbarNext_L2 hL (hlip i))
  have hint_w : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖φ i (nodeAvg (st ω).x) - φ i (nodeAvg (stNext ω).x)‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hw_L2 i).integrable_norm_pow (by norm_num)
  have hint_y : Integrable (fun ω ↦ ‖nodeAvg (st ω).y‖ ^ 2) μ :=
    hybar_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ∑ i : Fin m, ‖φ i (nodeAvg (st ω).x) - φ i (nodeAvg (stNext ω).x)‖ ^ 2 ≤
      ((m : ℝ) * L ^ 2 * τ ^ 2 * α ^ 2) * ‖nodeAvg (st ω).y‖ ^ 2 := fun ω ↦ by
    have hstep : nodeAvg (st ω).x - nodeAvg (stNext ω).x = (τ * α) • nodeAvg (st ω).y := by
      have havg := nodeAvg_x_lopaStep hW oracles useGT α β lam γ τ
        (fun idx ↦ sampleVar idx ω) k (st ω)
      change nodeAvg (stNext ω).x = nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y at havg
      rw [havg]
      abel
    have hxdiff : ‖nodeAvg (st ω).x - nodeAvg (stNext ω).x‖ ^ 2 =
        τ ^ 2 * α ^ 2 * ‖nodeAvg (st ω).y‖ ^ 2 := by
      rw [hstep, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    calc ∑ i : Fin m, ‖φ i (nodeAvg (st ω).x) - φ i (nodeAvg (stNext ω).x)‖ ^ 2
        ≤ ∑ _i : Fin m, L ^ 2 * (τ ^ 2 * α ^ 2 * ‖nodeAvg (st ω).y‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hl := pow_le_pow_left₀ (norm_nonneg _)
            (hlip i (nodeAvg (st ω).x) (nodeAvg (stNext ω).x)) 2
          rwa [mul_pow, hxdiff] at hl
      _ = ((m : ℝ) * L ^ 2 * τ ^ 2 * α ^ 2) * ‖nodeAvg (st ω).y‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ∫ ω, ∑ i : Fin m, ‖φ i (nodeAvg (st ω).x) - φ i (nodeAvg (stNext ω).x)‖ ^ 2 ∂μ
      ≤ ∫ ω, ((m : ℝ) * L ^ 2 * τ ^ 2 * α ^ 2) * ‖nodeAvg (st ω).y‖ ^ 2 ∂μ :=
        integral_mono hint_w (hint_y.const_mul _) hpt
    _ = (m : ℝ) * L ^ 2 * τ ^ 2 * α ^ 2 * ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ :=
        integral_const_mul _ _

private lemma mu_le_Lgθ_of_pos {m n p : ℕ} (hm : 0 < m) (hp : 0 < p)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ) :
    μg ≤ Lgθ := by
  let i₀ : Fin m := ⟨0, hm⟩
  let w : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
  have hw : ‖w‖ = 1 := by simp [w]
  have hlow := inner_innerHessThetaTheta_ge hIn i₀ 0 0 w
  have hup := norm_innerHessThetaTheta_apply_le hIn i₀ 0 0 w
  have hcs := real_inner_le_norm (innerHessThetaTheta g i₀ 0 0 w) w
  rw [hw] at hlow hup hcs
  nlinarith only [hlow, hup, hcs]

private lemma hasFDerivAt_gradient_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {x : E} (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  have hf := h.hasFDerivAt
  have heq : innerSL ℝ (gradient φ x) = fderiv ℝ φ x := by
    ext y
    change ⟪gradient φ x, y⟫_ℝ = fderiv ℝ φ x y
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [heq]

private lemma hasLipschitzGrad_inner {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad Lgθ (fun η ↦ g i x η) (innerGradTheta g i x) := by
  refine ⟨hIn.1.2.1.le, fun η ↦ ?_,
    fun η₁ η₂ ↦ by simpa using innerGradTheta_sub_le_add hIn i x η₁ x η₂⟩
  rw [innerGradTheta_def]
  exact hasFDerivAt_gradient_of_differentiableAt
    ((contDiff_inner hIn i x).differentiable (by decide) η)

end ElementaryHelpers

/-! ### Hessian-inverse-vector product tracking error (`Lemma 4` / `LE-Vstar`) -/

section HvErrorRecursion

private lemma vStar_det_step_bound {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ lam : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hlam0 : 0 < lam) (hlam : lam ≤ 2 / (μg + Lgθ)) (hμlam : μg * lam ≤ 1)
    (i : Fin m) (x xbar : EuclideanSpace ℝ (Fin n)) (θ v : EuclideanSpace ℝ (Fin p)) :
    ‖v - lam • (innerHessThetaTheta g i x θ v - outerGradTheta f i x θ) -
        vStar (f := f) hIn i xbar‖ ^ 2 ≤
      (1 - μg * lam / 3) * (1 - μg * lam) * ‖v - vStar (f := f) hIn i xbar‖ ^ 2 +
        (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ *
          (‖x - xbar‖ ^ 2 + ‖θ - thetaStar g i xbar‖ ^ 2) := by
  set vs := vStar (f := f) hIn i xbar
  set θs := thetaStar g i xbar
  have hopt : innerHessThetaTheta g i xbar θs vs = outerGradTheta f i xbar θs := by
    have hvs : vs = innerHessInv hIn i xbar θs (outerGradTheta f i xbar θs) := by
      dsimp only [vs]
      rw [vStar_def, innerHessInvVec_def]
    rw [hvs]
    exact innerHessThetaTheta_innerHessInv_apply hIn i xbar θs _
  set a : EuclideanSpace ℝ (Fin p) :=
    (v - vs) - lam • innerHessThetaTheta g i x θ (v - vs)
  set b : EuclideanSpace ℝ (Fin p) :=
    lam • (outerGradTheta f i x θ - outerGradTheta f i xbar θs)
  set c : EuclideanSpace ℝ (Fin p) :=
    lam • ((innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ) vs)
  have hsplit :
      v - lam • (innerHessThetaTheta g i x θ v - outerGradTheta f i x θ) - vs =
        (a + c) + b := by
    simp only [a, b, c, map_sub, sub_apply, hopt, smul_sub]
    abel
  rw [hsplit]
  set t : ℝ := μg * lam
  set s : ℝ := t / 3
  have ht0 : 0 < t := mul_pos hIn.1.1 hlam0
  have hs0 : 0 < s := by dsimp only [s]; positivity
  have hy1 := norm_add_sq_young (a + c) b hs0
  have hy2 := norm_add_sq_young a c hs0
  have hyoung : ‖(a + c) + b‖ ^ 2 ≤
      (1 + s) ^ 2 * ‖a‖ ^ 2 + (1 + s) * (1 + s⁻¹) * ‖c‖ ^ 2 + (1 + s⁻¹) * ‖b‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ 1 + s)
    linarith only [hy1, hmul]
  have ha_norm : ‖a‖ ≤ (1 - t) * ‖v - vs‖ :=
    norm_sub_smul_innerHessThetaTheta_le hIn i x θ (v - vs) hlam0.le hlam
  have ha_sq : ‖a‖ ^ 2 ≤ (1 - t) ^ 2 * ‖v - vs‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg a) ha_norm 2
    rwa [mul_pow] at hsq
  have ha_coeff : (1 + s) ^ 2 * (1 - t) ^ 2 ≤ (1 - s) * (1 - t) := by
    have h1 : (1 + s) ^ 2 * (1 - t) ≤ 1 - s := by
      dsimp only [s]
      nlinarith only [ht0, sq_nonneg t]
    calc (1 + s) ^ 2 * (1 - t) ^ 2 = ((1 + s) ^ 2 * (1 - t)) * (1 - t) := by ring
      _ ≤ (1 - s) * (1 - t) := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hμlam)
  have ha_term : (1 + s) ^ 2 * ‖a‖ ^ 2 ≤ (1 - s) * (1 - t) * ‖v - vs‖ ^ 2 := by
    calc (1 + s) ^ 2 * ‖a‖ ^ 2
        ≤ (1 + s) ^ 2 * ((1 - t) ^ 2 * ‖v - vs‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
      _ = ((1 + s) ^ 2 * (1 - t) ^ 2) * ‖v - vs‖ ^ 2 := by ring
      _ ≤ (1 - s) * (1 - t) * ‖v - vs‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha_coeff (sq_nonneg _)
  have hratio : 0 ≤ lam / μg := div_nonneg hlam0.le hIn.1.1.le
  have hb_sq : ‖b‖ ^ 2 ≤ lam ^ 2 * Lfθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg hlam0.le, mul_pow]
    have hgf := outerGradTheta_sub_sq_le hOut i x θ xbar θs
    calc lam ^ 2 * ‖outerGradTheta f i x θ - outerGradTheta f i xbar θs‖ ^ 2
        ≤ lam ^ 2 * (Lfθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hgf (sq_nonneg lam)
      _ = lam ^ 2 * Lfθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by ring
  have hb_coeff : (1 + s⁻¹) * (lam ^ 2 * Lfθ ^ 2) ≤ (2 * lam / μg) * (2 * Lfθ ^ 2) := by
    have hid : (1 + s⁻¹) * (lam ^ 2 * Lfθ ^ 2) = (lam / μg) * (t + 3) * Lfθ ^ 2 := by
      dsimp only [s, t]
      field_simp [hIn.1.1.ne', hlam0.ne']
    rw [hid]
    calc (lam / μg) * (t + 3) * Lfθ ^ 2
        ≤ (lam / μg) * 4 * Lfθ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hμlam]) hratio) (sq_nonneg Lfθ)
      _ = (2 * lam / μg) * (2 * Lfθ ^ 2) := by ring
  have hb_term : (1 + s⁻¹) * ‖b‖ ^ 2 ≤
      (2 * lam / μg) * (2 * Lfθ ^ 2) * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by
    calc (1 + s⁻¹) * ‖b‖ ^ 2
        ≤ (1 + s⁻¹) * (lam ^ 2 * Lfθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hb_sq (by positivity)
      _ = ((1 + s⁻¹) * (lam ^ 2 * Lfθ ^ 2)) * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by ring
      _ ≤ (2 * lam / μg) * (2 * Lfθ ^ 2) * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hb_coeff (by positivity)
  have hc_sq : ‖c‖ ^ 2 ≤
      lam ^ 2 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by
    dsimp only [c]
    rw [norm_smul, Real.norm_of_nonneg hlam0.le, mul_pow]
    have hop : ‖(innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ) vs‖ ≤
        ‖innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ‖ * boundM Cfθ μg :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (pr_boundness hOut hIn i xbar) (norm_nonneg _))
    have hop_sq : ‖(innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ) vs‖ ^ 2 ≤
        ‖innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ‖ ^ 2 *
          (boundM Cfθ μg) ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
      rwa [mul_pow] at hsq
    have hlip := innerHessThetaTheta_sub_sq_le hIn i xbar θs x θ
    rw [norm_sub_rev xbar x, norm_sub_rev θs θ] at hlip
    calc lam ^ 2 * ‖(innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ) vs‖ ^ 2
        ≤ lam ^ 2 * (‖innerHessThetaTheta g i xbar θs - innerHessThetaTheta g i x θ‖ ^ 2 *
            (boundM Cfθ μg) ^ 2) := mul_le_mul_of_nonneg_left hop_sq (sq_nonneg lam)
      _ ≤ lam ^ 2 * ((Lgθθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2)) * (boundM Cfθ μg) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlip (sq_nonneg _)) (sq_nonneg lam)
      _ = lam ^ 2 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by ring
  have hc_coeff : (1 + s) * (1 + s⁻¹) * (lam ^ 2 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) ≤
      (2 * lam / μg) * (4 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) := by
    have hid : (1 + s) * (1 + s⁻¹) * (lam ^ 2 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) =
        (lam / μg) * ((1 + t / 3) * (t + 3)) * ((boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) := by
      dsimp only [s, t]
      field_simp [hIn.1.1.ne', hlam0.ne']
    rw [hid]
    have hprod : (1 + t / 3) * (t + 3) ≤ 8 := by nlinarith only [ht0, hμlam]
    calc (lam / μg) * ((1 + t / 3) * (t + 3)) * ((boundM Cfθ μg) ^ 2 * Lgθθ ^ 2)
        ≤ (lam / μg) * 8 * ((boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hratio) (by positivity)
      _ = (2 * lam / μg) * (4 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) := by ring
  have hc_term : (1 + s) * (1 + s⁻¹) * ‖c‖ ^ 2 ≤
      (2 * lam / μg) * (4 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) *
        (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by
    calc (1 + s) * (1 + s⁻¹) * ‖c‖ ^ 2
        ≤ (1 + s) * (1 + s⁻¹) *
            (lam ^ 2 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2 * (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hc_sq (by positivity)
      _ = ((1 + s) * (1 + s⁻¹) * (lam ^ 2 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2)) *
            (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) := by ring
      _ ≤ (2 * lam / μg) * (4 * (boundM Cfθ μg) ^ 2 * Lgθθ ^ 2) *
            (‖x - xbar‖ ^ 2 + ‖θ - θs‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hc_coeff (by positivity)
  rw [lfgθ_def]
  linarith only [hyoung, ha_term, hb_term, hc_term]

/-- One-step recursion for the Hessian-inverse-vector tracking error (`Lemma 4` / `LE-Vstar`,
`EQ-v*-v`, with step-size condition `0 < lam ≤ 2 / (μg + Lgθ)`). -/
theorem le_vstar_error {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
    [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
    [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
    {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx : ℝ}
    (hm : 0 < m) (hNet : AssNetwork m W ρ)
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ)
    (hlam0 : 0 < lam) (hlam : lam ≤ 2 / (μg + Lgθ)) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ∑ i : Fin m,
        ‖(stNext ω).v i - vStar (f := f) hIn i (nodeAvg (stNext ω).x)‖ ^ 2 ∂μ ≤
      (1 - μg * lam) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
      (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      (m : ℝ) * (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
      2 * (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) *
          ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) *
        σgθθ ^ 2) := by
  intro st stNext
  have hLfgθ_nn : 0 ≤ Lfgθ Lfθ Cfθ μg Lgθθ := by
    rw [lfgθ_def]
    positivity
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hzero : ∀ u : EuclideanSpace ℝ (Fin 0), ‖u‖ = 0 := fun u ↦ by
      rw [Subsingleton.elim u 0, norm_zero]
    simp only [hzero, zero_pow two_ne_zero, Finset.sum_const_zero, integral_zero, mul_zero,
      add_zero, zero_add]
    have h1 : 0 ≤ (4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity [hlam0.le, hIn.1.1.le])
        (integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (m : ℝ) * (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) *
        τ ^ 2 * α ^ 2 * ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity [hlam0.le, hIn.1.1.le])
        (integral_nonneg fun ω ↦ sq_nonneg _)
    have h3 : 0 ≤ 2 * (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + 2 * (boundM Cfθ μg) ^ 2 * σgθθ ^ 2) := by
      positivity
    linarith only [h1, h2, h3]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμL : μg ≤ Lgθ := mu_le_Lgθ_of_pos hm hp hIn
  have hsum_pos : 0 < μg + Lgθ := add_pos hIn.1.1 hIn.1.2.1
  have hlam_mul : lam * (μg + Lgθ) ≤ 2 := (le_div_iff₀ hsum_pos).1 hlam
  have hμlam : μg * lam ≤ 1 := by nlinarith only [hμL, hlam0, hlam_mul]
  set t : ℝ := μg * lam
  set s : ℝ := t / 3
  have ht0 : 0 < t := mul_pos hIn.1.1 hlam0
  have hs0 : 0 < s := by dsimp only [s]; positivity
  have hs_le : s ≤ 1 / 3 := by dsimp only [s, t]; linarith only [hμlam]
  have hadapt := lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k
  have hmem := lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hmemNext := lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init (k + 1)
  rcases hadapt with ⟨smx, smθ, smv, _, _⟩
  rcases hmem with ⟨ihx, ihθ, ihv, _, ihy⟩
  rcases hmemNext with ⟨ihxNext, _, ihvNext, _, _⟩
  let ℱ := lopaFiltration sampleVar
  have hxbar_sm : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).x) :=
    stronglyMeasurable_nodeAvg smx
  have hxbar_L2 : MemLp (fun ω ↦ nodeAvg (st ω).x) 2 μ := memLp_nodeAvg ihx
  have hxbarNext_L2 : MemLp (fun ω ↦ nodeAvg (stNext ω).x) 2 μ := memLp_nodeAvg ihxNext
  have hybar_L2 : MemLp (fun ω ↦ nodeAvg (st ω).y) 2 μ := memLp_nodeAvg ihy
  have hLvStar_nn : 0 ≤ LvStar Lfθ Cfθ Lgθθ Cgxθ μg := by
    rw [lvStar_def, lv_def, lThetaStar_def]
    positivity [hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le]
  have hLThetaStar_nn : 0 ≤ LThetaStar Cgxθ μg := by
    rw [lThetaStar_def]
    positivity [hIn.1.2.2.2.2.le, hIn.1.1.le]
  have hvStar_cont : ∀ i, Continuous (vStar (f := f) hIn i) := fun i ↦
    continuous_of_lipschitz_unary hLvStar_nn (vStar_lipschitz hOut hIn i)
  have hvStar_L2 : ∀ i, MemLp (fun ω ↦ vStar (f := f) hIn i (nodeAvg (st ω).x)) 2 μ := fun i ↦
    memLp_lipschitz_unary hxbar_L2 hLvStar_nn (vStar_lipschitz hOut hIn i)
  have hvStarNext_L2 : ∀ i, MemLp (fun ω ↦ vStar (f := f) hIn i (nodeAvg (stNext ω).x)) 2 μ :=
    fun i ↦ memLp_lipschitz_unary hxbarNext_L2 hLvStar_nn (vStar_lipschitz hOut hIn i)
  have hθStar_L2 : ∀ i, MemLp (fun ω ↦ thetaStar g i (nodeAvg (st ω).x)) 2 μ := fun i ↦
    memLp_lipschitz_unary hxbar_L2 hLThetaStar_nn (thetaStar_lipschitz hIn i)
  have hv_err_L2 : ∀ i,
      MemLp (fun ω ↦ (st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)) 2 μ :=
    fun i ↦ (ihv i).sub (hvStar_L2 i)
  have hu_L2 : ∀ i,
      MemLp (fun ω ↦ (stNext ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)) 2 μ :=
    fun i ↦ (ihvNext i).sub (hvStar_L2 i)
  have hint_v : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hv_err_L2 i).integrable_norm_pow (by norm_num)
  have hint_x : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((ihx i).sub hxbar_L2).integrable_norm_pow (by norm_num)
  have hint_θ : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((ihθ i).sub (hθStar_L2 i)).integrable_norm_pow (by norm_num)
  have hsplit_int := integral_sum_norm_sub_young_le ihvNext hvStar_L2 hvStarNext_L2 hs0
  let hDet : LoPAState m n p → Fin m → EuclideanSpace ℝ (Fin p) := fun q i ↦
    innerHessThetaTheta g i (q.x i) (q.θ i) (q.v i) - outerGradTheta f i (q.x i) (q.θ i)
  let Xv : Fin m → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦
    (st ω).v i - lam • hDet (st ω) i - vStar (f := f) hIn i (nodeAvg (st ω).x)
  let Δh : Fin m → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦
    lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i
  have hDirH := lopaDirH_condExp_and_variance (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  rcases hDirH with ⟨hΔ_L2, hΔ_ce, hΔ_var⟩
  have hXv_sm : ∀ i, StronglyMeasurable[ℱ k] (Xv i) := fun i ↦ by
    have hHcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        innerHessThetaTheta g i q.1 q.2) :=
      continuous_of_joint_lipschitz hIn.1.2.2.2.1.le (hIn.2.2.2.2.2.1 i)
    have hGcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        outerGradTheta f i q.1 q.2) :=
      continuous_of_joint_lipschitz hOut.1.2.1.le (hOut.2.2.2.1 i)
    have hclm : Continuous (fun q :
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ×
          EuclideanSpace ℝ (Fin p) ↦ q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have hHv : StronglyMeasurable[ℱ k]
        (fun ω ↦ innerHessThetaTheta g i ((st ω).x i) ((st ω).θ i) ((st ω).v i)) :=
      hclm.comp_stronglyMeasurable
        ((hHcont.comp_stronglyMeasurable ((smx i).prodMk (smθ i))).prodMk (smv i))
    have hGf : StronglyMeasurable[ℱ k]
        (fun ω ↦ outerGradTheta f i ((st ω).x i) ((st ω).θ i)) :=
      hGcont.comp_stronglyMeasurable ((smx i).prodMk (smθ i))
    have hvs : StronglyMeasurable[ℱ k] (fun ω ↦ vStar (f := f) hIn i (nodeAvg (st ω).x)) :=
      (hvStar_cont i).comp_stronglyMeasurable hxbar_sm
    exact ((smv i).sub ((hHv.sub hGf).const_smul lam)).sub hvs
  have hXv_L2 : ∀ i, MemLp (Xv i) 2 μ := fun i ↦ by
    have hHv_L2 : MemLp (fun ω ↦
        innerHessThetaTheta g i ((st ω).x i) ((st ω).θ i) ((st ω).v i)) 2 μ := by
      have hHcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
          innerHessThetaTheta g i q.1 q.2) :=
        continuous_of_joint_lipschitz hIn.1.2.2.2.1.le (hIn.2.2.2.2.2.1 i)
      have hclm : Continuous (fun q :
          (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ×
            EuclideanSpace ℝ (Fin p) ↦ q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      have haesm : AEStronglyMeasurable (fun ω ↦
          innerHessThetaTheta g i ((st ω).x i) ((st ω).θ i) ((st ω).v i)) μ :=
        hclm.comp_aestronglyMeasurable
          ((hHcont.comp_aestronglyMeasurable
            ((ihx i).aestronglyMeasurable.prodMk (ihθ i).aestronglyMeasurable)).prodMk
            (ihv i).aestronglyMeasurable)
      refine ((ihv i).norm.const_mul Lgθ).mono haesm (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hIn.1.2.1.le (norm_nonneg _))]
      exact norm_innerHessThetaTheta_apply_le hIn i ((st ω).x i) ((st ω).θ i) ((st ω).v i)
    have hGf_L2 : MemLp (fun ω ↦ outerGradTheta f i ((st ω).x i) ((st ω).θ i)) 2 μ :=
      memLp_lipschitz_binary (ihx i) (ihθ i) hOut.1.2.1.le (hOut.2.2.2.1 i)
    exact ((ihv i).sub ((hHv_L2.sub hGf_L2).const_smul lam)).sub (hvStar_L2 i)
  have hA1_eq := integral_sum_norm_add_smul_sq_eq (ℱ := ℱ) hlam0.le hu_L2 hXv_sm hXv_L2
    hΔ_L2 hΔ_ce fun i ω ↦ by
      simp only [stNext, lopaSeq_succ, lopaStep_v, Xv, hDet, neg_smul, smul_sub]
      abel
  have hDet_int :
      ∫ ω, ∑ i : Fin m, ‖Xv i ω‖ ^ 2 ∂μ ≤
        (1 - s) * (1 - t) *
          ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
        (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ *
          ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
        (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ *
          ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
    let cv : ℝ := (1 - s) * (1 - t)
    let cx : ℝ := (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ
    have hint_Xv : Integrable (fun ω ↦ ∑ i : Fin m, ‖Xv i ω‖ ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hXv_L2 i).integrable_norm_pow (by norm_num)
    have hint_vx : Integrable (fun ω ↦
        cv * ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 +
          cx * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) μ :=
      (hint_v.const_mul cv).add (hint_x.const_mul cx)
    have hpt : ∀ ω, ∑ i : Fin m, ‖Xv i ω‖ ^ 2 ≤
        (cv * ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 +
          cx * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) +
          cx * ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 := fun ω ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := vStar_det_step_bound hOut hIn hlam0 hlam hμlam i ((st ω).x i) (nodeAvg (st ω).x)
        ((st ω).θ i) ((st ω).v i)
      dsimp only [Xv, hDet, cv, cx, s, t]
      linarith only [hb]
    calc ∫ ω, ∑ i : Fin m, ‖Xv i ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((cv * ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 +
            cx * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) +
            cx * ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2) ∂μ :=
          integral_mono hint_Xv (hint_vx.add (hint_θ.const_mul cx)) hpt
      _ = cv * ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
            cx * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
            cx * ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
          rw [integral_add hint_vx (hint_θ.const_mul cx),
            integral_add (hint_v.const_mul cv) (hint_x.const_mul cx),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hv_sq : ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ ≤
      2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
        2 * ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
    have hpt : ∀ i ω, ‖(st ω).v i‖ ^ 2 ≤
        2 * ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 +
          2 * (boundM Cfθ μg) ^ 2 := fun i ω ↦ by
      have heq : (st ω).v i =
          ((st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)) +
            vStar (f := f) hIn i (nodeAvg (st ω).x) := by abel
      have h2 := norm_add_sq_le_two ((st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x))
        (vStar (f := f) hIn i (nodeAvg (st ω).x))
      rw [← heq] at h2
      have hbd := pow_le_pow_left₀ (norm_nonneg _) (pr_boundness hOut hIn i (nodeAvg (st ω).x)) 2
      linarith only [h2, hbd]
    have hnode : ∀ i, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ ≤
        2 * ∫ ω, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
          2 * (boundM Cfθ μg) ^ 2 := fun i ↦ by
      have hi1 := (ihv i).integrable_norm_pow (by norm_num)
      have hi2 := (hv_err_L2 i).integrable_norm_pow (by norm_num)
      calc ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ
          ≤ ∫ ω, (2 * ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 +
              2 * (boundM Cfθ μg) ^ 2) ∂μ :=
            integral_mono hi1 ((hi2.const_mul 2).add (integrable_const _)) (hpt i)
        _ = 2 * ∫ ω, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
              2 * (boundM Cfθ μg) ^ 2 := by
            rw [integral_add (hi2.const_mul 2) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ
        ≤ ∑ i : Fin m, (2 * ∫ ω, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
            2 * (boundM Cfθ μg) ^ 2) := Finset.sum_le_sum fun i _ ↦ hnode i
      _ = 2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
            2 * ∑ i : Fin m, ∫ ω,
              ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = 2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
            2 * ∫ ω, ∑ i : Fin m,
              ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦
            (hv_err_L2 i).integrable_norm_pow (by norm_num)]
  have hNoise_int :
      lam ^ 2 * ∫ ω, ∑ i : Fin m, ‖Δh i ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
          (2 / (m : ℝ)) *
            ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) *
          σgθθ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_var (sq_nonneg lam)
    have h2 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg σgθθ)
    have h3 : lam ^ 2 * ((m : ℝ) * σfθ ^ 2 + σgθθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) ≤
        lam ^ 2 * ((m : ℝ) * σfθ ^ 2 + σgθθ ^ 2 * (2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
          2 * ∫ ω, ∑ i : Fin m,
            ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (sq_nonneg lam)
    have hid : lam ^ 2 * ((m : ℝ) * σfθ ^ 2 + σgθθ ^ 2 * (2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
        2 * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ)) =
        (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
          (2 / (m : ℝ)) *
            ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) *
          σgθθ ^ 2) := by
      field_simp [hm0]
    exact (h1.trans h3).trans_eq hid
  have hDrift_int := integral_sum_drift_le hNet.2.2.1 useGT α β lam γ τ init k
    hLvStar_nn (vStar_lipschitz hOut hIn) hxbar_L2 hxbarNext_L2 hybar_L2
  set Iv := ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ
  set Ix := ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ
  set Iθ := ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ
  set Iy := ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ
  set Noise := (m : ℝ) * lam ^ 2 * (σfθ ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
    (2 / (m : ℝ)) * Iv) * σgθθ ^ 2)
  have hIv_nn : 0 ≤ Iv := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hIx_nn : 0 ≤ Ix := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hIθ_nn : 0 ≤ Iθ := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hIy_nn : 0 ≤ Iy := integral_nonneg fun ω ↦ sq_nonneg _
  have hNoise_nn : 0 ≤ Noise := by dsimp only [Noise]; positivity
  have h1s_le2 : 1 + s ≤ 2 := by linarith only [hs_le]
  have hcoeff_v : (1 + s) * ((1 - s) * (1 - t)) ≤ 1 - t := by
    nlinarith only [sq_nonneg s, hμlam]
  have hcoeff_x : (1 + s) * ((2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ) ≤
      4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg := by
    have hnn : 0 ≤ (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ := by
      positivity [hlam0.le, hIn.1.1.le]
    calc (1 + s) * ((2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ)
        ≤ 2 * ((2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ) := mul_le_mul_of_nonneg_right h1s_le2 hnn
      _ = 4 * Lfgθ Lfθ Cfθ μg Lgθθ * lam / μg := by ring
  have hcoeff_drift :
      (1 + s⁻¹) * ((m : ℝ) * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2) ≤
        (m : ℝ) * (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 := by
    have h1s : 1 + s⁻¹ ≤ 6 / t := by
      rw [le_div_iff₀ ht0, add_mul, one_mul]
      have hs_eq : s⁻¹ * t = 3 := by
        dsimp only [s]
        field_simp [ht0.ne']
      linarith only [hs_eq, hμlam]
    have hnn : 0 ≤ (m : ℝ) * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2 := by positivity
    calc (1 + s⁻¹) * ((m : ℝ) * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2)
        ≤ (6 / t) * ((m : ℝ) * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2) :=
          mul_le_mul_of_nonneg_right h1s hnn
      _ = (m : ℝ) * (6 * (LvStar Lfθ Cfθ Lgθθ Cgxθ μg) ^ 2 / (μg * lam)) * τ ^ 2 * α ^ 2 := by
          dsimp only [t]
          ring
  have hA1_comb :
      ∫ ω, ∑ i : Fin m, ‖(stNext ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ ≤
        (1 - s) * (1 - t) * Iv + (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ * Ix +
          (2 * lam / μg) * Lfgθ Lfθ Cfθ μg Lgθθ * Iθ + Noise := by
    linarith only [hA1_eq, hDet_int, hNoise_int]
  have h1 := mul_le_mul_of_nonneg_left hA1_comb (by positivity : 0 ≤ 1 + s)
  have h2 := mul_le_mul_of_nonneg_left hDrift_int (by positivity : 0 ≤ 1 + s⁻¹)
  have htv := mul_le_mul_of_nonneg_right hcoeff_v hIv_nn
  have htx := mul_le_mul_of_nonneg_right hcoeff_x hIx_nn
  have htθ := mul_le_mul_of_nonneg_right hcoeff_x hIθ_nn
  have hty := mul_le_mul_of_nonneg_right hcoeff_drift hIy_nn
  have htn := mul_le_mul_of_nonneg_right h1s_le2 hNoise_nn
  have hNoise_eq : 2 * Noise = 2 * (m : ℝ) * lam ^ 2 * (σfθ ^ 2 +
      (2 * (boundM Cfθ μg) ^ 2 + (2 / (m : ℝ)) * Iv) * σgθθ ^ 2) := by
    dsimp only [Noise]
    ring
  linarith only [hsplit_int, h1, h2, htv, htx, htθ, hty, htn, hNoise_eq]

end HvErrorRecursion

/-! ### Inner-level tracking error (`Lemma 5` / `LE-ThetaStar`) -/

section InnerErrorRecursion

private lemma inner_gradStep_sq_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ β : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 2 / (μg + Lgθ))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖θ - β • innerGradTheta g i x θ - thetaStar g i x‖ ^ 2 ≤
      (1 - 2 * β * (μg * Lgθ / (μg + Lgθ))) * ‖θ - thetaStar g i x‖ ^ 2 := by
  set θs := thetaStar g i x
  have hopt : innerGradTheta g i x θs = 0 := innerGradTheta_thetaStar_eq_zero hIn i x
  have hcoerc := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
    hIn.1.1 hIn.1.2.1 (hIn.2.2.1 i x) (hasLipschitzGrad_inner hIn i x) θ θs
  rw [hopt, sub_zero] at hcoerc
  have hre : θ - β • innerGradTheta g i x θ - θs =
      (θ - θs) - β • innerGradTheta g i x θ := by abel
  rw [hre, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ0.le, mul_pow,
    real_inner_smul_right, real_inner_comm]
  have hmul_coerc := mul_le_mul_of_nonneg_left hcoerc (by positivity : 0 ≤ 2 * β)
  have hnonpos : β * (β - 2 / (μg + Lgθ)) * ‖innerGradTheta g i x θ‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hβ0.le (sub_nonpos.2 hβ1)) (sq_nonneg _)
  have halg : 2 * β * (1 / (μg + Lgθ)) = β * (2 / (μg + Lgθ)) := by ring
  nlinarith only [hmul_coerc, hnonpos, halg]

private lemma thetaStar_det_step_bound {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ β : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 2 / (μg + Lgθ)) (hβ2 : β ≤ (μg + Lgθ) / (2 * μg * Lgθ))
    (i : Fin m) (x xbar : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖θ - β • innerGradTheta g i x θ - thetaStar g i xbar‖ ^ 2 ≤
      (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) * ‖θ - thetaStar g i xbar‖ ^ 2 +
        (2 * Lgθ ^ 2 * β / omegaTheta μg Lgθ) * ‖x - xbar‖ ^ 2 := by
  set ωθ := omegaTheta μg Lgθ
  set r : ℝ := ωθ * β
  have hsum_pos : 0 < μg + Lgθ := add_pos hIn.1.1 hIn.1.2.1
  have hω_pos : 0 < ωθ := by
    dsimp only [ωθ]
    rw [omegaTheta_def]
    positivity [hIn.1.1, hIn.1.2.1]
  have hr_pos : 0 < r := mul_pos hω_pos hβ0
  have hr_le : r ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hβ2 hω_pos.le
    have hid : ωθ * ((μg + Lgθ) / (2 * μg * Lgθ)) = 1 / 4 := by
      dsimp only [ωθ]
      rw [omegaTheta_def]
      field_simp [hIn.1.1.ne', hIn.1.2.1.ne', hsum_pos.ne']
      norm_num
    exact hmul.trans_eq hid
  have h2r : β * (μg * Lgθ / (μg + Lgθ)) = 2 * r := by
    dsimp only [r, ωθ]
    rw [omegaTheta_def]
    field_simp [hsum_pos.ne']
  set a : EuclideanSpace ℝ (Fin p) :=
    θ - β • innerGradTheta g i xbar θ - thetaStar g i xbar
  set b : EuclideanSpace ℝ (Fin p) :=
    β • (innerGradTheta g i xbar θ - innerGradTheta g i x θ)
  have hsplit : θ - β • innerGradTheta g i x θ - thetaStar g i xbar = a + b := by
    simp only [a, b, smul_sub]
    abel
  rw [hsplit]
  have hy := norm_add_sq_young a b hr_pos
  have ha := inner_gradStep_sq_le hIn hβ0 hβ1 i xbar θ
  have hb : ‖b‖ ^ 2 ≤ β ^ 2 * Lgθ ^ 2 * ‖x - xbar‖ ^ 2 := by
    dsimp only [b]
    rw [norm_smul, Real.norm_of_nonneg hβ0.le, mul_pow]
    have hlip := innerGradTheta_sub_sq_le hIn i xbar θ x θ
    rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, norm_sub_rev xbar x] at hlip
    calc β ^ 2 * ‖innerGradTheta g i xbar θ - innerGradTheta g i x θ‖ ^ 2
        ≤ β ^ 2 * (Lgθ ^ 2 * ‖x - xbar‖ ^ 2) := mul_le_mul_of_nonneg_left hlip (sq_nonneg β)
      _ = β ^ 2 * Lgθ ^ 2 * ‖x - xbar‖ ^ 2 := by ring
  have ha_coeff : (1 + r) * (1 - 2 * β * (μg * Lgθ / (μg + Lgθ))) ≤
      1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ)) := by
    have h4r : 2 * β * (μg * Lgθ / (μg + Lgθ)) = 4 * r := by linarith only [h2r]
    have h3r : 3 / 2 * β * (μg * Lgθ / (μg + Lgθ)) = 3 * r := by linarith only [h2r]
    rw [h4r, h3r]
    nlinarith only [sq_nonneg r]
  have hb_coeff : (1 + r⁻¹) * (β ^ 2 * Lgθ ^ 2) ≤ 2 * Lgθ ^ 2 * β / ωθ := by
    have hid : (1 + r⁻¹) * (β ^ 2 * Lgθ ^ 2) = (r + 1) * (Lgθ ^ 2 * β / ωθ) := by
      dsimp only [r]
      field_simp [hω_pos.ne', hβ0.ne']
    rw [hid]
    have hnn : 0 ≤ Lgθ ^ 2 * β / ωθ := by positivity [hβ0.le, hω_pos.le]
    calc (r + 1) * (Lgθ ^ 2 * β / ωθ)
        ≤ 2 * (Lgθ ^ 2 * β / ωθ) := mul_le_mul_of_nonneg_right (by linarith only [hr_le]) hnn
      _ = 2 * Lgθ ^ 2 * β / ωθ := by ring
  have ha_term : (1 + r) * ‖a‖ ^ 2 ≤
      (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) * ‖θ - thetaStar g i xbar‖ ^ 2 := by
    calc (1 + r) * ‖a‖ ^ 2
        ≤ (1 + r) * ((1 - 2 * β * (μg * Lgθ / (μg + Lgθ))) * ‖θ - thetaStar g i xbar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = ((1 + r) * (1 - 2 * β * (μg * Lgθ / (μg + Lgθ)))) * ‖θ - thetaStar g i xbar‖ ^ 2 := by
          ring
      _ ≤ (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) * ‖θ - thetaStar g i xbar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha_coeff (sq_nonneg _)
  have hb_term : (1 + r⁻¹) * ‖b‖ ^ 2 ≤ (2 * Lgθ ^ 2 * β / ωθ) * ‖x - xbar‖ ^ 2 := by
    calc (1 + r⁻¹) * ‖b‖ ^ 2
        ≤ (1 + r⁻¹) * (β ^ 2 * Lgθ ^ 2 * ‖x - xbar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((1 + r⁻¹) * (β ^ 2 * Lgθ ^ 2)) * ‖x - xbar‖ ^ 2 := by ring
      _ ≤ (2 * Lgθ ^ 2 * β / ωθ) * ‖x - xbar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hb_coeff (sq_nonneg _)
  linarith only [hy, ha_term, hb_term]

/-- One-step recursion for the inner-level optimality tracking error (`Lemma 5` / `LE-ThetaStar`,
`LE-theta-k-k-1`). -/
theorem le_theta_star_error {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
    [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
    [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
    {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ σgθ σgθθ σgxθ σfθ σfx : ℝ}
    (hm : 0 < m) (hNet : AssNetwork m W ρ)
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 2 / (μg + Lgθ)) (hβ2 : β ≤ (μg + Lgθ) / (2 * μg * Lgθ)) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ∑ i : Fin m,
        ‖(stNext ω).θ i - thetaStar g i (nodeAvg (stNext ω).x)‖ ^ 2 ∂μ ≤
      (1 - (μg * Lgθ / (μg + Lgθ)) * β) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      (4 * Lgθ ^ 2 * β / omegaTheta μg Lgθ) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
      (m : ℝ) * (2 * (LThetaStar Cgxθ μg) ^ 2 / (omegaTheta μg Lgθ * β)) * τ ^ 2 * α ^ 2 *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
      2 * (m : ℝ) * β ^ 2 * σgθ ^ 2 := by
  intro st stNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set ωθ := omegaTheta μg Lgθ
  set r : ℝ := ωθ * β
  have hsum_pos : 0 < μg + Lgθ := add_pos hIn.1.1 hIn.1.2.1
  have hω_pos : 0 < ωθ := by
    dsimp only [ωθ]
    rw [omegaTheta_def]
    positivity [hIn.1.1, hIn.1.2.1]
  have hr_pos : 0 < r := mul_pos hω_pos hβ0
  have hr_le : r ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hβ2 hω_pos.le
    have hid : ωθ * ((μg + Lgθ) / (2 * μg * Lgθ)) = 1 / 4 := by
      dsimp only [ωθ]
      rw [omegaTheta_def]
      field_simp [hIn.1.1.ne', hIn.1.2.1.ne', hsum_pos.ne']
      norm_num
    exact hmul.trans_eq hid
  have hadapt := lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k
  have hmem := lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hmemNext := lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init (k + 1)
  rcases hadapt with ⟨smx, smθ, _, _, _⟩
  rcases hmem with ⟨ihx, ihθ, _, _, ihy⟩
  rcases hmemNext with ⟨ihxNext, ihθNext, _, _, _⟩
  let ℱ := lopaFiltration sampleVar
  have hxbar_sm : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).x) :=
    stronglyMeasurable_nodeAvg smx
  have hxbar_L2 : MemLp (fun ω ↦ nodeAvg (st ω).x) 2 μ := memLp_nodeAvg ihx
  have hxbarNext_L2 : MemLp (fun ω ↦ nodeAvg (stNext ω).x) 2 μ := memLp_nodeAvg ihxNext
  have hybar_L2 : MemLp (fun ω ↦ nodeAvg (st ω).y) 2 μ := memLp_nodeAvg ihy
  have hLThetaStar_nn : 0 ≤ LThetaStar Cgxθ μg := by
    rw [lThetaStar_def]
    positivity [hIn.1.2.2.2.2.le, hIn.1.1.le]
  have hθStar_cont : ∀ i, Continuous (thetaStar g i) := fun i ↦
    continuous_of_lipschitz_unary hLThetaStar_nn (thetaStar_lipschitz hIn i)
  have hθStar_L2 : ∀ i, MemLp (fun ω ↦ thetaStar g i (nodeAvg (st ω).x)) 2 μ := fun i ↦
    memLp_lipschitz_unary hxbar_L2 hLThetaStar_nn (thetaStar_lipschitz hIn i)
  have hθStarNext_L2 : ∀ i, MemLp (fun ω ↦ thetaStar g i (nodeAvg (stNext ω).x)) 2 μ := fun i ↦
    memLp_lipschitz_unary hxbarNext_L2 hLThetaStar_nn (thetaStar_lipschitz hIn i)
  have hu_L2 : ∀ i, MemLp (fun ω ↦ (stNext ω).θ i - thetaStar g i (nodeAvg (st ω).x)) 2 μ :=
    fun i ↦ (ihθNext i).sub (hθStar_L2 i)
  have hint_θ : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((ihθ i).sub (hθStar_L2 i)).integrable_norm_pow (by norm_num)
  have hint_x : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((ihx i).sub hxbar_L2).integrable_norm_pow (by norm_num)
  have hsplit_int := integral_sum_norm_sub_young_le ihθNext hθStar_L2 hθStarNext_L2 hr_pos
  let Xθ : Fin m → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦
    (st ω).θ i - β • innerGradTheta g i ((st ω).x i) ((st ω).θ i) -
      thetaStar g i (nodeAvg (st ω).x)
  let Δd : Fin m → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦
    lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
      innerGradTheta g i ((st ω).x i) ((st ω).θ i)
  have hDirD := lopaDirD_condExp_and_variance (W := W) hIn hStoch useGT α β lam γ τ init k
  rcases hDirD with ⟨hΔ_L2, hΔ_ce, _, hΔ_var⟩
  have hXθ_sm : ∀ i, StronglyMeasurable[ℱ k] (Xθ i) := fun i ↦ by
    have hGcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        innerGradTheta g i q.1 q.2) :=
      continuous_of_joint_lipschitz hIn.1.2.1.le (hIn.2.2.2.1 i)
    have hGg : StronglyMeasurable[ℱ k]
        (fun ω ↦ innerGradTheta g i ((st ω).x i) ((st ω).θ i)) :=
      hGcont.comp_stronglyMeasurable ((smx i).prodMk (smθ i))
    have hθs : StronglyMeasurable[ℱ k] (fun ω ↦ thetaStar g i (nodeAvg (st ω).x)) :=
      (hθStar_cont i).comp_stronglyMeasurable hxbar_sm
    exact ((smθ i).sub (hGg.const_smul β)).sub hθs
  have hXθ_L2 : ∀ i, MemLp (Xθ i) 2 μ := fun i ↦ by
    have hGg_L2 : MemLp (fun ω ↦ innerGradTheta g i ((st ω).x i) ((st ω).θ i)) 2 μ :=
      memLp_lipschitz_binary (ihx i) (ihθ i) hIn.1.2.1.le (hIn.2.2.2.1 i)
    exact ((ihθ i).sub (hGg_L2.const_smul β)).sub (hθStar_L2 i)
  have hA1_eq := integral_sum_norm_add_smul_sq_eq (ℱ := ℱ) hβ0.le hu_L2 hXθ_sm hXθ_L2
    hΔ_L2 hΔ_ce fun i ω ↦ by
      simp only [stNext, lopaSeq_succ, lopaStep_θ, Xθ, neg_smul, smul_sub]
      abel
  have hDet_int :
      ∫ ω, ∑ i : Fin m, ‖Xθ i ω‖ ^ 2 ∂μ ≤
        (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) *
          ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
        (2 * Lgθ ^ 2 * β / ωθ) *
          ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ := by
    have hint_Xθ : Integrable (fun ω ↦ ∑ i : Fin m, ‖Xθ i ω‖ ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hXθ_L2 i).integrable_norm_pow (by norm_num)
    have hpt : ∀ ω, ∑ i : Fin m, ‖Xθ i ω‖ ^ 2 ≤
        (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) *
            ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 +
          (2 * Lgθ ^ 2 * β / ωθ) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 := fun ω ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact thetaStar_det_step_bound hIn hβ0 hβ1 hβ2 i ((st ω).x i) (nodeAvg (st ω).x)
        ((st ω).θ i)
    calc ∫ ω, ∑ i : Fin m, ‖Xθ i ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) *
              ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 +
            (2 * Lgθ ^ 2 * β / ωθ) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) ∂μ :=
          integral_mono hint_Xθ ((hint_θ.const_mul _).add (hint_x.const_mul _)) hpt
      _ = (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) *
            ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
          (2 * Lgθ ^ 2 * β / ωθ) *
            ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ := by
          rw [integral_add (hint_θ.const_mul _) (hint_x.const_mul _),
            integral_const_mul, integral_const_mul]
  have hNoise_int : β ^ 2 * ∫ ω, ∑ i : Fin m, ‖Δd i ω‖ ^ 2 ∂μ ≤ (m : ℝ) * β ^ 2 * σgθ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hΔ_var (sq_nonneg β)
    linarith only [hmul]
  have hDrift_int := integral_sum_drift_le hNet.2.2.1 useGT α β lam γ τ init k
    hLThetaStar_nn (thetaStar_lipschitz hIn) hxbar_L2 hxbarNext_L2 hybar_L2
  set Iθ := ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ
  set Ix := ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ
  set Iy := ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ
  have hIθ_nn : 0 ≤ Iθ := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hIx_nn : 0 ≤ Ix := integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hIy_nn : 0 ≤ Iy := integral_nonneg fun ω ↦ sq_nonneg _
  have h1r_le2 : 1 + r ≤ 2 := by linarith only [hr_le]
  have h2r : (μg * Lgθ / (μg + Lgθ)) * β = 2 * r := by
    dsimp only [r, ωθ]
    rw [omegaTheta_def]
    field_simp [hsum_pos.ne']
  have hcoeff_θ : (1 + r) * (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) ≤
      1 - (μg * Lgθ / (μg + Lgθ)) * β := by
    have h3r : 3 / 2 * β * (μg * Lgθ / (μg + Lgθ)) = 3 * r := by linarith only [h2r]
    rw [h3r, h2r]
    nlinarith only [sq_nonneg r]
  have hcoeff_x : (1 + r) * (2 * Lgθ ^ 2 * β / ωθ) ≤ 4 * Lgθ ^ 2 * β / ωθ := by
    have hnn : 0 ≤ 2 * Lgθ ^ 2 * β / ωθ := by positivity [hβ0.le, hω_pos.le]
    calc (1 + r) * (2 * Lgθ ^ 2 * β / ωθ)
        ≤ 2 * (2 * Lgθ ^ 2 * β / ωθ) := mul_le_mul_of_nonneg_right h1r_le2 hnn
      _ = 4 * Lgθ ^ 2 * β / ωθ := by ring
  have hcoeff_noise : (1 + r) * ((m : ℝ) * β ^ 2 * σgθ ^ 2) ≤ 2 * (m : ℝ) * β ^ 2 * σgθ ^ 2 := by
    have hnn : 0 ≤ (m : ℝ) * β ^ 2 * σgθ ^ 2 := by positivity [hm_pos.le]
    calc (1 + r) * ((m : ℝ) * β ^ 2 * σgθ ^ 2)
        ≤ 2 * ((m : ℝ) * β ^ 2 * σgθ ^ 2) := mul_le_mul_of_nonneg_right h1r_le2 hnn
      _ = 2 * (m : ℝ) * β ^ 2 * σgθ ^ 2 := by ring
  have hcoeff_drift :
      (1 + r⁻¹) * ((m : ℝ) * (LThetaStar Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2) ≤
        (m : ℝ) * (2 * (LThetaStar Cgxθ μg) ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 := by
    have h1r : 1 + r⁻¹ ≤ 2 / r := by
      rw [le_div_iff₀ hr_pos, add_mul, one_mul, inv_mul_cancel₀ hr_pos.ne']
      linarith only [hr_le]
    have hnn : 0 ≤ (m : ℝ) * (LThetaStar Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2 := by
      positivity [hm_pos.le]
    calc (1 + r⁻¹) * ((m : ℝ) * (LThetaStar Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2)
        ≤ (2 / r) * ((m : ℝ) * (LThetaStar Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2) :=
          mul_le_mul_of_nonneg_right h1r hnn
      _ = (m : ℝ) * (2 * (LThetaStar Cgxθ μg) ^ 2 / (ωθ * β)) * τ ^ 2 * α ^ 2 := by
          dsimp only [r]
          ring
  have hA1_comb :
      ∫ ω, ∑ i : Fin m, ‖(stNext ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ ≤
        (1 - 3 / 2 * β * (μg * Lgθ / (μg + Lgθ))) * Iθ +
          (2 * Lgθ ^ 2 * β / ωθ) * Ix + (m : ℝ) * β ^ 2 * σgθ ^ 2 := by
    linarith only [hA1_eq, hDet_int, hNoise_int]
  have h1 := mul_le_mul_of_nonneg_left hA1_comb (by positivity : 0 ≤ 1 + r)
  have h2 := mul_le_mul_of_nonneg_left hDrift_int (by positivity : 0 ≤ 1 + r⁻¹)
  have htθ := mul_le_mul_of_nonneg_right hcoeff_θ hIθ_nn
  have htx := mul_le_mul_of_nonneg_right hcoeff_x hIx_nn
  have hty := mul_le_mul_of_nonneg_right hcoeff_drift hIy_nn
  linarith only [hsplit_int, h1, h2, htθ, htx, hty, hcoeff_noise]

end InnerErrorRecursion

end Papers.arxiv_2312_14690
